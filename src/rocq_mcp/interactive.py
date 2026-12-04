"""Rocq MCP Server — interactive proof tools (start, check, step_multi, query, toc, notations).

This module contains the implementation of all tools that use the pyrocq
(pyrocq) subprocess for interactive proof exploration.  All functions accept
a ``lifespan_state`` dict instead of a FastMCP ``Context`` so they can be
tested without the MCP framework.

Tools:
- **rocq_start** — opens a proof context, returns ``state_id``
- **rocq_check** — executes commands sequentially (one tactic = step,
  full proof = batch)
- **rocq_step_multi** — try N tactics from the same state (branching),
  read-only exploration

Infrastructure:
- **Import cache** — ``_get_or_create_import_state`` caches the pyrocq
  State after running import commands, skipping re-processing on repeated calls.
- **State table** — ``_state_table`` stores all proof states with integer
  IDs, enabling tree-shaped exploration via ``from_state=N``.
"""

from __future__ import annotations

import hashlib
import os
import re
import tempfile
import time
from collections import OrderedDict
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Literal, NamedTuple

try:
    from pyrocq import RocqError as _RocqError
    from pyrocq import THEOREM_NOT_FOUND as _THEOREM_NOT_FOUND
except ImportError:  # pragma: no cover - pyrocq optional
    _RocqError = None  # type: ignore[assignment, misc]
    _THEOREM_NOT_FOUND = -32006

from rocq_mcp.verify import _check_forbidden_commands

# Imports from server.py — these are all defined before server.py imports
# interactive, so the circular import resolves cleanly.
# NOTE: _pyrocq_lock is accessed via module reference (_server._pyrocq_lock)
# because _force_release_pyrocq_lock can replace the global.  A bare
# ``from server import _pyrocq_lock`` would capture a stale reference.
import rocq_mcp.server as _server

# _split_rocq_sentences is in compile — import directly (no cycle).
from rocq_mcp.compile import _split_rocq_sentences, _is_focus_token

# ---------------------------------------------------------------------------
# Goal formatting helper (shared by run_check, run_step_multi)
# ---------------------------------------------------------------------------

_MAX_GOALS_LENGTH: int = 8000  # Max chars for formatted goals output
_MAX_GOALS_SHOWN: int = 10  # Max number of goals to format
_MAX_FEEDBACK_LENGTH: int = 50_000  # Max chars per feedback step
_MAX_TOTAL_FEEDBACK: int = 200_000  # Max total chars across all feedback steps
# Max line / character index accepted by ``rocq_start`` in by-position
# mode.  100k is well above any realistic .v file (a 100k-line file
# would be ~3 MB of source and far past any practical Coq build).
_MAX_LINE_CHAR_RANGE: int = 100_000

# Level of a pyrocq feedback message (``State.feedback`` is a list of
# ``(level, text)``): 1=Error, 2=Warning, 3=Notice, 4=Info, 5=Debug
# (pyrocq-server's ``Rocq.level_code``).
_FEEDBACK_LEVEL_WARNING: int = 2


def _truncate_result(text: str, max_length: int) -> str:
    """Truncate *text* to *max_length* chars, appending an indicator if cut."""
    if len(text) <= max_length:
        return text
    return text[:max_length] + f"\n... (truncated, {len(text)} total chars)"


def _extract_feedback(state: Any, *, include_warnings: bool = True) -> str | None:
    """Extract non-empty feedback from a pyrocq State, joined as a string.

    Returns *None* when there is nothing to report.  When
    ``include_warnings=False``, drops entries at Warning level (2, see
    ``_FEEDBACK_LEVEL_WARNING``) so warning noise does not crowd out tool
    output (Print / Search / vm_compute traces).
    """
    if include_warnings:
        msgs = [msg for _, msg in (state.feedback or []) if msg]
    else:
        msgs = [
            msg
            for lvl, msg in (state.feedback or [])
            if msg and lvl != _FEEDBACK_LEVEL_WARNING
        ]
    if not msgs:
        return None
    raw = "\n".join(msgs)
    return _truncate_result(raw, _MAX_FEEDBACK_LENGTH)


def _format_goals(goals_list: list[Any]) -> str:
    """Format goal objects into readable text with hypotheses."""
    total = len(goals_list)
    shown = min(total, _MAX_GOALS_SHOWN)
    parts = []
    for i, g in enumerate(goals_list[:shown]):
        hyps = "\n".join(
            f"{', '.join(h.names)}" f"{' := ' + h.def_ if h.def_ else ''}" f" : {h.ty}"
            for h in g.hyps
        )
        pp = f"{hyps}\n|-{g.ty}"
        if total > 1:
            parts.append(f"Goal {i + 1}:\n{pp}")
        else:
            parts.append(pp)
    if total > shown:
        parts.append(f"... ({total} goals total, showing first {shown})")
    result = "\n\n".join(parts)
    total_len = len(result)
    if total_len > _MAX_GOALS_LENGTH:
        result = (
            result[:_MAX_GOALS_LENGTH] + f"... (truncated, {total_len} chars total)"
        )
    return result


def _focus_depth(complete: Any) -> int | None:
    """How many ``{...}`` / bullet focus frames are open above the goal.

    Each suspended focus level is one entry in a ``complete_goals``
    result's proof ``stack``, so ``len(stack)`` is the current nesting
    depth: ``0`` in a flat, unfocused context, ``1`` just inside a ``{``
    or a bullet, and so on.  Returns ``None`` only when *complete* itself
    is ``None`` (no goal information — e.g. a non-proof state or an
    upstream pyrocq error).
    """
    if complete is None:
        return None
    return len(complete.stack)


def _try_get_goals_with_depth(pyrocq: Any, state: Any) -> tuple[str | None, int | None]:
    """Best-effort ``(goals_text, focus_depth)`` from one ``complete_goals`` call.

    Both elements are ``None`` if the call fails.
    """
    try:
        complete = pyrocq.complete_goals(state)
        goals_list = complete.goals if complete else []
        return _format_goals(goals_list) or None, _focus_depth(complete)
    except Exception:
        return None, None


def _try_get_goals(pyrocq: Any, state: Any) -> str | None:
    """Best-effort goal retrieval.  Returns formatted text or None."""
    text, _ = _try_get_goals_with_depth(pyrocq, state)
    return text


# ---------------------------------------------------------------------------
# Two-tier timeout helpers
# ---------------------------------------------------------------------------

_PYROCQ_TIMEOUT_GRACE: float = float(os.environ.get("ROCQ_PYROCQ_TIMEOUT_GRACE", "10"))


def _compute_hard_timeout(soft_timeout: float) -> float:
    """Compute the process-level hard timeout from the Rocq-level soft timeout."""
    return soft_timeout + _PYROCQ_TIMEOUT_GRACE


# ---------------------------------------------------------------------------
# Import cache
# ---------------------------------------------------------------------------

_MAX_IMPORT_CACHE_SIZE: int = 10


@dataclass
class _CachedImportContext:
    """Cached pyrocq State after running a set of import commands."""

    state: Any
    imports_hash: str
    workspace: str
    pyrocq_generation: int


_import_cache: dict[str, _CachedImportContext] = {}
_import_cache_generation: int = 0


# Every cache file written by this process, removed at shutdown.
_import_cache_files: set[Path] = set()


def _import_cache_file(ws: str, imports_key: str) -> Path:
    """The ``.v`` file holding the import commands of one cache entry (one
    file per entry, so that pyrocq-server keeps each one checked)."""
    return Path(ws) / f"rocq_mcp_cache_{os.getpid()}_{imports_key[:16]}.v"


def _remove_file(path: Path) -> None:
    try:
        _server._cleanup_compiler_artifacts(str(path))
    except OSError:
        pass
    _import_cache_files.discard(path)


def remove_import_cache_files() -> None:
    """Remove the import cache files written by this process (shutdown)."""
    for path in list(_import_cache_files):
        _remove_file(path)


def _get_or_create_import_state(
    pyrocq: Any,
    workspace: str,
    import_commands: list[str],
    lifespan_state: dict[str, Any],
) -> Any:
    """Return the post-import pyrocq State for *import_commands*.

    Writes all *import_commands* to a cache ``.v`` file (one per set of
    imports) so that pyrocq-server processes them natively, then calls
    ``get_state_at_pos`` at the end of the file.  The call is repeated on a
    cache hit: pyrocq-server answers at once with the same state when
    nothing changed, and rechecks the file when a library it loads was
    rebuilt (a new ``.vo``) -- the entry then takes the new state and the
    old one is queued for release.
    """
    imports_key = hashlib.sha256("\n".join(import_commands).encode()).hexdigest()
    ws = str(Path(workspace).resolve())
    # Stamp a new entry with the generation the call started with: a call
    # orphaned by a restart must not store a state of the killed server as
    # valid for the new one.
    generation = _import_cache_generation

    cached = _import_cache.get(imports_key)
    if cached and (
        cached.workspace != ws or cached.pyrocq_generation != _import_cache_generation
    ):
        cached = None

    # Build the cache file content from the import commands.  pyrocq-server
    # will process these as part of the file, so ``get_state_at_pos``
    # at the end gives us the complete post-import state.
    cache_content = "\n".join(import_commands) + "\n" if import_commands else ""
    cache_file = _import_cache_file(ws, imports_key)
    file_changed = not cache_file.exists() or cache_file.read_text() != cache_content
    if file_changed:
        cache_file.write_text(cache_content)
        _import_cache_files.add(cache_file)

    # The file must exist on disk before set_workspace so pyrocq-server can
    # index it.  Force a workspace re-set when the file content changed
    # so pyrocq-server picks up the updated imports.
    if file_changed:
        lifespan_state["current_workspace"] = None  # force re-set
    _server._set_workspace_if_needed(pyrocq, workspace, lifespan_state)

    # Position past the last line so all imports are in scope.
    # +1 ensures consistency with _get_file_end_state line counting.
    end_line = cache_content.count("\n") + 1
    state = pyrocq.get_state_at_pos(
        str(cache_file), end_line, 0, timeout=_server.doc_budget()
    )

    _server.check_pyrocq_call()
    if cached is not None:
        if getattr(state, "st", None) == getattr(cached.state, "st", None):
            return cached.state
        # Rechecked (a library was rebuilt): the old state is superseded.
        cached.state, old = state, cached.state
        _queue_release(old)
        return state

    stale = _import_cache.pop(imports_key, None)
    if stale is not None:
        _queue_release(stale.state)
    _import_cache[imports_key] = _CachedImportContext(
        state=state,
        imports_hash=imports_key,
        workspace=ws,
        pyrocq_generation=generation,
    )

    # Bound cache size (FIFO eviction)
    if len(_import_cache) > _MAX_IMPORT_CACHE_SIZE:
        evicted = _import_cache.pop(next(iter(_import_cache)))
        _queue_release(evicted.state)
        _remove_file(_import_cache_file(evicted.workspace, evicted.imports_hash))

    return state


def _get_file_end_state(
    pyrocq: Any,
    file: str,
    workspace: str,
    lifespan_state: dict[str, Any],
) -> Any:
    """Get pyrocq State at end of a ``.v`` file (all definitions in scope).

    Resolves the file path, validates workspace containment, sets the
    workspace, counts lines, and calls ``pyrocq.get_state_at_pos`` past the
    last line.  The returned state has all imports, definitions, and
    notations from the file in scope.

    This is used by tools that accept a ``file`` parameter as an
    alternative to ``preamble`` (e.g., ``rocq_query``, ``rocq_assumptions``).

    Raises:
        ValueError: If the file path is outside the workspace.
        FileNotFoundError: If the file does not exist or is not readable.
    """
    resolved = _server._resolve_file_in_workspace(file, workspace)

    try:
        content = Path(resolved).read_text()
    except PermissionError:
        raise FileNotFoundError(f"File not accessible: {file}")

    # pyrocq-server re-reads individual files on every get_state_at_pos call,
    # so the workspace itself only needs re-setting when the workspace
    # path changes — _set_workspace_if_needed handles that.  Eagerly
    # invalidating ``current_workspace`` here used to defeat that cache
    # on every sibling call against the same project.
    _server._set_workspace_if_needed(pyrocq, workspace, lifespan_state)

    # Position past the last line so all definitions are in scope.
    # +1 ensures files without a trailing newline still capture the last line.
    end_line = content.count("\n") + 1

    return pyrocq.get_state_at_pos(resolved, end_line, 0, timeout=_server.doc_budget())


def _invalidate_import_cache() -> None:
    """Clear all cached import states (called on pyrocq crash/invalidation)."""
    global _import_cache_generation
    _import_cache.clear()
    _import_cache_generation += 1


# ---------------------------------------------------------------------------
# State table
# ---------------------------------------------------------------------------

_MAX_STATES: int = int(os.environ.get("ROCQ_MAX_STATES", "1000"))


@dataclass
class _StateEntry:
    """A proof state stored in the state table."""

    state: Any  # pyrocq State
    file: str
    theorem: str
    workspace: str
    parent_id: int | None
    tactic: str | None
    step: int
    proof_finished: bool = False
    file_mtime: float | None = None  # mtime at session creation
    resolved_file: str | None = None  # absolute path for staleness check
    # Workspace .vo epoch when this session's environment was established
    # (inherited from the parent state so the whole lineage shares the root's
    # value).  Compared against the current epoch to detect a dependency .vo
    # rebuilt under a held session (see _check_staleness).  None for states
    # created without a lifespan_state (e.g. some tests).
    vo_epoch: int | None = None
    # Wall-clock timestamp; used by rocq_diag for age.
    created_at: float = field(default_factory=time.time)


# LRU-ordered: ``_state_get`` / ``_state_get_or_error`` move accessed
# entries to the most-recently-used end; eviction pops from the
# least-recently-used end.  Keeps actively-used states alive even when
# a parallel caller is churning through fresh states (e.g. two sub-agents
# on different files sharing one rocq-mcp process).
_state_table: "OrderedDict[int, _StateEntry]" = OrderedDict()
_state_next_id: int = 1

# pyrocq-server keeps every state it hands out until it is released.  States
# that leave the state table (LRU eviction, _state_remove) or the import
# cache are queued here and released at the next pyrocq call, when the lock
# is held (see release_pending, registered with _server).  A queued state
# still referenced by another table entry or by the import cache is kept.
_pending_release: list[Any] = []


def _queue_release(state: Any) -> None:
    if state is not None:
        _pending_release.append(state)


def release_pending(pyrocq: Any) -> None:
    """Release on pyrocq-server the queued states nothing references any
    more.  Errors are ignored: releasing is only memory hygiene."""
    global _pending_release
    if not _pending_release:
        return
    try:
        _server.check_pyrocq_call()
    except _server.StalePyrocqCall:
        # An orphaned call: the queue now holds states of the new server,
        # which a release on the dead client would drop unreleased.
        return
    # This runs on the worker thread while the event loop may touch the
    # tables (LRU move_to_end, pop) or queue more states: take the queue
    # (a state queued from now on waits for the next call) and work on
    # snapshots of the tables.
    taken, _pending_release = _pending_release, []
    live = {getattr(e.state, "st", None) for e in list(_state_table.values())}
    live |= {getattr(c.state, "st", None) for c in list(_import_cache.values())}
    seen: set[Any] = set()
    states = []
    for s in taken:
        st = getattr(s, "st", None)
        if st is None or st in live or st in seen:
            continue
        seen.add(st)
        states.append(s)
    if states:
        try:
            pyrocq.release(states)
        except Exception:
            pass


def _release_now(pyrocq: Any, states: list[Any]) -> None:
    """Release *states* (created by this call and stored nowhere) at once,
    except those the state table or the import cache references."""
    _pending_release.extend(s for s in states if s is not None)
    release_pending(pyrocq)


def _state_add(
    state: Any,
    file: str,
    theorem: str,
    workspace: str,
    parent_id: int | None,
    tactic: str | None,
    step: int,
    *,
    file_mtime: float | None = None,
    resolved_file: str | None = None,
    vo_epoch: int | None = None,
) -> int:
    """Add a state to the table and return its integer ID.

    *vo_epoch* stamps the workspace .vo epoch at session start.  A child
    state (``parent_id`` present in the table) inherits its parent's epoch so
    the whole lineage reflects when the root's environment was loaded — a
    child created *after* a dependency rebuild must not look fresh.
    """
    global _state_next_id
    # A call orphaned by a hard timeout may still be running: a state of the
    # killed server must not enter the table of its successor.
    _server.check_pyrocq_call()
    sid = _state_next_id
    _state_next_id += 1
    parent = _state_table.get(parent_id) if parent_id is not None else None
    effective_epoch = parent.vo_epoch if parent is not None else vo_epoch
    _state_table[sid] = _StateEntry(
        state=state,
        file=file,
        theorem=theorem,
        workspace=workspace,
        parent_id=parent_id,
        tactic=tactic,
        step=step,
        proof_finished=getattr(state, "proof_finished", False),
        file_mtime=file_mtime,
        resolved_file=resolved_file,
        vo_epoch=effective_epoch,
    )
    # The restart may have happened between the check and the insertion
    # (the invalidation hooks clear the table after the generation bump).
    try:
        _server.check_pyrocq_call()
    except _server.StalePyrocqCall:
        _state_table.pop(sid, None)
        raise
    # Evict LRU entries when table exceeds max size.
    while len(_state_table) > _MAX_STATES:
        _queue_release(_state_table.popitem(last=False)[1].state)
    return sid


def _state_get(state_id: int) -> _StateEntry | None:
    """Look up a state by ID and promote it to most-recently-used.

    Returns None if not found.  Promotion is the read-side of LRU: a
    parked state that's still being queried by ``from_state=N`` survives
    eviction pressure from a parallel caller churning through new states.
    """
    entry = _state_table.get(state_id)
    if entry is not None:
        _state_table.move_to_end(state_id)
    return entry


def _state_remove(state_id: int) -> None:
    """Drop a state from the table (and release it on pyrocq-server)."""
    entry = _state_table.pop(state_id, None)
    if entry is not None:
        _queue_release(entry.state)


def _state_get_or_error(state_id: int) -> tuple[_StateEntry | None, str | None]:
    """Look up a state by ID, returning (entry, None) or (None, error_msg).

    On hit, promotes the entry to most-recently-used (same LRU semantics
    as ``_state_get``).
    """
    entry = _state_table.get(state_id)
    if entry is not None:
        _state_table.move_to_end(state_id)
        return entry, None
    # Distinguish eviction from never-existed
    if state_id < _state_next_id:
        return None, (
            f"State {state_id} expired: it aged out of the LRU table (no calls "
            f"to from_state={state_id} while many other states were active), or "
            f"pyrocq was restarted (auto-recovery from a timeout or crash, or a "
            f"peer caller's force_restart=True).  Call rocq_start to begin a "
            f"fresh session — you do not need force_restart=True unless this "
            f"expiry repeats."
        )
    return None, f"State {state_id} does not exist."


def _state_invalidate_all() -> None:
    """Clear all states (called on pyrocq crash/invalidation)."""
    _state_table.clear()
    # The states died with the server: nothing to release.
    _pending_release.clear()


def _resolve_check_base_state(
    from_state: int,
) -> tuple["_StateEntry | None", int | None, str | None]:
    """Resolve the base state for ``run_check`` / friends.

    Returns ``(entry, base_state_id, error_message)``.  Exactly one of
    *error_message* / ``(entry, base_state_id)`` is set.  ``from_state``
    is required — there is no implicit "current state" fallback, which
    avoids a peer-caller hazard in shared-process deployments.
    """
    entry, err = _state_get_or_error(from_state)
    if err:
        return None, None, err
    return entry, from_state, None


def _check_staleness(
    entry: _StateEntry, lifespan_state: dict[str, Any] | None = None
) -> str | None:
    """Check whether a held state's environment may be stale.

    Two independent signals, checked in order:

    1. The state's own backing ``.v`` file changed on disk since session
       start (or became inaccessible).
    2. A *dependency* ``.vo`` in the workspace was rebuilt through this server
       since the session's environment was established — a held ``state_id``
       freezes the loaded libraries, so ``proof_finished`` on such a state
       can diverge from a clean compile.  Detected via the per-workspace
       ``.vo`` epoch; requires *lifespan_state*.

    Returns a warning message on the first hit, or None if fresh.  Preamble
    states (no backing file) skip check 1 but are still covered by check 2.
    """
    if entry.resolved_file is not None and entry.file_mtime is not None:
        try:
            current_mtime = os.path.getmtime(entry.resolved_file)
        except OSError:
            return (
                f"File '{entry.file}' is no longer accessible. "
                f"The proof state may be stale. "
                f"Use rocq_start to begin a fresh session."
            )
        if current_mtime != entry.file_mtime:
            return (
                f"File '{entry.file}' has been modified since session start. "
                f"The proof state may be stale. "
                f"Use rocq_start to begin a fresh session."
            )
    if (
        lifespan_state is not None
        and entry.vo_epoch is not None
        and entry.workspace
        and _server._current_vo_epoch(lifespan_state, entry.workspace) > entry.vo_epoch
    ):
        return (
            f"A dependency .vo in workspace '{entry.workspace}' was rebuilt "
            f"since this session started, so its held environment may be stale "
            f"and 'proof_finished' here can diverge from a clean compile. "
            f"Re-verify with rocq_compile_file, or rocq_start for a fresh session."
        )
    return None


@dataclass(frozen=True)
class _TacticPathResult:
    """Outcome of walking the ``parent_id`` chain back from a leaf state.

    ``tactics`` is in root→leaf order and is only meaningful when
    ``status == "complete"``.  On a broken walk it holds whatever was
    collected before the break; the caller should not surface it as a
    finished tactic chain.

    ``status`` is one of:

    - ``"complete"`` — walk reached the root (``parent_id`` is ``None``)
    - ``"ancestor_evicted"`` — an ancestor entry was missing from the
      state table (LRU eviction or pyrocq restart)
    - ``"cycle"`` — a ``current_id`` reappeared during the walk

    ``broken_at`` is the ``current_id`` at the break point in the
    ``ancestor_evicted`` / ``cycle`` cases, and ``None`` when complete.
    """

    tactics: list[str]
    status: Literal["complete", "ancestor_evicted", "cycle"]
    broken_at: int | None


def _reconstruct_tactic_path(state_id: int) -> _TacticPathResult:
    """Walk the parent_id chain backward; return a ``_TacticPathResult``.

    See ``_TacticPathResult`` for the meaning of each field and the
    three possible status values.
    """
    tactics: list[str] = []
    current_id: int | None = state_id
    visited: set[int] = set()
    status: Literal["complete", "ancestor_evicted", "cycle"] = "complete"
    broken_at: int | None = None
    while current_id is not None:
        if current_id in visited:
            status = "cycle"
            broken_at = current_id
            break
        visited.add(current_id)
        entry = _state_get(current_id)
        if entry is None:
            status = "ancestor_evicted"
            broken_at = current_id
            break
        if entry.tactic is not None:
            tactics.append(entry.tactic)
        current_id = entry.parent_id
    tactics.reverse()
    return _TacticPathResult(tactics=tactics, status=status, broken_at=broken_at)


# ---------------------------------------------------------------------------
# Register pyrocq invalidation hooks
# ---------------------------------------------------------------------------
# These are called by _invalidate_pyrocq() in server.py whenever pyrocq is killed
# (timeout, crash).  All cached State objects become invalid when pyrocq dies.

_server._pyrocq_invalidation_hooks.append(_invalidate_import_cache)
_server._pyrocq_invalidation_hooks.append(_state_invalidate_all)
_server._pyrocq_acquire_hooks.append(release_pending)


# ---------------------------------------------------------------------------
# Tool: rocq_query (with import caching)
# ---------------------------------------------------------------------------

_MAX_QUERY_OUTPUT = 8000


async def run_query(
    command: str,
    preamble: str,
    workspace: str,
    lifespan_state: dict[str, Any],
    file: str = "",
    max_results: int | None = None,
    *,
    include_warnings: bool = True,
    timeout: float | None = None,
    from_state: int | None = None,
    auto_record: bool = True,
) -> dict[str, Any]:
    """Core implementation of rocq_query (testable without FastMCP Context).

    Three modes (mutually exclusive):
    - **preamble mode**: import commands set up the environment (cached).
    - **file mode**: a ``.v`` file provides the full environment.
    - **from_state mode**: a live state from the state-table (e.g. mid-
      ``rocq_check``) provides the full proof context — opened scopes,
      hypotheses, local definitions.  The transient child state produced
      by the query is discarded; the parent state-table entry stays
      unchanged.

    When *file* is given, uses :func:`_get_file_end_state` to obtain a
    state at the end of the file where all definitions are in scope.

    When *from_state* is given, the live state is resolved via
    :func:`_resolve_check_base_state`; eviction / non-existence yields a
    validation failure pointing the caller to ``rocq_start``.  The
    response is augmented with ``from_state_id`` so the caller can
    confirm which state was queried.

    When ``include_warnings=False``, drops feedback entries at LSP
    Warning severity (level 2) before counting / returning.

    ``timeout`` (when not ``None``) is forwarded explicitly to
    :func:`_run_with_pyrocq`; otherwise the helper falls back to
    ``lifespan_state["pyrocq_timeout"]``.  Caller (the MCP wrapper) is
    expected to apply ``ROCQ_QUERY_TIMEOUT_CAP``.

    When ``auto_record=False``, pyrocq-side failures (timeout, crashed,
    lock_contended, ...) still propagate as the usual failure-envelope
    dict but skip the ``recent_errors`` push.  Used by ``run_assumptions``
    so it can record once at its own layer with the right tool/reason
    attribution.
    """
    if file and from_state is not None:
        return _server._fail(
            lifespan_state,
            "rocq_query",
            "Provide either 'file' or 'from_state', not both.",
        )
    if from_state is not None and preamble.strip():
        # Silent preamble drop would mislead the caller — fail loudly so
        # they understand the live state already provides the context.
        return _server._fail(
            lifespan_state,
            "rocq_query",
            "preamble is not used in from_state mode; the live state already "
            "provides the context.",
        )
    if from_state is None and file and preamble.strip():
        return _server._fail(
            lifespan_state,
            "rocq_query",
            "Provide either 'file' or 'preamble', not both.",
        )

    forbidden = _check_forbidden_commands(command)
    if forbidden:
        return _server._fail(lifespan_state, "rocq_query", forbidden)
    # In from_state mode, the preamble is irrelevant — skip its scan.
    if not file and from_state is None:
        forbidden = _check_forbidden_commands(preamble)
        if forbidden:
            return _server._fail(lifespan_state, "rocq_query", forbidden)

    def _do_query(pyrocq: Any) -> dict[str, Any]:
        from_state_id: int | None = None
        stale_warning: str | None = None
        if from_state is not None:
            entry, base_id, err = _resolve_check_base_state(from_state)
            if err or entry is None:
                return _server._fail(
                    lifespan_state,
                    "rocq_query",
                    err or f"State {from_state} not found.",
                )
            state = entry.state
            from_state_id = base_id
            # Match the staleness check rocq_check does: a query against
            # a state whose backing file changed on disk would resolve
            # symbols against the new file's environment.  Surface a
            # warning so the agent knows the state may not match the
            # source they're reading.
            stale_warning = _check_staleness(entry, lifespan_state)
        elif file:
            try:
                state = _get_file_end_state(pyrocq, file, workspace, lifespan_state)
            except (ValueError, FileNotFoundError) as e:
                return _server._fail(lifespan_state, "rocq_query", str(e))
        else:
            preamble_text = preamble.strip()
            preamble_cmds = (
                _split_rocq_sentences(preamble_text) if preamble_text else []
            )
            state = _get_or_create_import_state(
                pyrocq, workspace, preamble_cmds, lifespan_state
            )

        cmd = command.strip()
        if not cmd.endswith("."):
            cmd += "."
        # The base state (unless the state table or the import cache holds
        # it) and the query's result are stored nowhere: release them at
        # once on success, or at the next call if the query failed (the
        # server may still be busy).
        transient = [state]
        try:
            state = pyrocq.run(state, cmd, timeout=_server.doc_budget())
            transient.append(state)
        except BaseException:
            for s in transient:
                _queue_release(s)
            raise
        feedback = state.feedback or []
        _release_now(pyrocq, transient)
        if not include_warnings:
            feedback = [
                (lvl, msg) for lvl, msg in feedback if lvl != _FEEDBACK_LEVEL_WARNING
            ]

        # Apply result-count limit before character truncation
        total_results = len(feedback)
        if max_results is not None and max_results > 0 and total_results > max_results:
            feedback = feedback[:max_results]

        output = "\n".join(msg for _, msg in feedback)
        if max_results is not None and max_results > 0 and total_results > max_results:
            output += (
                f"\n... ({total_results - max_results} more results, "
                f"{total_results} total)"
            )
        if len(output) > _MAX_QUERY_OUTPUT:
            output = (
                output[:_MAX_QUERY_OUTPUT]
                + f"\n... (truncated, {len(output)} total chars)"
            )
        resp: dict[str, Any] = {"success": True, "output": output or "(no output)"}
        if from_state_id is not None:
            resp["from_state_id"] = from_state_id
        if stale_warning:
            resp["stale_warning"] = stale_warning
        return resp

    return await _server._run_with_pyrocq(
        _do_query,
        lifespan_state,
        "rocq_query",
        timeout=timeout,
        auto_record=auto_record,
    )


# ---------------------------------------------------------------------------
# Tool: rocq_assumptions
# ---------------------------------------------------------------------------

# Matches Coq's per-file opaque-proof loader notices, one per line.  Stripped
# from ``raw_output`` before parse so the response is dominated by the actual
# ``Print Assumptions`` answer rather than the loader preamble.  Coq emits at
# least two suffix shapes after the literal prefix: ``for <module>`` (older
# builds) and ``: <module>`` (current).  Matching the prefix only — without
# requiring a specific delimiter — covers both; safe because no real Coq
# identifier can start with these words (identifiers disallow whitespace).
_OPAQUE_FETCH_NOTICE_RE = re.compile(
    r"^Fetching opaque proofs from disk[^\n]*\n",
    re.MULTILINE,
)


async def run_assumptions(
    name: str,
    file: str,
    workspace: str,
    lifespan_state: dict[str, Any],
    *,
    timeout: float | None = None,
) -> dict[str, Any]:
    """Core implementation of rocq_assumptions (testable without FastMCP Context).

    Runs ``Print Assumptions <name>.`` via :func:`run_query` in file mode
    and returns the parsed assumption list verbatim.  No classification —
    the agent decides what's safe to trust.  For an axiom-policy *verdict*
    (accept standard mathematical axioms, reject custom ones) prefer
    ``rocq_verify``; this tool is pure introspection.

    The *file* parameter is required — it provides the ``.v`` file where the
    theorem is defined, so the query runs in a context where all definitions
    from that file are in scope.  This eliminates shadowing ambiguity that
    plagued the old preamble-based approach.

    Returns a dict containing:

        * ``success``           — bool.
        * ``theorem``           — the cleaned theorem name.
        * ``assumptions``       — list[str] of ``"name : type"`` pairs from
          ``Print Assumptions``.  Empty when the theorem is closed.
        * ``raw_output``        — raw ``Print Assumptions`` output with
          ``Fetching opaque proofs from disk ...`` loader notices stripped
          (Coq emits either a ``for <module>`` or ``: <module>`` suffix;
          both are filtered).  Those are Coq's per-file load notices,
          not part of the assumptions answer.
    """
    from rocq_mcp.verify import _parse_assumptions_raw, is_rocq_qualified_name

    # Validate file parameter
    if not file or not file.strip():
        return _server._fail(
            lifespan_state, "rocq_assumptions", "File parameter is required."
        )

    # Validate: non-empty, valid Rocq identifier or qualified name.
    clean_name = name.strip() if name else ""
    if not clean_name:
        return _server._fail(
            lifespan_state, "rocq_assumptions", "Theorem name must not be empty."
        )
    if not is_rocq_qualified_name(clean_name):
        return _server._fail(
            lifespan_state,
            "rocq_assumptions",
            (
                f"Invalid identifier: {clean_name!r}. "
                "Expected a Rocq name like 'add_comm' or 'Nat.add_comm'."
            ),
        )

    # auto_record=False lets us classify the failure once at the
    # rocq_assumptions layer below: a typo against a valid file becomes
    # ``not_found``; everything else inherits the underlying reason but
    # under our tool name.  Without this, _run_with_pyrocq would push the
    # generic ``rocq_query/crashed`` first and we'd have to pop-and-
    # re-push to fix the attribution.
    query_result = await run_query(
        command=f"Print Assumptions {clean_name}.",
        preamble="",
        workspace=workspace,
        lifespan_state=lifespan_state,
        file=file,
        timeout=timeout,
        auto_record=False,
    )
    if not query_result.get("success"):
        # Best-effort enrichment: attach the file's symbol list so the
        # agent can fuzzy-match a misspelled name without a separate tool
        # call.  Skip when ``available_in_file`` is already present (e.g.
        # if a future caller pre-attached one) and when the file path
        # cannot be resolved.
        #
        # Gate the enrichment on non-transport failures (timeout, crashed,
        # lock_contended, unavailable, memory_exhausted).  A ``rocq_error``
        # (typically a Rocq "Reference X not found" from a typo'd name) is
        # exactly the case the enrichment exists to help with.
        reason = query_result.get("reason")
        is_transport_failure = reason in _TRANSPORT_FAILURE_REASONS
        retagged_not_found = False
        if "available_in_file" not in query_result and not is_transport_failure:
            result = await _fetch_available_in_file(
                file=file,
                workspace=workspace,
                lifespan_state=lifespan_state,
                tool="rocq_assumptions",
            )
            _attach_available_in_file(query_result, result)
            if result.names:
                # Non-empty names means the file IS valid; the failure
                # was about the requested name (a typo).  Re-tag as
                # ``not_found`` so ``rocq_diag`` reports it correctly
                # rather than as the generic ``rocq_error`` reason
                # ``_run_with_pyrocq`` sets on a Rocq error.
                if query_result.get("reason") != "not_found":
                    query_result["reason"] = "not_found"
                    retagged_not_found = True
        final_reason = query_result.get("reason") or "rocq_error"
        # Idempotency: when reason is already ``not_found`` from the
        # inner layer (a future ``run_query`` classification) and we
        # did not retag here, skip the record to mirror the legacy
        # behavior tested by
        # ``test_typo_failure_no_double_record_when_reason_already_not_found``.
        if final_reason != "not_found" or retagged_not_found:
            _server._record_error(
                lifespan_state,
                "rocq_assumptions",
                query_result.get("error", ""),
                reason=final_reason,
            )
        return query_result

    # Strip the opaque-proof loader notices that Coq emits before the
    # actual ``Print Assumptions`` output.  On mathcomp-flavored proofs
    # they can outweigh the answer 20:1 ("Fetching opaque proofs from disk
    # for mathcomp.X..." × dozens of files), pushing the Axioms: block
    # past response-truncation thresholds.  Pure cosmetic strip; the lines
    # are Notice-level feedback, never part of the assumptions list.
    raw_output = _OPAQUE_FETCH_NOTICE_RE.sub("", query_result["output"])
    try:
        pairs = _parse_assumptions_raw(raw_output)
    except Exception as e:
        # Parser blew up on Print Assumptions output we didn't expect
        # (future Rocq format change, unusual identifier shape, …).
        # Tag as "crashed" because the failure is below our layer; the
        # alternatives (validation, not_found) don't fit — this isn't
        # user input that failed validation.
        msg = f"Failed to parse assumptions output: {e}"
        _server._record_error(lifespan_state, "rocq_assumptions", msg, reason="crashed")
        return {
            "success": False,
            "reason": "crashed",
            "error": msg,
            "raw_output": raw_output,
        }
    return {
        "success": True,
        "theorem": clean_name,
        "assumptions": [f"{name} : {ty}" for name, ty in pairs],
        "raw_output": raw_output,
    }


# ---------------------------------------------------------------------------
# Tool: rocq_toc
# ---------------------------------------------------------------------------


def _format_toc_elements(elements: list[Any], indent: int = 1) -> list[str]:
    """Recursively format TocElement tree into indented text lines."""
    lines: list[str] = []
    prefix = "  " * indent
    for elem in elements:
        name = elem.name.v if elem.name else None
        if name is None:
            # Skip unnamed elements but still recurse into children
            if elem.children:
                lines.extend(_format_toc_elements(elem.children, indent))
            continue
        line_no = elem.range.start.line if elem.range else "?"
        lines.append(f"{prefix}{elem.detail} {name} (line {line_no})")
        if elem.children:
            lines.extend(_format_toc_elements(elem.children, indent + 1))
    return lines


# ---------------------------------------------------------------------------
# TOC name cache (used by `available_in_file` enrichment on not-found failures)
# ---------------------------------------------------------------------------

# Cache for ``pyrocq.toc`` name lists keyed by ``(resolved_file, mtime)``.  Bounded
# at :data:`_TOC_CACHE_MAX` entries with FIFO eviction so long sessions do not
# accumulate stale ``.v`` files.  An mtime change naturally invalidates the
# entry (different key).  Best-effort: any error in extraction yields ``[]``
# and no field is attached on the failure path.
_TOC_CACHE: dict[tuple[str, float], list[str]] = {}
_TOC_CACHE_MAX: int = 50


# pyrocq.toc flattens Module hierarchy: members of `Module M.` are emitted at
# top level with their bare name (`foo`), not the addressable qualified
# form (`M.foo`).  We reconstruct the path by scanning the source for
# `Module X.` / `End X.` lines and intersecting with each element's range.
# Sections do NOT introduce a namespace qualifier in Coq, so they are
# excluded from the prefix.  Module Type DOES qualify members.
_MODULE_OPEN_RE = re.compile(r"^\s*Module\s+(?:Type\s+)?([A-Z][A-Za-z0-9_']*)\b")
_MODULE_END_RE = re.compile(r"^\s*End\s+([A-Z][A-Za-z0-9_']*)\s*\.")


def _scan_module_regions(source: str) -> list[tuple[int, int, str]]:
    """Return ``(start_line, end_line, name)`` for each Module/Module Type
    block in *source*.  Lines are 0-based to match pyrocq-server ranges.

    Comment- and string-safe via :func:`verify._neutralize_for_regex`
    (length-preserving so line numbers survive).  A region is emitted
    only when a matching ``End <Name>.`` is seen.

    Declarative one-liners (``Module M : MT.``, ``Module M := SomeMod.``)
    have no body and no closing ``End``.  The opener regex matches them
    indistinguishably from a real opener, so they get pushed onto the
    stack.  When a later ``End <Outer>.`` fires we scan the stack
    top-down for the matching name and pop everything down to and
    including it — discarding the intervening one-liner pushes.  Without
    this, an inner declarative one-liner would silently corrupt the
    parent's qualifier (the audit reproducer was
    ``Module Outer. Module M : MT. Module Sibling. … End Sibling. End Outer.``
    where ``Outer`` was being dropped from regions and ``Sibling.x``
    would be qualified bare instead of as ``Outer.Sibling.x``).
    """
    from rocq_mcp.verify import _neutralize_for_regex

    cleaned = _neutralize_for_regex(source)
    open_stack: list[tuple[int, str]] = []
    regions: list[tuple[int, int, str]] = []
    for i, line in enumerate(cleaned.split("\n")):
        m = _MODULE_OPEN_RE.match(line)
        if m:
            open_stack.append((i, m.group(1)))
            continue
        e = _MODULE_END_RE.match(line)
        if not (e and open_stack):
            continue
        target = e.group(1)
        for j in range(len(open_stack) - 1, -1, -1):
            if open_stack[j][1] == target:
                top_line, _ = open_stack[j]
                del open_stack[j:]
                regions.append((top_line, i, target))
                break
    return regions


def _module_prefix_for_line(regions: list[tuple[int, int, str]], line: int) -> str:
    """Return the dot-prefix for an element at *line* (0-based).

    For nested ``Module Outer. Module Inner. … End Inner. End Outer.``,
    a definition inside ``Inner`` returns ``"Outer.Inner."``.  Returns
    the empty string when *line* is outside every region.
    """
    enclosing = [(s, name) for (s, e, name) in regions if s < line < e]
    if not enclosing:
        return ""
    enclosing.sort(key=lambda r: r[0])
    return ".".join(name for _, name in enclosing) + "."


def _collect_toc_names(toc_result: Any, source: str = "") -> list[str]:
    """Flatten a ``pyrocq.toc`` tree into a list of addressable definition names.

    ``pyrocq.toc`` returns ``list[(section_name, list[TocElement])]``; each
    element has ``elem.name.v`` (the identifier) plus optional nested
    ``children``.

    Filters Notation/Infix entries: their ``name.v`` is a syntax key
    like ``"x + y"``, useless as a ``name=`` argument to subsequent
    calls.

    When *source* is provided, qualifies Module members by prefixing
    them with the enclosing path (``foo`` → ``Outer.Inner.foo``).  Pyrocq
    flattens Module structure away in its own output; we reconstruct
    it from the source using element line ranges.  Without *source*,
    returns bare names (callers like the unit tests pass mocked
    elements with no real source attached).
    """
    from rocq_mcp.verify import _NOTATION_DETAILS

    regions = _scan_module_regions(source) if source else []
    names: list[str] = []

    def _walk(elements: list[Any]) -> None:
        for elem in elements:
            detail = getattr(elem, "detail", "") or ""
            if detail in _NOTATION_DETAILS:
                continue
            name = elem.name.v if elem.name else None
            if name:
                prefix = ""
                if regions and elem.range is not None:
                    prefix = _module_prefix_for_line(regions, elem.range.start.line)
                names.append(f"{prefix}{name}")
            if elem.children:
                _walk(elem.children)

    if toc_result:
        for _section_name, elements in toc_result:
            _walk(elements)
    return names


def _toc_names_cached(pyrocq: Any, resolved_file: str) -> list[str]:
    """Return sorted addressable names in ``resolved_file`` via ``pyrocq.toc``,
    cached by ``(file, mtime)``.

    Returns an empty list on any error (best-effort enrichment) and does
    *not* cache the failure — a transient pyrocq hiccup should not poison
    the cache for the rest of the session.  Bounded to
    :data:`_TOC_CACHE_MAX` entries with FIFO eviction on success.
    """
    try:
        mtime = os.path.getmtime(resolved_file)
    except OSError:
        return []
    key = (resolved_file, mtime)
    if key in _TOC_CACHE:
        return _TOC_CACHE[key]
    try:
        toc_result = pyrocq.toc(resolved_file, timeout=_server.doc_budget())
        try:
            source = Path(resolved_file).read_text()
        except OSError:
            source = ""
        names = sorted(_collect_toc_names(toc_result, source=source))
    except Exception:
        # Do not cache failures: caller will retry next time.
        return []
    if len(_TOC_CACHE) >= _TOC_CACHE_MAX:
        # Evict the oldest (insertion-order).
        _TOC_CACHE.pop(next(iter(_TOC_CACHE)))
    _TOC_CACHE[key] = names
    return names


_DEFAULT_TOC_LIMIT: int = 500


# Reasons that indicate the pyrocq itself is stressed/dead.  When
# ``run_query`` failed for one of these, the ``available_in_file``
# enrichment skips the extra ``pyrocq.toc`` call: the failure was not
# about the requested name and the pyrocq should not be hammered further.
#
# A Rocq error on a live server is ``"rocq_error"``, not listed here:
# enrichment IS useful for it.
#
# This set is a strict subset of :data:`server._RECENT_ERROR_REASONS`
# (the larger set also includes validation-only and tool-specific
# values like ``"not_found"`` / ``"tactic_failed"``).  Derived from the
# shared :data:`server._PYROCQ_SIDE_FAILURE_REASONS` so the intersection
# invariant across the three reason-sets in the codebase cannot drift
# silently — the assertion below catches a new pyrocq-side failure mode
# added on one side without a matching update on the other at import,
# not on the next operational incident.
_TRANSPORT_FAILURE_REASONS: frozenset[str] = _server._PYROCQ_SIDE_FAILURE_REASONS

assert _TRANSPORT_FAILURE_REASONS <= _server._RECENT_ERROR_REASONS, (
    f"_TRANSPORT_FAILURE_REASONS must be a subset of "
    f"_RECENT_ERROR_REASONS; new pyrocq-side reasons added to one must be "
    f"added to the other. Offenders: "
    f"{_TRANSPORT_FAILURE_REASONS - _server._RECENT_ERROR_REASONS}"
)


def _truncate_names(
    names: list[str], limit: int = _DEFAULT_TOC_LIMIT
) -> tuple[list[str], bool]:
    """Cap *names* at *limit*; return ``(capped, truncated_flag)``.

    Lexicographic windowing on the requested name is the wrong recovery
    model for typos: a one-character difference at position 0 (e.g.
    ``fool_bound`` vs ``fuel_bound``) places the window in a different
    bucket than the target.  A simple first-N cap with a truncation
    marker lets the agent see the whole list for typical files
    (≤ ``limit`` definitions) and a clearly-marked prefix plus a
    pointer to ``rocq_toc`` for pathological large files.
    """
    if len(names) <= limit:
        return names, False
    return names[:limit], True


class _AvailableInFile(NamedTuple):
    """Result of :func:`_fetch_available_in_file` — the capped name list,
    a flag indicating whether ``names`` was truncated relative to the file,
    and the total count of names found in the file before truncation.

    Using a NamedTuple instead of a bare ``tuple[list[str], bool, int]``
    eliminates positional misorder bugs at the call sites (which juggle
    truncation-marker fields conditionally) while staying ``isinstance``-
    compatible with plain tuples.
    """

    names: list[str]
    truncated: bool
    total: int


def _attach_available_in_file(resp: dict[str, Any], result: _AvailableInFile) -> None:
    """Add ``available_in_file*`` recovery hints to a failure response.

    No-op when *result* is empty (the helper returned no names — keeps
    the failure response unchanged).  Used by both ``run_assumptions``
    and ``_build_theorem_start_result`` so the enrichment shape is
    identical across the two not-found flows.
    """
    if not result.names:
        return
    resp["available_in_file"] = result.names
    if result.truncated:
        resp["available_in_file_truncated"] = True
        resp["available_in_file_total"] = result.total
        resp["available_in_file_limit"] = _DEFAULT_TOC_LIMIT


async def _fetch_available_in_file(
    *,
    file: str,
    workspace: str,
    lifespan_state: dict[str, Any],
    tool: str,
) -> _AvailableInFile:
    """Async wrapper that fetches the (capped) name list for *file*.

    Resolves *file* against *workspace*, runs ``pyrocq.toc`` (cached) under
    the pyrocq lock, and returns an :class:`_AvailableInFile` with
    ``names``, ``truncated``, and ``total``.  On any error returns an
    empty result (``names=[]``, ``truncated=False``, ``total=0``) —
    this is best-effort enrichment that must never break the primary
    failure response.

    *tool* is forwarded to ``_run_with_pyrocq`` so any pyrocq-level failure
    during the toc lookup is attributed to the calling tool in
    ``recent_errors``.  Required (no default) because there is no
    sensible fallback — silently mis-attributing a future caller's
    failure to ``rocq_assumptions`` would be a bug.
    """
    try:
        resolved = _server._resolve_file_in_workspace(file, workspace)
    except (ValueError, FileNotFoundError, OSError):
        return _AvailableInFile([], False, 0)

    def _do_toc(pyrocq: Any) -> list[str]:
        return _toc_names_cached(pyrocq, resolved)

    try:
        names = await _server._run_with_pyrocq(
            _do_toc,
            lifespan_state,
            tool,
        )
    except Exception:
        return _AvailableInFile([], False, 0)
    if not isinstance(names, list):
        # _run_with_pyrocq returns a failure dict on errors; treat as empty.
        return _AvailableInFile([], False, 0)
    total = len(names)
    capped, truncated = _truncate_names(names)
    return _AvailableInFile(capped, truncated, total)


async def run_toc(
    file: str,
    workspace: str,
    lifespan_state: dict[str, Any],
    *,
    timeout: float | None = None,
) -> dict[str, Any]:
    """Core implementation of rocq_toc (testable without FastMCP Context).

    ``timeout`` (when not ``None``) is forwarded to :func:`_run_with_pyrocq`;
    otherwise the helper falls back to ``lifespan_state["pyrocq_timeout"]``.
    Caller (the MCP wrapper) is expected to apply ``ROCQ_QUERY_TIMEOUT_CAP``.
    """
    # Path traversal + existence check (before entering thread)
    try:
        file_path = _server._resolve_file_in_workspace(file, workspace)
    except (ValueError, FileNotFoundError) as e:
        return _server._fail(lifespan_state, "rocq_toc", str(e))

    def _do_toc(pyrocq: Any) -> dict[str, Any]:
        _server._set_workspace_if_needed(pyrocq, workspace, lifespan_state)
        toc_result = pyrocq.toc(file_path, timeout=_server.doc_budget())

        # Format the result as readable text
        lines: list[str] = [f"File: {file}"]
        if toc_result:
            for _section_name, elements in toc_result:
                lines.extend(_format_toc_elements(elements))

        output = "\n".join(lines)
        if len(output) > _MAX_QUERY_OUTPUT:
            output = (
                output[:_MAX_QUERY_OUTPUT]
                + f"\n... (truncated, {len(output)} total chars)"
            )
        resp: dict[str, Any] = {
            "success": True,
            "output": output or f"File: {file}\n  (empty)",
        }
        # The errors of the whole file (toc has just checked all of it, so
        # the state at its end is cheap).
        try:
            end = pyrocq.get_state_at_pos(
                file_path, 10**9, 0, timeout=_server.doc_budget()
            )
        except Exception:
            end = None
        _attach_file_diagnostics(resp, end)
        _release_now(pyrocq, [end])
        return resp

    return await _server._run_with_pyrocq(
        _do_toc,
        lifespan_state,
        "rocq_toc",
        timeout=timeout,
    )


# ---------------------------------------------------------------------------
# Tool: rocq_start
# ---------------------------------------------------------------------------

_MAX_STEP_MULTI_TACTICS = 20


_MAX_FILE_DIAGNOSTICS = 5
_MAX_DIAGNOSTIC_CHARS = 500


def _attach_file_diagnostics(resp: dict[str, Any], state: Any) -> None:
    """Attach ``file_diagnostics``: the errors pyrocq found in the file
    before *state* (it carries on after each one, so a "successful" state
    can sit in a partly broken file: a failed ``Require`` or ``Definition``
    above it).  0-based ``line`` / ``character``; at most
    ``_MAX_FILE_DIAGNOSTICS`` entries, messages capped.  Absent when there
    is none."""
    diags = list(getattr(state, "diagnostics", None) or [])
    if not diags:
        return
    entries = []
    for d in diags[:_MAX_FILE_DIAGNOSTICS]:
        message = d.message
        if len(message) > _MAX_DIAGNOSTIC_CHARS:
            message = message[:_MAX_DIAGNOSTIC_CHARS] + " ..."
        entries.append(
            {
                "line": d.range.start.line,
                "character": d.range.start.character,
                "message": message,
            }
        )
    resp["file_diagnostics"] = entries
    if len(diags) > _MAX_FILE_DIAGNOSTICS:
        resp["file_diagnostics_truncated"] = len(diags)


def _build_position_start_result(
    pyrocq: Any,
    *,
    file: str,
    resolved_file: str,
    workspace: str,
    lifespan_state: dict[str, Any],
    line: int,
    character: int,
    track_staleness: bool = True,
) -> dict[str, Any]:
    """Return the rocq_start-style payload for a position-based state.

    ``line`` / ``character`` are 0-indexed.  pyrocq rounds the cursor
    forward through the sentence it lies in: a cursor on any character
    of a sentence (first letter through terminating period) yields the
    state AFTER that sentence; a cursor in the whitespace before a
    sentence yields the state BEFORE it.  See ``rocq_start`` for the
    full rule.
    """
    _server._set_workspace_if_needed(pyrocq, workspace, lifespan_state)
    state = pyrocq.get_state_at_pos(
        resolved_file, line, character, timeout=_server.doc_budget()
    )

    file_mtime: float | None = None
    tracked_file: str | None = None
    if track_staleness:
        try:
            file_mtime = os.path.getmtime(resolved_file)
        except OSError:
            file_mtime = None
        tracked_file = resolved_file

    theorem = f"@pos({line},{character})"
    state_id = _state_add(
        state=state,
        file=file,
        theorem=theorem,
        workspace=workspace,
        parent_id=None,
        tactic=None,
        step=0,
        file_mtime=file_mtime,
        resolved_file=tracked_file,
        vo_epoch=_server._current_vo_epoch(lifespan_state, workspace),
    )
    goals, focus_depth = _try_get_goals_with_depth(pyrocq, state)
    result: dict[str, Any] = {
        "success": True,
        "state_id": state_id,
        "goals": goals or "",
        "file": file,
        "theorem": theorem,
        "proof_finished": getattr(state, "proof_finished", False),
    }
    if focus_depth is not None:
        result["focus_depth"] = focus_depth
    _attach_file_diagnostics(result, state)
    return result


def _build_theorem_start_result(
    pyrocq: Any,
    *,
    file: str,
    resolved_file: str,
    theorem: str,
    workspace: str,
    lifespan_state: dict[str, Any],
) -> dict[str, Any]:
    """Return the rocq_start-style payload for a theorem-based state."""
    _server._set_workspace_if_needed(pyrocq, workspace, lifespan_state)
    try:
        state = pyrocq.start(resolved_file, theorem, timeout=_server.doc_budget())
    except Exception as e:
        # Best-effort enrichment: when pyrocq reports that ``theorem`` does
        # not exist in *file* (THEOREM_NOT_FOUND), attach the file's symbol
        # list so the agent can fuzzy-match without a separate tool call.
        # Any other error (a Rocq error while processing the file, a client
        # timeout, a dead pyrocq-server, ...) is re-raised so
        # ``_run_with_pyrocq`` classifies it like on the by-position and
        # preamble paths, keeping the real message (and reporting
        # ``pyrocq_restarted=True`` when pyrocq died).
        if (
            _RocqError is not None
            and isinstance(e, _RocqError)
            and e.code == _THEOREM_NOT_FOUND
        ):
            if not _server._pyrocq_alive(lifespan_state.get("pyrocq_client")):
                raise
            try:
                all_names = _toc_names_cached(pyrocq, resolved_file)
                capped, truncated = _truncate_names(all_names)
                avail = _AvailableInFile(capped, truncated, len(all_names))
            except Exception:
                avail = _AvailableInFile([], False, 0)
            resp: dict[str, Any] = {
                "success": False,
                "error": e.message,
                "reason": "not_found",
            }
            _attach_available_in_file(resp, avail)
            _server._record_error(
                lifespan_state, "rocq_start", e.message, reason="not_found"
            )
            return resp
        raise
    # Capture mtime after pyrocq.start to avoid TOCTOU gap.
    try:
        file_mtime: float | None = os.path.getmtime(resolved_file)
    except OSError:
        file_mtime = None
    state_id = _state_add(
        state=state,
        file=file,
        theorem=theorem,
        workspace=workspace,
        parent_id=None,
        tactic=None,
        step=0,
        file_mtime=file_mtime,
        resolved_file=resolved_file,
        vo_epoch=_server._current_vo_epoch(lifespan_state, workspace),
    )
    goals, focus_depth = _try_get_goals_with_depth(pyrocq, state)
    result: dict[str, Any] = {
        "success": True,
        "state_id": state_id,
        "goals": goals or "",
        "file": file,
        "theorem": theorem,
        "proof_finished": getattr(state, "proof_finished", False),
    }
    if focus_depth is not None:
        result["focus_depth"] = focus_depth
    _attach_file_diagnostics(result, state)
    return result


def _build_preamble_start_result(
    pyrocq: Any,
    *,
    preamble: str,
    workspace: str,
    lifespan_state: dict[str, Any],
) -> dict[str, Any]:
    """Return the rocq_start-style payload for a preamble-based state."""
    preamble_cmds = _split_rocq_sentences(preamble) if preamble.strip() else []
    # The epoch is read before the state is obtained: the import cache asks
    # pyrocq-server again, so the state reflects at least this epoch's .vo
    # files.
    vo_epoch = _server._current_vo_epoch(lifespan_state, workspace)
    import_state = _get_or_create_import_state(
        pyrocq, workspace, preamble_cmds, lifespan_state
    )
    state_id = _state_add(
        state=import_state,
        file="<preamble>",
        theorem="<preamble>",
        workspace=workspace,
        parent_id=None,
        tactic=None,
        step=0,
        vo_epoch=vo_epoch,
    )
    return {
        "success": True,
        "state_id": state_id,
        "goals": "",
        "file": "<preamble>",
        "theorem": "<preamble>",
        "proof_finished": getattr(import_state, "proof_finished", False),
    }


async def capture_position_state(
    *,
    file: str,
    resolved_file: str,
    workspace: str,
    lifespan_state: dict[str, Any],
    line: int,
    character: int,
    tool: str,
    track_staleness: bool = True,
    timeout: float | None = None,
) -> dict[str, Any]:
    """Capture a position-based proof state via the async PYROCQ helper.

    *tool* is forwarded to ``_run_with_pyrocq`` as both the canonical tool
    name in user-facing error messages and the ``tool`` field on
    ``recent_errors`` entries.  Pass the public MCP tool name of the
    caller (e.g. ``"rocq_compile"`` for state capture from a rocq c error
    position).

    ``timeout`` (seconds) is forwarded to ``_run_with_pyrocq``; when ``None``
    the lifespan default is used.
    """

    def _execute(pyrocq: Any) -> dict[str, Any]:
        return _build_position_start_result(
            pyrocq,
            file=file,
            resolved_file=resolved_file,
            workspace=workspace,
            lifespan_state=lifespan_state,
            line=line,
            character=character,
            track_staleness=track_staleness,
        )

    return await _server._run_with_pyrocq(
        _execute,
        lifespan_state,
        tool,
        timeout=timeout,
    )


async def run_start(
    file: str,
    theorem: str,
    workspace: str,
    lifespan_state: dict[str, Any],
    line: int | None = None,
    character: int | None = None,
    preamble: str = "",
    force_restart: bool = False,
    timeout: float | None = None,
) -> dict[str, Any]:
    """Open a proof context and return a state_id.

    Three start modes (precedence: theorem > position > preamble):
    1. By theorem: file + theorem -> pyrocq.start()
    2. By position: file + line + character -> pyrocq.get_state_at_pos()
    3. From imports: preamble -> _get_or_create_import_state()

    If force_restart is True, kill the current PYROCQ process and clear
    all cached state before starting the new session.
    """
    # Mode detection
    _start_by_theorem = bool(file and theorem)
    _start_by_pos = bool(
        file and not theorem and line is not None and character is not None
    )
    _start_by_preamble = bool(
        not file and not theorem and preamble and preamble.strip()
    )

    if not (_start_by_theorem or _start_by_pos or _start_by_preamble):
        return _server._fail(
            lifespan_state,
            "rocq_start",
            (
                "No valid start mode. Provide file+theorem, "
                "file+line+character, or preamble."
            ),
        )

    if _start_by_pos:
        if not (0 <= line <= _MAX_LINE_CHAR_RANGE) or not (
            0 <= character <= _MAX_LINE_CHAR_RANGE
        ):
            return _server._fail(
                lifespan_state,
                "rocq_start",
                f"line and character must be in range [0, {_MAX_LINE_CHAR_RANGE}].",
            )

    # Path traversal + existence check (early validation before entering thread)
    resolved_file: str = ""
    if _start_by_theorem or _start_by_pos:
        try:
            resolved_file = _server._resolve_file_in_workspace(file, workspace)
        except (ValueError, FileNotFoundError) as e:
            return _server._fail(lifespan_state, "rocq_start", str(e))

    # Forbidden commands check for preamble
    if _start_by_preamble:
        forbidden = _check_forbidden_commands(preamble)
        if forbidden:
            return _server._fail(lifespan_state, "rocq_start", forbidden)

    def _execute(pyrocq: Any) -> dict[str, Any]:
        if _start_by_theorem:
            return _build_theorem_start_result(
                pyrocq,
                file=file,
                resolved_file=resolved_file,
                theorem=theorem,
                workspace=workspace,
                lifespan_state=lifespan_state,
            )
        if _start_by_pos:
            return _build_position_start_result(
                pyrocq,
                file=file,
                resolved_file=resolved_file,
                workspace=workspace,
                lifespan_state=lifespan_state,
                line=line,
                character=character,
            )
        return _build_preamble_start_result(
            pyrocq,
            preamble=preamble,
            workspace=workspace,
            lifespan_state=lifespan_state,
        )

    if force_restart:
        _server._invalidate_pyrocq(lifespan_state)

    return await _server._run_with_pyrocq(
        _execute,
        lifespan_state,
        "rocq_start",
        timeout=timeout,
    )


# ---------------------------------------------------------------------------
# Tool: rocq_check
# ---------------------------------------------------------------------------


def _command_failure_reason(code: int) -> str:
    """The ``reason`` of a command that pyrocq-server (still alive) refused."""
    from pyrocq import TIMEOUT

    if code == TIMEOUT:
        return "timeout"  # out of the call's budget, not rejected by Rocq
    if code == _server._PYROCQ_MEMORY_LIMIT:
        return "memory_exhausted"
    return "tactic_failed"


def _run_one_check_command(
    pyrocq: Any,
    state: Any,
    cmd: str,
    *,
    entry: _StateEntry,
    prev_state_id: int,
    command_index: int,
    timeout: float,
    include_warnings: bool,
    feedback_pairs: list[list[str]],
    total_feedback_size: int,
    stale_warning: str | None,
    lifespan_state: dict[str, Any],
) -> tuple[Any, int, list[str] | None, dict[str, Any] | None]:
    """Run one ``run_check`` command and report its outcome.

    Returns ``(new_state, new_state_id, feedback_entry, failure_dict)``.
    On success ``failure_dict`` is ``None`` and ``feedback_entry`` is
    either the ``[cmd, fb_text]`` pair to append (when feedback was
    produced and the budget allows) or ``None``.  On a tactic-level
    failure ``failure_dict`` is the fully assembled envelope ready for
    the driver to return verbatim, ``new_state`` is the pre-call
    ``state`` and ``new_state_id`` is ``prev_state_id``.  When the pyrocq
    process itself died the underlying :class:`RocqError` is
    re-raised so ``_run_with_pyrocq`` can surface ``pyrocq_restarted=True``;
    so is a client-side timeout (``CLIENT_TIMEOUT``), reported as
    ``reason="timeout"``.
    """
    from pyrocq import CLIENT_TIMEOUT, RocqError

    try:
        # pyrocq bounds the run of any text (bullets included) inside
        # Rocq, with a float budget in seconds: what is left of the call's.
        new_state = pyrocq.run(state, cmd, timeout=timeout)

        feedback_entry: list[str] | None = None
        if total_feedback_size < _MAX_TOTAL_FEEDBACK:
            fb_text = _extract_feedback(new_state, include_warnings=include_warnings)
            if fb_text is not None:
                feedback_entry = [cmd, fb_text]

        new_state_id = _state_add(
            state=new_state,
            file=entry.file,
            theorem=entry.theorem,
            workspace=entry.workspace,
            parent_id=prev_state_id,
            tactic=cmd,
            step=entry.step + command_index + 1,
            file_mtime=entry.file_mtime,
            resolved_file=entry.resolved_file,
            # Inherit the lineage epoch (fallback if the immediate parent was
            # evicted); _state_add still prefers the live parent's value.
            vo_epoch=entry.vo_epoch,
        )
        return new_state, new_state_id, feedback_entry, None
    except RocqError as e:
        # A dead pyrocq, or a client-side timeout (pyrocq-server still busy
        # with the command), is not a tactic failure: re-raise so
        # ``_run_with_pyrocq`` reports it (pyrocq_restarted / timeout).
        if e.code == CLIENT_TIMEOUT or not _server._pyrocq_alive(
            lifespan_state.get("pyrocq_client")
        ):
            raise
        # A command over pyrocq-server's memory limit is not rejected by
        # Rocq: say so, but keep the partial results like a tactic failure.
        reason = _command_failure_reason(e.code)
        _server._record_error(lifespan_state, "rocq_check", e.message, reason=reason)
        failure = _build_check_failure_dict(
            reason=reason,
            error_message=e.message,
            failed_command=cmd,
            command_index=command_index,
            last_valid_state_id=prev_state_id,
            goals_at_failure=_try_get_goals(pyrocq, state),
            feedback_pairs=feedback_pairs,
            stale_warning=stale_warning,
        )
        return state, prev_state_id, None, failure


def _build_check_failure_dict(
    *,
    reason: str = "tactic_failed",
    error_message: str,
    failed_command: str,
    command_index: int,
    last_valid_state_id: int | None,
    goals_at_failure: str | None,
    feedback_pairs: list[list[str]],
    stale_warning: str | None,
) -> dict[str, Any]:
    """Assemble the result dict for a mid-batch ``run_check`` failure.

    Tags ``reason="tactic_failed"`` so the unified envelope is consistent:
    agents can programmatically distinguish "your tactic was rejected by
    Coq" from a transport-level ``"crashed"`` (pyrocq died) or ``"timeout"``.
    """
    result: dict[str, Any] = {
        "success": False,
        "reason": reason,
        "error": error_message,
        "failed_command": failed_command,
        "command_index": command_index,
        "commands_run": command_index,
        "last_valid_state_id": last_valid_state_id,
        "goals_at_failure": goals_at_failure,
    }
    if feedback_pairs:
        result["feedback"] = feedback_pairs
    if stale_warning:
        result["stale_warning"] = stale_warning
    if last_valid_state_id is not None:
        result["hint"] = (
            f"Use rocq_check(body='...', from_state={last_valid_state_id}) "
            f"or rocq_step_multi(tactics=[...], from_state={last_valid_state_id})."
        )
    return result


def _build_check_success_dict(
    *,
    goals_text: str,
    proof_finished: bool,
    commands_run: int,
    check_time_ms: int,
    state_id: int,
    from_state_id: int,
    feedback_pairs: list[list[str]],
    stale_warning: str | None,
    complete: Any,
) -> dict[str, Any]:
    """Assemble the result dict for a successful ``run_check`` batch."""
    result: dict[str, Any] = {
        "success": True,
        "goals": goals_text or "No goals remaining.",
        "proof_finished": proof_finished,
        "commands_run": commands_run,
        "check_time_ms": check_time_ms,
        "state_id": state_id,
        "from_state_id": from_state_id,
    }
    if feedback_pairs:
        result["feedback"] = feedback_pairs
    if stale_warning:
        result["stale_warning"] = stale_warning
    if complete and complete.shelf:
        result["shelved_goals"] = len(complete.shelf)
    if complete and complete.given_up:
        result["given_up_goals"] = len(complete.given_up)
    depth = _focus_depth(complete)
    if depth is not None:
        result["focus_depth"] = depth
    if proof_finished and state_id is not None:
        path = _reconstruct_tactic_path(state_id)
        if path.status == "complete":
            if path.tactics:
                result["proof_tactics"] = path.tactics
            result["proof_hint"] = (
                "Proof complete! Assemble imports + theorem statement "
                "+ Proof. + tactics + Qed. then validate with "
                "rocq_compile and rocq_verify."
            )
        else:
            result["proof_tactics_status"] = path.status
            result["proof_tactics_broken_at"] = path.broken_at
            result["proof_tactics_hint"] = (
                f"Tactic chain unrecoverable ({path.status} at state "
                f"{path.broken_at}). Call rocq_check(from_state="
                f"{state_id}) to commit the proof, or rocq_start to "
                f"restart from a fresh session."
            )
    return result


async def run_check(
    body: str,
    lifespan_state: dict[str, Any],
    from_state: int,
    *,
    timeout: float | None = None,
    include_warnings: bool = True,
) -> dict[str, Any]:
    """Execute commands sequentially from a state.

    One command = step. Multiple commands = batch.
    Returns state_id, goals, proof_finished, and timing info.
    On error mid-batch, returns last_valid_state_id for recovery.

    When ``include_warnings=False``, per-step feedback drops entries at
    LSP Warning severity (level 2) so warning noise does not crowd out
    tool output (Print / Search / vm_compute traces).
    """
    if len(body) > _server.ROCQ_MAX_SOURCE_SIZE:
        return _server._fail(
            lifespan_state,
            "rocq_check",
            (
                f"Body too large ({len(body)} bytes, "
                f"max {_server.ROCQ_MAX_SOURCE_SIZE})."
            ),
        )

    forbidden = _check_forbidden_commands(body)
    if forbidden:
        return _server._fail(lifespan_state, "rocq_check", forbidden)

    commands = _split_rocq_sentences(body) if body.strip() else []

    entry, base_state_id, err = _resolve_check_base_state(from_state)
    if err:
        return _server._fail(lifespan_state, "rocq_check", err)
    assert entry is not None and base_state_id is not None  # err is None here

    # Empty body — return early.
    if not commands:
        return {
            "success": True,
            "commands_run": 0,
            "state_id": base_state_id,
            "from_state_id": base_state_id,
            "goals": "",
            "proof_finished": entry.proof_finished,
            "check_time_ms": 0,
        }

    _timeout: float = (
        timeout
        if timeout is not None and timeout > 0
        else lifespan_state["pyrocq_timeout"]
    )

    # Track progress so partial work survives an asyncio-level timeout.
    partial_state: dict[str, Any] = {"commands_run": 0}

    def _execute(pyrocq: Any) -> dict[str, Any]:
        try:
            import pyrocq as _pyrocq_pkg  # noqa: F401
        except ImportError:
            return {
                "success": False,
                "error": _server._PYROCQ_NOT_INSTALLED_HINT,
            }

        # Re-validate under the lock — pyrocq may have restarted between the
        # outer check and now, invalidating the entry.
        entry_to_use, _re_base_id, re_err = _resolve_check_base_state(base_state_id)
        if re_err or entry_to_use is None:
            return _server._fail(
                lifespan_state,
                "rocq_check",
                re_err or "Internal: state lost.",
            )

        stale_warning = _check_staleness(entry_to_use, lifespan_state)
        start_time = time.monotonic()
        deadline = start_time + _timeout
        _server._set_workspace_if_needed(pyrocq, entry_to_use.workspace, lifespan_state)

        state = entry_to_use.state
        prev_state_id = base_state_id
        feedback_pairs: list[list[str]] = []
        total_feedback_size = 0

        for i, cmd in enumerate(commands):
            new_state, new_state_id, feedback_entry, failure = _run_one_check_command(
                pyrocq,
                state,
                cmd,
                entry=entry_to_use,
                prev_state_id=prev_state_id,
                command_index=i,
                # Each command gets the rest of the budget, not a fixed share:
                # one slow command among many quick ones must not time out.
                timeout=max(0.1, deadline - time.monotonic()),
                include_warnings=include_warnings,
                feedback_pairs=feedback_pairs,
                total_feedback_size=total_feedback_size,
                stale_warning=stale_warning,
                lifespan_state=lifespan_state,
            )
            if failure is not None:
                return failure
            if feedback_entry is not None:
                feedback_pairs.append(feedback_entry)
                total_feedback_size += len(feedback_entry[1])
            state = new_state
            prev_state_id = new_state_id
            partial_state["commands_run"] = i + 1
            partial_state["last_valid_state_id"] = new_state_id

        elapsed = time.monotonic() - start_time

        try:
            complete = pyrocq.complete_goals(state)
            goals_list = complete.goals if complete else []
            goals_text = _format_goals(goals_list)
        except Exception:
            goals_text = "(goals unavailable)"
            complete = None

        return _build_check_success_dict(
            goals_text=goals_text,
            proof_finished=state.proof_finished,
            commands_run=len(commands),
            check_time_ms=int(elapsed * 1000),
            state_id=prev_state_id,
            from_state_id=base_state_id,
            feedback_pairs=feedback_pairs,
            stale_warning=stale_warning,
            complete=complete,
        )

    # Two-tier timeout: pyrocq-server stops the commands after _timeout, the
    # hard timeout (which kills it) comes only after a grace period.
    hard_timeout = _compute_hard_timeout(_timeout)

    return await _server._run_with_pyrocq(
        _execute,
        lifespan_state,
        "rocq_check",
        timeout=float(hard_timeout),
        partial_state=partial_state,
    )


# ---------------------------------------------------------------------------
# Tool: rocq_step_multi (with from_state support)
# ---------------------------------------------------------------------------


async def run_step_multi(
    tactics: list[str],
    lifespan_state: dict[str, Any],
    from_state: int,
    *,
    include_warnings: bool = True,
    timeout: float | None = None,
) -> dict[str, Any]:
    """Core implementation of rocq_step_multi (testable without FastMCP Context).

    Supports ``from_state`` to try tactics from a specific state.
    Results are ephemeral — commit with ``rocq_check(body=..., from_state=...)``.

    When ``include_warnings=False``, per-tactic feedback drops entries at
    LSP Warning severity (level 2).
    """
    # Validate each tactic up front
    if len(tactics) > _MAX_STEP_MULTI_TACTICS:
        return _server._fail(
            lifespan_state,
            "rocq_step_multi",
            (
                f"Too many tactics: {len(tactics)} "
                f"exceeds maximum of {_MAX_STEP_MULTI_TACTICS}."
            ),
        )

    for tac in tactics:
        forbidden = _check_forbidden_commands(tac)
        if forbidden:
            return _server._fail(
                lifespan_state,
                "rocq_step_multi",
                f"Forbidden in tactic {tac!r}: {forbidden}",
            )

    _timeout: float = (
        timeout
        if timeout is not None and timeout > 0
        else lifespan_state["pyrocq_timeout"]
    )
    hard_timeout = _compute_hard_timeout(_timeout)

    # Quick pre-check to avoid acquiring lock for invalid states.
    # Re-validated inside _execute (state may be invalidated between checks).
    _, _, err = _resolve_check_base_state(from_state)
    if err:
        return _server._fail(lifespan_state, "rocq_step_multi", err)

    # Shared list so partial results survive a timeout via partial_state
    partial_state: dict[str, Any] = {"partial_results": []}

    def _execute(pyrocq: Any) -> dict[str, Any]:
        try:
            from pyrocq import CLIENT_TIMEOUT, RocqError
        except ImportError:
            return {
                "success": False,
                "error": _server._PYROCQ_NOT_INSTALLED_HINT,
            }

        # Re-validate under lock — pyrocq may have restarted since the outer check.
        entry_to_use, base_state_id, err = _resolve_check_base_state(from_state)
        if err or entry_to_use is None:
            return _server._fail(
                lifespan_state,
                "rocq_step_multi",
                err or "Internal: state lost.",
            )

        _server._set_workspace_if_needed(pyrocq, entry_to_use.workspace, lifespan_state)
        parent_state = entry_to_use.state

        # Check for file staleness (non-blocking warning)
        stale_warning = _check_staleness(entry_to_use, lifespan_state)

        total_feedback_size = 0

        explored: list[Any] = []  # states of successful tactics, stored nowhere
        deadline = time.monotonic() + _timeout
        for i, tactic in enumerate(tactics):
            tac = tactic.strip()
            # Focus/bullet tokens ({, }, -, +, * runs) must stay bare:
            # Rocq rejects a trailing dot (e.g. "-." is a syntax error).
            if not _is_focus_token(tac) and not tac.endswith("."):
                tac += "."

            # The tactics are alternatives: each gets an equal share of what
            # is left, so time quick tactics leave unused goes to a slow one,
            # but a diverging tactic cannot starve the ones after it.
            tac_rocq_timeout = max(
                0.1, (deadline - time.monotonic()) / (len(tactics) - i)
            )

            entry_dict: dict[str, Any] = {"tactic": tac}
            try:
                new_state = pyrocq.run(parent_state, tac, timeout=tac_rocq_timeout)
                explored.append(new_state)

                # Collect per-tactic feedback if any.
                if total_feedback_size < _MAX_TOTAL_FEEDBACK:
                    fb_text = _extract_feedback(
                        new_state, include_warnings=include_warnings
                    )
                    if fb_text is not None:
                        entry_dict["feedback"] = fb_text
                        total_feedback_size += len(fb_text)

                complete = pyrocq.complete_goals(new_state)
                goals_list = complete.goals if complete else []

                goals_text = _format_goals(goals_list)
                entry_dict["success"] = True
                entry_dict["goals"] = goals_text or "No goals remaining."
                entry_dict["proof_finished"] = new_state.proof_finished
                if complete and complete.shelf:
                    entry_dict["shelved_goals"] = len(complete.shelf)
                if complete and complete.given_up:
                    entry_dict["given_up_goals"] = len(complete.given_up)
                depth = _focus_depth(complete)
                if depth is not None:
                    entry_dict["focus_depth"] = depth
            except RocqError as e:
                # If pyrocq died, or the client timed out waiting for it
                # (pyrocq-server still busy), re-raise so the outer handler
                # reports pyrocq_restarted / reason="timeout".
                if e.code == CLIENT_TIMEOUT or not _server._pyrocq_alive(
                    lifespan_state.get("pyrocq_client")
                ):
                    raise
                # Tag the same reason rocq_check uses for mid-batch
                # failures so an agent dispatcher can treat per-tactic
                # entries with a uniform key.  The tactic was rejected
                # by Coq (live RocqError, pyrocq still alive) — not a
                # transport-level crash.
                entry_dict["success"] = False
                entry_dict["reason"] = _command_failure_reason(e.code)
                entry_dict["error"] = e.message

            partial_state["partial_results"].append(entry_dict)

        # Read-only exploration — do NOT update state table; release the
        # explored states on pyrocq-server.
        _release_now(pyrocq, explored)
        resp: dict[str, Any] = {
            "success": True,
            "results": list(partial_state["partial_results"]),
        }
        if base_state_id is not None:
            resp["from_state_id"] = base_state_id
        if stale_warning:
            resp["stale_warning"] = stale_warning
        return resp

    return await _server._run_with_pyrocq(
        _execute,
        lifespan_state,
        "rocq_step_multi",
        timeout=hard_timeout,
        partial_state=partial_state,
    )
