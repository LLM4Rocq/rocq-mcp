"""Compile-error-state orchestration.

Wraps the compiler-only ``run_compile`` / ``run_compile_file`` from
:mod:`rocq_mcp.compile` with best-effort pyrocq proof-state capture at the
error position.  Lives in its own module (not in ``compile.py``) so
that ``compile.py`` stays free of any pyrocq dependency for its
core operation.
"""

from __future__ import annotations

import os
import tempfile
from pathlib import Path
from typing import Any, Literal, TypedDict

import rocq_mcp.server as _server
from rocq_mcp.compile import (
    _PROOF_FILE_LABEL,
    _first_error_from_positions,
    run_compile,
    run_compile_file,
)

# Cap on how long enrichment may spend per call.  Rocq c has already returned
# the basic error by the time we reach this code, so a stuck pyrocq must not
# silently steal more than this from the agent.
_ENRICHMENT_TIMEOUT_CAP: float = float(
    os.environ.get("ROCQ_ENRICHMENT_TIMEOUT_CAP", "5.0")
)

# Status enum for proof-state capture on compile errors.  Used as the
# value type of the ``state_capture_status`` key returned by the
# ``run_compile_*_with_state`` orchestrators.  A subset
# (``"timeout"``, ``"crashed"``, ``"lock_contended"``, ``"unavailable"``)
# is also produced inside ``_run_with_pyrocq`` under the dict key
# ``"reason"``; the remaining values (``"ok"``, ``"outside_proof"``,
# ``"no_position"``) are derived in the orchestrator.
_StateCaptureStatus = Literal[
    "ok",
    "outside_proof",
    "timeout",
    "crashed",
    "memory_exhausted",
    "unavailable",
    "lock_contended",
    "no_position",
]


class _CaptureResult(TypedDict):
    """Return shape of :func:`_capture_compile_error_state`."""

    status: _StateCaptureStatus
    state: dict[str, Any] | None


async def _capture_compile_error_state(
    source: str,
    workspace: str,
    lifespan_state: dict[str, Any],
    *,
    line: int,
    character: int,
    file_label: str,
    parent_tool: str,
    resolved_file: str | None = None,
    timeout: float | None = None,
) -> _CaptureResult:
    """Best-effort pyrocq lookup of the proof state at a compile error.

    Returns a :class:`_CaptureResult` ``{"status": <_StateCaptureStatus>,
    "state": <dict|None>}``.  ``state`` is the captured state dict on
    ``"ok"`` / ``"outside_proof"``, ``None`` otherwise.
    """
    # Function-body import: serves two purposes.  (1) Tests monkeypatch
    # ``capture_position_state`` on ``rocq_mcp.interactive`` and need a
    # fresh attribute lookup each call — a module-level import would
    # freeze the reference at load time and bypass the monkeypatch.
    # (2) The ``except ImportError`` branch is exercised by
    # ``test_status_unavailable_when_import_fails`` (simulating an
    # interactive-module load failure) and surfaces ``"unavailable"``
    # gracefully instead of crashing the enrichment path.
    try:
        from rocq_mcp.interactive import _state_remove, capture_position_state
    except ImportError:
        return {"status": "unavailable", "state": None}

    lookup_file = resolved_file
    temp_path: str | None = None

    if lookup_file is None:
        ws = Path(workspace).resolve()
        try:
            with tempfile.NamedTemporaryFile(
                suffix=".v",
                mode="w",
                delete=False,
                dir=str(ws),
            ) as f:
                f.write(source)
                f.flush()
                temp_path = f.name
        except OSError:
            # Workspace I/O failure (no pyrocq involvement). We collapse this
            # into "crashed" -- our catch-all for "enrichment couldn't run"
            # -- since we don't currently distinguish pre-pyrocq failures from
            # real pyrocq crashes.
            return {"status": "crashed", "state": None}
        lookup_file = temp_path

    try:
        try:
            state_result = await capture_position_state(
                file=file_label,
                resolved_file=lookup_file,
                workspace=workspace,
                lifespan_state=lifespan_state,
                line=line,
                character=character,
                tool=parent_tool,
                track_staleness=resolved_file is not None,
                timeout=timeout,
            )
        except Exception:
            # RocqError (or any other exception) escaping capture_position_state
            # is treated as a crash so the caller can surface ``state_capture_status``.
            return {"status": "crashed", "state": None}
    finally:
        if temp_path is not None:
            _server._cleanup_compiler_artifacts(temp_path)

    if not isinstance(state_result, dict):
        return {"status": "crashed", "state": None}

    if not state_result.get("success"):
        reason = state_result.get("reason", "crashed")
        if reason not in _server._PYROCQ_SIDE_FAILURE_REASONS:
            reason = "crashed"
        return {"status": reason, "state": None}

    goals = state_result.get("goals", "")
    proof_finished = state_result.get("proof_finished", False)
    if not goals or proof_finished:
        _state_remove(state_result["state_id"])
        return {"status": "outside_proof", "state": None}
    return {"status": "ok", "state": state_result}


def _merge_compile_error_state(
    result_dict: dict[str, Any],
    state_result: dict[str, Any],
) -> dict[str, Any]:
    """Attach captured proof-state fields to a compile failure result.

    Only called when ``state_capture_status == "ok"``: the captured state
    is actionable (``goals`` non-empty AND not ``proof_finished``), so we
    always merge the state fields and rewrite the hint to point at
    ``rocq_check(from_state=...)``.
    """
    for key in ("state_id", "goals", "file", "theorem", "proof_finished"):
        result_dict[key] = state_result[key]
    result_dict["hint"] = (
        "Interactive proof state captured at the error position. "
        f"Use rocq_check(from_state={state_result['state_id']}) or "
        f"rocq_step_multi(from_state={state_result['state_id']}) "
        "to explore fixes."
    )
    return result_dict


def _enrichment_timeout(lifespan_state: dict[str, Any]) -> float:
    """Per-call enrichment timeout, capped by ``_ENRICHMENT_TIMEOUT_CAP``."""
    pyrocq_timeout = lifespan_state.get("pyrocq_timeout", _server.ROCQ_PYROCQ_TIMEOUT)
    return min(float(pyrocq_timeout), _ENRICHMENT_TIMEOUT_CAP)


async def _enrich_compile_failure(
    result: dict[str, Any],
    *,
    source: str,
    workspace: str,
    lifespan_state: dict[str, Any],
    file_label: str,
    parent_tool: str,
    resolved_file: str | None = None,
) -> dict[str, Any]:
    """Apply state-capture enrichment to a failed compile result.

    Mutates *result* in place and returns it.  Sets ``state_capture_status``
    (a :data:`_StateCaptureStatus`) on every path: ``"no_position"`` when
    there is no usable error position, otherwise the status returned by
    :func:`_capture_compile_error_state`.

    *parent_tool* is the public MCP tool name of the calling tool
    (``"rocq_compile"`` or ``"rocq_compile_file"``); it is forwarded to
    ``_run_with_pyrocq`` so any pyrocq-level failure during enrichment is
    attributed to the right tool in ``recent_errors``.

    The caller is responsible for the mode-specific short-circuits
    (``lifespan_state is None``, ``result.get("success")``, and missing
    ``resolved_file`` in file-path mode).
    """
    if "error_positions" not in result:
        result["state_capture_status"] = "no_position"
        return result

    primary_error = _first_error_from_positions(result["error_positions"])
    if primary_error is None:
        result["state_capture_status"] = "no_position"
        return result

    capture = await _capture_compile_error_state(
        source,
        workspace,
        lifespan_state,
        line=primary_error["line"],
        character=primary_error["character"],
        file_label=file_label,
        parent_tool=parent_tool,
        resolved_file=resolved_file,
        timeout=_enrichment_timeout(lifespan_state),
    )
    result["state_capture_status"] = capture["status"]
    state_result = capture["state"]
    if state_result is None or capture["status"] != "ok":
        return result
    return _merge_compile_error_state(result, state_result)


async def run_compile_with_state(
    source: str,
    workspace: str,
    timeout: int,
    include_warnings: bool = True,
    lifespan_state: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Async wrapper for run_compile that enriches failures with the proof state."""
    result = run_compile(source, workspace, timeout, include_warnings)
    if lifespan_state is None:
        return result
    if result.get("success"):
        return result
    # Record the compiler-level failure with the response's own reason
    # (validation, compile_error, or timeout) before optional pyrocq
    # enrichment.  Falls back to "compile_error" when the helper
    # couldn't classify (defensive — should not happen post-fix).
    _server._record_error(
        lifespan_state,
        "rocq_compile",
        result.get("error", ""),
        reason=str(result.get("reason") or "compile_error"),
    )
    return await _enrich_compile_failure(
        result,
        source=source,
        workspace=workspace,
        lifespan_state=lifespan_state,
        file_label=_PROOF_FILE_LABEL,
        parent_tool="rocq_compile",
    )


async def run_compile_file_with_state(
    file: str,
    workspace: str,
    timeout: int,
    include_warnings: bool = True,
    lifespan_state: dict[str, Any] | None = None,
    keep_vo: bool = False,
    mode: str = "full",
    timing: bool = False,
) -> dict[str, Any]:
    """Async wrapper for run_compile_file that enriches failures with the proof state.

    *keep_vo* is forwarded to :func:`run_compile_file` to preserve the
    ``.vo``/``.vok``/``.vos`` outputs after a successful (or failed) rocq c run.

    *mode* is forwarded to :func:`run_compile_file`.  ``"vos"`` selects the
    fast statements-only pre-pass; see ``rocq_compile_file`` for details.
    ``"check"`` checks the file with pyrocq-server instead (see
    :func:`rocq_mcp.interactive.run_check_file`): no rocq c, no ``.vo``.

    *timing* is forwarded to :func:`run_compile_file` so the response
    gains a per-sentence ``timing`` field when enabled.
    """
    if mode not in ("full", "vos", "check"):
        return _server._fail(
            None,
            "rocq_compile_file",
            f"Invalid mode {mode!r}: expected 'full', 'vos' or 'check'.",
        )
    try:
        resolved_file = _server._resolve_file_in_workspace(file, workspace)
    except (ValueError, FileNotFoundError):
        resolved_file = None

    if mode == "check":
        if lifespan_state is None:
            return _server._fail(
                None,
                "rocq_compile_file",
                "mode='check' needs the interactive backend (pyrocq-server); "
                "use mode='full'.",
                "unavailable",
            )
        from rocq_mcp.interactive import run_check_file

        result = await run_check_file(file, workspace, timeout, lifespan_state)
        if result.get("success"):
            return result
    else:
        result = run_compile_file(
            file,
            workspace,
            timeout,
            include_warnings,
            keep_vo=keep_vo,
            mode=mode,
            timing=timing,
        )
        if lifespan_state is None or result.get("success"):
            return result

    _server._record_error(
        lifespan_state,
        "rocq_compile_file",
        result.get("error", ""),
        reason=str(result.get("reason") or "compile_error"),
    )
    if mode == "check" and result.get("reason") != "compile_error":
        return result  # timeout, unavailable, ...: nothing to capture
    if resolved_file is None:
        result["state_capture_status"] = "no_position"
        return result
    result = await _enrich_compile_failure(
        result,
        source="",
        workspace=workspace,
        lifespan_state=lifespan_state,
        file_label=file,
        resolved_file=resolved_file,
        parent_tool="rocq_compile_file",
    )
    return result
