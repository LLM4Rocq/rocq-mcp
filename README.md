# rocq-mcp

[![CI](https://img.shields.io/github/actions/workflow/status/LLM4Rocq/rocq-mcp/ci.yml?branch=main&style=for-the-badge)](https://github.com/LLM4Rocq/rocq-mcp/actions/workflows/ci.yml)
[![Python 3.11+](https://img.shields.io/badge/python-3.11+-blue.svg?style=for-the-badge)](https://www.python.org/downloads/)
[![Rocq 9.0–9.3](https://img.shields.io/badge/rocq-9.0--9.3-blue.svg?style=for-the-badge)](https://rocq-prover.org/)
[![OCaml 5.3+](https://img.shields.io/badge/ocaml-5.3+-blue.svg?style=for-the-badge)](https://ocaml.org/)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg?style=for-the-badge)](https://github.com/LLM4Rocq/rocq-mcp/blob/main/LICENSE)

An [MCP](https://modelcontextprotocol.io/) server for [Rocq](https://rocq-prover.org/) (formerly Coq) proof development. It exposes compilation, verification, querying, and interactive tactic stepping as MCP tools, so that LLM agents can write and check Rocq proofs.

- **Eleven MCP tools** backed by [pyrocq](https://github.com/LLM4Rocq/pyrocq) (a light Rocq document manager built on the Rocq API).
- **Interactive tools.** Inspect proof goals, search the environment, step through tactics.
- **Staged verification.** Sandboxed audit of admits, axioms, and statement mismatches.
- **State is cached across calls** for fast iteration.

> **A note on this README.** The sections that follow are detailed reference documentation aimed primarily at **AI agents** consuming these tools (and the human operators briefing them).

## Prerequisites

> **OCaml >= 5.3 is required** for the interactive tools: `pyrocq-server` does not build on older switches. If your switch is older, create a new one (`opam switch create rocq ocaml-base-compiler.5.3.0`), or stay on [rocq-mcp 0.3.1](https://github.com/LLM4Rocq/rocq-mcp/releases/tag/0.3.1) (coq-lsp backend).

- **Rocq / Coq** -- `rocq c` must be on your `PATH`. If the workspace contains a `_RocqProject` or `_CoqProject` file, the server parses it for load-path flags (`-Q`, `-R`, `-I`). For **dune projects** (no `_CoqProject` but a `dune-project` file present), the server auto-detects load paths via `dune coq top` — or `dune rocq top` for modern `(using rocq ...)` projects — once per `(coq.theory ...)` / `(rocq.theory ...)` stanza, so multi-theory workspaces resolve cross-theory imports correctly, and writes a `_RocqProject` file in the workspace so that `pyrocq-server` also picks them up. This generated file stays in the workspace and should be added to `.gitignore`. Otherwise it defaults to `-Q <workspace> Test`.
- **pyrocq-server** (from [pyrocq](https://github.com/LLM4Rocq/pyrocq), Rocq 9.0 or later, OCaml >= 5.3) -- **recommended**. Install it with `opam pin add pyrocq https://github.com/LLM4Rocq/pyrocq.git#0.1.1` (the version this rocq-mcp is tested with), in the same opam switch as `rocq c` (so both use the same Rocq). Powers the interactive tools (`rocq_query`, `rocq_assumptions`, `rocq_start`, `rocq_check`, `rocq_step_multi`, `rocq_toc`) and the proof-state enrichment and `mode="check"` of `rocq_compile_file`. Without `pyrocq` you fall back to `rocq c`-only operation: `rocq_compile`, `rocq_compile_file` (first error only, no goals), `rocq_verify`, `rocq_diag` — a substantial reduction in what an agent can do.
- **Python 3.11+**

## Installation

Using [uv](https://docs.astral.sh/uv/):

```bash
# Install (includes the pyrocq client for interactive tools)
uv pip install -e .
```

For development (includes pytest):

```bash
uv pip install -e ".[dev]"
```

## Tools

The server exposes eleven MCP tools:

### Compilation tools (compiler-based; `rocq_compile_file(mode="check")` uses pyrocq-server)

| Tool | Description |
|------|-------------|
| **`rocq_compile`** | Batch-compile Rocq source code via rocq c. Best for checking a finished proof. On error, returns error positions and a `state_capture_status` field; when `pyrocq-server` is available and the failure is inside a proof, also returns a reusable `state_id` and the goals at the error position. For scratch iteration, prefer `rocq_start` + `rocq_check` / `rocq_step_multi` (interactive session keeps imports warm). |
| **`rocq_compile_file`** | Whole-file `rocq c` compile of a `.v` file on disk. Best for finished proofs, axiom audits, and final verification. Preferred over `rocq_compile` for large files (source stays on disk, no full-text transmission over MCP). On error, returns error positions and a `state_capture_status` field; when `pyrocq-server` is available and the failure is inside a proof, also returns a reusable `state_id` and the goals at the error position. Cleans up compilation artifacts but preserves the source file (in a dune project the `.vo` instead goes to `_build/default` and is kept there — see the **Dune projects** callout below). Three opt-in tuning kwargs (`keep_vo`, `mode`, `timing`) — see the **Compile-file options** callout below. `mode="check"` makes an edit-compile loop on a long file incremental. For scratch iteration, prefer `rocq_start` + `rocq_check` / `rocq_step_multi` (interactive session keeps imports warm). |
| **`rocq_verify`** | Verify that a proof actually proves the original statement. Wraps in a `Module M.` sandbox to catch type redefinition, `Admitted`/`Abort`, custom axioms, and statement mismatches. Run after `rocq_compile` or `rocq_compile_file` succeeds. |

### Interactive tools (require `pyrocq-server`)

| Tool | Description |
|------|-------------|
| **`rocq_query`** | Search the Rocq environment — find lemmas, check types, inspect definitions. Three context modes: **preamble** (import commands as a string), **file** (a `.v` file path whose definitions are in scope), or **from_state** (a live `state_id` from a `rocq_check` session — the query sees opened scopes, hypotheses, and local definitions). Use `from_state=<state_id>` to introspect mid-proof without re-specifying preamble. Optional `max_results` parameter limits output for broad searches. Does not modify any proof state. |
| **`rocq_assumptions`** | List the axioms a theorem depends on. Takes a required `file` parameter (path to the `.v` file where the theorem is defined) to set up the full environment. Returns `assumptions: list[str]` of `"name : type"` (kernel names, fully qualified; empty when the theorem is closed under the global context), classified into `admitted`, `classical_axioms` (standard-library axioms: a standard-library prefix and a whitelisted name) and `untrusted` (the file's own axioms, section variables, unsafe flags). Use `rocq_verify` for a sandboxed decision on a candidate proof. |
| **`rocq_start`** | Start an interactive proof session and return proof goals. Errors earlier in the file (e.g. a failed `Require`) are listed in `file_diagnostics`. Three modes: (1) by theorem name, (2) by position — jump to any point in a file to inspect proof goals there (e.g., error positions from `rocq_compile`); cursor rounds forward through the sentence containing it, so a cursor anywhere on a sentence (including its period) yields the state **after** that sentence, and whitespace before a sentence yields the state **before** it (see docstring for the full rule), (3) from imports. Returns a `state_id` for use with `rocq_check` and `rocq_step_multi`. A position start echoes the sentence the state comes after (`state_after`). Like `rocq c -vos`, a start skips the bodies of the `Qed` proofs above its target (`skipped_proofs` counts them; errors in them are not in `file_diagnostics`). A start that spent 1s or more checking the file reports what it checked (`checked`: count, time, slowest sentences); one that ran out of time names the sentence it was checking (`interrupted_at`). Optional `force_restart=True` kills pyrocq and clears the state table — recovery primitive for accumulated RAM bloat, indexing corruption, or a state expiry that repeats after a plain retry (see Concurrency model). |
| **`rocq_check`** | Run proof commands with cached imports — fast iterative checking. **Requires `from_state`** (the `state_id` returned by `rocq_start` or a previous `rocq_check`). On error, returns `last_valid_state_id` for immediate recovery via `rocq_check(from_state=...)` or `rocq_step_multi(from_state=...)`. Includes `stale_warning` if the source file was modified — or a dependency `.vo` it loaded was rebuilt (by the server or not) — since session start. Reports `check_time_ms`, and `command_times_ms` per command for a batch or a failure. A failure may carry `error_span` (the part of the command Rocq blames). |
| **`rocq_step_multi`** | Try multiple tactics at once — find what works without guessing. **Requires `from_state`**. Useful for auto-solving subgoals (pass standard automation tactics) or exploring proof structure. Does not advance the state; commit the winner with `rocq_check`. Max 20 tactics per call. Each result carries `time_ms`. |
| **`rocq_toc`** | Get the structure of a `.v` file: all definitions, lemmas, theorems, and sections as a hierarchical outline. Errors in the file are listed in `file_diagnostics`. Does not require an active session. |

### Diagnostic tools

| Tool | Description |
|------|-------------|
| **`rocq_diag`** | Operational diagnostics: pyrocq health, memory headroom, system load average, recent errors, currently-live proof states. Use after `pyrocq_restarted: True` to diagnose what happened, before a long `vm_compute` to check memory headroom, or **as an orchestrator's monitoring primitive** — call it between sub-agent dispatches to spot shared-pyrocq contention (`live_states[*].file` shows entries from peer callers), accumulating RAM bloat, or a pile-up in `recent_errors`. Does not spawn pyrocq if it is not running; safe to call without `pyrocq` installed. |
| **`rocq_health`** | Toolchain health check: returns `ok` plus the resolved `rocq c` / `pyrocq-server` binary paths and versions. An MCP server inherits its `PATH` / opam environment from whatever launched it (e.g. an `opam exec --switch=<name> -- …` wrapper), which can differ from your interactive shell — so call this first when `rocq c` behaves like a different version than you expect, or when a proof that built before now fails. Read-only; does not spawn pyrocq. (`rocq_diag` is for *runtime* health; `rocq_health` is for *toolchain* health.) |

> **Switch selection:** The server resolves `rocq c` and `pyrocq` from the `PATH` / opam environment of **the process Claude Code (or your MCP client) launched** — *not* from your interactive shell. So the switch is fixed at server-launch time and can silently differ from `opam switch show` in your terminal. Pin it explicitly in the MCP client config, e.g. register the server command as `opam exec --switch=<name> -- uv run --directory <repo> rocq-mcp`, or set `env: { … }` (PATH / OPAM_SWITCH_PREFIX). Call `rocq_health` to see the binaries the server actually resolves. To change the switch, edit the launch command and reconnect the MCP server (`/mcp` → reconnect, or restart the client).

> **Stale file warning:** Interactive sessions (`rocq_start` / `rocq_check` / `rocq_step_multi`) read the `.v` file at session start and do not track subsequent edits. If another process or agent modifies the file while a session is active, the proof state becomes stale and tactics may fail or produce wrong results. In multi-agent setups, **work on a copy of the file** for interactive proving, or restart the session with `rocq_start` after edits. A `stale_warning` field is returned when a file modification is detected. A held `state_id` also freezes its loaded dependency `.vo`s: when one of them is rebuilt — through the server (e.g. `rocq_compile_file`) or outside it (a terminal `rocq c`, `make`, `dune build`) — the session's `stale_warning` fires too, naming the library and the time of the rebuild. `proof_finished` can then diverge from a clean compile, so re-verify with `rocq_compile_file` before trusting it. See also the [Concurrency model](#concurrency-model) section below.

> **Workspace auto-detection:** When a file-accepting tool (`rocq_compile_file`, `rocq_query`, `rocq_assumptions`, `rocq_toc`, `rocq_start`) is called without an explicit `workspace`, the server walks up from the file's directory looking for `_RocqProject`, `_CoqProject`, or `dune-project` markers and uses the directory of the innermost match. Falls back to `ROCQ_WORKSPACE` if no marker is found. Pass `workspace=` explicitly to override (e.g. for monorepos with nested project files).

> **Nested workspaces (interactive tools):** `pyrocq-server` remembers every workspace set during its lifetime, and a file belongs to the **innermost** of them that contains it — not necessarily the `workspace` of the current call. E.g. once any call has used `workspace=/proj/sub`, a later `rocq_start(file="sub/X.v", workspace="/proj")` still processes `X.v` with `/proj/sub`'s project file (the previous coq-lsp backend used the last workspace set). `rocq_compile` / `rocq_compile_file` are not affected (they use the call's `workspace`). To drop the remembered workspaces, restart pyrocq with `rocq_start(..., force_restart=True)`.

> **Workspace warning:** When the resolved workspace contains no `_RocqProject` / `_CoqProject` / `dune-project` marker AND the call provided explicit `workspace=` or a `file=` hint, the response carries `workspace_warning: str` advising on the load-path resolution. Source-string tools without `workspace=` / `file=` (the legitimate scratch / one-off workflow) stay quiet.

> **Compile-file options:** `rocq_compile_file` accepts three opt-in tuning kwargs. All default off — pure additions, no behavior change to the baseline call.
>
> - **`keep_vo=True`** preserves the produced `.vo`/`.vok`/`.vos` artifacts. Useful when a sibling file `Require`s the result; the default behavior is to clean every artifact except the source `.v`. *Combining `keep_vo=True` with `mode="vos"` produces only a `.vos`* — downstream full-mode `Require Import` will then fail with `"Unable to locate library ... (.vos file)"`. Use `keep_vo=True` with `mode="full"` when the sibling consumer expects a `.vo`. *In a dune project this flag is a no-op* — see the dune callout below.
>
> **Dune projects — artifacts go to `_build`:** When the file lives in a dune project (a `dune-project` ancestor exists), `rocq_compile_file` keeps the compiled `.vo`/`.vos` **out of the source tree**: full-mode in-stanza files build via `dune build` (artifacts under `_build/default/…`), and everything else (scratch files, `mode="vos"`, `timing=True`) compiles with `rocq c` `-o`-redirected into the same `_build/default` path. This prevents a source-tree `.vo` from shadowing dune's pre-built copy. In this mode `keep_vo` has no effect (the `.vo` always persists in `_build`, where sibling `Require`s resolve it via the dune load path). If `dune build` cannot build a file because it is not part of a stanza, the response carries a `dune_build_warning` noting that `rocq c` was used instead. Set `ROCQ_DUNE_BUILD=0` to force the legacy compiler-into-source-tree behavior.
> - **`mode="vos"`** selects a fast statements-only pre-pass (`rocq c -vos`). Skips proof bodies *entirely* — does NOT execute them — so it catches missing imports, statement type errors, holes, and notation conflicts in seconds, but accepts any proof body (`Theorem t : False. Proof. exact I. Qed.` passes under `"vos"`). Use as a cheap pre-pass during iteration, then run `mode="full"` for the real check.
> - **`mode="check"`** (needs `pyrocq-server` 0.2 or later) checks the file with the interactive backend instead of `rocq c`, reporting up to 5 errors, and **keeps what it checked**: the next call checks again only from the first sentence that changed (or from a `Require` whose `.vo` was rebuilt). In an edit-compile loop on a long file, each round costs the sentences after the fix, not the whole file. Running out of `timeout` loses nothing: the response (`reason: "timeout"`) carries `checked_upto` and `interrupted_at`, and the next call carries on. An error has `error` (1-based line, as in `mode="full"`), one `error_positions` entry per error (0-based, `end_line` when it spans lines) and the proof state at the first error (`state_capture_status`, `state_id`, `goals`, `hint`); `timing`, `keep_vo` and `include_warnings` are ignored. It writes no `.vo` (compile with `mode="full"` before a sibling `Require`s the file, and for the final check). It holds the interactive backend while it runs (other interactive calls wait), so its `timeout` is clamped like theirs (see the clamp callout below).
> - **`timing=True`** runs rocq c with `-time` and adds a `timing: {total_sentences, top_slowest, last_completed}` response field carrying per-sentence diagnostics; `top_slowest` is capped at 5 by descending duration. On timeout, `last_completed` is woven into the error string: `"timed out after 590s. Last completed sentence: line 221 [Theorem.foo] (15.3s)"`. On a successful compile, `last_completed` is the file's literal final sentence (not a failure marker).

> **Proof-tactics chain status:** When a `rocq_check` call finishes a proof (`proof_finished: True`), the server walks the LRU state table backward from the leaf to reconstruct `proof_tactics`. If an ancestor state was LRU-evicted, or (defensively) a cycle is detected, the walk cannot complete; the response then **omits** `proof_tactics` and `proof_hint` and carries `proof_tactics_status` (`"ancestor_evicted"` or `"cycle"`), `proof_tactics_broken_at: int` (the state id where the walk gave up), and a short `proof_tactics_hint` instead. Clients that ignore these keys see no half-chain — they never render a partial walk as a finished proof.

> **Per-call timeout clamp:** When any pyrocq-routed tool (`rocq_query`, `rocq_start`, `rocq_step_multi`, `rocq_check`, `rocq_assumptions`, `rocq_toc`, and `rocq_compile_file` with `mode="check"`) is invoked with `timeout=<seconds>` exceeding `ROCQ_QUERY_TIMEOUT_CAP` (default 300), the call runs with the cap as the actual budget and the response carries `clamped_timeout: <cap>`. The `timeout=` parameter is the user's request; `clamped_timeout` is the server-side ceiling.

### Choosing a tool

The tools table above is reference-style.  This subsection is intent → tool: find the row that matches what you want to do, then read its tool's full entry above for details.

| If you want to... | Use |
|---|---|
| Iteratively develop a single proof, trying tactics | `rocq_start` + `rocq_check` / `rocq_step_multi` |
| Inspect proof state at a specific line / character | `rocq_start(file=..., line=..., character=...)` — cursor rounds forward through its sentence; point at whitespace **before** a sentence for state-before |
| Search for a lemma by pattern (e.g. `Search _.`) | `rocq_query` |
| Compile a finished `.v` file (whole-file check, axiom audit) | `rocq_compile_file` |
| Compile a finished proof from a string buffer | `rocq_compile` |
| **Probe a scratch file in `/tmp`** | `rocq_start(file='/tmp/probe.v', theorem=...)` — **never `rocq c /tmp/probe.v`** (rocq c reloads all imports each call; `rocq_start` keeps them warm) |
| Verify a proof matches its stated theorem | `rocq_verify` |
| Audit which axioms a proof depends on | `rocq_assumptions` |
| List definitions / lemmas in a file | `rocq_toc` |
| Find where a notation is defined and in which scope | `rocq_query` with `Locate "_ + _".` |
| Check pyrocq health, memory, recent errors | `rocq_diag` |
| Check the server is OK & which toolchain it runs on | `rocq_health` |

## Recommended usage patterns

### Multi-tactic exploration: `rocq_check` then `rocq_step_multi`

To explore N alternative tactics from a known good state, advance the
state with `rocq_check` first, then branch with `rocq_step_multi`:

    # Step 1: confirm the prefix and advance.
    result = rocq_check(from_state=S, body="intros n m H.")
    new_state = result["state_id"]

    # Step 2: try alternatives from that state.
    rocq_step_multi(from_state=new_state, tactics=[
        "by ring.",
        "by lia.",
        "by reflexivity.",
    ])

This is more efficient than passing the prefix repeatedly inside
`tactics=[...]` (each tactic would re-run the prefix).  It also makes
the agent's intent — "I'm confident in the prefix; explore the next
step" — explicit.

### Imports and scopes in `rocq_query`

Statements like `Require Import`, `From X Require Y`, `Open Scope`,
`Set`, `Unset`, `Local`, and `Section` must go in the `preamble=`
parameter (a multi-line string), not in `body=`:

    rocq_query(
        preamble="From Coq Require Import Reals.\nOpen Scope R_scope.",
        command="Search (_ + _).",
    )

Why: each statement in `body=` runs in isolation, so `Open Scope`
in body would not propagate to the next statement.  For multi-import
preambles, prefer `file=<path>` to a `.v` file containing the imports
— more reliable when the imports include `Set` / `Unset` directives
that may need a specific ordering.

For mid-proof queries — e.g. `Search` against the live proof state —
use `from_state=<state_id>` instead of preamble; the live state
already has all imports and scopes set up.

### Failure envelope and `reason` taxonomy

Every failure response carries `{success: False, error: str, reason: str}` so an agent can dispatch on `reason` without parsing message text. The same `reason` is recorded into the `recent_errors` ring buffer that `rocq_diag` returns. Values:

- **Validation / lookup** (set by tools before reaching `pyrocq`): `"validation"`, `"not_found"` (typo on `rocq_start` / `rocq_assumptions`).
- **Pyrocq-side** (set by `_run_with_pyrocq` on subprocess-level failures): `"timeout"`, `"crashed"` (pyrocq-server died), `"memory_exhausted"`, `"lock_contended"`, `"unavailable"`. When pyrocq had to be killed, the response also carries `pyrocq_restarted: True`.
- **Rocq error**: `"rocq_error"` — Rocq rejected the request on a live `pyrocq-server` (an error in the file or the command, e.g. a statement that does not typecheck); the server and its states are unaffected.
- **`rocq_check` mid-batch**: `"tactic_failed"` (Coq rejected the tactic — distinct from a transport-level `"crashed"`).
- **`rocq_compile` / `rocq_compile_file`**: `"compile_error"` (rocq c returned non-zero).
- **`rocq_verify`-specific**: `"compile_error"`, `"axiom_dependency"` (proof relies on `Admitted`/admit/custom axiom), `"type_mismatch"` (Phase 3 found the proof's type differs from the problem's type).

When a tool returns `pyrocq_restarted: True`, call `rocq_diag` for memory headroom and recent-error history.

### Concurrency model

*Background (both audiences):* `rocq-mcp` is **single-tenant per process**.  All agent-facing state — the live `state_id` table, the import cache, the active workspace, and the single `pyrocq` subprocess — is process-global.  Two correctness floors keep concurrent sessions from clobbering each other:

- **LRU-protected state table.** A `state_id` you keep querying via `from_state` will not be evicted by a peer caller churning through new states (see `ROCQ_MAX_STATES`).
- **No implicit current state.** `rocq_check` and `rocq_step_multi` require `from_state` explicitly — there is no global "last touched" state a peer could re-point under you.

The remaining cross-agent costs are pure latency: workspace-swap thrash when peers are on different workspaces, pyrocq-server RAM growth from accumulated document states, and the rare case of a peer calling `force_restart=True` (which kills pyrocq under everyone). 

**Agent-side recovery: `rocq_start(..., force_restart=True)`.**  When a `state_id` you actively depend on goes missing despite the LRU floor — typically because a peer just force-restarted pyrocq — `rocq_start` with `force_restart=True` is the recovery.  This kills pyrocq, clears the state table, respawns a fresh pyrocq, and returns a new `state_id`.  Note that "fresh" is point-in-time: a different concurrent caller can `force_restart` again right after, so this is recovery, not enforced isolation.  For non-contention triggers (RAM bloat, indexing corruption) the same call applies.

**Orchestrator-side monitoring: `rocq_diag`.**  When you cannot deploy a separate `rocq-mcp` per sub-agent (see the Claude Code escape hatch below for one workaround), `rocq_diag` is the natural primitive for spotting cross-agent interference.  Useful checks between sub-agent dispatches: `live_states[*].file` shows entries created by peer callers (sharing signal when agents are on disjoint files); `memory.pyrocq_rss_mb` against `max_rss_mb_threshold` catches accumulated state bloat before it forces a restart; `recent_errors` shows whether a peer just hit `lock_contended` / `memory_exhausted` / a `force_restart`; `load_average["1m"]` against the host CPU count distinguishes CPU saturation from a diverging tactic when a timeout fires (`None` on platforms without `os.getloadavg`).  Field reports suggest this tool is consistently underused — worth a checklist line in your orchestrator prompt.

**Operator-side hardening:** the cleanest deployment is one `rocq-mcp` subprocess per concurrent agent.  Over stdio this happens naturally when each MCP client launches its own server; the case that needs care is parallel sub-agents within one client, which inherit the parent's MCP connections and share one `rocq-mcp`.  If you're orchestrating parallel Rocq work, prefer separate top-level invocations over one parent with concurrent sub-agents — or, within one client, the named-pool pattern below.

*Claude Code sub-agent scoping — and its limit.*  Sub-agents in `.claude/agents/<name>.md` accept an inline `mcpServers` entry in their frontmatter ([Claude Code docs](https://code.claude.com/docs/en/sub-agents#scope-mcp-servers-to-a-subagent)).  An inline definition scopes a `rocq-mcp` server **to that sub-agent** — connected when the sub-agent starts, torn down when it finishes, and hidden from the main thread; a bare string reference shares the parent's connection instead.

**This scopes the server to the *definition*, not to each *instance*.**  Claude Code keys MCP servers **by name** — one server process per distinct name per session, shared by every sub-agent instance that references that name.  So `N` concurrently-running instances of the *same* sub-agent definition still share **one** `rocq-mcp` `pyrocq`: the inline entry isolates a sub-agent's server from the *parent's*, not one instance from another.  (Name it something **unique**, too — an inline server literally named `rocq-mcp` collides with a session-level `rocq-mcp` server and is silently aliased to it.)

```yaml
mcpServers:
  - rocqprover:            # a UNIQUE name — not "rocq-mcp"
      type: stdio
      command: rocq-mcp
```

*Isolating concurrent instances — the named pool.*  Because the only isolation unit the harness exposes is the server **name**, give parallel work a **pool** of `N` sub-agent definitions, each with a **distinct** name — `rocq-prover-1.md` … `rocq-prover-N.md`, declaring servers `rocqprover1` … `rocqproverN`.  The harness then spawns `N` separate `rocq-mcp` processes, and the orchestrator hands **distinct pool members to concurrently-running slots** (round-robin the sub-agent type, capping concurrency at `N`).  The pool is additive — keep a plain `rocq-mcp` reference for sequential/shared runs — and size `N` to your parallelism budget (pyrocq-server processes are RAM-heavy; pair with `ROCQ_MAX_PYROCQ_RSS_MB`).

```yaml
# .claude/agents/rocq-prover-1.md  (repeat for -2 … -N, bumping the number)
mcpServers:
  - rocqprover1:
      type: stdio
      command: rocq-mcp
      env:
        ROCQ_MAX_PYROCQ_RSS_MB: "8000"
```

Two caveats.  **Registration happens at startup** — Claude Code snapshots the agent registry when the session begins, so newly-added `rocq-prover-*.md` files are not selectable until you **restart** the client (`claude --continue` keeps the conversation).  And **plugin sub-agents ignore `mcpServers`** — sub-agents provided by a *plugin* silently drop the `mcpServers` / `hooks` / `permissionMode` frontmatter, so the pool must live in plain `.claude/agents/` files.

Server-side multi-tenancy is not an alternative here: over stdio the harness gives one server process a single connection carrying interleaved calls with no per-caller identity, so `rocq-mcp` cannot tell sub-agents apart from inside one process.  The name-keyed pool (or separate top-level `claude` invocations) is the only reliable isolation lever.

*Worktree per pool member.*  A pool member isolates its own `pyrocq` subprocess; for filesystem isolation — so concurrent sub-agents can edit `.v` files without staling each other's interactive sessions (see *Stale file warning* above) — pair each member's `mcpServers` entry with a separate `git worktree`, and point `ROCQ_WORKSPACE` at it:

```yaml
mcpServers:
  - rocqprover1:
      type: stdio
      command: rocq-mcp
      env:
        ROCQ_WORKSPACE: /path/to/worktree-1
```

Each worktree carries its own checkout, its own auto-generated `_RocqProject` (see *Prerequisites*), and its own scratch files — neither sub-agent can clobber the other's interactive sessions through a file edit, and `_RocqProject` regeneration in one worktree does not invalidate the other's load paths.

**Per-call timeout override.**  Interactive tools (those routed through `_run_with_pyrocq`: `rocq_query`, `rocq_start`, `rocq_step_multi`, `rocq_check`, `rocq_assumptions`, `rocq_toc`, and `rocq_compile_file(mode="check")`) accept a `timeout=<seconds>` kwarg that overrides `ROCQ_PYROCQ_TIMEOUT` for that one call (clamped to `ROCQ_QUERY_TIMEOUT_CAP`).  On a timeout, prefer bumping `timeout=` per-call rather than raising the global default.

## Briefing sub-agents

When spawning a sub-agent that will write or check Rocq/Coq proofs,
prefix its task prompt with this preamble.  Without it, sub-agents
fall into a `Write` → `rocq c /tmp/<file>.v` → `bash grep error` loop
that re-pays the import cost on every iteration; with it, they use
the held-pyrocq primitives and keep heavy imports (e.g. `mathcomp`,
`stdpp`) warm across attempts.

````
Before any Write or `rocq c` on a .v file:
  1. Consult any project-specific Rocq guidance first (e.g. a project
     CLAUDE.md, AGENTS.md, or Skill if your environment has one).
  2. For scratch iteration on a single proof, use rocq-mcp:
       rocq_start file=/tmp/<name>.v theorem=<lemma>
       rocq_step_multi tactics=[...]   (NOT  rocq c /tmp/<name>.v)
  3. Use `rocq c` only for: full-project rebuilds, axiom audits via
     `Print Assumptions`, and final compile verification.
````

## Environment Variables

| Variable | Default | Description |
|----------|---------|-------------|
| `ROCQ_WORKSPACE` | current directory | Working directory for Rocq compilation; used as the final fallback when no project marker is found by walking up from the file. When set explicitly, all workspace parameters are constrained to this directory or its subdirectories. |
| `ROCQ_COMPILE_TIMEOUT` | `60` | Timeout (seconds) for `rocq_compile` |
| `ROCQ_VERIFY_TIMEOUT` | `120` | Timeout (seconds) for `rocq_verify` |
| `ROCQ_PYROCQ_TIMEOUT` | `30` | Timeout (seconds) for interactive (pyrocq-server) tools |
| `ROCQ_QUERY_TIMEOUT_CAP` | `300` | Cap (seconds) on the per-call `timeout` parameter of any interactive tool (`rocq_query`, `rocq_start`, `rocq_step_multi`, `rocq_check`, `rocq_assumptions`, `rocq_toc`, and `rocq_compile_file(mode="check")`); larger values are clamped and the response carries `clamped_timeout: <cap>` |
| `ROCQ_ENRICHMENT_TIMEOUT_CAP` | `5.0` | Cap (seconds) on per-call proof-state capture after a `rocq_compile` / `rocq_compile_file` failure |
| `ROCQ_DUNE_BUILD` | `1` | When `1` (default), `rocq_compile_file` in a dune project builds via `dune build` / redirects rocq c output into `_build/default` so the source tree stays free of `.vo` shadows. Set to `0` to force legacy compiler-into-source-tree compilation. |
| `ROCQ_MAX_PYROCQ_RSS_MB` | `min(50% of system RAM, 16384)` | Maximum pyrocq subprocess RSS (MB). On breach, the call aborts via the timeout recovery path; response includes `reason: "memory_exhausted"` and `pyrocq_restarted: True`. |
| `ROCQ_MAX_STATES` | `1000` | Cap on the in-memory state table (LRU-evicted). The entry itself is tiny; the real cost lives in pyrocq-server's document states and is bounded by `ROCQ_MAX_PYROCQ_RSS_MB`. Bump if two or more callers share this process (e.g. parallel sub-agents) and parked states get evicted before they're reused. |
| `ROCQ_COMPILER_BINARY` | `rocq c` | Compile command (may contain arguments) |
| `ROCQ_MAX_SOURCE_SIZE` | `1000000` | Maximum source size in bytes |

## Security Model

The verification tool (`rocq_verify`) uses defense in depth with three verification phases and multiple security layers.

### Verification phases

`rocq_verify` tries up to three phases in sequence, falling back to the next if the previous one times out:

1. **Phase 1 -- Module M sandbox.** The proof is wrapped inside `Module M. ... End M.`. The theorem is re-stated outside and proved via `exact M.<name>`. This is the strongest sandbox but can time out on compute-heavy proofs.

2. **Phase 2 -- Shared-defs template.** For problems with Inductive/Record/Definition types, type definitions are placed outside Module M to avoid nominal typing mismatches, while the proof stays inside the sandbox. Uses pyrocq's `toc` to extract problem structure. Falls back from Phase 1 when type incompatibilities are detected.

3. **Phase 3 -- Direct verification.** When Phase 1 or Phase 2 times out or fails, the proof is compiled standalone (no Module M) with the full original timeout budget. Correctness is verified by comparing `Check <name>.` output against the problem statement's expected type after normalization. Additional security checks compensate for the lack of a sandbox (see below). This phase handles compute-heavy proofs that are too slow under Module M wrapping.

### Layer 1: Module M sandbox (Phases 1 & 2)

The Module M sandbox prevents:

- **Type redefinition cheating** -- Inductive/Record types are generative in Rocq, so redefining `nat` as `bool` inside Module M creates an incompatible type that cannot unify with the real `nat` outside.
- **Axiom spoofing** -- User-declared axioms receive an `M.` prefix in `Print Assumptions` output, which the stdlib whitelist rejects.
- **`Admitted`/`Abort` usage** -- Caught by `Print Assumptions`.
- **Module escape** -- `End M.` and `Reset`/`Back`/`Undo` are forbidden commands (see Layer 2).

### Layer 2: Forbidden command scanning

Source code is scanned for dangerous commands **after stripping comments**. The comment scanner matches Rocq's lexer exactly, including string literal tracking inside comments (preventing desynchronization attacks like `(* " (* " *) End M.`). Comments are replaced with spaces to preserve word boundaries.

Forbidden commands:

| Category | Commands |
|----------|----------|
| Filesystem | `Redirect`, `Extraction "..."`, `Separate Extraction`, `Recursive Extraction`, `Extraction Library`, `Cd`, `Load` |
| Code loading | `Declare ML Module`, `Add LoadPath`, `Add Rec LoadPath`, `Add ML Path` |
| Sandbox escape | `End M.`, `Reset`, `Back`, `Undo` |
| Safety bypass | `bypass_check`, `Unset Guard Checking`, `Unset Positivity Checking`, `Unset Universe Checking` |
| Escape hatches | `Drop` (OCaml toplevel) |

### Layer 3: Print Assumptions axiom whitelist

After compilation, `Print Assumptions` (with `Set Printing Fully Qualified`, so a library's axiom never prints as a bare name) is checked against a whitelist of standard library axioms (classical logic, functional extensionality, Reals axioms, primitive int/float/array/string operations, mathcomp.classical re-exports, etc.). A name is trusted only if it is fully qualified under `Coq.*`, `Rocq.*`, `Stdlib.*`, `Corelib.*`, `mathcomp.classical.boolp.*` or `mathcomp.classical.classical_sets.*` and ends with a whitelisted name; anything else (an unqualified name, a workspace library's `boolp.EM`, `M.classic`) is rejected, so a user `Axiom add : False.` cannot pass as a standard axiom. Rocq before 9.2 has no `Set Printing Fully Qualified` and prints shortest names: there a whitelisted name is trusted bare or under a standard module (`Classical_Prop.classic`), as in rocq-mcp 0.4, so a workspace library's axiom named like a standard one passes.

Printing flags (`Set Printing All`, `Set Printing Universes`, `Set Printing Width`) are reset after `End M.` to prevent corruption of `Print Assumptions` output format.

### Phase 3 security checks

Without the Module M sandbox, Phase 3 applies additional checks to compensate:

- **Forbidden commands** -- Same scanning as Phases 1 & 2 (Layer 2).
- **Incomplete proof rejection** -- `Admitted`, `admit`, and `give_up` in the proof source are rejected outright.
- **Axiom-introducing commands blocked** -- `Axiom`, `Parameter`, and `Conjecture` declarations are rejected. (`Variable` and `Hypothesis` are allowed since they are section-local and become parameters after `End Section`, not global axioms.)
- **Print Assumptions check** -- Same axiom whitelist as Phases 1 & 2 (Layer 3, fully qualified names).
- **Type comparison** -- The proven type (via `Check @<name>.` with `Set Printing All`) is normalized and compared to the expected type from the problem statement. Universe annotations are stripped before comparison.

**Known limitations of Phase 3:**

- Without Module M, type redefinition attacks are not caught (e.g., redefining `nat` as `bool` then proving a trivially true statement).
- Notation/scope redefinition before identically-texted definitions can change kernel semantics without being detected by type comparison.
- Stdlib function shadowing (redefining functions called by the problem's definition) is not covered.

The `verification_method` field in the result indicates which phase was used (`"module_m"`, `"shared_defs"`, or `"direct"`).

### Trusted anchor

**Important:** The `problem_statement` parameter is treated as a **trusted anchor**. The server verifies that the proof proves the given statement, but does NOT verify that the statement itself is the correct problem. Callers must ensure `problem_statement` comes from a trusted source (e.g., a file on disk), not from the LLM being evaluated.

### Path validation

All tools that accept file paths validate that resolved paths stay within the configured workspace directory (preventing path traversal attacks).

### Project file security

When `_RocqProject` or `_CoqProject` is present, the server parses it for rocq c load-path flags (`-Q`, `-R`, `-I`). For **dune projects** (no project file but a `dune-project` file exists), the server runs `dune coq top` (legacy `(coq.theory ...)` stanzas) or `dune rocq top` (modern `(using rocq ...)` / `(rocq.theory ...)` stanzas) once per theory stanza in the workspace and unions the resulting flags into a generated `_RocqProject` so `pyrocq-server` also picks them up. Querying every theory is required for multi-theory workspaces; querying just one would leave cross-theory imports broken. This generated file (marked with a `# Auto-generated by rocq-mcp from dune` header) stays in the workspace and should be added to `.gitignore`. Existing user-created project files are never overwritten. For safety:

- **`-arg` allowlist** -- Only known-safe flags are passed through (e.g., `-noinit`, `-w`, `-impredicative-set`, `-native-compiler {yes,no,ondemand}`). Dangerous flags like `-load-vernac-source` are silently dropped.
- **Path containment** -- For `_RocqProject`/`_CoqProject`, directories in `-Q`/`-R`/`-I` must resolve within the workspace. Absolute paths and `../` traversals outside the workspace are rejected, with one exception: an absolute path inside the active opam switch's Rocq library tree (`$OPAM_SWITCH_PREFIX/lib/coq`) is accepted, so a project can map an opam-installed library to a logical name. For dune-detected paths, containment is checked against the dune project root (the directory containing `dune-project`), since build artifacts typically live in `_build/` at the project root.

## Running

The server uses stdio transport:

```bash
rocq-mcp
```

### MCP client configuration

Add to your MCP client configuration (e.g., Claude Desktop, Claude Code):

```json
{
  "mcpServers": {
    "rocq-mcp": {
      "command": "rocq-mcp",
      "env": {
        "ROCQ_WORKSPACE": "/path/to/your/rocq/project"
      }
    }
  }
}
```

## Running Tests

```bash
uv run pytest
```

Tests for interactive tools (`rocq_query`, `rocq_assumptions`, `rocq_start`, `rocq_check`, `rocq_step_multi`, `rocq_toc`) require `pyrocq-server` to be installed. Integration tests will be skipped automatically if it is not available.

## Project Structure

```
src/rocq_mcp/
  __init__.py            Package init
  server.py              MCP server, 12 @mcp.tool wrappers, pyrocq-server subprocess management
  compile.py             compiler-based tools: compile, compile_file, verify
  compile_enrichment.py  Compile-error-state orchestration (pyrocq state capture)
  diagnosis.py           Response fields from pyrocq-server's error data (error_span, interrupted_at)
  diag.py                rocq_diag snapshot builder (pyrocq uptime, memory, recent errors)
  health.py              rocq_health backing: toolchain probe
  interactive.py         pyrocq-based tools: start, check, step_multi, query, assumptions, toc
  verify.py              Rocq lexer scanner, Module M. verification, Print Assumptions parsing
tests/
  conftest.py           Shared fixtures
  test_compile.py       Tests for rocq_compile
  test_compile_file.py  Tests for rocq_compile_file
  test_verify.py        Tests for rocq_verify
  test_assumptions.py   Tests for rocq_assumptions
  test_auto_solve.py    Tests for sentence utilities and step_multi auto-solving
  test_server.py        Tests for server helpers (_format_error, _parse_project_flags, etc.)
  test_format_error.py  Tests for error formatting
  test_query.py         Tests for rocq_query (requires pyrocq)
  test_start.py         Tests for rocq_start (requires pyrocq)
  test_check.py         Tests for rocq_check (requires pyrocq)
  test_step_multi.py    Tests for rocq_step_multi
  test_toc.py           Tests for rocq_toc
  test_health.py        Tests for rocq_health
  test_timeout.py       Tests for timeout handling
  test_integration.py   Integration tests
```

## License

Apache 2.0 -- see [LICENSE](LICENSE) for details.
