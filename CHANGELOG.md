# Changelog

## Unreleased

### Fixes

- `rocq_check` gives each command the rest of the call's budget instead of an equal share: one slow command among many quick ones no longer times out ([#42](https://github.com/LLM4Rocq/rocq-mcp/issues/42)). `rocq_step_multi` gives each tactic an equal share of what is left, so time unused by quick tactics goes to slow ones while a diverging tactic cannot starve the ones after it.
- A command or tactic stopped by pyrocq-server's budget is reported with `reason: "timeout"` (was `"tactic_failed"`).
- A hard timeout kills pyrocq-server's whole process group (e.g. `ocamlopt` started by `native_compute`), with [pyrocq 0.1.1](https://github.com/LLM4Rocq/pyrocq/releases/tag/0.1.1), which starts the server in its own process group (#42). Requires pyrocq 0.1.1: `opam pin add pyrocq https://github.com/LLM4Rocq/pyrocq.git#0.1.1`.
- A call orphaned by a hard timeout can no longer add a state of the killed server to the state table or the import cache, nor mark the workspace as sent to the new server (#42). A call whose server was restarted under it (e.g. by a concurrent `rocq_start(force_restart=True)`) reports `pyrocq_restarted: True`.

## 0.4.0

The interactive backend moves from pytanque / coq-lsp (`pet`) to [pyrocq](https://github.com/LLM4Rocq/pyrocq): a light Rocq document manager built on the Rocq API, supporting Rocq 9.0–9.3.

### Breaking changes

- **Install**: the interactive tools need [pyrocq 0.1.0](https://github.com/LLM4Rocq/pyrocq/releases/tag/0.1.0): `pyrocq-server` (`opam pin add pyrocq https://github.com/LLM4Rocq/pyrocq.git#0.1.0`, OCaml >= 5.3), installed in the same opam switch as `rocq c`. coq-lsp is no longer used.
- **`pet` renamed to `pyrocq`** everywhere, with no aliases:
  - environment variables: `ROCQ_PET_TIMEOUT` → `ROCQ_PYROCQ_TIMEOUT`, `ROCQ_MAX_PET_RSS_MB` → `ROCQ_MAX_PYROCQ_RSS_MB`, `ROCQ_PET_TIMEOUT_GRACE` → `ROCQ_PYROCQ_TIMEOUT_GRACE`;
  - response fields: `pet_restarted` → `pyrocq_restarted`, `toolchain.pet` → `toolchain.pyrocq`, `pet_pid` / `pet_rss_mb` / … → `pyrocq_*`.
- **`rocq_notations` removed** (use `rocq_query` with `Locate "_ + _".`).
- **Reasons**: a Rocq error on a live server is now `reason: "rocq_error"`; `"crashed"` only means the server died.

### Timeouts and memory

- The per-call timeout is pyrocq's budget for checking files (`rocq_start`, `rocq_toc`, …) and running commands (`rocq_check`, `rocq_step_multi`, `rocq_query`), with float precision and bullets included. A slow file or command gives `reason: "timeout"` without killing the server: every state is kept. The hard timeout (kill) remains the backstop.
- A command over pyrocq's per-sentence memory limit (`PYROCQ_MEMORY_MB`) gives `reason: "memory_exhausted"`, without killing the server.

### Files and dependencies

- **`file_diagnostics`** on `rocq_start` and `rocq_toc`: errors earlier in the file (e.g. a failed `Require`), which pyrocq carries on after.
- Rebuilt dependencies (`.vo`) are picked up by pyrocq without restarting; states created before a rebuild keep a `stale_warning`. If the rebuild changed `Qed` proofs, commands on those older states fail with `rocq_error` ("changed on disk") rather than reading the new file's proofs.
- The import cache is rechecked on every hit (one cache file per set of imports, removed on eviction and at shutdown).
- Qualified theorem names (`M.foo`) are resolved by module path.

### Fixes

- `rocq c` error columns (bytes) are converted to characters (code points), for state capture and `error_positions`.
- The multi-error walker resumes at the end of a failed chunk (no spurious errors when lemmas are not separated by blank lines).
- `not_found` only for unknown theorems; client timeouts reported as `timeout`, not `tactic_failed`.
- States leaving rocq-mcp's tables (and transient ones) are released on the server, so its memory stays bounded.
- The workspace is re-sent after a crash; a process group is only signalled when it is pyrocq-server's own.

## Earlier versions

See the [GitHub releases](https://github.com/LLM4Rocq/rocq-mcp/releases) for 0.3.1 and earlier.
