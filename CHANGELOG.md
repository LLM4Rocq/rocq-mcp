# Changelog

## 0.4.1

Requires [pyrocq 0.2.0](https://github.com/LLM4Rocq/pyrocq/releases/tag/0.2.0) (`opam pin add pyrocq https://github.com/LLM4Rocq/pyrocq.git#0.2.0`).

### Diagnostics

- `rocq_check` reports `command_times_ms` (one entry per command) for a batch and on a failure; `rocq_step_multi` reports `time_ms` per tactic.
- With pyrocq 0.2.0:
  - a failed command carries `error_span`: the part of it Rocq blames, when that is not the whole command;
  - `rocq_start` (and the proof-state capture after a failed `rocq_compile_file`) skips the bodies of the `Qed` proofs above its target, as `rocq c -vos` does: a start below a slow proof no longer pays for it. `skipped_proofs` counts them; their lemmas are admitted in the session and errors in them are not in `file_diagnostics`. `rocq_assumptions`, `rocq_query`, `rocq_toc` and `rocq_compile_file(mode="check")` still check every proof;
  - `rocq_start` reports `state_after` (position starts: the sentence the state comes after), `checked` (a start that spent 1s or more checking the file: how many sentences, how long, the slowest ones) and, on a timeout, `interrupted_at` (the sentence being checked);
  - `rocq_compile_file(mode="check")` checks the file with pyrocq-server (up to 5 errors, one `error_positions` entry each) and keeps what it checked: the next call starts again from the first changed sentence, so an edit-compile loop on a long file costs the sentences after each fix, not the whole file. Running out of time returns how far checking got (`checked_upto`) instead of losing the work. No `.vo` is written;
  - `stale_warning` names the libraries a state loaded that were rebuilt since, by this server or not (a terminal `rocq c`, `make`, `dune build`), and no longer fires for a rebuilt `.vo` the state did not load.

### Removed

- The multi-error walker of `rocq_compile_file` (the `errors` field and `ROCQ_COMPILE_MULTI_ERROR_CAP` / `ROCQ_COMPILE_MULTI_ERROR_TIMEOUT`): `mode="check"` reports several errors natively.
- `vo_rebuild_warning` on `rocq_compile_file`: pyrocq flags stale states itself (`stale_warning`).
- Heuristics over `rocq c` output and compatibility shims: the `diagnostic_hint` field of `rocq_compile` / `rocq_compile_file` and the canned `hint` of a failed `rocq_verify` compile; the `ROCQ_COQC_TIMEOUT` / `ROCQ_COQC_BINARY` aliases and the `coqc` fallback (the compiler defaults to `rocq c`); the unused `workspace` parameter of `rocq_check`.
- `rocq_switch` (pin the opam switch in the MCP client's launch command instead); `rocq_health` no longer reports `switch*` fields, only the resolved binary paths and versions.
- `available_in_file` (not-found failures of `rocq_start` / `rocq_assumptions`) lists the file's names unqualified, in file order, capped at 500 (`available_in_file_total` when capped); the `_truncated` / `_limit` fields are gone.

### Fixes

- A file's own axiom named like a standard one (`Axiom add : False.` in a library the proof imports) passed as a standard axiom in `rocq_verify`: `Print Assumptions` printed it unqualified and the whitelist trusted bare short names. On Rocq 9.2+, `rocq_verify` now prints fully qualified names and trusts only the standard library's (a standard-library prefix and a whitelisted name); before 9.2, which cannot print them, the short-name matching is unchanged. `rocq_assumptions` uses the same rule, on pyrocq's structured assumptions (`assumptions` as `name : type` with kernel names, plus `admitted` / `classical_axioms` / `untrusted`; `raw_output` is gone).
- With fastmcp 4, the tool descriptions agents see lost every paragraph after the `Args:` section of their docstrings (fastmcp keeps only the text before it and moves the arguments into the input schema): the `available_in_file` recovery of `rocq_start` / `rocq_assumptions`, the optional response fields of `rocq_compile_file`, the failure reasons of `rocq_verify`, and the `rocq_diag` advice on a pyrocq restart. Those paragraphs now come before `Args:`, and a test checks that no docstring text is dropped.
- Dependencies updated (`uv lock --upgrade`): fastmcp 4.2, mcp 2.3, pydantic 2.14. The development environment now installs on Python 3.15.
- `rocq_check` gives each command the rest of the call's budget instead of an equal share: one slow command among many quick ones no longer times out ([#42](https://github.com/LLM4Rocq/rocq-mcp/issues/42)). `rocq_step_multi` gives each tactic an equal share of what is left, so time unused by quick tactics goes to slow ones while a diverging tactic cannot starve the ones after it.
- A command or tactic stopped by pyrocq-server's budget is reported with `reason: "timeout"` (was `"tactic_failed"`).
- A hard timeout kills pyrocq-server's whole process group (e.g. `ocamlopt` started by `native_compute`), with [pyrocq 0.1.1](https://github.com/LLM4Rocq/pyrocq/releases/tag/0.1.1), which starts the server in its own process group (#42).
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
