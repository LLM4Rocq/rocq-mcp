"""Real-pyrocq integration tests for Phase 1 features that were previously
mock-only.

Each Phase 1 feature claimed to be load-bearing in production but had
zero coverage against a real pyrocq subprocess:

- §1.3 memory watchdog: aborts pyrocq calls when RSS exceeds the threshold.
- §1.4 ``rocq_diag``: reports live pyrocq/memory/state diagnostics.
- §1.7 ``not_found`` reason classification + TOC cache enrichment:
  rocq_assumptions on a typo'd theorem name returns
  ``reason="not_found"`` and a populated ``available_in_file`` list
  fetched through the cached ``pyrocq.toc`` lookup.

These tests skip when ``pyrocq`` is not on PATH.
"""

from __future__ import annotations

from collections import deque
from pathlib import Path

import pytest

from tests.conftest import PYROCQ_AVAILABLE, make_lifespan_state

pytestmark = pytest.mark.skipif(not PYROCQ_AVAILABLE, reason="pyrocq not available")


# ---------------------------------------------------------------------------
# §1.3 — memory watchdog (real pyrocq, fake threshold)
# ---------------------------------------------------------------------------


class TestMemoryWatchdogRealPyrocq:
    """Mock-only tests cover the cancellation logic; this test pins the
    end-to-end wiring against a real pyrocq subprocess.  We force a tiny
    RSS cap (1 MB) so any real pyrocq — even at startup — exceeds it and
    the watchdog fires the abort path."""

    @pytest.mark.asyncio
    async def test_memory_watchdog_aborts_real_pyrocq_call(
        self, workspace, monkeypatch
    ):
        import rocq_mcp.server as _server
        from rocq_mcp.interactive import run_query

        # Cap pyrocq RSS at 1 MB.  A real pyrocq uses tens of MB even idle, so
        # the watchdog must fire on the first sample.
        monkeypatch.setattr(_server, "ROCQ_MAX_PYROCQ_RSS_MB", 1)
        # Poll fast enough to sample while the call runs: the backend may
        # start and answer within a few tens of milliseconds (spawning the
        # server alone takes ~30 ms), so a 50 ms interval can miss it.
        monkeypatch.setattr(_server, "_MEMORY_WATCHDOG_INTERVAL", 0.005)

        ls = make_lifespan_state(pyrocq_timeout=10.0)
        ls["recent_errors"] = deque(maxlen=10)
        try:
            result = await run_query(
                command="Search _.",
                preamble="",
                workspace=str(workspace),
                lifespan_state=ls,
            )
            assert result["success"] is False
            assert result["reason"] == "memory_exhausted"
            # Pyrocq must have been killed and is reported as restarted.
            assert result.get("pyrocq_restarted") is True
            # Recent-errors trail picks it up under the same reason.
            assert any(
                e.get("reason") == "memory_exhausted" for e in ls["recent_errors"]
            )
        finally:
            _server._invalidate_pyrocq(ls)


# ---------------------------------------------------------------------------
# §1.4 — rocq_diag against a live pyrocq
# ---------------------------------------------------------------------------


class TestRocqDiagRealPyrocq:
    """rocq_diag must report real pyrocq pid / uptime / memory after a real
    call has spawned pyrocq.  Mock tests cover the snapshot-builder logic
    in isolation; this exercise pins the full read-side wiring."""

    @pytest.mark.asyncio
    async def test_diag_reports_live_pyrocq_after_real_call(self, workspace):
        from rocq_mcp.diag import _build_diag_snapshot
        from rocq_mcp.interactive import run_query
        from rocq_mcp.server import _invalidate_pyrocq, ROCQ_MAX_PYROCQ_RSS_MB

        ls = make_lifespan_state(pyrocq_timeout=30.0)
        ls["recent_errors"] = deque(maxlen=10)

        try:
            # Real call to spawn pyrocq + record uptime / total_spawns.
            ok = await run_query(
                command="Check Nat.add.",
                preamble="",
                workspace=str(workspace),
                lifespan_state=ls,
            )
            assert ok["success"] is True

            snap = _build_diag_snapshot(ls)
            # Pyrocq must be live with a real PID.
            assert snap["success"] is True
            assert isinstance(snap["pyrocq"]["pid"], int)
            assert snap["pyrocq"]["pid"] > 0
            assert snap["pyrocq"]["uptime_seconds"] >= 0
            # First spawn — restart counter is 0.
            assert snap["pyrocq"]["restarts"] == 0
            # Memory section reports a real RSS sample (psutil-backed).
            mem = snap["memory"]
            assert mem["sample_status"] == "ok"
            assert isinstance(mem["pyrocq_rss_mb"], float)
            assert mem["pyrocq_rss_mb"] > 0
            assert mem["max_rss_mb_threshold"] == float(ROCQ_MAX_PYROCQ_RSS_MB)
        finally:
            _invalidate_pyrocq(ls)


# ---------------------------------------------------------------------------
# §1.7 — not_found reason + cached available_in_file enrichment
# ---------------------------------------------------------------------------


class TestNotFoundEnrichmentRealPyrocq:
    """A typo'd theorem name on rocq_assumptions must return:

    - ``reason == "not_found"`` (not the generic ``crashed``)
    - ``available_in_file`` populated with the file's real defined
      names — proving ``_toc_names_cached`` works against a real pyrocq
      and the §1.3 cache key (file + mtime) is correct.
    """

    @pytest.mark.asyncio
    async def test_typo_yields_not_found_with_real_available_in_file(self, workspace):
        from rocq_mcp.interactive import run_assumptions
        from rocq_mcp.server import _invalidate_pyrocq

        vfile = Path(workspace) / "real_pyrocq_typo.v"
        vfile.write_text(
            "Theorem alpha : True. Proof. exact I. Qed.\n"
            "Theorem fuel_bound : True. Proof. exact I. Qed.\n"
            "Theorem zeta : True. Proof. exact I. Qed.\n"
        )

        ls = make_lifespan_state(pyrocq_timeout=30.0)
        ls["recent_errors"] = deque(maxlen=10)

        try:
            result = await run_assumptions(
                name="fool_bound",  # typo for fuel_bound
                file="real_pyrocq_typo.v",
                workspace=str(workspace),
                lifespan_state=ls,
            )
            assert result["success"] is False
            assert result["reason"] == "not_found"
            names = result.get("available_in_file") or []
            # The three theorems must appear; the typo'd name must not.
            assert "fuel_bound" in names
            assert "alpha" in names
            assert "zeta" in names
            assert "fool_bound" not in names
            # The recent-errors deque records this under the same reason
            # (rocq_diag would surface it).
            not_found = [
                e
                for e in ls["recent_errors"]
                if e.get("tool") == "rocq_assumptions"
                and e.get("reason") == "not_found"
            ]
            assert len(not_found) >= 1
        finally:
            _invalidate_pyrocq(ls)


# ---------------------------------------------------------------------------
# Multi-error walker against a real pyrocq-server
# ---------------------------------------------------------------------------


def test_resume_does_not_reopen_the_next_statement(tmp_path) -> None:
    """Lemmas not separated by blank lines: after a1 fails, the walker must
    resume before a2's statement, not after it (which would run a2 nested in
    an open proof and make the later Module fail spuriously)."""
    from pyrocq import Pyrocq

    from rocq_mcp.proof_walk import collect_file_errors

    source = (
        "Lemma a1 : 1 = 2.\n"
        "Proof. reflexivity. Qed.\n"
        "Lemma a2 : 1 = 1.\n"
        "Proof. reflexivity. Qed.\n"
        "Module M.\n"
        "Definition x := 1.\n"
        "End M.\n"
        "Lemma a3 : 2 = 2.\n"
        "Proof. reflexivity. Qed.\n"
    )
    f = tmp_path / "walk.v"
    f.write_text(source)
    with Pyrocq(workspace=str(tmp_path)) as client:
        errs = collect_file_errors(str(f), source, client)
    assert errs is not None
    assert [e.proof_name for e in errs] == ["a1"]
