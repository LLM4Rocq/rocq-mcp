"""Tests for two-tier timeout mechanism."""

from __future__ import annotations

import threading
import time

import pytest

import rocq_mcp.server as _server
from rocq_mcp.interactive import (
    _compute_hard_timeout,
    _PYROCQ_TIMEOUT_GRACE,
)
from rocq_mcp.server import _run_with_pyrocq
from tests.conftest import (
    make_lifespan_state,
    mock_pyrocq as _mock_pyrocq,
    patch_psutil_rss as _patch_psutil_rss,
)

# ---------------------------------------------------------------------------
# _compute_hard_timeout
# ---------------------------------------------------------------------------


class TestComputeHardTimeout:
    """Test hard timeout computation."""

    def test_default_grace(self):
        assert _compute_hard_timeout(30.0) == 30.0 + _PYROCQ_TIMEOUT_GRACE

    def test_small_timeout(self):
        assert _compute_hard_timeout(1.0) == 1.0 + _PYROCQ_TIMEOUT_GRACE

    def test_zero(self):
        assert _compute_hard_timeout(0.0) == _PYROCQ_TIMEOUT_GRACE


# ---------------------------------------------------------------------------
# Timeout error message — actionable retry hint
# ---------------------------------------------------------------------------


class TestTimeoutErrorHint:
    """The pyrocq timeout error string must include an actionable retry hint
    that names the per-call ``timeout=`` arg and the env-var cap."""

    @pytest.fixture(autouse=True)
    def _reset_pyrocq_state(self, monkeypatch):
        _server._pyrocq_semaphore = None
        monkeypatch.setattr(_server, "_pyrocq_lock", threading.Lock())
        yield
        _server._pyrocq_semaphore = None

    @pytest.fixture(autouse=True)
    def _fast_watchdog(self, monkeypatch):
        monkeypatch.setattr(_server, "_MEMORY_WATCHDOG_INTERVAL", 0.01)

    @pytest.mark.asyncio
    async def test_timeout_error_includes_retry_hint(self, monkeypatch):
        """When _run_with_pyrocq times out, the error string includes
        ``Retry with`` so agents see the actionable knob name."""
        monkeypatch.setattr(_server, "ROCQ_MAX_PYROCQ_RSS_MB", 1_000_000)
        _patch_psutil_rss(monkeypatch, 1)

        pyrocq = _mock_pyrocq()
        ls = make_lifespan_state(pyrocq_timeout=0.05, full=True)
        ls["pyrocq_client"] = pyrocq
        monkeypatch.setattr(_server, "_ensure_pyrocq", lambda lstate: pyrocq)
        monkeypatch.setattr(
            _server,
            "_invalidate_pyrocq",
            lambda lstate: lstate.update(pyrocq_client=None),
        )

        def fn_slow(p):
            time.sleep(1.0)
            return {"success": True}

        result = await _run_with_pyrocq(fn_slow, ls, "rocq_check")
        # Envelope contract:
        assert result["success"] is False
        assert isinstance(result.get("error"), str)
        assert result["reason"] == "timeout"
        assert result["pyrocq_restarted"] is True
        # Actionable hint substrings (load-bearing pieces, not the
        # illustrative timeout value):
        assert "Retry with" in result["error"]
        assert "rocq_check(..., timeout=" in result["error"]
        assert "ROCQ_PYROCQ_TIMEOUT" in result["error"]
        assert "ROCQ_QUERY_TIMEOUT_CAP" in result["error"]


# ---------------------------------------------------------------------------
# Document budget of a queued call
# ---------------------------------------------------------------------------


class TestQueuedCallBudget:
    """The budget given to pyrocq-server (doc_budget) is measured from when
    the hard timer starts, i.e. once the call holds the semaphore: a call
    queued behind a slow one keeps (almost) its whole budget."""

    @pytest.fixture(autouse=True)
    def _reset_pyrocq_state(self, monkeypatch):
        _server._pyrocq_semaphore = None
        monkeypatch.setattr(_server, "_pyrocq_lock", threading.Lock())
        yield
        _server._pyrocq_semaphore = None

    @pytest.mark.asyncio
    async def test_second_call_keeps_its_budget(self, monkeypatch):
        import asyncio

        monkeypatch.setattr(_server, "ROCQ_MAX_PYROCQ_RSS_MB", 1_000_000)
        _patch_psutil_rss(monkeypatch, 1)
        pyrocq = _mock_pyrocq()
        ls = make_lifespan_state(full=True)
        ls["pyrocq_client"] = pyrocq
        monkeypatch.setattr(_server, "_ensure_pyrocq", lambda lstate: pyrocq)

        budgets: list[float] = []

        def slow(p):
            budgets.append(_server.doc_budget())
            time.sleep(1.5)
            return {"success": True}

        def quick(p):
            budgets.append(_server.doc_budget())
            return {"success": True}

        r1, r2 = await asyncio.gather(
            _run_with_pyrocq(slow, ls, "rocq_check", timeout=2.0),
            _run_with_pyrocq(quick, ls, "rocq_check", timeout=2.0),
        )
        assert r1 == {"success": True} and r2 == {"success": True}
        # timeout 2 s, margin 0.4 s: both calls get ~1.6 s, the second one
        # is not charged for the 1.5 s it spent queued behind the first.
        assert budgets[0] == pytest.approx(1.6, abs=0.2)
        assert budgets[1] == pytest.approx(1.6, abs=0.2)
        # The budget always ends before the hard timeout.
        assert all(b < 2.0 for b in budgets)


# ---------------------------------------------------------------------------
# Small timeouts, pyrocq TIMEOUT path, lock-wait hint
# ---------------------------------------------------------------------------


class TestCheckSubSecondTimeoutHasGrace:
    @pytest.mark.asyncio
    async def test_hard_timeout_adds_grace_below_one_second(self, monkeypatch):
        import rocq_mcp.interactive as _int

        sid = _int._state_add(
            state=object(),
            file="f.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )
        seen = {}

        async def fake_run(fn, ls, tool, **kw):
            seen.update(kw)
            return {"success": True}

        monkeypatch.setattr(_server, "_run_with_pyrocq", fake_run)
        try:
            await _int.run_check("idtac.", make_lifespan_state(), sid, timeout=0.5)
        finally:
            _int._state_remove(sid)
        assert seen["timeout"] == 0.5 + _PYROCQ_TIMEOUT_GRACE


class TestPyrocqTimeoutPath:
    """pyrocq-server's own TIMEOUT keeps the server, but still merges the
    partial state and fires on_timeout, like the other timeout path."""

    @pytest.fixture(autouse=True)
    def _reset_pyrocq_state(self, monkeypatch):
        _server._pyrocq_semaphore = None
        monkeypatch.setattr(_server, "_pyrocq_lock", threading.Lock())
        monkeypatch.setattr(_server, "ROCQ_MAX_PYROCQ_RSS_MB", 1_000_000)
        _patch_psutil_rss(monkeypatch, 1)
        yield
        _server._pyrocq_semaphore = None

    @pytest.fixture
    def ls(self, monkeypatch):
        pyrocq = _mock_pyrocq()
        ls = make_lifespan_state(full=True)
        ls["pyrocq_client"] = pyrocq
        monkeypatch.setattr(_server, "_ensure_pyrocq", lambda lstate: pyrocq)
        return ls

    @pytest.mark.asyncio
    async def test_partial_state_and_on_timeout(self, ls):
        from pyrocq import TIMEOUT, RocqError

        fired = []
        partial = {}

        def fn(p):
            partial["commands_run"] = 2
            raise RocqError(TIMEOUT, "Timeout after 1s.")

        res = await _run_with_pyrocq(
            fn,
            ls,
            "rocq_check",
            on_timeout=lambda: fired.append(1),
            timeout=5.0,
            partial_state=partial,
        )
        assert res["reason"] == "timeout"
        assert res["commands_run"] == 2
        assert fired == [1]
        assert "pyrocq_restarted" not in res
        assert "waited" not in res["error"]

    @pytest.mark.asyncio
    async def test_lock_wait_is_mentioned(self, ls):
        from pyrocq import TIMEOUT, RocqError

        lock = _server._pyrocq_lock
        lock.acquire()
        threading.Timer(1.2, lock.release).start()

        def fn(p):
            raise RocqError(TIMEOUT, "Timeout after 0.4s.")

        res = await _run_with_pyrocq(fn, ls, "rocq_check", timeout=3.0)
        assert res["reason"] == "timeout"
        assert "waited 1." in res["error"]
        assert "another pyrocq call" in res["error"]

    @pytest.mark.asyncio
    async def test_memory_limit_is_not_a_timeout(self, ls):
        from pyrocq import RocqError

        partial = {}

        def fn(p):
            partial["commands_run"] = 1
            raise RocqError(_server._PYROCQ_MEMORY_LIMIT, "Out of memory.")

        res = await _run_with_pyrocq(
            fn, ls, "rocq_check", timeout=5.0, partial_state=partial
        )
        assert res["success"] is False
        assert res["reason"] == "memory_exhausted"
        assert "PYROCQ_MEMORY_MB" in res["error"]
        assert "not a timeout" in res["error"]
        assert res["commands_run"] == 1
        # pyrocq-server is kept.
        assert "pyrocq_restarted" not in res
        assert ls["pyrocq_client"] is not None
        assert ls["recent_errors"][-1]["reason"] == "memory_exhausted"

    def test_memory_limit_code_matches_pyrocq(self):
        import pyrocq

        if not hasattr(pyrocq, "MEMORY_LIMIT"):
            pytest.skip("pinned pyrocq predates MEMORY_LIMIT")
        assert _server._PYROCQ_MEMORY_LIMIT == pyrocq.MEMORY_LIMIT


class TestMemoryLimitInsideCommands:
    """A command over pyrocq-server's memory limit inside rocq_check /
    rocq_step_multi is reported as memory_exhausted (not tactic_failed),
    keeping partial results."""

    @pytest.fixture(autouse=True)
    def _reset(self):
        from rocq_mcp.interactive import _state_invalidate_all

        _state_invalidate_all()
        _server._pyrocq_semaphore = None
        yield
        _state_invalidate_all()
        _server._pyrocq_semaphore = None

    def _setup(self, run_side_effect):
        from collections import deque
        from types import SimpleNamespace
        from unittest.mock import MagicMock

        import rocq_mcp.interactive as _int

        sid = _int._state_add(
            state=SimpleNamespace(st=1, proof_finished=False, feedback=[]),
            file="t.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )
        client = MagicMock()
        client._own_pgrp = False
        client.process.poll.return_value = None  # alive
        client.run.side_effect = run_side_effect
        client.complete_goals.return_value = SimpleNamespace(
            goals=[], stack=[], shelf=[], given_up=[]
        )
        ls = make_lifespan_state()
        ls["pyrocq_client"] = client
        ls["current_workspace"] = "/tmp"
        ls["recent_errors"] = deque(maxlen=10)
        return _int, sid, client, ls

    @pytest.mark.asyncio
    async def test_rocq_check(self):
        from types import SimpleNamespace
        from unittest.mock import patch

        from pyrocq import RocqError

        ok = SimpleNamespace(st=2, proof_finished=False, feedback=[])
        oom = RocqError(_server._PYROCQ_MEMORY_LIMIT, "Memory limit exceeded.")
        _int, sid, client, ls = self._setup([ok, oom])
        with patch.object(_server, "_ensure_pyrocq", return_value=client):
            res = await _int.run_check(
                body="idtac. big.", timeout=5.0, lifespan_state=ls, from_state=sid
            )
        assert res["success"] is False
        assert res["reason"] == "memory_exhausted"
        assert res["failed_command"] == "big."
        assert res["commands_run"] == 1
        assert ls["recent_errors"][-1]["reason"] == "memory_exhausted"

    @pytest.mark.asyncio
    async def test_rocq_step_multi(self):
        from types import SimpleNamespace
        from unittest.mock import patch

        from pyrocq import RocqError

        ok = SimpleNamespace(st=2, proof_finished=False, feedback=[])
        oom = RocqError(_server._PYROCQ_MEMORY_LIMIT, "Memory limit exceeded.")
        _int, sid, client, ls = self._setup([ok, oom])
        with (
            patch.object(_server, "_ensure_pyrocq", return_value=client),
            patch.object(_server, "_set_workspace_if_needed"),
        ):
            res = await _int.run_step_multi(
                tactics=["idtac.", "big."], lifespan_state=ls, from_state=sid
            )
        assert res["success"] is True
        reasons = [r.get("reason") for r in res["results"]]
        assert reasons == [None, "memory_exhausted"]
