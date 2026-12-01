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
