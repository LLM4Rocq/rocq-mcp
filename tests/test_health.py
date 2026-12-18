"""Tests for the ``rocq_health`` toolchain tool."""

from __future__ import annotations

import subprocess
import sys
import types

import pytest

import rocq_mcp.health as health
import rocq_mcp.server as _server
from rocq_mcp.health import build_health_snapshot
from rocq_mcp.server import rocq_health
from tests.conftest import (
    _MockContext,
    make_lifespan_state,
    mock_pyrocq,
)

# ---------------------------------------------------------------------------
# build_health_snapshot
# ---------------------------------------------------------------------------


def test_build_health_snapshot_schema(monkeypatch):
    monkeypatch.setattr(_server, "ROCQ_COMPILER_BINARY", "rocq c")
    monkeypatch.setattr(health.shutil, "which", lambda n: f"/sw/bin/{n}")
    monkeypatch.setattr(health, "_binary_version", lambda p, a: "ver")
    monkeypatch.delenv("PYROCQ_SERVER", raising=False)
    # Make the pyrocq import deterministic so `warnings == []` does not
    # depend on whether the binding happens to be installed in the runner.
    monkeypatch.setitem(sys.modules, "pyrocq", types.ModuleType("pyrocq"))

    snap = build_health_snapshot({"pyrocq_client": None})

    assert snap["success"] is True
    assert snap["ok"] is True
    assert snap["toolchain"]["compiler"]["path"] == "/sw/bin/rocq"
    assert snap["toolchain"]["compiler"]["version"] == "ver"
    assert snap["toolchain"]["pyrocq"]["path"] == "/sw/bin/pyrocq-server"
    assert snap["pyrocq"] == {"running": False, "pid": None}
    assert snap["warnings"] == []


@pytest.mark.parametrize(
    "printed, expected",
    [
        ("9.3.1 5.5.2", (9, 3)),
        ("9.2 5.3.0", (9, 2)),
        ("8.20.0 4.14.1", (8, 20)),
        ("weird", None),
        (None, None),
    ],
)
def test_compiler_version(monkeypatch, printed, expected):
    monkeypatch.setattr(_server, "ROCQ_COMPILER_BINARY", "rocq c")
    monkeypatch.setattr(health, "_binary_version", lambda p, a: printed)
    health._version_of.cache_clear()
    try:
        assert health.compiler_version() == expected
    finally:
        health._version_of.cache_clear()


def test_build_health_snapshot_compiler_missing_is_not_ok(monkeypatch):
    monkeypatch.setattr(_server, "ROCQ_COMPILER_BINARY", "rocq c")
    monkeypatch.setattr(health.shutil, "which", lambda n: None)
    monkeypatch.setattr(health, "_binary_version", lambda p, a: None)
    snap = build_health_snapshot({"pyrocq_client": None})
    assert snap["ok"] is False
    assert any("compiler" in w for w in snap["warnings"])


def test_build_health_snapshot_reports_running_pyrocq(monkeypatch):
    monkeypatch.setattr(health.shutil, "which", lambda n: f"/x/{n}")
    monkeypatch.setattr(health, "_binary_version", lambda p, a: "v")
    snap = build_health_snapshot({"pyrocq_client": mock_pyrocq(pid=4242)})
    assert snap["pyrocq"] == {"running": True, "pid": 4242}


# ---------------------------------------------------------------------------
# rocq_health tool wrapper
# ---------------------------------------------------------------------------


@pytest.mark.asyncio
async def test_rocq_health_no_context():
    r = await rocq_health(ctx=None)
    assert r["success"] is False


@pytest.mark.asyncio
async def test_rocq_health_returns_snapshot(monkeypatch):
    monkeypatch.setattr(health.shutil, "which", lambda n: f"/x/{n}")
    monkeypatch.setattr(health, "_binary_version", lambda p, a: "v")
    ctx = _MockContext(make_lifespan_state(full=True))
    r = await rocq_health(ctx=ctx)
    assert r["success"] is True
    assert "toolchain" in r


def _fake_run(returncode=0, stdout="", stderr=""):
    """Return a fake subprocess.run that yields a CompletedProcess-like object."""

    def run(*args, **kwargs):
        return types.SimpleNamespace(
            returncode=returncode, stdout=stdout, stderr=stderr
        )

    return run


# ---------------------------------------------------------------------------
# _binary_version
# ---------------------------------------------------------------------------


def test_binary_version_first_line_only(monkeypatch):
    monkeypatch.setattr(
        health.subprocess,
        "run",
        _fake_run(returncode=0, stdout="8.20.0 5.2.0\nignored"),
    )
    assert health._binary_version("/x/rocq", ["--print-version"]) == "8.20.0 5.2.0"


def test_binary_version_falls_back_to_stderr(monkeypatch):
    # Some rocq c/pyrocq builds print version info to stderr.
    monkeypatch.setattr(
        health.subprocess,
        "run",
        _fake_run(returncode=0, stdout="", stderr="ver on stderr"),
    )
    assert health._binary_version("/x/pyrocq", ["--version"]) == "ver on stderr"


def test_binary_version_ignores_nonzero_exit(monkeypatch):
    # Intentional: no returncode check — first output line is still returned.
    monkeypatch.setattr(
        health.subprocess, "run", _fake_run(returncode=3, stdout="L1\n")
    )
    assert health._binary_version("/x/rocq", ["--version"]) == "L1"


def test_binary_version_timeout_returns_none(monkeypatch):
    def raise_timeout(*args, **kwargs):
        raise subprocess.TimeoutExpired(cmd="compiler", timeout=5)

    monkeypatch.setattr(health.subprocess, "run", raise_timeout)
    assert health._binary_version("/x/rocq", ["--version"]) is None


def test_binary_version_none_path_skips_subprocess():
    assert health._binary_version(None, ["--version"]) is None


def test_build_health_snapshot_pyrocq_missing_warns(monkeypatch):
    monkeypatch.setattr(health.shutil, "which", lambda n: f"/x/{n}")
    monkeypatch.setattr(health, "_binary_version", lambda p, a: "v")
    # sys.modules[name] = None makes `import name` raise ImportError.
    monkeypatch.setitem(sys.modules, "pyrocq", None)
    snap = build_health_snapshot({"pyrocq_client": None})
    assert snap["toolchain"]["pyrocq"]["pyrocq_importable"] is False
    assert any("pyrocq" in w for w in snap["warnings"])
