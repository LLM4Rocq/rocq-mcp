"""Toolchain health snapshot — backing logic for the ``rocq_health`` tool.

Reports the toolchain the running server actually resolves (the ``rocq`` /
``pyrocq-server`` binaries on the server process's ``PATH``): paths and
versions.  An MCP server inherits its ``PATH`` / opam environment from
whatever launched it, which can differ from the operator's shell.

The MCP tool wrapper lives in :mod:`rocq_mcp.server`.
"""

from __future__ import annotations

import functools
import os
import re
import shutil
import subprocess
from typing import Any

import rocq_mcp as _rocq_mcp  # for __version__
import rocq_mcp.server as _server

# Per-probe budget for ``rocq --print-version`` / ``pyrocq-server --version``:
# insurance against a wedged binary, so a health check never hangs.
_VERSION_TIMEOUT: float = 5.0


def _binary_version(path: str | None, args: list[str]) -> str | None:
    """First line of ``<path> <args>``, or ``None`` if it fails/blocks."""
    if not path:
        return None
    try:
        proc = subprocess.run(
            [path, *args],
            capture_output=True,
            text=True,
            timeout=_VERSION_TIMEOUT,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    out = (proc.stdout or proc.stderr or "").strip()
    if not out:
        return None
    return out.splitlines()[0].strip()


@functools.cache
def _version_of(binary: str) -> tuple[int, int] | None:
    out = _binary_version(shutil.which(binary), ["--print-version"])
    m = re.match(r"(\d+)\.(\d+)", out or "")
    return (int(m[1]), int(m[2])) if m else None


def compiler_version() -> tuple[int, int] | None:
    """``(major, minor)`` of the configured compiler, from its
    machine-readable ``--print-version``; ``None`` when unknown."""
    return _version_of(_server._compiler_argv()[0])


def build_health_snapshot(lifespan_state: dict[str, Any]) -> dict[str, Any]:
    """Build the response dict for the ``rocq_health`` tool.

    Read-only: never spawns pyrocq (mirrors ``rocq_diag``).
    """
    compiler = _server._compiler_argv()
    compiler_path = shutil.which(compiler[0])
    pyrocq_path = shutil.which(os.environ.get("PYROCQ_SERVER") or "pyrocq-server")

    try:
        import pyrocq as _pyrocq_pkg  # noqa: F401

        pyrocq_importable = True
    except ImportError:
        pyrocq_importable = False

    client = lifespan_state.get("pyrocq_client")
    pyrocq_running = client is not None and getattr(client, "process", None) is not None
    pyrocq_pid = client.process.pid if pyrocq_running else None

    warnings: list[str] = []
    if compiler_path is None:
        warnings.append(
            f"compiler {compiler[0]!r} not found on PATH — "
            "compilation tools will fail. Check ROCQ_COMPILER_BINARY."
        )
    if pyrocq_path is None:
        warnings.append(
            "`pyrocq-server` not found (PATH / PYROCQ_SERVER) — interactive tools "
            'will return reason="unavailable".'
        )
    if not pyrocq_importable:
        warnings.append(
            "the pyrocq Python binding is not importable — interactive "
            'tools will return reason="unavailable".'
        )

    return {
        "success": True,
        # The core job needs only rocq c; interactive capability is reported
        # separately so a compiler-only deployment still reads as healthy.
        "ok": compiler_path is not None,
        "server_version": _rocq_mcp.__version__,
        "toolchain": {
            "compiler": {
                "path": compiler_path,
                "version": _binary_version(compiler_path, ["--print-version"]),
            },
            "pyrocq": {
                "path": pyrocq_path,
                "version": _binary_version(pyrocq_path, ["--version"]),
                "pyrocq_importable": pyrocq_importable,
            },
        },
        "pyrocq": {"running": pyrocq_running, "pid": pyrocq_pid},
        "warnings": warnings,
    }
