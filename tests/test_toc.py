"""Tests for the rocq_toc tool.

Since rocq_toc requires pyrocq (pyrocq subprocess), these tests use mocks
for the pyrocq client. The formatting logic is tested as a pure function.

Tests are grouped into:
- TestFormatTocElementsReal: tests that call _format_toc_elements from server.py
- TestTocPathTraversal: path traversal validation
"""

from __future__ import annotations

import asyncio
from types import SimpleNamespace

import pytest

from rocq_mcp.interactive import _format_toc_elements, run_toc
from tests.conftest import make_lifespan_state

# ---------------------------------------------------------------------------
# Helpers to build mock TocElement-like objects
# ---------------------------------------------------------------------------


def _make_toc_element(name, detail, start_line=0, children=None):
    """Create a SimpleNamespace mimicking pyrocq's TocElement."""
    return SimpleNamespace(
        name=name,
        detail=detail,
        range=SimpleNamespace(
            start=SimpleNamespace(line=start_line, character=0),
            end=SimpleNamespace(line=start_line + 5, character=0),
        ),
        children=children or [],
    )


# ---------------------------------------------------------------------------
# TestFormatTocElementsReal: call the real _format_toc_elements from server.py
# ---------------------------------------------------------------------------


class TestFormatTocElementsReal:
    """Tests that call the actual _format_toc_elements production function."""

    def test_single_element(self):
        """A single element should produce one formatted line."""
        elem = _make_toc_element("my_fn", "Definition", start_line=5)
        result = _format_toc_elements([elem])
        assert len(result) == 1
        assert result[0] == "  Definition my_fn (line 5)"

    def test_multiple_elements(self):
        """Multiple elements should produce one line each."""
        elements = [
            _make_toc_element("my_fn", "Definition", start_line=5),
            _make_toc_element("helper1", "Lemma", start_line=12),
            _make_toc_element("main_thm", "Theorem", start_line=20),
        ]
        result = _format_toc_elements(elements)
        assert len(result) == 3
        assert result[0] == "  Definition my_fn (line 5)"
        assert result[1] == "  Lemma helper1 (line 12)"
        assert result[2] == "  Theorem main_thm (line 20)"

    def test_nested_children(self):
        """Children (constructors, fields) are one level deeper than their parent."""
        child = _make_toc_element("sub_lemma", "Lemma", start_line=22)
        parent = _make_toc_element(
            "main_thm", "Theorem", start_line=20, children=[child]
        )
        result = _format_toc_elements([parent])
        assert len(result) == 2
        # Parent at indent=1 (default): "  " prefix
        assert result[0] == "  Theorem main_thm (line 20)"
        # Child at indent=2: "    " prefix
        assert result[1] == "    Lemma sub_lemma (line 22)"

    def test_empty_list(self):
        """An empty elements list should return an empty lines list."""
        result = _format_toc_elements([])
        assert result == []


# ---------------------------------------------------------------------------
# TestTocPathTraversal
# ---------------------------------------------------------------------------


class TestTocPathTraversal:
    """Test that path traversal is rejected."""

    def test_absolute_path_rejected(self, tmp_path):
        """An absolute file path outside workspace is rejected."""
        lifespan_state = make_lifespan_state(pyrocq_timeout=10)
        result = asyncio.run(
            run_toc(
                file="/etc/passwd",
                workspace=str(tmp_path),
                lifespan_state=lifespan_state,
            )
        )
        assert result["success"] is False
        assert "workspace" in result["error"].lower()

    def test_dotdot_traversal_rejected(self, tmp_path):
        """A ../ traversal outside workspace is rejected."""
        lifespan_state = make_lifespan_state(pyrocq_timeout=10)
        result = asyncio.run(
            run_toc(
                file="../../etc/passwd",
                workspace=str(tmp_path),
                lifespan_state=lifespan_state,
            )
        )
        assert result["success"] is False
        assert "workspace" in result["error"].lower()


# ---------------------------------------------------------------------------
# MCP wrapper tests for the ``timeout=`` clamp.
# ---------------------------------------------------------------------------


class TestRocqTocTimeout:
    """timeout on the rocq_toc MCP wrapper."""

    @pytest.mark.asyncio
    async def test_above_cap_clamped_with_signal(self, monkeypatch, tmp_path):
        from rocq_mcp.server import rocq_toc
        from tests.conftest import _MockContext
        import rocq_mcp.server as _server

        captured: dict = {}

        async def mock_run_toc(**kwargs):
            captured.update(kwargs)
            return {"success": True, "output": "mock"}

        monkeypatch.setattr(_server, "run_toc", mock_run_toc)
        monkeypatch.setattr(_server, "_validate_workspace", lambda ws: None)

        result = await rocq_toc(
            file="proof.v",
            workspace=str(tmp_path),
            timeout=5000,
            ctx=_MockContext({"pyrocq_client": None}),
        )

        assert result["clamped_timeout"] == _server.ROCQ_QUERY_TIMEOUT_CAP
        assert captured["timeout"] == float(_server.ROCQ_QUERY_TIMEOUT_CAP)
