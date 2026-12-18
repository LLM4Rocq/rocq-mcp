"""The tool descriptions agents see keep all of the docstrings.

fastmcp (>= 4) splits a tool's docstring: the text before its first
structured section (``Args:``, ``Returns:``, ...) becomes the description,
each ``Args:`` entry the description of its parameter, and the text after
is dropped.  So ``Args:`` must come last, and nothing may go missing.
"""

from __future__ import annotations

import asyncio
import inspect
import re

import pytest

from rocq_mcp.server import mcp

TOOLS = asyncio.run(mcp.list_tools())


def _words(text: str) -> str:
    return " ".join(text.split())


@pytest.mark.parametrize("tool", TOOLS, ids=lambda t: t.name)
def test_docstring_reaches_the_agent(tool):
    doc = inspect.getdoc(tool.fn)
    prose, _, args = doc.partition("\nArgs:\n")
    assert _words(prose) == _words(tool.description)
    # Nothing after the Args: section (it would be dropped).
    assert all(line.startswith(" ") for line in args.splitlines() if line.strip())
    # Every parameter documented under Args: has its description in the schema.
    properties = tool.parameters.get("properties", {})
    for name in re.findall(r"^    (\w+):", args, flags=re.M):
        assert properties[name].get("description"), name


def test_server_info_reports_rocq_mcp_version():
    from rocq_mcp import __version__

    assert mcp.version == __version__
