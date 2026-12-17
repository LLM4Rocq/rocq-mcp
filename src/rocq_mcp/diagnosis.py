"""Response fields from the data pyrocq-server attaches to its errors.

``RocqError.data.range`` is, for a command, where Rocq locates its error in
the command (when that is not the whole command); for a document request
that ran out of time, the sentence it was checking (see
``_run_with_pyrocq``).  The helpers here turn it into agent-facing fields.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any


def offset(text: str, line: int, character: int) -> int:
    """The index in *text* of 0-based (*line*, *character*), characters
    counted in code points (as pyrocq does)."""
    lines = text.split("\n")
    line = max(0, min(line, len(lines) - 1))
    return sum(len(x) + 1 for x in lines[:line]) + min(character, len(lines[line]))


MAX_SENTENCE_TEXT: int = 200  # chars of a sentence echoed in a response


def read_text(path: str) -> str | None:
    try:
        return Path(path).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return None


def excerpt(text: str | None, rng: Any) -> str | None:
    """The part of *text* in range *rng* (0-based line / character, as
    pyrocq gives them), whitespace collapsed and capped at
    ``MAX_SENTENCE_TEXT``; None when *text* is None (file not readable)."""
    if text is None:
        return None
    start = offset(text, rng.start.line, rng.start.character)
    part = " ".join(text[start : offset(text, rng.end.line, rng.end.character)].split())
    if len(part) > MAX_SENTENCE_TEXT:
        part = part[:MAX_SENTENCE_TEXT] + " ..."
    return part


def interrupted_at(text: str | None, rng: Any) -> dict[str, Any]:
    """``interrupted_at``: the sentence a request ran out of time on
    (0-based range, and its text when the file could be read)."""
    at: dict[str, Any] = {
        "line": rng.start.line,
        "character": rng.start.character,
        "end_line": rng.end.line,
        "end_character": rng.end.character,
    }
    part = excerpt(text, rng)
    if part:
        at["text"] = part
    return at


def error_span(command: str, data: Any) -> dict[str, Any]:
    """``{"error_span": {"text", "start", "end"}}``: the part of *command*
    Rocq blames (offsets into *command*), from ``data.range``."""
    r = getattr(data, "range", None)
    if r is None:
        return {}
    start = offset(command, r.start.line, r.start.character)
    end = offset(command, r.end.line, r.end.character)
    if start >= end:
        return {}
    return {"error_span": {"text": command[start:end], "start": start, "end": end}}
