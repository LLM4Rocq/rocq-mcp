"""Tests for _format_error LLM-friendly error formatting."""

from __future__ import annotations

from rocq_mcp.compile import _format_error, _parse_compiler_error_positions


class TestFormatError:
    """Test _format_error output formatting."""

    def test_empty_input(self):
        assert _format_error("", "some proof") == ""

    def test_single_error_with_annotation(self):
        proof = "Theorem t : True.\nProof.\n  exact 42.\nQed."
        stderr = (
            'File "/tmp/tmpXXXXXX.v", line 3, characters 2-10:\n'
            'Error: The term "42" has type "nat" but expected "True".\n'
        )
        result = _format_error(stderr, proof)
        assert "<proof>" in result
        assert "tmpXXXXXX" not in result
        assert "exact 42." in result  # source line shown
        assert "^" in result  # caret underline
        assert "Error:" in result

    def test_pure_warnings_suppressed(self):
        proof = "Theorem t : True. Proof. exact I. Qed."
        stderr = (
            'File "/tmp/tmp.v", line 1, characters 0-10:\n'
            "Warning: Deprecated feature.\n"
        )
        result = _format_error(stderr, proof)
        assert result == ""

    def test_warning_before_error_included(self):
        proof = "Line 0\nLine 1\nLine 2\n"
        stderr = (
            'File "/tmp/tmp.v", line 1, characters 0-5:\n'
            "Warning: Something deprecated.\n"
            'File "/tmp/tmp.v", line 2, characters 0-5:\n'
            "Error: Real error.\n"
        )
        result = _format_error(stderr, proof)
        assert "Warning" in result
        assert "Error" in result

    def test_no_structured_location_fallback(self):
        proof = "some proof"
        stderr = 'Failed to run rocq c on "/tmp/tmpABCDEF.v": not found'
        result = _format_error(stderr, proof)
        assert "<proof>" in result
        assert "tmpABCDEF" not in result

    def test_tmp_path_replaced(self):
        proof = "Theorem t : True."
        stderr = (
            'File "/tmp/tmpXYZ123.v", line 1, characters 0-5:\n'
            "Error: Syntax error.\n"
        )
        result = _format_error(stderr, proof)
        assert "tmpXYZ123" not in result
        assert "<proof>" in result

    def test_caret_position(self):
        proof = "  exact (foo bar)."
        stderr = 'File "/tmp/tmp.v", line 1, characters 8-17:\n' "Error: Wrong type.\n"
        result = _format_error(stderr, proof)
        assert "^" in result
        assert "exact (foo bar)." in result

    def test_line_out_of_range(self):
        """Error pointing to line beyond proof should format without crash."""
        proof = "Line 0\n"
        stderr = 'File "/tmp/tmp.v", line 99, characters 0-5:\n' "Error: Some error.\n"
        result = _format_error(stderr, proof)
        assert "Error:" in result

    def test_multiple_errors_only_first(self):
        """Only include up to the first Error, not subsequent ones."""
        proof = "Line 0\nLine 1\nLine 2\n"
        stderr = (
            'File "/tmp/tmp.v", line 1, characters 0-5:\n'
            "Error: First error.\n"
            'File "/tmp/tmp.v", line 3, characters 0-5:\n'
            "Error: Second error.\n"
        )
        result = _format_error(stderr, proof)
        assert "First error" in result
        assert "Second error" not in result

    def test_multiline_error_body(self):
        proof = "Theorem t : nat.\nProof. exact 0. Qed."
        stderr = (
            'File "/tmp/tmp.v", line 1, characters 0-10:\n'
            "Error: In environment\n"
            "Unable to unify.\n"
        )
        result = _format_error(stderr, proof)
        assert "In environment" in result

    def test_large_warnings_before_error(self):
        """Error after 6000+ bytes of warnings must still be found."""
        warning_line = (
            'File "/tmp/tmp.v", line 2, characters 0-75:\n'
            "Warning: Notation overridden.\n"
        )
        warnings = warning_line * 100  # ~7000 bytes of warnings
        error = (
            'File "/tmp/tmp.v", line 50, characters 0-10:\n'
            "Error: The reference foo was not found.\n"
        )
        proof = "\n".join(f"line {i}" for i in range(60))
        result = _format_error(warnings + error, proof)
        assert "Error:" in result
        assert "foo was not found" in result

    def test_duplicate_warnings_deduplicated(self):
        """Identical warnings emitted multiple times should appear only once."""
        proof = "line 0\nline 1\nline 2\nline 3\n"
        # Same warning 3 times, then an error
        warn = (
            'File "/tmp/tmp.v", line 2, characters 0-10:\n'
            "Warning: Notation Nat.mul_mod is deprecated.\n"
        )
        error = (
            'File "/tmp/tmp.v", line 4, characters 0-10:\n' "Error: Tactic failure.\n"
        )
        stderr = warn * 3 + error
        result = _format_error(stderr, proof)
        assert "Error:" in result
        # The warning should appear exactly once, not three times
        assert result.count("Nat.mul_mod") == 1

    def test_distinct_warnings_preserved(self):
        """Different warnings before an error should all be kept."""
        proof = "line 0\nline 1\nline 2\nline 3\n"
        warn_a = (
            'File "/tmp/tmp.v", line 1, characters 0-5:\n' "Warning: Deprecated A.\n"
        )
        warn_b = (
            'File "/tmp/tmp.v", line 2, characters 0-5:\n' "Warning: Deprecated B.\n"
        )
        error = 'File "/tmp/tmp.v", line 3, characters 0-5:\n' "Error: Real error.\n"
        result = _format_error(warn_a + warn_b + error, proof)
        assert "Deprecated A" in result
        assert "Deprecated B" in result
        assert "Error:" in result

    def test_include_warnings_false_strips_warnings(self):
        """With include_warnings=False, only the error is returned."""
        proof = "Line 0\nLine 1\nLine 2\n"
        stderr = (
            'File "/tmp/tmp.v", line 1, characters 0-5:\n'
            "Warning: Something deprecated.\n"
            'File "/tmp/tmp.v", line 2, characters 0-5:\n'
            "Warning: Another deprecation.\n"
            'File "/tmp/tmp.v", line 3, characters 0-5:\n'
            "Error: Real error.\n"
        )
        result = _format_error(stderr, proof, include_warnings=False)
        assert "Real error" in result
        assert "Warning" not in result
        assert "deprecated" not in result

    def test_include_warnings_true_is_default(self):
        """Default behavior includes warnings before the error."""
        proof = "Line 0\nLine 1\nLine 2\n"
        stderr = (
            'File "/tmp/tmp.v", line 1, characters 0-5:\n'
            "Warning: Something deprecated.\n"
            'File "/tmp/tmp.v", line 2, characters 0-5:\n'
            "Error: Real error.\n"
        )
        result = _format_error(stderr, proof)
        assert "deprecated" in result
        assert "Real error" in result

    def test_include_warnings_false_pure_warnings_still_empty(self):
        """Pure warnings with no error still return empty regardless of flag."""
        proof = "Theorem t : True. Proof. exact I. Qed."
        stderr = (
            'File "/tmp/tmp.v", line 1, characters 0-10:\n'
            "Warning: Deprecated feature.\n"
        )
        assert _format_error(stderr, proof, include_warnings=False) == ""
        assert _format_error(stderr, proof, include_warnings=True) == ""

    def test_excess_unique_warnings_capped(self):
        """At most _MAX_FORMAT_WARNINGS unique warnings are included."""
        from rocq_mcp.compile import _MAX_FORMAT_WARNINGS

        proof = "\n".join(f"line {i}" for i in range(20))
        # Generate more unique warnings than the cap
        warnings = "".join(
            f'File "/tmp/tmp.v", line {i}, characters 0-5:\n'
            f"Warning: Unique warning {i}.\n"
            for i in range(10)
        )
        error = (
            'File "/tmp/tmp.v", line 15, characters 0-5:\n' "Error: The actual error.\n"
        )
        result = _format_error(warnings + error, proof)
        assert "The actual error" in result
        # Only the first _MAX_FORMAT_WARNINGS unique warnings should appear
        included = sum(1 for i in range(10) if f"Unique warning {i}" in result)
        assert included == _MAX_FORMAT_WARNINGS

    def test_structured_output_bounded(self):
        """Structured diagnostics output must be bounded to _MAX_ERROR_LENGTH."""
        from rocq_mcp.compile import _MAX_ERROR_LENGTH

        proof = "\n".join(f"line {i}" for i in range(200))
        # Even with warnings within the count cap, a huge error body
        # should be capped
        error_body = "Error: " + "x" * (_MAX_ERROR_LENGTH * 2)
        stderr = f'File "/tmp/tmp.v", line 1, characters 0-5:\n{error_body}\n'
        result = _format_error(stderr, proof)
        assert len(result) <= _MAX_ERROR_LENGTH

    def test_no_diagnostics_output_capped(self):
        """Unstructured stderr must be capped to avoid drowning LLM context."""
        from rocq_mcp.compile import _MAX_ERROR_LENGTH

        huge = "x" * (_MAX_ERROR_LENGTH * 3)
        result = _format_error(huge, "proof")
        assert len(result) <= _MAX_ERROR_LENGTH

    def test_include_warnings_false_unstructured_strips_warning_lines(self):
        """Unstructured fallback path must drop ``Warning:`` lines too."""
        # No ``File "..."`` markers — exercises the unstructured branch.
        stderr = (
            "Warning: deprecated-from-Coq, mathcomp, deprecated\n"
            "Some other context line\n"
        )
        result = _format_error(stderr, "proof", include_warnings=False)
        assert "Warning:" not in result
        assert "deprecated" not in result
        # Non-warning context survives.
        assert "Some other context line" in result

    def test_include_warnings_false_unstructured_keeps_real_errors(self):
        """A non-located rocq c error (e.g. missing binary) still surfaces."""
        stderr = "/usr/local/bin/rocq: command not found\n"
        result = _format_error(stderr, "proof", include_warnings=False)
        assert "command not found" in result


class TestParseCompilerErrorPositions:
    """Test _parse_compiler_error_positions warning filtering."""

    STDERR = (
        'File "/tmp/tmp.v", line 1, characters 0-5:\n'
        "Warning: This is a deprecation.\n"
        'File "/tmp/tmp.v", line 2, characters 0-5:\n'
        "Error: Real error.\n"
    )

    def test_default_includes_warnings(self):
        positions = _parse_compiler_error_positions(self.STDERR)
        assert len(positions) == 2
        kinds = [p["message"].split(":", 1)[0] for p in positions]
        assert "Warning" in kinds
        assert "Error" in kinds

    def test_include_warnings_false_filters_warnings(self):
        positions = _parse_compiler_error_positions(self.STDERR, include_warnings=False)
        assert len(positions) == 1
        assert positions[0]["message"].startswith("Error:")


class TestByteColumnsToCodePoints:
    """rocq c reports byte columns; agent-facing positions are code points."""

    SOURCE = 'Theorem t : True.\n  idtac "ℕ ℤ". exact 0.\n'
    # ``0`` is at code point 21 but byte 25 (ℕ and ℤ are 3 bytes each).
    STDERR = 'File "/tmp/tmp.v", line 2, characters 25-26:\nError: Bad.\n'

    def test_byte_col_to_char(self):
        from rocq_mcp.compile import _byte_col_to_char

        line = '  idtac "ℕ ℤ". exact 0.'
        assert _byte_col_to_char(line, 0) == 0
        assert _byte_col_to_char(line, 9) == 9  # just before ℕ
        assert _byte_col_to_char(line, 12) == 10  # just after ℕ
        assert _byte_col_to_char(line, 10) == 9  # inside ℕ rounds down
        assert _byte_col_to_char(line, 25) == 21
        # Past the end of the line: the overflow is kept.
        assert _byte_col_to_char(line, len(line.encode()) + 1) == len(line) + 1
        assert _byte_col_to_char(None, 27) == 27

    def test_positions_are_code_points(self):
        positions = _parse_compiler_error_positions(self.STDERR, self.SOURCE)
        assert positions[0]["line"] == 1
        assert positions[0]["character"] == 21
        assert positions[0]["end_character"] == 22

    def test_only_newline_ends_a_line(self):
        """Rocq counts lines on ``\n`` only: a form feed (or \x1c, \u2028, ...)
        inside a line must not shift the lines used for the conversion."""
        source = "(* \x0c *) Theorem t : True.\n" + self.SOURCE.split("\n", 1)[1]
        positions = _parse_compiler_error_positions(self.STDERR, source)
        assert positions[0]["character"] == 21
        out = _format_error(self.STDERR, source)
        assert "line 2, characters 21-22:" in out

    def test_format_error_header_and_caret_use_code_points(self):
        out = _format_error(self.STDERR, self.SOURCE)
        assert "line 2, characters 21-22:" in out
        lines = out.splitlines()
        src = next(l for l in lines if "idtac" in l)
        caret = next(l for l in lines if l.strip().startswith("^"))
        assert src[caret.index("^") :] == "0."

    def test_timing_offsets_are_code_points(self):
        from rocq_mcp.compile import _parse_timing_lines

        source = "Definition ℕx := 0.\nDefinition y := 1.\n"
        # rocq c byte offsets: second sentence starts at byte 22 (char 20).
        text = "Chars 0 - 21 [A] 0.1 secs\nChars 22 - 40 [B] 0.2 secs\n"
        entries = _parse_timing_lines(text, source)
        assert entries[0]["characters"] == [0, 19]
        assert entries[1]["characters"] == [20, 38]
        assert entries[1]["line"] == 2
