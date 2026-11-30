"""Tests for the rocq_compile tool.

Tests are grouped into:
- TestCompileSuccess: valid Rocq sources that should compile cleanly
- TestCompileErrors: sources with type errors, syntax errors, missing imports
- TestCompileTimeout: diverging tactic with a short timeout
- TestCompileInputValidation: bad workspace, oversized source, rocq c not on PATH
- TestCompileCleanup: verify no artifacts are left after compilation
"""

from __future__ import annotations

import asyncio
import glob as glob_mod
import pytest

from tests.conftest import (
    COMPILER_AVAILABLE,
    _DEFAULT_STDERR,
    _MockContext,
    _fake_compiler_result,
    _patch_capture_position_state,
    _patch_compile_error,
    make_lifespan_state,
)
from rocq_mcp.server import _PYTANQUE_NOT_INSTALLED_HINT, rocq_compile

pytestmark = pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")


def _call_rocq_compile(**kwargs):
    """Run the async server wrapper from synchronous tests."""
    return asyncio.run(rocq_compile(**kwargs))


# ---------------------------------------------------------------------------
# Success cases
# ---------------------------------------------------------------------------


class TestCompileSuccess:
    """Sources that compile without error."""

    def test_simple_proof(self, workspace, simple_proof):
        result = _call_rocq_compile(source=simple_proof, workspace=str(workspace))
        assert result["success"] is True

    def test_empty_source(self, workspace):
        """An empty file is valid Rocq source."""
        result = _call_rocq_compile(source="", workspace=str(workspace))
        assert result["success"] is True

    def test_braces_in_proof(self, workspace, braces_proof):
        """Proofs using { } subgoal braces must not confuse f-string templates."""
        result = _call_rocq_compile(source=braces_proof, workspace=str(workspace))
        assert result["success"] is True

    def test_multiline_import(self, workspace, multiline_import_proof):
        """Multi-line From ... Require Import must compile correctly."""
        result = _call_rocq_compile(
            source=multiline_import_proof, workspace=str(workspace)
        )
        assert result["success"] is True


# ---------------------------------------------------------------------------
# Error cases
# ---------------------------------------------------------------------------


class TestCompileErrors:
    """Sources that should fail compilation with a clear error."""

    def test_type_error(self, workspace):
        """A proof of an obviously false statement must fail."""
        source = "Theorem bad : nat = bool.\n" "Proof. reflexivity. Qed.\n"
        result = _call_rocq_compile(source=source, workspace=str(workspace))
        assert result["success"] is False
        assert "error" in result
        assert len(result["error"]) > 0

    def test_syntax_error(self, workspace):
        """Malformed syntax should produce a compilation error."""
        source = "Theorem bad : .\nQed.\n"
        result = _call_rocq_compile(source=source, workspace=str(workspace))
        assert result["success"] is False
        assert "error" in result

    def test_missing_import(self, workspace):
        """Using R without importing Reals should fail."""
        source = "Theorem test : forall x : R, x = x.\n" "Proof. reflexivity. Qed.\n"
        result = _call_rocq_compile(source=source, workspace=str(workspace))
        assert result["success"] is False
        assert "error" in result


# ---------------------------------------------------------------------------
# Timeout
# ---------------------------------------------------------------------------


class TestCompileTimeout:
    """Diverging tactics should trigger timeout."""

    def test_diverging_tactic(self, workspace, timeout_proof):
        result = _call_rocq_compile(
            source=timeout_proof, workspace=str(workspace), timeout=3
        )
        assert result["success"] is False
        assert "timed out" in result["error"].lower()


# ---------------------------------------------------------------------------
# include_warnings=False end-to-end (uses real rocq c)
# ---------------------------------------------------------------------------


class TestIncludeWarningsEndToEnd:
    """Regression: include_warnings=False must drop *all* warning text from
    the response body, regardless of warning category."""

    # A source that compiles successfully but emits a deprecation warning
    # whose location matches the structured-position regex.  ``foo`` is
    # marked deprecated and immediately referenced.
    DEPRECATION_SOURCE = (
        '#[deprecated(since="test")]\n'
        "Definition foo : nat := 42.\n\n"
        "Theorem t : foo = 42.\n"
        "Proof. reflexivity. Qed.\n"
    )

    # A source that fails compilation *and* emits a deprecation warning.
    DEPRECATION_WITH_ERROR_SOURCE = (
        '#[deprecated(since="test")]\n'
        "Definition foo : nat := 42.\n\n"
        "Theorem t : foo = 99.\n"
        "Proof. reflexivity. Qed.\n"
    )

    def test_compile_success_with_warning_no_warning_text_in_output(self, workspace):
        """A clean compile with a deprecation warning, include_warnings=False:
        the response body must contain no warning text."""
        result = _call_rocq_compile(
            source=self.DEPRECATION_SOURCE,
            workspace=str(workspace),
            include_warnings=False,
        )
        assert result["success"] is True
        # Successful compile output should not contain warning text.
        body_text = " ".join(str(v) for v in result.values())
        assert "Warning:" not in body_text
        assert "deprecated" not in body_text.lower()

    def test_compile_failure_with_warning_no_warning_text(self, workspace):
        """Failure path with deprecation warning + error: include_warnings=False
        must drop the warning while preserving the error and structured
        positions."""
        result = _call_rocq_compile(
            source=self.DEPRECATION_WITH_ERROR_SOURCE,
            workspace=str(workspace),
            include_warnings=False,
        )
        assert result["success"] is False
        # Whole response body — error string + error_positions + hint.
        # No warning text anywhere in it.
        import json

        body_text = json.dumps(result)
        assert "Warning:" not in body_text
        assert "deprecated" not in body_text.lower()
        # Real error must still surface.
        assert "Unable to unify" in result["error"] or "99" in result["error"]
        # error_positions should not include the warning entry.
        for pos in result.get("error_positions", []):
            assert not pos["message"].startswith("Warning:")

    def test_compile_failure_default_includes_warning(self, workspace):
        """Same source, default include_warnings=True: warning is visible."""
        result = _call_rocq_compile(
            source=self.DEPRECATION_WITH_ERROR_SOURCE,
            workspace=str(workspace),
        )
        assert result["success"] is False
        # Warning text appears somewhere (either in error string or
        # error_positions).
        import json

        body_text = json.dumps(result)
        assert "deprecated" in body_text.lower()


# ---------------------------------------------------------------------------
# Input validation
# ---------------------------------------------------------------------------


class TestCompileInputValidation:
    """Edge cases around bad inputs (no rocq c needed for some of these)."""

    def test_bad_workspace(self):
        """Non-existent workspace should return a clear error."""
        result = _call_rocq_compile(source="", workspace="/nonexistent/path/xyz")
        assert result["success"] is False
        assert (
            "not exist" in result["error"].lower()
            or "not found" in result["error"].lower()
            or "does not exist" in result["error"].lower()
        )

    def test_oversized_source(self, workspace):
        """Source exceeding ROCQ_MAX_SOURCE_SIZE should be rejected early."""
        result = _call_rocq_compile(source="x" * 2_000_000, workspace=str(workspace))
        assert result["success"] is False
        assert "size" in result["error"].lower()

    def test_compiler_not_on_path(self, workspace, monkeypatch):
        """When ROCQ_COMPILER_BINARY points to a non-existent binary, report error."""
        monkeypatch.setattr(
            "rocq_mcp.server.ROCQ_COMPILER_BINARY", "nonexistent_compiler_binary_xyz"
        )
        result = _call_rocq_compile(source="", workspace=str(workspace))
        assert result["success"] is False
        assert "not found" in result["error"].lower()


# ---------------------------------------------------------------------------
# Cleanup
# ---------------------------------------------------------------------------


class TestCompileCleanup:
    """Compilation should not leave temp files behind."""

    def test_no_artifacts_left(self, workspace, simple_proof):
        before = set(glob_mod.glob(str(workspace / "*")))
        _call_rocq_compile(source=simple_proof, workspace=str(workspace))
        after = set(glob_mod.glob(str(workspace / "*")))
        assert before == after, f"Leftover artifacts: {after - before}"

    def test_no_artifacts_on_error(self, workspace):
        """Even on compilation error, temp files should be cleaned up."""
        source = "Theorem bad : .\nQed.\n"
        before = set(glob_mod.glob(str(workspace / "*")))
        _call_rocq_compile(source=source, workspace=str(workspace))
        after = set(glob_mod.glob(str(workspace / "*")))
        assert before == after, f"Leftover artifacts: {after - before}"

    def test_no_artifacts_on_timeout(self, workspace, timeout_proof):
        """Even on timeout, temp files should be cleaned up."""
        before = set(glob_mod.glob(str(workspace / "*")))
        _call_rocq_compile(source=timeout_proof, workspace=str(workspace), timeout=3)
        after = set(glob_mod.glob(str(workspace / "*")))
        assert before == after, f"Leftover artifacts: {after - before}"


# ---------------------------------------------------------------------------
# Regression: warnings-before-error truncation bug
# ---------------------------------------------------------------------------


class TestCompileWarningsTruncation:
    """Ensure rocq c failures are detected even when stderr starts with
    voluminous warnings (e.g. math-comp coercion ambiguity notices) that
    exceed the internal _MAX_ERROR_LENGTH budget.

    Regression test for: stderr[:4000] contained only warnings → _format_error
    returned "" → rocq_compile falsely reported success despite returncode != 0.
    """

    @staticmethod
    def _make_fake_result(stderr, returncode=1):
        return {
            "returncode": returncode,
            "stdout": "",
            "stderr": stderr,
            "timed_out": False,
        }

    @staticmethod
    def _big_warnings(min_bytes=6000):
        """Generate structured warnings exceeding the given byte count."""
        warning_line = (
            'File "/tmp/tmp.v", line 2, characters 0-75:\n'
            "Warning: Notation overridden.\n"
        )
        return warning_line * (min_bytes // len(warning_line) + 1)

    def test_error_after_large_warnings_detected(self, workspace, monkeypatch):
        """When warnings exceed _MAX_ERROR_LENGTH and the error is at the end,
        rocq_compile must still report failure with the actual error content."""
        from rocq_mcp import compile as _compile

        warnings = self._big_warnings()
        error = (
            'File "/tmp/tmp.v", line 50, characters 11-41:\n'
            "Error: The LHS of map_trmx does not match any subterm of the goal\n"
        )
        fake_stderr = warnings + error
        assert len(warnings) > _compile._MAX_ERROR_LENGTH

        monkeypatch.setattr(
            _compile,
            "_run_compiler",
            lambda *a, **kw: self._make_fake_result(fake_stderr),
        )

        source = "Theorem t : True. Proof. exact I. Qed."
        result = _call_rocq_compile(source=source, workspace=str(workspace))

        assert (
            result["success"] is False
        ), "rocq_compile must not report success when rocq c exits with code 1"
        assert (
            "map_trmx" in result["error"]
        ), "Error content must be preserved, not lost to warning truncation"

    def test_genuine_pure_warnings_still_succeed(self, workspace, monkeypatch):
        """When returncode == 0, warnings-only stderr is still success."""
        from rocq_mcp import compile as _compile

        monkeypatch.setattr(
            _compile,
            "_run_compiler",
            lambda *a, **kw: self._make_fake_result(
                'File "/tmp/tmp.v", line 1, characters 0-10:\nWarning: Deprecated.\n',
                returncode=0,
            ),
        )

        source = "Theorem t : True. Proof. exact I. Qed."
        result = _call_rocq_compile(source=source, workspace=str(workspace))
        assert result["success"] is True

    def test_empty_stderr_nonzero_returncode(self, workspace, monkeypatch):
        """Empty stderr with returncode != 0 must report failure, not success."""
        from rocq_mcp import compile as _compile

        monkeypatch.setattr(
            _compile,
            "_run_compiler",
            lambda *a, **kw: self._make_fake_result(""),
        )

        result = _call_rocq_compile(source="x", workspace=str(workspace))
        assert result["success"] is False
        assert "rocq c exited with code" in result["error"]

    def test_whitespace_only_stderr_nonzero_returncode(self, workspace, monkeypatch):
        """Whitespace-only stderr with non-zero returncode must still fail."""
        from rocq_mcp import compile as _compile

        monkeypatch.setattr(
            _compile,
            "_run_compiler",
            lambda *a, **kw: self._make_fake_result("   \n\n  "),
        )

        result = _call_rocq_compile(source="x", workspace=str(workspace))
        assert result["success"] is False
        assert "rocq c exited with code" in result["error"]

    def test_only_warnings_nonzero_returncode(self, workspace, monkeypatch):
        """Structured warnings but no Error + returncode != 0: must fail
        with the raw warning tail as fallback (not empty error)."""
        from rocq_mcp import compile as _compile

        warnings = self._big_warnings()
        monkeypatch.setattr(
            _compile,
            "_run_compiler",
            lambda *a, **kw: self._make_fake_result(warnings),
        )

        result = _call_rocq_compile(source="x", workspace=str(workspace))
        assert result["success"] is False
        assert "Notation overridden" in result["error"]

    def test_include_warnings_false_strips_warnings(self, workspace, monkeypatch):
        """include_warnings=False must flow through to _format_error and
        exclude warnings from the error output."""
        from rocq_mcp import compile as _compile

        warn = (
            'File "/tmp/tmp.v", line 1, characters 0-5:\n'
            "Warning: Something deprecated.\n"
        )
        error = (
            'File "/tmp/tmp.v", line 2, characters 0-10:\n'
            "Error: Tactic failure: Cannot find witness.\n"
        )
        monkeypatch.setattr(
            _compile,
            "_run_compiler",
            lambda *a, **kw: self._make_fake_result(warn + error),
        )

        result = _call_rocq_compile(
            source="x",
            workspace=str(workspace),
            include_warnings=False,
        )
        assert result["success"] is False
        assert "Tactic failure" in result["error"]
        assert "deprecated" not in result["error"]

    def test_output_bounded_many_unique_warnings(self, workspace, monkeypatch):
        """Even with many unique warnings, output must be bounded."""
        from rocq_mcp import compile as _compile

        # 50 distinct warnings + 1 error
        warnings = "".join(
            f'File "/tmp/tmp.v", line {i}, characters 0-10:\n'
            f"Warning: Unique warning number {i}.\n"
            for i in range(50)
        )
        error = (
            'File "/tmp/tmp.v", line 99, characters 0-10:\n' "Error: Real error here.\n"
        )
        monkeypatch.setattr(
            _compile,
            "_run_compiler",
            lambda *a, **kw: self._make_fake_result(warnings + error),
        )

        result = _call_rocq_compile(source="x", workspace=str(workspace))
        assert result["success"] is False
        assert "Real error here" in result["error"]
        assert len(result["error"]) <= _compile._MAX_ERROR_LENGTH


# ---------------------------------------------------------------------------
# Proof-state capture on compile errors
#
# These tests exercise the orchestration path
#     run_compile_with_state -> _capture_compile_error_state
#                              -> capture_position_state (mocked)
#                              -> _merge_compile_error_state
# All mocks attach at ``capture_position_state`` (the boundary between the
# orchestrator and the PYROCQ subprocess) so that the status-derivation logic
# inside ``_capture_compile_error_state`` is actually exercised.
#
# ``_fake_compiler_result``, ``_patch_compile_error``,
# ``_patch_capture_position_state``, and ``_DEFAULT_STDERR`` live in
# ``tests/conftest.py`` so they are reusable across compile / compile_file
# test modules.
# ---------------------------------------------------------------------------


class TestStateCaptureStatus:
    """Status-derivation tests: mock ``capture_position_state``, not higher."""

    pytestmark = []

    def test_warning_before_error_uses_error_position(self, workspace, monkeypatch):
        """State capture must target the first Error, not a preceding Warning."""
        stderr = (
            'File "/tmp/tmp.v", line 1, characters 0-5:\n'
            "Warning: Deprecated.\n"
            'File "/tmp/tmp.v", line 5, characters 3-11:\n'
            "Error: Real failure.\n"
        )
        _patch_compile_error(monkeypatch, stderr)
        from rocq_mcp import server as _server

        captured: dict = {}

        async def _mock_cps(**kwargs):
            captured.update(kwargs)
            return {"success": False, "error": "boom", "pyrocq_restarted": True}

        _patch_capture_position_state(monkeypatch, _mock_cps)

        asyncio.run(
            _server.run_compile_with_state(
                "x",
                str(workspace),
                60,
                lifespan_state=make_lifespan_state(),
            )
        )

        # First Error is on the second diagnostic block: line 5 (1-based)
        # -> 4 (0-based); character 3.
        assert captured["line"] == 4
        assert captured["character"] == 3

    @pytest.mark.parametrize(
        "test_id, mock_return, expected_status",
        [
            (
                "timeout",
                {
                    "success": False,
                    "error": "Compile error state capture timed out after 5.0s.",
                    "pyrocq_restarted": True,
                    "reason": "timeout",
                },
                "timeout",
            ),
            (
                "crashed_pyrocq_restarted",
                {
                    "success": False,
                    "error": "Pyrocq process died: BrokenPipeError",
                    "pyrocq_restarted": True,
                    "reason": "crashed",
                },
                "crashed",
            ),
            (
                "lock_contended",
                {
                    "success": False,
                    "error": (
                        "Compile error state capture: pyrocq is busy "
                        "(lock contention). Try again."
                    ),
                    "reason": "lock_contended",
                },
                "lock_contended",
            ),
            (
                "unavailable",
                # Reference the single source of truth for the install hint
                # so this test cannot pin a stale recipe (round-3 doc-
                # specialist finding: a phantom ``[interactive]`` extra used
                # to live here verbatim and quietly survived two fixes).
                {
                    "success": False,
                    "error": _PYTANQUE_NOT_INSTALLED_HINT,
                    "reason": "unavailable",
                },
                "unavailable",
            ),
            (
                "default_to_crashed_when_no_reason",
                {"success": False, "error": "Pyrocq died unexpectedly"},
                "crashed",
            ),
        ],
        ids=lambda v: v if isinstance(v, str) else None,
    )
    def test_status_from_capture_failure(
        self, workspace, monkeypatch, test_id, mock_return, expected_status
    ):
        """Failure dicts returned by capture_position_state map to status."""
        _patch_compile_error(monkeypatch, _DEFAULT_STDERR)
        from rocq_mcp import server as _server

        async def _mock_cps(**_kwargs):
            return mock_return

        _patch_capture_position_state(monkeypatch, _mock_cps)

        result = asyncio.run(
            _server.run_compile_with_state(
                "x",
                str(workspace),
                60,
                lifespan_state=make_lifespan_state(),
            )
        )

        assert result["state_capture_status"] == expected_status
        assert "state_id" not in result
        # Original compile error and rocq_start hint must survive any
        # non-"ok" capture outcome.
        assert "Real failure" in result["error"]
        assert "Use rocq_start" in result["hint"]

    def test_status_unavailable_when_import_fails(self, workspace, monkeypatch):
        """Forced ImportError on rocq_mcp.interactive -> status='unavailable'."""
        import sys

        _patch_compile_error(monkeypatch, _DEFAULT_STDERR)
        from rocq_mcp import server as _server

        # Setting the module to None makes ``from rocq_mcp.interactive import ...``
        # raise ImportError at runtime.
        monkeypatch.setitem(sys.modules, "rocq_mcp.interactive", None)

        result = asyncio.run(
            _server.run_compile_with_state(
                "x",
                str(workspace),
                60,
                lifespan_state=make_lifespan_state(),
            )
        )

        assert result["state_capture_status"] == "unavailable"
        assert "state_id" not in result
        assert "Use rocq_start" in result["hint"]

    def test_status_no_position_when_no_error_positions(self, workspace, monkeypatch):
        """When the rocq c result lacks ``error_positions`` capture is not attempted."""
        from rocq_mcp import compile as _compile
        from rocq_mcp import server as _server

        # stderr that produces no File-line entries -> _format_error returns
        # empty -> _build_compile_result falls through to the no-position
        # fallback (no ``error_positions`` key in the result dict).
        monkeypatch.setattr(
            _compile,
            "_run_compiler",
            lambda *a, **kw: _fake_compiler_result(
                "Toplevel: unstructured error, no File-line marker.\n"
            ),
        )

        called = {"hit": False}

        async def _mock_cps(**kwargs):
            called["hit"] = True
            return {
                "success": True,
                "state_id": 1,
                "goals": "|- True",
                "file": "<proof>",
                "theorem": "@pos(0,0)",
                "proof_finished": False,
            }

        _patch_capture_position_state(monkeypatch, _mock_cps)

        result = asyncio.run(
            _server.run_compile_with_state(
                "x",
                str(workspace),
                60,
                lifespan_state=make_lifespan_state(),
            )
        )

        assert result["success"] is False
        assert result["state_capture_status"] == "no_position"
        assert "state_id" not in result
        assert called["hit"] is False, "capture must not run when no error_positions"

    def test_status_crashed_when_temp_file_io_fails(self, workspace, monkeypatch):
        """OSError on tempfile creation -> status='crashed', capture not invoked."""
        _patch_compile_error(monkeypatch, _DEFAULT_STDERR)
        from rocq_mcp import server as _server

        called = {"hit": False}

        async def _mock_cps(**kwargs):
            called["hit"] = True
            return {"success": True, "state_id": 1, "goals": "|- True"}

        _patch_capture_position_state(monkeypatch, _mock_cps)

        def _raise_oserror(*args, **kwargs):
            raise OSError("disk full")

        from rocq_mcp import compile_enrichment as _ce

        monkeypatch.setattr(_ce.tempfile, "NamedTemporaryFile", _raise_oserror)

        result = asyncio.run(
            _server.run_compile_with_state(
                "x",
                str(workspace),
                60,
                lifespan_state=make_lifespan_state(),
            )
        )

        assert result["state_capture_status"] == "crashed"
        assert "state_id" not in result
        assert "Use rocq_start" in result["hint"]
        assert called["hit"] is False

    def test_no_status_field_on_success(self, workspace, monkeypatch):
        """Successful compile must not carry state_capture_status."""
        from rocq_mcp import compile as _compile
        from rocq_mcp import server as _server

        monkeypatch.setattr(
            _compile,
            "_run_compiler",
            lambda *a, **kw: _fake_compiler_result("", returncode=0),
        )

        result = asyncio.run(
            _server.run_compile_with_state(
                "x",
                str(workspace),
                60,
                lifespan_state=make_lifespan_state(),
            )
        )

        assert result["success"] is True
        assert "state_capture_status" not in result

    def test_enrichment_timeout_capped_at_5s(self, workspace, monkeypatch):
        """The capture-side timeout must be min(pyrocq_timeout, 5.0)."""
        _patch_compile_error(monkeypatch, _DEFAULT_STDERR)
        from rocq_mcp import server as _server

        recorded: dict = {}

        async def _mock_cps(**kwargs):
            recorded["timeout"] = kwargs.get("timeout")
            return {"success": False, "error": "boom", "pyrocq_restarted": True}

        _patch_capture_position_state(monkeypatch, _mock_cps)

        asyncio.run(
            _server.run_compile_with_state(
                "x",
                str(workspace),
                60,
                # pyrocq_timeout 30 must be capped to 5.0 by the orchestration.
                lifespan_state=make_lifespan_state(),
            )
        )

        assert recorded["timeout"] == 5.0

    def test_enrichment_timeout_floor_when_pyrocq_timeout_below_cap(
        self, workspace, monkeypatch
    ):
        """When pyrocq_timeout < 5.0, the recorded timeout is the lower pyrocq_timeout."""
        _patch_compile_error(monkeypatch, _DEFAULT_STDERR)
        from rocq_mcp import server as _server

        recorded: dict = {}

        async def _mock_cps(**kwargs):
            recorded["timeout"] = kwargs.get("timeout")
            return {"success": False, "error": "boom", "pyrocq_restarted": True}

        _patch_capture_position_state(monkeypatch, _mock_cps)

        asyncio.run(
            _server.run_compile_with_state(
                "x",
                str(workspace),
                60,
                lifespan_state=make_lifespan_state(pyrocq_timeout=2.0),
            )
        )

        assert recorded["timeout"] == 2.0


# ---------------------------------------------------------------------------
# Wrapper forwarding
# ---------------------------------------------------------------------------


class TestRocqCompileWrapper:
    """The server wrapper should forward ctx.lifespan_context."""

    pytestmark = []

    def test_ctx_forwarded(self, monkeypatch, tmp_path):
        import rocq_mcp.server as _server

        captured = {}

        async def mock_run_compile_with_state(
            source,
            workspace,
            timeout,
            include_warnings,
            lifespan_state=None,
        ):
            captured.update(
                {
                    "source": source,
                    "workspace": workspace,
                    "timeout": timeout,
                    "include_warnings": include_warnings,
                    "lifespan_state": lifespan_state,
                }
            )
            return {"success": True, "output": "mock"}

        monkeypatch.setattr(_server, "_validate_workspace", lambda ws: None)
        monkeypatch.setattr(
            _server, "run_compile_with_state", mock_run_compile_with_state
        )

        mock_ctx = _MockContext({"pyrocq_client": None})

        result = _call_rocq_compile(
            source="Check nat.",
            workspace=str(tmp_path),
            timeout=7,
            include_warnings=False,
            ctx=mock_ctx,
        )

        assert result["success"] is True
        assert captured["source"] == "Check nat."
        assert captured["workspace"] == str(tmp_path)
        assert captured["timeout"] == 7
        assert captured["include_warnings"] is False
        assert captured["lifespan_state"] is mock_ctx.lifespan_context
