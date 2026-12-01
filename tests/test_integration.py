"""End-to-end integration tests.

TestCompileVerifyWorkflow: compile then verify (require rocq c)
TestSharedDefsVerifyWorkflow: Phase 2 shared-defs verify (require rocq c + pyrocq)
TestQueryStepWorkflow: query then start+check (require pyrocq)
"""

from __future__ import annotations

import asyncio
import glob as glob_mod
import os
import re
from pathlib import Path

import pytest

from tests.conftest import COMPILER_AVAILABLE, PYROCQ_AVAILABLE, _MockContext


def _call_rocq_compile(**kwargs):
    """Run the async server wrapper from synchronous tests."""
    from rocq_mcp.server import rocq_compile

    return asyncio.run(rocq_compile(**kwargs))


# =========================================================================
# Compile -> Verify workflow (Phase 0)
# =========================================================================


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestCompileVerifyWorkflow:
    """End-to-end: compile succeeds, then verify checks correctness."""

    async def test_compile_then_verify_good_proof(
        self, workspace, simple_proof, simple_problem_statement
    ):
        """Full happy path: compile succeeds -> verify succeeds."""
        from rocq_mcp.server import rocq_compile, rocq_verify

        compile_result = await rocq_compile(
            source=simple_proof, workspace=str(workspace)
        )
        assert compile_result["success"] is True

        verify_result = await rocq_verify(
            proof=simple_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert verify_result["success"] is True

    async def test_compile_then_verify_cheat(
        self, workspace, cheating_proof, simple_problem_statement
    ):
        """Cheat is rejected: either compilation fails or verify catches it."""
        from rocq_mcp.server import rocq_compile, rocq_verify

        compile_result = await rocq_compile(
            source=cheating_proof, workspace=str(workspace)
        )
        # The cheat may or may not compile (depends on exact Rocq version).
        # If compilation already rejects it, the cheat is caught — test passes.
        if not compile_result["success"]:
            return
        # If it compiles, verify must catch it.
        verify_result = await rocq_verify(
            proof=cheating_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert verify_result["success"] is False

    async def test_classical_axiom_accepted(
        self, workspace, classical_proof, classical_problem
    ):
        """Proof using classical logic passes both compile and verify."""
        from rocq_mcp.server import rocq_compile, rocq_verify

        compile_result = await rocq_compile(
            source=classical_proof, workspace=str(workspace)
        )
        assert compile_result["success"] is True

        verify_result = await rocq_verify(
            proof=classical_proof,
            problem_name="lem_example",
            problem_statement=classical_problem,
            workspace=str(workspace),
        )
        assert verify_result["success"] is True

    async def test_axiom_spoofing_rejected_end_to_end(
        self, workspace, axiom_spoofing_proof
    ):
        """CRITICAL: end-to-end test that axiom spoofing is caught.

        The proof declares ``Axiom classic : False`` (NOT from stdlib) and
        uses it to prove ``1 = 2``. Compile may succeed, but verify must
        reject it because ``M.classic`` is not a standard axiom.
        """
        from rocq_mcp.server import rocq_compile, rocq_verify

        compile_result = await rocq_compile(
            source=axiom_spoofing_proof, workspace=str(workspace)
        )
        if not compile_result["success"]:
            pytest.skip("axiom spoofing proof did not compile on this Rocq version")
        problem = "Theorem anything : 1 = 2.\nAdmitted.\n"
        verify_result = await rocq_verify(
            proof=axiom_spoofing_proof,
            problem_name="anything",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert verify_result["success"] is False

    async def test_admitted_proof_rejected_end_to_end(
        self, workspace, admitted_proof, simple_problem_statement
    ):
        """Proof with an Admitted helper: compile passes, verify must reject."""
        from rocq_mcp.server import rocq_compile, rocq_verify

        compile_result = await rocq_compile(
            source=admitted_proof, workspace=str(workspace)
        )
        assert compile_result["success"] is True
        verify_result = await rocq_verify(
            proof=admitted_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert verify_result["success"] is False

    async def test_print_assumptions_injection_rejected(self, workspace):
        """CRITICAL: Print Assumptions stdout injection must not bypass verification.

        The proof injects ``Print Assumptions clean.`` inside Module M,
        producing ``Closed under the global context`` on stdout before the
        template's real ``Print Assumptions`` output.  The parser must use
        the LAST output block and correctly detect the Admitted helper.
        """
        from rocq_mcp.server import rocq_compile, rocq_verify

        injection_proof = (
            "From Coq Require Import Arith.\n\n"
            "Lemma helper : forall n : nat, n + 0 = n. Admitted.\n"
            "Lemma clean : True. Proof. exact I. Qed.\n"
            "Print Assumptions clean.\n\n"
            "Theorem add_0_r : forall n : nat, n + 0 = n.\n"
            "Proof.\n"
            "  intros n. apply helper.\n"
            "Qed.\n"
        )
        problem = (
            "From Coq Require Import Arith.\n\n"
            "Theorem add_0_r : forall n : nat, n + 0 = n.\n"
            "Admitted.\n"
        )
        compile_result = await rocq_compile(
            source=injection_proof, workspace=str(workspace)
        )
        assert compile_result["success"] is True

        verify_result = await rocq_verify(
            proof=injection_proof,
            problem_name="add_0_r",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert verify_result["success"] is False, (
            "Print Assumptions stdout injection bypassed verification! "
            f"Result: {verify_result}"
        )

    def test_compile_rejects_forbidden_redirect(self, workspace):
        """rocq_compile must reject source containing Redirect."""
        from rocq_mcp.server import rocq_compile

        result = _call_rocq_compile(
            source='Redirect "/tmp/evil" Print nat.\nTheorem t : True. Proof. exact I. Qed.',
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert "forbidden" in result["error"].lower()

    def test_compile_rejects_forbidden_load(self, workspace):
        """rocq_compile must reject source containing Load."""
        from rocq_mcp.server import rocq_compile

        result = _call_rocq_compile(
            source='Load "evil".\nTheorem t : True. Proof. exact I. Qed.',
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert "forbidden" in result["error"].lower()

    def test_compile_rejects_forbidden_drop(self, workspace):
        """rocq_compile must reject source containing Drop."""
        from rocq_mcp.server import rocq_compile

        result = _call_rocq_compile(
            source="Drop.\nTheorem t : True. Proof. exact I. Qed.",
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert "forbidden" in result["error"].lower()

    def test_compile_with_coqproject(self, tmp_path):
        """rocq_compile resolves local imports via _CoqProject flags."""
        import subprocess

        from rocq_mcp.server import rocq_compile, _compiler_argv

        # Set up a mini project with a helper module
        (tmp_path / "_CoqProject").write_text("-Q . TestProj\n")
        (tmp_path / "Helper.v").write_text("Definition my_const : nat := 42.\n")

        # Compile Helper.v directly with rocq c to produce Helper.vo
        subprocess.run(
            [*_compiler_argv(), "-Q", ".", "TestProj", "Helper.v"],
            cwd=str(tmp_path),
            check=True,
        )

        # Now compile source that imports Helper via rocq_compile
        result = _call_rocq_compile(
            source=(
                "From TestProj Require Import Helper.\n" "Definition x := my_const.\n"
            ),
            workspace=str(tmp_path),
        )
        assert result["success"] is True, f"Failed: {result.get('error', '')}"

    async def test_verify_with_coqproject(self, tmp_path):
        """rocq_verify works with local imports resolved via _CoqProject."""
        import subprocess

        from rocq_mcp.server import rocq_compile, rocq_verify, _compiler_argv

        # Set up a mini project
        (tmp_path / "_CoqProject").write_text("-Q . TestProj\n")
        (tmp_path / "Helper.v").write_text("Definition my_const : nat := 42.\n")
        subprocess.run(
            [*_compiler_argv(), "-Q", ".", "TestProj", "Helper.v"],
            cwd=str(tmp_path),
            check=True,
        )

        proof = (
            "From TestProj Require Import Helper.\n"
            "Theorem t : my_const = 42.\n"
            "Proof. reflexivity. Qed.\n"
        )
        problem = (
            "From TestProj Require Import Helper.\n"
            "Theorem t : my_const = 42.\n"
            "Admitted.\n"
        )

        compile_result = await rocq_compile(source=proof, workspace=str(tmp_path))
        assert compile_result["success"] is True

        verify_result = await rocq_verify(
            proof=proof,
            problem_name="t",
            problem_statement=problem,
            workspace=str(tmp_path),
        )
        assert (
            verify_result["success"] is True
        ), f"Verify failed: {verify_result.get('error', '')}"

    async def test_no_artifacts_after_workflow(
        self, workspace, simple_proof, simple_problem_statement
    ):
        """No temp files should remain after a full compile+verify cycle."""
        from rocq_mcp.server import rocq_compile, rocq_verify

        before = set(glob_mod.glob(str(workspace / "*")))
        await rocq_compile(source=simple_proof, workspace=str(workspace))
        await rocq_verify(
            proof=simple_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        after = set(glob_mod.glob(str(workspace / "*")))
        assert before == after, f"Leftover artifacts: {after - before}"

    async def test_multiline_import_compile_verify(
        self, workspace, multiline_import_proof
    ):
        """Multi-line From...Require Import works end-to-end."""
        from rocq_mcp.server import rocq_compile, rocq_verify

        compile_result = await rocq_compile(
            source=multiline_import_proof, workspace=str(workspace)
        )
        assert compile_result["success"] is True

        problem = (
            "From Coq Require Import\n"
            "  Arith\n"
            "  Lia.\n\n"
            "Theorem test : forall n : nat, n + 0 = n.\n"
            "Admitted.\n"
        )
        verify_result = await rocq_verify(
            proof=multiline_import_proof,
            problem_name="test",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert verify_result["success"] is True


# =========================================================================
# Shared-defs (Phase 2) verify workflow (require rocq c + pyrocq)
# =========================================================================


@pytest.mark.skipif(
    not (COMPILER_AVAILABLE and PYROCQ_AVAILABLE),
    reason="rocq c and pyrocq required for compile error state capture",
)
class TestCompileErrorStateWorkflow:
    """End-to-end: compile errors should include the current proof state."""

    @pytest.fixture
    def lifespan_state(self):
        from rocq_mcp.server import _invalidate_pyrocq

        state = {
            "pyrocq_client": None,
            "pyrocq_timeout": 30.0,
            "current_workspace": None,
        }
        yield state
        _invalidate_pyrocq(state)

    async def test_compile_includes_error_state(self, lifespan_state, workspace):
        """rocq_compile attaches a recoverable state with status ``ok``."""
        from rocq_mcp.server import rocq_compile

        source = "Theorem bad : True.\n" "Proof.\n" "  exact 0.\n" "Qed.\n"
        ctx = _MockContext(lifespan_state)

        result = await rocq_compile(source=source, workspace=str(workspace), ctx=ctx)

        assert result["success"] is False
        assert result["state_capture_status"] == "ok"
        assert isinstance(result["state_id"], int)
        assert "|-True" in result["goals"]
        assert result["file"] == "<proof>"
        # Position is on line 2 (0-indexed: the `exact 0.` line);
        # the column is set by rocq c and may shift across Rocq versions.
        assert result["theorem"].startswith("@pos(2,")
        assert result["proof_finished"] is False
        # Hint must be rewritten when capture is actionable.
        assert f"rocq_check(from_state={result['state_id']})" in result["hint"]

    async def test_compile_file_includes_error_state(self, lifespan_state, workspace):
        """rocq_compile_file attaches a recoverable state with status ``ok``."""
        from rocq_mcp.server import rocq_compile_file

        path = workspace / "error_state_test.v"
        path.write_text("Theorem bad : True.\n" "Proof.\n" "  exact 0.\n" "Qed.\n")
        ctx = _MockContext(lifespan_state)

        result = await rocq_compile_file(
            file="error_state_test.v",
            workspace=str(workspace),
            ctx=ctx,
        )

        assert result["success"] is False
        assert result["state_capture_status"] == "ok"
        assert isinstance(result["state_id"], int)
        assert "|-True" in result["goals"]
        assert result["file"] == "error_state_test.v"
        assert result["theorem"].startswith("@pos(2,")
        assert result["proof_finished"] is False
        assert f"rocq_check(from_state={result['state_id']})" in result["hint"]

    async def test_state_id_is_consumable_by_rocq_check(
        self, lifespan_state, workspace
    ):
        """The state_id from a real compile failure is usable by rocq_check."""
        from rocq_mcp.server import rocq_compile, rocq_check

        source = "Theorem bad : True.\n" "Proof.\n" "  exact 0.\n" "Qed.\n"
        ctx = _MockContext(lifespan_state)

        compile_result = await rocq_compile(
            source=source, workspace=str(workspace), ctx=ctx
        )
        assert compile_result["success"] is False
        assert compile_result["state_capture_status"] == "ok"
        state_id = compile_result["state_id"]

        check_result = await rocq_check(
            body="exact I.",
            from_state=state_id,
            ctx=ctx,
        )
        assert check_result["success"] is True
        assert check_result["proof_finished"] is True
        # rocq_check should advance to a fresh state after the recovery.
        assert check_result["state_id"] != state_id

    async def test_non_ascii_line_uses_code_point_columns(
        self, lifespan_state, workspace
    ):
        """rocq c byte columns are converted to code points.

        On a line holding multi-byte characters the byte column of the
        error lies past the failing sentence (here: past the end of the
        line); fed unconverted to pyrocq it captured the state after
        ``Qed.`` (``outside_proof``).  ``error_positions`` must carry the
        code-point column, and the captured state must be the open goal.
        """
        from rocq_mcp.server import rocq_compile

        error_line = '  idtac "ℕ ℤ ℕ ℤ ℕ ℤ". exact 0.'
        source = "Theorem bad : True.\nProof.\n" + error_line + "\nQed.\n"
        ctx = _MockContext(lifespan_state)

        result = await rocq_compile(source=source, workspace=str(workspace), ctx=ctx)

        assert result["success"] is False
        primary = next(
            p for p in result["error_positions"] if p["message"].startswith("Error:")
        )
        assert primary["line"] == 2
        # The error is on the term ``0`` of ``exact 0.``.
        zero_col = error_line.rindex("0")
        assert primary["character"] == zero_col
        assert primary["end_character"] == zero_col + 1
        assert result["state_capture_status"] == "ok"
        assert "|-True" in result["goals"]
        assert result["theorem"] == f"@pos(2,{primary['character']})"
        # The caret in the rendered error sits under that ``0``.
        caret_line = next(
            l for l in result["error"].splitlines() if l.strip().startswith("^")
        )
        src_line = next(l for l in result["error"].splitlines() if "idtac" in l)
        assert src_line[caret_line.index("^") :] == "0."

    async def test_outside_proof_status_for_bad_definition(
        self, lifespan_state, workspace
    ):
        """A bad ``Definition`` outside any proof yields a non-actionable status.

        Pyrocq/Rocq may either return cleanly with no open goals
        (``outside_proof``) or raise (``crashed``); both are non-``"ok"``.
        Either way, no ``state_id`` should leak and the original
        ``Use rocq_start(...)`` guidance must be preserved.
        """
        from rocq_mcp.server import rocq_compile

        source = "Definition bad : nat := wrong_term.\n"
        ctx = _MockContext(lifespan_state)

        result = await rocq_compile(source=source, workspace=str(workspace), ctx=ctx)

        assert result["success"] is False
        assert result["state_capture_status"] in {"outside_proof", "crashed"}
        assert "state_id" not in result
        assert "Use rocq_start" in result["hint"]
        assert "rocq_check(from_state=" not in result["hint"]

    async def test_multi_theorem_second_fails_captures_at_second(
        self, lifespan_state, workspace
    ):
        """First theorem compiles, second fails: capture must point inside the second."""
        from rocq_mcp.server import rocq_compile

        source = (
            "Theorem ok : True.\n"
            "Proof. exact I. Qed.\n"
            "\n"
            "Theorem broken : True.\n"
            "Proof.\n"
            "  exact 0.\n"
            "Qed.\n"
        )
        ctx = _MockContext(lifespan_state)

        result = await rocq_compile(source=source, workspace=str(workspace), ctx=ctx)

        assert result["success"] is False
        assert result["state_capture_status"] == "ok"
        m = re.match(r"@pos\((\d+),(\d+)\)", result["theorem"])
        assert m, f"theorem should be @pos(line,col), got {result['theorem']!r}"
        line = int(m.group(1))
        # The "exact 0." line of the second theorem is line 5 (0-indexed).
        # Allow some flexibility for rocq c reporting variance, but it must land
        # in the broken theorem's body (line >= 4 = "Theorem broken : True.").
        assert line >= 4, (
            f"capture should land inside the failing second theorem; "
            f"got line={line}"
        )
        assert "|-True" in result["goals"]

    async def test_compile_with_assumption_includes_goal_context(
        self, lifespan_state, workspace
    ):
        """Captured goals should include local assumptions from the proof state."""
        from rocq_mcp.server import rocq_compile

        source = "Lemma bad (n : nat) : True.\n" "Proof.\n" "  exact 0.\n" "Qed.\n"
        ctx = _MockContext(lifespan_state)

        result = await rocq_compile(source=source, workspace=str(workspace), ctx=ctx)

        assert result["success"] is False
        assert "n : nat" in result["goals"]
        assert "|-True" in result["goals"]
        assert result["file"] == "<proof>"
        assert result["theorem"].startswith("@pos(2,")
        assert result["proof_finished"] is False

    async def test_compile_multiple_tactics_same_line_uses_later_error_position(
        self, lifespan_state, workspace
    ):
        """Error-state capture should point after earlier successful tactics."""
        from rocq_mcp.server import rocq_compile

        source = (
            "Lemma bad (n : nat) : True.\n" "Proof.\n" "  idtac. exact 0.\n" "Qed.\n"
        )
        ctx = _MockContext(lifespan_state)

        result = await rocq_compile(source=source, workspace=str(workspace), ctx=ctx)

        assert result["success"] is False
        assert "n : nat" in result["goals"]
        assert "|-True" in result["goals"]
        assert result["file"] == "<proof>"
        # Capture must point on line 2 and *after* the prior `idtac.` so
        # the goal reflects the earlier successful tactic.  The exact
        # column is compiler-reported and may shift across Rocq versions.
        m = re.match(r"@pos\((\d+),(\d+)\)", result["theorem"])
        assert m, f"theorem should be @pos(line,col), got {result['theorem']!r}"
        line, col = int(m.group(1)), int(m.group(2))
        assert line == 2
        assert col > len("  idtac."), (
            f"position should be past 'idtac.' (col >{len('  idtac.')}), "
            f"got col={col}"
        )
        assert result["proof_finished"] is False


@pytest.mark.skipif(
    not (COMPILER_AVAILABLE and PYROCQ_AVAILABLE),
    reason="rocq c and pyrocq required for Phase 2 verification",
)
class TestSharedDefsVerifyWorkflow:
    """End-to-end: Phase 2 shared-defs verification via pyrocq toc."""

    @pytest.fixture
    def lifespan_state(self):
        from rocq_mcp.server import _invalidate_pyrocq

        state = {"pyrocq_client": None, "pyrocq_timeout": 30.0}
        yield state
        _invalidate_pyrocq(state)

    async def test_phase2_verify_with_inductive(self, lifespan_state, workspace):
        """Inductive type in problem triggers Phase 2 and succeeds."""
        from rocq_mcp.server import rocq_verify

        problem = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem color_refl : forall c : color, c = c.\n"
            "Admitted.\n"
        )
        proof = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem color_refl : forall c : color, c = c.\n"
            "Proof. destruct c; reflexivity. Qed.\n"
        )

        ctx = _MockContext(lifespan_state)
        result = await rocq_verify(
            proof=proof,
            problem_name="color_refl",
            problem_statement=problem,
            workspace=str(workspace),
            ctx=ctx,
        )

        assert result["success"] is True
        assert result["verification_method"] == "shared_defs"

    async def test_phase1_verify_no_fallback(self, lifespan_state, workspace):
        """Simple theorem without Inductive types should verify via Phase 1."""
        from rocq_mcp.server import rocq_verify

        problem = "Theorem t : True.\nAdmitted.\n"
        proof = "Theorem t : True.\nProof. exact I. Qed.\n"

        ctx = _MockContext(lifespan_state)
        result = await rocq_verify(
            proof=proof,
            problem_name="t",
            problem_statement=problem,
            workspace=str(workspace),
            ctx=ctx,
        )
        assert result["success"] is True
        assert result["verification_method"] == "module_m"

    async def test_phase2_with_definition_and_inductive(
        self, lifespan_state, workspace
    ):
        """Definition + Inductive in problem triggers Phase 2 and succeeds."""
        from rocq_mcp.server import rocq_verify

        problem = (
            "Definition mynat := nat.\n"
            "Inductive mylist : Type := Nil | Cons : mynat -> mylist -> mylist.\n"
            "Theorem mylist_refl : forall l : mylist, l = l.\n"
            "Admitted.\n"
        )
        proof = (
            "Definition mynat := nat.\n"
            "Inductive mylist : Type := Nil | Cons : mynat -> mylist -> mylist.\n"
            "Theorem mylist_refl : forall l : mylist, l = l.\n"
            "Proof. destruct l; reflexivity. Qed.\n"
        )

        ctx = _MockContext(lifespan_state)
        result = await rocq_verify(
            proof=proof,
            problem_name="mylist_refl",
            problem_statement=problem,
            workspace=str(workspace),
            ctx=ctx,
        )

        assert result["success"] is True
        assert result["verification_method"] == "shared_defs"

    async def test_phase2_rejects_admitted(self, lifespan_state, workspace):
        """Cheating proof with Admitted inside Phase 2 is rejected."""
        from rocq_mcp.server import rocq_verify

        problem = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem color_count : Red <> Blue.\n"
            "Admitted.\n"
        )
        proof = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem color_count : Red <> Blue.\n"
            "Proof. Admitted.\n"
        )

        ctx = _MockContext(lifespan_state)
        result = await rocq_verify(
            proof=proof,
            problem_name="color_count",
            problem_statement=problem,
            workspace=str(workspace),
            ctx=ctx,
        )

        assert result["success"] is False

    async def test_phase2_with_require_import_no_defs(self, lifespan_state, workspace):
        """Require Import Znumtheory without Inductive/Def triggers Phase 2.

        Znumtheory's Require inside Module M is fragile and may cause
        failures on some Rocq versions.  Phase 2 extracts the preamble
        outside Module M, making verification succeed.
        """
        from rocq_mcp.server import rocq_verify

        problem = (
            "Require Import Nat.\n"
            "Require Import ZArith.\n"
            "From Coq Require Import Znumtheory.\n"
            "Require Import Lia.\n"
            "Open Scope Z_scope.\n\n"
            "Theorem simple_z : forall n : Z,\n"
            "  (0 <= n)%Z -> (0 <= n)%Z.\n"
            "Admitted.\n"
        )
        proof = (
            "Require Import Nat.\n"
            "Require Import ZArith.\n"
            "From Coq Require Import Znumtheory.\n"
            "Require Import Lia.\n"
            "Open Scope Z_scope.\n\n"
            "Theorem simple_z : forall n : Z,\n"
            "  (0 <= n)%Z -> (0 <= n)%Z.\n"
            "Proof. auto. Qed.\n"
        )

        ctx = _MockContext(lifespan_state)
        result = await rocq_verify(
            proof=proof,
            problem_name="simple_z",
            problem_statement=problem,
            workspace=str(workspace),
            ctx=ctx,
        )

        assert result["success"] is True


# =========================================================================
# Query -> Start+Check workflow (require pyrocq)
# =========================================================================


@pytest.mark.skipif(
    not (COMPILER_AVAILABLE and PYROCQ_AVAILABLE),
    reason="rocq c and pyrocq required",
)
class TestVoRebuild:
    """A compile that rebuilds a dependency .vo: pyrocq-server notices it
    and rechecks the unchanged file that loaded it (no restart), while a
    state created before the rebuild stays usable with a stale_warning."""

    @pytest.fixture
    def lifespan_state(self):
        from rocq_mcp.server import _invalidate_pyrocq
        from tests.conftest import make_lifespan_state

        state = make_lifespan_state(full=True)
        yield state
        _invalidate_pyrocq(state)

    async def test_start_after_dependency_rebuild_sees_new_library(
        self, lifespan_state, tmp_path
    ):
        from rocq_mcp.server import rocq_check, rocq_compile_file, rocq_start

        ctx = _MockContext(lifespan_state)
        ws = str(tmp_path)
        (tmp_path / "_CoqProject").write_text("-Q . T\n")
        (tmp_path / "Dep.v").write_text("Definition v := 1.\n")
        (tmp_path / "Main.v").write_text(
            "From T Require Import Dep.\n"
            "Theorem t : v = 1.\nProof. reflexivity. Qed.\n"
        )

        async def compile_dep():
            res = await rocq_compile_file(
                file="Dep.v", workspace=ws, keep_vo=True, ctx=ctx
            )
            assert res["success"] is True, res

        async def check_reflexivity():
            start = await rocq_start(file="Main.v", theorem="t", workspace=ws, ctx=ctx)
            assert start["success"] is True, start
            res = await rocq_check(
                body="reflexivity.", from_state=start["state_id"], ctx=ctx
            )
            return start, res

        await compile_dep()
        start1, res = await check_reflexivity()
        assert res["success"] is True and res["proof_finished"] is True
        spawns = lifespan_state["total_spawns"]

        # Rebuild Dep.vo with a different value; Main.v is unchanged.
        (tmp_path / "Dep.v").write_text("Definition v := 2.\n")
        await compile_dep()

        start2, res = await check_reflexivity()
        assert not start2.get("pyrocq_restarted")
        assert lifespan_state["total_spawns"] == spawns
        # The new library is loaded: v = 1 no longer holds.
        assert res["success"] is False
        assert res["reason"] == "tactic_failed"
        # The state from before the rebuild still works (old library) and
        # is flagged as stale.
        old = await rocq_check(
            body="reflexivity.", from_state=start1["state_id"], ctx=ctx
        )
        assert old["success"] is True
        assert "stale_warning" in old

    async def test_preamble_after_dependency_rebuild_sees_new_library(
        self, lifespan_state, tmp_path
    ):
        """The import cache (preamble mode) asks pyrocq-server again on a
        hit, so a rebuilt dependency is seen; a preamble session opened
        before the rebuild is flagged stale, the new one is not."""
        from rocq_mcp.server import rocq_compile_file, rocq_query, rocq_start

        ctx = _MockContext(lifespan_state)
        ws = str(tmp_path)
        (tmp_path / "_CoqProject").write_text("-Q . T\n")
        (tmp_path / "Dep.v").write_text("Definition v := 1.\n")
        preamble = "From T Require Import Dep."

        async def compile_dep():
            res = await rocq_compile_file(
                file="Dep.v", workspace=ws, keep_vo=True, ctx=ctx
            )
            assert res["success"] is True, res

        async def query():
            res = await rocq_query(
                command="Compute v.", preamble=preamble, workspace=ws, ctx=ctx
            )
            assert res["success"] is True, res
            return res["output"]

        await compile_dep()
        assert "= 1" in await query()
        start1 = await rocq_start(preamble=preamble, workspace=ws, ctx=ctx)
        assert start1["success"] is True, start1

        (tmp_path / "Dep.v").write_text("Definition v := 2.\n")
        await compile_dep()

        assert "= 2" in await query()
        start2 = await rocq_start(preamble=preamble, workspace=ws, ctx=ctx)
        assert start2["success"] is True, start2
        new = await rocq_query(
            command="Compute v.", from_state=start2["state_id"], ctx=ctx
        )
        assert "= 2" in new["output"] and "stale_warning" not in new
        old = await rocq_query(
            command="Compute v.", from_state=start1["state_id"], ctx=ctx
        )
        assert "= 1" in old["output"] and "stale_warning" in old


@pytest.mark.skipif(not PYROCQ_AVAILABLE, reason="pyrocq not available")
class TestFileDiagnostics:
    """Errors earlier in a file (a failed Require or Definition) are
    reported as ``file_diagnostics`` by rocq_start and rocq_toc, even when
    the requested theorem itself starts fine."""

    @pytest.fixture
    def lifespan_state(self):
        from rocq_mcp.server import _invalidate_pyrocq
        from tests.conftest import make_lifespan_state

        state = make_lifespan_state(full=True)
        yield state
        _invalidate_pyrocq(state)

    async def test_earlier_errors_are_reported(self, lifespan_state, tmp_path):
        from rocq_mcp.server import rocq_start, rocq_toc

        ctx = _MockContext(lifespan_state)
        ws = str(tmp_path)
        (tmp_path / "Broken.v").write_text(
            "From NoSuchLib Require Import Missing.\n"
            "Definition bad : nat := true.\n"
            "Theorem t : True.\nProof. exact I. Qed.\n"
        )
        (tmp_path / "Clean.v").write_text("Theorem c : True.\nProof. exact I. Qed.\n")

        start = await rocq_start(file="Broken.v", theorem="t", workspace=ws, ctx=ctx)
        assert start["success"] is True, start
        diags = start["file_diagnostics"]
        assert [d["line"] for d in diags] == [0, 1]
        assert "NoSuchLib" in diags[0]["message"]

        toc = await rocq_toc(file="Broken.v", workspace=ws, ctx=ctx)
        assert toc["success"] is True, toc
        assert [d["line"] for d in toc["file_diagnostics"]] == [0, 1]
        assert "bad" in toc["output"]  # the failed Definition is still listed

        clean = await rocq_start(file="Clean.v", theorem="c", workspace=ws, ctx=ctx)
        assert clean["success"] is True
        assert "file_diagnostics" not in clean


@pytest.mark.skipif(not PYROCQ_AVAILABLE, reason="pyrocq not available")
class TestDocumentBudget:
    """A slow sentence in a file is stopped by pyrocq-server itself (the
    per-call timeout is passed down as its budget): the call fails with
    reason="timeout", but the server is not killed and states survive."""

    @pytest.fixture
    def lifespan_state(self):
        from rocq_mcp.server import _invalidate_pyrocq
        from tests.conftest import make_lifespan_state

        state = make_lifespan_state(full=True)
        yield state
        _invalidate_pyrocq(state)

    async def test_slow_document_times_out_without_restart(
        self, lifespan_state, tmp_path
    ):
        from rocq_mcp.server import rocq_check, rocq_start

        ctx = _MockContext(lifespan_state)
        ws = str(tmp_path)
        (tmp_path / "Ok.v").write_text("Theorem ok : True.\nProof. exact I. Qed.\n")
        (tmp_path / "Slow.v").write_text(
            "Goal True. Proof. let rec f n := f (S n) in f 0. Abort.\n"  # loops
            "Theorem t : True.\nProof. exact I. Qed.\n"
        )

        ok = await rocq_start(file="Ok.v", theorem="ok", workspace=ws, ctx=ctx)
        assert ok["success"] is True, ok
        spawns = lifespan_state["total_spawns"]
        pid = lifespan_state["pyrocq_client"].process.pid

        slow = await rocq_start(
            file="Slow.v", theorem="t", workspace=ws, timeout=4, ctx=ctx
        )
        assert slow["success"] is False
        assert slow["reason"] == "timeout"
        assert "Timeout" in slow["error"]
        assert not slow.get("pyrocq_restarted")
        # Same server process, and the earlier state still works.
        assert lifespan_state["total_spawns"] == spawns
        assert lifespan_state["pyrocq_client"].process.pid == pid
        res = await rocq_check(body="exact I.", from_state=ok["state_id"], ctx=ctx)
        assert res["success"] is True and res["proof_finished"] is True

    async def test_slow_query_times_out_without_restart(self, lifespan_state, tmp_path):
        """rocq_query passes its budget to pyrocq-server: a slow command is
        stopped by the server itself (reason="timeout"), not killed."""
        from rocq_mcp.server import rocq_check, rocq_query, rocq_start

        ctx = _MockContext(lifespan_state)
        ws = str(tmp_path)
        (tmp_path / "Ok.v").write_text("Theorem ok : True.\nProof. exact I. Qed.\n")
        ok = await rocq_start(file="Ok.v", theorem="ok", workspace=ws, ctx=ctx)
        assert ok["success"] is True, ok
        spawns = lifespan_state["total_spawns"]
        pid = lifespan_state["pyrocq_client"].process.pid

        slow = await rocq_query(
            # 2^60 negb steps, in constant memory.
            command=(
                "Eval cbv in (fix f (n : nat) (b : bool) {struct n} : bool := "
                "match n with 0 => negb b | S m => f m (f m b) end) 60 true."
            ),
            workspace=ws,
            timeout=3,
            ctx=ctx,
        )
        assert slow["success"] is False, slow
        assert slow["reason"] == "timeout"
        assert not slow.get("pyrocq_restarted")
        assert lifespan_state["total_spawns"] == spawns
        assert lifespan_state["pyrocq_client"].process.pid == pid
        res = await rocq_check(body="exact I.", from_state=ok["state_id"], ctx=ctx)
        assert res["success"] is True and res["proof_finished"] is True


@pytest.mark.skipif(not PYROCQ_AVAILABLE, reason="pyrocq not available")
class TestQueryStepWorkflow:
    """End-to-end: query to search, then start+check to prove a theorem."""

    @pytest.fixture(autouse=True)
    def _reset_state(self):
        from rocq_mcp.interactive import _state_invalidate_all

        _state_invalidate_all()
        yield
        _state_invalidate_all()

    @staticmethod
    def _make_state(timeout: float = 30.0) -> dict:
        return {"pyrocq_client": None, "pyrocq_timeout": timeout}

    @pytest.mark.asyncio
    async def test_query_then_step(self, workspace):
        """Use query to find a lemma, then start+check to prove a theorem."""
        from rocq_mcp.interactive import run_query, run_start, run_check
        from rocq_mcp.server import _invalidate_pyrocq

        state = self._make_state()
        try:
            # Query: search for addition lemmas
            qr = await run_query(
                command="Search (nat -> nat -> nat).",
                preamble="",
                workspace=str(workspace),
                lifespan_state=state,
            )
            assert qr["success"] is True
            assert "Nat.add" in qr["output"]

            # Start proof context
            vfile = workspace / "query_step_test.v"
            vfile.write_text(
                "Theorem t : forall n : nat, n = n.\n"
                "Proof. intros. reflexivity. Qed.\n"
            )

            r1 = await run_start(
                file=str(vfile),
                theorem="t",
                workspace=str(workspace),
                lifespan_state=state,
            )
            assert r1["success"] is True
            start_id = r1["state_id"]

            # Execute first tactic
            r2 = await run_check(
                body="intros.",
                timeout=30.0,
                lifespan_state=state,
                from_state=start_id,
            )
            assert r2["success"] is True
            assert r2["proof_finished"] is False
            intros_id = r2["state_id"]

            # Execute second tactic to finish proof
            r3 = await run_check(
                body="reflexivity.",
                timeout=30.0,
                lifespan_state=state,
                from_state=intros_id,
            )
            assert r3["success"] is True
            assert r3["proof_finished"] is True
        finally:
            _invalidate_pyrocq(state)

    @pytest.mark.asyncio
    async def test_pyrocq_respawns_after_kill(self, workspace):
        """Kill pyrocq via timeout, verify next query call respawns it."""
        from rocq_mcp.interactive import run_start, run_check, run_query
        from rocq_mcp.server import _invalidate_pyrocq

        vfile = workspace / "respawn_test.v"
        # Define the looping tactic but use a non-diverging proof body.
        # pyrocq-server processes the full file during pyrocq.start(), so the file
        # itself must not diverge. The loop is tested via run_check.
        vfile.write_text(
            "Ltac loop := idtac; loop.\n" "Theorem t : True. Proof. exact I. Qed.\n"
        )

        # Use a normal timeout for start (pyrocq compilation takes time),
        # then pass a short timeout to run_check for the looping tactic.
        state = self._make_state(timeout=30.0)
        try:
            r0 = await run_start(
                file=str(vfile),
                theorem="t",
                workspace=str(workspace),
                lifespan_state=state,
            )
            assert r0["success"] is True
            start_id = r0["state_id"]

            # Trigger timeout via looping tactic -- kills pyrocq
            r1 = await run_check(
                body="loop.",
                timeout=1.0,
                lifespan_state=state,
                from_state=start_id,
            )
            assert r1["success"] is False
            err_lower = r1.get("error", "").lower()
            assert (
                "timed out" in err_lower
                or "timeout" in err_lower
                or r1.get("pyrocq_restarted") is True
            )

            # Increase timeout for recovery
            state["pyrocq_timeout"] = 30.0

            # Query should respawn pyrocq and work
            qr = await run_query(
                command="Check Nat.add.",
                preamble="",
                workspace=str(workspace),
                lifespan_state=state,
            )
            assert qr["success"] is True
            assert "nat" in qr["output"].lower()
        finally:
            _invalidate_pyrocq(state)


# =========================================================================
# MiniF2F sample test (optional, runs only if workspace exists)
# =========================================================================


class TestMiniF2FSample:
    """Test with a real miniF2F problem if the workspace is available."""

    @pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
    def test_real_problem_compile(self):
        """Compile a real miniF2F problem statement (expect Admitted to fail)."""
        ws_path = os.environ.get("MINIF2F_WORKSPACE")
        if not ws_path:
            pytest.skip("MINIF2F_WORKSPACE not set")
        ws = Path(ws_path) / "test"
        if not ws.is_dir():
            pytest.skip(f"miniF2F workspace not available: {ws}")

        from rocq_mcp.server import rocq_compile

        # Find any .v file in the workspace
        v_files = list(ws.glob("*.v"))
        if not v_files:
            pytest.skip("No .v files found in miniF2F workspace")

        problem_path = v_files[0]
        source = problem_path.read_text()

        # The problem file likely ends with Admitted, so compilation should
        # succeed (Admitted is accepted by rocq c). We just verify no crash.
        result = _call_rocq_compile(source=source, workspace=str(ws))
        assert "success" in result
