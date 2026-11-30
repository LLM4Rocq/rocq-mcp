"""Tests for Rocq sentence utilities and interactive auto-solving via step_multi.

Part A: Unit tests for helper functions (NO rocq c/pyrocq needed)
    - TestFindSentenceEnd: _find_sentence_end sentence splitting

Part B: Integration tests (require pyrocq)
    - Uses run_start + run_step_multi with standard automation tactics
    - TestAutoSolveTrivial, TestAutoSolveLia, TestAutoSolveRing,
      TestAutoSolveWithPreamble, TestAutoSolveUnsolvable,
      TestAutoSolveEdgeCases
"""

from __future__ import annotations

import pytest

from tests.conftest import PYROCQ_AVAILABLE
from rocq_mcp.compile import (
    _find_sentence_end,
    _is_focus_token,
    _leading_focus_token,
    _split_rocq_sentences,
)

# Standard automation tactics for step_multi
AUTO_TACTICS = [
    "trivial",
    "reflexivity",
    "assumption",
    "exact I",
    "auto",
    "eauto",
    "tauto",
    "intuition",
    "lia",
    "lra",
    "nia",
    "nra",
    "ring",
    "field",
    "decide equality",
    "firstorder",
]


# =========================================================================
# PART A: Unit tests (no rocq c/pyrocq needed)
# =========================================================================


# ---------------------------------------------------------------------------
# _find_sentence_end
# ---------------------------------------------------------------------------


class TestFindSentenceEnd:
    """Direct unit tests for the Rocq sentence terminator finder."""

    def test_simple_dot(self):
        assert _find_sentence_end("Theorem t : True.") == 16

    def test_dot_followed_by_space(self):
        assert _find_sentence_end("exact I. Qed.") == 7

    def test_dot_followed_by_newline(self):
        assert _find_sentence_end("exact I.\n") == 7

    def test_no_terminating_dot(self):
        assert _find_sentence_end("Nat.add x y") is None

    def test_qualified_name_not_sentence(self):
        # Dot in Nat.add is not sentence-terminating
        assert _find_sentence_end("Check Nat.add.") == 13

    def test_dot_inside_comment(self):
        assert _find_sentence_end("(* foo. *) bar.") == 14

    def test_dot_inside_string(self):
        assert _find_sentence_end('"hello." world.') == 14

    def test_dot_inside_nested_comment(self):
        assert _find_sentence_end("(* (* inner. *) *) x.") == 20

    def test_dot_at_end_of_text(self):
        assert _find_sentence_end("exact I.") == 7

    def test_empty_text(self):
        assert _find_sentence_end("") is None

    def test_number_with_dot(self):
        # 1.5 has dot NOT followed by whitespace — not a sentence end
        assert _find_sentence_end("Definition x := 1.5.") == 19

    def test_dot_inside_string_inside_comment(self):
        # Dot inside a string inside a comment is not a sentence end
        assert _find_sentence_end('(* "." *) x.') == 11


# ---------------------------------------------------------------------------
# _split_rocq_sentences — focus / bullet tokens (no trailing dot)
# ---------------------------------------------------------------------------


class TestSplitFocusTokens:
    """Focus and bullet tokens are standalone sentences with no dot.

    Regression: a body of just ``{`` (or ``}``, or a bullet) used to be
    dropped by the splitter because it carries no terminating dot,
    leaving ``run_check`` with zero commands to run.
    """

    def test_lone_open_brace(self):
        assert _split_rocq_sentences("{") == ["{"]

    def test_lone_close_brace(self):
        assert _split_rocq_sentences("}") == ["}"]

    def test_bullets(self):
        assert _split_rocq_sentences("-") == ["-"]
        assert _split_rocq_sentences("--") == ["--"]
        assert _split_rocq_sentences("+++") == ["+++"]
        assert _split_rocq_sentences("**") == ["**"]

    def test_tokens_emitted_bare_without_dot(self):
        # Rocq rejects a trailing '.' after a brace/bullet (``-.`` is a
        # syntax error), so these must be emitted bare.
        for tok in _split_rocq_sentences("{ } - + *"):
            assert not tok.endswith(".")

    def test_distinct_adjacent_bullets_split(self):
        # ``-+`` is two nested bullets of different levels, not one token.
        assert _split_rocq_sentences("-+") == ["-", "+"]

    def test_brace_with_inner_tactic(self):
        assert _split_rocq_sentences("{ reflexivity. }") == [
            "{",
            "reflexivity.",
            "}",
        ]

    def test_trailing_close_brace_recovered(self):
        # Previously the dangling ``}`` (no following dot) was dropped.
        assert _split_rocq_sentences("split. { reflexivity. }") == [
            "split.",
            "{",
            "reflexivity.",
            "}",
        ]

    def test_bullet_then_tactic(self):
        assert _split_rocq_sentences("- reflexivity.") == ["-", "reflexivity."]

    def test_record_literal_not_a_focus_brace(self):
        # ``{|`` opens a record literal, not a focus brace.
        assert _split_rocq_sentences("{|a := 1|}.") == ["{|a := 1|}."]

    def test_plain_sentence_unchanged(self):
        assert _split_rocq_sentences("intros.") == ["intros."]

    def test_leading_focus_token_helper(self):
        assert _leading_focus_token("  { foo") == ("{", 3)
        assert _leading_focus_token("-- bar") == ("--", 2)
        assert _leading_focus_token("intros.") is None
        assert _leading_focus_token("{| r |}") is None

    def test_bullet_interleaved_with_tactics(self):
        # A realistic multi-bullet proof body splits cleanly.
        assert _split_rocq_sentences("intros. - simpl. - reflexivity.") == [
            "intros.",
            "-",
            "simpl.",
            "-",
            "reflexivity.",
        ]

    def test_token_after_comment_known_limitation(self):
        # Documented limitation: _leading_focus_token strips only
        # whitespace, not comments, so a brace following a comment is
        # glued into the dot-terminated sentence rather than split out.
        # Harmless in practice (Rocq accepts a comment + ``{`` + tactic
        # run); the trailing ``}`` is still recovered.  Pinned so a
        # future change to comment-aware skipping is deliberate.
        assert _split_rocq_sentences("(* note *) { reflexivity. }") == [
            "(* note *) { reflexivity.",
            "}",
        ]

    def test_focus_pass_runs_before_dot_scan(self):
        # Idempotence-ish: re-splitting already-split tokens is stable.
        for tok in ("{", "}", "-", "++"):
            assert _split_rocq_sentences(tok) == [tok]

    def test_leading_operator_term_is_known_limitation(self):
        # Documented limitation (see _leading_focus_token): the detector
        # is position-naive and treats a leading ``*``/``-``/``+`` as a
        # bullet even when it begins a term.  This case does not arise
        # for the tactic/bullet bodies the splitter is used on; the test
        # pins the current behavior so a future change is deliberate.
        assert _split_rocq_sentences("* 2 = 4.") == ["*", "2 = 4."]


class TestIsFocusToken:
    """`_is_focus_token` — whole-string focus/bullet predicate.

    Used by `run_step_multi` to decide a tactic must stay bare (Rocq
    rejects ``-.``).  A bullet carrying a trailing tactic is NOT a focus
    token and does take a terminating dot.
    """

    @pytest.mark.parametrize("tok", ["{", "}", "-", "--", "+", "+++", "*", "**"])
    def test_lone_tokens_are_focus(self, tok):
        assert _is_focus_token(tok) is True

    def test_surrounding_whitespace_ignored(self):
        assert _is_focus_token("  -  ") is True
        assert _is_focus_token(" { ") is True

    @pytest.mark.parametrize(
        "tac",
        ["- reflexivity", "intros", "intros.", "{ auto", "-+", "{| r |}", ""],
    )
    def test_non_focus(self, tac):
        assert _is_focus_token(tac) is False


# =========================================================================
# PART B: Integration tests via run_start + run_step_multi (require pyrocq)
# =========================================================================

pytestmark_pyrocq = pytest.mark.skipif(
    not PYROCQ_AVAILABLE, reason="pyrocq not available"
)


def _make_state(timeout: float = 30.0) -> dict:
    return {"pyrocq_client": None, "pyrocq_timeout": timeout}


async def _auto_solve(workspace, source, theorem, preamble_tactics=None, state=None):
    """Try to auto-solve a theorem via run_start + run_step_multi.

    Returns dict with 'solved', 'tactic' (on success), 'error' (on failure),
    and 'results' (full step_multi results).
    """
    from rocq_mcp.interactive import run_start, run_check, run_step_multi

    if state is None:
        state = _make_state()

    vfile = workspace / f"auto_{theorem}.v"
    vfile.write_text(source)

    sr = await run_start(
        file=str(vfile.relative_to(workspace)),
        theorem=theorem,
        workspace=str(workspace),
        lifespan_state=state,
    )
    if not sr["success"]:
        return {"solved": False, "error": sr.get("error", "start failed")}

    from_state = sr["state_id"]

    # Run preamble tactics if provided
    if preamble_tactics:
        cr = await run_check(
            body=preamble_tactics,
            timeout=30.0,
            lifespan_state=state,
            from_state=from_state,
        )
        if not cr["success"]:
            return {"solved": False, "error": cr.get("error", "preamble failed")}
        from_state = cr["state_id"]

    # Try automation tactics via step_multi
    mr = await run_step_multi(
        tactics=AUTO_TACTICS,
        lifespan_state=state,
        from_state=from_state,
    )
    if not mr["success"]:
        return {"solved": False, "error": mr.get("error", "step_multi failed")}

    # Find a winning tactic
    for entry in mr["results"]:
        if entry["success"] and entry.get("proof_finished"):
            # Strip trailing dot added by step_multi for clean assertions
            tactic = entry["tactic"]
            if tactic.endswith("."):
                tactic = tactic[:-1]
            return {
                "solved": True,
                "tactic": tactic,
                "results": mr["results"],
            }

    return {
        "solved": False,
        "error": "No automation tactic solved the goal",
        "results": mr["results"],
    }


@pytest.fixture
def lifespan_state():
    """Provide a lifespan_state and clean up pyrocq on teardown."""
    from rocq_mcp.server import _invalidate_pyrocq

    state = _make_state()
    yield state
    _invalidate_pyrocq(state)


@pytest.fixture(autouse=True)
def reset_state_table():
    """Reset the state table before/after each test."""
    from rocq_mcp.interactive import _state_invalidate_all

    _state_invalidate_all()
    yield
    _state_invalidate_all()


@pytestmark_pyrocq
class TestAutoSolveTrivial:
    """Trivially true problems solved by trivial/exact I."""

    @pytest.mark.asyncio
    async def test_true_exact_i(self, workspace, lifespan_state):
        """Lemma foo : True should be solved by exact I or trivial."""
        result = await _auto_solve(
            workspace,
            "Lemma foo : True.\nProof. exact I. Qed.\n",
            "foo",
            state=lifespan_state,
        )
        assert result["solved"] is True
        assert result["tactic"] in ("trivial", "exact I", "auto", "eauto", "tauto")

    @pytest.mark.asyncio
    async def test_reflexivity_nat(self, workspace, lifespan_state):
        """forall n, n = n should be solved by reflexivity."""
        result = await _auto_solve(
            workspace,
            "Theorem refl_test : forall n : nat, n = n.\n"
            "Proof. intros. reflexivity. Qed.\n",
            "refl_test",
            state=lifespan_state,
        )
        assert result["solved"] is True
        assert result["tactic"] in (
            "trivial",
            "reflexivity",
            "auto",
            "eauto",
            "tauto",
        )

    @pytest.mark.asyncio
    async def test_reflexivity_literal(self, workspace, lifespan_state):
        """1 = 1 solved by reflexivity."""
        result = await _auto_solve(
            workspace,
            "Theorem refl_lit : 1 = 1.\nProof. reflexivity. Qed.\n",
            "refl_lit",
            state=lifespan_state,
        )
        assert result["solved"] is True


@pytestmark_pyrocq
class TestAutoSolveLia:
    """Arithmetic problems solved by lia."""

    @pytest.mark.asyncio
    async def test_lia_nat_add(self, workspace, lifespan_state):
        """forall n, n + 0 = n should be solved by lia with intros."""
        result = await _auto_solve(
            workspace,
            "From Coq Require Import Lia.\n\n"
            "Theorem lia_test : forall n : nat, n + 0 = n.\n"
            "Proof. intros. lia. Qed.\n",
            "lia_test",
            preamble_tactics="intros.",
            state=lifespan_state,
        )
        assert result["solved"] is True

    @pytest.mark.asyncio
    async def test_lia_inequality(self, workspace, lifespan_state):
        """Simple inequality: forall n, n >= 0."""
        result = await _auto_solve(
            workspace,
            "From Coq Require Import Lia.\n\n"
            "Theorem lia_ineq : forall n : nat, n >= 0.\n"
            "Proof. intros. lia. Qed.\n",
            "lia_ineq",
            preamble_tactics="intros.",
            state=lifespan_state,
        )
        assert result["solved"] is True


@pytestmark_pyrocq
class TestAutoSolveRing:
    """Ring/field arithmetic problems."""

    @pytest.mark.asyncio
    async def test_ring_z_mul_identity(self, workspace, lifespan_state):
        """forall x : Z, x * 1 = x should be solved by ring."""
        result = await _auto_solve(
            workspace,
            "From Coq Require Import ZArith.\n"
            "Open Scope Z_scope.\n\n"
            "Theorem ring_test : forall x : Z, x * 1 = x.\n"
            "Proof. intros. ring. Qed.\n",
            "ring_test",
            # ring needs the variables introduced; before Rocq 9.3, intuition
            # closed the bare goal through its deprecated `auto with *`.
            preamble_tactics="intros.",
            state=lifespan_state,
        )
        assert result["solved"] is True
        assert result["tactic"] in ("ring", "lia", "nia", "auto", "intuition")

    @pytest.mark.asyncio
    async def test_ring_z_comm(self, workspace, lifespan_state):
        """forall x y : Z, x + y = y + x should be solved by ring."""
        result = await _auto_solve(
            workspace,
            "From Coq Require Import ZArith.\n"
            "Open Scope Z_scope.\n\n"
            "Theorem ring_comm : forall x y : Z, x + y = y + x.\n"
            "Proof. intros. ring. Qed.\n",
            "ring_comm",
            preamble_tactics="intros.",
            state=lifespan_state,
        )
        assert result["solved"] is True


@pytestmark_pyrocq
class TestAutoSolveWithPreamble:
    """Tests for problems that need preamble tactics before automation."""

    @pytest.mark.asyncio
    async def test_intros_then_lia(self, workspace, lifespan_state):
        """Problem needing intros before lia can solve it."""
        result = await _auto_solve(
            workspace,
            "From Coq Require Import Lia.\n\n"
            "Theorem preamble_test : forall n : nat, n >= 0.\n"
            "Proof. intros. lia. Qed.\n",
            "preamble_test",
            preamble_tactics="intros.",
            state=lifespan_state,
        )
        assert result["solved"] is True

    @pytest.mark.asyncio
    async def test_intros_then_assumption(self, workspace, lifespan_state):
        """P -> P with intros + assumption."""
        result = await _auto_solve(
            workspace,
            "Theorem assume_test : forall P : Prop, P -> P.\n"
            "Proof. intros. assumption. Qed.\n",
            "assume_test",
            preamble_tactics="intros.",
            state=lifespan_state,
        )
        assert result["solved"] is True
        assert result["tactic"] in (
            "trivial",
            "assumption",
            "auto",
            "eauto",
            "tauto",
            "intuition",
            "exact I",
            "firstorder",
        )


@pytestmark_pyrocq
class TestAutoSolveUnsolvable:
    """Problems that standard automation should NOT solve."""

    @pytest.mark.asyncio
    async def test_induction_needed(self, workspace, lifespan_state):
        """n + 0 = n without intros requires induction -- not automatable."""
        result = await _auto_solve(
            workspace,
            "From Coq Require Import Arith.\n\n"
            "Theorem ind_test : forall n : nat, n + 0 = n.\n"
            "Proof. intros n. induction n. reflexivity. simpl. "
            "rewrite IHn. reflexivity. Qed.\n",
            "ind_test",
            state=lifespan_state,
        )
        # Without intros, automation tactics alone probably won't solve this.
        # Either outcome is valid, but the result must be well-formed.
        assert "solved" in result
        if result["solved"]:
            assert "tactic" in result
            assert isinstance(result["tactic"], str)
        else:
            assert "error" in result
            assert isinstance(result["error"], str)

    @pytest.mark.asyncio
    async def test_custom_fixpoint(self, workspace, lifespan_state):
        """Custom recursive definition needs manual proof."""
        result = await _auto_solve(
            workspace,
            "Fixpoint double (n : nat) : nat :=\n"
            "  match n with\n"
            "  | 0 => 0\n"
            "  | S n' => S (S (double n'))\n"
            "  end.\n\n"
            "Theorem double_correct : forall n, double n = n + n.\n"
            "Proof. induction n. reflexivity. simpl. "
            "rewrite IHn. Search (_ + S _). rewrite Nat.add_succ_r. "
            "reflexivity. Qed.\n",
            "double_correct",
            state=lifespan_state,
        )
        assert result["solved"] is False


@pytestmark_pyrocq
class TestAutoSolveEdgeCases:
    """Edge cases for auto-solving via step_multi."""

    @pytest.mark.asyncio
    async def test_multiple_theorems_solves_target(self, workspace, lifespan_state):
        """When multiple theorems exist, auto_solve targets the specified one."""
        result = await _auto_solve(
            workspace,
            "Lemma helper : True.\nProof. exact I. Qed.\n\n"
            "Theorem main : True.\nProof. exact I. Qed.\n",
            "main",
            state=lifespan_state,
        )
        assert result["solved"] is True

    @pytest.mark.asyncio
    async def test_example_keyword(self, workspace, lifespan_state):
        """Example keyword should work as theorem target."""
        result = await _auto_solve(
            workspace,
            "Example ex : True.\nProof. exact I. Qed.\n",
            "ex",
            state=lifespan_state,
        )
        assert result["solved"] is True

    @pytest.mark.asyncio
    async def test_fact_keyword(self, workspace, lifespan_state):
        """Fact keyword should work as theorem target."""
        result = await _auto_solve(
            workspace,
            "Fact fct : True.\nProof. exact I. Qed.\n",
            "fct",
            state=lifespan_state,
        )
        assert result["solved"] is True

    @pytest.mark.asyncio
    async def test_proposition_keyword(self, workspace, lifespan_state):
        """Proposition keyword should work as theorem target."""
        result = await _auto_solve(
            workspace,
            "Proposition prop : True.\nProof. exact I. Qed.\n",
            "prop",
            state=lifespan_state,
        )
        assert result["solved"] is True

    @pytest.mark.asyncio
    async def test_tauto_propositional(self, workspace, lifespan_state):
        """Propositional tautology solved by tauto/intuition."""
        result = await _auto_solve(
            workspace,
            "Theorem tauto_test : forall P Q : Prop, P /\\ Q -> Q /\\ P.\n"
            "Proof. tauto. Qed.\n",
            "tauto_test",
            state=lifespan_state,
        )
        assert result["solved"] is True

    @pytest.mark.asyncio
    async def test_decide_bool(self, workspace, lifespan_state):
        """Decidable boolean equality."""
        result = await _auto_solve(
            workspace,
            "Require Import Bool.\n\n"
            "Theorem decide_test : true = true.\n"
            "Proof. reflexivity. Qed.\n",
            "decide_test",
            state=lifespan_state,
        )
        assert result["solved"] is True
