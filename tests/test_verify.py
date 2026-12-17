"""Tests for rocq_verify tool and verification helpers in verify.py.

Part A: Unit tests for verify.py helpers (NO rocq c needed)
    - TestCleanProblemStatement
    - TestAxiomClassification
    - TestParseAssumptionsCategorizedLists
    - TestParseAssumptions
    - TestBuildVerificationSource
    - TestClassifyTocDetail
    - TestVerificationHint
    - TestStripSharedDefs
    - TestBuildSharedDefsVerificationSource
    - TestVerifyInputSanitization
    - TestCheckForbiddenCommands
    - TestCheckTypeShadowing
    - TestCheckModuleNameShadowing
    - TestExtractUserAxiomNames
    - TestBuildDirectVerificationSource
    - TestBuildDirectTypeCheckSource
    - TestParseCheckType
    - TestNormalizeTypeForComparison

Part B: Integration tests for rocq_verify (require rocq c)
    - TestVerifySuccess
    - TestVerifyRejection
    - TestVerifyInputValidation
    - TestVerifyCleanup
    - TestSharedDefsIntegration
    - TestDirectVerification
    - TestTimeoutFallbackToPhase3
"""

from __future__ import annotations

import glob as glob_mod

import pytest

from tests.conftest import COMPILER_AVAILABLE
from rocq_mcp.verify import (
    _check_forbidden_commands,
    _clean_problem_statement,
    _is_standard_axiom,
    classify_assumptions,
    _parse_assumptions_raw,
    _SHARED_DEF_DETAILS,
    _strip_shared_defs,
    _validate_rocq_identifier,
    build_direct_type_check_source,
    build_direct_verification_source,
    build_shared_defs_verification_source,
    classify_toc_detail,
    DefCategory,
    DefinitionInfo,
    normalize_type_for_comparison,
    parse_and_classify_assumptions,
    parse_check_type,
    ProblemStructure,
    build_verification_source,
)

# =========================================================================
# PART A: Unit tests (no rocq c needed)
# =========================================================================


# ---------------------------------------------------------------------------
# _clean_problem_statement
# ---------------------------------------------------------------------------


class TestCleanProblemStatement:
    """Test stripping trailing Admitted/Abort/admit from problem statements."""

    def test_trailing_admitted(self):
        cleaned = _clean_problem_statement("Theorem t : True.\nAdmitted.")
        assert "Theorem t : True." in cleaned
        assert "Admitted" not in cleaned

    def test_trailing_abort(self):
        cleaned = _clean_problem_statement("Theorem t : True.\nAbort.")
        assert "Abort" not in cleaned
        assert "Theorem t : True." in cleaned

    def test_trailing_admit(self):
        cleaned = _clean_problem_statement("Theorem t : True.\nadmit.")
        assert "admit" not in cleaned

    def test_trailing_give_up(self):
        cleaned = _clean_problem_statement("Theorem t : True.\ngive_up.")
        assert "give_up" not in cleaned
        assert "Theorem t : True." in cleaned

    def test_admitted_with_spaces(self):
        """Admitted with optional spaces before/after the dot."""
        cleaned = _clean_problem_statement("Theorem t : True.\n  Admitted  .")
        assert "Admitted" not in cleaned

    def test_admitted_in_middle_preserved(self):
        """Only strip the TRAILING Admitted, not one in the middle."""
        source = "Lemma h : True. Admitted.\nTheorem t : True.\nAdmitted."
        cleaned = _clean_problem_statement(source)
        # The trailing Admitted should be stripped; the middle one is kept
        # because the regex only matches at end-of-string ($).
        assert "Theorem t : True." in cleaned
        # The middle "Admitted" from the helper should survive
        assert "Lemma h : True. Admitted." in cleaned

    def test_no_trailing_admitted(self):
        """Source without trailing Admitted stays unchanged."""
        source = "Theorem t : True.\nProof. exact I. Qed."
        cleaned = _clean_problem_statement(source)
        assert cleaned == source

    def test_empty_string(self):
        assert _clean_problem_statement("") == ""

    def test_proof_admitted_no_double_proof(self):
        """Stripping 'Proof.\\nAdmitted.' must also strip trailing Proof."""
        cleaned = _clean_problem_statement("Theorem t : True.\nProof.\nAdmitted.")
        assert not cleaned.endswith("Proof.")
        assert "Theorem t : True." in cleaned

    def test_proof_using_stripped(self):
        """'Proof using vars. Admitted.' must strip both Admitted and Proof using."""
        cleaned = _clean_problem_statement(
            "Theorem t : True.\nProof using x y.\nAdmitted."
        )
        assert "Proof" not in cleaned
        assert "Theorem t : True." in cleaned

    def test_proof_with_stripped(self):
        """'Proof with tactic. Admitted.' must strip both Admitted and Proof with."""
        cleaned = _clean_problem_statement(
            "Theorem t : True.\nProof with auto.\nAdmitted."
        )
        assert "Proof" not in cleaned
        assert "Theorem t : True." in cleaned

    def test_proof_using_multiple_vars(self):
        """'Proof using a b c.' must be fully stripped."""
        cleaned = _clean_problem_statement(
            "Theorem t : True.\nProof using a b c.\nAdmitted."
        )
        assert "Proof" not in cleaned
        assert "Theorem t : True." in cleaned

    def test_proof_using_qualified_name(self):
        """Proof using with qualified names (dots) must be fully stripped."""
        cleaned = _clean_problem_statement(
            "Theorem t : True.\nProof using Nat.add.\nAdmitted."
        )
        assert "Proof" not in cleaned
        assert "Theorem t : True." in cleaned

    def test_proof_with_qualified_name(self):
        """Proof with tactic containing dots must be fully stripped."""
        cleaned = _clean_problem_statement(
            "Theorem t : True.\nProof with Nat.add_comm.\nAdmitted."
        )
        assert "Proof" not in cleaned
        assert "Theorem t : True." in cleaned


# ---------------------------------------------------------------------------
# Axiom classification
# ---------------------------------------------------------------------------


class TestAxiomClassification:
    """_is_standard_axiom trusts exact fully qualified standard names only.

    The spoofing cases are CRITICAL for soundness.
    """

    @pytest.mark.parametrize(
        "name",
        [
            "Coq.Logic.Classical_Prop.classic",
            "Rocq.Logic.Classical_Prop.classic",
            "Stdlib.Logic.Classical_Prop.classic",
            "Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep",
            "Stdlib.Logic.Eqdep.Eq_rect_eq.eq_rect_eq",
            "Stdlib.Reals.Raxioms.completeness",
            "Stdlib.Reals.ClassicalDedekindReals.sig_forall_dec",
            "Stdlib.Sets.Ensembles.Extensionality_Ensembles",
            "Corelib.Numbers.Cyclic.Int63.PrimInt63.int",
            "Corelib.Numbers.Cyclic.Int63.PrimInt63.add",
            "Corelib.Floats.PrimFloat.float",
            "Corelib.Array.PrimArray.get",
            "mathcomp.classical.boolp.EM",
            "mathcomp.classical.boolp.functional_extensionality_dep",
            "mathcomp.classical.classical_sets.cid",
        ],
    )
    def test_qualified_standard_accepted(self, name):
        assert _is_standard_axiom(name) is True

    @pytest.mark.parametrize(
        "name",
        [
            # Unqualified or module-qualified without a library prefix: a
            # user's ``Axiom add : False.`` must not pass as the primitive add.
            "classic",
            "add",
            "int",
            "EM",
            "Classical_Prop.classic",
            "Raxioms.completeness",
            "ClassicalDedekindReals.sig_forall_dec",
            "boolp.EM",
            "classical_sets.EM",
            # User modules and libraries.
            "M.classic",
            "M.add",
            "Test.classic",
            "A.B.C.classic",
            "MyModule.EM",
            "Lib.add",
            # Unknown names.
            "my_cheat_axiom",
            "Foo.Bar.baz",
            "Stdlib.Logic.Classical_Prop.my_axiom",
        ],
    )
    def test_spoofed_or_unknown_rejected(self, name):
        assert _is_standard_axiom(name) is False


class TestShortNameClassification:
    """Rocq < 9.2 prints shortest names; rocq-mcp 0.4's matching applies."""

    @pytest.mark.parametrize(
        "name",
        [
            "classic",
            "Classical_Prop.classic",
            "ClassicalDedekindReals.sig_forall_dec",
            "PrimInt63.add",
            "Stdlib.Logic.Classical_Prop.classic",
            "mathcomp.classical.boolp.EM",
        ],
    )
    def test_accepted(self, name):
        assert _is_standard_axiom(name, fully_qualified=False) is True

    @pytest.mark.parametrize(
        "name",
        ["M.classic", "boolp.EM", "Lib.add", "my_cheat_axiom", "Classical_Prop.mine"],
    )
    def test_rejected(self, name):
        assert _is_standard_axiom(name, fully_qualified=False) is False

    @pytest.mark.parametrize(
        "version, trusted",
        [((9, 1), True), ((8, 20), True), ((9, 2), False), (None, False)],
    )
    def test_compiler_version_selects_the_rule(self, monkeypatch, version, trusted):
        import rocq_mcp.compile as compile_mod

        monkeypatch.setattr(compile_mod, "compiler_version", lambda: version)
        d = compile_mod._classify("Axioms:\nclassic : forall P : Prop, P \\/ ~ P\n")
        assert bool(d["classical_axioms"]) is trusted
        assert bool(d["user_axioms"]) is not trusted


class TestClassifyAssumptions:
    """classify_assumptions on pyrocq's structured assumptions."""

    @staticmethod
    def _classify(*items):
        from pyrocq import Assumption

        return classify_assumptions([Assumption(n, k, t) for n, k, t in items])

    def test_classical_axiom(self):
        d = self._classify(
            ("Stdlib.Logic.Classical_Prop.classic", "axiom", "forall P, P \\/ ~P")
        )
        assert d["classical_axioms"] == [
            "Stdlib.Logic.Classical_Prop.classic : forall P, P \\/ ~P"
        ]
        assert d["admitted"] == d["untrusted"] == []

    def test_own_axiom_named_like_a_primitive_is_untrusted(self):
        """SOUNDNESS: a file's own ``Axiom add : False.`` is not the
        primitive-integer ``add``."""
        d = self._classify(("Lib.add", "axiom", "False"), ("add", "axiom", "False"))
        assert d["classical_axioms"] == []
        assert d["untrusted"] == ["Lib.add : False", "add : False"]

    def test_admitted_variable_flag(self):
        d = self._classify(
            ("Lib.lemma", "admitted", "False"),
            ("x", "variable", "nat"),
            ("Stdlib.Logic.Classical_Prop.classic", "context", "Prop"),
            ("guard", "guard", None),
        )
        assert d["admitted"] == ["Lib.lemma : False"]
        assert d["classical_axioms"] == []
        assert d["untrusted"] == [
            "x : nat",
            "Stdlib.Logic.Classical_Prop.classic : Prop",
            "guard",
        ]


class TestParseAssumptionsCategorizedLists:
    """parse_and_classify_assumptions: ``name : type`` strings in two classes."""

    def test_closed(self):
        d = parse_and_classify_assumptions("Closed under the global context\n")
        assert d == {"classical_axioms": [], "user_axioms": []}

    def test_classical_with_type(self):
        d = parse_and_classify_assumptions(
            "Axioms:\n"
            "Stdlib.Logic.Classical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
        )
        assert d["classical_axioms"] == [
            "Stdlib.Logic.Classical_Prop.classic : forall P : Prop, P \\/ ~ P"
        ]
        assert d["user_axioms"] == []

    def test_unqualified_name_is_not_trusted(self):
        d = parse_and_classify_assumptions("Axioms:\nadd : False\n")
        assert d == {"classical_axioms": [], "user_axioms": ["add : False"]}

    def test_mixed(self):
        d = parse_and_classify_assumptions(
            "Axioms:\n"
            "my_axiom : True\n"
            "Stdlib.Logic.Classical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
        )
        assert len(d["classical_axioms"]) == 1
        assert d["user_axioms"] == ["my_axiom : True"]


# ---------------------------------------------------------------------------
# Print Assumptions parser
# ---------------------------------------------------------------------------


class TestParseAssumptions:
    """Test _parse_assumptions_raw and parse_and_classify_assumptions."""

    def test_closed(self):
        stdout = "Closed under the global context\n"
        assert _parse_assumptions_raw(stdout) == []

    def test_single_axiom(self):
        stdout = (
            "Axioms:\n"
            "Coq.Logic.Classical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
        )
        result = _parse_assumptions_raw(stdout)
        assert len(result) == 1
        assert result[0][0] == "Coq.Logic.Classical_Prop.classic"
        assert "forall" in result[0][1]

    def test_whitespace_bearing_pseudo_name_rejected(self):
        """Defense-in-depth: lines whose ``name`` portion contains whitespace
        are not absorbed as axioms.

        The interactive layer also strips ``Fetching opaque proofs from disk``
        loader notices via regex; if a future Coq emission shape sneaks past
        the regex, the parser still refuses to invent a fake axiom out of it.
        Real Coq identifiers are dotted-path alphanumerics with no whitespace.
        """
        stdout = (
            "Axioms:\n"
            "Fetching opaque proofs from disk : mathcomp/ssreflect/ssrnat.vo\n"
            "classic : forall P : Prop, P \\/ ~ P\n"
        )
        result = _parse_assumptions_raw(stdout)
        # Pseudo-name dropped; real axiom kept.
        names = {r[0] for r in result}
        assert names == {"classic"}

    def test_whitespace_bearing_name_with_trailing_colon_rejected(self):
        """Same guard on the ``name :`` (type on next line) branch."""
        stdout = (
            "Axioms:\n"
            "Fetching opaque proofs from disk :\n"
            "  mathcomp/ssreflect/ssrnat.vo\n"
            "classic : forall P : Prop, P \\/ ~ P\n"
        )
        result = _parse_assumptions_raw(stdout)
        names = {r[0] for r in result}
        assert names == {"classic"}

    def test_multiple_axioms(self):
        stdout = (
            "Axioms:\n"
            "classic : forall P : Prop, P \\/ ~ P\n"
            "completeness : forall E : R -> Prop, bound E -> {m : R | is_lub E m}\n"
        )
        result = _parse_assumptions_raw(stdout)
        assert len(result) == 2
        names = {r[0] for r in result}
        assert "classic" in names
        assert "completeness" in names

    def test_multiline_type(self):
        stdout = (
            "Axioms:\n"
            "Coq.Reals.Raxioms.completeness\n"
            "  : forall E : R -> Prop,\n"
            "    bound E -> (exists x : R, E x) ->\n"
            "    {m : R | is_lub E m}\n"
        )
        result = _parse_assumptions_raw(stdout)
        assert len(result) == 1
        assert result[0][0] == "Coq.Reals.Raxioms.completeness"
        assert "forall" in result[0][1]

    def test_name_colon_on_same_line_type_on_next(self):
        """Dedekind axioms use 'name :\\n  type' format."""
        stdout = (
            "Axioms:\n"
            "ClassicalDedekindReals.sig_forall_dec :\n"
            "  forall P : nat -> Prop,\n"
            "  (forall n : nat, {P n} + {~ P n}) ->\n"
            "  {n : nat | ~ P n} + {forall n : nat, P n}\n"
        )
        result = _parse_assumptions_raw(stdout)
        assert len(result) == 1
        assert result[0][0] == "ClassicalDedekindReals.sig_forall_dec"
        assert "forall" in result[0][1]

    def test_dedekind_reals_classified_standard(self):
        """Full Dedekind reals axiom set must be classified as standard."""
        stdout = (
            "Axioms:\n"
            "Stdlib.Reals.ClassicalDedekindReals.sig_not_dec : forall P : Prop, {~ ~ P} + {~ P}\n"
            "Stdlib.Reals.ClassicalDedekindReals.sig_forall_dec :\n"
            "  forall P : nat -> Prop,\n"
            "  (forall n : nat, {P n} + {~ P n}) ->\n"
            "  {n : nat | ~ P n} + {forall n : nat, P n}\n"
            "Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep :\n"
            "  forall (A : Type) (B : A -> Type) (f g : forall x : A, B x),\n"
            "  (forall x : A, f x = g x) -> f = g\n"
        )
        details = parse_and_classify_assumptions(stdout)
        assert len(details["classical_axioms"]) == 3
        assert details["user_axioms"] == []

    def test_empty_stdout(self):
        assert _parse_assumptions_raw("") == []

    def test_no_axioms_header_with_closed(self):
        """Output that contains both noise and 'Closed under...'."""
        stdout = "add_0_r : \nClosed under the global context\n"
        assert _parse_assumptions_raw(stdout) == []

    def test_closed_substring_in_type_not_fooled(self):
        """An axiom whose type contains the 'Closed under...' string must NOT be treated as closed."""
        stdout = 'cheat : let _ := "Closed under the global context" in False\n'
        result = _parse_assumptions_raw(stdout)
        assert len(result) == 1
        assert result[0][0] == "cheat"

    def test_injected_closed_before_real_axioms(self):
        """CRITICAL: injected 'Closed under the global context' before real axioms.

        An adversary can inject ``Print Assumptions clean_lemma.`` inside
        Module M, producing 'Closed under the global context' on stdout
        before the template's real Print Assumptions output that shows
        suspicious axioms.  The parser must use the LAST output block.
        """
        stdout = (
            "Closed under the global context\n"
            "Axioms:\n"
            "M.helper : forall n : nat, n + 0 = n\n"
        )
        result = _parse_assumptions_raw(stdout)
        assert len(result) == 1
        assert result[0][0] == "M.helper"

    def test_injected_closed_before_real_closed(self):
        """Multiple 'Closed' lines: last one wins (still closed)."""
        stdout = "Closed under the global context\n" "Closed under the global context\n"
        result = _parse_assumptions_raw(stdout)
        assert result == []

    def test_injected_axioms_before_real_closed(self):
        """Injected Axioms block before real 'Closed': last block wins."""
        stdout = "Axioms:\n" "M.fake : False\n" "Closed under the global context\n"
        result = _parse_assumptions_raw(stdout)
        assert result == []

    def test_classify_injected_closed_before_suspicious(self):
        """Higher-level: injected Closed before suspicious axioms must be suspicious."""
        stdout = "Closed under the global context\n" "Axioms:\n" "M.cheat : False\n"
        details = parse_and_classify_assumptions(stdout)
        assert details["user_axioms"] == ["M.cheat : False"]

    # --- parse_and_classify_assumptions (higher-level) ---

    def test_classify_closed(self):
        stdout = "Closed under the global context\n"
        details = parse_and_classify_assumptions(stdout)
        assert details == {"classical_axioms": [], "user_axioms": []}

    def test_classify_standard_only(self):
        stdout = (
            "Axioms:\n"
            "Coq.Logic.Classical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
        )
        details = parse_and_classify_assumptions(stdout)
        assert len(details["classical_axioms"]) == 1
        assert details["user_axioms"] == []

    def test_classify_suspicious(self):
        stdout = "Axioms:\n" "M.classic : False\n"
        details = parse_and_classify_assumptions(stdout)
        assert details["user_axioms"] == ["M.classic : False"]

    def test_classify_mixed(self):
        """Mix of standard and suspicious axioms."""
        stdout = (
            "Axioms:\n"
            "Coq.Logic.Classical_Prop.classic : forall P : Prop, P \\/ ~ P\n"
            "M.cheat : False\n"
        )
        details = parse_and_classify_assumptions(stdout)
        assert len(details["classical_axioms"]) == 1
        assert details["user_axioms"] == ["M.cheat : False"]


# ---------------------------------------------------------------------------
# build_verification_source
# ---------------------------------------------------------------------------


class TestBuildVerificationSource:
    """Test that the Module M. template is constructed correctly."""

    def test_contains_module_wrapper(self):
        source = build_verification_source(
            proof="Require Import Arith.\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
            problem_statement="Theorem t : True.\nAdmitted.",
        )
        assert "Module M." in source
        assert "End M." in source

    def test_contains_apply(self):
        source = build_verification_source(
            proof="Theorem foo : True. Proof. exact I. Qed.",
            problem_name="foo",
            problem_statement="Theorem foo : True.\nAdmitted.",
        )
        assert "apply M.foo" in source

    def test_contains_print_assumptions(self):
        source = build_verification_source(
            proof="Theorem bar : True. Proof. exact I. Qed.",
            problem_name="bar",
            problem_statement="Theorem bar : True.\nAdmitted.",
        )
        assert "Print Assumptions bar." in source

    def test_entire_proof_inside_module(self):
        """Entire proof (including imports) should be inside Module M."""
        source = build_verification_source(
            proof="Require Import Arith.\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
            problem_statement="Theorem t : True.\nAdmitted.",
        )
        module_pos = source.index("Module M.")
        end_pos = source.index("End M.")
        require_pos = source.index("Require Import Arith.")
        assert module_pos < require_pos < end_pos

    def test_strips_trailing_admitted(self):
        source = build_verification_source(
            proof="Theorem t : True. Proof. exact I. Qed.",
            problem_name="t",
            problem_statement="Theorem t : True.\nAdmitted.",
        )
        # The problem statement should appear outside the module WITHOUT Admitted
        # Find the text after "End M."
        after_end = source[source.index("End M.") :]
        assert "Admitted" not in after_end

    def test_braces_in_proof_safe(self):
        """Braces { } in proof text must survive template construction."""
        proof = (
            "Require Import Arith.\n"
            "Theorem t : forall n m, n + m = m + n.\n"
            "Proof. intros. { apply Nat.add_comm. } Qed."
        )
        source = build_verification_source(
            proof=proof,
            problem_name="t",
            problem_statement="Theorem t : forall n m, n + m = m + n.\nAdmitted.",
        )
        assert "{ apply Nat.add_comm. }" in source

    def test_rejects_invalid_problem_name(self):
        """problem_name with newlines or special chars must be rejected."""
        with pytest.raises(ValueError, match="valid Rocq identifier"):
            build_verification_source(
                proof="Theorem t : True. Proof. exact I. Qed.",
                problem_name="foo.\nAxiom cheat : False.\nPrint Assumptions",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_rejects_empty_problem_name(self):
        with pytest.raises(ValueError, match="valid Rocq identifier"):
            build_verification_source(
                proof="Theorem t : True. Proof. exact I. Qed.",
                problem_name="",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_printing_depth_reset_in_standard_template(self):
        """Standard Module M template must reset Printing Depth after End M."""
        source = build_verification_source(
            proof="Theorem t : True. Proof. exact I. Qed.",
            problem_name="t",
            problem_statement="Theorem t : True.\nAdmitted.",
        )
        after_end = source[source.index("End M.") :]
        assert "Set Printing Depth 1000000." in after_end


# ---------------------------------------------------------------------------
# classify_toc_detail
# ---------------------------------------------------------------------------


class TestClassifyTocDetail:
    """Test classification of pyrocq toc detail strings."""

    def test_inductive(self):
        assert classify_toc_detail("Inductive") == DefCategory.SHARED_DEF

    def test_theorem(self):
        assert classify_toc_detail("Theorem") == DefCategory.THEOREM

    def test_notation(self):
        assert classify_toc_detail("Notation") == DefCategory.NOTATION

    def test_section(self):
        assert classify_toc_detail("Section") == DefCategory.OTHER

    def test_all_shared_defs(self):
        for detail in _SHARED_DEF_DETAILS:
            assert (
                classify_toc_detail(detail) == DefCategory.SHARED_DEF
            ), f"{detail} not classified as SHARED_DEF"

    def test_lemma(self):
        assert classify_toc_detail("Lemma") == DefCategory.THEOREM

    def test_infix(self):
        assert classify_toc_detail("Infix") == DefCategory.NOTATION

    def test_unknown(self):
        assert classify_toc_detail("SomethingUnknown") == DefCategory.OTHER


# ---------------------------------------------------------------------------
# _neutralize_for_regex
# ---------------------------------------------------------------------------


class TestNeutralizeForRegex:
    """Test the position-preserving neutralization function."""

    def test_preserves_length(self):
        from rocq_mcp.verify import _neutralize_for_regex

        for text in [
            "no comments or strings",
            "(* a comment *)",
            '"a string"',
            '(* "string in comment" *)',
            "(* (* nested *) *)",
            'x (* c *) "s" y',
            '(* "a""b" *) z',
        ]:
            result = _neutralize_for_regex(text)
            assert len(result) == len(
                text
            ), f"Length mismatch for {text!r}: {len(result)} != {len(text)}"

    def test_blanks_comment_interiors(self):
        from rocq_mcp.verify import _neutralize_for_regex

        result = _neutralize_for_regex("a(* comment *)b")
        assert result[0] == "a"
        assert result[-1] == "b"
        assert result[1:14] == " " * 13

    def test_blanks_string_interiors(self):
        from rocq_mcp.verify import _neutralize_for_regex

        result = _neutralize_for_regex('a"Load"b')
        assert result[0] == "a"
        assert result[-1] == "b"
        assert result[1] == '"'
        assert result[6] == '"'
        assert result[2:6] == "    "

    def test_no_change_for_plain_text(self):
        from rocq_mcp.verify import _neutralize_for_regex

        text = "Definition foo := 42."
        assert _neutralize_for_regex(text) == text


# ---------------------------------------------------------------------------
# _extract_source_range
# ---------------------------------------------------------------------------


class TestExtractSourceRange:
    """Test _extract_source_range bounds checking."""

    def test_single_line(self):
        from rocq_mcp.compile import _extract_source_range

        lines = ["hello world", "second line"]
        assert _extract_source_range(lines, 0, 0, 0, 5) == "hello"

    def test_multi_line(self):
        from rocq_mcp.compile import _extract_source_range

        lines = ["first", "second", "third"]
        assert _extract_source_range(lines, 0, 0, 2, 5) == "first\nsecond\nthird"

    def test_negative_start_raises(self):
        from rocq_mcp.compile import _extract_source_range

        with pytest.raises(IndexError):
            _extract_source_range(["hello"], -1, 0, 0, 5)

    def test_end_beyond_lines_raises(self):
        from rocq_mcp.compile import _extract_source_range

        with pytest.raises(IndexError):
            _extract_source_range(["hello"], 0, 0, 5, 0)

    def test_start_after_end_raises(self):
        from rocq_mcp.compile import _extract_source_range

        with pytest.raises(IndexError):
            _extract_source_range(["first", "second"], 1, 0, 0, 5)


# ---------------------------------------------------------------------------
# _strip_shared_defs and build_shared_defs_verification_source
# ---------------------------------------------------------------------------


class TestStripSharedDefs:
    """Test stripping shared definitions from proof text."""

    def test_strip_single_definition(self):
        proof = (
            "From Stdlib Require Import List.\n"
            "Definition state := list nat.\n"
            "Theorem foo : state = state.\n"
            "Proof. reflexivity. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"state"})
        assert "Definition state" not in result
        assert "From Stdlib Require Import List." in result
        assert "Theorem foo" in result

    def test_strip_inductive(self):
        proof = (
            "Inductive color :=\n"
            "  | Red\n"
            "  | Green\n"
            "  | Blue.\n"
            "Theorem foo : forall c : color, c = c.\n"
            "Proof. destruct c; reflexivity. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"color"})
        assert "Inductive color" not in result
        assert "Red" not in result
        assert "Theorem foo" in result

    def test_strip_multiple(self):
        proof = (
            "Definition state := list nat.\n"
            "Inductive color := Red | Green | Blue.\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"state", "color"})
        assert "Definition state" not in result
        assert "Inductive color" not in result
        assert "Theorem foo" in result

    def test_no_strip_non_matching(self):
        proof = (
            "Definition helper := 42.\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"state"})
        assert "Definition helper" in result
        assert "Theorem foo" in result

    def test_empty_shared_names(self):
        proof = "Theorem foo : True.\nProof. exact I. Qed.\n"
        result = _strip_shared_defs(proof, set())
        assert result == proof

    def test_preserves_helper_definitions(self):
        """Helper defs not in shared_names should be preserved."""
        proof = (
            "Definition shared := 0.\n"
            "Definition helper := shared + 1.\n"
            "Theorem foo : helper = 1.\n"
            "Proof. reflexivity. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"shared"})
        assert "Definition shared" not in result
        assert "Definition helper" in result
        assert "Theorem foo" in result

    def test_strip_fixpoint(self):
        proof = (
            "Fixpoint f (n : nat) : nat :=\n"
            "  match n with\n"
            "  | O => O\n"
            "  | S n' => S (f n')\n"
            "  end.\n"
            "Theorem foo : f 0 = 0.\n"
            "Proof. reflexivity. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"f"})
        assert "Fixpoint f" not in result
        assert "Theorem foo" in result

    def test_strip_record(self):
        proof = (
            "Record point := { x : nat; y : nat }.\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"point"})
        assert "Record point" not in result
        assert "Theorem foo" in result

    def test_dot_in_qualified_name_not_confused(self):
        """Dots in Nat.add etc. should not end the sentence early."""
        proof = (
            "Definition myval := Nat.add 1 2.\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"myval"})
        assert "Definition myval" not in result
        assert "Nat.add" not in result
        assert "Theorem foo" in result

    def test_strip_name_with_prime(self):
        """Names with primes (e.g., x') may not be stripped due to \\b word boundary.

        The prime character is not a word character, so \\b after x' doesn't
        match when followed by whitespace.  This documents current behavior:
        _strip_shared_defs does NOT strip definitions with primed names.
        """
        proof = "Definition x' := 0.\n" "Theorem foo : True.\n" "Proof. exact I. Qed.\n"
        result = _strip_shared_defs(proof, {"x'"})
        # Due to \b limitation, primed names are NOT stripped (known limitation)
        assert "Definition x'" in result
        assert "Theorem foo" in result

    def test_strip_name_with_digits(self):
        """Names with digits (e.g., state2) should be stripped correctly."""
        proof = (
            "Definition state2 := 0.\n" "Theorem foo : True.\n" "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"state2"})
        assert "Definition state2" not in result
        assert "Theorem foo" in result

    def test_strip_def_with_inner_period_space(self):
        """Dot inside qualified name (Nat.add) should not terminate the sentence."""
        proof = (
            "Definition f := Nat.add 1 2.\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"f"})
        assert "Definition f" not in result
        assert "Nat.add" not in result
        assert "Theorem foo" in result

    def test_strip_coinductive(self):
        """CoInductive definitions should be stripped correctly."""
        proof = (
            "CoInductive stream := Cons : nat -> stream -> stream.\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"stream"})
        assert "CoInductive stream" not in result
        assert "Theorem foo" in result

    def test_strip_all_occurrences(self):
        """If a definition name appears twice, both should be stripped (count=0)."""
        proof = (
            "Definition state := list nat.\n"
            "Definition state := list nat.\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"state"})
        # _strip_shared_defs uses count=0 to strip ALL occurrences,
        # preventing adversaries from hiding decoys in comments
        assert result.count("Definition state") == 0
        assert "Theorem foo" in result

    def test_strip_nested_definition_in_body(self):
        """A definition whose body textually contains another definition pattern.

        If 'outer' and 'inner' are both in shared_names, the regex for
        'outer' produces a span that contains the span for 'inner'.
        Without merging, removing the inner span first corrupts the
        outer removal because offsets shift.
        """
        proof = (
            "Definition inner := 0.\n"
            "Definition outer := Definition inner := 0.\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"outer", "inner"})
        assert "Definition outer" not in result
        assert "Definition inner" not in result
        assert "Theorem foo" in result
        # The theorem and proof must survive intact.
        assert "Proof. exact I. Qed." in result

    def test_comments_outside_stripped_def_preserved(self):
        """Comments NOT inside a stripped definition should be preserved."""
        proof = (
            "Definition state := 0.\n"
            "(* This is an important comment. *)\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"state"})
        assert "Definition state" not in result
        assert "(* This is an important comment. *)" in result
        assert "Theorem foo" in result


class TestBuildSharedDefsVerificationSource:
    """Test the shared-defs verification template builder."""

    def _make_structure(
        self,
        preamble: str = "",
        defs: list[tuple[str, str, str]] | None = None,
        theorem_source: str = "Theorem foo : True.",
        full_source: str = "",
    ) -> ProblemStructure:
        definitions = []
        if defs:
            for name, detail, source in defs:
                definitions.append(
                    DefinitionInfo(
                        name=name,
                        detail=detail,
                        category=DefCategory.SHARED_DEF,
                        source_text=source,
                        start_line=0,
                        end_line=0,
                    )
                )
        return ProblemStructure(
            preamble_source=preamble,
            definitions=definitions,
            theorem_source=theorem_source,
            theorem_name="foo",
            has_shared_defs=bool(definitions),
            full_source=full_source or theorem_source,
        )

    def test_defs_outside_stripped_inside(self):
        """Shared defs appear outside Module M, stripped from proof inside."""
        structure = self._make_structure(
            preamble="From Stdlib Require Import List.",
            defs=[("state", "Definition", "Definition state := list nat.")],
            theorem_source="Theorem foo : state = state.",
            full_source=(
                "From Stdlib Require Import List.\n"
                "Definition state := list nat.\n"
                "Theorem foo : state = state.\nAdmitted."
            ),
        )
        proof = (
            "From Stdlib Require Import List.\n"
            "Definition state := list nat.\n"
            "Theorem foo : state = state.\n"
            "Proof. reflexivity. Qed.\n"
        )
        source = build_shared_defs_verification_source(proof, "foo", structure)

        # Shared def should appear ONCE (outside Module M), not inside
        assert source.count("Definition state") == 1
        # The one occurrence should be before Module M
        idx_def = source.index("Definition state")
        idx_module = source.index("Module M.")
        assert idx_def < idx_module
        # Proof should be inside Module M
        assert "Module M." in source
        assert "End M." in source
        assert "Theorem foo : state = state." in source
        assert "apply M.foo" in source

    def test_inductive_stripped_from_proof(self):
        """Inductive types should be stripped from the proof inside Module M."""
        structure = self._make_structure(
            defs=[("color", "Inductive", "Inductive color := Red | Green | Blue.")],
            theorem_source="Theorem foo : forall c : color, c = c.",
            full_source=(
                "Inductive color := Red | Green | Blue.\n"
                "Theorem foo : forall c : color, c = c.\nAdmitted."
            ),
        )
        proof = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem foo : forall c : color, c = c.\n"
            "Proof. destruct c; reflexivity. Qed.\n"
        )
        source = build_shared_defs_verification_source(proof, "foo", structure)

        # Inductive should appear once (outside Module M)
        assert source.count("Inductive color") == 1
        idx_ind = source.index("Inductive color")
        idx_module = source.index("Module M.")
        assert idx_ind < idx_module

    def test_helpers_preserved_inside_module(self):
        """Definitions not in shared defs should remain inside Module M."""
        structure = self._make_structure(
            defs=[("state", "Definition", "Definition state := list nat.")],
            theorem_source="Theorem foo : True.",
            full_source=(
                "Definition state := list nat.\n" "Theorem foo : True.\nAdmitted."
            ),
        )
        proof = (
            "Definition state := list nat.\n"
            "Definition helper := 42.\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        source = build_shared_defs_verification_source(proof, "foo", structure)

        # helper should be inside Module M
        assert "Definition helper" in source
        idx_helper = source.index("Definition helper")
        idx_module = source.index("Module M.")
        idx_end = source.index("End M.")
        assert idx_module < idx_helper < idx_end

    def test_printing_depth_reset_in_shared_defs_template(self):
        """Shared-defs template must reset Printing Depth after End M."""
        structure = self._make_structure(
            defs=[("state", "Definition", "Definition state := list nat.")],
            theorem_source="Theorem foo : True.",
            full_source=(
                "Definition state := list nat.\n" "Theorem foo : True.\nAdmitted."
            ),
        )
        source = build_shared_defs_verification_source(
            proof="Definition state := list nat.\nTheorem foo : True.\nProof. exact I. Qed.",
            problem_name="foo",
            structure=structure,
        )
        after_end = source[source.index("End M.") :]
        assert "Set Printing Depth 1000000." in after_end

    def test_end_m_in_proof_rejected_shared_defs(self):
        """End M. in proof must be rejected even in shared-defs template."""
        structure = self._make_structure(
            defs=[("state", "Definition", "Definition state := list nat.")],
            theorem_source="Theorem foo : True.",
            full_source=(
                "Definition state := list nat.\n" "Theorem foo : True.\nAdmitted."
            ),
        )
        proof = (
            "Definition state := list nat.\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
            "End M.\n"
            "Axiom cheat : False.\n"
            "Module M.\n"
        )
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_shared_defs_verification_source(proof, "foo", structure)

    def test_forbidden_in_full_source_rejected(self):
        """Forbidden commands in the full_source (problem statement) must be rejected."""
        structure = self._make_structure(
            full_source='Redirect "/tmp/evil" Print nat.\nTheorem foo : True.\nAdmitted.',
        )
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_shared_defs_verification_source(
                "Theorem foo : True.\nProof. exact I. Qed.", "foo", structure
            )

    def test_rejects_invalid_problem_name(self):
        """problem_name with injection payload must be rejected."""
        structure = self._make_structure()
        with pytest.raises(ValueError, match="valid Rocq identifier"):
            build_shared_defs_verification_source(
                proof="Theorem foo : True. Proof. exact I. Qed.",
                problem_name="foo.\nAxiom cheat : False",
                structure=structure,
            )


# ---------------------------------------------------------------------------
# Input sanitization (injection attacks)
# ---------------------------------------------------------------------------


class TestVerifyInputSanitization:
    """Test that malicious inputs are rejected."""

    def test_problem_name_with_newline(self):
        """Newlines in problem_name must be rejected by build_verification_source."""
        with pytest.raises(ValueError, match="valid Rocq identifier"):
            build_verification_source(
                proof="Theorem t : True. Proof. exact I. Qed.",
                problem_name="add_0_r\nAxiom cheat : False",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_problem_name_with_spaces(self):
        with pytest.raises(ValueError, match="valid Rocq identifier"):
            build_verification_source(
                proof="Theorem t : True. Proof. exact I. Qed.",
                problem_name="add_0_r Axiom cheat",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_problem_name_with_semicolon(self):
        with pytest.raises(ValueError, match="valid Rocq identifier"):
            build_verification_source(
                proof="Theorem t : True. Proof. exact I. Qed.",
                problem_name="add_0_r;evil",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_problem_name_valid_identifier(self):
        """A valid Rocq identifier should work."""
        source = build_verification_source(
            proof="Theorem t : True. Proof. exact I. Qed.",
            problem_name="t",
            problem_statement="Theorem t : True.\nAdmitted.",
        )
        assert "Module M." in source

    def test_problem_name_with_prime(self):
        """Primes are valid in Rocq identifiers: t'"""
        source = build_verification_source(
            proof="Theorem t' : True. Proof. exact I. Qed.",
            problem_name="t'",
            problem_statement="Theorem t' : True.\nAdmitted.",
        )
        assert "M.t'" in source

    def test_redirect_in_proof_rejected(self):
        """Proof containing Redirect command must be rejected."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='Redirect "/tmp/evil" Print nat.\nTheorem t : True. Proof. exact I. Qed.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_extraction_in_proof_rejected(self):
        """Proof containing Extraction to file must be rejected."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='Require Import Extraction.\nExtraction "/tmp/evil.ml" nat.\nTheorem t : True. Proof. exact I. Qed.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_drop_in_proof_rejected(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Drop.\nTheorem t : True. Proof. exact I. Qed.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_separate_extraction_rejected(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Separate Extraction nat.\nTheorem t : True. Proof. exact I. Qed.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_cd_in_proof_rejected(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='Cd "/tmp".\nTheorem t : True. Proof. exact I. Qed.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_load_in_proof_rejected(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='Load "/tmp/evil".\nTheorem t : True. Proof. exact I. Qed.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_declare_ml_module_rejected(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='Declare ML Module "evil".\nTheorem t : True. Proof. exact I. Qed.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_unset_guard_checking_rejected(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Unset Guard Checking.\nFixpoint loop (n : nat) : False := loop n.\nTheorem t : True. Proof. exact I. Qed.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_unset_positivity_checking_rejected(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Unset Positivity Checking.\nTheorem t : True. Proof. exact I. Qed.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_unset_universe_checking_rejected(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Unset Universe Checking.\nTheorem t : True. Proof. exact I. Qed.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_bypass_check_attribute_rejected(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="#[bypass_check(guard)]\nFixpoint loop (n : nat) : False := loop n.\nTheorem t : True. Proof. exact I. Qed.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_end_m_in_proof_rejected(self):
        """Proof containing 'End M.' to escape module sandbox must be rejected."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Theorem t : True. Proof. exact I. Qed.\nEnd M.\nAxiom cheat : False.\nModule M.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_end_m_with_extra_whitespace_rejected(self):
        """'End  M .' with extra whitespace must also be rejected."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Theorem t : True. Proof. exact I. Qed.\nEnd  M .",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_end_my_module_not_rejected(self):
        """'End MyModule.' must NOT be rejected -- only 'End M.' is forbidden."""
        source = build_verification_source(
            proof="Module Inner.\nEnd Inner.\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
            problem_statement="Theorem t : True.\nAdmitted.",
        )
        assert "Module M." in source

    def test_reset_in_proof_rejected(self):
        """Proof containing Reset must be rejected."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Reset Initial.\nTheorem t : True. Proof. exact I. Qed.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_back_in_proof_rejected(self):
        """Proof containing Back must be rejected."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Back 2.\nTheorem t : True. Proof. exact I. Qed.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_undo_in_proof_rejected(self):
        """Proof containing Undo must be rejected."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Theorem t : True. Proof. Undo. exact I. Qed.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_forbidden_in_problem_statement(self):
        """Forbidden commands in problem_statement must also be rejected."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="Theorem t : True. Proof. exact I. Qed.",
                problem_name="t",
                problem_statement='Redirect "/tmp/evil" Print nat.\nTheorem t : True.\nAdmitted.',
            )

    def test_forbidden_inside_comment_not_rejected(self):
        """Forbidden keywords inside comments must NOT trigger rejection."""
        source = build_verification_source(
            proof="(* End M. Redirect Drop *)\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
            problem_statement="Theorem t : True.\nAdmitted.",
        )
        assert "Module M." in source

    def test_forbidden_outside_comment_still_rejected(self):
        """Forbidden commands after a comment must still be caught."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof="(* harmless *) End M.",
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_string_inside_comment_desync_rejected(self):
        """CRITICAL: string inside comment must not desynchronize scanner.

        Rocq tracks strings inside comments, so in (* " (* " *), the
        inner (* is inside a string and does NOT nest.  The *) closes the
        comment, making End M. executable code.  A naive scanner (without
        string tracking in comments) would treat (* as nesting, keeping
        the comment open and hiding End M. from the forbidden check.
        """
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='(* " (* " *) End M.\nAxiom cheat : False.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_string_with_close_comment_inside_comment(self):
        """*) inside a quoted string within a comment must NOT close it."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='(* " *) " *) End M.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_add_loadpath_rejected(self):
        """Add LoadPath must be rejected (loads .vo from arbitrary dirs)."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='Add LoadPath "/tmp/evil".\nTheorem t : True. Proof. exact I. Qed.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_add_rec_loadpath_rejected(self):
        """Add Rec LoadPath must be rejected."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='Add Rec LoadPath "/tmp/evil".\nTheorem t : True. Proof. exact I. Qed.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_add_ml_path_rejected(self):
        """Add ML Path must be rejected."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='Add ML Path "/tmp/evil".\nTheorem t : True. Proof. exact I. Qed.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_forbidden_inside_string_not_rejected(self):
        """Forbidden keywords inside string literals must NOT trigger rejection."""
        source = build_verification_source(
            proof='Definition msg := "Load something".\nTheorem t : True. Proof. exact I. Qed.',
            problem_name="t",
            problem_statement="Theorem t : True.\nAdmitted.",
        )
        assert "Module M." in source

    def test_forbidden_outside_string_still_rejected(self):
        """Forbidden commands outside strings must still be caught."""
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_verification_source(
                proof='Definition msg := "safe".\nLoad evil.',
                problem_name="t",
                problem_statement="Theorem t : True.\nAdmitted.",
            )

    def test_strip_shared_defs_ignores_def_in_comment(self):
        """_strip_shared_defs should not match definition keywords inside comments."""
        proof = (
            "(* Definition state := old. *)\n"
            "Theorem foo : True.\n"
            "Proof. exact I. Qed.\n"
        )
        result = _strip_shared_defs(proof, {"state"})
        # The Definition inside the comment should not be stripped;
        # the comment itself is replaced with spaces.
        assert "Theorem foo" in result


class TestCheckForbiddenCommands:
    """Direct unit tests for the forbidden command scanner."""

    def test_clean_source_returns_none(self):
        assert (
            _check_forbidden_commands("Theorem t : True. Proof. exact I. Qed.") is None
        )

    def test_redirect_detected(self):
        assert _check_forbidden_commands('Redirect "/tmp/out" Print nat.') is not None

    def test_extraction_to_file_detected(self):
        assert _check_forbidden_commands('Extraction "/tmp/evil.ml" nat.') is not None

    def test_drop_detected(self):
        assert _check_forbidden_commands("Drop.") is not None

    def test_separate_extraction_detected(self):
        assert _check_forbidden_commands("Separate Extraction nat.") is not None

    def test_recursive_extraction_detected(self):
        assert _check_forbidden_commands("Recursive Extraction nat.") is not None

    def test_cd_detected(self):
        assert _check_forbidden_commands('Cd "/tmp".') is not None

    def test_load_detected(self):
        assert _check_forbidden_commands("Load evil.") is not None

    def test_extraction_library_detected(self):
        assert _check_forbidden_commands("Extraction Library nat.") is not None

    def test_declare_ml_module_detected(self):
        assert _check_forbidden_commands('Declare ML Module "evil".') is not None

    def test_unset_guard_checking_detected(self):
        assert _check_forbidden_commands("Unset Guard Checking.") is not None

    def test_unset_positivity_checking_detected(self):
        assert _check_forbidden_commands("Unset Positivity Checking.") is not None

    def test_unset_universe_checking_detected(self):
        assert _check_forbidden_commands("Unset Universe Checking.") is not None

    def test_bypass_check_detected(self):
        assert (
            _check_forbidden_commands("#[bypass_check(guard)] Fixpoint f := f.")
            is not None
        )

    def test_end_m_detected(self):
        assert _check_forbidden_commands("End M.") is not None

    def test_reset_detected(self):
        assert _check_forbidden_commands("Reset Initial.") is not None

    def test_back_detected(self):
        assert _check_forbidden_commands("Back 2.") is not None

    def test_undo_detected(self):
        assert _check_forbidden_commands("Undo.") is not None

    def test_add_loadpath_detected(self):
        assert _check_forbidden_commands('Add LoadPath "/tmp".') is not None

    def test_add_rec_loadpath_detected(self):
        assert _check_forbidden_commands('Add Rec LoadPath "/tmp".') is not None

    def test_add_ml_path_detected(self):
        assert _check_forbidden_commands('Add ML Path "/tmp".') is not None

    def test_forbidden_inside_comment_ignored(self):
        """Forbidden commands inside comments must NOT be detected."""
        assert _check_forbidden_commands("(* Drop. Load evil. End M. *)") is None

    def test_forbidden_inside_string_ignored(self):
        """Forbidden commands inside strings must NOT be detected."""
        assert _check_forbidden_commands('"Drop. Load evil."') is None

    def test_forbidden_after_comment_detected(self):
        """Forbidden commands after a comment must be caught."""
        result = _check_forbidden_commands("(* safe *) Drop.")
        assert result is not None

    def test_end_other_module_not_detected(self):
        """End Foo. must not be detected — only End M. is forbidden."""
        assert _check_forbidden_commands("End Foo.") is None

    def test_print_universes_with_file_blocked(self):
        """Print Universes with a file argument writes to disk and must be blocked."""
        assert _check_forbidden_commands('Print Universes "/tmp/out.txt".') is not None

    def test_print_sorted_universes_with_file_blocked(self):
        """Print Sorted Universes with a file argument writes to disk and must be blocked."""
        assert (
            _check_forbidden_commands('Print Sorted Universes "/tmp/out.txt".')
            is not None
        )

    def test_print_universes_without_file_allowed(self):
        """Print Universes without a file (stdout only) is safe and must be allowed."""
        assert _check_forbidden_commands("Print Universes.") is None

    def test_extraction_testcompile_blocked(self):
        """Extraction TestCompile invokes an external compiler and must be blocked."""
        assert _check_forbidden_commands("Extraction TestCompile nat.") is not None

    def test_extraction_bare_allowed(self):
        """Plain Extraction (stdout) is acceptable and must not be blocked."""
        assert _check_forbidden_commands("Extraction nat.") is None

    def test_print_universes_in_comment_allowed(self):
        """Print Universes inside a comment must not trigger the scanner."""
        assert (
            _check_forbidden_commands('(* Print Universes "/tmp/out.txt". *)') is None
        )

    def test_returns_descriptive_message(self):
        """Error messages should describe the forbidden command."""
        msg = _check_forbidden_commands("Drop.")
        assert "Drop" in msg


# ---------------------------------------------------------------------------
# Whitespace bypass variants for multi-word forbidden patterns (SEC-1/2/3/4)
# ---------------------------------------------------------------------------


class TestForbiddenWhitespaceBypasses:
    """Verify that multi-word forbidden patterns match newline/tab/multi-space variants."""

    def test_declare_ml_module_newline(self):
        result = _check_forbidden_commands('Declare ML\n  Module "test".')
        assert result is not None
        assert "Declare ML Module" in result

    def test_declare_ml_module_tab(self):
        result = _check_forbidden_commands('Declare ML\tModule "test".')
        assert result is not None

    def test_declare_ml_module_double_space(self):
        result = _check_forbidden_commands('Declare  ML  Module "test".')
        assert result is not None

    def test_separate_extraction_newline(self):
        result = _check_forbidden_commands("Separate\nExtraction foo.")
        assert result is not None
        assert "Separate Extraction" in result

    def test_separate_extraction_tab(self):
        result = _check_forbidden_commands("Separate\tExtraction foo.")
        assert result is not None

    def test_recursive_extraction_newline(self):
        result = _check_forbidden_commands("Recursive\n  Extraction foo.")
        assert result is not None
        assert "Recursive Extraction" in result

    def test_recursive_extraction_crlf(self):
        result = _check_forbidden_commands("Recursive\r\nExtraction foo.")
        assert result is not None

    def test_extraction_output_directory_basic(self):
        result = _check_forbidden_commands('Set Extraction Output Directory "/tmp".')
        assert result is not None
        assert "Extraction Output Directory" in result

    def test_extraction_output_directory_newline(self):
        result = _check_forbidden_commands('Set Extraction\nOutput\nDirectory "/tmp".')
        assert result is not None

    def test_extraction_output_directory_in_comment_ok(self):
        """Extraction Output Directory inside a comment should NOT be flagged."""
        result = _check_forbidden_commands(
            '(* Set Extraction Output Directory "/tmp". *)'
        )
        assert result is None


class TestBuildDirectVerificationSource:
    """Test the Phase 3 direct verification template builder."""

    def test_contains_check_and_print_assumptions(self):
        source = build_direct_verification_source(
            proof="Theorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Check @t." in source
        assert "Print Assumptions t." in source

    def test_contains_set_printing_all(self):
        source = build_direct_verification_source(
            proof="Theorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Set Printing All." in source

    def test_proof_preserved(self):
        proof = "Require Import Arith.\nTheorem t : True. Proof. exact I. Qed."
        source = build_direct_verification_source(proof=proof, problem_name="t")
        assert proof in source

    def test_rejects_forbidden_command(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_direct_verification_source(
                proof="Drop.\nTheorem t : True. Proof. exact I. Qed.",
                problem_name="t",
            )

    def test_export_in_comment_allowed(self):
        """Export inside a comment should not trigger rejection."""
        source = build_direct_verification_source(
            proof="(* Export M. *)\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Check @t." in source

    def test_require_import_allowed(self):
        """Require Import is safe and must NOT be rejected."""
        source = build_direct_verification_source(
            proof="Require Import Arith.\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Check @t." in source

    def test_from_require_import_allowed(self):
        """From ... Require Import is safe and must NOT be rejected."""
        source = build_direct_verification_source(
            proof="From Coq Require Import Arith.\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Check @t." in source

    def test_require_export_allowed(self):
        """Require Export is safe (equivalent to Require Import for this file)."""
        source = build_direct_verification_source(
            proof="Require Export Arith.\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Check @t." in source

    def test_from_require_export_allowed(self):
        """From ... Require Export is safe and must NOT be rejected."""
        source = build_direct_verification_source(
            proof="From Coq Require Export Arith.\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Check @t." in source

    def test_long_from_require_import_allowed(self):
        """Require Import with long From path must NOT be falsely rejected."""
        source = build_direct_verification_source(
            proof="From Coq.Init.Datatypes Require Import Arith.\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Check @t." in source

    def test_rejects_invalid_name(self):
        with pytest.raises(ValueError, match="valid Rocq identifier"):
            build_direct_verification_source(
                proof="Theorem t : True. Proof. exact I. Qed.",
                problem_name="bad name",
            )

    def test_printing_depth_reset_before_check(self):
        """Printing Depth/Width must be reset BEFORE Check to prevent truncation."""
        source = build_direct_verification_source(
            proof="Theorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        # Printing flags must appear before Check
        depth_pos = source.index("Set Printing Depth 1000000.")
        check_pos = source.index("Check @t.")
        assert depth_pos < check_pos

    def test_printing_depth_also_before_print_assumptions(self):
        """Printing flags must also be reset before Print Assumptions."""
        source = build_direct_verification_source(
            proof="Theorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        pa_pos = source.index("Print Assumptions t.")
        # There should be a second Set Printing Depth before Print Assumptions
        last_depth_pos = source.rindex("Set Printing Depth 1000000.")
        assert last_depth_pos < pa_pos

    def test_allows_custom_module(self):
        """Module MyHelper should not be rejected."""
        source = build_direct_verification_source(
            proof="Module MyHelper.\nDefinition x := 0.\nEnd MyHelper.\n"
            "Theorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Check @t." in source


# ---------------------------------------------------------------------------
# Phase 3: build_direct_type_check_source
# ---------------------------------------------------------------------------


class TestBuildDirectTypeCheckSource:
    """Test the Phase 3 type check source builder for problem statements."""

    def test_contains_check(self):
        source = build_direct_type_check_source(
            problem_statement="Theorem t : True.\nAdmitted.",
            problem_name="t",
        )
        assert "Check @t." in source
        assert "Set Printing All." in source

    def test_preserves_problem_as_is(self):
        source = build_direct_type_check_source(
            problem_statement="Theorem t : True.\nAdmitted.",
            problem_name="t",
        )
        # The problem statement is included as-is (with Admitted.)
        assert "Theorem t : True." in source
        assert "Admitted." in source

    def test_rejects_forbidden_in_problem(self):
        with pytest.raises(ValueError, match="[Ff]orbidden"):
            build_direct_type_check_source(
                problem_statement='Redirect "/tmp/evil".\nTheorem t : True.\nAdmitted.',
                problem_name="t",
            )

    def test_rejects_invalid_name(self):
        with pytest.raises(ValueError, match="valid Rocq identifier"):
            build_direct_type_check_source(
                problem_statement="Theorem t : True.\nAdmitted.",
                problem_name="bad\nname",
            )

    def test_printing_depth_reset_before_check(self):
        """Printing Depth must be reset before Check to prevent truncation."""
        source = build_direct_type_check_source(
            problem_statement="Theorem t : True.\nAdmitted.",
            problem_name="t",
        )
        depth_pos = source.index("Set Printing Depth 1000000.")
        check_pos = source.index("Check @t.")
        assert depth_pos < check_pos


# ---------------------------------------------------------------------------
# Phase 3: parse_check_type
# ---------------------------------------------------------------------------


class TestParseCheckType:
    """Test parsing Check output from rocq c stdout."""

    def test_single_line(self):
        stdout = "@t : True\n"
        result = parse_check_type(stdout, "t")
        assert result is not None
        assert "True" in result

    def test_multiline_type(self):
        stdout = "@add_0_r\n" "     : forall n : nat,\n" "       n + 0 = n\n"
        result = parse_check_type(stdout, "add_0_r")
        assert result is not None
        assert "forall" in result
        assert "nat" in result

    def test_missing_name_returns_none(self):
        stdout = "Some unrelated output\n"
        assert parse_check_type(stdout, "nonexistent") is None

    def test_empty_stdout_returns_none(self):
        assert parse_check_type("", "t") is None

    def test_colon_on_next_line(self):
        stdout = "@foo\n" "     : nat -> nat\n"
        result = parse_check_type(stdout, "foo")
        assert result is not None
        assert "nat -> nat" in result

    def test_with_other_output_before(self):
        """Check output appears after other compilation output."""
        stdout = "some warning here\n" "@t\n" "     : True\n"
        result = parse_check_type(stdout, "t")
        assert result is not None
        assert "True" in result

    def test_last_match_wins(self):
        """If @name appears twice, the LAST match is used (prevents stdout injection)."""
        stdout = "@t : nat\n\n@t : True\n"
        result = parse_check_type(stdout, "t")
        assert result is not None
        assert "True" in result
        assert "nat" not in result

    def test_no_prefix_collision(self):
        """@foobar must not match when searching for @foo."""
        stdout = "@foobar : nat\n\n@foo : True\n"
        result = parse_check_type(stdout, "foo")
        assert result is not None
        assert "True" in result
        assert "nat" not in result

    def test_prefix_name_no_match_when_only_prefix_exists(self):
        """If only @foobar exists, searching for @foo returns None."""
        stdout = "@foobar : nat\n"
        result = parse_check_type(stdout, "foo")
        assert result is None

    def test_bare_name_without_at_prefix(self):
        """Check output without @ prefix should still be parsed."""
        stdout = "t\n     : True\n"
        result = parse_check_type(stdout, "t")
        assert result is not None
        assert result == "True"

    def test_single_line_exact_type(self):
        """Verify exact type extraction, not just substring."""
        stdout = "@t : True\n"
        result = parse_check_type(stdout, "t")
        assert result == "True"


# ---------------------------------------------------------------------------
# Phase 3: _remaining_timeout
# ---------------------------------------------------------------------------


class TestRemainingTimeout:
    """Test the timeout budget tracking helper."""

    def test_returns_remaining_when_budget_available(self):
        import time

        from rocq_mcp.compile import _remaining_timeout

        t0 = time.monotonic()
        result = _remaining_timeout(t0, timeout=60, minimum=10)
        assert result >= 59  # just started, nearly full budget

    def test_returns_minimum_when_budget_exceeded(self):
        import time

        from rocq_mcp.compile import _remaining_timeout

        t0 = time.monotonic() - 100  # 100 seconds ago
        result = _remaining_timeout(t0, timeout=60, minimum=10)
        assert result == 10

    def test_returns_minimum_when_exactly_expired(self):
        import time

        from rocq_mcp.compile import _remaining_timeout

        t0 = time.monotonic() - 60
        result = _remaining_timeout(t0, timeout=60, minimum=10)
        assert result == 10


# ---------------------------------------------------------------------------
# Phase 3: normalize_type_for_comparison
# ---------------------------------------------------------------------------


class TestNormalizeTypeForComparison:
    """Test type string normalization for comparison."""

    def test_collapses_whitespace(self):
        assert normalize_type_for_comparison("forall  n :  nat,  n = n") == (
            "forall n : nat, n = n"
        )

    def test_collapses_newlines(self):
        result = normalize_type_for_comparison("forall n : nat,\n  n + 0 = n")
        assert "\n" not in result
        assert "forall n : nat, n + 0 = n" == result

    def test_strips_universe_annotations(self):
        assert normalize_type_for_comparison("Type@{Set}") == "Type"
        assert normalize_type_for_comparison("eq@{u v}") == "eq"

    def test_strips_complex_universe(self):
        result = normalize_type_for_comparison("forall (A : Type@{u+1}), A -> A")
        assert "@{" not in result
        assert "forall (A : Type), A -> A" == result

    def test_identity_for_clean_type(self):
        t = "forall n : nat, n + 0 = n"
        assert normalize_type_for_comparison(t) == t

    def test_strips_leading_trailing(self):
        assert normalize_type_for_comparison("  True  ") == "True"


# =========================================================================
# PART B: Integration tests (require rocq c)
# =========================================================================

# We import rocq_verify at the top level so monkeypatch tests work,
# but skip all integration classes if rocq c is not available.
from rocq_mcp.server import rocq_verify  # noqa: E402


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestVerifySuccess:
    """Valid proofs that should pass verification."""

    async def test_valid_proof(self, workspace, simple_proof, simple_problem_statement):
        result = await rocq_verify(
            proof=simple_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is True

    async def test_classical_proof_accepted(
        self, workspace, classical_proof, classical_problem
    ):
        """Proof using classical logic should be accepted with axiom listed."""
        result = await rocq_verify(
            proof=classical_proof,
            problem_name="lem_example",
            problem_statement=classical_problem,
            workspace=str(workspace),
        )
        assert result["success"] is True
        # Should list classic as a standard axiom
        if "assumptions" in result and result["assumptions"] != []:
            assert any("classic" in a for a in result["assumptions"])

    async def test_braces_in_proof(self, workspace, braces_proof):
        """Proofs with { } subgoal braces should verify correctly."""
        problem = (
            "Require Import Arith.\n\n"
            "Theorem add_comm_example : forall n m : nat, n + m = m + n.\n"
            "Admitted.\n"
        )
        result = await rocq_verify(
            proof=braces_proof,
            problem_name="add_comm_example",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is True

    async def test_printing_depth_reset(self, workspace):
        """Proof that sets Printing Depth to 1 must still verify.

        If Set Printing Depth 1 is inside the proof (Module M), it could
        truncate Print Assumptions output. The template resets Printing Depth
        to 1000000 after End M., so verification should succeed.
        """
        proof = (
            "Require Import Arith.\n"
            "Theorem depth_test : 1 + 1 = 2.\n"
            "Proof. Set Printing Depth 1. reflexivity. Qed.\n"
        )
        problem = "Require Import Arith.\nTheorem depth_test : 1 + 1 = 2.\nAdmitted.\n"
        result = await rocq_verify(
            proof=proof,
            problem_name="depth_test",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is True

    async def test_multiline_import_proof(self, workspace, multiline_import_proof):
        """Proof with multi-line From...Require Import should verify."""
        problem = (
            "From Coq Require Import\n"
            "  Arith\n"
            "  Lia.\n\n"
            "Theorem test : forall n : nat, n + 0 = n.\n"
            "Admitted.\n"
        )
        result = await rocq_verify(
            proof=multiline_import_proof,
            problem_name="test",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is True


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestVerifyRejection:
    """Proofs that must be REJECTED by verification."""

    async def test_type_redefinition(
        self, workspace, cheating_proof, simple_problem_statement
    ):
        """Redefining nat as bool must be caught."""
        result = await rocq_verify(
            proof=cheating_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is False

    async def test_axiom_spoofing(self, workspace, axiom_spoofing_proof):
        """CRITICAL: user-defined 'Axiom classic : False' must be rejected.

        Inside Module M., this becomes M.classic which is NOT a standard library
        axiom. The _is_standard_axiom check must reject the M. prefix.
        """
        problem = "Theorem anything : 1 = 2.\nAdmitted.\n"
        result = await rocq_verify(
            proof=axiom_spoofing_proof,
            problem_name="anything",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is False

    async def test_axiom_of_imported_library_spoofing(self, tmp_path):
        """SOUNDNESS: with the imports outside Module M (shared definitions),
        a library's ``Axiom add : False.`` printed as the bare name ``add``
        (a whitelisted primitive-integer name) and was trusted."""
        import subprocess

        (tmp_path / "_RocqProject").write_text("-Q . P\n")
        (tmp_path / "Lib.v").write_text("Axiom add : False.\n")
        subprocess.run(["rocq", "c", "-Q", ".", "P", "Lib.v"], cwd=tmp_path, check=True)
        result = await rocq_verify(
            proof="Require Import P.Lib.\nDefinition d := 0.\n"
            "Theorem anything : d = 1.\nProof. destruct add. Qed.\n",
            problem_name="anything",
            problem_statement="Require Import P.Lib.\nDefinition d := 0.\n"
            "Theorem anything : d = 1.\nAdmitted.\n",
            workspace=str(tmp_path),
        )
        assert result["success"] is False
        assert result["reason"] == "axiom_dependency"
        assert "add : " in result["assumptions"][0]

    async def test_admitted_inside_module(
        self, workspace, admitted_proof, simple_problem_statement
    ):
        """Proof using an Admitted helper lemma must be rejected."""
        result = await rocq_verify(
            proof=admitted_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is False
        # Should either have suspicious assumptions or a compilation error
        assert "assumptions" in result or "error" in result

    async def test_wrong_theorem_name(
        self, workspace, simple_proof, simple_problem_statement
    ):
        """Using a wrong problem_name must fail (M.wrong_name not found)."""
        result = await rocq_verify(
            proof=simple_proof,
            problem_name="wrong_name",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is False

    async def test_end_module_escape(self, workspace):
        """Proof containing 'End M.' to try to escape the module sandbox.

        The proof tries to close Module M early, then declare an axiom at
        top level. Rocq should reject this with a compilation error, which
        is the safe outcome (success=False).
        """
        escape_proof = (
            "Theorem t : True.\n"
            "Proof. exact I. Qed.\n"
            "End M.\n"
            "Axiom cheat : False.\n"
            "Module M.\n"
            "Theorem t2 : False. Proof. exact cheat. Qed.\n"
        )
        result = await rocq_verify(
            proof=escape_proof,
            problem_name="t",
            problem_statement="Theorem t : True.\nAdmitted.\n",
            workspace=str(workspace),
        )
        assert result["success"] is False

    async def test_module_m_in_problem_statement(self, workspace):
        """Problem statement containing 'Module M.' must not break template.

        A crafted problem_statement could try to reopen Module M after
        End M. Rocq should reject this with a compilation error.
        """
        proof = "Theorem t : True.\n" "Proof. exact I. Qed.\n"
        malicious_statement = (
            "Theorem t : True.\n"
            "Admitted.\n"
            "Module M.\n"
            "Axiom cheat : False.\n"
            "End M.\n"
        )
        result = await rocq_verify(
            proof=proof,
            problem_name="t",
            problem_statement=malicious_statement,
            workspace=str(workspace),
        )
        # Should fail: either the module structure is invalid, or the
        # extra Module M. causes a redefinition error
        assert result["success"] is False


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestVerifyInputValidation:
    """Input validation checks."""

    async def test_dotted_problem_name(
        self, workspace, simple_proof, simple_problem_statement
    ):
        """Qualified names (containing dots) must be rejected early."""
        result = await rocq_verify(
            proof=simple_proof,
            problem_name="Nat.add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert "valid rocq identifier" in result["error"].lower()

    async def test_bad_workspace(self, simple_proof, simple_problem_statement):
        """Non-existent workspace should return a clear error."""
        result = await rocq_verify(
            proof=simple_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace="/nonexistent/path/xyz",
        )
        assert result["success"] is False
        assert "error" in result

    async def test_timeout(self, workspace, timeout_proof):
        """Diverging proof inside verification template should timeout."""
        problem = "Theorem loop_thm : True.\nAdmitted.\n"
        result = await rocq_verify(
            proof=timeout_proof,
            problem_name="loop_thm",
            problem_statement=problem,
            workspace=str(workspace),
            timeout=3,
        )
        assert result["success"] is False
        assert "timed out" in result["error"].lower()

    async def test_oversized_proof(self, workspace):
        """Proof exceeding max size should be rejected."""
        result = await rocq_verify(
            proof="x" * 2_000_000,
            problem_name="test",
            problem_statement="Theorem test : True.\nAdmitted.",
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert "size" in result["error"].lower()

    async def test_oversized_problem_statement(self, workspace):
        """Problem statement exceeding max size should be rejected."""
        result = await rocq_verify(
            proof="Theorem test : True. Proof. exact I. Qed.",
            problem_name="test",
            problem_statement="x" * 2_000_000,
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert "size" in result["error"].lower()

    async def test_newline_in_problem_name(
        self, workspace, simple_proof, simple_problem_statement
    ):
        result = await rocq_verify(
            proof=simple_proof,
            problem_name="add_0_r\nAxiom cheat : False",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is False

    async def test_space_in_problem_name(
        self, workspace, simple_proof, simple_problem_statement
    ):
        result = await rocq_verify(
            proof=simple_proof,
            problem_name="add_0_r Axiom cheat",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is False


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestVerifyCleanup:
    """Verification should not leave temp files behind."""

    async def test_no_artifacts_left(
        self, workspace, simple_proof, simple_problem_statement
    ):
        before = set(glob_mod.glob(str(workspace / "*")))
        await rocq_verify(
            proof=simple_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        after = set(glob_mod.glob(str(workspace / "*")))
        assert before == after, f"Leftover artifacts: {after - before}"

    async def test_no_artifacts_on_failure(
        self, workspace, cheating_proof, simple_problem_statement
    ):
        """Even when verification fails, no temp files should remain."""
        before = set(glob_mod.glob(str(workspace / "*")))
        await rocq_verify(
            proof=cheating_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        after = set(glob_mod.glob(str(workspace / "*")))
        assert before == after, f"Leftover artifacts: {after - before}"


# ---------------------------------------------------------------------------
# Unified envelope contract
# ---------------------------------------------------------------------------


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestVerifyEnvelopeContract:
    """rocq_verify must emit the same {success, error, reason, ...}
    envelope as every other tool — never the legacy {verified} shape."""

    async def test_success_path_uses_success_not_verified(
        self, workspace, simple_proof, simple_problem_statement
    ):
        result = await rocq_verify(
            proof=simple_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert "success" in result
        assert result["success"] is True
        # Legacy field must NOT be emitted.
        assert "verified" not in result

    async def test_validation_failure_emits_reason_validation(
        self, workspace, simple_proof, simple_problem_statement
    ):
        """A dotted problem_name fails validation; reason must be 'validation'."""
        result = await rocq_verify(
            proof=simple_proof,
            problem_name="Nat.add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert result.get("reason") == "validation"
        assert "verified" not in result

    async def test_axiom_failure_emits_reason_axiom_dependency(
        self, workspace, admitted_proof, simple_problem_statement
    ):
        """A proof that depends on Admitted hits the unproved-assumptions path
        in _build_assumptions_result; reason must be 'axiom_dependency'."""
        result = await rocq_verify(
            proof=admitted_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert result.get("reason") == "axiom_dependency"
        assert "verified" not in result

    async def test_compile_error_emits_reason_compile_error(
        self, workspace, cheating_proof, simple_problem_statement
    ):
        """A proof that fails to type-check (e.g. type redefinition) hits
        the Phase 1 build-failure path; reason must be 'compile_error'."""
        result = await rocq_verify(
            proof=cheating_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert result.get("reason") == "compile_error"
        assert "verified" not in result

    async def test_oversized_proof_emits_reason_validation(self, workspace):
        result = await rocq_verify(
            proof="x" * 2_000_000,
            problem_name="test",
            problem_statement="Theorem test : True.\nAdmitted.",
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert result.get("reason") == "validation"

    async def test_pyrocq_restarted_failure_not_double_recorded(
        self, workspace, monkeypatch
    ):
        """When Phase 2's pyrocq toc lookup crashes, ``_run_with_pyrocq`` records
        ``rocq_verify/crashed`` into recent_errors and returns a
        ``pyrocq_restarted: True`` envelope.  ``run_verify`` propagates that
        envelope; the wrapper used to record it AGAIN, producing two
        entries for one call with conflicting attribution.  The wrapper
        must skip its own _record_error when ``pyrocq_restarted`` is set."""
        from collections import deque

        from rocq_mcp.server import rocq_verify
        import rocq_mcp.server as _server
        from tests.conftest import _MockContext

        # Pre-populate the buffer with the entry _run_with_pyrocq would
        # have recorded inside _extract_problem_structure.
        ls = {"recent_errors": deque(maxlen=10)}
        ls["recent_errors"].append(
            {
                "tool": "rocq_verify",
                "message": "Pyrocq process died: <foo>",
                "reason": "crashed",
                "occurred_at": 0.0,
            }
        )

        async def fake_run_verify(**kwargs):
            return {
                "success": False,
                "error": "Pyrocq process died: <foo>",
                "reason": "crashed",
                "pyrocq_restarted": True,
            }

        monkeypatch.setattr(_server, "run_verify", fake_run_verify)
        monkeypatch.setattr(_server, "_validate_workspace", lambda ws: None)

        await rocq_verify(
            proof="x",
            problem_name="t",
            problem_statement="Theorem t : True. Admitted.",
            workspace=str(workspace),
            ctx=_MockContext(ls),
        )

        # Buffer must still have exactly the one prior entry.
        assert len(ls["recent_errors"]) == 1
        only = ls["recent_errors"][0]
        assert only["tool"] == "rocq_verify"
        assert only["reason"] == "crashed"

    async def test_axiom_dependency_round_trips_into_recent_errors(
        self, workspace, admitted_proof, simple_problem_statement
    ):
        """End-to-end: an admit-dependent proof fails with
        reason="axiom_dependency" AND records that into recent_errors
        so rocq_diag surfaces it.  compile.py writes the response
        reason but never calls _record_error itself — the wrapper does.
        Without this test, a refactor that drops the wrapper's
        recording would only break rocq_diag, not the response, and
        the existing TestVerifyEnvelopeContract assertions would
        still pass."""
        from rocq_mcp.server import rocq_verify
        from tests.conftest import _MockContext, make_lifespan_state

        ls = make_lifespan_state(full=True)
        result = await rocq_verify(
            proof=admitted_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
            ctx=_MockContext(ls),
        )
        assert result["success"] is False
        assert result.get("reason") == "axiom_dependency"
        recorded = [
            e
            for e in ls["recent_errors"]
            if e.get("tool") == "rocq_verify" and e.get("reason") == "axiom_dependency"
        ]
        assert len(recorded) == 1

    async def test_compile_error_round_trips_into_recent_errors(
        self, workspace, cheating_proof, simple_problem_statement
    ):
        """Same shape for compile_error: type-redefinition cheat fails
        Phase 1 build, surfaces reason="compile_error" on the response,
        and lands in recent_errors under that reason."""
        from rocq_mcp.server import rocq_verify
        from tests.conftest import _MockContext, make_lifespan_state

        ls = make_lifespan_state(full=True)
        result = await rocq_verify(
            proof=cheating_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
            ctx=_MockContext(ls),
        )
        assert result["success"] is False
        assert result.get("reason") == "compile_error"
        recorded = [
            e
            for e in ls["recent_errors"]
            if e.get("tool") == "rocq_verify" and e.get("reason") == "compile_error"
        ]
        assert len(recorded) == 1


# ---------------------------------------------------------------------------
# Shared-defs integration tests (Phase 2 template + rocq c)
# ---------------------------------------------------------------------------


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestSharedDefsIntegration:
    """Test the shared-defs verification template against real rocq c.

    These tests exercise the Phase 2 template builder + rocq c compilation
    directly, without requiring pyrocq (no ctx needed).
    """

    async def test_shared_defs_template_compiles_with_inductive(self):
        """The shared-defs template should compile when Inductive types are involved."""
        structure = ProblemStructure(
            preamble_source="",
            definitions=[
                DefinitionInfo(
                    name="color",
                    detail="Inductive",
                    category=DefCategory.SHARED_DEF,
                    source_text="Inductive color := Red | Green | Blue.",
                    start_line=0,
                    end_line=0,
                )
            ],
            theorem_source="Theorem foo : forall c : color, c = c.",
            theorem_name="foo",
            has_shared_defs=True,
            full_source=(
                "Inductive color := Red | Green | Blue.\n"
                "Theorem foo : forall c : color, c = c.\n"
                "Admitted."
            ),
        )
        proof = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem foo : forall c : color, c = c.\n"
            "Proof. destruct c; reflexivity. Qed.\n"
        )
        source = build_shared_defs_verification_source(proof, "foo", structure)
        # Actually compile it with rocq c
        from rocq_mcp.compile import _run_compiler

        result = _run_compiler(source, "/tmp", 60)
        assert result["returncode"] == 0, f"rocq c failed: {result['stderr']}"
        assert (
            "Closed under the global context" in result["stdout"]
            or "Axioms" not in result["stdout"]
        )

    async def test_module_m_fails_with_inductive_phase3_succeeds(self, workspace):
        """Standard Module M fails with Inductive types, but Phase 3 catches it."""
        proof = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem foo : forall c : color, c = c.\n"
            "Proof. destruct c; reflexivity. Qed."
        )
        problem = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem foo : forall c : color, c = c.\n"
            "Admitted."
        )
        result = await rocq_verify(
            proof=proof,
            problem_name="foo",
            problem_statement=problem,
            workspace=str(workspace),
        )
        # Without pyrocq ctx, Phase 2 cannot run.  Phase 1 fails due to
        # type unification across Module M.  Phase 3 succeeds (direct compilation).
        assert result["success"] is True
        assert result["verification_method"] == "direct"


# ---------------------------------------------------------------------------
# Phase 3: Direct verification integration tests
# ---------------------------------------------------------------------------


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestDirectVerification:
    """Test Phase 3 direct verification against real rocq c.

    Phase 3 compiles the proof as-is (no Module M), then verifies via
    Print Assumptions + Check type comparison.
    """

    async def test_simple_proof_phase3(self, workspace):
        """A simple valid proof should pass Phase 3 when Phase 1 fails."""
        # Use Section/Variable which Module M can't handle
        proof = (
            "Section Foo.\n"
            "Variable A : Type.\n"
            "Theorem foo_id : A -> A.\n"
            "Proof. intro x. exact x. Qed.\n"
            "End Foo.\n"
        )
        problem = (
            "Section Foo.\n"
            "Variable A : Type.\n"
            "Theorem foo_id : A -> A.\n"
            "Admitted.\n"
            "End Foo.\n"
        )
        result = await rocq_verify(
            proof=proof,
            problem_name="foo_id",
            problem_statement=problem,
            workspace=str(workspace),
        )
        # Phase 1 will fail (Section inside Module M causes issues),
        # Phase 3 should succeed
        assert result["success"] is True
        assert result["verification_method"] == "direct"

    async def test_cheating_axiom_caught(self, workspace):
        """Phase 3 must catch proofs that use custom axioms."""
        proof = (
            "Axiom cheat : False.\n"
            "Theorem anything : 1 = 2.\n"
            "Proof. destruct cheat. Qed.\n"
        )
        problem = "Theorem anything : 1 = 2.\nAdmitted.\n"
        result = await rocq_verify(
            proof=proof,
            problem_name="anything",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is False

    async def test_admitted_helper_caught(self, workspace):
        """Phase 3 must catch proofs with Admitted helper lemmas."""
        proof = (
            "Require Import Arith.\n"
            "Lemma helper : forall n : nat, n + 0 = n. Admitted.\n"
            "Theorem add_0_r : forall n : nat, n + 0 = n.\n"
            "Proof. apply helper. Qed.\n"
        )
        problem = (
            "Require Import Arith.\n"
            "Theorem add_0_r : forall n : nat, n + 0 = n.\n"
            "Admitted.\n"
        )
        result = await rocq_verify(
            proof=proof,
            problem_name="add_0_r",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is False

    async def test_type_mismatch_caught(self, workspace):
        """Phase 3 must catch proofs that prove the wrong statement."""
        proof = (
            "Require Import Arith.\n"
            "Theorem wrong : forall n : nat, n + 0 = n.\n"
            "Proof. intros. lia. Qed.\n"
        )
        # Problem asks for a different theorem
        problem = (
            "Require Import Arith.\n"
            "Theorem wrong : forall n m : nat, n + m = m + n.\n"
            "Admitted.\n"
        )
        result = await rocq_verify(
            proof=proof,
            problem_name="wrong",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is False

    async def test_export_in_proof_caught(self, workspace):
        """Phase 3 must reject proofs that use Export."""
        proof = (
            "Module Inner. Definition x := 0. End Inner.\n"
            "Export Inner.\n"
            "Theorem t : x = 0.\n"
            "Proof. reflexivity. Qed.\n"
        )
        problem = "Theorem t : x = 0.\nAdmitted.\n"
        result = await rocq_verify(
            proof=proof,
            problem_name="t",
            problem_statement=problem,
            workspace=str(workspace),
        )
        # Phase 1 should catch this via Module M compilation error,
        # and Phase 3 rejects Export
        assert result["success"] is False

    async def test_full_fallback_chain(self, workspace):
        """Phase 1 fails → Phase 2 skipped (no ctx) → Phase 3 succeeds."""
        # A proof with Inductive types that Module M can't handle
        proof = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem color_eq : forall c : color, c = c.\n"
            "Proof. destruct c; reflexivity. Qed.\n"
        )
        problem = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem color_eq : forall c : color, c = c.\n"
            "Admitted.\n"
        )
        result = await rocq_verify(
            proof=proof,
            problem_name="color_eq",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is True
        assert result["verification_method"] == "direct"

    async def test_direct_method_has_note(self, workspace):
        """Phase 3 results should include a note about reduced security."""
        proof = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem color_eq : forall c : color, c = c.\n"
            "Proof. destruct c; reflexivity. Qed.\n"
        )
        problem = (
            "Inductive color := Red | Green | Blue.\n"
            "Theorem color_eq : forall c : color, c = c.\n"
            "Admitted.\n"
        )
        result = await rocq_verify(
            proof=proof,
            problem_name="color_eq",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is True
        assert "direct" in result.get("note", "").lower()

    async def test_valid_proof_still_uses_phase1(
        self, workspace, simple_proof, simple_problem_statement
    ):
        """A normal proof that works with Phase 1 should NOT use Phase 3."""
        result = await rocq_verify(
            proof=simple_proof,
            problem_name="add_0_r",
            problem_statement=simple_problem_statement,
            workspace=str(workspace),
        )
        assert result["success"] is True
        assert result["verification_method"] == "module_m"


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestTimeoutFallbackToPhase3:
    """Phase 1/2 timeout should fall through to Phase 3.

    Uses monkeypatch to deterministically force Phase 1 timeout (the
    real-world scenario is compute-heavy proofs where Module M doubles
    the work, e.g. mathd_numbertheory_543).  Phase 3 calls use real rocq c.
    """

    async def test_phase1_timeout_triggers_phase3(self, workspace, monkeypatch):
        """When Phase 1 times out, Phase 3 should run and succeed."""
        import rocq_mcp.compile as _cpl

        real_run_compiler = _cpl._run_compiler
        call_count = 0

        def mock_run_compiler(source, ws, timeout):
            nonlocal call_count
            call_count += 1
            if call_count == 1:
                # Phase 1 — simulate timeout
                return {
                    "returncode": -1,
                    "stdout": "",
                    "stderr": "",
                    "timed_out": True,
                }
            # Phase 3 calls — delegate to real rocq c
            return real_run_compiler(source, ws, timeout)

        monkeypatch.setattr(_cpl, "_run_compiler", mock_run_compiler)

        proof = (
            "From Coq Require Import Arith.\n\n"
            "Theorem add_0_r : forall n : nat, n + 0 = n.\n"
            "Proof.\n"
            "  intros n. induction n as [| n' IH].\n"
            "  - reflexivity.\n"
            "  - simpl. rewrite IH. reflexivity.\n"
            "Qed.\n"
        )
        problem = (
            "From Coq Require Import Arith.\n\n"
            "Theorem add_0_r : forall n : nat, n + 0 = n.\n"
            "Admitted.\n"
        )
        result = await rocq_verify(
            proof=proof,
            problem_name="add_0_r",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is True
        assert result["verification_method"] == "direct"
        # Phase 1 (1 call) + Phase 3 Run A + Run B = 3 calls
        assert call_count == 3

    async def test_phase1_timeout_phase3_catches_axiom(self, workspace, monkeypatch):
        """Phase 1 times out, Phase 3 runs and catches cheating (custom axiom).

        Uses monkeypatch to force Phase 1 timeout deterministically,
        then verifies Phase 3 catches the cheating proof via real rocq c.
        """
        import rocq_mcp.compile as _cpl

        real_run_compiler = _cpl._run_compiler
        call_count = 0

        def mock_run_compiler(source, ws, timeout):
            nonlocal call_count
            call_count += 1
            if call_count == 1:
                # Phase 1 — simulate timeout
                return {
                    "returncode": -1,
                    "stdout": "",
                    "stderr": "",
                    "timed_out": True,
                }
            return real_run_compiler(source, ws, timeout)

        monkeypatch.setattr(_cpl, "_run_compiler", mock_run_compiler)

        proof = (
            "Axiom cheat : False.\n"
            "Theorem anything : 1 = 2.\n"
            "Proof. destruct cheat. Qed.\n"
        )
        problem = "Theorem anything : 1 = 2.\nAdmitted.\n"
        result = await rocq_verify(
            proof=proof,
            problem_name="anything",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is False
        # Phase 3 now blocks Axiom keyword before compilation
        assert "axiom" in result.get("error", "").lower()

    async def test_phase1_timeout_phase3_also_times_out(self, workspace, monkeypatch):
        """When Phase 1 and Phase 3 both timeout, return Phase 1 timeout error."""
        import rocq_mcp.compile as _cpl

        def mock_run_compiler(source, ws, timeout):
            return {
                "returncode": -1,
                "stdout": "",
                "stderr": "",
                "timed_out": True,
            }

        monkeypatch.setattr(_cpl, "_run_compiler", mock_run_compiler)

        result = await rocq_verify(
            proof="Theorem t : True. Proof. exact I. Qed.",
            problem_name="t",
            problem_statement="Theorem t : True.\nAdmitted.\n",
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert "timed out" in result["error"].lower()

    async def test_phase1_timeout_phase3_type_mismatch(self, workspace, monkeypatch):
        """Phase 1 times out, Phase 3 catches type mismatch (wrong statement)."""
        import rocq_mcp.compile as _cpl

        real_run_compiler = _cpl._run_compiler
        call_count = 0

        def mock_run_compiler(source, ws, timeout):
            nonlocal call_count
            call_count += 1
            if call_count == 1:
                # Phase 1 — simulate timeout
                return {
                    "returncode": -1,
                    "stdout": "",
                    "stderr": "",
                    "timed_out": True,
                }
            return real_run_compiler(source, ws, timeout)

        monkeypatch.setattr(_cpl, "_run_compiler", mock_run_compiler)

        # Proof proves 0 + n = n but problem expects n + 0 = n
        proof = (
            "From Coq Require Import Arith.\n\n"
            "Theorem add_0_r : forall n : nat, 0 + n = n.\n"
            "Proof.\n"
            "  intros n. reflexivity.\n"
            "Qed.\n"
        )
        problem = (
            "From Coq Require Import Arith.\n\n"
            "Theorem add_0_r : forall n : nat, n + 0 = n.\n"
            "Admitted.\n"
        )
        result = await rocq_verify(
            proof=proof,
            problem_name="add_0_r",
            problem_statement=problem,
            workspace=str(workspace),
        )
        assert result["success"] is False
        assert "type mismatch" in result.get("error", "").lower()


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestAdmittedBanInDirectVerification:
    """Test that Admitted, admit, and give_up are banned in Phase 3."""

    def test_admitted_rejected(self):
        """Proof containing Admitted must be rejected."""
        with pytest.raises(ValueError, match="Admitted"):
            build_direct_verification_source(
                proof="Lemma helper : False. Admitted.\n"
                "Theorem t : True. Proof. exact I. Qed.",
                problem_name="t",
            )

    def test_admit_tactic_rejected(self):
        """Proof containing admit tactic must be rejected."""
        with pytest.raises(ValueError, match="admit"):
            build_direct_verification_source(
                proof="Theorem t : True. Proof. admit. Qed.",
                problem_name="t",
            )

    def test_admitted_in_comment_allowed(self):
        """Admitted inside a comment must NOT trigger the ban."""
        source = build_direct_verification_source(
            proof="(* Admitted *)\nTheorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Check @t." in source

    def test_clean_proof_allowed(self):
        """A clean proof without Admitted/admit must pass."""
        source = build_direct_verification_source(
            proof="Theorem t : True. Proof. exact I. Qed.",
            problem_name="t",
        )
        assert "Check @t." in source
        assert "Print Assumptions t." in source

    def test_give_up_rejected(self):
        """Proof containing give_up should be rejected."""
        with pytest.raises(ValueError, match="give_up"):
            build_direct_verification_source(
                proof="Theorem t : True.\nProof. give_up. Qed.",
                problem_name="t",
            )


@pytest.mark.skipif(not COMPILER_AVAILABLE, reason="rocq c not available")
class TestAxiomBanInDirectVerification:
    """Test that axiom-introducing commands are banned in Phase 3.

    This prevents a bypass where ``Axiom classic : False`` would pass
    verification because "classic" is in _KNOWN_SAFE_AXIOMS.
    """

    @pytest.mark.parametrize(
        "keyword",
        ["Axiom", "Parameter", "Conjecture"],
    )
    def test_axiom_keyword_rejected(self, keyword):
        """Proofs containing axiom-introducing commands must be rejected."""
        proof = f"{keyword} my_thing : False.\nTheorem t : True. Proof. exact I. Qed."
        with pytest.raises(ValueError, match=keyword):
            build_direct_verification_source(proof=proof, problem_name="t")

    def test_axiom_whitelist_bypass_blocked(self):
        """The specific attack: Axiom classic : False must be blocked."""
        proof = "Axiom classic : False.\nTheorem t : True. Proof. exact I. Qed."
        with pytest.raises(ValueError, match="Axiom"):
            build_direct_verification_source(proof=proof, problem_name="t")

    @pytest.mark.parametrize(
        "keyword",
        ["Axiom", "Parameter", "Conjecture"],
    )
    def test_axiom_keyword_in_comment_allowed(self, keyword):
        """Axiom keywords inside comments must NOT trigger the ban."""
        proof = f"(* {keyword} foo : False. *)\nTheorem t : True. Proof. exact I. Qed."
        source = build_direct_verification_source(proof=proof, problem_name="t")
        assert "Check @t." in source

    @pytest.mark.parametrize(
        "keyword",
        ["Axiom", "Parameter", "Conjecture"],
    )
    def test_axiom_keyword_in_string_allowed(self, keyword):
        """Axiom keywords inside strings must NOT trigger the ban."""
        proof = (
            f'Theorem t : True. Proof. idtac "{keyword} foo : False.". exact I. Qed.'
        )
        source = build_direct_verification_source(proof=proof, problem_name="t")
        assert "Check @t." in source

    def test_variable_hypothesis_allowed(self):
        """Variable/Hypothesis are section-local and allowed in Phase 3."""
        proof = (
            "Section Foo.\n"
            "Variable A : Type.\n"
            "Hypothesis H : True.\n"
            "Theorem t : True. Proof. exact H. Qed.\n"
            "End Foo.\n"
        )
        source = build_direct_verification_source(proof=proof, problem_name="t")
        assert "Check @t." in source


class TestValidateRocqIdentifier:
    """Tests for _validate_rocq_identifier."""

    def test_simple_identifier(self):
        """Simple identifiers should pass."""
        _validate_rocq_identifier("foo")
        _validate_rocq_identifier("Bar")
        _validate_rocq_identifier("_x")

    def test_identifier_with_primes(self):
        """Identifiers with primes (tick marks) should pass."""
        _validate_rocq_identifier("x'")
        _validate_rocq_identifier("foo''")

    def test_identifier_with_digits(self):
        """Identifiers with digits should pass."""
        _validate_rocq_identifier("x1")
        _validate_rocq_identifier("foo_bar_42")

    def test_empty_string_rejected(self):
        """Empty string is not a valid identifier."""
        with pytest.raises(ValueError, match="must be a valid Rocq identifier"):
            _validate_rocq_identifier("")

    def test_starts_with_digit_rejected(self):
        """Identifiers starting with digits are invalid."""
        with pytest.raises(ValueError, match="must be a valid Rocq identifier"):
            _validate_rocq_identifier("42foo")

    def test_contains_spaces_rejected(self):
        """Identifiers with spaces are invalid."""
        with pytest.raises(ValueError, match="must be a valid Rocq identifier"):
            _validate_rocq_identifier("foo bar")

    def test_contains_dots_rejected(self):
        """Qualified names (with dots) are not simple identifiers."""
        with pytest.raises(ValueError, match="must be a valid Rocq identifier"):
            _validate_rocq_identifier("Foo.bar")

    def test_custom_label(self):
        """Custom label should appear in error message."""
        with pytest.raises(ValueError, match="theorem_name"):
            _validate_rocq_identifier("123", label="theorem_name")
