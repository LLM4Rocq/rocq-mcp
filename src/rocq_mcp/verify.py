"""Module M. verification template, Print Assumptions parsing, axiom whitelist."""

from __future__ import annotations

import re
from typing import Any
from dataclasses import dataclass
from enum import Enum, auto

# ---------------------------------------------------------------------------
# Shared constants and helpers
# ---------------------------------------------------------------------------

_ROCQ_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_ROCQ_QUALIFIED_NAME_RE = re.compile(
    r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*"
)


def _validate_rocq_identifier(name: str, label: str = "problem_name") -> None:
    """Raise ValueError if *name* is not a valid Rocq identifier."""
    if not _ROCQ_IDENT_RE.fullmatch(name):
        raise ValueError(f"{label} must be a valid Rocq identifier. Got: {name!r}")


def is_rocq_qualified_name(name: str) -> bool:
    """Return True if *name* is a valid Rocq qualified identifier.

    Accepts either a bare identifier (``add_comm``) or a dotted
    qualified name (``Nat.add_comm``, ``Coq.Init.Logic.eq``).  Used
    by tools that take a theorem reference as input.
    """
    return bool(_ROCQ_QUALIFIED_NAME_RE.fullmatch(name))


# Block to reset printing flags after Module M, ensuring Print Assumptions
# output matches our parser's expected format.  Fully qualified names: an
# axiom of an imported user library must not print as its bare name.  The
# flag exists from Rocq 9.2; before, it is ignored with a warning and names
# print shortest (see ``_is_standard_axiom``).
_PRINT_RESET_BLOCK = (
    "Set Printing Fully Qualified.\n"
    "Unset Printing All.\n"
    "Unset Printing Universes.\n"
    "Set Printing Width 120.\n"
    "Set Printing Depth 1000000.\n"
)


# ---------------------------------------------------------------------------
# Definition categories and problem structure
# ---------------------------------------------------------------------------


class DefCategory(Enum):
    """Classification of Rocq vernacular commands for template placement."""

    SHARED_DEF = auto()  # Inductive, Record, Definition, Fixpoint, etc.
    THEOREM = auto()  # Theorem, Lemma, Proposition, etc.
    NOTATION = auto()  # Notation, Infix
    OTHER = auto()  # Section, Variable, etc.


@dataclass
class DefinitionInfo:
    """A single extracted definition from the problem statement."""

    name: str | None
    detail: str  # Rocq keyword from toc: "Inductive", "Definition", etc.
    category: DefCategory
    source_text: str
    start_line: int  # 0-based
    end_line: int  # 0-based


@dataclass
class ProblemStructure:
    """Parsed structure of a Rocq problem statement."""

    preamble_source: str  # Imports/Open Scope before definitions
    definitions: list[DefinitionInfo]  # Shared defs (Inductive, Record, etc.)
    theorem_source: str  # The theorem statement
    theorem_name: str | None
    has_shared_defs: bool  # True if any Inductive/Record/Def present
    full_source: str  # Original complete source


# Detail strings from the toc (pyrocq-server's vocabulary, kept by pyrocq) that should be shared outside Module M
_SHARED_DEF_DETAILS: set[str] = {
    "Inductive",
    "CoInductive",
    "Variant",
    "Record",
    "Structure",
    "Class",
    "Definition",
    "Fixpoint",
    "CoFixpoint",
    "Function",
    "Canonical",
    "Coercion",
    "Instance",
}

_THEOREM_DETAILS: set[str] = {
    "Theorem",
    "Lemma",
    "Proposition",
    "Corollary",
    "Example",
    "Fact",
    "Remark",
}

_NOTATION_DETAILS: set[str] = {
    "Notation",
    "Infix",
}


def classify_toc_detail(detail: str) -> DefCategory:
    """Classify a toc detail string into a DefCategory."""
    if detail in _SHARED_DEF_DETAILS:
        return DefCategory.SHARED_DEF
    if detail in _THEOREM_DETAILS:
        return DefCategory.THEOREM
    if detail in _NOTATION_DETAILS:
        return DefCategory.NOTATION
    return DefCategory.OTHER


# Regex alternation of definition keywords (longest first for correct matching)
_DEF_KEYWORDS_RE_STR = "|".join(
    re.escape(k) for k in sorted(_SHARED_DEF_DETAILS, key=len, reverse=True)
)


def _iter_rocq_chars(text: str):
    """Shared per-character Rocq lexer driving :func:`_rocq_scan` and
    :func:`_neutralize_for_regex`.

    Yields ``(index, char, in_comment, in_string, consume)`` tuples
    tracking ``(* ... *)`` comment nesting (arbitrary depth) and
    ``"..."`` string literals (with ``""`` escape).  String literals
    inside comments are tracked so ``*)`` within a quoted string within
    a comment does NOT close the comment, matching Rocq's lexer.

    ``consume`` is ``2`` when the event represents a two-character
    token (``(*``, ``*)``, or a ``""`` string escape) and the second
    character is at ``index + 1``; otherwise ``1``.  Callers that need
    per-character output (e.g. position-preserving neutralization) use
    ``consume`` to fan a single yield out to both positions; callers
    that want one event per logical token (e.g. sentence-boundary
    detection) can ignore it.
    """
    depth = 0
    in_str = False
    i = 0
    length = len(text)
    while i < length:
        ch = text[i]
        if in_str:
            if ch == '"':
                if i + 1 < length and text[i + 1] == '"':
                    yield i, ch, depth > 0, True, 2
                    i += 2
                    continue
                in_str = False
            yield i, ch, depth > 0, True, 1
        elif depth > 0:
            if ch == '"':
                in_str = True
                yield i, ch, True, True, 1
            elif ch == "*" and i + 1 < length and text[i + 1] == ")":
                depth -= 1
                yield i, ch, True, False, 2
                i += 2
                continue
            elif ch == "(" and i + 1 < length and text[i + 1] == "*":
                depth += 1
                yield i, ch, True, False, 2
                i += 2
                continue
            else:
                yield i, ch, True, False, 1
        else:
            if ch == '"':
                in_str = True
                yield i, ch, False, True, 1
            elif ch == "(" and i + 1 < length and text[i + 1] == "*":
                depth += 1
                yield i, ch, True, False, 2
                i += 2
                continue
            else:
                yield i, ch, False, False, 1
        i += 1


def _neutralize_for_regex(text: str) -> str:
    """Replace comment and string interiors with spaces, preserving text length.

    Comment delimiters ``(* ... *)`` and their contents become spaces.
    String interiors (between ``"..."``) become spaces but the quote
    delimiters are preserved outside comments.  This lets regex patterns
    match on the neutralized text with spans that map 1:1 back to the
    original.
    """
    result = list(text)
    for idx, ch, in_comment, in_str, consume in _iter_rocq_chars(text):
        if in_comment:
            result[idx] = " "
            if consume == 2:
                result[idx + 1] = " "
        elif in_str:
            if consume == 2:
                # "" escape inside a string — blank both characters
                result[idx] = " "
                result[idx + 1] = " "
            elif ch != '"':
                # String interior — blank; the lone " delimiter is preserved
                result[idx] = " "
    return "".join(result)


def _strip_shared_defs(proof: str, shared_names: set[str]) -> str:
    """Remove definition blocks from proof whose names match shared_names.

    For each name in shared_names, finds and removes the Rocq vernacular
    sentence that defines it (from the keyword to the sentence-terminating
    period).  This prevents type shadowing when the same definitions are
    placed outside Module M in the shared-defs template.

    The sentence terminator is a period followed by whitespace or end of
    string, matching Rocq's lexical convention.  Dots inside qualified
    names (e.g., ``Nat.add``) are not followed by whitespace and are
    correctly skipped.

    Comments and strings are neutralized (replaced with spaces) before
    regex matching so that definition keywords and dots inside them
    do not confuse the sentence boundary detection.  Match spans are
    mapped back to the original text, preserving comments in the output.
    """
    if not shared_names:
        return proof
    # Neutralize comments and strings for safe regex matching.
    # The neutralized text has the same length as the original,
    # so match spans map directly back.
    neutralized = _neutralize_for_regex(proof)
    # Collect all spans to remove (from ALL names).
    spans: list[tuple[int, int]] = []
    for name in sorted(shared_names):  # sorted for determinism
        if not name:
            continue
        # Match: optional leading whitespace + definition keyword + name
        # + everything up to the sentence-terminating period (. followed
        # by whitespace or end of string).  MULTILINE so ^ matches line
        # starts; DOTALL so .* crosses newlines.
        pattern = (
            rf"(?ms)^[ \t]*(?:{_DEF_KEYWORDS_RE_STR})\s+{re.escape(name)}\b"
            rf".*?\.(?=\s|$)[ \t]*\n?"
        )
        # Find ALL occurrences (not just first). Using only the first match
        # would allow an adversary to hide a decoy definition to protect
        # their real redefinition from stripping.
        for m in re.finditer(pattern, neutralized):
            spans.append((m.start(), m.end()))
    # Merge overlapping/contained spans to avoid corruption when a
    # definition body textually contains another definition pattern.
    spans.sort()
    merged: list[tuple[int, int]] = []
    for start, end in spans:
        if merged and start <= merged[-1][1]:
            # Overlapping or contained — extend the previous span.
            merged[-1] = (merged[-1][0], max(merged[-1][1], end))
        else:
            merged.append((start, end))
    # Apply in reverse order so removals don't shift earlier offsets.
    result = proof
    for start, end in reversed(merged):
        result = result[:start] + result[end:]
    return result


# ---------------------------------------------------------------------------
# Forbidden command check
# ---------------------------------------------------------------------------

_FORBIDDEN_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    (
        re.compile(r"\bRedirect\b"),
        "Forbidden command 'Redirect' (writes Rocq output to arbitrary files)",
    ),
    (
        re.compile(r'\bExtraction\s+"'),
        "Forbidden command 'Extraction \"...\"' (extracts code to files)",
    ),
    (
        re.compile(r"\bDrop\b"),
        "Forbidden command 'Drop' (escapes to OCaml toplevel)",
    ),
    (
        re.compile(r"\bSeparate\s+Extraction\b"),
        "Forbidden command 'Separate Extraction' (writes .ml/.mli files)",
    ),
    (
        re.compile(r"\bRecursive\s+Extraction\b"),
        "Forbidden command 'Recursive Extraction' (writes .ml files)",
    ),
    (
        re.compile(r"\bCd\b"),
        "Forbidden command 'Cd' (changes working directory)",
    ),
    (
        re.compile(r"\bLoad\b"),
        "Forbidden command 'Load' (loads and executes external .v files)",
    ),
    (
        re.compile(r"\bExtraction\s+Library\b"),
        "Forbidden command 'Extraction Library' (writes .ml files)",
    ),
    (
        re.compile(r"\bDeclare\s+ML\s+Module\b"),
        "Forbidden command 'Declare ML Module' (loads arbitrary OCaml plugins)",
    ),
    (
        re.compile(r"\bUnset\s+Guard\s+Checking\b"),
        "Forbidden command 'Unset Guard Checking' (disables termination checker)",
    ),
    (
        re.compile(r"\bUnset\s+Positivity\s+Checking\b"),
        "Forbidden command 'Unset Positivity Checking' (disables positivity checker)",
    ),
    (
        re.compile(r"\bUnset\s+Universe\s+Checking\b"),
        "Forbidden command 'Unset Universe Checking' (disables universe checker)",
    ),
    (
        re.compile(r"\bbypass_check\b"),
        "Forbidden attribute 'bypass_check' (bypasses kernel safety checks)",
    ),
    (
        re.compile(r"\bEnd\s+M\b\s*\."),
        "Forbidden command 'End M.' (attempt to escape Module M sandbox)",
    ),
    (
        re.compile(r"\bReset\b"),
        "Forbidden command 'Reset' (resets global environment)",
    ),
    (
        re.compile(r"\bBack\b"),
        "Forbidden command 'Back' (undoes vernacular commands)",
    ),
    (
        re.compile(r"\bUndo\b"),
        "Forbidden command 'Undo' (undoes proof steps)",
    ),
    (
        re.compile(r"\bAdd\s+(Rec\s+)?LoadPath\b"),
        "Forbidden command 'Add LoadPath' (loads .vo from arbitrary directories)",
    ),
    (
        re.compile(r"\bAdd\s+ML\s+Path\b"),
        "Forbidden command 'Add ML Path' (extends OCaml plugin search path)",
    ),
    (
        re.compile(r'\bPrint\s+(?:Sorted\s+)?Universes\s+"'),
        "Forbidden: 'Print [Sorted] Universes \"...\"' writes files",
    ),
    (
        re.compile(r"\bExtraction\s+TestCompile\b"),
        "Forbidden: 'Extraction TestCompile' invokes external compiler",
    ),
    (
        re.compile(r"\bExtraction\s+Output\s+Directory\b"),
        "Forbidden: 'Extraction Output Directory' directs extraction writes to arbitrary paths",
    ),
]


def _rocq_scan(text: str):
    """Yield ``(index, char, in_comment, in_string)`` for each character.

    Single-pass scanner that tracks ``(* ... *)`` comment nesting (arbitrary
    depth) and ``"..."`` string literals (with ``""`` escape).  Rocq's lexer
    tracks string literals inside comments (so ``*)`` inside a quoted string
    within a comment does NOT close the comment), and this scanner matches
    that behavior.

    Two-character tokens (``(*``, ``*)``, ``""``) are yielded as one event at
    the position of their first character; the second character is skipped.

    Thin wrapper over :func:`_iter_rocq_chars` — the underlying lexer state
    machine is shared with :func:`_neutralize_for_regex`.
    """
    for idx, ch, in_comment, in_str, _consume in _iter_rocq_chars(text):
        yield idx, ch, in_comment, in_str


def _check_forbidden_commands(source: str) -> str | None:
    """Check for dangerous Rocq commands in the source text.

    Uses :func:`_neutralize_for_regex` to blank comment and string
    interiors in a single pass, avoiding desync issues that can occur
    with separate strip-comments / strip-strings passes (e.g. ``""``
    escape sequences shifting quote boundaries between passes).

    Returns an error message string if a forbidden command is found,
    or None if the source is clean.
    """
    stripped = _neutralize_for_regex(source)
    for pattern, message in _FORBIDDEN_PATTERNS:
        if re.search(pattern, stripped):
            return message
    return None


# ---------------------------------------------------------------------------
# Module M. template
# ---------------------------------------------------------------------------

# Note: we use f-string construction (not str.format) to avoid any issues
# with Rocq braces { } in proof text.


def build_verification_source(
    proof: str,
    problem_name: str,
    problem_statement: str,
) -> str:
    """Build the Module M. verification source.

    The template:
    1. Wraps the entire proof (including imports) in Module M. ... End M.
    2. Places the cleaned problem statement (with its own imports) outside
    3. Applies M.theorem_name to prove the original statement
    4. Runs Print Assumptions to check for axioms/admits

    Imports (Require/From) work inside modules in Rocq, so there is no need
    to split the preamble from the body.  This follows the same approach as
    the proof_checker reference implementation.
    """
    forbidden = _check_forbidden_commands(proof)
    if forbidden:
        raise ValueError(forbidden)

    forbidden = _check_forbidden_commands(problem_statement)
    if forbidden:
        raise ValueError(forbidden)

    _validate_rocq_identifier(problem_name)

    clean_statement = _clean_problem_statement(problem_statement)

    return (
        f"Module M.\n"
        f"{proof}\n"
        f"End M.\n\n"
        f"{_PRINT_RESET_BLOCK}\n"
        f"{clean_statement}\n"
        f"Proof.\n"
        f"exact M.{problem_name} || apply M.{problem_name} || eapply M.{problem_name}.\n"
        f"all: first [ eassumption | assumption | reflexivity | congruence | auto | easy | simpl; auto ].\n"
        f"Qed.\n\n"
        f"Print Assumptions {problem_name}.\n"
    )


def _clean_problem_statement(problem_statement: str) -> str:
    """Strip trailing Admitted./Abort./admit./give_up. from the problem statement.

    Only strips at end of text (not in the middle). Handles optional
    whitespace before the dot.
    """
    result = re.sub(
        r"\s*(Admitted|Abort|admit|give_up)\s*\.\s*$",
        "",
        problem_statement,
    )
    result = re.sub(r"\s*Proof\s*(?:(?:using|with)\b.*)?\.\s*$", "", result)
    return result.strip()


# ---------------------------------------------------------------------------
# Shared-definitions verification template
# ---------------------------------------------------------------------------


def build_shared_defs_verification_source(
    proof: str,
    problem_name: str,
    structure: ProblemStructure,
) -> str:
    """Build verification source with shared definitions outside Module M.

    When the problem statement contains type definitions (Inductive, Record,
    Definition, etc.), placing them inside Module M causes type incompatibility
    across the module boundary.  This template places shared definitions
    *outside* Module M so the proof's types unify with the theorem's types.

    Template layout::

        <preamble: Require/Import/Open Scope>
        <shared definitions: Inductive, Record, Definition, etc.>
        Module M.
        <proof>
        End M.
        <theorem re-statement>
        Proof.
        exact M.<name> || apply M.<name> || eapply M.<name>.
        all: first [ assumption | reflexivity | congruence | auto | easy | simpl; auto ].
        Qed.
        Print Assumptions <name>.
    """
    forbidden = _check_forbidden_commands(proof)
    if forbidden:
        raise ValueError(forbidden)

    forbidden = _check_forbidden_commands(structure.full_source)
    if forbidden:
        raise ValueError(forbidden)

    _validate_rocq_identifier(problem_name)

    clean_theorem = _clean_problem_statement(structure.theorem_source)

    # Collect shared definition source texts
    shared_defs_text = "\n".join(defn.source_text for defn in structure.definitions)

    # Collect names of shared definitions to strip from the proof.
    # Only SHARED_DEF items (Inductive, Record, Definition, etc.) cause
    # nominal type shadowing; Notations and OTHER are harmless if duplicated.
    shared_names = {
        defn.name
        for defn in structure.definitions
        if defn.name and defn.category == DefCategory.SHARED_DEF
    }

    # Strip the duplicate definitions from the proof so they don't
    # shadow the shared definitions placed outside Module M.
    stripped_proof = _strip_shared_defs(proof, shared_names)

    parts: list[str] = []

    # 1. Preamble (Require/Import/Open Scope)
    if structure.preamble_source.strip():
        parts.append(structure.preamble_source.strip())
        parts.append("")

    # 2. Shared definitions (Inductive, Record, Definition, etc.)
    if shared_defs_text.strip():
        parts.append(shared_defs_text.strip())
        parts.append("")

    # 3. Module M with the proof (definitions stripped)
    parts.append("Module M.")
    parts.append(stripped_proof)
    parts.append("End M.")
    parts.append("")

    parts.extend(_PRINT_RESET_BLOCK.splitlines())
    parts.append("")

    # 4. Theorem re-statement and apply
    parts.append(clean_theorem)
    parts.append("Proof.")
    parts.append(
        f"exact M.{problem_name} || apply M.{problem_name} || eapply M.{problem_name}."
    )
    parts.append(
        "all: first [ eassumption | assumption | reflexivity | congruence | auto | easy | simpl; auto ]."
    )
    parts.append("Qed.")
    parts.append("")

    # 5. Print Assumptions
    parts.append(f"Print Assumptions {problem_name}.")
    parts.append("")

    return "\n".join(parts)


# ---------------------------------------------------------------------------
# Axiom whitelist
# ---------------------------------------------------------------------------

# Whitelist of the standard axioms by last name component (see
# ``_is_standard_axiom``).

_KNOWN_SAFE_AXIOMS: set[str] = {
    # --- Classical logic ---
    "classic",  # forall P : Prop, P \/ ~ P
    # --- Extensionality ---
    "functional_extensionality_dep",  # (forall x, f x = g x) -> f = g
    "propositional_extensionality",  # (P <-> Q) -> P = Q
    "proof_irrelevance",  # forall (p1 p2 : P), p1 = p2
    "JMeq_eq",  # JMeq x y -> x = y
    "eq_rect_eq",  # UIP / Streicher's K
    # --- Choice and descriptions ---
    "constructive_indefinite_description",  # sig form of indefinite choice
    "constructive_definite_description",  # sig form of definite description
    "dependent_unique_choice",
    "unique_choice",
    "relational_choice",
    "epsilon",  # Hilbert epsilon
    "epsilon_spec",
    # --- Reals axiomatization (Coq.Reals.Raxioms) ---
    "R",
    "R0",
    "R1",
    "Rplus",
    "Rmult",
    "Ropp",
    "Rinv",
    "Rlt",
    "up",
    "R1_neq_R0",
    "Rplus_comm",
    "Rplus_assoc",
    "Rplus_opp_r",
    "Rplus_0_l",
    "Rmult_comm",
    "Rmult_assoc",
    "Rmult_1_l",
    "Rmult_plus_distr_l",
    "Rinv_l",
    "Rlt_asym",
    "Rlt_trans",
    "Rplus_lt_compat_l",
    "Rmult_lt_compat_l",
    "archimed",
    "completeness",
    "total_order_T",
    # --- Dedekind reals (ClassicalDedekindReals) ---
    "sig_forall_dec",
    "sig_not_dec",  # forall P : Prop, {~ ~ P} + {~ P}
    # --- Sets (Ensembles) ---
    "Extensionality_Ensembles",  # forall U (A B : Ensemble U), Same_set U A B -> A = B
    # --- Primitive 63-bit integers (PrimInt63 / Uint63Axioms) ---
    "int",  # Set (primitive type)
    "add",  # int -> int -> int
    "sub",  # int -> int -> int
    "mul",  # int -> int -> int
    "div",  # int -> int -> int
    "mod",  # int -> int -> int
    "eqb",  # int -> int -> bool (also float -> float -> bool)
    "ltb",  # int -> int -> bool (also float -> float -> bool)
    "leb",  # int -> int -> bool (also float -> float -> bool)
    "land",  # int -> int -> int
    "lor",  # int -> int -> int
    "lxor",  # int -> int -> int
    "lsl",  # int -> int -> int
    "lsr",  # int -> int -> int
    "asr",  # int -> int -> int
    "head0",  # int -> int
    "tail0",  # int -> int
    "compare",  # int -> int -> comparison (also string -> string -> comparison)
    "add_spec",  # forall x y, φ(x+y) = ((φx + φy) mod wB)%Z
    "sub_spec",  # forall x y, φ(x-y) = ((φx - φy) mod wB)%Z
    "mul_spec",  # forall x y, φ(x*y) = ((φx * φy) mod wB)%Z
    "div_spec",  # forall x y, φ(x/y) = (φx / φy)%Z
    "mod_spec",  # forall x y, φ(x mod y) = (φx mod φy)%Z
    "eqb_correct",  # forall i j, (i =? j) = true -> i = j
    "eqb_refl",  # forall x, (x =? x) = true
    "of_to_Z",  # forall x, of_Z (φ x) = x
    # --- Primitive floats (PrimFloat) ---
    "float",  # Set (primitive type)
    "sqrt",  # float -> float
    "abs",  # float -> float
    "classify",  # float -> float_class
    "normfr_mantissa",  # float -> int
    "frshiftexp",  # float -> float * int
    "ldshiftexp",  # float -> int -> float
    "next_up",  # float -> float
    "next_down",  # float -> float
    "opp",  # float -> float
    # --- Primitive arrays (PrimArray) ---
    "array",  # Type -> Type
    "get",  # forall A, array A -> int -> A
    "set",  # forall A, array A -> int -> A -> array A
    "make",  # forall A, int -> A -> array A
    "length",  # forall A, array A -> int (also string -> int)
    "copy",  # forall A, array A -> array A
    # --- Primitive strings (PrimString) ---
    "string",  # Set (primitive type)
    "cat",  # string -> string -> string
    # --- mathcomp.classical-specific short names ---
    # mathcomp re-exports most standard axioms (functional_extensionality_dep,
    # propositional_extensionality, etc.) under their stdlib short names,
    # which are already covered above.  These three are mathcomp-specific.
    "EM",  # excluded middle (boolp)
    "pselect",  # forall P, {P} + {~P}                       (boolp)
    "cid",  # constructive indefinite description           (boolp)
}

# Fully qualified prefixes of the libraries whose axioms are trusted.
_TRUSTED_PREFIXES: tuple[str, ...] = (
    "Coq.",
    "Rocq.",
    "Stdlib.",
    "Corelib.",
    # mathcomp.classical re-exports the stdlib axioms and adds EM, pselect, cid.
    "mathcomp.classical.boolp.",
    "mathcomp.classical.classical_sets.",
)


# Rocq < 9.2 prints the shortest name: bare (``classic``) or under its
# module (``ClassicalDedekindReals.sig_forall_dec``).  The standard modules
# whose axioms print that way.
_SHORT_NAME_MODULE_PREFIXES: tuple[str, ...] = (
    "ClassicalDedekindReals.",  # Dedekind reals axioms
    "FunctionalExtensionality.",  # functional extensionality
    "Eqdep.Eq_rect_eq.",  # eq_rect_eq / UIP (via JMeq)
    "Eq_rect_eq.",  # eq_rect_eq / UIP (via Eqdep directly)
    "Classical_Prop.",  # classic, proof_irrelevance
    "ClassicalEpsilon.",  # constructive_indefinite_description, epsilon
    "ClassicalUniqueChoice.",  # dependent_unique_choice, unique_choice
    "ClassicalDescription.",  # constructive_definite_description
    "RelationalChoice.",  # relational_choice
    "PropExtensionality.",  # propositional_extensionality
    "Raxioms.",  # R, Rplus, Rmult, etc.
    "Ensembles.",  # Extensionality_Ensembles
    "PrimInt63.",  # int, add, sub, mul, div, mod, eqb, ltb, leb, ...
    "Uint63Axioms.",  # add_spec, sub_spec, ..., eqb_correct, eqb_refl, of_to_Z
    "PrimFloat.",  # float, add, sub, mul, div, sqrt, eqb, ltb, leb, ...
    "PrimArray.",  # array, get, set, make, length, copy
    "PrimString.",  # string, cat, length, compare
    "FloatOps.",  # float operation specs
    "FloatAxioms.",  # float axiom specs
)


def _is_standard_axiom(name: str, fully_qualified: bool = True) -> bool:
    """Whether *name*, as ``Print Assumptions`` printed it, is a standard axiom.

    *fully_qualified* (Rocq 9.2+, and pyrocq's kernel names): exact, a
    trusted library prefix and a whitelisted last component.  An unqualified
    or user-qualified name (``add``, ``M.classic``, ``boolp.EM``) is never
    trusted: a user's ``Axiom add : False.`` must not pass as the
    primitive-integer ``add``.

    Otherwise (Rocq < 9.2, shortest names): a whitelisted last component,
    bare or under a trusted prefix or a standard module.  Short names are
    ambiguous, so a library's own axiom named like a standard one passes.
    """
    if name.rsplit(".", 1)[-1] not in _KNOWN_SAFE_AXIOMS:
        return False
    if fully_qualified:
        return name.startswith(_TRUSTED_PREFIXES)
    return "." not in name or name.startswith(
        _TRUSTED_PREFIXES + _SHORT_NAME_MODULE_PREFIXES
    )


def classify_assumptions(assumptions: list[Any]) -> dict[str, list[str]]:
    """Split ``pyrocq.assumptions`` entries into trust classes (``name : type``).

    ``admitted``: an Admitted lemma or a Conjecture; ``classical_axioms``:
    an axiom or parameter that is a standard axiom; ``untrusted``: everything
    else (user axioms, section variables, unsafe flags such as ``guard``).
    """
    out: dict[str, list[str]] = {
        "admitted": [],
        "classical_axioms": [],
        "untrusted": [],
    }
    for a in assumptions:
        entry = f"{a.name} : {a.ty}" if a.ty else a.name
        if a.kind == "admitted":
            out["admitted"].append(entry)
        elif a.kind in ("axiom", "parameter") and _is_standard_axiom(a.name):
            out["classical_axioms"].append(entry)
        else:
            out["untrusted"].append(entry)
    return out


# ---------------------------------------------------------------------------
# Print Assumptions parser
# ---------------------------------------------------------------------------


def parse_and_classify_assumptions(
    stdout: str, fully_qualified: bool = True
) -> dict[str, list[str]]:
    """Parse ``Print Assumptions`` output into ``name : type`` strings, split
    into ``classical_axioms`` (standard axioms, see ``_is_standard_axiom``;
    *fully_qualified*: the names are, see ``_PRINT_RESET_BLOCK``) and
    ``user_axioms`` (everything else, Admitted lemmas included).

    Trusted closed proof: ``not user_axioms``.
    """
    classical_axioms: list[str] = []
    user_axioms: list[str] = []
    for name, ty in _parse_assumptions_raw(stdout):
        entry = f"{name} : {ty}" if ty else name
        standard = _is_standard_axiom(name, fully_qualified)
        (classical_axioms if standard else user_axioms).append(entry)
    return {"classical_axioms": classical_axioms, "user_axioms": user_axioms}


def _parse_assumptions_raw(stdout: str) -> list[tuple[str, str]]:
    """Parse Print Assumptions output into (name, type) pairs.

    Handles multi-line type signatures by joining continuation lines.

    Format variants (all produced by Print Assumptions):
        Axioms:
        classic : forall P : Prop, P \\/ ~ P
        Coq.Reals.Raxioms.completeness
          : forall E : R -> Prop, ...
        ClassicalDedekindReals.sig_forall_dec :
          forall P : nat -> Prop, ...

    Or:
        Closed under the global context

    IMPORTANT: parses from the LAST ``Print Assumptions`` output block
    in stdout.  This prevents a proof inside Module M from injecting
    ``Print Assumptions clean_lemma.`` whose output (``Closed under the
    global context``) would otherwise shadow the template's real output.
    The template's ``Print Assumptions`` is always the last one because
    it appears after ``End M.``
    """
    lines = stdout.split("\n")

    # --- Find the LAST Print Assumptions output marker ---
    # Markers are "Closed under the global context" or "Axioms:".
    # We parse from the last marker to ignore any injected output from
    # commands inside Module M.
    last_marker_idx = None
    for i, line in enumerate(lines):
        s = line.strip()
        if s == "Closed under the global context":
            last_marker_idx = i
        elif s == "Axioms:" or s.startswith("Axioms:"):
            last_marker_idx = i

    if last_marker_idx is not None:
        # Check if the last marker is "Closed under the global context"
        if lines[last_marker_idx].strip() == "Closed under the global context":
            return []
        # Otherwise it's "Axioms:" — parse from there
        lines = lines[last_marker_idx:]

    assumptions: list[tuple[str, str]] = []
    current_name: str | None = None
    current_type_parts: list[str] = []

    # Invariant: every entry pushed onto ``assumptions`` has a ``name`` that
    # starts with a dotted-alphanumeric Coq identifier — no whitespace, no
    # bare-line continuation absorbed as a fresh name.  Every branch below
    # that constructs a new ``current_name`` honours this; future branches
    # added here must preserve it.

    for line in lines:
        stripped = line.strip()
        if stripped == "Closed under the global context":
            return []
        if not stripped or stripped == "Axioms:" or stripped.startswith("Axioms:"):
            continue

        # New assumption: starts with an identifier (non-whitespace at col 0, or
        # stripped line containing ' : ')
        if " : " in stripped and not line.startswith((" ", "\t")):
            name_part, _, type_part = stripped.partition(" : ")
            name_part = name_part.strip()
            # Defense-in-depth: real Coq identifiers are dotted-path
            # alphanumerics with no whitespace.  Lines like
            # ``Fetching opaque proofs from disk : foo.vo`` otherwise match
            # this branch and pollute the assumptions list (the cosmetic
            # regex strip in ``interactive.run_assumptions`` is the first
            # line of defense; this guard catches anything that slips past).
            if not name_part or any(c.isspace() for c in name_part):
                continue
            # Flush previous
            if current_name is not None:
                assumptions.append((current_name, " ".join(current_type_parts)))
            current_name = name_part
            current_type_parts = [type_part.strip()] if type_part.strip() else []
        elif stripped.endswith(" :") and not line.startswith((" ", "\t")):
            # Name with colon at end of line, type on next line(s)
            # e.g., "ClassicalDedekindReals.sig_forall_dec :"
            name_part = stripped[:-2].strip()
            if not name_part or any(c.isspace() for c in name_part):
                continue
            if current_name is not None:
                assumptions.append((current_name, " ".join(current_type_parts)))
            current_name = name_part
            current_type_parts = []
        elif stripped.startswith(": ") and current_name is not None:
            # Continuation: type starts on next line after name
            current_type_parts.append(stripped[2:].strip())
        elif line.startswith((" ", "\t")) and current_name is not None:
            # Indented continuation of type
            current_type_parts.append(stripped)
        elif (
            " : " not in stripped
            and current_name is None
            and not line.startswith((" ", "\t"))
        ):
            # Name on its own line (no ' : ' yet).  Indented lines are NOT
            # valid here — they are hanging continuations from a name we
            # rejected above (e.g. a ``Fetching opaque proofs from disk :``
            # loader notice followed by an indented module path).
            current_name = stripped
            current_type_parts = []
        else:
            # Unknown format -- try to parse as name : type.  Same
            # whitespace-in-name guard as the primary branch — keep the
            # parser invariant symmetric across all entry points.
            if " : " in stripped:
                name_part, _, type_part = stripped.partition(" : ")
                name_part = name_part.strip()
                if not name_part or any(c.isspace() for c in name_part):
                    continue
                if current_name is not None:
                    assumptions.append((current_name, " ".join(current_type_parts)))
                current_name = name_part
                current_type_parts = [type_part.strip()]

    # Flush last
    if current_name is not None:
        assumptions.append((current_name, " ".join(current_type_parts)))

    return assumptions


# ---------------------------------------------------------------------------
# Phase 3: Direct verification helpers
# ---------------------------------------------------------------------------


def build_direct_verification_source(proof: str, problem_name: str) -> str:
    """Build source for Phase 3: proof + Check + Print Assumptions.

    Appends ``Check @<name>.`` (with ``Set Printing All``) and
    ``Print Assumptions <name>.`` to the proof.  The caller compiles
    this source and parses both outputs from stdout.

    Raises ValueError if the proof contains forbidden commands,
    incomplete proof markers (Admitted/admit/give_up), or if
    the problem_name is invalid.
    """
    forbidden = _check_forbidden_commands(proof)
    if forbidden:
        raise ValueError(forbidden)

    _validate_rocq_identifier(problem_name)

    # A complete proof should never contain Admitted, admit, or give_up.
    neutralized = _neutralize_for_regex(proof)
    if re.search(r"\bAdmitted\b", neutralized):
        raise ValueError(
            "Proof contains 'Admitted' which is not allowed in direct verification. "
            "Provide a complete proof without Admitted."
        )
    if re.search(r"\badmit\b", neutralized):
        raise ValueError(
            "Proof contains 'admit' tactic which is not allowed in direct "
            "verification. Provide a complete proof without admit."
        )
    if re.search(r"\bgive_up\b", neutralized):
        raise ValueError(
            "Proof contains 'give_up' tactic which is not allowed in direct "
            "verification. Provide a complete proof without give_up."
        )

    # Block axiom-introducing commands.  In Phase 1/2 these are harmless
    # (Module M wrapping makes them visible to Print Assumptions); in
    # Phase 3 (direct compilation) they are refused up front.
    #
    # Note: Variable/Hypothesis are NOT blocked — they are section-local
    # and become parameters after ``End Section``.  They don't persist as
    # global axioms and are safe in Phase 3.
    for kw in ("Axiom", "Parameter", "Conjecture"):
        if re.search(rf"\b{kw}\b", neutralized):
            raise ValueError(
                f"Proof contains '{kw}' which is not allowed in direct verification. "
                f"A complete proof must not introduce axioms or unproven assumptions."
            )

    return (
        f"{proof}\n\n"
        f"Set Printing Width 120.\n"
        f"Set Printing Depth 1000000.\n"
        f"Unset Printing Universes.\n"
        f"Set Printing All.\n"
        f"Check @{problem_name}.\n\n"
        f"{_PRINT_RESET_BLOCK}"
        f"Print Assumptions {problem_name}.\n"
    )


def build_direct_type_check_source(problem_statement: str, problem_name: str) -> str:
    """Build source for Phase 3 type extraction from the problem statement.

    Compiles the problem statement as-is (it should already contain
    ``Admitted.`` or similar) and appends ``Check @<name>.`` with
    ``Set Printing All`` to extract the expected type signature.

    Raises ValueError if the problem statement contains forbidden commands
    or if the problem_name is invalid.
    """
    forbidden = _check_forbidden_commands(problem_statement)
    if forbidden:
        raise ValueError(forbidden)

    _validate_rocq_identifier(problem_name)

    return (
        f"{problem_statement}\n\n"
        # Reset printing flags to prevent truncation from problem statement settings.
        f"Set Printing Width 120.\n"
        f"Set Printing Depth 1000000.\n"
        f"Unset Printing Universes.\n"
        f"Set Printing All.\n"
        f"Check @{problem_name}.\n"
    )


def parse_check_type(stdout: str, name: str) -> str | None:
    """Extract type string from ``Check @<name>.`` output.

    Rocq outputs::

        @name
             : <type>

    or for short types::

        @name : <type>

    IMPORTANT: parses from the LAST matching ``@name`` occurrence in stdout.
    This prevents a proof from injecting its own ``Check @name.`` whose output
    would otherwise shadow the template's real output.  The template's
    ``Check`` is always the last one because it appears after the proof.

    Returns the raw type string (whitespace-normalized), or None if
    the Check output cannot be found/parsed.
    """
    lines = stdout.split("\n")
    # Find the LAST line containing the name from Check output.
    # Use exact matching: "@name" followed by whitespace, colon, or end of line.
    # This prevents prefix collisions (e.g., "@foobar" matching "@foo").
    at_name = f"@{name}"
    start_idx = None
    for i, line in enumerate(lines):
        stripped = line.strip()
        if (
            stripped == at_name
            or stripped.startswith(f"{at_name} ")
            or stripped.startswith(f"{at_name}\t")
        ):
            start_idx = i
        elif stripped == name:
            start_idx = i

    if start_idx is None:
        return None

    # Check if type is on the same line: "@name : type"
    first_line = lines[start_idx].strip()
    if " : " in first_line:
        _, _, type_part = first_line.partition(" : ")
        type_parts = [type_part.strip()]
    else:
        type_parts = []

    # Collect continuation lines (indented or starting with ":")
    for j in range(start_idx + 1, len(lines)):
        line = lines[j]
        stripped = line.strip()
        if not stripped:
            break
        if line.startswith((" ", "\t")):
            # Indented continuation
            if stripped.startswith(": "):
                type_parts.append(stripped[2:].strip())
            else:
                type_parts.append(stripped)
        else:
            break

    if not type_parts:
        return None

    return " ".join(type_parts)


def normalize_type_for_comparison(type_str: str) -> str:
    """Normalize a type string for comparison.

    - Collapses all whitespace (spaces, tabs, newlines) to single spaces
    - Strips universe annotations ``@{...}``
    - Strips leading/trailing whitespace
    """
    # Strip universe annotations @{...}
    result = re.sub(r"@\{[^}]*\}", "", type_str)
    # Collapse whitespace
    result = re.sub(r"\s+", " ", result)
    return result.strip()
