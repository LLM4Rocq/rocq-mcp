"""Tests for the fields built from pyrocq-server's error data.

- TestDiagnosisHelpers: rocq_mcp.diagnosis on plain objects (no pyrocq)
- TestCommandErrors: error_span on
  rocq_check and rocq_step_multi (pyrocq)
- TestTiming: command_times_ms / time_ms (pyrocq)
- TestStart: state_after, checked, interrupted_at on rocq_start (pyrocq)
- TestStaleLibraries: stale_warning names rebuilt libraries (pyrocq, rocq)
- TestCompileFileCheckMode: rocq_compile_file(mode="check") (pyrocq)
- TestStartSkipsProofs: rocq_start skips Qed proofs above its target (pyrocq)
"""

from __future__ import annotations

import shutil
import subprocess
import time
from types import SimpleNamespace

import pytest

from rocq_mcp.diagnosis import error_span
from tests.conftest import PYROCQ_AVAILABLE
from tests.conftest import make_lifespan_state as _make_lifespan_state


def _range(l0, c0, l1, c1):
    pos = lambda l, c: SimpleNamespace(line=l, character=c)  # noqa: E731
    return SimpleNamespace(start=pos(l0, c0), end=pos(l1, c1))


class TestDiagnosisHelpers:
    def test_error_span(self):
        cmd = "rewrite (Nat.add_comm 1 nonexistent)."
        data = SimpleNamespace(range=_range(0, 24, 0, 35))
        assert error_span(cmd, data) == {
            "error_span": {"text": "nonexistent", "start": 24, "end": 35}
        }

    def test_error_span_multiline(self):
        cmd = "case: b;\n  apply: foo."
        data = SimpleNamespace(range=_range(1, 9, 1, 12))
        assert error_span(cmd, data)["error_span"]["text"] == "foo"

    def test_error_span_without_range(self):
        assert error_span("idtac.", SimpleNamespace(range=None)) == {}


pyrocq_only = pytest.mark.skipif(not PYROCQ_AVAILABLE, reason="pyrocq not available")

FACT = (
    "Fixpoint fact n := match n with 0 => 1 | S m => n * fact m end.\n"
    "Lemma big : fact 10 = 3628800.\n"
    "Proof.\n"
    "Admitted.\n"
)


@pytest.fixture
def lifespan_state():
    from collections import deque

    from rocq_mcp.server import _invalidate_pyrocq

    state = _make_lifespan_state()
    state["recent_errors"] = deque(maxlen=10)
    yield state
    _invalidate_pyrocq(state)


async def _start_fact(workspace, lifespan_state, name="fact.v"):
    from rocq_mcp.interactive import run_start

    (workspace / name).write_text(FACT)
    sr = await run_start(
        file=name,
        theorem="big",
        workspace=str(workspace),
        lifespan_state=lifespan_state,
    )
    assert sr["success"] is True, sr
    return sr["state_id"]


@pyrocq_only
class TestCommandErrors:
    @pytest.mark.asyncio
    async def test_check_error_span(self, workspace, lifespan_state):
        from rocq_mcp.interactive import run_check

        sid = await _start_fact(workspace, lifespan_state)
        r = await run_check(
            "rewrite (f_equal fact nonexistent).",
            lifespan_state,
            from_state=sid,
        )
        assert r["success"] is False
        assert r["error_span"]["text"] == "nonexistent"

    @pytest.mark.asyncio
    async def test_step_multi_fields(self, workspace, lifespan_state):
        from rocq_mcp.interactive import run_step_multi

        sid = await _start_fact(workspace, lifespan_state)
        r = await run_step_multi(
            ["apply nonexistent.", "change (fact 10 = fact 10 + 0)."],
            lifespan_state,
            from_state=sid,
            timeout=2,
        )
        missing, slow = r["results"]
        assert missing["error_span"]["text"] == "nonexistent"
        assert slow["reason"] == "timeout"


@pyrocq_only
class TestTiming:
    @pytest.mark.asyncio
    async def test_batch_reports_per_command_times(self, workspace, lifespan_state):
        from rocq_mcp.interactive import run_check

        sid = await _start_fact(workspace, lifespan_state)
        r = await run_check("idtac. idtac.", lifespan_state, from_state=sid)
        assert r["success"] is True
        assert len(r["command_times_ms"]) == 2
        assert all(isinstance(t, int) and t >= 0 for t in r["command_times_ms"])

    @pytest.mark.asyncio
    async def test_single_command_success_has_only_check_time(
        self, workspace, lifespan_state
    ):
        from rocq_mcp.interactive import run_check

        sid = await _start_fact(workspace, lifespan_state)
        r = await run_check("idtac.", lifespan_state, from_state=sid)
        assert r["success"] is True
        assert "check_time_ms" in r
        assert "command_times_ms" not in r

    @pytest.mark.asyncio
    async def test_failure_times_include_failed_command(
        self, workspace, lifespan_state
    ):
        from rocq_mcp.interactive import run_check

        sid = await _start_fact(workspace, lifespan_state)
        r = await run_check("idtac. nonexistent_tac.", lifespan_state, from_state=sid)
        assert r["success"] is False
        assert r["command_index"] == 1
        assert len(r["command_times_ms"]) == 2

    @pytest.mark.asyncio
    async def test_step_multi_time_per_tactic(self, workspace, lifespan_state):
        from rocq_mcp.interactive import run_step_multi

        sid = await _start_fact(workspace, lifespan_state)
        r = await run_step_multi(
            ["idtac.", "apply nonexistent."], lifespan_state, from_state=sid
        )
        for res in r["results"]:
            assert isinstance(res["time_ms"], int) and res["time_ms"] >= 0


@pyrocq_only
class TestStart:
    @pytest.mark.asyncio
    async def test_position_start_echoes_its_sentence(self, workspace, lifespan_state):
        from rocq_mcp.interactive import run_start

        (workspace / "pos.v").write_text(FACT)
        r = await run_start(
            file="pos.v",
            theorem="",
            line=1,
            character=3,
            workspace=str(workspace),
            lifespan_state=lifespan_state,
        )
        assert r["state_after"] == {"line": 1, "text": "Lemma big : fact 10 = 3628800."}

    @pytest.mark.asyncio
    async def test_checked_is_reported_when_slow(
        self, workspace, lifespan_state, monkeypatch
    ):
        from rocq_mcp import interactive
        from rocq_mcp.interactive import run_start

        monkeypatch.setattr(interactive, "_CHECKED_REPORT_SECONDS", 0.0)
        (workspace / "chk.v").write_text(FACT)
        args = dict(
            file="chk.v",
            theorem="big",
            workspace=str(workspace),
            lifespan_state=lifespan_state,
        )
        first = await run_start(**args)
        assert first["checked"]["sentences"] >= 2
        assert first["checked"]["slowest"][0]["text"]
        second = await run_start(**args)
        assert second["checked"]["sentences"] == 0

    @pytest.mark.asyncio
    async def test_checked_omitted_when_quick(self, workspace, lifespan_state):
        await _start_fact(workspace, lifespan_state, name="quick.v")
        from rocq_mcp.interactive import run_start

        r = await run_start(
            file="quick.v",
            theorem="big",
            workspace=str(workspace),
            lifespan_state=lifespan_state,
        )
        assert "checked" not in r

    @pytest.mark.asyncio
    async def test_start_timeout_names_the_sentence(self, workspace, lifespan_state):
        from rocq_mcp.interactive import run_start

        (workspace / "slow.v").write_text(
            FACT.replace(
                "Proof.\nAdmitted.",
                # Defined: a start does not skip it (see TestStartSkipsProofs).
                "Proof. exact_no_check (eq_refl (fact 10)). Defined.",
            )
            + "Lemma after : True.\nProof. exact I. Qed.\n"
        )
        r = await run_start(
            file="slow.v",
            theorem="after",
            workspace=str(workspace),
            lifespan_state=lifespan_state,
            timeout=3,
        )
        assert r["reason"] == "timeout"
        assert r["interrupted_at"]["line"] == 2
        assert r["interrupted_at"]["text"].endswith("Defined.")


@pyrocq_only
@pytest.mark.skipif(shutil.which("rocq") is None, reason="needs rocq")
class TestStaleLibraries:
    @pytest.mark.asyncio
    async def test_warning_names_the_rebuilt_library(self, tmp_path, lifespan_state):
        from rocq_mcp.interactive import run_check, run_start

        ws = tmp_path / "ws"
        ws.mkdir()
        (ws / "_RocqProject").write_text("-Q . W\n")

        def build(value):
            (ws / "Dep.v").write_text(f"Definition v := {value}.\n")
            subprocess.run(
                ["rocq", "c", "-Q", str(ws), "W", str(ws / "Dep.v")],
                check=True,
                capture_output=True,
            )

        build(1)
        (ws / "Other.v").write_text("Definition w := 0.\n")
        (ws / "Use.v").write_text(
            "From W Require Import Dep.\nLemma t : v = 1.\nProof.\nAdmitted.\n"
        )
        sr = await run_start(
            file="Use.v", theorem="t", workspace=str(ws), lifespan_state=lifespan_state
        )
        sid = sr["state_id"]
        # A .vo the state did not load: no warning.
        subprocess.run(
            ["rocq", "c", "-Q", str(ws), "W", str(ws / "Other.v")],
            check=True,
            capture_output=True,
        )
        r = await run_check("idtac.", lifespan_state, from_state=sid)
        assert "stale_warning" not in r
        # Rebuilt outside the server: named.
        time.sleep(1.1)
        build(2)
        r = await run_check("idtac.", lifespan_state, from_state=sid)
        assert "W.Dep" in r["stale_warning"]


TWO_ERRORS = (
    "Lemma a : True.\nProof. exact I. Qed.\n"
    "Lemma b : 1 = 2.\nProof. reflexivity. Qed.\n"
    "Lemma c : True.\nProof. exact I. Qed.\n"
    "Lemma d : 2 = 3.\nProof. reflexivity. Qed.\n"
)


@pyrocq_only
class TestCompileFileCheckMode:
    async def _check(self, workspace, lifespan_state, name, **kw):
        from rocq_mcp.compile_enrichment import run_compile_file_with_state

        return await run_compile_file_with_state(
            file=name,
            workspace=str(workspace),
            timeout=kw.pop("timeout", 30),
            lifespan_state=lifespan_state,
            mode="check",
        )

    @pytest.mark.asyncio
    async def test_reports_every_error_then_resume_after_fix(
        self, workspace, lifespan_state
    ):
        p = workspace / "two.v"
        p.write_text(TWO_ERRORS)
        r = await self._check(workspace, lifespan_state, "two.v")
        assert r["success"] is False and r["reason"] == "compile_error"
        # Each failed tactic, then the Qed it leaves incomplete (same line).
        assert [e["line"] for e in r["error_positions"]] == [3, 3, 7, 7]
        assert r["error"].count("Error:") == 4
        assert "line 4," in r["error"] and "line 8," in r["error"]
        # State captured at the first error, as in mode="full".
        assert r["state_capture_status"] == "ok"
        assert "1 = 2" in r["goals"]
        # Fix the first: only the second remains.
        p.write_text(TWO_ERRORS.replace("1 = 2", "2 = 2"))
        r = await self._check(workspace, lifespan_state, "two.v")
        assert [e["line"] for e in r["error_positions"]] == [7, 7]
        p.write_text(TWO_ERRORS.replace("1 = 2", "2 = 2").replace("2 = 3", "3 = 3"))
        r = await self._check(workspace, lifespan_state, "two.v")
        assert r["success"] is True, r
        assert not list(workspace.glob("two.vo"))  # no rocq c, no .vo

    @pytest.mark.asyncio
    async def test_out_of_time_keeps_what_was_checked(self, workspace, lifespan_state):
        p = workspace / "slowchk.v"
        p.write_text(
            FACT.replace(
                "Proof.\nAdmitted.", "Proof. exact_no_check (eq_refl (fact 10)). Qed."
            )
            + "Lemma after : True.\nProof. exact I. Qed.\n"
        )
        r = await self._check(workspace, lifespan_state, "slowchk.v", timeout=2)
        assert r["success"] is False and r["reason"] == "timeout"
        assert r["interrupted_at"]["line"] == 2
        assert r["checked_upto"]["line"] == 2  # up to the end of "Proof."
        assert "call again" in r["error"]
        assert "pyrocq_restarted" not in r

    @pytest.mark.asyncio
    async def test_multiline_error_has_end_line(self, workspace, lifespan_state):
        (workspace / "ml.v").write_text(
            "Lemma a : True.\nProof.\n  exact\n  (I\n   I).\nQed.\n"
        )
        r = await self._check(workspace, lifespan_state, "ml.v")
        pos = r["error_positions"][0]
        assert pos["line"] == 3 and pos["end_line"] == 4
        assert "line 4," in r["error"]  # 1-based prose


class TestCheckFileUnavailable:
    @pytest.mark.asyncio
    async def test_failure_recorded_once(self, workspace, lifespan_state):
        from rocq_mcp.compile_enrichment import run_compile_file_with_state

        r = await run_compile_file_with_state(
            file="missing.v",
            workspace=str(workspace),
            timeout=10,
            mode="check",
            lifespan_state=lifespan_state,
        )
        assert r["success"] is False
        assert [e["reason"] for e in lifespan_state["recent_errors"]] == [r["reason"]]

    @pytest.mark.asyncio
    async def test_no_backend(self, workspace):
        from rocq_mcp.compile_enrichment import run_compile_file_with_state

        (workspace / "x.v").write_text("Lemma x : True. Proof. exact I. Qed.\n")
        r = await run_compile_file_with_state(
            file="x.v", workspace=str(workspace), timeout=10, mode="check"
        )
        assert r["reason"] == "unavailable"


SKIPPED = (
    "Fixpoint fact n := match n with 0 => 1 | S m => n * fact m end.\n"
    "Lemma slow : fact 10 = 3628800.\n"
    "Proof. exact_no_check (eq_refl (fact 10)). Qed.\n"
    "Lemma bad : 1 = 2.\n"
    "Proof. reflexivity. Qed.\n"
    "Lemma target : True.\n"
    "Proof.\n"
    "  idtac.\n"
    "Admitted.\n"
)


@pyrocq_only
class TestStartSkipsProofs:
    @pytest.mark.asyncio
    async def test_theorem_start_skips_qed_proofs_above(
        self, workspace, lifespan_state
    ):
        from rocq_mcp.interactive import run_start

        (workspace / "sk.v").write_text(SKIPPED)
        r = await run_start(
            file="sk.v",
            theorem="target",
            workspace=str(workspace),
            lifespan_state=lifespan_state,
            timeout=10,  # skipped_proofs below proves the slow Qed was skipped
        )
        assert r["success"] is True, r
        assert r["skipped_proofs"] == 2
        assert "file_diagnostics" not in r

    @pytest.mark.asyncio
    async def test_position_start_skips_too(self, workspace, lifespan_state):
        from rocq_mcp.interactive import run_start

        (workspace / "sk2.v").write_text(SKIPPED)
        r = await run_start(
            file="sk2.v",
            theorem="",
            line=7,
            character=4,
            workspace=str(workspace),
            lifespan_state=lifespan_state,
            timeout=10,
        )
        assert r["success"] is True, r
        assert r["skipped_proofs"] == 2
        assert r["state_after"]["text"] == "idtac."

    @pytest.mark.asyncio
    async def test_assumptions_see_the_real_proofs(self, workspace, lifespan_state):
        from rocq_mcp.interactive import run_assumptions, run_start

        (workspace / "sk3.v").write_text(
            SKIPPED.replace("fact 10 = 3628800", "fact 3 = 6")
            .replace("exact_no_check (eq_refl (fact 10))", "reflexivity")
            .replace("1 = 2", "2 = 2")
            + "Lemma uses : True.\nProof. pose proof bad. exact I. Qed.\n"
        )
        r = await run_start(
            file="sk3.v",
            theorem="target",
            workspace=str(workspace),
            lifespan_state=lifespan_state,
        )
        assert r["skipped_proofs"] == 2
        a = await run_assumptions(
            file="sk3.v",
            name="uses",
            workspace=str(workspace),
            lifespan_state=lifespan_state,
        )
        assert a["success"] is True, a
        assert a["assumptions"] == [], a
