"""Tests for the rocq_step_multi tool.

rocq_step_multi tries N tactics against the current proof state and returns
all results WITHOUT advancing the state table. Since it requires pyrocq,
most tests use mocks.

Tests are grouped into:
- TestStepMultiForbidden: tactic with forbidden command rejected (calls _check_forbidden_commands)
- TestStepMultiReal: tests that call the real run_step_multi with mocked pyrocq
- TestStepMultiIntegration: integration tests (require pyrocq)
- TestStepMultiTimeoutBudget: per-tactic timeout budget is divided correctly
"""

from __future__ import annotations

import asyncio
import sys
import time
from types import SimpleNamespace
from unittest.mock import MagicMock, patch

import pytest

from tests.conftest import PYROCQ_AVAILABLE, add_mock_state, make_lifespan_state

# ---------------------------------------------------------------------------
# Helpers to build mock states and goals
# ---------------------------------------------------------------------------


def _make_mock_state(proof_finished=False):
    """Create a mock pyrocq state."""
    return SimpleNamespace(
        st=42,
        proof_finished=proof_finished,
        feedback=[],
    )


def _make_mock_hyp(names, ty, def_=None):
    """Create a mock hypothesis object for _format_goals."""
    return SimpleNamespace(names=names, ty=ty, def_=def_)


def _make_structured_goal(hyps, ty):
    """Create a goal with hyps and ty attributes for _format_goals."""
    return SimpleNamespace(hyps=hyps, ty=ty, pp="")


def _make_complete_goals(goals=None, shelf=None, given_up=None):
    """Create a mock GoalsResponse from complete_goals()."""
    return SimpleNamespace(
        goals=goals or [],
        stack=[],
        shelf=shelf or [],
        given_up=given_up or [],
    )


def _ensure_pyrocq_importable():
    """Ensure 'pyrocq' is importable (mock it if not installed).

    Returns a cleanup function to remove the mock from sys.modules.
    """
    if "pyrocq" in sys.modules:
        return lambda: None  # already available, no cleanup needed

    mock_module = SimpleNamespace(
        RocqError=type("RocqError", (Exception,), {"message": ""}),
        Pyrocq=MagicMock,
    )
    sys.modules["pyrocq"] = mock_module
    return lambda: sys.modules.pop("pyrocq", None)


# ---------------------------------------------------------------------------
# TestStepMultiForbidden: tactic with forbidden command -> rejected
# ---------------------------------------------------------------------------


class TestStepMultiForbidden:
    """Tactics containing forbidden commands should be rejected."""

    def test_forbidden_redirect(self):
        """Tactic with Redirect should be rejected."""
        from rocq_mcp.verify import _check_forbidden_commands

        result = _check_forbidden_commands('Redirect "/tmp/evil" Print nat.')
        assert result is not None
        assert "Redirect" in result

    def test_forbidden_drop(self):
        """Tactic with Drop should be rejected."""
        from rocq_mcp.verify import _check_forbidden_commands

        result = _check_forbidden_commands("Drop.")
        assert result is not None
        assert "Drop" in result

    def test_forbidden_load(self):
        """Tactic with Load should be rejected."""
        from rocq_mcp.verify import _check_forbidden_commands

        result = _check_forbidden_commands('Load "evil".')
        assert result is not None
        assert "Load" in result

    def test_normal_tactic_ok(self):
        """Normal tactics should pass forbidden check."""
        from rocq_mcp.verify import _check_forbidden_commands

        assert _check_forbidden_commands("auto.") is None
        assert _check_forbidden_commands("lia.") is None
        assert _check_forbidden_commands("intros n.") is None
        assert _check_forbidden_commands("apply Nat.add_comm.") is None

    def test_forbidden_in_any_tactic(self):
        """If ANY tactic in the list is forbidden, it should be caught."""
        from rocq_mcp.verify import _check_forbidden_commands

        tactics = ["auto.", 'Load "evil".', "lia."]
        forbidden_found = False
        for tactic in tactics:
            if _check_forbidden_commands(tactic) is not None:
                forbidden_found = True
                break
        assert forbidden_found


# ---------------------------------------------------------------------------
# TestStepMultiReal: tests that call the real run_step_multi
# ---------------------------------------------------------------------------


class TestStepMultiReal:
    """Tests that call the actual run_step_multi function (with mocked pyrocq)."""

    @pytest.fixture(autouse=True)
    def _reset_state_and_semaphore(self):
        import rocq_mcp.server as srv
        from rocq_mcp.interactive import _state_invalidate_all

        _state_invalidate_all()
        srv._pyrocq_semaphore = None  # reset so each asyncio.run() gets a fresh one
        yield
        _state_invalidate_all()
        srv._pyrocq_semaphore = None

    @pytest.fixture(autouse=True)
    def _mock_pyrocq(self):
        """Ensure pyrocq is importable even if not installed."""
        cleanup = _ensure_pyrocq_importable()
        yield
        cleanup()

    def test_too_many_tactics_rejected(self):
        """run_step_multi rejects >20 tactics with success:False."""
        from rocq_mcp.interactive import run_step_multi

        lifespan_state = make_lifespan_state()
        result = asyncio.run(
            run_step_multi(
                tactics=["auto"] * 25,
                lifespan_state=lifespan_state,
                from_state=1,
            )
        )
        assert result["success"] is False
        assert "25" in result["error"]
        assert "20" in result["error"]

    def test_forbidden_command_rejected(self):
        """run_step_multi rejects tactics with forbidden commands."""
        from rocq_mcp.interactive import run_step_multi

        lifespan_state = make_lifespan_state()
        result = asyncio.run(
            run_step_multi(
                tactics=["auto.", 'Load "evil".', "lia."],
                lifespan_state=lifespan_state,
                from_state=1,
            )
        )
        assert result["success"] is False
        assert "Forbidden" in result["error"] or "Load" in result["error"]

    def test_valid_tactics_with_mocked_pyrocq(self):
        """run_step_multi with valid tactics returns structured results."""
        from rocq_mcp.interactive import _state_add, _state_table, run_step_multi

        # Inject a mock state into the state table
        parent_state = _make_mock_state(proof_finished=False)
        injected_id = _state_add(
            state=parent_state,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )

        # Build a mock pyrocq that returns structured goals
        mock_pyrocq = MagicMock()
        new_state = _make_mock_state(proof_finished=True)
        mock_pyrocq.run = MagicMock(return_value=new_state)
        mock_pyrocq.complete_goals = MagicMock(
            return_value=_make_complete_goals(
                goals=[
                    _make_structured_goal(
                        hyps=[_make_mock_hyp(["n"], "nat")],
                        ty="n = n",
                    )
                ],
            )
        )

        lifespan_state = make_lifespan_state()
        lifespan_state["current_workspace"] = "/tmp"

        with patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_pyrocq):
            result = asyncio.run(
                run_step_multi(
                    tactics=["auto", "lia", "ring"],
                    lifespan_state=lifespan_state,
                    from_state=injected_id,
                )
            )

        assert result["success"] is True
        assert "results" in result
        assert len(result["results"]) == 3

        # Each result should have the expected structure
        for entry in result["results"]:
            assert "tactic" in entry
            assert "success" in entry
            assert entry["success"] is True
            assert "goals" in entry
            assert "proof_finished" in entry

        # step_multi is read-only — the injected state must still be in the
        # table, not consumed/replaced by the exploration.
        assert injected_id in _state_table

    def test_valid_tactics_with_from_state(self):
        """run_step_multi with from_state uses the specified state."""
        from rocq_mcp.interactive import run_step_multi
        from rocq_mcp.interactive import _state_add

        # Inject two states into the state table
        state_a = _make_mock_state(proof_finished=False)
        id_a = _state_add(
            state=state_a,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )
        state_b = _make_mock_state(proof_finished=False)
        _state_add(
            state=state_b,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=id_a,
            tactic="intros.",
            step=1,
        )

        # Build a mock pyrocq
        mock_pyrocq = MagicMock()
        new_state = _make_mock_state(proof_finished=True)
        mock_pyrocq.run = MagicMock(return_value=new_state)
        mock_pyrocq.complete_goals = MagicMock(
            return_value=_make_complete_goals(goals=[])
        )

        lifespan_state = make_lifespan_state()
        lifespan_state["current_workspace"] = "/tmp"

        with patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_pyrocq):
            result = asyncio.run(
                run_step_multi(
                    tactics=["reflexivity"],
                    lifespan_state=lifespan_state,
                    from_state=id_a,
                )
            )

        assert result["success"] is True
        assert result["from_state_id"] == id_a

        # Verify pyrocq.run was called with state_a (not state_b which is current)
        mock_pyrocq.run.assert_called()
        call_args = mock_pyrocq.run.call_args
        assert call_args[0][0] is state_a

    def test_unknown_state_error(self):
        """run_step_multi with a never-existed state id returns a clear error."""
        from rocq_mcp.interactive import run_step_multi

        lifespan_state = make_lifespan_state()

        mock_pyrocq = MagicMock()
        with patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_pyrocq):
            result = asyncio.run(
                run_step_multi(
                    tactics=["auto"],
                    lifespan_state=lifespan_state,
                    from_state=999999,
                )
            )

        assert result["success"] is False
        assert "does not exist" in result["error"].lower()

    def test_broken_pipe_returns_pyrocq_restarted(self):
        """run_step_multi returns pyrocq_restarted=True on BrokenPipeError."""
        from rocq_mcp.interactive import run_step_multi
        from rocq_mcp.interactive import _state_add

        # Inject a mock state into the state table
        parent_state = _make_mock_state(proof_finished=False)
        injected_id = _state_add(
            state=parent_state,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )

        # Build a mock pyrocq that raises BrokenPipeError on run()
        mock_pyrocq = MagicMock()
        mock_pyrocq.run = MagicMock(side_effect=BrokenPipeError("pyrocq died"))

        lifespan_state = make_lifespan_state()
        lifespan_state["current_workspace"] = "/tmp"

        with patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_pyrocq):
            result = asyncio.run(
                run_step_multi(
                    tactics=["auto."],
                    lifespan_state=lifespan_state,
                    from_state=injected_id,
                )
            )

        assert result["success"] is False
        assert result.get("pyrocq_restarted") is True
        assert "died" in result["error"].lower() or "pyrocq" in result["error"].lower()

    def test_connection_error_returns_pyrocq_restarted(self):
        """run_step_multi returns pyrocq_restarted=True on ConnectionError."""
        from rocq_mcp.interactive import run_step_multi
        from rocq_mcp.interactive import _state_add

        # Inject a mock state into the state table
        parent_state = _make_mock_state(proof_finished=False)
        injected_id = _state_add(
            state=parent_state,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )

        # Build a mock pyrocq that raises ConnectionError on run()
        mock_pyrocq = MagicMock()
        mock_pyrocq.run = MagicMock(side_effect=ConnectionError("connection lost"))

        lifespan_state = make_lifespan_state()
        lifespan_state["current_workspace"] = "/tmp"

        with patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_pyrocq):
            result = asyncio.run(
                run_step_multi(
                    tactics=["auto."],
                    lifespan_state=lifespan_state,
                    from_state=injected_id,
                )
            )

        assert result["success"] is False
        assert result.get("pyrocq_restarted") is True

    def test_rocq_error_with_dead_pyrocq_returns_pyrocq_restarted(self):
        """run_step_multi returns pyrocq_restarted=True when RocqError + dead pyrocq.

        When _ensure_pyrocq raises RocqError and the pyrocq process has exited
        (poll() returns non-None), run_step_multi should detect the dead pyrocq,
        invalidate it, and return pyrocq_restarted=True.
        """
        from pyrocq import SERVER_DIED, RocqError

        from rocq_mcp.interactive import run_step_multi
        from rocq_mcp.interactive import _state_add

        # Inject a mock state into the state table
        parent_state = _make_mock_state(proof_finished=False)
        injected_id = _state_add(
            state=parent_state,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )

        # Build a RocqError to raise from _ensure_pyrocq
        err = RocqError(SERVER_DIED, "pyrocq crashed unexpectedly")

        # Build a mock pyrocq with dead process (poll() returns exit code)
        mock_dead_pyrocq = MagicMock()
        mock_dead_pyrocq.process = MagicMock()
        mock_dead_pyrocq.process.poll = MagicMock(return_value=1)

        lifespan_state = make_lifespan_state()
        lifespan_state["pyrocq_client"] = mock_dead_pyrocq
        lifespan_state["current_workspace"] = "/tmp"

        with patch("rocq_mcp.server._ensure_pyrocq", side_effect=err):
            result = asyncio.run(
                run_step_multi(
                    tactics=["auto."],
                    lifespan_state=lifespan_state,
                    from_state=injected_id,
                )
            )

        assert result["success"] is False
        assert result.get("pyrocq_restarted") is True
        assert "died" in result["error"].lower()

    def test_rocq_error_with_alive_pyrocq_returns_error(self):
        """run_step_multi returns plain error when RocqError + alive pyrocq.

        When _ensure_pyrocq raises RocqError but the pyrocq process is still
        alive (poll() returns None), run_step_multi should return a normal
        error without pyrocq_restarted.
        """
        from pyrocq import ROCQ_ERROR, RocqError

        from rocq_mcp.interactive import run_step_multi
        from rocq_mcp.interactive import _state_add

        # Inject a mock state into the state table
        parent_state = _make_mock_state(proof_finished=False)
        injected_id = _state_add(
            state=parent_state,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )

        # Build a RocqError to raise from _ensure_pyrocq
        err = RocqError(ROCQ_ERROR, "tactic failed")

        # Build a mock pyrocq with alive process (poll() returns None)
        mock_alive_pyrocq = MagicMock()
        mock_alive_pyrocq.process = MagicMock()
        mock_alive_pyrocq.process.poll = MagicMock(return_value=None)

        lifespan_state = make_lifespan_state()
        lifespan_state["pyrocq_client"] = mock_alive_pyrocq
        lifespan_state["current_workspace"] = "/tmp"

        with patch("rocq_mcp.server._ensure_pyrocq", side_effect=err):
            result = asyncio.run(
                run_step_multi(
                    tactics=["auto."],
                    lifespan_state=lifespan_state,
                    from_state=injected_id,
                )
            )

        assert result["success"] is False
        assert "pyrocq_restarted" not in result
        assert "tactic failed" in result["error"]

    def test_per_tactic_failure_tags_reason_tactic_failed(self):
        """A per-tactic RocqError (tactic was rejected by Coq, pyrocq
        still alive) must tag the entry with reason="tactic_failed" so
        agents can dispatch on it the same way they do on rocq_check
        mid-batch failures — not just `{success: False, error}`."""
        from pyrocq import ROCQ_ERROR, RocqError

        from rocq_mcp.interactive import run_step_multi, _state_add

        parent_state = _make_mock_state(proof_finished=False)
        injected_id = _state_add(
            state=parent_state,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )

        # Build a mock pyrocq whose .run raises a live RocqError.
        err = RocqError(ROCQ_ERROR, "Reference omega_bad_tactic not found.")
        mock_alive_pyrocq = MagicMock()
        mock_alive_pyrocq.process = MagicMock()
        mock_alive_pyrocq.process.poll = MagicMock(return_value=None)
        mock_alive_pyrocq.run = MagicMock(side_effect=err)

        lifespan_state = make_lifespan_state()
        lifespan_state["pyrocq_client"] = mock_alive_pyrocq
        lifespan_state["current_workspace"] = "/tmp"

        with patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_alive_pyrocq):
            result = asyncio.run(
                run_step_multi(
                    tactics=["omega_bad_tactic.", "lia."],
                    lifespan_state=lifespan_state,
                    from_state=injected_id,
                )
            )

        # Top-level call succeeds — step_multi's contract is "try them
        # all and report each result"; only transport failures abort.
        assert result["success"] is True
        assert len(result["results"]) == 2
        for entry in result["results"]:
            assert entry["success"] is False
            assert entry["reason"] == "tactic_failed"
            assert "error" in entry

    def test_client_timeout_reports_timeout_not_tactic_failed(self):
        """A per-tactic CLIENT_TIMEOUT (pyrocq-server still busy) aborts the
        call with reason="timeout" and keeps the earlier per-tactic
        results, instead of tagging the entry tactic_failed."""
        from types import SimpleNamespace

        from pyrocq import CLIENT_TIMEOUT, RocqError

        from rocq_mcp.interactive import run_step_multi, _state_add

        injected_id = _state_add(
            state=_make_mock_state(proof_finished=False),
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )
        mock_alive_pyrocq = MagicMock()
        mock_alive_pyrocq.process.poll = MagicMock(return_value=None)
        mock_alive_pyrocq.run = MagicMock(
            side_effect=[
                _make_mock_state(proof_finished=False),
                RocqError(CLIENT_TIMEOUT, "Timeout on request 7"),
            ]
        )
        mock_alive_pyrocq.complete_goals.return_value = SimpleNamespace(
            goals=[], stack=[], shelf=[], given_up=[]
        )

        lifespan_state = make_lifespan_state()
        lifespan_state["pyrocq_client"] = mock_alive_pyrocq
        lifespan_state["current_workspace"] = "/tmp"

        with patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_alive_pyrocq):
            result = asyncio.run(
                run_step_multi(
                    tactics=["idtac.", "repeat idtac."],
                    lifespan_state=lifespan_state,
                    from_state=injected_id,
                )
            )

        assert result["success"] is False
        assert result["reason"] == "timeout"
        assert result["pyrocq_restarted"] is True
        assert [r["tactic"] for r in result["partial_results"]] == ["idtac."]


# ---------------------------------------------------------------------------
# TestStepMultiIntegration: integration tests (require pyrocq)
# ---------------------------------------------------------------------------


@pytest.mark.skipif(not PYROCQ_AVAILABLE, reason="pyrocq not available")
class TestStepMultiIntegration:
    """Integration tests for rocq_step_multi (require pyrocq subprocess)."""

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
    async def test_step_multi_concept(self, workspace):
        """Verify the concept: try tactics via step_multi, state unchanged.

        This test starts a proof context with run_start, executes a tactic
        with run_check, then tries multiple tactics via run_step_multi
        and verifies the state table is not corrupted.
        """
        from rocq_mcp.interactive import (
            _state_table,
            run_check,
            run_start,
            run_step_multi,
        )
        from rocq_mcp.server import _invalidate_pyrocq

        vfile = workspace / "step_multi_test.v"
        vfile.write_text(
            "Theorem t : forall n : nat, n = n.\n" "Proof. intros. reflexivity. Qed.\n"
        )

        state = self._make_state()
        try:
            # Start proof context
            r1 = await run_start(
                file=str(vfile),
                theorem="t",
                workspace=str(workspace),
                lifespan_state=state,
            )
            assert r1["success"] is True
            start_state_id = r1["state_id"]

            # Execute intros to get a state with a goal
            r2 = await run_check(
                body="intros.",
                timeout=30.0,
                lifespan_state=state,
                from_state=start_state_id,
            )
            assert r2["success"] is True
            intros_state_id = r2["state_id"]

            # Snapshot the state-table keys before exploration.
            keys_before = set(_state_table.keys())

            # Try multiple tactics via run_step_multi (read-only exploration)
            r3 = await run_step_multi(
                tactics=["reflexivity", "auto", "omega_nonexistent"],
                lifespan_state=state,
                from_state=intros_state_id,
            )
            assert r3["success"] is True
            assert len(r3["results"]) == 3

            # reflexivity should succeed
            assert r3["results"][0]["success"] is True
            assert r3["results"][0]["proof_finished"] is True

            # step_multi is read-only: no new persistent entries should
            # have been added to the table.
            assert set(_state_table.keys()) == keys_before

            # Commit the winning tactic via run_check
            r4 = await run_check(
                body="reflexivity.",
                timeout=30.0,
                lifespan_state=state,
                from_state=intros_state_id,
            )
            assert r4["success"] is True
            assert r4["proof_finished"] is True
        finally:
            _invalidate_pyrocq(state)


# ---------------------------------------------------------------------------
# TestStepMultiTimeoutBudget: per-tactic timeout budget
# ---------------------------------------------------------------------------


class TestStepMultiTimeoutBudget:
    """Test that per-tactic Rocq timeout is budgeted correctly."""

    @pytest.fixture(autouse=True)
    def _reset_state_and_semaphore(self):
        import rocq_mcp.server as srv
        from rocq_mcp.interactive import _state_invalidate_all

        _state_invalidate_all()
        srv._pyrocq_semaphore = None
        yield
        _state_invalidate_all()
        srv._pyrocq_semaphore = None

    @pytest.fixture(autouse=True)
    def _mock_pyrocq(self):
        """Ensure pyrocq is importable even if not installed."""
        cleanup = _ensure_pyrocq_importable()
        yield
        cleanup()

    def test_per_tactic_budget_is_a_share_of_the_remaining_timeout(self):
        """Each tactic gets an equal share of what is left: time unused by
        quick tactics goes to the later ones."""
        from rocq_mcp.interactive import run_step_multi
        from rocq_mcp.interactive import _state_add

        # Track what timeout was passed to pyrocq.run
        recorded_timeouts = []

        # Inject a mock state into the state table
        parent_state = _make_mock_state(proof_finished=False)
        injected_id = _state_add(
            state=parent_state,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )

        # Build a mock pyrocq that records the timeout arg
        mock_pyrocq = MagicMock()
        new_state = _make_mock_state(proof_finished=False)

        def fake_run(state, tac, timeout=None):
            recorded_timeouts.append(timeout)
            return new_state

        mock_pyrocq.run = fake_run
        mock_pyrocq.complete_goals = MagicMock(
            return_value=_make_complete_goals(goals=[])
        )

        lifespan_state = make_lifespan_state()
        lifespan_state["current_workspace"] = "/tmp"

        with (
            patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_pyrocq),
            patch("rocq_mcp.server._set_workspace_if_needed"),
        ):
            result = asyncio.run(
                run_step_multi(
                    tactics=[
                        "auto.",
                        "lia.",
                        "ring.",
                        "tauto.",
                        "simpl.",
                        "intros.",
                        "eauto.",
                        "trivial.",
                        "reflexivity.",
                        "omega.",
                    ],
                    lifespan_state=lifespan_state,
                    from_state=injected_id,
                )
            )

        assert result["success"] is True
        assert len(result["results"]) == 10
        assert len(recorded_timeouts) == 10
        # Default timeout is 30, 10 tactics: the first gets a tenth of it,
        # the last (the others being instant) almost all of it.
        assert 2.9 < recorded_timeouts[0] <= 3.0
        assert 29.0 < recorded_timeouts[-1] <= 30.0
        assert recorded_timeouts == sorted(recorded_timeouts)

    def test_diverging_tactic_does_not_starve_the_next_ones(self):
        """A tactic using its whole share leaves the next ones theirs."""
        from rocq_mcp.interactive import run_step_multi
        from rocq_mcp.interactive import _state_add

        recorded_timeouts = []

        parent_state = _make_mock_state(proof_finished=False)
        injected_id = _state_add(
            state=parent_state,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )

        mock_pyrocq = MagicMock()
        new_state = _make_mock_state(proof_finished=False)

        def fake_run(state, tac, timeout=None):
            recorded_timeouts.append(timeout)
            if len(recorded_timeouts) == 1:
                time.sleep(timeout)  # a diverging first tactic, stopped at its budget
            return new_state

        mock_pyrocq.run = fake_run
        mock_pyrocq.complete_goals = MagicMock(
            return_value=_make_complete_goals(goals=[])
        )

        # 2s budget, 4 tactics: a share of 0.5s each.
        lifespan_state = make_lifespan_state(pyrocq_timeout=2.0)
        lifespan_state["current_workspace"] = "/tmp"

        tactics_list = [f"tac{i}." for i in range(4)]

        with (
            patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_pyrocq),
            patch("rocq_mcp.server._set_workspace_if_needed"),
        ):
            result = asyncio.run(
                run_step_multi(
                    tactics=tactics_list,
                    lifespan_state=lifespan_state,
                    from_state=injected_id,
                )
            )

        assert result["success"] is True
        assert len(recorded_timeouts) == 4
        assert 0.45 < recorded_timeouts[0] <= 0.5
        # The second tactic still gets its share of what is left (~0.5s),
        # not the 0.1s floor; the instant ones then leave more for the last.
        assert 0.4 < recorded_timeouts[1] <= 0.5
        assert recorded_timeouts[1:] == sorted(recorded_timeouts[1:])
        assert 1.3 < recorded_timeouts[-1] <= 1.5

    def test_bullets_and_braces_get_a_remaining_budget_too(self):
        """pyrocq bounds any text inside Rocq: bullets and braces are not
        exempt from the budget (they were with pytanque's
        ``Timeout N cmd`` rewriting)."""
        from rocq_mcp.interactive import run_step_multi
        from rocq_mcp.interactive import _state_add

        recorded_calls = []

        parent_state = _make_mock_state(proof_finished=False)
        injected_id = _state_add(
            state=parent_state,
            file="test.v",
            theorem="t",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )

        mock_pyrocq = MagicMock()
        new_state = _make_mock_state(proof_finished=False)

        def fake_run(state, tac, timeout=None):
            recorded_calls.append({"tactic": tac, "timeout": timeout})
            return new_state

        mock_pyrocq.run = fake_run
        mock_pyrocq.complete_goals = MagicMock(
            return_value=_make_complete_goals(goals=[])
        )

        lifespan_state = make_lifespan_state()
        lifespan_state["current_workspace"] = "/tmp"

        with (
            patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_pyrocq),
            patch("rocq_mcp.server._set_workspace_if_needed"),
        ):
            result = asyncio.run(
                run_step_multi(
                    tactics=["auto.", "- simpl.", "{", "}"],
                    lifespan_state=lifespan_state,
                    from_state=injected_id,
                )
            )

        assert result["success"] is True
        assert len(recorded_calls) == 4

        budgets = [c["timeout"] for c in recorded_calls]
        assert all(b is not None and 0 < b <= 30.0 for b in budgets)
        assert budgets == sorted(budgets)


# ---------------------------------------------------------------------------
# TestStepMultiDeadPyrocqDetection: dead pyrocq inside tactic loop (TL-1)
# ---------------------------------------------------------------------------


class TestStepMultiDeadPyrocqDetection:
    """Test that run_step_multi detects dead pyrocq inside the tactic loop."""

    @pytest.fixture(autouse=True)
    def _reset_state_and_semaphore(self):
        import rocq_mcp.server as srv
        from rocq_mcp.interactive import _state_invalidate_all

        _state_invalidate_all()
        srv._pyrocq_semaphore = None
        yield
        _state_invalidate_all()
        srv._pyrocq_semaphore = None

    @pytest.fixture(autouse=True)
    def _mock_pyrocq(self):
        """Ensure pyrocq is importable even if not installed."""
        cleanup = _ensure_pyrocq_importable()
        yield
        cleanup()

    def test_dead_pyrocq_in_tactic_loop_returns_pyrocq_restarted(self):
        """When pyrocq dies mid-tactic-loop, should return pyrocq_restarted=True.

        This tests the TL-1 fix: RocqError inside the tactic-loop
        combined with _pyrocq_alive() returning False triggers a re-raise,
        which the outer handler catches and returns pyrocq_restarted=True.
        """
        from pyrocq import SERVER_DIED, RocqError

        from rocq_mcp.interactive import run_step_multi
        from rocq_mcp.interactive import _state_add

        # Inject a mock state into the state table
        parent_state = _make_mock_state(proof_finished=False)
        sid = _state_add(
            state=parent_state,
            file="test.v",
            theorem="test",
            workspace="/tmp",
            parent_id=None,
            tactic=None,
            step=0,
        )

        # Build a RocqError for pyrocq.run() to raise
        err = RocqError(SERVER_DIED, "connection lost")

        # Build a mock pyrocq that dies when run() is called:
        # _ensure_pyrocq is patched to return mock_pyrocq directly (no poll check),
        # so pyrocq.run() raises RocqError, then _pyrocq_alive checks poll()
        # which returns 1 (dead), triggering the re-raise path.
        mock_pyrocq = MagicMock()
        mock_pyrocq.process = MagicMock()
        # poll() returns 1 (dead) when _pyrocq_alive is checked after the error.
        mock_pyrocq.process.poll = MagicMock(return_value=1)
        mock_pyrocq.run = MagicMock(side_effect=err)

        lifespan_state = make_lifespan_state()
        lifespan_state["pyrocq_client"] = mock_pyrocq
        lifespan_state["current_workspace"] = "/tmp"

        with patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_pyrocq):
            result = asyncio.run(
                run_step_multi(
                    tactics=["auto."],
                    lifespan_state=lifespan_state,
                    from_state=sid,
                )
            )

        assert result["success"] is False
        assert result.get("pyrocq_restarted") is True


# ---------------------------------------------------------------------------
# TestStepMultiTimeoutForwarding: per-call timeout reaches _run_with_pyrocq
# ---------------------------------------------------------------------------


class TestStepMultiTimeoutForwarding:
    """Per-call ``timeout`` is plumbed from run_step_multi to _run_with_pyrocq.

    The wrapper passes ``timeout=hard_timeout`` (= timeout + grace).
    Verifies the per-call value drives the budget, not the session default.
    """

    @pytest.mark.asyncio
    async def test_forwards_per_call_timeout(self, monkeypatch):
        """run_step_multi(timeout=120) → _run_with_pyrocq sees 120 + grace."""
        import rocq_mcp.server as srv
        from rocq_mcp.interactive import _PYROCQ_TIMEOUT_GRACE, run_step_multi

        captured: dict = {}

        async def fake_run_with_pyrocq(fn, lifespan_state, tool, **kw):
            captured.update(kw)
            captured["tool"] = tool
            return {"success": True, "results": []}

        monkeypatch.setattr(srv, "_run_with_pyrocq", fake_run_with_pyrocq)

        sid = add_mock_state(parent_id=None, tactic=None)

        lifespan_state = make_lifespan_state()
        await run_step_multi(
            tactics=["auto."],
            lifespan_state=lifespan_state,
            from_state=sid,
            timeout=120.0,
        )
        assert captured["tool"] == "rocq_step_multi"
        assert captured["timeout"] == 120.0 + _PYROCQ_TIMEOUT_GRACE

    @pytest.mark.asyncio
    async def test_default_uses_session_timeout(self, monkeypatch):
        """Without timeout, falls back to lifespan_state['pyrocq_timeout']."""
        import rocq_mcp.server as srv
        from rocq_mcp.interactive import _PYROCQ_TIMEOUT_GRACE, run_step_multi

        captured: dict = {}

        async def fake_run_with_pyrocq(fn, lifespan_state, tool, **kw):
            captured.update(kw)
            return {"success": True, "results": []}

        monkeypatch.setattr(srv, "_run_with_pyrocq", fake_run_with_pyrocq)

        sid = add_mock_state(parent_id=None, tactic=None)

        lifespan_state = make_lifespan_state(pyrocq_timeout=45.0)
        await run_step_multi(
            tactics=["auto."],
            lifespan_state=lifespan_state,
            from_state=sid,
        )
        assert captured["timeout"] == 45.0 + _PYROCQ_TIMEOUT_GRACE

    @pytest.mark.asyncio
    async def test_wrapper_clamps_to_pyrocq_timeout_cap(self, monkeypatch):
        """rocq_step_multi clamps timeout to ROCQ_QUERY_TIMEOUT_CAP and echoes it."""
        import rocq_mcp.server as srv

        monkeypatch.setattr(srv, "ROCQ_QUERY_TIMEOUT_CAP", 60)

        captured: dict = {}

        async def fake_run_step_multi(**kw):
            captured.update(kw)
            return {"success": True, "results": []}

        monkeypatch.setattr(srv, "run_step_multi", fake_run_step_multi)

        ctx = SimpleNamespace(lifespan_context={"pyrocq_timeout": 30.0})
        result = await srv.rocq_step_multi(
            tactics=["auto."],
            from_state=1,
            timeout=600,
            ctx=ctx,
        )
        assert captured["timeout"] == 60.0
        assert result["clamped_timeout"] == 60

    @pytest.mark.asyncio
    async def test_wrapper_does_not_clamp_below_cap(self, monkeypatch):
        """A timeout under the cap is forwarded unchanged with no clamped_timeout."""
        import rocq_mcp.server as srv

        monkeypatch.setattr(srv, "ROCQ_QUERY_TIMEOUT_CAP", 300)

        captured: dict = {}

        async def fake_run_step_multi(**kw):
            captured.update(kw)
            return {"success": True, "results": []}

        monkeypatch.setattr(srv, "run_step_multi", fake_run_step_multi)

        ctx = SimpleNamespace(lifespan_context={"pyrocq_timeout": 30.0})
        result = await srv.rocq_step_multi(
            tactics=["auto."],
            from_state=1,
            timeout=120,
            ctx=ctx,
        )
        assert captured["timeout"] == 120.0
        assert "clamped_timeout" not in result


# ---------------------------------------------------------------------------
# TestStepMultiFailureReason: per-tactic "reason" of a live-server failure
# ---------------------------------------------------------------------------


class TestStepMultiFailureReason:
    @pytest.fixture(autouse=True)
    def _reset_state_and_semaphore(self):
        import rocq_mcp.server as srv
        from rocq_mcp.interactive import _state_invalidate_all

        _state_invalidate_all()
        srv._pyrocq_semaphore = None
        yield
        _state_invalidate_all()
        srv._pyrocq_semaphore = None

    def test_timeout_and_rejection_are_told_apart(self):
        import pyrocq
        from pyrocq import RocqError

        from rocq_mcp.interactive import run_step_multi

        sid = add_mock_state(parent_id=None, tactic=None)
        ok_state = _make_mock_state()
        errors = {
            "slow.": RocqError(pyrocq.TIMEOUT, "out of time"),
            "bad.": RocqError(pyrocq.ROCQ_ERROR, "rejected"),
        }

        def fake_run(state, tac, timeout=None):
            if tac in errors:
                raise errors[tac]
            return ok_state

        mock_pyrocq = MagicMock()
        mock_pyrocq.process.poll.return_value = None  # still alive
        mock_pyrocq._own_pgrp = False
        mock_pyrocq.run = fake_run
        mock_pyrocq.complete_goals = MagicMock(
            return_value=_make_complete_goals(goals=[])
        )
        lifespan_state = make_lifespan_state()
        lifespan_state["pyrocq_client"] = mock_pyrocq
        lifespan_state["current_workspace"] = "/tmp"

        with (
            patch("rocq_mcp.server._ensure_pyrocq", return_value=mock_pyrocq),
            patch("rocq_mcp.server._set_workspace_if_needed"),
        ):
            result = asyncio.run(
                run_step_multi(
                    tactics=["slow.", "bad.", "auto."],
                    lifespan_state=lifespan_state,
                    from_state=sid,
                )
            )

        assert "pyrocq_restarted" not in result
        by_tactic = {e["tactic"]: e for e in result["results"]}
        assert by_tactic["slow."]["reason"] == "timeout"
        assert by_tactic["bad."]["reason"] == "tactic_failed"
        assert by_tactic["auto."]["success"] is True
