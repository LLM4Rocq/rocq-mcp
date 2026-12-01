"""States leaving rocq-mcp's tables are released on pyrocq-server.

pyrocq-server keeps every state it hands out until it is released; without
releasing, its memory grows until the RSS watchdog kills it (and every
session with it).
"""

from __future__ import annotations

import asyncio
from types import SimpleNamespace
from unittest.mock import MagicMock, patch

import pytest

import rocq_mcp.interactive as _int
from tests.conftest import PYROCQ_AVAILABLE, _MockContext, make_lifespan_state


def _state(st: int) -> SimpleNamespace:
    return SimpleNamespace(st=st, proof_finished=False, generation=1, feedback=[])


@pytest.fixture(autouse=True)
def _clean_tables():
    _int._state_invalidate_all()
    _int._import_cache.clear()
    yield
    _int._state_invalidate_all()
    _int._import_cache.clear()


def _add(state) -> int:
    return _int._state_add(
        state=state,
        file="f.v",
        theorem="t",
        workspace="/tmp",
        parent_id=None,
        tactic=None,
        step=0,
    )


class TestReleaseQueue:
    def test_eviction_and_removal_queue_states(self, monkeypatch):
        monkeypatch.setattr(_int, "_MAX_STATES", 2)
        a, b, c = _state(1), _state(2), _state(3)
        sid_a = _add(a)
        _add(b)
        _add(c)  # evicts a
        assert sid_a not in _int._state_table
        _int._state_remove(next(iter(_int._state_table)))  # removes b
        client = MagicMock()
        _int.release_pending(client)
        released = client.release.call_args.args[0]
        assert {s.st for s in released} == {1, 2}
        assert _int._pending_release == []

    def test_states_still_referenced_are_kept(self, monkeypatch):
        monkeypatch.setattr(_int, "_MAX_STATES", 1)
        shared = _state(7)
        _add(shared)
        _add(shared)  # evicts the first entry, but the second holds it
        client = MagicMock()
        _int.release_pending(client)
        client.release.assert_not_called()

    def test_duplicates_released_once(self):
        s = _state(4)
        _int._queue_release(s)
        _int._queue_release(s)
        client = MagicMock()
        _int.release_pending(client)
        assert [x.st for x in client.release.call_args.args[0]] == [4]

    def test_invalidation_drops_the_queue(self):
        _int._queue_release(_state(5))
        _int._state_invalidate_all()  # server restarted: states are gone
        client = MagicMock()
        _int.release_pending(client)
        client.release.assert_not_called()

    def test_release_errors_are_ignored(self):
        _int._queue_release(_state(6))
        client = MagicMock()
        client.release.side_effect = RuntimeError("server busy")
        _int.release_pending(client)  # does not raise
        assert _int._pending_release == []


class TestImportCacheRecheck:
    """A cache hit still asks pyrocq-server for the state (it rechecks the
    file when a library was rebuilt); a new state replaces the entry and
    the old one is queued for release."""

    def test_hit_rechecks_and_replaces_a_new_state(self, tmp_path):
        client = MagicMock()
        client.get_state_at_pos.side_effect = [_state(20), _state(20), _state(21)]
        ls = make_lifespan_state()
        cmds = ["Require Import Arith."]
        with patch("rocq_mcp.server._set_workspace_if_needed"):
            first = _int._get_or_create_import_state(client, str(tmp_path), cmds, ls)
            same = _int._get_or_create_import_state(client, str(tmp_path), cmds, ls)
            assert same is first  # unchanged: the cached state is kept
            assert _int._pending_release == []
            new = _int._get_or_create_import_state(client, str(tmp_path), cmds, ls)
        assert client.get_state_at_pos.call_count == 3
        assert new.st == 21
        assert [c.state.st for c in _int._import_cache.values()] == [21]
        assert [s.st for s in _int._pending_release] == [20]
        _int.release_pending(client)
        assert [s.st for s in client.release.call_args.args[0]] == [20]
        _int.remove_import_cache_files()
        assert list(tmp_path.glob("rocq_mcp_cache_*")) == []


class TestStepMultiReleasesExploredStates:
    def test_explored_states_are_released(self):
        parent = _state(10)
        sid = _add(parent)
        explored = [_state(11), _state(12)]
        client = MagicMock()
        client.run.side_effect = explored
        client.complete_goals.return_value = SimpleNamespace(
            goals=[], stack=[], shelf=[], given_up=[]
        )
        ls = make_lifespan_state()
        ls["current_workspace"] = "/tmp"
        with (
            patch("rocq_mcp.server._ensure_pyrocq", return_value=client),
            patch("rocq_mcp.server._set_workspace_if_needed"),
        ):
            res = asyncio.run(
                _int.run_step_multi(
                    tactics=["auto.", "simpl."], lifespan_state=ls, from_state=sid
                )
            )
        assert res["success"] is True
        released = [
            s.st for call in client.release.call_args_list for s in call.args[0]
        ]
        assert sorted(released) == [11, 12]
        assert sid in _int._state_table  # the base state is kept


@pytest.mark.skipif(not PYROCQ_AVAILABLE, reason="pyrocq not available")
class TestEvictedStateIsReleasedOnServer:
    @pytest.fixture
    def lifespan_state(self):
        from rocq_mcp.server import _invalidate_pyrocq

        state = make_lifespan_state(full=True)
        yield state
        _invalidate_pyrocq(state)

    async def test_evicted_state_is_unknown_to_the_server(
        self, lifespan_state, tmp_path, monkeypatch
    ):
        from pyrocq import UNKNOWN_STATE, RocqError

        from rocq_mcp.server import rocq_check, rocq_start

        monkeypatch.setattr(_int, "_MAX_STATES", 2)
        ctx = _MockContext(lifespan_state)
        (tmp_path / "A.v").write_text("Theorem a : True /\\ True.\nProof.\n")
        start = await rocq_start(
            file="A.v", theorem="a", workspace=str(tmp_path), ctx=ctx
        )
        assert start["success"] is True, start
        first = _int._state_table[start["state_id"]].state
        # Two more states evict the first one; the next call releases it.
        r1 = await rocq_check(body="split.", from_state=start["state_id"], ctx=ctx)
        r2 = await rocq_check(body="exact I.", from_state=r1["state_id"], ctx=ctx)
        await rocq_check(body="exact I.", from_state=r2["state_id"], ctx=ctx)
        client = lifespan_state["pyrocq_client"]
        with pytest.raises(RocqError) as e:
            client.goals(first)
        assert e.value.code == UNKNOWN_STATE
