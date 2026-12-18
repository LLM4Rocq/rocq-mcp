"""Tests for the rocq_assumptions tool (run_assumptions).

Unit tests mock ``_fetch_assumptions`` to avoid needing pyrocq: they test
result formatting, the trust classes and the available_in_file enrichment.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from rocq_mcp.interactive import run_assumptions
from tests.conftest import PYROCQ_AVAILABLE

_pyrocq_only = pytest.mark.skipif(not PYROCQ_AVAILABLE, reason="pyrocq not available")


def _A(name, kind="axiom", ty=None):
    from pyrocq import Assumption

    return Assumption(name, kind, ty)


class TestRunAssumptions:
    """Unit tests for run_assumptions with a mocked ``_fetch_assumptions``."""

    @pytest.fixture(autouse=True)
    def _patch_fetch(self, monkeypatch):
        import rocq_mcp.interactive as _int

        self._items: list = []

        async def mock_fetch(**kw):
            self._last_kwargs = kw
            return {"success": True, "assumptions": self._items}

        monkeypatch.setattr(_int, "_fetch_assumptions", mock_fetch)

    async def _run(self, name="thm", file="test.v"):
        return await run_assumptions(
            name=name, file=file, workspace="/tmp", lifespan_state={}
        )

    @pytest.mark.asyncio
    async def test_closed_proof(self):
        result = await self._run()
        assert result["success"] is True
        assert result["theorem"] == "thm"
        assert result["assumptions"] == []
        assert result["admitted"] == result["classical_axioms"] == []
        assert result["untrusted"] == []

    @pytest.mark.asyncio
    async def test_forwards_cleaned_name_and_file(self):
        await self._run(name="  Nat.add_comm  ", file="proofs/test.v")
        assert self._last_kwargs["name"] == "Nat.add_comm"
        assert self._last_kwargs["file"] == "proofs/test.v"

    @pytest.mark.asyncio
    async def test_qualified_stdlib_classical_axiom_is_classical(self):
        self._items = [
            _A("Stdlib.Logic.Classical_Prop.classic", ty="forall P : Prop, P \\/ ~ P")
        ]
        result = await self._run()
        entry = "Stdlib.Logic.Classical_Prop.classic : forall P : Prop, P \\/ ~ P"
        assert result["assumptions"] == [entry]
        assert result["classical_axioms"] == [entry]
        assert result["admitted"] == result["untrusted"] == []

    @pytest.mark.asyncio
    async def test_own_axiom_named_like_a_standard_one_is_untrusted(self):
        """SOUNDNESS: a file's own ``Axiom add : False.`` used by a theorem
        is qualified by the file's library path, never the primitive ``add``."""
        self._items = [_A("Lib.add", ty="False"), _A("add", ty="False")]
        result = await self._run()
        assert result["classical_axioms"] == []
        assert result["untrusted"] == ["Lib.add : False", "add : False"]

    @pytest.mark.asyncio
    async def test_admitted_and_flags(self):
        self._items = [
            _A("Lib.helper", "admitted", "False"),
            _A("x", "variable", "nat"),
            _A("guard", "guard"),
        ]
        result = await self._run()
        assert result["admitted"] == ["Lib.helper : False"]
        assert result["untrusted"] == ["x : nat", "guard"]
        assert result["assumptions"] == ["Lib.helper : False", "x : nat", "guard"]

    @pytest.mark.asyncio
    async def test_empty_name(self):
        result = await self._run(name="")
        assert result["success"] is False
        assert "empty" in result["error"].lower()

    @pytest.mark.asyncio
    async def test_whitespace_name(self):
        result = await self._run(name="   ")
        assert result["success"] is False

    @pytest.mark.asyncio
    async def test_invalid_identifier_rejected(self):
        result = await self._run(name="bad name!")
        assert result["success"] is False
        assert "Invalid identifier" in result["error"]

    @pytest.mark.asyncio
    async def test_name_with_prime(self):
        assert (await self._run(name="add_0_r'"))["success"] is True

    @pytest.mark.asyncio
    async def test_empty_file_rejected(self):
        for f in ("", "   "):
            result = await self._run(file=f)
            assert result["success"] is False
            assert "required" in result["error"].lower()


# ---------------------------------------------------------------------------
# Integration tests (require pyrocq)
# ---------------------------------------------------------------------------


from tests.conftest import make_lifespan_state as _make_lifespan_state  # noqa: E402


@_pyrocq_only
class TestAssumptionsFileModeIntegration:
    """Integration tests for run_assumptions with file mode (require pyrocq)."""

    @pytest.fixture
    def lifespan_state(self):
        from rocq_mcp.server import _invalidate_pyrocq

        state = _make_lifespan_state()
        yield state
        _invalidate_pyrocq(state)

    @pytest.mark.asyncio
    async def test_closed_theorem_via_file(self, workspace, lifespan_state):
        """Theorem in a .v file should be checkable via run_assumptions."""
        vfile = Path(workspace) / "assumptions_int_test.v"
        vfile.write_text("Theorem simple : True.\nProof. exact I. Qed.\n")

        result = await run_assumptions(
            name="simple",
            file="assumptions_int_test.v",
            workspace=str(workspace),
            lifespan_state=lifespan_state,
        )
        assert result["success"] is True
        assert result["assumptions"] == []

    @pytest.mark.asyncio
    async def test_own_axiom_untrusted_and_stdlib_axiom_classical(
        self, workspace, lifespan_state
    ):
        """End to end: ``Axiom add : False.`` is untrusted (kernel name,
        qualified by the file's library), ``Stdlib`` classic is classical."""
        (Path(workspace) / "assumptions_axioms.v").write_text(
            "From Stdlib Require Import Classical.\n"
            "Axiom add : False.\n"
            "Theorem bad : 1 = 2.\nProof. destruct add. Qed.\n"
            "Theorem em : forall P : Prop, P \\/ ~ P.\nProof. exact classic. Qed.\n"
            "Lemma half : True.\nProof. Admitted.\n"
        )
        kw = dict(
            file="assumptions_axioms.v",
            workspace=str(workspace),
            lifespan_state=lifespan_state,
        )
        bad = await run_assumptions(name="bad", **kw)
        assert bad["classical_axioms"] == []
        assert len(bad["untrusted"]) == 1
        assert bad["untrusted"][0].endswith("add : Corelib.Init.Logic.False") or (
            bad["untrusted"][0].endswith("add : False")
        )
        em = await run_assumptions(name="em", **kw)
        assert [a.split(" : ")[0] for a in em["classical_axioms"]] == [
            "Stdlib.Logic.Classical_Prop.classic"
        ]
        assert em["untrusted"] == []
        half = await run_assumptions(name="half", **kw)
        assert len(half["admitted"]) == 1

    @pytest.mark.asyncio
    async def test_available_in_file_lists_names_unqualified_in_file_order(
        self, workspace, lifespan_state
    ):
        """End-to-end: a typo'd theorem name yields ``available_in_file``
        with the file's names, unqualified and in file order; Notation
        entries are filtered out."""
        vfile = Path(workspace) / "qualified_avail.v"
        vfile.write_text(
            "Module Outer.\n"
            "  Definition shallow := 1.\n"
            "  Module Inner.\n"
            "    Theorem deep : True.\n"
            "    Proof. exact I. Qed.\n"
            "  End Inner.\n"
            "End Outer.\n"
            'Notation "x +! y" := (x + y) (at level 50).\n'
            "Definition top := 0.\n"
        )
        result = await run_assumptions(
            name="depe",
            file="qualified_avail.v",
            workspace=str(workspace),
            lifespan_state=lifespan_state,
        )
        assert result["success"] is False
        names = result.get("available_in_file", [])
        assert [n for n in names if n in ("shallow", "deep", "top")] == [
            "shallow",
            "deep",
            "top",
        ]
        assert "x +! y" not in names


# ---------------------------------------------------------------------------
# MCP wrapper tests (no pyrocq required)
# ---------------------------------------------------------------------------


class TestRocqAssumptionsWrapper:
    """Tests for the rocq_assumptions MCP wrapper in server.py."""

    @pytest.mark.asyncio
    async def test_ctx_none_returns_error(self):
        from rocq_mcp.server import rocq_assumptions

        result = await rocq_assumptions(name="foo", file="test.v", ctx=None)
        assert result["success"] is False
        assert "context" in result["error"].lower()

    @pytest.mark.asyncio
    async def test_invalid_workspace_returns_error(self):
        from rocq_mcp.server import rocq_assumptions
        from tests.conftest import _MockContext

        mock_ctx = _MockContext({})
        result = await rocq_assumptions(
            name="foo",
            file="test.v",
            workspace="/nonexistent_rocq_workspace_xyz",
            ctx=mock_ctx,
        )
        assert result["success"] is False

    @pytest.mark.asyncio
    async def test_params_forwarded(self, monkeypatch, tmp_path):
        """Wrapper should forward all params to run_assumptions."""
        from rocq_mcp.server import rocq_assumptions
        from tests.conftest import _MockContext
        import rocq_mcp.server as _server

        captured = {}

        async def mock_run_assumptions(**kwargs):
            captured.update(kwargs)
            return {"success": True, "theorem": "my_thm", "assumptions": []}

        monkeypatch.setattr(_server, "run_assumptions", mock_run_assumptions)
        monkeypatch.setattr(_server, "_validate_workspace", lambda ws: None)

        mock_ctx = _MockContext({"pyrocq_client": None})

        await rocq_assumptions(
            name="my_thm",
            file="proof.v",
            workspace=str(tmp_path),
            ctx=mock_ctx,
        )

        assert captured["name"] == "my_thm"
        assert captured["file"] == "proof.v"
        assert captured["lifespan_state"] is mock_ctx.lifespan_context

    @pytest.mark.asyncio
    async def test_timeout_above_cap_clamped_with_signal(self, monkeypatch, tmp_path):
        """Wrapper clamps an over-cap timeout and echoes ``clamped_timeout``."""
        from rocq_mcp.server import rocq_assumptions
        from tests.conftest import _MockContext
        import rocq_mcp.server as _server

        captured: dict = {}

        async def mock_run_assumptions(**kwargs):
            captured.update(kwargs)
            return {"success": True, "theorem": "my_thm", "assumptions": []}

        monkeypatch.setattr(_server, "run_assumptions", mock_run_assumptions)
        monkeypatch.setattr(_server, "_validate_workspace", lambda ws: None)

        mock_ctx = _MockContext({"pyrocq_client": None})

        result = await rocq_assumptions(
            name="my_thm",
            file="proof.v",
            workspace=str(tmp_path),
            timeout=5000,
            ctx=mock_ctx,
        )

        assert result["clamped_timeout"] == _server.ROCQ_QUERY_TIMEOUT_CAP
        assert captured["timeout"] == float(_server.ROCQ_QUERY_TIMEOUT_CAP)


# ---------------------------------------------------------------------------
# Tests for ``available_in_file`` enrichment on rocq_assumptions failures.
# ---------------------------------------------------------------------------


class TestAssumptionsAvailableInFile:
    """When the assumptions fetch fails (e.g. theorem not found), run_assumptions should
    attach ``available_in_file`` populated by the cached pyrocq.toc lookup.

    These tests mock both ``_fetch_assumptions`` and ``_fetch_available_in_file`` so
    they don't need a real pyrocq.
    """

    @pytest.mark.asyncio
    async def test_failure_attaches_available_in_file(self, monkeypatch):
        """A failed fetch response must be augmented with the
        capped name list returned by ``_fetch_available_in_file``."""
        import rocq_mcp.interactive as _int

        async def mock_fetch(**kwargs):
            return {"success": False, "error": "Reference foo not found."}

        async def mock_fetch_available(**kwargs):
            return {"available_in_file": ["alpha", "foo_bar", "zeta"]}

        monkeypatch.setattr(_int, "_fetch_assumptions", mock_fetch)
        monkeypatch.setattr(_int, "_fetch_available_in_file", mock_fetch_available)

        result = await run_assumptions(
            name="foo",
            file="test.v",
            workspace="/tmp",
            lifespan_state={},
        )

        assert result["success"] is False
        assert result["available_in_file"] == ["alpha", "foo_bar", "zeta"]
        assert "available_in_file_total" not in result

    @pytest.mark.asyncio
    async def test_failure_attaches_total_when_over_limit(self, monkeypatch):
        """The helper's ``available_in_file_total`` propagates."""
        import rocq_mcp.interactive as _int

        async def mock_fetch(**kwargs):
            return {"success": False, "error": "Reference foo not found."}

        async def mock_fetch_available(**kwargs):
            return {
                "available_in_file": ["a", "b", "c"],
                "available_in_file_total": 1234,
            }

        monkeypatch.setattr(_int, "_fetch_assumptions", mock_fetch)
        monkeypatch.setattr(_int, "_fetch_available_in_file", mock_fetch_available)

        result = await run_assumptions(
            name="foo",
            file="test.v",
            workspace="/tmp",
            lifespan_state={},
        )

        assert result["success"] is False
        assert result["available_in_file"] == ["a", "b", "c"]
        assert result["available_in_file_total"] == 1234

    @pytest.mark.asyncio
    async def test_failure_skips_field_when_helper_returns_empty(self, monkeypatch):
        """No symbols → no field; the failure response is otherwise unchanged."""
        import rocq_mcp.interactive as _int

        async def mock_fetch(**kwargs):
            return {"success": False, "error": "Reference foo not found."}

        async def mock_fetch_available(**kwargs):
            return {}

        monkeypatch.setattr(_int, "_fetch_assumptions", mock_fetch)
        monkeypatch.setattr(_int, "_fetch_available_in_file", mock_fetch_available)

        result = await run_assumptions(
            name="foo",
            file="test.v",
            workspace="/tmp",
            lifespan_state={},
        )

        assert result["success"] is False
        assert "available_in_file" not in result

    @pytest.mark.asyncio
    async def test_success_does_not_attach_field(self, monkeypatch):
        """Success path is untouched — ``available_in_file`` only on failures."""
        import rocq_mcp.interactive as _int

        async def mock_fetch(**kwargs):
            return {"success": True, "assumptions": []}

        called = {"count": 0}

        async def mock_fetch_available(**kwargs):
            called["count"] += 1
            return {"available_in_file": ["something"]}

        monkeypatch.setattr(_int, "_fetch_assumptions", mock_fetch)
        monkeypatch.setattr(_int, "_fetch_available_in_file", mock_fetch_available)

        result = await run_assumptions(
            name="thm",
            file="test.v",
            workspace="/tmp",
            lifespan_state={},
        )

        assert result["success"] is True
        assert "available_in_file" not in result
        assert called["count"] == 0

    @pytest.mark.asyncio
    @pytest.mark.parametrize(
        "transport_reason",
        ["timeout", "memory_exhausted", "lock_contended", "unavailable"],
    )
    async def test_transport_failure_skips_enrichment(
        self, monkeypatch, transport_reason
    ):
        """Pyrocq-transport failures must NOT trigger the extra ``pyrocq.toc``
        call — the pyrocq is already stressed/dead, so hammering it with a
        speculative enrichment wastes resources.
        """
        import rocq_mcp.interactive as _int

        async def mock_fetch(**kwargs):
            return {
                "success": False,
                "error": "Pyrocq timed out / lock contended / OOM.",
                "reason": transport_reason,
            }

        called = {"count": 0}

        async def mock_fetch_available(**kwargs):
            called["count"] += 1
            return {"available_in_file": ["should_not_appear"]}

        monkeypatch.setattr(_int, "_fetch_assumptions", mock_fetch)
        monkeypatch.setattr(_int, "_fetch_available_in_file", mock_fetch_available)

        result = await run_assumptions(
            name="foo",
            file="test.v",
            workspace="/tmp",
            lifespan_state={},
        )

        assert result["success"] is False
        assert result["reason"] == transport_reason
        # Crucially: no enrichment fields, no extra pyrocq call.
        assert "available_in_file" not in result
        assert called["count"] == 0

    @pytest.mark.asyncio
    async def test_pyrocq_restarted_crashed_skips_enrichment(self, monkeypatch):
        """``reason="crashed"`` *with* ``pyrocq_restarted: True`` means the
        pyrocq process actually died — skip the extra ``pyrocq.toc`` call.
        (A bare ``reason="crashed"`` without ``pyrocq_restarted`` is a live
        Coq error — typo recovery — and DOES trigger enrichment; that
        path is covered by ``test_typo_failure_records_not_found_reason``.)
        """
        import rocq_mcp.interactive as _int

        async def mock_fetch(**kwargs):
            return {
                "success": False,
                "error": "Pyrocq process died.",
                "reason": "crashed",
                "pyrocq_restarted": True,
            }

        called = {"count": 0}

        async def mock_fetch_available(**kwargs):
            called["count"] += 1
            return {"available_in_file": ["should_not_appear"]}

        monkeypatch.setattr(_int, "_fetch_assumptions", mock_fetch)
        monkeypatch.setattr(_int, "_fetch_available_in_file", mock_fetch_available)

        result = await run_assumptions(
            name="foo",
            file="test.v",
            workspace="/tmp",
            lifespan_state={},
        )

        assert result["success"] is False
        assert result["reason"] == "crashed"
        assert result["pyrocq_restarted"] is True
        assert "available_in_file" not in result
        assert called["count"] == 0

    @pytest.mark.asyncio
    async def test_typo_failure_records_not_found_reason(self, monkeypatch):
        """When the fetch failed on a typo'd theorem name (the file
        IS valid, the name is not), ``run_assumptions`` must override
        the propagated reason to ``"not_found"`` AND record a
        ``rocq_diag``-visible entry under that reason.  Otherwise the
        diagnostic buffer mis-attributes the error to ``"rocq_error"``
        (the generic reason ``_run_with_pyrocq`` sets on Rocq errors).
        """
        from collections import deque
        import rocq_mcp.interactive as _int

        async def mock_fetch(**kwargs):
            return {
                "success": False,
                "error": "Reference fool_bound not found.",
                "reason": "rocq_error",
            }

        async def mock_fetch_available(**kwargs):
            return {"available_in_file": ["alpha", "fuel_bound", "zeta"]}

        monkeypatch.setattr(_int, "_fetch_assumptions", mock_fetch)
        monkeypatch.setattr(_int, "_fetch_available_in_file", mock_fetch_available)

        recent_errors: deque = deque(maxlen=10)
        lifespan_state = _make_lifespan_state()
        lifespan_state["recent_errors"] = recent_errors

        result = await run_assumptions(
            name="fool_bound",
            file="test.v",
            workspace="/tmp",
            lifespan_state=lifespan_state,
        )

        assert result["success"] is False
        # Reason was overridden from "rocq_error" to "not_found".
        assert result["reason"] == "not_found"
        assert result["available_in_file"] == ["alpha", "fuel_bound", "zeta"]

        # rocq_diag would see a not_found entry tagged ``rocq_assumptions``.
        not_found_entries = [
            e
            for e in recent_errors
            if e.get("tool") == "rocq_assumptions" and e.get("reason") == "not_found"
        ]
        assert len(not_found_entries) == 1
        assert "fool_bound" in not_found_entries[0]["message"]

    @pytest.mark.asyncio
    async def test_typo_failure_does_not_record_under_rocq_query(self, monkeypatch):
        """When the not_found re-tag fires, ``rocq_diag`` must show only
        the ``rocq_assumptions/not_found`` entry — the underlying live
        RocqError must NOT also appear as ``rocq_query/crashed``.

        Under the auto_record=False contract, the fetch propagates
        the failure dict without pushing into ``recent_errors``; the
        record happens once here at the ``rocq_assumptions`` layer with
        the right tool / reason attribution.  The mock therefore does
        NOT pre-populate any buffer entry on its own."""
        from collections import deque
        import rocq_mcp.interactive as _int

        async def mock_fetch(**kwargs):
            # auto_record=False contract: the inner call propagates the
            # failure dict but does not touch recent_errors.
            return {
                "success": False,
                "error": "Reference fool_bound not found.",
                "reason": "rocq_error",
            }

        async def mock_fetch_available(**kwargs):
            return {"available_in_file": ["fuel_bound"]}

        monkeypatch.setattr(_int, "_fetch_assumptions", mock_fetch)
        monkeypatch.setattr(_int, "_fetch_available_in_file", mock_fetch_available)

        recent_errors: deque = deque(maxlen=10)
        lifespan_state = _make_lifespan_state()
        lifespan_state["recent_errors"] = recent_errors

        await run_assumptions(
            name="fool_bound",
            file="test.v",
            workspace="/tmp",
            lifespan_state=lifespan_state,
        )

        # Buffer must contain exactly ONE entry — the re-tagged
        # rocq_assumptions/not_found.  No transient rocq_query entry.
        assert len(recent_errors) == 1
        only = recent_errors[0]
        assert only["tool"] == "rocq_assumptions"
        assert only["reason"] == "not_found"

    @pytest.mark.asyncio
    async def test_typo_failure_no_double_record_when_reason_already_not_found(
        self, monkeypatch
    ):
        """If a future caller already set ``reason="not_found"`` (e.g.
        the fetch learned to do its own classification), we must NOT
        double-record into the recent_errors buffer.  Idempotency check.
        """
        from collections import deque
        import rocq_mcp.interactive as _int

        async def mock_fetch(**kwargs):
            return {
                "success": False,
                "error": "Reference foo not found.",
                "reason": "not_found",
            }

        async def mock_fetch_available(**kwargs):
            return {"available_in_file": ["alpha", "foo_bar"]}

        monkeypatch.setattr(_int, "_fetch_assumptions", mock_fetch)
        monkeypatch.setattr(_int, "_fetch_available_in_file", mock_fetch_available)

        recent_errors: deque = deque(maxlen=10)
        lifespan_state = _make_lifespan_state()
        lifespan_state["recent_errors"] = recent_errors

        result = await run_assumptions(
            name="foo",
            file="test.v",
            workspace="/tmp",
            lifespan_state=lifespan_state,
        )

        assert result["reason"] == "not_found"
        # No spurious extra record because reason was already "not_found".
        not_found_entries = [
            e
            for e in recent_errors
            if e.get("tool") == "rocq_assumptions" and e.get("reason") == "not_found"
        ]
        assert len(not_found_entries) == 0
