"""Unit tests for analysis/fc_look.py (FC_PREREG §5 DECISION procedure).

Every test replaces the FC0 commit hash by a fake one, so no test computes a DECISION sample of the real looks."""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "analysis"))
import fc_look  # noqa: E402

FAKE = "0123456789abcdef0123456789abcdef01234567"


@pytest.fixture(autouse=True)
def fake_fc0(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(fc_look, "fc0_sha", lambda: FAKE)


def test_seed_and_stream() -> None:
    h = hashlib.sha256((FAKE + "FC-look" + "2").encode()).hexdigest()
    assert fc_look.h_look(2) == h
    assert fc_look.look_stream(2) == 1_000_000 + int(h[:8], 16)


def test_clean_set_istar56() -> None:
    assert list(fc_look.clean_set(0)) == list(range(1, 57))           # s0 late 57-62
    assert list(fc_look.clean_set(1)) == list(range(1, 57))           # s1 late 62
    assert 55 not in fc_look.clean_set(2)                             # s2 late 55-62


def test_positions_match_every_reading() -> None:
    h = fc_look.h_look(1)
    for seed in (0, 1):
        p = fc_look.positions(1, seed, 500)
        g = np.random.default_rng(int(h[8:24], 16) + seed)
        q = np.array([g.integers(1, 57) for _ in range(500)])         # per document, uniform on 1 .. 56
        assert (p == q).all() and p.min() >= 1 and p.max() <= 56


def test_cp_lower() -> None:
    from statsmodels.stats.proportion import proportion_confint
    assert fc_look.cp_lower(0, 10, 0.01) == 0.0
    assert fc_look.cp_lower(100, 100, 0.01) == pytest.approx(0.01 ** (1 / 100), rel=1e-12)
    for k, n, a in [(8930, 10000, 0.01), (268, 300, 0.01), (9000, 10000, 0.025)]:
        two = proportion_confint(k, n, alpha=2 * a, method="beta")[0]  # one-sided level a = two-sided level 2a
        assert fc_look.cp_lower(k, n, a) == pytest.approx(two, rel=1e-12)


def test_sample_sha_depends_on_everything() -> None:
    X = np.zeros((3, 63), int)
    p = np.array([1, 2, 3])
    s = fc_look.sample_sha(1, 0, 7, 56, X, p)
    assert s != fc_look.sample_sha(1, 1, 7, 56, X, p)
    assert s != fc_look.sample_sha(1, 0, 7, 56, X, np.array([1, 2, 4]))
    X2 = X.copy(); X2[2, 5] = 1
    assert s != fc_look.sample_sha(1, 0, 7, 56, X2, p)


def test_ledger_written_before_E(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    led = tmp_path / "ledger.jsonl"
    monkeypatch.setattr(fc_look, "LEDGER", led)
    monkeypatch.setattr(fc_look, "N_DEC", 5)
    monkeypatch.setattr(fc_look, "ROOT", tmp_path)
    (tmp_path / "results").mkdir()
    monkeypatch.setattr(fc_look, "head", lambda: "c0ffee")
    monkeypatch.setattr(fc_look, "docs", lambda seed, stream, n: np.full((n, 63), seed, int))
    monkeypatch.setattr(fc_look, "clean_set", lambda seed, istar=56: np.arange(1, 57))
    seen: list[list[dict[str, Any]]] = []

    def fake_eval(seed: int, X: np.ndarray, pos: np.ndarray, jobs: int, log: Any) -> dict[str, Any]:
        rows = [json.loads(x) for x in led.read_text().splitlines()]
        seen.append(rows)
        assert rows[0]["event"] == "istar" and rows[0]["istar"] == 56
        assert rows[-1]["event"] in ("draw", "rerun") and rows[-1]["seed"] == seed
        return dict(n=len(pos), covered=len(pos), coverage=1.0, violations=0, fallback_rate=0.0)
    monkeypatch.setattr(fc_look, "evaluate", fake_eval)
    monkeypatch.setattr(sys, "argv", ["fc_look.py", "--look", "1", "--seeds", "0", "1"])
    fc_look.main()
    rows = [json.loads(x) for x in led.read_text().splitlines()]
    assert [r["event"] for r in rows] == ["istar", "draw", "draw"] and len(seen) == 2
    fc_look.main()                                                    # identical rerun: logged, not redrawn
    rows = [json.loads(x) for x in led.read_text().splitlines()]
    assert [r["event"] for r in rows] == ["istar", "draw", "draw", "rerun", "rerun"]
    assert rows[1]["sample_sha256"] == rows[3]["sample_sha256"]
    res = json.loads((tmp_path / "results/fc-look1-s01.json").read_text())
    assert res["GO"] is False and res["alpha"] == 0.01 and res["istar"] == 56     # n = 5: CP lower 0.398 < 0.80
    assert res["seeds"]["0"]["cp_lower"] == pytest.approx(0.01 ** (1 / 5))


def test_changed_sample_is_refused(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    led = tmp_path / "ledger.jsonl"
    led.write_text(json.dumps({"look": 1, "event": "istar", "istar": 56}) + "\n" +
                   json.dumps({"look": 1, "seed": 0, "event": "draw", "sample_sha256": "x"}) + "\n")
    monkeypatch.setattr(fc_look, "LEDGER", led)
    monkeypatch.setattr(fc_look, "N_DEC", 5)
    monkeypatch.setattr(fc_look, "head", lambda: "c0ffee")
    monkeypatch.setattr(fc_look, "docs", lambda seed, stream, n: np.zeros((n, 63), int))
    monkeypatch.setattr(fc_look, "evaluate", lambda *a: pytest.fail("E evaluated on a changed sample"))
    monkeypatch.setattr(sys, "argv", ["fc_look.py", "--look", "1", "--seeds", "0"])
    with pytest.raises(AssertionError):
        fc_look.main()
