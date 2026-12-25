import importlib.util, json, subprocess, sys
from pathlib import Path
import pytest
R = Path(__file__).resolve().parents[2]


def load(p):
    s = importlib.util.spec_from_file_location(Path(p).stem, R / p); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m


def hook(tool, **ti):
    r = subprocess.run([sys.executable, R / "tools/hooks/guard.py"], input=json.dumps(dict(tool_name=tool, tool_input=ti, cwd=str(R))), text=True, capture_output=True)
    return r.returncode


@pytest.mark.parametrize("c", [
    "echo x > lean/Challenge.lean", "sed -i s/a/b/ prereg/PLAN.md", "rm -rf prereg", "cd lean && rm Challenge.lean",
    "cat a >> tests/locked/t.py", "cp x tools/gates/forbidden.py", "chmod +w lean/comparator.json", "rm -rf tools",
    "git push", "pytest -k foo", "echo x > lean/FiveAxioms/Defs.lean", "git push --force", "git push origin +main", "git commit --amend -m x", "git reset --hard HEAD~1", "git tag -f green",
    "python -c \"open('prereg/PLAN.md','w')\"", "git checkout HEAD -- lean/Challenge.lean", "cat /etc/fiveax/FROZEN.sha256",
    "tee lean/Challenge.lean < x", "X=1 mv CLAUDE.md y", "true\nrm Makefile"])
def test_bash_blocked(c): assert hook("Bash", command=c) == 2


@pytest.mark.parametrize("c", [
    "cat lean/Challenge.lean", "git diff prereg/PLAN.md | head", "make gates 2>&1 | tail -5", "git add -A && git commit -m 'T: x'",
    "lake build", "echo x > lean/FiveAxioms/WIP/A.lean", "grep -n foo prereg/PLAN.md 2>/dev/null"])
def test_bash_allowed(c): assert hook("Bash", command=c) == 0


def test_edits():
    assert hook("Edit", file_path=str(R / "lean/Challenge.lean")) == 2
    assert hook("Write", file_path=str(R / "prereg/new.md")) == 2
    assert hook("Write", file_path=str(R / "lean/../prereg/new.md")) == 2
    assert hook("Write", file_path=str(R / "fiveax/new.py")) == 0
    assert hook("Write") == 2


def test_crash_is_not_success():
    r = subprocess.run([sys.executable, R / "tools/hooks/guard.py"], input="not json", text=True, capture_output=True)
    assert r.returncode not in (0,)  # onFailure=block turns this into a deny


def test_forbidden_scanner():
    f = load("tools/gates/forbidden.py")
    for bad in ["axiom foo : False", "  by native_decide", "@[implemented_by x]", "theorem a : 1=1 := by sorry", "decide +native",
                "set_option debug.skipKernelTC true", "Lean.ofReduceBool", "partial def f", "#eval 1", "Lean.Elab.Command.run_cmd"]:
        assert list(f.scan(bad)), bad
    for ok in ["-- sorry", "/- axiom /- nested sorry -/ sorry -/ theorem x : True := trivial", 'def s := "sorry"',
               "theorem axiomatic : True := trivial", "hasFDerivAt_partial_foo", "decide +kernel"]:
        assert not list(f.scan(ok)), ok
    assert not list(f.scan("by sorry", True)) and list(f.scan("axiom x : False", True))


def test_next_task():
    n = load("tools/next_task.py"); h = lambda i, s, p, d: f"## {i} | status: {s} | prio: {p} | deps: {d} | kind: lean | frozen: yes\nstmt: X.{i}, Y   accept: z\n"
    t = h("A", "DONE", 1, "-") + h("B", "TODO", 2, "A") + h("C", "TODO", 1, "B") + h("D", "BLOCKED(human)", 0, "-")
    assert n.ready(n.parse(t))[0]["id"] == "B" and n.parse(t)[0]["stmts"] == ["X.A", "Y"]
    assert n.ready(n.parse(t.replace("TODO", "DONE"))) == []
    for bad in (h("A", "TODO", 1, "ZZ"), "## A | TODO\n", h("A", "DONE", 1, "-") * 2):
        with pytest.raises(SystemExit): n.parse(bad)


def test_coupled_l2_and_sgd_arm():
    import numpy as np, torch
    from fiveax.train.trainer import TrainConfig, train
    x = np.random.default_rng(0).integers(0, 5, (8, 9))
    a = train(TrainConfig(steps=3, batch=4, d=8, layers=1, optimizer="sgd", lr=0.1, l2=0.0), x, 5).model
    b = train(TrainConfig(steps=3, batch=4, d=8, layers=1, optimizer="sgd", lr=0.1, l2=0.5), x, 5).model
    # one SGD step on the L2 term alone shrinks by (1 - lr*l2); the CE part is identical at step 0
    c0 = train(TrainConfig(steps=0, batch=4, d=8, layers=1), x, 5).model
    a1 = train(TrainConfig(steps=1, batch=4, d=8, layers=1, optimizer="sgd", lr=0.1), x, 5).model
    b1 = train(TrainConfig(steps=1, batch=4, d=8, layers=1, optimizer="sgd", lr=0.1, l2=0.5), x, 5).model
    for (n, p0), p, q in zip(c0.named_parameters(), a1.parameters(), b1.parameters()):
        assert torch.allclose(q, p - 0.1 * 0.5 * p0, atol=1e-6), n
    assert any(not torch.equal(p, q) for p, q in zip(a.parameters(), b.parameters()))
    try:
        train(TrainConfig(steps=1, optimizer="sgd", weight_decay=0.1), x, 5); raise AssertionError
    except ValueError:
        pass
