"""FC7 audit on GitHub runners (.github/workflows/fc7-audit.yml): module lists, context lists and the final summary.

  fc7_ci.py fc6-generic SEED          generic (non-seed) imports of the seed's FC6 tree: built with `lake build`
  fc6-levels SEED                     the seed's FC6 modules (closure of T<s>.{ETab,GTab,EDef,EInst}, minus those four),
                                      one line per import level (compiled level by level with `lean -o`, 2 at a time)
  fc7-generic                         the FC7 generic modules FiveAxioms.FC.K* (built with `lake build`)
  contexts MODE SEED SHARD NSHARDS    the context arguments of this shard: MODE look1 -> "--look 1 --doc d" for the FC7
                                      audit documents (analysis/fc_look.audit_docs); MODE diag -> "--stream8 d" for DIAG_DOCS
  summary OUTDIR MODE EVID RUNID [AUDIT_RUNID]  check this run's evidence only (EVID: the directory the run's artifacts were downloaded
                                      into; nothing committed is read): per seed the FC6 (and, for diag/look1, FC7) audits
                                      stamped with AUDIT_RUNID (the prep run when look1 reuses its trees;
                                      default RUNID), and for diag/look1 every context (E1 .. E<I*> with standard axioms,
                                      Lean statement value = mirror value). Missing evidence is listed and fails the summary.
  plan OUTDIR MODE                    the split build (FC-CI-SPLIT): per seed the module DAG of the stages of MODE (diag, look1:
                                      FC6 + FC7 seed trees of seeds 0, 1; conf: FC6 trees of seeds 2, 3, 4), cut into waves of
                                      dependency levels; small consecutive levels share one job, large levels are split into
                                      shards of about SHARD_S local CPU-seconds. Writes OUTDIR/s<seed>-w<w>-k<k>.txt (one level
                                      per line) and OUTDIR/plan.json; prints GitHub outputs (matrix per wave).
  modules SEED FC7                    every module of the seed's planned trees (the audit checks each was compiled)
  generic MODE                        the generic modules of MODE's trees (built once with `lake build` in the plan job)
"""
from __future__ import annotations

import json
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
sys.path.insert(0, str(ROOT / "analysis"))
DIAG_DOCS = [3, 18]          # DIAGNOSTICS dry run: stream-8 docs (seed 0 doc 18 has a fallback at position 24)
ISTAR = 56


def imports(mod: str) -> list[str] | None:
    p = LEAN / (mod.replace(".", "/") + ".lean")
    if not p.exists():
        return None
    return re.findall(r"^import\s+(\S+)", p.read_text(), re.M)


def fc6_closure(seed: int) -> tuple[dict[str, list[str]], set[str]]:
    pre = f"FiveAxioms.FC.T{seed}."
    roots = [pre + a for a in ("ETab", "GTab", "EDef", "EInst")]
    local: dict[str, list[str]] = {}
    generic: set[str] = set()
    st = list(roots)
    while st:
        m = st.pop()
        if m in local:
            continue
        im = imports(m) or []
        local[m] = [x for x in im if x.startswith(pre)]
        generic |= {x for x in im if not x.startswith(pre) and x.startswith("FiveAxioms.")}
        st += local[m]
    for r in roots:
        local.pop(r)
    return {m: [x for x in d if x in local] for m, d in local.items()}, generic


def levels(g: dict[str, list[str]]) -> list[list[str]]:
    lev: dict[str, int] = {}

    def L(m: str) -> int:
        if m not in lev:
            lev[m] = 0 if not g[m] else 1 + max(L(x) for x in g[m])
        return lev[m]
    for m in g:
        L(m)
    return [sorted(m for m in g if lev[m] == k) for k in range(max(lev.values()) + 1)]


FC7_ROOTS = ("DLit", "KW", "A.Agg", "A.VAgg", "A.DT", "KW2")
MODE_SEEDS = {"diag": (0, 1), "look1": (0, 1), "conf": (2, 3, 4)}
MAX_WAVES = 24          # generic waves (FC-CI-SPLIT-2) + seed waves; must match NW of the workflow
SHARD_S = 1200          # target local CPU-seconds per shard (local and GitHub runner speed measured equal: FC-CI-SPLIT)
MERGE_S = 1800          # consecutive levels are merged into one single-job wave while their total stays below this
MAX_SHARDS = 48
# local compile seconds per module family (PROGRESS: FC6 tables, FC7 atom/D/V stages; FC-CI-SPLIT measurements), padded x1.5
COST = [(r"\.H_\w+_\d$|\.V_\w+_\d$", 35), (r"\.(R|NX)_\d+$", 70), (r"\.(E|EZ|ES|ESab|EM)_\d+$", 75),
        (r"\.G\w*_\d+$", 180), (r"\.P_\d+$", 90), (r"\.A\.Q\d+$", 240), (r"\.A\.V\d+$", 240), (r"\.A\.L\d+$", 30),
        (r"\.A\.Agg(Q|S\d)?$", 260), (r"\.A\.D_(nPR|sR|nEt)$", 600), (r"\.A\.D_\w+_\d+$", 200), (r"\.A\.D_", 80),
        (r"\.(KW|KW2)$", 120), (r"\.DLit$", 600)]
SERIAL = re.compile(r"\.A\.D_(nRa|nPR|sR|nEt)")   # up to 6.2 GB each: compiled one at a time (as fc7_ctx.sh does)


GENERIC_COST = [(r"^FiveAxioms\.A8\.(S\d+\.)?Data$", 1300), (r"^FiveAxioms\.(Defs|FC\.Kron|FC\.KVec)$", 120)]
# FC-CI-SPLIT-2: generic modules, local seconds x 1.5 (measured 2026-12-26 on the pushed commit: A8 data 845-847 s, Defs 79 s,
# KVec 78 s, Kron 67 s, every other generic module <= 20 s)


def cost(m: str) -> int:
    for pat, c in COST:
        if re.search(pat, m):
            return c
    if not re.search(r"\.FC\.T\d+\.", m):          # a generic module
        for pat, c in GENERIC_COST:
            if re.search(pat, m):
                return c
        return 30
    return 180


def stage_graph(seed: int, fc7: bool) -> tuple[dict[str, list[str]], set[str]]:
    """Module DAG of the seed's FC6 tree with its aggregates (ETab, GTab, EDef, EInst), plus the FC7 seed stages."""
    pre = f"FiveAxioms.FC.T{seed}."
    roots = [pre + a for a in ("ETab", "GTab", "EDef", "EInst")] + ([pre + a for a in FC7_ROOTS] if fc7 else [])
    local: dict[str, list[str]] = {}
    generic: set[str] = set()
    st = list(roots)
    while st:
        m = st.pop()
        if m in local:
            continue
        im = imports(m)
        if im is None:
            raise SystemExit(f"plan: {m} has no source (run the generators first)")
        local[m] = [x for x in im if x.startswith(pre)]
        generic |= {x for x in im if not x.startswith(pre) and x.startswith("FiveAxioms.")}
        st += local[m]
    return local, generic


def generic_mods(mode: str) -> list[str]:
    fc7 = mode != "conf"
    g: set[str] = set()
    for s in MODE_SEEDS[mode]:
        g |= stage_graph(s, fc7)[1]
    if fc7:
        g |= {f"FiveAxioms.FC.{p.stem}" for p in (LEAN / "FiveAxioms/FC").glob("K*.lean")}
    return sorted(g)


def generic_graph(mode: str) -> dict[str, list[str]]:
    """FC-CI-SPLIT-2: DAG of every FiveAxioms module the seed trees import (the closure of generic_mods), compiled in
    planned waves like the seed modules instead of one `lake build` in the plan job (run 51941684243: the plan job
    reached its 120-minute limit there, before uploading the plan)."""
    g: dict[str, list[str]] = {}
    st = generic_mods(mode)
    while st:
        m = st.pop()
        if m in g:
            continue
        im = imports(m)
        if im is None:
            raise SystemExit(f"plan: generic module {m} has no source")
        g[m] = [x for x in im if x.startswith("FiveAxioms.")]
        st += g[m]
    return g


def waves_of(g: dict[str, list[str]]) -> list[list[list[list[str]]]]:
    """waves -> shards -> levels -> modules. Every dependency of a wave lies in an earlier wave."""
    out: list[list[list[list[str]]]] = []
    cur: list[list[str]] = []
    cur_c = 0
    for L in levels(g):
        c = sum(cost(m) for m in L)
        if c <= MERGE_S and cur_c + c <= MERGE_S:
            cur.append(L)
            cur_c += c
            continue
        if cur:
            out.append([cur])
        cur, cur_c = [], 0
        if c <= MERGE_S:
            cur, cur_c = [L], c
            continue
        n = min(MAX_SHARDS, -(-c // SHARD_S))
        bins: list[list[str]] = [[] for _ in range(n)]
        load = [0] * n
        for m in sorted(L, key=lambda x: (-cost(x), x)):      # longest first onto the least-loaded shard
            k = load.index(min(load))
            bins[k].append(m)
            load[k] += cost(m)
        out.append([[sorted(b)] for b in bins if b])
    if cur:
        out.append([cur])
    return out


def plan(outdir: Path, mode: str) -> None:
    outdir.mkdir(parents=True, exist_ok=True)
    fc7 = mode != "conf"
    info: dict[str, object] = {"mode": mode, "seeds": list(MODE_SEEDS[mode]), "fc7": fc7, "waves": {}, "modules": {}}
    per_wave: list[list[dict[str, object]]] = [[] for _ in range(MAX_WAVES)]
    G = waves_of(generic_graph(mode))
    off = len(G)
    info["generic_modules"] = sorted(generic_graph(mode))
    info["generic_waves"] = [[sum(cost(m) for L in sh for m in L) for sh in w] for w in G]
    for w, shards in enumerate(G):
        for k, sh in enumerate(shards):
            (outdir / f"sg-w{w}-k{k}.txt").write_text("".join(" ".join(L) + "\n" for L in sh))
            per_wave[w].append({"seed": "g", "shard": k})
    for s in MODE_SEEDS[mode]:
        g, _ = stage_graph(s, fc7)
        W = waves_of(g)
        if off + len(W) > MAX_WAVES:
            raise SystemExit(f"plan: {off} generic + {len(W)} seed-{s} waves > MAX_WAVES {MAX_WAVES}")
        info["modules"][str(s)] = sorted(g)                          # type: ignore[index]
        info["waves"][str(s)] = [[sum(cost(m) for L in sh for m in L) for sh in w] for w in W]  # type: ignore[index]
        for w0, shards in enumerate(W):
            w = off + w0
            for k, sh in enumerate(shards):
                (outdir / f"s{s}-w{w}-k{k}.txt").write_text("".join(" ".join(L) + "\n" for L in sh))
                per_wave[w].append({"seed": s, "shard": k})
    (outdir / "plan.json").write_text(json.dumps(info, indent=1))
    for w in range(MAX_WAVES):
        print(f"w{w}={json.dumps({'include': per_wave[w]}, separators=(',', ':'))}")
        print(f"n{w}={len(per_wave[w])}")
    print(f"seeds={json.dumps(list(MODE_SEEDS[mode]))}")


def contexts(mode: str, seed: int, shard: int, nsh: int) -> list[str]:
    if mode == "conf":
        return []
    if mode == "look1":
        import fc_look
        items = [f"--look 1 --doc {d}" for d in fc_look.audit_docs(1)]
    elif mode == "diag":
        items = [f"--stream8 {d}" for d in DIAG_DOCS]
    else:
        raise SystemExit(f"unknown mode {mode}")
    return items[shard::nsh]


def tag_of(arg: str) -> str:
    a = arg.split()
    return f"L{a[1]}d{a[3]}" if a[0] == "--look" else f"s8d{a[1]}"


FC6_AUDIT = ("fc5_s{s}", "fc5m_s{s}", "hyp{s}", "R_sound", "P_sound", "E_sound", "gramA", "gramV", "gram1", "gramQ1", "gramQV")
FC7_AUDIT = ("DLit.DL_eq", "A.t_qtok", "A.t_qpos", "A.t_atomsOK", "A.hV")
STD = "[propext, Classical.choice, Quot.sound]"


def audit_ok(path: Path, seed: int, names: tuple[str, ...], runid: str) -> tuple[bool, str]:
    """An audit file written by this run (`fc7_ci.sh audit`): stamped with RUNID, every name standard axioms only."""
    if not path.exists():
        return False, f"MISSING {path.name} (no evidence from this run)"
    txt = path.read_text()
    first = txt.splitlines()[0] if txt else ""
    if f"run {runid}" not in first:
        return False, f"{path.name}: not stamped with run {runid} (first line: {first!r})"
    if re.search(r"error|sorryAx", txt):
        return False, f"{path.name}: error or sorryAx in the audit"
    bad = [n for n in names if f"'FiveAxioms.FC.T{seed}.{n.format(s=seed)}' depends on axioms: {STD}" not in txt]
    return (not bad), ("ok" if not bad else f"{path.name}: not standard or absent: {bad}")


def summary(out: Path, mode: str, evid: Path, runid: str, audit_runid: str) -> None:
    rd = evid / "ctx" / "fc7-ctx"
    res: dict[str, object] = {"mode": mode, "istar": ISTAR, "run_id": runid, "audit_run_id": audit_runid, "seeds": {}, "missing": []}
    missing: list[str] = res["missing"]                                  # type: ignore[assignment]
    ok_all = True
    for s in MODE_SEEDS[mode]:
        seed_res: dict[str, object] = {}
        a6 = audit_ok(evid / "audit" / f"fc6-certs-s{s}.txt", s, FC6_AUDIT, audit_runid)
        seed_res["fc6_audit"] = a6[1]
        ok = a6[0]
        if not a6[0]:
            missing.append(f"seed {s}: {a6[1]}")
        if mode != "conf":
            a7 = audit_ok(evid / "audit" / f"fc7-certs-s{s}.txt", s, FC7_AUDIT, audit_runid)
            seed_res["fc7_audit"] = a7[1]
            ok = ok and a7[0]
            if not a7[0]:
                missing.append(f"seed {s}: {a7[1]}")
            rows = []
            for arg in contexts(mode, s, 0, 1):
                tag = tag_of(arg)
                stem = tag if s == 0 else f"t{s}-{tag}"
                js, lt, rn = rd / f"{stem}.json", rd / f"{stem}-lean.txt", rd / f"{stem}.run"
                r: dict[str, object] = {"tag": tag, "json": js.exists(), "lean": lt.exists(),
                                        "this_run": rn.exists() and rn.read_text().strip() == runid}
                if js.exists() and lt.exists() and r["this_run"]:
                    J = json.loads(js.read_text())
                    txt = lt.read_text()
                    bfb = Fraction(int(J["Bfb"][0]), int(J["Bfb"][1]))
                    stmt_ok = []
                    for i in range(1, ISTAR + 1):
                        v = J["epos"].get(str(i))
                        m = re.search(rf"FiveAxioms\.FC\.T{s}\.C\.X{tag}\.E{i} :(.*?)'FiveAxioms\.FC\.T{s}\.C\.X{tag}\.E{i}' depends on axioms: (\[[^\]]*\])",
                                      txt, re.S)
                        if m is None:
                            stmt_ok.append(False)
                            continue
                        rhs = m.group(1).split("=", 1)[-1]
                        if v is None:
                            val_ok = "min" not in rhs and "Bfb" in rhs
                        else:
                            nums = re.findall(r"↑\(?(-?\d+)\)? / 2 \^ 64", rhs)
                            val_ok = nums == [str(v)]
                        stmt_ok.append(val_ok and m.group(2) == STD)
                        E = bfb if v is None else min(Fraction(v, 2 ** 64), bfb)
                        assert [str(E.numerator), str(E.denominator)] == J["E"][str(i)]
                    r.update(imax=J["imax"], positions_ok=sum(stmt_ok), fallback=J.get("fallback", []), doc=J["doc"],
                             stream=J["stream"], errors=bool(re.search(r"error|sorryAx", txt)))
                    r["ok"] = J["imax"] == ISTAR and all(stmt_ok) and not r["errors"]
                else:
                    r["ok"] = False
                    missing.append(f"seed {s} context {tag}: no evidence from this run (json {js.exists()}, lean {lt.exists()}, "
                                   f"run stamp {r['this_run']})")
                ok = ok and bool(r["ok"])
                rows.append(r)
            seed_res.update(contexts=len(rows), contexts_ok=sum(bool(r["ok"]) for r in rows), rows=rows)
        seed_res["ok"] = ok
        ok_all = ok_all and ok
        res["seeds"][str(s)] = seed_res                                  # type: ignore[index]
    res["ALL_OK"] = ok_all
    (out / "fc7-audit-summary.json").write_text(json.dumps(res, indent=1))
    print(json.dumps({s: {k: v for k, v in d.items() if k != "rows"} for s, d in res["seeds"].items()}))  # type: ignore[union-attr]
    for m in missing:
        print("MISSING EVIDENCE:", m)
    print("ALL_OK", ok_all)
    if not ok_all:
        raise SystemExit(1)


def main() -> None:
    a = sys.argv[1:]
    if a[0] == "fc6-generic":
        print("\n".join(sorted(fc6_closure(int(a[1]))[1])))
    elif a[0] == "fc6-levels":
        for lv in levels(fc6_closure(int(a[1]))[0]):
            print(" ".join(lv))
    elif a[0] == "fc7-generic":
        print("\n".join(sorted(f"FiveAxioms.FC.{p.stem}" for p in (LEAN / "FiveAxioms/FC").glob("K*.lean"))))
    elif a[0] == "contexts":
        print("\n".join(contexts(a[1], int(a[2]), int(a[3]), int(a[4]))))
    elif a[0] == "summary":
        summary(Path(a[1]), a[2], Path(a[3]), a[4], a[5] if len(a) > 5 and a[5] else a[4])
    elif a[0] == "plan":
        plan(Path(a[1]), a[2])
    elif a[0] == "modules":
        print("\n".join(sorted(stage_graph(int(a[1]), a[2] == "1")[0])))
    elif a[0] == "generic":
        print("\n".join(generic_mods(a[1])))
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
