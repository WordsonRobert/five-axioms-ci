"""FC7 audit on GitHub runners (.github/workflows/fc7-audit.yml): module lists, context lists and the final summary.

  fc7_ci.py fc6-generic SEED          generic (non-seed) imports of the seed's FC6 tree: built with `lake build`
  fc6-levels SEED                     the seed's FC6 modules (closure of T<s>.{ETab,GTab,EDef,EInst}, minus those four),
                                      one line per import level (compiled level by level with `lean -o`, 2 at a time)
  fc7-generic                         the FC7 generic modules FiveAxioms.FC.K* (built with `lake build`)
  contexts MODE SEED SHARD NSHARDS    the context arguments of this shard: MODE look1 -> "--look 1 --doc d" for the FC7
                                      audit documents (analysis/fc_look.audit_docs); MODE diag -> "--stream8 d" for DIAG_DOCS
  summary OUTDIR MODE                 check every context of MODE for both seeds (E1 .. E<I*> present with standard axioms,
                                      Lean statement value = mirror value) and write OUTDIR/fc7-audit-summary.json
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


def contexts(mode: str, seed: int, shard: int, nsh: int) -> list[str]:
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


def summary(out: Path, mode: str) -> None:
    rd = ROOT / "results/explain/fc7-ctx"
    std = "[propext, Classical.choice, Quot.sound]"
    res: dict[str, object] = {"mode": mode, "istar": ISTAR, "seeds": {}}
    ok_all = True
    for s in (0, 1):
        rows = []
        for arg in contexts(mode, s, 0, 1):
            tag = tag_of(arg)
            stem = tag if s == 0 else f"t{s}-{tag}"
            js, lt = rd / f"{stem}.json", rd / f"{stem}-lean.txt"
            r: dict[str, object] = {"tag": tag, "json": js.exists(), "lean": lt.exists()}
            if js.exists() and lt.exists():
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
                    stmt_ok.append(val_ok and m.group(2) == std)
                    E = bfb if v is None else min(Fraction(v, 2 ** 64), bfb)
                    assert [str(E.numerator), str(E.denominator)] == J["E"][str(i)]
                r.update(imax=J["imax"], positions_ok=sum(stmt_ok), fallback=J.get("fallback", []), doc=J["doc"],
                         stream=J["stream"], errors=bool(re.search(r"error|sorryAx", txt)))
                r["ok"] = J["imax"] == ISTAR and all(stmt_ok) and not r["errors"]
            else:
                r["ok"] = False
            ok_all = ok_all and bool(r["ok"])
            rows.append(r)
        res["seeds"][str(s)] = {"contexts": len(rows), "ok": sum(bool(r["ok"]) for r in rows), "rows": rows}
    res["ALL_OK"] = ok_all
    (out / "fc7-audit-summary.json").write_text(json.dumps(res, indent=1))
    print(json.dumps({s: {k: v for k, v in d.items() if k != "rows"} for s, d in res["seeds"].items()}), "ALL_OK", ok_all)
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
        summary(Path(a[1]), a[2])
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
