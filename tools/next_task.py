#!/usr/bin/env python3
"""State machine over state/TASKS.md.
## T2.4 | status: TODO | prio: 2 | deps: T2.1,T2.3 | kind: lean | frozen: yes
stmt: A.b, C.d   accept: ...
Flags: --count-done, --all-done, --only-blocked (exit codes). A second pass over BLOCKED(proof) starts when no TODO is ready."""
import re, sys
from pathlib import Path

HEAD = re.compile(r"^## (\S+) \| status: (TODO|DONE|BLOCKED\([\w-]+\)) \| prio: (\d+) \| deps: (\S+) \| kind: (\w+) \| frozen: (yes|no)$")


def parse(text):
    ts = []
    for block in re.split(r"^(?=## )", text, flags=re.M)[1:]:
        m = HEAD.match(block.splitlines()[0])
        if not m: sys.exit(f"malformed header: {block.splitlines()[0]}")
        s = re.search(r"^stmt: (.*?)(?:\s{2,}accept:|$)", block, re.M)
        ts.append(dict(id=m[1], status=m[2], prio=int(m[3]), deps=[] if m[4] == "-" else m[4].split(","), kind=m[5],
                       frozen=m[6] == "yes", stmts=[x.strip() for x in s[1].split(",")] if s else [], body=block))
    ids = [t["id"] for t in ts]
    if len(set(ids)) != len(ids): sys.exit("duplicate task id")
    for t in ts:
        if set(t["deps"]) - set(ids): sys.exit(f"{t['id']}: unknown deps {set(t['deps']) - set(ids)}")
    return ts


def ready(ts):
    done = {t["id"] for t in ts if t["status"] == "DONE"}
    ok = lambda st: sorted((t for t in ts if t["status"] == st and set(t["deps"]) <= done), key=lambda t: t["prio"])
    return ok("TODO") or ok("BLOCKED(proof)")


if __name__ == "__main__":
    ts = parse((Path(__file__).resolve().parents[1] / "state/TASKS.md").read_text()); a = sys.argv[1:]
    if a == ["--count-done"]: print(sum(t["status"] == "DONE" for t in ts))
    elif a == ["--all-done"]: sys.exit(not all(t["status"] == "DONE" for t in ts))
    elif a == ["--only-blocked"]: sys.exit(bool(ready(ts)))
    else: print(ready(ts)[0]["body"].strip() if ready(ts) else "NONE")
