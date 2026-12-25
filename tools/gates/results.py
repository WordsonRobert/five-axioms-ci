#!/usr/bin/env python3
"""G12/G13: every results dir comes from committed code; held-out runs descend from prereg-v1 and postdate it."""
import json, subprocess, sys
from pathlib import Path
R = Path(__file__).resolve().parents[2]; bad = []; git = lambda *a: subprocess.run(["git", *a], cwd=R, capture_output=True, text=True); n = 0
for cfg in sorted((R / "results").glob("*/config.yaml")):
    d = cfg.parent; n += 1
    if not all((d / f).exists() for f in ("git_sha", "env.json", "metrics.json")): bad.append(f"{d.name}: incomplete"); continue
    sha = (d / "git_sha").read_text().strip()
    if git("merge-base", "--is-ancestor", sha, "HEAD").returncode: bad.append(f"{d.name}: {sha[:8]} not in history")
    split = next(l.split(":")[1].strip() for l in cfg.read_text().splitlines() if l.startswith("split:"))
    if split in {"test", "loo", "ladder"}:
        t = git("log", "-1", "--format=%ct", "prereg-v1").stdout.strip()
        if not t or git("merge-base", "--is-ancestor", "prereg-v1", sha).returncode or json.loads((d / "env.json").read_text())["started"] < float(t):
            bad.append(f"{d.name}: held-out run does not descend from prereg-v1")
sys.exit("FAIL G12/13:\n" + "\n".join(bad)) if bad else print(f"OK G12/13 ({n} runs)")
