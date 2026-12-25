"""Comparator config restricted to frozen names whose task is DONE in state/TASKS.md."""
import json, sys
from pathlib import Path
R = Path(__file__).resolve().parents[2]; sys.path.insert(0, str(R / "tools"))
from next_task import parse  # noqa: E402
c = json.loads((R / "lean/comparator.json").read_text())
done = {n for t in parse((R / "state/TASKS.md").read_text()) if t["status"] == "DONE" for n in t["stmts"]}
c["theorem_names"] = [n for n in c["theorem_names"] if n in done]
if not c["theorem_names"]: sys.exit("no DONE frozen statements")
print(json.dumps(c))
