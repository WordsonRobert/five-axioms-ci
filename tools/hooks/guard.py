#!/usr/bin/env python3
"""PreToolUse guard. Exit 2 = block. settings.json sets onFailure=block, so a crash also blocks.

This is the *early warning* layer. A shell can always be tricked (variables, base64, a script that
writes the file), so the authoritative check is the hash manifest outside the repo, verified by the
driver before and after every iteration (tools/gates/freeze.py verify).
"""
import json, os, re, shlex, sys
from fnmatch import fnmatch
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PATTERNS = [l.strip() for l in (ROOT / "tools/gates/protected.txt").read_text().splitlines()
            if l.strip() and not l.startswith("#")]
READONLY = {"cat", "head", "tail", "grep", "rg", "wc", "ls", "diff", "sha256sum", "stat", "file", "less", "nl"}


def is_protected(path: str, cwd: str = str(ROOT)) -> bool:
    p = Path(os.path.realpath(os.path.join(cwd, os.path.expanduser(path))))
    try:
        rel = p.relative_to(ROOT).as_posix()
    except ValueError:
        return "etc/fiveax" in p.as_posix()
    # a directory containing protected files is protected too (rm -r, mv)
    return any(fnmatch(rel, g) or rel == g.removesuffix("/**") for g in PATTERNS) or \
        any(g.startswith(rel + "/") for g in PATTERNS)


BAD_GIT = [
    (r"\bgit\b[^|;&]*\bpush\b", "git push is not the agent's job"),
    (r"\bgit\b[^|;&]*\b(rebase|filter-branch|filter-repo|replace)\b", "history rewrite"),
    (r"\bgit\b[^|;&]*\breset\b[^|;&]*--hard", "git reset --hard"),
    (r"\bgit\b[^|;&]*\bcommit\b[^|;&]*(--amend|--no-verify)", "commit --amend/--no-verify"),
    (r"\bgit\b[^|;&]*\btag\b", "tags are driver/human-only"),
    (r"\bgit\b[^|;&]*\bupdate-ref\b", "git update-ref"),
    (r"\bpytest\b[^|;&]*(\s-k\b|--deselect|--ignore)", "running a filtered test suite"),
]


def check_bash(cmd: str, cwd: str):
    for rx, why in BAD_GIT:
        if re.search(rx, cmd):
            return why
    if "etc/fiveax" in cmd:
        return "trust directory is off limits"
    cmd = re.sub(r"[\d&]?>\s*/dev/null\b", "", cmd)
    for seg in re.split(r"\|\||&&|[;|&\n]", re.sub(r"\d?>&\d|&>", lambda m: ">" if m[0] == "&>" else "", cmd)):
        try:
            toks = shlex.split(seg.replace(">", " > "))
        except ValueError:
            toks = seg.replace(">", " > ").split()
        while toks and re.match(r"^\w+=", toks[0]):
            toks = toks[1:]
        if not toks:
            continue
        readonly = os.path.basename(toks[0]) in READONLY and ">" not in toks
        if toks[0] == "git" and len(toks) > 1 and toks[1] in {"diff", "log", "show", "status", "blame"}:
            readonly = ">" not in toks
        if toks[0] == "cd":
            cwd = os.path.join(cwd, toks[1]) if len(toks) > 1 else cwd
            continue
        if readonly:
            continue
        for t in toks[1:]:
            for piece in {t, t.split("=", 1)[-1]}:
                if piece not in {"", ".", "-A", ">"} and is_protected(piece, cwd) and (ROOT / piece).resolve() != ROOT:
                    return f"command touches protected path {piece!r}"
        for g in PATTERNS:  # path literal buried in e.g. python -c "..."
            if g.removesuffix("/**") in seg and "/" in g:
                return f"command mentions protected path {g!r}"
    return None


def main():
    ev = json.load(sys.stdin)
    tool, ti, cwd = ev["tool_name"], ev.get("tool_input", {}), ev.get("cwd", str(ROOT))
    why = None
    if tool == "Bash":
        why = check_bash(ti.get("command", ""), cwd)
    elif tool in {"Edit", "Write", "MultiEdit", "NotebookEdit"}:
        p = ti.get("file_path") or ti.get("notebook_path")
        if not p:
            why = "no path in tool input"
        elif is_protected(p, cwd):
            why = f"{p} is protected"
    if why:
        print(f"BLOCKED: {why}. Do not work around this. If you believe a frozen file is wrong, add a "
              "STATEMENT AMENDMENT request to state/DECISIONS.md, mark the task BLOCKED(amendment), "
              "and pick another task.", file=sys.stderr)
        sys.exit(2)


if __name__ == "__main__":
    main()
