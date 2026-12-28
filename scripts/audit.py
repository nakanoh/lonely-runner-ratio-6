#!/usr/bin/env python3
"""Project source, statement, certificate, kernel and axiom audit (Python 3.9+)."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|native_decide|unsafe|axiom|axioms|implemented_by|extern)\b"
    r"|@\[\s*extern|\bpartial\s+def\b"
)
EXPECTED = ["LonelyRunnerRatio." + x for x in (
    "strict_density", "shifted", "density_from_1000", "density_from_10000", "designated"
)]


def require(ok, reason):
    if not ok:
        raise SystemExit("FAIL " + reason)


def run(*cmd, env=None):
    print("+", *cmd, flush=True)
    start = time.monotonic()
    subprocess.run(cmd, check=True, env=env)
    print(f"PASS ({time.monotonic()-start:.2f}s)", flush=True)


def statements(source):
    # The two entry modules deliberately keep each full signature literal.
    # Comparator also checks the elaborated types, including implicit arguments.
    ns = re.findall(r"^namespace (\w+)$", source, re.M)
    require(ns == ["LonelyRunnerRatio"], "unexpected namespace")
    sigs = re.findall(r"^theorem (\w+) (.*?) := by\b", source, re.M | re.S)
    require(len(sigs) == len(EXPECTED), "unexpected theorem count")
    return [(ns[0]+"."+name, sig) for name, sig in sigs]


def preflight():
    require(__debug__, "Python assertions must be enabled")
    require(Path("formalization.yaml").is_file() and not Path("formalization.yaml").is_symlink(),
            "expected regular root metadata")
    require("allowNonModules" not in Path("lakefile.toml").read_text(), "module policy")
    config = json.loads(Path("comparator.json").read_text())
    require(set(config) == {"challenge_module", "solution_module", "theorem_names",
                            "permitted_axioms"}, "Comparator keys")
    require((config["challenge_module"], config["solution_module"]) == ("Challenge", "Solution"),
            "Comparator modules")
    require(config["theorem_names"] == EXPECTED and len(config["permitted_axioms"]) == 3 and
            set(config["permitted_axioms"]) == AXIOMS, "Comparator names or permissions")
    sources = []
    for base, dirs, files in os.walk("."):
        if base == ".":
            dirs[:] = [d for d in dirs if d not in {".git", ".lake"}]
        for entry in dirs + files:
            path = Path(base, entry)
            require(not path.is_symlink(), f"symlink {path}")
            if path.suffix == ".lean":
                sources.append(path)
    modules = []
    total = 0
    for path in sorted(sources):
        src = path.read_text(encoding="utf-8")
        lines = src.splitlines()
        total += len(lines)
        require(lines and lines[0] == "module", f"{path} first line")
        require(len(lines) <= 10000, f"{path} length")
        if path.name == "Challenge.lean" and path.parent == Path("."):
            require(len(lines) <= 1000 and path.stat().st_size <= 100*1024, "Challenge too large")
            require(src.count("by sorry") == len(EXPECTED), "Challenge holes")
            require("import Ratio" not in src and "import Solution" not in src, "Challenge imports")
            print(f"{path} {len(lines)} lines, {path.stat().st_size} bytes, {len(EXPECTED)} type stubs")
            src = src.replace("by sorry", "")
        else:
            require(path == Path("Solution.lean") or path.parts[0] == "Ratio",
                    f"unexpected proof source {path}")
            require("import Challenge" not in src, "stubs in proof imports")
            modules.append(".".join(path.with_suffix("").parts))
        match = FORBIDDEN.search(src)
        require(not match, f"banned token in {path} {match}")
    # Cover both the per-file and the aggregate interpretation of the size limit.
    require(total <= 10000, "total Lean lines")
    challenge = statements(Path("Challenge.lean").read_text())
    solution = statements(Path("Solution.lean").read_text())
    require(challenge == solution and [x[0] for x in solution] == EXPECTED,
            "public signatures differ")
    print(f"PASS {len(sources)} sources, {total} total lines, {len(modules)} proof modules")
    print("PASS module headers, regular files, forbidden tokens, five literal signatures and config")
    run(sys.executable, "scripts/generate_rows.py", "--check")
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true", help="preflight without compiled modules")
    parser.add_argument("--replay", action="store_true", help="run leanchecker sequentially")
    parser.add_argument("--comparator", action="store_true", help="also run lake comparator")
    args = parser.parse_args()
    modules = preflight()
    if args.source_only:
        require(not (args.replay or args.comparator), "incompatible audit options")
        return
    for name in ("check_prefixes", "crosscheck", "verify"):
        run(sys.executable, f"audit/lonely_runner/{name}.py")
    run("lake", "--wfail", "build")
    run(sys.executable, "scripts/axioms.py")
    if args.replay:
        lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True)
        checker = Path(subprocess.check_output(["lake", "env", "lean", "--print-prefix"],
                                               text=True).strip()) / "bin" / "leanchecker"
        env = dict(os.environ, LEAN_PATH=lean_path.strip(), LEAN_NUM_THREADS="1")
        for module in modules:
            run(str(checker), module, env=env)
        print(f"PASS {len(modules)} individual kernel replays")
    if args.comparator:
        run("lake", "comparator")
    print("PASS all selected checks")


if __name__ == "__main__":
    main()
