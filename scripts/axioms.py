#!/usr/bin/env python3
"""Run Lean's #print axioms on all project declarations after lake build.

With no arguments check every Ratio module and Solution. Explicit module
arguments are for targeted diagnostics during development. The separate
Challenge statement is never imported. Private definitions and generated
proofs are included by querying the compiled modules via 'import all'.
"""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CHECKER = r"""
open Lean Elab Command

set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[MODULE_NAMES]
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "missing module {m}"
    let data := env.header.moduleData[idx.toNat]!
    logInfo m!"Checking {m} ({data.constNames.size} declarations)"
    for c in data.constNames.qsort Name.lt do
      unless (env.find? c).isSome do throwError "missing declaration {c}"
      let id := mkCIdentFrom (← getRef) c
      let stx ← `(#print axioms $id:ident)
      elabCommand stx
      for dep in (← collectAxioms c) do
        unless permitted.contains dep do throwError "{c} depends on disallowed constant {dep}"
      total := total + 1
  logInfo m!"Checked {total} declarations in {modules.size} modules"
"""


def project_modules():
    paths = sorted((ROOT / "Ratio").rglob("*.lean"))
    if (ROOT / "Ratio.lean").is_file():
        paths.append(ROOT / "Ratio.lean")
    paths.append(ROOT / "Solution.lean")
    return [".".join(p.relative_to(ROOT).with_suffix("").parts) for p in paths]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="specific modules for a partial diagnostic")
    args = parser.parse_args()
    modules = args.modules or project_modules()
    for name in modules:
        if not re.fullmatch(r"Solution|Ratio(?:\.[A-Za-z_][A-Za-z_0-9]*)*", name):
            raise SystemExit(f"Unsupported proof module name: {name}")
        path = ROOT.joinpath(*name.split(".")).with_suffix(".lean")
        if not path.is_file():
            raise SystemExit(f"Missing source file: {path}")
    if args.modules:
        print("Targeted diagnostic for explicitly selected modules", flush=True)
    imports = "".join(f"import all {name}\n" for name in modules)
    names = ", ".join(f"`{name}" for name in modules)
    source = "module\nimport Lean\n" + imports + CHECKER.replace("MODULE_NAMES", names)
    with tempfile.TemporaryDirectory(prefix="ratio-audit-") as directory:
        path = Path(directory) / "CheckAxioms.lean"
        path.write_text(source, encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", str(path)], cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
    print(result.stdout, end="", flush=True)
    if result.returncode != 0:
        raise SystemExit(result.returncode)
    summary = re.search(r"Checked (\d+) declarations in (\d+) modules", result.stdout)
    if summary is None or int(summary[2]) != len(modules) or int(summary[1]) == 0:
        raise SystemExit("Missing or incomplete enumeration")
    printed = result.stdout.count("does not depend on any axioms") + result.stdout.count(
        "depends on axioms:"
    )
    if int(summary[1]) != printed:
        raise SystemExit(f"Expected {summary[1]} #print results, received {printed}")


if __name__ == "__main__":
    main()
