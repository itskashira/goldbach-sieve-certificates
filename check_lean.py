"""Run under 'lake env python check_lean.py'. Build one module at a time."""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / "proofs"
TARGETS = {
    "example": ["Example6296"],
    "lemmas": ["LabelExact", "LabelBound", "PolynomialSign"],
    "range": ["RangeProof"],
    "sieve": ["FiniteGoldbach", "ProductTable", "CubeProof"],
}
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def order(modules):
    completed = set()

    def visit(module):
        if module not in completed:
            source = (SOURCES / (module + ".lean")).read_text(encoding="utf-8")
            for dep in re.findall(r"^import ([\w.]+)$", source, re.MULTILINE):
                if not dep.startswith("Mathlib."):
                    yield from visit(dep)
            completed.add(module)
            yield module

    for target in modules:
        yield from visit(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", choices=[*TARGETS, "all"], default="all")
    args = parser.parse_args()
    targets = TARGETS.get(args.target, [m for group in TARGETS.values() for m in group])
    sequence = list(order(targets))
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="cert-", dir=ROOT / ".lake") as tmp:
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (tmp, env.get("LEAN_PATH"))))
        for number, name in enumerate(sequence, 1):
            print(f"[{number}/{len(sequence)}] {name}", flush=True)
            command = [
                "lean",
                "-j",
                "1",
                "-M",
                "10800",
                "-s",
                "65536",
                "-D",
                "Elab.async=false",
                "-o",
                str(Path(tmp) / (name + ".olean")),
                name + ".lean",
            ]
            run = subprocess.run(
                command,
                cwd=SOURCES,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                check=False,
                encoding="utf-8",
                errors="replace",
            )
            print(run.stdout, end="", flush=True)
            if run.returncode:
                raise SystemExit(f"Lean failed for {name} (exit {run.returncode})")
            for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", run.stdout):
                unexpected = set(re.findall(r"[\w.]+", group)) - STANDARD_AXIOMS
                if unexpected:
                    raise SystemExit(
                        f"Unexpected reported axioms in {name}: {unexpected}"
                    )
            if re.search(r"declaration uses .sorry.|sorryAx", run.stdout):
                raise SystemExit(f"Unfinished proof in {name}")
    print(f"PASS ({len(sequence)} Lean modules)")


if __name__ == "__main__":
    main()
