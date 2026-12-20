"""Run the numerical cross-checks. With --full, rebuild artifacts in a scratch tree."""

import argparse
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def run(root, script, *flags):
    print(f"\n== {script} {' '.join(flags)} ==", flush=True)
    subprocess.run(
        [sys.executable, "-B", str(root / "checks" / script), *flags],
        cwd=root,
        check=True,
    )


def compare(root, name):
    if (root / name).read_bytes() != (ROOT / name).read_bytes():
        raise SystemExit(f"Regenerated file differs from checkout: {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="requires numpy and gmpy2")
    args = parser.parse_args()
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit("Use Python 3.10 or newer with assertions enabled.")
    run(ROOT, "check_6296.py")
    run(ROOT, "verify_range.py")
    run(ROOT, "cube_emit.py")
    if not args.full:
        print("PASS: standard-library checks. Use --full for the larger computations.")
        return
    run(ROOT, "check_coarse.py")
    run(ROOT, "make_cube.py")
    run(ROOT, "check_cube.py")
    with tempfile.TemporaryDirectory(prefix="goldbach-certificates-") as directory:
        tmp = Path(directory)
        (tmp / "proofs").mkdir()
        shutil.copytree(ROOT / "checks", tmp / "checks")
        (tmp / "checks" / "cube-data.json").unlink()
        run(tmp, "make_range.py")
        compare(tmp, "proofs/RangeProof.lean")
        run(tmp, "make_cube.py", "--generate")
        compare(tmp, "checks/cube-data.json")
        run(tmp, "cube_emit.py", "--write")
        generated = sorted((tmp / "proofs").glob("Cube*.lean"))
        expected = sorted((ROOT / "proofs").glob("CubeRun*.lean"))
        expected.append(ROOT / "proofs" / "CubeCover.lean")
        if {f.name for f in generated} != {f.name for f in expected}:
            raise SystemExit("Different set of generated Lean files")
        for file in generated:
            compare(tmp, file.relative_to(tmp))
    print(
        f"PASS: numerical checks and byte-for-byte regeneration of "
        f"{1 + len(generated)} Lean files and the JSON partition."
    )


if __name__ == "__main__":
    main()
