"""Deterministic Lean literals. Only a candidate partition is embedded."""

import argparse
from json import loads
from pathlib import Path

if not __debug__:
    raise RuntimeError("Please run without -O. The checker needs assertions.")
HERE = Path(__file__).resolve().parent


def lit(a):
    x, m, z, b, steps = a
    cuts = ",".join(f"⟨{y},{c},{k}⟩" for y, c, k in steps)
    return f"  ⟨{x},{m},{z},{b},[{cuts}]⟩"


def sources():
    a = loads((HERE / "cube-data.json").read_bytes())
    groups = []
    while a:
        rows = [a.pop(0)]
        while a and sum(r[1] for r in rows) + a[0][1] <= 6200000:
            rows.append(a.pop(0))
        groups.append(rows)
    post = "end Coarse.Cube\n"
    pre = """namespace Coarse.Cube
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

"""

    def span(g):
        return groups[g][0][0], groups[g][-1][1]

    names = [f"CubeRun{i:02d}" for i in range(len(groups))]
    for i, rows in enumerate(groups):
        lo, m = span(i)
        if len(rows) == 1:
            data = lit(rows[0])
            src = f"""import CubeData

{pre}def batch{i} : List Batch := [
{data}]

theorem checked{i} : run {m} {lo} batch{i} = true := by
  decide +kernel

#print axioms checked{i}
"""
        else:
            src = "import CubeData\n\n" + pre
            keys = []
            for j, z in enumerate(rows):
                name = f"part{i}_{j}"
                keys.append(name)
                src += f"def {name} : Batch :=\n{lit(z)}\n"
                src += (
                    f"theorem ok_{name} : test {name} = true := by decide +kernel\n\n"
                )
            src += f"def batch{i} : List Batch := [{','.join(keys)}]\n"
            src += f"theorem checked{i} : run {m} {lo} batch{i} = true := by\n"
            src += (
                "  simp only [batch"
                + str(i)
                + ",run,"
                + ",".join("ok_" + k for k in keys)
                + ",Bool.and_true]\n  decide\n\n"
            )
            src += f"#print axioms checked{i}\n"
        if not i:
            src += """
theorem edge992 : digit 496 9 31 495 = 8388628 := by decide +kernel
theorem edgeMin : digit 501086 100 1001 501085 = 8394156 := by decide +kernel
#print axioms edge992
#print axioms edgeMin
"""
        yield names[i] + ".lean", src + post
    calls = []
    for i in range(len(groups)):
        lo, m = span(i)
        if i + 1 < len(groups):
            calls.append(
                f"  by_cases h{i} : n<{m}\n  · exact runs checked{i} (by omega) h{i}"
            )
        else:
            calls.append(f"  exact runs checked{i} (by omega) high")
    imports = "\n".join("import " + x for x in names)
    proof = "\n".join(calls)
    yield (
        "CubeCover.lean",
        f"""import CubeLogic
{imports}

namespace Coarse.Cube

theorem entire {{n : ℕ}} (low : 3≤n) (high : n<5000000) : guarantee n := by
{proof}

#print axioms entire
"""
        + post,
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    opt = ap.parse_args()
    for file, text in sources():
        path = HERE.parent / "proofs" / file
        if opt.write:
            path.write_bytes(text.encode())
        assert path.read_text(encoding="utf-8") == text
        print(file)
    print("PASS")
