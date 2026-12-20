"""Create a standalone Lean kernel-checkable certificate. No input file of prime pairs."""

from hashlib import sha256
from math import factorial, gcd
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Please run without -O. The checker needs assertions.")
here = Path(__file__).resolve().parent
last = 1000000 if len(argv) == 1 else int(argv[1])
assert last % 2 == 0 and 100 <= last <= 1000000
start = 100
batch_len = 128
batches = (last // 2 - 49 + batch_len - 1) // batch_len
end = start + 2 * batch_len * batches
width = 32


def marks(bound, maximum):
    f = factorial(bound)
    return bytes(
        int(g > 1) + int(g > 1 and g == a)
        for a in range(2 * maximum // 3 + 1)
        for g in (gcd(a, f),)
    )


cache = {
    b: marks(b, min(t, end))
    for b, t in [(16, 380), (32, 1600), (160, 36000), (816, end)]
}


def code(n):
    b = 816 if n > 36000 else 160 if n > 1600 else 32 if n > 380 else 16
    m = cache[b]
    low = (n // 3 + 1) | 1
    for x in range(low, n // 2 - 1, 2):
        if (m[x] == 0 and m[n - x] == 0 and m[x + 2] + m[n - x - 2] < 4) or (
            m[x + 2] == 0 and m[n - x - 2] == 0 and m[x] + m[n - x] < 4
        ):
            return (x - low) // 2
    raise ArithmeticError(n)


text = "\n".join(
    (here / (name + ".lean")).read_text(encoding="utf-8")
    for name in ("MillionCore", "RangeCore")
)
out = [
    text,
    """
namespace PairRange
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
-- Each base-1024 digit is an offset for a pair of adjacent odd positions.
""",
]
names = []
maxdigit = -1
for i in range(0, batches, width):
    nums = []
    for j in range(i, min(i + width, batches)):
        val = 0
        for n in range(start + j * 256, start + (j + 1) * 256, 2):
            t = code(n)
            assert t < 1024
            maxdigit = max(t, maxdigit)
            val = val * 1024 + t
        nums.append(str(val))
    a = start + i * 256
    b = min(last + 2, a + 256 * len(nums))
    tag = str(i // width)
    out.append("def data" + tag + " : List ℕ := [\n  " + ",\n  ".join(nums) + "]\n")
    out.append(f"""theorem slab{tag} : covers {a} {b} := by
  apply run_ok {a} {b} data{tag}
  all_goals decide +kernel
""")
    names.append("slab" + tag)


def merge(xs):
    if len(xs) == 1:
        return xs[0]
    k = len(xs) // 2
    return "(combine " + merge(xs[:k]) + " " + merge(xs[k:]) + ")"


out.append(f"""theorem coverage : covers 100 {last + 2} := {merge(names)}

theorem interval (n : ℕ) (lower : 100 ≤ n) (upper : n ≤ {last}) (even : n%2 = 0) :
    ∃ x : ℕ, n/3 < x ∧ x ≤ n/2 ∧ x ≤ n/3+1260 ∧ Nat.Prime x ∧ Nat.Prime (n-x) :=
  coverage n lower (by omega) even
end PairRange
#print axioms PairRange.interval
""")
if last == 1000000:
    out.append((here / "RangeEnd.lean").read_text(encoding="utf-8"))
result = "\n".join(out).encode()
target = (
    here.parent
    / "proofs"
    / ("RangeProof.lean" if last == 1000000 else "PilotRange.lean")
)
target.write_bytes(result)
print(
    "N from 100 to",
    last,
    "certified targets",
    last // 2 - 49,
    "batches",
    batches,
    "slabs",
    len(names),
    "largest offset",
    maxdigit,
)
print("output", target.name, len(result), "bytes, SHA256", sha256(result).hexdigest())
