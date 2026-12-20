"""Decode the actual Lean certificate independently of the generator."""

from hashlib import sha256
from math import factorial, gcd, isqrt
from pathlib import Path
from re import findall

if not __debug__:
    raise RuntimeError("Please run without -O. The checker needs assertions.")
file = Path(__file__).resolve().parent.parent / "proofs" / "RangeProof.lean"
data = file.read_bytes()
print("input", file.name, sha256(data).hexdigest())
text = data.decode()
slabs = findall(
    r"def data(\d+) : List ℕ := \[([0-9, \n]+)\]\s+theorem slab(\d+) : covers (\d+) (\d+) := by\s+apply run_ok (\d+) (\d+) data(\d+)",
    text,
)
assert len(slabs) == 123
lim = 666800
P = bytearray(b"\1") * (lim + 1)
P[0:2] = b"\0\0"
for p in range(2, isqrt(lim) + 1):
    if P[p]:
        P[p * p :: p] = bytes((lim - p * p) // p + 1)


def mark(a, f):
    return 0 if gcd(f, a) == 1 else 2 if f % a == 0 else 1


M = {k: factorial(k) for k in (16, 32, 160, 816)}
n = 100
tot = [0, 0, 0, 0]
good = [0, 0, 0]
peak = 0
maxpos = None
for i, (key, ns, th, lo, hi, a, b, k) in enumerate(slabs):
    assert key == str(i) == th == k and (lo, hi) == (a, b)
    assert int(lo) == n
    words = [int(v) for v in ns.split(",")]
    assert int(hi) == min(1000002, n + 256 * len(words))
    for word in words:
        assert word < 1 << (10 * 128)
        for j in reversed(range(128)):
            if n > 1000000:
                break
            t = (word >> (10 * j)) & 1023
            x = n // 3 + 1 + (n // 3 & 1) + 2 * t
            assert n // 3 < x and x + 2 <= min(n // 2, n // 3 + 1260)
            nx = n - x
            z = 16 if n <= 380 else 32 if n <= 1600 else 160 if n <= 36000 else 816
            assert nx < (z + 1) ** 2 and x > z
            f = M[z]
            c = mark(x, f) + mark(nx, f)
            d = mark(x + 2, f) + mark(nx - 2, f)
            assert (c == 0 and d < 4) or (d == 0 and c < 4)
            p = int(P[x] and P[nx]) + int(P[x + 2] and P[nx - 2])
            assert p > 0 and p == (c == 0) + (d == 0)
            good[p] += 1
            if c + d == 0:
                tot[0] += 1
            else:
                tot[c + d] += 1
            if t > peak:
                peak = t
                maxpos = n
            n += 2
    assert n == int(hi)
assert n == 1000002 and sum(tot) == 499951
print("targets", sum(tot), "zero/one/two prime pairs", *good)
print("second row contributes 0..3 marks, taking a zero-mark row first:", *tot)
print("largest digit", peak, "at", maxpos)

# Independent check of the least width, with no restriction on the second row.
missing = []
worst = []
width = 0
for n in range(4, 1000001, 2):
    t = n // 3
    first = next((v for v in range(t + 1, n // 2 + 1) if P[v] and P[n - v]), None)
    if first is None:
        missing.append(n)
        assert any(P[v] and P[n - v] for v in range(2, n // 2 + 1))
        continue
    if first - t > width:
        width = first - t
        worst = []
    if first - t == width:
        worst.append((n, first, n - first))
assert missing == [16, 44] and width == 1260 and worst == [(896128, 299969, 596159)]
print("central exceptions", missing, "minimal width", width, "attained at", worst)
