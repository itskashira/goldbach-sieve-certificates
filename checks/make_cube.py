"""Build a step-function lower certificate. All inequalities use integers."""

import argparse
import json
from hashlib import sha256
from itertools import pairwise
from math import isqrt
from pathlib import Path

from check_coarse import direct, require, rough, signed_coeff

if not __debug__:
    raise RuntimeError("Please run without -O. The checker needs assertions.")


def primes_to(limit):
    """Small primes used only to choose the candidate partition."""
    flags = bytearray([1]) * (limit + 1)
    for d in range(2, isqrt(limit) + 1):
        if flags[d]:
            flags[d * d :: d] = bytes((limit - d * d) // d + 1)
    return [k for k in range(2, limit + 1) if flags[k]]


HERE = Path(__file__).resolve().parent
DEN = 1280000
START = 3
STOP = 5000000


def lognum(n):
    k = (n**128).bit_length() - 1
    assert 2**k <= n**128 < 2 ** (k + 1)
    return k


def steps(d, lo, m):
    parts = []
    while lo < m:
        a = 2 * lo + 2
        k = lognum(a)

        def good(b, lo=lo, k=k):
            return 2 * b * DEN**2 < int(d[lo:b].min()) * (6931 * k) ** 2

        if not good(lo + 1):
            assert a == 992 and d[lo] == 20, (a, d[lo])
            hi = lo + 1
        else:
            x, y = lo + 1, m + 1
            while x + 1 < y:
                b = (x + y) // 2
                if good(b):
                    x = b
                else:
                    y = b
            hi = x
        c = int(d[lo:hi].min())
        parts.append((hi, c, k))
        lo = hi
    return parts


def generate():
    row = []
    primes = primes_to(227)
    allmins = []
    for p, q in pairwise(primes):
        a = max((p**3 + 1) // 2, START + 1)
        b = min((q**3 - 1) // 2, STOP)
        if a > b:
            continue
        v = rough(b, p)
        w = v & (1 - rough(b, isqrt(2 * b - 1)))
        d = signed_coeff(v, w)
        for n in (a, b):
            require(d[n - 1] == direct(v, w, 2 * n)[2], ("end", 2 * n))
        if b >= 500000:
            x = max(499999, a - 1)
            j = x + int(d[x:b].argmin())
            allmins.append((int(d[j]), 2 * j + 2, p))
        if a - 1 < 499999 < b:
            st = steps(d, a - 1, 499999) + steps(d, 499999, b)
        else:
            st = steps(d, a - 1, b)
        print(
            p,
            a * 2,
            b * 2,
            "steps",
            len(st),
            "min",
            int(d[a - 1 : b].min()),
            "sample",
            st[0],
            flush=True,
        )
        row.append([a - 1, b, p, isqrt(2 * b), st])
    print(
        "global",
        min(allmins),
        "groups",
        len(row),
        "pieces",
        sum(len(h[-1]) for h in row),
    )
    r = HERE / "cube-data.json"
    r.write_bytes((json.dumps(row, indent=1) + "\n").encode("ascii"))
    print("sha256", sha256(r.read_bytes()).hexdigest())
    return row


def check(row):
    from math import isqrt

    x = START
    for lo, m, z, b, steps0 in row:
        assert x == lo < m <= STOP
        assert z**3 <= 2 * lo + 2 and 2 * m <= (b + 1) ** 2
        assert b == isqrt(2 * m)
        for y, c, k in steps0:
            assert x < y <= m
            assert 2 <= c <= 100000 and (y <= 499999 or c >= 5548)
            assert 2**k <= (2 * x + 2) ** 128
            assert 2 * y * DEN**2 < c * (6931 * k) ** 2 or (
                x == 495 and y == 496 and c == 20
            )
            x = y
        assert x == m
    assert x == STOP
    print("PASS")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--generate", action="store_true")
    args = p.parse_args()
    check(
        generate()
        if args.generate
        else json.loads((HERE / "cube-data.json").read_bytes())
    )
