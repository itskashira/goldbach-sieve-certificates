"""No primality test or prime table. Only small divisors and products of survivors."""

from hashlib import sha256
from json import loads
from math import isqrt
from pathlib import Path

import numpy as np
from check_coarse import direct, require, rough, signed_coeff

if not __debug__:
    raise RuntimeError("Please run without -O. The checker needs assertions.")


def products(u, z):
    m = len(u)
    cap = 2 * m - 1
    # x=2i+1, a=2k+1, b=2j+1, j>=k and a>z
    bmask = np.zeros_like(u)
    total = 0
    for i in range((z + 1) // 2, (isqrt(cap) + 1) // 2):
        if not u[i]:
            continue
        a = 2 * i + 1
        js = np.flatnonzero(u[i : (cap // a + 1) // 2]) + i
        indices = a * js + i
        require(np.all(u[indices] == 1), ("closure", z, a))
        total += len(indices)
        bmask[indices] = 1
    return bmask, total


def all_groups():
    tab = loads(Path(__file__).with_name("cube-data.json").read_bytes())
    cnt, samples, uniq, best = 0, 0, 0, (10000000, None)
    digest = sha256()
    frontier = 3
    for lo, m, z, bound, steps in tab:
        require(lo == frontier < m <= 5000000, ("gap between batches", frontier, lo))
        require(z**3 <= 2 * lo + 2 and bound == isqrt(2 * m), ("sieve limits", z, m))
        # All additional candidate divisors up to the largest cube root
        # in this batch must already have a factor at most z.
        extra = z + 1
        while extra**3 <= 2 * m:
            require(
                any(extra % d == 0 for d in range(2, z + 1)), ("missing divisor", extra)
            )
            extra += 1
        u = rough(m, z)
        b, cntP = products(u, z)
        require(cntP == int(b.sum()), ("duplicates", z))
        uniq += cntP
        d = signed_coeff(u, b)
        for stop, c, k in steps:
            require(lo < stop <= m and 2 <= c <= 100000, ("invalid step", lo, stop))
            require(stop <= 499999 or c >= 5548, ("large range bound", lo, stop))
            cut = d[lo:stop]
            cnt += len(cut)
            require(int(cut.min()) == c, ("lower", z, lo, c))
            if lo >= 499999:
                j = lo + int(cut.argmin())
                best = min(best, (int(d[j]), 2 * j + 2))
            if lo != 495:
                require(
                    2**k <= (2 * lo + 2) ** 128
                    and 2 * stop * 1280000**2 < c * (6931 * k) ** 2,
                    ("rational", z, lo),
                )
            else:
                require(
                    stop == 496 and c == 20 and 992 < 2**10 and 20 * 7**2 < 992, "992"
                )
            lo = stop
        require(lo == m, ("incomplete batch", m))
        frontier = m
        digest.update(d[tab[samples][0] : m].astype("<i4").tobytes())
        samples += 1
    require(cnt == 4999997 and best == (5548, 1002172), "interval")
    print(
        "even 8..10000000:", cnt, "groups", samples, "product rows across tables", uniq
    )
    print("digest D", digest.hexdigest(), "minimum from 1000000", best)
    for n, z in [(992, 9), (1002172, 100), (10000000, 215)]:
        u = rough(n // 2, z)
        b, raw = products(u, z)
        direct0 = direct(u, b, n)
        assert (
            direct0
            == {
                992: (70, 25, 20),
                1002172: (19246, 6849, 5548),
                10000000: (190388, 68526, 53336),
            }[n]
        )
        print(
            "N",
            n,
            "z",
            z,
            "coarse,product+coarse,D",
            direct0,
            "extra factorizations",
            raw - int(b.sum()),
        )
    print("PASS")


if __name__ == "__main__":
    all_groups()
