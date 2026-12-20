"""All odd x=2i+1. One product per cutoff, no prime-pair polynomial.
Requires NumPy and gmpy2. Every arithmetic decision is an integer comparison.
"""

from hashlib import sha256
from math import isqrt
from time import perf_counter

import numpy as np
from gmpy2 import mpz


def require(cond, tag):
    if not cond:
        raise ArithmeticError(tag)


def rough(m, z):
    v = np.ones(m, dtype=np.uint8)
    v[0] = 0
    for d in range(3, min(z, 2 * m - 1) + 1, 2):
        v[(3 * d - 1) // 2 :: d] = 0
    return v


def pack(v):
    w = np.zeros((len(v), 3), dtype=np.uint8)
    w[:, 0] = v
    return mpz.from_bytes(w.tobytes(), byteorder="little")


def signed_coeff(v, b):
    # Index i+j corresponds to N=2*(i+j+1). Offset all lanes by half the base.
    m = len(v)
    require(m < 1 << 23 and np.all(b <= v), "range")
    q = pack(v)
    f = q * (q - 2 * pack(b))
    bias = (((mpz(1) << (48 * m)) - 1) // ((1 << 24) - 1)) << 23
    data = (f + bias).to_bytes(m * 6, byteorder="little")
    w = np.frombuffer(data, dtype=np.uint8).reshape(-1, 3)
    return w[:m] @ np.array([1, 256, 65536], dtype=np.int32) - (1 << 23)


def direct(v, b, N):
    u = N // 2
    x, y = v[:u], v[:u][::-1]
    c = int((x & y).sum())
    single = int((b[:u] & y).sum())
    return c, single, c - 2 * single


def run(m=5000000, zs=(59, 61)):
    start = perf_counter()
    good = rough(m, isqrt(2 * m - 1))
    for z in zs:
        v = rough(m, z)
        b = v & (1 - good)
        d = signed_coeff(v, b)
        bad = np.flatnonzero(d[2:] <= 0) + 2
        print(
            "z",
            z,
            "survivors",
            int(v.sum()),
            "bad endpoints",
            int(b.sum()),
            "nonpositive",
            len(bad),
            "digest",
            sha256(d.astype("<i4").tobytes()).hexdigest(),
        )
        if len(bad):
            print("first/last failure", 2 * (int(bad[0]) + 1), 2 * (int(bad[-1]) + 1))
        for startN in [6, 8, 100, 10000, 100000, 1000000, 5000000]:
            left = startN // 2 - 1
            if left >= m:
                continue
            j = left + int(d[left:].argmin())
            N = 2 * (j + 1)
            c, e, s = direct(v, b, N)
            require(s == d[j], ("minimum", N))
            print(
                "  start", startN, "argmin", N, "coarse", c, "one_end", e, "margin", s
            )
        if m == 5000000:
            if z == 59:
                require(len(bad) == 441845 and 2 * (bad[0] + 1) == 8692382, "z59")
                require(d[4998771] == -2296 and np.array_equal(rough(m, 60), v), "z60")
                print("  N=8692382", direct(v, b, 8692382))
            if z == 61:
                require(len(bad) == 0 and d[2] == 1, "z61")
                require(
                    int(d[3:].min()) >= 2 and int(d[499999:].min()) == 1582, "lower"
                )
                print("  N=8692382", direct(v, b, 8692382))
                n = np.arange(6, 2 * m + 1, 2, dtype=np.int64)
                h = d[2:].astype(np.int64)
                factor = int(((n + h - 1) // h).max())
                i = int((factor * h - n).argmin())
                require(
                    np.all(factor * h >= n) and np.any((factor - 1) * h < n), "linear"
                )
                print(
                    "  least integer A with A*margin>=N",
                    factor,
                    "min surplus at",
                    int(n[i]),
                )
                surplus = 9997544 * h - 1582 * n
                require(
                    surplus.min() == 0 and n[surplus == 0].tolist() == [9997544],
                    "sharp",
                )
                print("  sharp: 9997544*margin>=1582*N, equality only at N=9997544")
                for i, floor in [
                    (2, 1),
                    (3, 2),
                    (6000, 202),
                    (499999, 1582),
                    (4998772, 1583),
                ]:
                    require(d[i:].min() >= floor, ("floor", i))
            print("  N=9997544", direct(v, b, 9997544))
        for N in [
            6,
            8,
            10,
            6782,
            100000,
            742856,
            1000000,
            7518328,
            9791578,
            9997544,
            10000000,
        ]:
            if N // 2 <= m:
                require(d[N // 2 - 1] == direct(v, b, N)[2], (N, z))
    print("PASS", round(perf_counter() - start, 3), "seconds")


if __name__ == "__main__":
    run()
