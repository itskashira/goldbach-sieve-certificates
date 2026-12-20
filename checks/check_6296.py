"""Proof certificates for N=6296. Only Python integers and the standard library.
The sets below are witnesses. No search engine or assumption of optimality is used.
"""

if not __debug__:
    raise RuntimeError("enable assertions")
from itertools import combinations
from math import gcd, isqrt, lcm

N = 6296
n = 3148
z = 18
H = 154
V = [x for x in range(n - H, n + H + 1) if all(x % d for d in range(2, z + 1))]
D = [1, 3, 5, 7, 9, 11, 13, 15, 17]
E = [(x, N - x) for x in V if x < n and N - x in V]
K = lambda x: [d for d in D[1:] if (N - x) % d == 0]
tau = lambda x: sum(1 for d in range(1, x + 1) if x % d == 0)
B = {x for x in V if tau(2 * x) == 8}
A = {
    1: ([3019, 3037, 3067, 3079], [3103, 3127, 3193, 3277]),
    2: (
        [3019, 3037, 3067, 3079, 3083, 3109, 3181],
        [3013, 3097, 3127, 3151, 3173, 3193, 3277],
    ),
    3: (
        [2999, 3011, 3019, 3037, 3041, 3067, 3079, 3109],
        [3013, 3071, 3097, 3127, 3131, 3173, 3193, 3277],
    ),
    4: (
        [2999, 3019, 3037, 3067, 3079, 3083, 3109, 3167, 3271],
        [3013, 3097, 3139, 3151, 3173, 3193, 3233, 3239, 3277],
    ),
}


def counts(J, ds=D):
    return [sum((N - x) % d == 0 for x in J) for d in ds]


def live(J):
    return [(u, v) for u, v in E if u not in J and v not in J]


c = lambda x: sum(
    t for d, t in zip(D[1:] + [21], [2, 1, 1, -1, 1, 1, -1, 1, -1]) if (N - x) % d == 0
)
h = lambda x: sum(
    t for d, t in zip([3, 7, 11, 17, 21], [1, 1, 1, 1, -2]) if (N - x) % d == 0
)


def mark(p, q):
    assert p < q
    # T=216/125, g=17/125, w=2/25
    return N**199 < (p * q) ** 375 <= N**216 and q**75 < p**75 * N**2


def value(x):
    L = K(x)
    if any(lcm(i, j) > H for i, j in combinations(L, 2)):
        return (0, 0)
    ps = [i for i in L if tau(i) == 2]
    marks = [{p, q} for p, q in combinations(ps, 2) if mark(p, q)]
    pack = {
        frozenset(p for p in ps if (i * j) % p == 0) for i in L + [1] for j in L + [1]
    }
    return tuple(
        sum((-1) ** len(U) * (1 - t * sum(pair <= U for pair in marks)) for U in pack)
        for t in (0, 1)
    )


def lower(J, r):
    fee = sum(max(0, -value(x)[r]) for x in V)
    debit = sum(value(x)[r] for x in J)
    return (debit, fee, len(E) - debit - fee)


# For each missing single count, a witness with an odd joint count and no pairs.
hide = {
    1: ([], []),
    3: ([], [3053, 3149, 3197]),
    5: ([3083, 3251], [3013, 3071, 3097, 3151, 3173]),
    7: ([3083, 3251, 3271], [3013, 3071, 3097, 3139, 3151, 3173]),
    9: ([3083, 3137, 3209, 3271], [3007, 3013, 3053, 3097, 3149, 3151, 3173]),
    11: ([2999, 3137, 3167], [3007, 3013, 3053, 3097, 3149, 3173]),
    13: ([3083, 3251, 3271], [3007, 3013, 3071, 3097, 3151, 3173]),
    15: ([3083, 3251], [3013, 3053, 3097, 3151, 3173]),
    17: ([3041, 3137, 3251, 3271], [3007, 3013, 3071, 3097, 3131, 3151, 3173]),
}


def main():
    assert z**3 <= N < (z + 1) ** 3 and H**125 <= N**72 < (H + 1) ** 125
    assert len(V) == 55 and len(E) == 7 and n not in V
    assert {x for x in V if not K(x)} == set(sum(E, ()))
    assert all(x < (z + 1) ** 3 and isqrt(x) ** 2 != x for x in V)
    assert all(tau(2 * x) in (4, 8) and (x in B) == (tau(x) > 2) for x in V)
    print("N,z,H,|V|,|E|", N, z, H, len(V), len(E))
    print("edges", E)
    print("actual deletions", sorted(B))
    print("actual survivors", live(B))
    ds = D + [21]
    print("d", ds)
    print("positions", counts(V, ds))
    print("tau(2x)", [sum(tau(2 * x) for x in V if not (N - x) % d) for d in ds])
    print("deletions", counts(B, ds))
    assert counts(B, ds) == [20, 11, 4, 4, 1, 4, 2, 3, 2, 1]
    F = [x for x in V if gcd(N - x, 21) == 1]
    assert len(F) == 24 and sum(tau(2 * x) for x in F) == 120
    assert len(E) - (120 // 4 - 24) == 1
    assert [(x, c(x)) for x in V if c(x) > 2] == [(3161, 3), (3287, 3), (3293, 4)]
    assert [(x, h(x)) for x in V if h(x) > 1] == [(3139, 2), (3161, 2), (3287, 2)]
    assert all(c(x) == h(x) == 0 for x in V if not K(x))
    for m, (add, restore) in A.items():
        assert set(add) <= set(V) - B and set(restore) <= B
        J = B - set(restore) | set(add)
        assert counts(J, ds) == counts(B) + [m]
        assert sum(map(c, J)) == 34 - m and sum(map(h, J)) == 21 - 2 * m
        t = sum(not K(x) for x in J)
        assert t == min((10 + m) // 2, 2 + 2 * m) and t + len(live(J)) == 7
        if m == 1:
            assert sorted(map(K, J)) == sorted(map(K, B))
        print("m", m, "max empty deletions", t, "min survivors", live(J))
    for d, (add, restore) in hide.items():
        base = {x for x in B if K(x)}
        assert set(add) <= set(V) - B and set(restore) <= base
        J = base - set(restore) | set(add) | {u for u, v in E}
        assert [i for i in D if counts(J, [i]) != counts(B, [i])] == [d]
        assert counts(J, [21])[0] % 2 == 1 and not live(J)
        print("omit", d, "joint", counts(J, [21])[0], "survivors", len(live(J)))
    print(
        "nonempty signatures with nonzero weight",
        [(x, N - x, value(x)) for x in V if K(x) and value(x) != (0, 0)],
    )
    assert all(value(x)[0] - value(x)[1] == int((N - x) % 143 == 0) for x in V)
    assert lower(B, 0) == (7, 0, 0) and lower(B, 1) == (5, 1, 1)
    print("original, revised (debit,fee,lower)", lower(B, 0), lower(B, 1))
    print("PASS")


if __name__ == "__main__":
    main()
