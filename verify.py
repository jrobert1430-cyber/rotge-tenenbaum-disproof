#!/usr/bin/env python3
"""Zero-dependency arbitrary-precision verifier for the Rotge-Tenenbaum (2026) counterexample."""
from __future__ import annotations

N = 218877193308559788381
PRIME_FACTORS: dict[int, int] = {
    3: 1,
    19: 1,
    71: 1,
    109: 1,
    131: 1,
    457: 1,
    661: 1,
    3541: 2,
}
B1 = (4776809, 6525503, 7021803)
B2 = (4854711, 6147961, 7333411)
HS = 110533689768463


def is_prime(p: int) -> bool:
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    d = 3
    while d * d <= p:
        if p % d == 0:
            return False
        d += 2
    return True


def all_divisors(fac: dict[int, int]) -> list[int]:
    ds = [1]
    for p, e in fac.items():
        cur = []
        pe = 1
        for _ in range(e + 1):
            for x in ds:
                cur.append(x * pe)
            pe *= p
        ds = cur
    ds.sort()
    return ds


def hs3(a: int, b: int, c: int) -> int:
    return a * b + b * c + c * a


def main() -> None:
    prod = 1
    for p, e in PRIME_FACTORS.items():
        assert is_prime(p), f"Not prime: {p}"
        prod *= p ** e
    assert prod == N, (prod, N)

    assert B1[0] < B1[1] < B1[2] and B2[0] < B2[1] < B2[2] and B1 != B2
    assert B1[0] * B1[1] * B1[2] == N and B2[0] * B2[1] * B2[2] == N
    assert hs3(*B1) == HS and hs3(*B2) == HS

    ds = all_divisors(PRIME_FACTORS)
    assert len(ds) == 384
    best = HS
    mins: list[tuple[int, int, int]] = []
    for i, x in enumerate(ds):
        if x * x * x > N:
            break
        rem = N // x
        for j in range(i, len(ds)):
            y = ds[j]
            if y * y > rem:
                break
            if rem % y == 0:
                z = rem // y
                v = hs3(x, y, z)
                if v < best:
                    best = v
                    mins = [(x, y, z)]
                elif v == best:
                    mins.append((x, y, z))
    assert best == HS and set(mins) == {B1, B2}, (best, mins)
    print(f"PASS: N={N} (384 divisors), global min halfSurfaceArea={best}, exact minimizers={mins}")


if __name__ == "__main__":
    main()
