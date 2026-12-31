#!/usr/bin/env python3
"""Compute Gödel β-function CRT witnesses (mc, md, wc, wd) for concrete Busy Beaver champions.

Matches the 4-argument `betaDef` and Cantor pairing `pair₃Def` in `BeaverFoundations/Statement.lean`
and `checkLowerBound` in `BeaverFoundations/TNF.lean`.

Usage:
    python3 scripts/gen_lower_bound.py bb2
    python3 scripts/gen_lower_bound.py bb3
"""

import argparse
from math import gcd

# Preset champions: (n, m, transition_table)
# Transitions are (out, dir, next_state) where dir: 0=L, 1=R and next_state = n is Halt.
PRESETS = {
    "bb2": (
        2,
        2,
        [
            [(1, 1, 1), (1, 0, 1)],  # A0 -> 1RB, A1 -> 1LB
            [(1, 0, 0), (1, 1, 2)],  # B0 -> 1LA, B1 -> 1RZ
        ],
    ),
    "bb3": (
        3,
        2,
        [
            [(1, 1, 1), (1, 1, 3)],  # A0 -> 1RB, A1 -> 1RH
            [(1, 0, 1), (0, 1, 2)],  # B0 -> 1LB, B1 -> 0RC
            [(1, 0, 2), (1, 0, 0)],  # C0 -> 1LC, C1 -> 1LA
        ],
    ),
    "bb2x3": (
        2,
        3,
        [
            [(1, 1, 1), (2, 0, 1), (1, 1, 2)],  # A0 -> 1RB, A1 -> 2LB, A2 -> 1RH
            [(2, 0, 0), (2, 1, 1), (1, 0, 1)],  # B0 -> 2LA, B1 -> 2RB, B2 -> 1LB
        ],
    ),
    "bb4": (
        4,
        2,
        [
            [(1, 1, 1), (1, 0, 1)],  # A0 -> 1RB, A1 -> 1LB
            [(1, 0, 0), (0, 0, 2)],  # B0 -> 1LA, B1 -> 0LC
            [(1, 1, 4), (1, 0, 3)],  # C0 -> 1RH, C1 -> 1LD
            [(1, 1, 3), (0, 1, 0)],  # D0 -> 1RD, D1 -> 0RA
        ],
    ),
}


def pair_nat(a: int, b: int) -> int:
    return b * b + a if a < b else a * a + a + b


def pair3_nat(a: int, b: int, c: int) -> int:
    return pair_nat(a, pair_nat(b, c))


def step_tm(n: int, m: int, table, s: int, L: int, R: int):
    out, d, s2 = table[s][R % m]
    if d == 1:
        return (s2, m * L + out, R // m)
    else:
        return (s2, L // m, L % m + m * out + m * m * (R // m))


def simulate(n: int, m: int, table, max_steps: int = 10000):
    trace = [(0, 0, 0)]
    s, L, R = 0, 0, 0
    for _ in range(max_steps):
        if s == n:
            return trace
        s, L, R = step_tm(n, m, table, s, L, R)
        trace.append((s, L, R))
    raise RuntimeError(f"Machine did not halt within {max_steps} steps")


def crt_beta(vals: list[int]) -> tuple[int, int]:
    """Find minimal (c, d) such that c % (1 + (i + 1) * d) == vals[i] for all i."""
    k = len(vals)
    # Any prime p <= k // 2 MUST divide d, otherwise 1 + (i + 1) * d is 0 mod p for >= 2 indices.
    step = 1
    for p in range(2, k // 2 + 1):
        if all(p % q != 0 for q in range(2, int(p**0.5) + 1)):
            step *= p
    d_min = max(1, max(v // (i + 1) for i, v in enumerate(vals)))
    d = ((d_min + step - 1) // step) * step
    while True:
        mods = [1 + (i + 1) * d for i in range(k)]
        if all(mods[i] > vals[i] for i in range(k)):
            ok = True
            for i in range(k):
                for j in range(i + 1, k):
                    if gcd(mods[i], mods[j]) != 1:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                break
        d += step

    M = 1
    for mod in mods:
        M *= mod
    c = 0
    for v, mod in zip(vals, mods):
        Mi = M // mod
        c = (c + v * Mi * pow(Mi, -1, mod)) % M

    for i, v in enumerate(vals):
        assert c % (1 + (i + 1) * d) == v
    return c, d


def main():
    parser = argparse.ArgumentParser(description="Generate CRT lower-bound witnesses.")
    parser.add_argument("preset", choices=sorted(PRESETS.keys()))
    args = parser.parse_args()

    n, m, table = PRESETS[args.preset]
    trace = simulate(n, m, table)
    steps = len(trace) - 1

    tm_vals = [pair3_nat(o, d, s2) for row in table for (o, d, s2) in row]
    mc, md = crt_beta(tm_vals)

    tr_vals = [pair3_nat(s, L, R) for (s, L, R) in trace]
    wc, wd = crt_beta(tr_vals)

    print(f"Preset: {args.preset} (n={n}, m={m}, steps={steps})")
    print(f"mc = {mc}")
    print(f"md = {md}")
    print(f"wc = {wc}")
    print(f"wd = {wd}")


if __name__ == "__main__":
    main()
