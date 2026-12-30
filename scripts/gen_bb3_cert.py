#!/usr/bin/env python3
"""Generate the Tree Normal Form (TNF) certificate file `BeaverFoundations/BB3Cert.lean`.

Enumerates the 5,417 TNF nodes of BB(3, 2) <= 21 using:
- Root mirror symmetry (dir = 1)
- State-permutation symmetry (next_state <= max_state + 1)
- Last-undefined-transition pruning (count_undef <= 1)
- Loops deciders (Cycler, Right/Left Translated Cycler)
- Closed Tape Language (CTL) decider (matching `BeaverFoundations/Deciders/CTL.lean` 1-to-1)

Usage:
    python3 scripts/gen_bb3_cert.py
"""

from pathlib import Path

B = 21


def step_ptm(ptm, s, L, R):
    r = R % 2
    tr = ptm[s][r]
    if tr is None:
        return None
    out, d, s2 = tr
    if d == 1:
        return (s2, 2 * L + out, R // 2)
    return (s2, L // 2, L % 2 + 2 * out + 4 * (R // 2))


def run_partial(ptm, c, k):
    for _ in range(k):
        if c[0] >= 3:
            return None
        nxt = step_ptm(ptm, c[0], c[1], c[2])
        if nxt is None:
            return None
        c = nxt
    return c


def sim_until_undef(ptm, budget):
    s, L, R = 0, 0, 0
    trace = [(0, 0, 0)]
    for k in range(budget):
        if ptm[s][R % 2] is None:
            return ("undef", k, s, R % 2)
        s, L, R = step_ptm(ptm, s, L, R)
        trace.append((s, L, R))
    return ("ranOut", trace)


# --- Loops deciders (exact mirror of `BeaverFoundations/Deciders/Loops.lean`) ---


def check_cycler(ptm, t0, p):
    if p == 0:
        return False
    c0 = run_partial(ptm, (0, 0, 0), t0)
    if c0 is None:
        return False
    return run_partial(ptm, c0, p) == c0 and c0[0] < 3


def check_trans_r(ptm, t0, p, w0):
    if p == 0:
        return False
    c0 = run_partial(ptm, (0, 0, 0), t0)
    if c0 is None:
        return False
    M = 1 << w0
    s, L, R, w = c0[0], c0[1] % M, c0[2], w0
    for _ in range(p):
        if s >= 3:
            return False
        tr = ptm[s][R % 2]
        if tr is None:
            return False
        out, d, s2 = tr
        if d == 0:
            if w == 0:
                return False
            L, R, w = L // 2, L % 2 + 2 * out + 4 * (R // 2), w - 1
        else:
            L, R, w = 2 * L + out, R // 2, w + 1
        s = s2
    return w >= w0 and s == c0[0] and R == c0[2] and (L % M) == (c0[1] % M) and s < 3


def check_trans_l(ptm, t0, p, w0):
    if p == 0 or w0 == 0:
        return False
    c0 = run_partial(ptm, (0, 0, 0), t0)
    if c0 is None:
        return False
    M = 1 << w0
    s, L, R, w = c0[0], c0[1], c0[2] % M, w0
    for _ in range(p):
        if s >= 3 or w == 0:
            return False
        tr = ptm[s][R % 2]
        if tr is None:
            return False
        out, d, s2 = tr
        if d == 0:
            L, R, w = L // 2, L % 2 + 2 * out + 4 * (R // 2), w + 1
        else:
            if w <= 1:
                return False
            L, R, w = 2 * L + out, R // 2, w - 1
        s = s2
    return w >= w0 and s == c0[0] and L == c0[1] and (R % M) == (c0[2] % M) and s < 3


def find_loop(ptm, trace, max_w=12):
    seen = {}
    for t, c in enumerate(trace):
        if c in seen:
            t0, p = seen[c], t - seen[c]
            if check_cycler(ptm, t0, p):
                return ("cycler", t0, p)
        seen[c] = t
    n = len(trace)
    for t1 in range(1, n):
        s1, L1, R1 = trace[t1]
        for t0 in range(t1):
            s0, L0, R0 = trace[t0]
            if s0 != s1:
                continue
            p = t1 - t0
            if R0 == R1:
                for w0 in range(max_w + 1):
                    if check_trans_r(ptm, t0, p, w0):
                        return ("transR", t0, p, w0)
            if L0 == L1:
                for w0 in range(1, max_w + 1):
                    if check_trans_l(ptm, t0, p, w0):
                        return ("transL", t0, p, w0)
    return None


# --- CTL verifier & finder (exact mirror of `BeaverFoundations/Deciders/CTL.lean`) ---


def pop_bit_lean(pat):
    if not pat:
        return [(False, ())]
    a, rest = pat[0], pat[1:]
    if a[0] == "b":
        return [(a[1], rest)]
    if a[0] == "s1":
        return pop_bit_lean(rest) + [(a[1], pat)]
    if a[0] == "s2":
        return pop_bit_lean(rest) + [(a[1], (("b", a[2]),) + pat)]
    if a[0] == "B2":
        _, s1, s2, s3 = a
        tail = (a,)
        res = [(False, (("b", False),) + tail)]
        if s1:
            res.append((True, (("b", False),) + tail))
        if s2:
            res.append((False, (("b", True),) + tail))
        if s3:
            res.append((True, (("b", True),) + tail))
        return res
    raise ValueError(f"Unknown atom: {a}")


def pair_in_lean(s1, s2, s3, b0, b1):
    if not b0 and not b1:
        return True
    if b0 and not b1:
        return s1
    if not b0 and b1:
        return s2
    return s3


def in_block2_lean(s1, s2, s3, spec):
    if s1 and s2 and s3:
        return True
    if not spec:
        return True
    a, rest = spec[0], spec[1:]
    if a[0] == "B2":
        _, t1, t2, t3 = a
        return (not t1 or s1) and (not t2 or s2) and (not t3 or s3)
    if a[0] == "b":
        if not rest:
            return pair_in_lean(s1, s2, s3, a[1], False)
        if rest[0][0] == "b":
            return pair_in_lean(s1, s2, s3, a[1], rest[0][1]) and in_block2_lean(
                s1, s2, s3, rest[1:]
            )
        return False
    if a[0] == "s2":
        return pair_in_lean(s1, s2, s3, a[1], a[2]) and in_block2_lean(
            s1, s2, s3, rest
        )
    return False


def subsumes_lean(gen, spec):
    if gen == spec:
        return True
    if not gen:
        if not spec:
            return True
        a, srest = spec[0], spec[1:]
        if a in (("b", False), ("s1", False), ("s2", False, False)):
            return subsumes_lean((), srest)
        if a == ("B2", False, False, False):
            return True
        return False
    g, grest = gen[0], gen[1:]
    if g[0] == "b":
        if not spec:
            return (not g[1]) and subsumes_lean(grest, ())
        if spec[0][0] == "b":
            return g[1] == spec[0][1] and subsumes_lean(grest, spec[1:])
        return False
    if g[0] == "s1":
        if subsumes_lean(grest, spec):
            return True
        if spec and spec[0][0] in ("s1", "b"):
            return g[1] == spec[0][1] and subsumes_lean(gen, spec[1:])
        return False
    if g[0] == "s2":
        if subsumes_lean(grest, spec):
            return True
        if not spec:
            return False
        a, srest = spec[0], spec[1:]
        if a[0] == "s2":
            return g[1] == a[1] and g[2] == a[2] and subsumes_lean(gen, srest)
        if a[0] == "b":
            if not srest:
                return g[1] == a[1] and (not g[2]) and subsumes_lean(gen, ())
            if srest[0][0] == "b":
                return (
                    g[1] == a[1]
                    and g[2] == srest[0][1]
                    and subsumes_lean(gen, srest[1:])
                )
        return False
    if g[0] == "B2":
        return in_block2_lean(g[1], g[2], g[3], spec)
    return False


def check_ctl_lean(ptm, inv):
    if not any(
        s == 0 and subsumes_lean(L, ()) and subsumes_lean(R, ()) for s, L, R in inv
    ):
        return False
    for s, L, R in inv:
        if s >= 3:
            return False
        for r, Rrem in pop_bit_lean(R):
            tr = ptm[s][1 if r else 0]
            if tr is None or tr[2] >= 3:
                return False
            out, d, s2 = tr
            outB = out == 1
            if d == 1:
                L2 = (("b", outB),) + L
                if not any(
                    si == s2 and subsumes_lean(Li, L2) and subsumes_lean(Ri, Rrem)
                    for si, Li, Ri in inv
                ):
                    return False
            else:
                for l, Lrem in pop_bit_lean(L):
                    R2 = (("b", l), ("b", outB)) + Rrem
                    if not any(
                        si == s2 and subsumes_lean(Li, Lrem) and subsumes_lean(Ri, R2)
                        for si, Li, Ri in inv
                    ):
                        return False
    return True


def norm_pat(pat):
    p = list(pat)
    for i, x in enumerate(p):
        if x[0] == "B2":
            return tuple(p[: i + 1])
    while p and p[-1] in (("b", False), ("s1", False), ("s2", False, False)):
        p.pop()
    res = []
    for x in p:
        if res and res[-1] == x and x[0] in ("s1", "s2"):
            continue
        res.append(x)
    return tuple(res)


def gen_mode(pat, mode):
    pat = norm_pat(pat)
    if mode == "any0":
        return (("B2", True, True, True),) if len(pat) > 0 else pat
    if mode == "any1":
        return norm_pat(pat[:1] + (("B2", True, True, True),)) if len(pat) > 1 else pat
    if mode == "any2":
        return norm_pat(pat[:2] + (("B2", True, True, True),)) if len(pat) > 2 else pat
    if mode == "simple":
        out = []
        i = 0
        while i < len(pat):
            if (
                pat[i][0] == "b"
                and i + 1 < len(pat)
                and (pat[i + 1] == pat[i] or pat[i + 1] == ("s1", pat[i][1]))
            ):
                b = pat[i][1]
                j = i + 1
                while j < len(pat) and (pat[j] == ("b", b) or pat[j] == ("s1", b)):
                    j += 1
                out.append(("s1", b))
                i = j
                continue
            out.append(pat[i])
            i += 1
        return norm_pat(tuple(out))
    if mode == "pair_first":
        out = []
        i = 0
        while i < len(pat):
            if (
                i + 2 < len(pat)
                and pat[i][0] == "b"
                and pat[i + 1][0] == "b"
                and pat[i + 2] == ("s2", pat[i][1], pat[i + 1][1])
            ):
                out.append(pat[i + 2])
                i += 3
                continue
            if i + 3 < len(pat) and all(pat[i + k][0] == "b" for k in range(4)):
                p1 = (pat[i][1], pat[i + 1][1])
                p2 = (pat[i + 2][1], pat[i + 3][1])
                if p1 == p2:
                    out.append(("s2", p1[0], p1[1]))
                    i += 4
                    continue
            out.append(pat[i])
            i += 1
        return norm_pat(tuple(out))
    if mode == "keep1_pair":
        out = []
        i = 0
        while i < len(pat):
            if i + 3 < len(pat) and all(pat[i + k][0] == "b" for k in range(4)):
                p1 = (pat[i][1], pat[i + 1][1])
                p2 = (pat[i + 2][1], pat[i + 3][1])
                if p1 == p2:
                    out.append(("b", p1[0]))
                    out.append(("b", p1[1]))
                    out.append(("s2", p1[0], p1[1]))
                    i += 4
                    continue
            if (
                i + 2 < len(pat)
                and pat[i][0] == "b"
                and pat[i + 1][0] == "b"
                and pat[i + 2] == ("s2", pat[i][1], pat[i + 1][1])
            ):
                out.append(pat[i + 2])
                i += 3
                continue
            out.append(pat[i])
            i += 1
        return norm_pat(tuple(out))
    raise ValueError(f"Unknown mode: {mode}")


def gen_s2_pat(pat, b2atom):
    pat = norm_pat(pat)
    for keep in range(min(3, len(pat))):
        if subsumes_lean((b2atom,), pat[keep:]):
            return norm_pat(pat[:keep] + (b2atom,))
    return gen_mode(pat, "pair_first")


def find_ctl_lean(ptm, max_size=120):
    strategies = [
        ("same", m)
        for m in ["any0", "any1", "any2", "simple", "pair_first", "keep1_pair"]
    ]
    b2s = [
        ("B2", True, False, False),
        ("B2", False, True, False),
        ("B2", True, True, True),
    ]
    for side in ["R", "L"]:
        for b2 in b2s:
            strategies.append((side, b2))
    for kind, arg in strategies:
        inv = [(0, (), ())]
        queue = [(0, (), ())]
        ok = True
        while queue:
            if len(inv) > max_size:
                ok = False
                break
            s, L, R = queue.pop(0)
            for r, Rrem in pop_bit_lean(R):
                tr = ptm[s][1 if r else 0]
                if tr is None or tr[2] >= 3:
                    ok = False
                    break
                out, d, s2 = tr
                outB = out == 1
                if d == 1:
                    nexts = [(s2, (("b", outB),) + L, Rrem)]
                else:
                    nexts = [
                        (s2, Lrem, (("b", l), ("b", outB)) + Rrem)
                        for l, Lrem in pop_bit_lean(L)
                    ]
                for s_n, L_n, R_n in nexts:
                    if any(
                        si == s_n
                        and subsumes_lean(Li, L_n)
                        and subsumes_lean(Ri, R_n)
                        for si, Li, Ri in inv
                    ):
                        continue
                    if kind == "same":
                        L_g, R_g = gen_mode(L_n, arg), gen_mode(R_n, arg)
                    elif kind == "R":
                        L_g, R_g = gen_mode(L_n, "pair_first"), gen_s2_pat(R_n, arg)
                    else:
                        L_g, R_g = gen_s2_pat(L_n, arg), gen_mode(R_n, "pair_first")
                    if any(
                        si == s_n
                        and subsumes_lean(Li, L_g)
                        and subsumes_lean(Ri, R_g)
                        for si, Li, Ri in inv
                    ):
                        continue
                    inv.append((s_n, L_g, R_g))
                    queue.append((s_n, L_g, R_g))
            if not ok:
                break
        if ok and check_ctl_lean(ptm, inv):
            return inv
    return None


# --- TNF enumeration & Lean code generation ---


def branch_transitions(max_state, is_root):
    dirs = [1] if is_root else [0, 1]
    states = [s for s in range(3) if s <= max_state + 1]
    return [(out, d, s2) for out in [0, 1] for d in dirs for s2 in states]


def build_cert(ptm, max_state, is_root):
    res = sim_until_undef(ptm, 100)
    if res[0] == "undef":
        _, k, s, r = res
        assert k + 1 <= B, f"Found machine halting at step {k + 1} > {B}"
        if sum(1 for row in ptm for x in row if x is None) <= 1:
            return ("haltLeaf", k)
        children = []
        for tr in branch_transitions(max_state, is_root):
            ptm2 = [list(row) for row in ptm]
            ptm2[s][r] = tr
            children.append(build_cert(ptm2, max(max_state, tr[2]), False))
        return ("branch", k, children)
    else:
        _, trace = res
        lc = find_loop(ptm, trace, 12)
        if lc is not None:
            return ("loop", lc)
        inv = find_ctl_lean(ptm, 120)
        assert inv is not None, f"Failed to decide {ptm}"
        return ("ctl", inv)


def count_nodes(cert):
    return 1 + sum(count_nodes(c) for c in cert[2]) if cert[0] == "branch" else 1


def fmt_bool(b):
    return "true" if b else "false"


def fmt_atom(a):
    if a[0] == "b":
        return f"b{1 if a[1] else 0}"
    if a[0] == "s1":
        return f"s{1 if a[1] else 0}"
    if a[0] == "s2":
        return f"p{1 if a[1] else 0}{1 if a[2] else 0}"
    if a[0] == "B2":
        return f"B2 {fmt_bool(a[1])} {fmt_bool(a[2])} {fmt_bool(a[3])}"
    raise ValueError(f"Unknown atom: {a}")


def fmt_pat(pat):
    if not pat:
        return "[]"
    return "[" + ", ".join(fmt_atom(a) for a in pat) + "]"


def fmt_cert(c):
    if c[0] == "haltLeaf":
        return f"H {c[1]}"
    if c[0] == "loop":
        lc = c[1]
        if lc[0] == "cycler":
            return f"C {lc[1]} {lc[2]}"
        if lc[0] == "transR":
            return f"R {lc[1]} {lc[2]} {lc[3]}"
        if lc[0] == "transL":
            return f"L {lc[1]} {lc[2]} {lc[3]}"
    if c[0] == "ctl":
        entries = ", ".join(f"E {s} {fmt_pat(L)} {fmt_pat(R)}" for s, L, R in c[1])
        return f"K [{entries}]"
    if c[0] == "branch":
        chs = ", ".join(fmt_cert(x) for x in c[2])
        return f"N {c[1]} [{chs}]"
    raise ValueError(f"Unknown cert node: {c}")


def fmt_tr(tr):
    return f"⟨⟨{tr[0]}, by omega⟩, ⟨{tr[1]}, by omega⟩, ⟨{tr[2]}, by omega⟩⟩"


def fmt_and_chain(terms):
    res = "true"
    for t in reversed(terms):
        res = f"({t} && {res})"
    return res


def emit_lean(cert) -> str:
    lines = [
        "import BeaverFoundations.TNF",
        "",
        "/-!",
        "# Precomputed TNF Certificate Tree for `BB(3, 2) ≤ 21`",
        "",
        "This file is generated by `scripts/gen_bb3_cert.py`. It contains the 5,417-node",
        "Tree Normal Form certificate for `BB(3, 2) ≤ 21` (using mirror symmetry,",
        "state-permutation symmetry, last-undefined-transition pruning, Loops, and",
        "Closed Tape Languages), verified purely by Lean's kernel (`by decide`).",
        "-/",
        "",
        "namespace BeaverFoundations.BB3Cert",
        "",
        "private abbrev H := TNFCert.haltLeaf",
        "private abbrev C (t0 p : ℕ) : TNFCert := .loop (.cycler t0 p)",
        "private abbrev R (t0 p w0 : ℕ) : TNFCert := .loop (.transR t0 p w0)",
        "private abbrev L (t0 p w0 : ℕ) : TNFCert := .loop (.transL t0 p w0)",
        "private abbrev K := TNFCert.ctl",
        "private abbrev N := TNFCert.branch",
        "private abbrev E (s : ℕ) (l r : TapePat) : CTLEntry := ⟨s, l, r⟩",
        "private abbrev b0 : TapeAtom := .bit false",
        "private abbrev b1 : TapeAtom := .bit true",
        "private abbrev s0 : TapeAtom := .star1 false",
        "private abbrev s1 : TapeAtom := .star1 true",
        "private abbrev p00 : TapeAtom := .star2 false false",
        "private abbrev p01 : TapeAtom := .star2 false true",
        "private abbrev p10 : TapeAtom := .star2 true false",
        "private abbrev p11 : TapeAtom := .star2 true true",
        "private abbrev B2 := TapeAtom.block2",
        "",
    ]

    root_trs = branch_transitions(0, True)
    root_child_names = []
    root_check_terms = []

    for ri, (rtr, rch) in enumerate(zip(root_trs, cert[2])):
        rname = f"cert_r{ri}"
        root_child_names.append(rname)
        ptm1 = f"(updatePTM (emptyPTM 3 2) ⟨0, by omega⟩ ⟨0, by omega⟩ {fmt_tr(rtr)})"
        ms1 = max(0, rtr[2])
        root_check_terms.append(f"verifyTNFNode 21 {ptm1} {ms1} false {rname}")

        if rch[0] != "branch":
            lines.append(f"private def {rname} : TNFCert := {fmt_cert(rch)}")
            lines.append(
                f"private lemma ok_r{ri} : verifyTNFNode 21 {ptm1} {ms1} false {rname} = true := by decide"
            )
            lines.append("")
            continue

        sub_trs = branch_transitions(ms1, False)
        sub_names = []
        sub_check_terms = []
        for si, (str2, sch) in enumerate(zip(sub_trs, rch[2])):
            sname = f"cert_r{ri}_s{si}"
            sub_names.append(sname)
            ptm2 = f"(updatePTM {ptm1} ⟨1, by omega⟩ ⟨0, by omega⟩ {fmt_tr(str2)})"
            ms2 = max(ms1, str2[2])
            term = f"verifyTNFNode 21 {ptm2} {ms2} false {sname}"
            sub_check_terms.append(term)
            lines.append(f"private def {sname} : TNFCert := {fmt_cert(sch)}")
            lines.append(f"private lemma ok_r{ri}_s{si} : {term} = true := by decide")
            lines.append("")

        lines.append(f"private def {rname} : TNFCert := N {rch[1]} [{', '.join(sub_names)}]")
        ok_names = ", ".join(f"ok_r{ri}_s{si}" for si in range(len(sub_trs)))
        lines.append(f"private lemma ok_r{ri} : verifyTNFNode 21 {ptm1} {ms1} false {rname} = true := by")
        lines.append(f"  change {fmt_and_chain(sub_check_terms)} = true")
        lines.append(f"  rw [{ok_names}]")
        lines.append("  rfl")
        lines.append("")

    lines.append(f"def bb3Cert : TNFCert := N {cert[1]} [{', '.join(root_child_names)}]")
    lines.append("")
    root_ok_names = ", ".join(f"ok_r{ri}" for ri in range(len(root_trs)))
    lines.append("theorem bb3_upper_check : verifyTNF 3 21 bb3Cert = true := by")
    lines.append(f"  change {fmt_and_chain(root_check_terms)} = true")
    lines.append(f"  rw [{root_ok_names}]")
    lines.append("  rfl")
    lines.append("")
    lines.append("end BeaverFoundations.BB3Cert")
    return "\n".join(lines) + "\n"


def main():
    repo_root = Path(__file__).resolve().parent.parent
    out_path = repo_root / "BeaverFoundations" / "BB3Cert.lean"
    cert = build_cert([[None, None], [None, None], [None, None]], 0, True)
    total = count_nodes(cert)
    lean_src = emit_lean(cert)
    out_path.write_text(lean_src)
    print(f"Generated {out_path} ({total} TNF nodes, {len(lean_src)} bytes)")


if __name__ == "__main__":
    main()
