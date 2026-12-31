#!/usr/bin/env python3
"""Generate the Lean 4 TNF certificate file `BeaverFoundations/BB2x3Cert.lean` for BB(2, 3) <= 38.

The generated certificate uses:
- Mirror symmetry at the root (`dir = 1`),
- State-permutation symmetry (`s' <= maxState + 1`),
- Last-undefined-transition pruning (`countUndef <= 1`),
- Loops (`cycler`, `transR`, `transL`),
- Base-3 overlapping `NGramCPS` (`w = 1..3`),
- Base-3 Closed Tape Languages (`CTL3`: `dig`, `star1`, `star2`).

Every leaf certificate is validated in Python against exact mirrors of the Lean checkers
before emitting `BeaverFoundations/BB2x3Cert.lean`.

Usage:
    python3 scripts/gen_bb2x3_cert.py
"""

from collections import Counter, deque
from pathlib import Path

N = 2
M = 3
B = 38
MAX_STEPS = 400
MAX_W = 14


def tape_step(d: int, out: int, L: int, R: int) -> tuple[int, int]:
    if d == 0:
        return (L // M, L % M + M * out + M * M * (R // M))
    else:
        return (M * L + out, R // M)


def step_partial(ptm, c):
    s, L, R = c
    if s >= N:
        return None
    tr = ptm[s][R % M]
    if tr is None:
        return None
    out, d, s2 = tr
    L2, R2 = tape_step(d, out, L, R)
    return (s2, L2, R2)


def run_partial(ptm, c, k):
    for _ in range(k):
        c = step_partial(ptm, c)
        if c is None:
            return None
    return c


def check_cycler(ptm, c0, p):
    if p == 0 or c0[0] >= N:
        return False
    c = c0
    for _ in range(p):
        if c[0] >= N:
            return False
        c = step_partial(ptm, c)
        if c is None:
            return False
    return c == c0


def check_trans_r(ptm, c0, p, w0):
    if p == 0 or c0[0] >= N:
        return False
    pw = M ** w0
    s, L, R, w = c0[0], c0[1] % pw, c0[2], w0
    for _ in range(p):
        if s >= N:
            return False
        tr = ptm[s][R % M]
        if tr is None:
            return False
        out, d, s2 = tr
        if d == 0:
            if w == 0:
                return False
            R = L % M + M * out + M * M * (R // M)
            L = L // M
            w -= 1
        else:
            L = M * L + out
            R = R // M
            w += 1
        s = s2
    return w >= w0 and s == c0[0] and R == c0[2] and (L % pw) == (c0[1] % pw) and s < N


def check_trans_l(ptm, c0, p, w0):
    if p == 0 or w0 == 0 or c0[0] >= N:
        return False
    pw = M ** w0
    s, L, R, w = c0[0], c0[1], c0[2] % pw, w0
    for _ in range(p):
        if s >= N or w == 0:
            return False
        tr = ptm[s][R % M]
        if tr is None:
            return False
        out, d, s2 = tr
        if d == 0:
            R = L % M + M * out + M * M * (R // M)
            L = L // M
            w += 1
        else:
            if w <= 1:
                return False
            L = M * L + out
            R = R // M
            w -= 1
        s = s2
    return w >= w0 and s == c0[0] and L == c0[1] and (R % pw) == (c0[2] % pw) and s < N


def find_loop(ptm, trace):
    seen = {}
    for t, c in enumerate(trace):
        if c in seen:
            t0 = seen[c]
            p = t - t0
            if check_cycler(ptm, trace[t0], p):
                return ("C", t0, p)
        else:
            seen[c] = t
    by_sR = {}
    for t, c in enumerate(trace):
        key = (c[0], c[2])
        if key in by_sR:
            for t0 in by_sR[key]:
                p = t - t0
                for w0 in range(MAX_W + 1):
                    if check_trans_r(ptm, trace[t0], p, w0):
                        return ("R", t0, p, w0)
            by_sR[key].append(t)
        else:
            by_sR[key] = [t]
    by_sL = {}
    for t, c in enumerate(trace):
        key = (c[0], c[1])
        if key in by_sL:
            for t0 in by_sL[key]:
                p = t - t0
                for w0 in range(1, MAX_W + 1):
                    if check_trans_l(ptm, trace[t0], p, w0):
                        return ("L", t0, p, w0)
            by_sL[key].append(t)
        else:
            by_sL[key] = [t]
    return None


# ---- Base-3 NGramCPS ----

def check_ngram_lean(ptm, cert):
    w, sL, sR, sCfg = cert
    if w == 0:
        return False
    P = M ** w
    Plo = M ** (w - 1)
    sL_set = set(sL)
    sR_set = set(sR)
    sCfg_set = set(sCfg)
    if 0 not in sL_set or 0 not in sR_set or (0, 0, 0) not in sCfg_set:
        return False
    for s, lw, rw in sCfg:
        if not (0 <= s < N and 0 <= lw < P and 0 <= rw < P):
            return False
        tr = ptm[s][rw % M]
        if tr is None:
            return False
        out, d, nxt = tr
        if not (0 <= nxt < N):
            return False
        if d == 1:
            lw2 = (M * lw + out) % P
            rwHi = rw // M
            if lw2 not in sL_set:
                return False
            for r2 in sR:
                if r2 % Plo == rwHi and (nxt, lw2, r2) not in sCfg_set:
                    return False
        else:
            ldig = lw % M
            rmid = M * (rw // M) + out
            rw2 = (M * rmid + ldig) % P
            lwHi = lw // M
            if rmid not in sR_set or rw2 not in sR_set:
                return False
            for l2 in sL:
                if l2 % Plo == lwHi and (nxt, l2, rw2) not in sCfg_set:
                    return False
    return True


def find_ngram(ptm, max_w=3):
    for w in range(1, max_w + 1):
        P = M ** w
        Plo = M ** (w - 1)
        sL = {0}
        sR = {0}
        sCfg = {(0, 0, 0)}
        changed = True
        ok = True
        while changed and ok:
            changed = False
            for s, lw, rw in list(sCfg):
                tr = ptm[s][rw % M]
                if tr is None or tr[2] >= N:
                    ok = False
                    break
                out, d, nxt = tr
                if d == 1:
                    lw2 = (M * lw + out) % P
                    if lw2 not in sL:
                        sL.add(lw2)
                        changed = True
                    rwHi = rw // M
                    for r2 in list(sR):
                        if r2 % Plo == rwHi:
                            st = (nxt, lw2, r2)
                            if st not in sCfg:
                                sCfg.add(st)
                                changed = True
                else:
                    ldig = lw % M
                    rmid = M * (rw // M) + out
                    rw2 = (M * rmid + ldig) % P
                    if rmid not in sR:
                        sR.add(rmid)
                        changed = True
                    if rw2 not in sR:
                        sR.add(rw2)
                        changed = True
                    lwHi = lw // M
                    for l2 in list(sL):
                        if l2 % Plo == lwHi:
                            st = (nxt, l2, rw2)
                            if st not in sCfg:
                                sCfg.add(st)
                                changed = True
        if ok:
            cert = (w, sorted(sL), sorted(sR), sorted(sCfg))
            assert check_ngram_lean(ptm, cert)
            return cert
    return None


# ---- Base-3 CTL3 ----

def pop_dig3(pat):
    if not pat:
        return [(0, ())]
    a = pat[0]
    rest = pat[1:]
    if a[0] == "d":
        return [(a[1], rest)]
    elif a[0] == "s1":
        return pop_dig3(rest) + [(a[1], pat)]
    elif a[0] == "s2":
        return pop_dig3(rest) + [(a[1], (("d", a[2]),) + pat)]
    raise ValueError(a)


def subsumes3_fuel(fuel, gen, spec):
    if fuel == 0:
        return False
    if gen == spec:
        return True
    if not gen:
        if not spec:
            return True
        a = spec[0]
        if a[0] == "d":
            return a[1] == 0 and subsumes3_fuel(fuel - 1, (), spec[1:])
        if a[0] == "s1":
            return a[1] == 0 and subsumes3_fuel(fuel - 1, (), spec[1:])
        if a[0] == "s2":
            return a[1] == 0 and a[2] == 0 and subsumes3_fuel(fuel - 1, (), spec[1:])
        return False
    ga = gen[0]
    grest = gen[1:]
    if ga[0] == "d":
        if not spec:
            return ga[1] == 0 and subsumes3_fuel(fuel - 1, grest, ())
        if spec[0][0] == "d":
            return ga[1] == spec[0][1] and subsumes3_fuel(fuel - 1, grest, spec[1:])
        return False
    if ga[0] == "s1":
        if subsumes3_fuel(fuel - 1, grest, spec):
            return True
        if spec and spec[0][0] in ("s1", "d") and spec[0][1] == ga[1]:
            return subsumes3_fuel(fuel - 1, gen, spec[1:])
        return False
    if ga[0] == "s2":
        if subsumes3_fuel(fuel - 1, grest, spec):
            return True
        if spec and spec[0] == ga:
            return subsumes3_fuel(fuel - 1, gen, spec[1:])
        if len(spec) >= 2 and spec[0] == ("d", ga[1]) and spec[1] == ("d", ga[2]):
            return subsumes3_fuel(fuel - 1, gen, spec[2:])
        if len(spec) == 1 and spec[0] == ("d", ga[1]) and ga[2] == 0:
            return subsumes3_fuel(fuel - 1, gen, ())
        return False
    return False


def subsumes3(gen, spec):
    return subsumes3_fuel(len(gen) + len(spec) + 1, gen, spec)


def check_ctl3_lean(ptm, inv):
    if not any(e[0] == 0 and subsumes3(e[1], ()) and subsumes3(e[2], ()) for e in inv):
        return False
    for s, L, R in inv:
        if not (0 <= s < N):
            return False
        for r, Rrem in pop_dig3(R):
            tr = ptm[s][r]
            if tr is None:
                return False
            out, d, nxt = tr
            if not (0 <= nxt < N):
                return False
            if d == 1:
                L2 = (("d", out),) + L
                R2 = Rrem
                if not any(e2[0] == nxt and subsumes3(e2[1], L2) and subsumes3(e2[2], R2) for e2 in inv):
                    return False
            else:
                for l, Lrem in pop_dig3(L):
                    L2 = Lrem
                    R2 = (("d", l), ("d", out)) + Rrem
                    if not any(e2[0] == nxt and subsumes3(e2[1], L2) and subsumes3(e2[2], R2) for e2 in inv):
                        return False
    return True


def generalize_pat3(pat, mode, keep):
    out = []
    i = 0
    n = len(pat)
    while i < n:
        if i + 1 < n and pat[i] == pat[i + 1] and pat[i][0] in ("s1", "s2"):
            i += 1
            continue
        if pat[i][0] == "d":
            d = pat[i][1]
            j = i
            while j < n and pat[j] == ("d", d):
                j += 1
            cnt = j - i
            has_s1 = j < n and pat[j] == ("s1", d)
            has_s2 = j < n and pat[j] == ("s2", d, d)
            if mode == "s1" and (has_s1 or cnt >= keep + 2):
                for _ in range(min(cnt, keep)):
                    out.append(("d", d))
                out.append(("s1", d))
                i = j + (1 if has_s1 else 0)
                continue
            if mode == "s2" and (has_s2 or cnt >= 2 * keep + 2):
                rem = cnt % 2
                k_blks = min((cnt - rem) // 2, keep)
                for _ in range(rem + 2 * k_blks):
                    out.append(("d", d))
                out.append(("s2", d, d))
                i = j + (1 if has_s2 else 0)
                continue
        if i + 1 < n and pat[i][0] == "d" and pat[i + 1][0] == "d" and pat[i][1] != pat[i + 1][1]:
            d0, d1 = pat[i][1], pat[i + 1][1]
            j = i
            while j + 1 < n and pat[j] == ("d", d0) and pat[j + 1] == ("d", d1):
                j += 2
            pairs = (j - i) // 2
            has_s2 = j < n and pat[j] == ("s2", d0, d1)
            if has_s2 or pairs >= keep + 2:
                for _ in range(min(pairs, keep)):
                    out.append(("d", d0))
                    out.append(("d", d1))
                out.append(("s2", d0, d1))
                i = j + (1 if has_s2 else 0)
                continue
        out.append(pat[i])
        i += 1
    while out and out[-1] == ("d", 0):
        out.pop()
    return tuple(out)


def find_ctl3(ptm):
    modes = [
        ("s1", 0, "s1", 0),
        ("s1", 1, "s1", 1),
        ("s2", 0, "s2", 0),
        ("s2", 1, "s2", 1),
        ("s1", 1, "s2", 1),
        ("s2", 1, "s1", 1),
        ("s1", 0, "s2", 1),
        ("s2", 1, "s1", 0),
        ("s2", 0, "s1", 1),
        ("s1", 1, "s2", 0),
        ("s1", 2, "s1", 2),
        ("s2", 2, "s2", 2),
    ]
    for mL, kL, mR, kR in modes:
        seen = {(0, (), ())}
        q = deque([(0, (), ())])
        ok = True
        while q and ok:
            if len(seen) > 120:
                ok = False
                break
            s, L, R = q.popleft()
            for r, Rrem in pop_dig3(R):
                tr = ptm[s][r]
                if tr is None or tr[2] >= N:
                    ok = False
                    break
                out, d, nxt = tr
                if d == 1:
                    L2 = generalize_pat3((("d", out),) + L, mL, kL)
                    R2 = generalize_pat3(Rrem, mR, kR)
                    st = (nxt, L2, R2)
                    if st not in seen:
                        seen.add(st)
                        q.append(st)
                else:
                    for l, Lrem in pop_dig3(L):
                        L2 = generalize_pat3(Lrem, mL, kL)
                        R2 = generalize_pat3((("d", l), ("d", out)) + Rrem, mR, kR)
                        st = (nxt, L2, R2)
                        if st not in seen:
                            seen.add(st)
                            q.append(st)
        if ok:
            inv = sorted(seen)
            if check_ctl3_lean(ptm, inv):
                return inv
    return None


def branch_transitions(max_state, is_root):
    dirs = [1] if is_root else [0, 1]
    states = [s for s in range(N) if s <= max_state + 1]
    return [(out, d, s) for out in range(M) for d in dirs for s in states]


stats = Counter()


def build_cert(ptm, max_state, is_root):
    c = (0, 0, 0)
    trace = [c]
    for k in range(MAX_STEPS):
        s, L, R = c
        r = R % M
        if ptm[s][r] is None:
            assert k + 1 <= B, f"Halting step {k+1} > {B}"
            undef = sum(1 for ss in range(N) for rr in range(M) if ptm[ss][rr] is None)
            if undef <= 1:
                stats["haltLeaf"] += 1
                return ("H", k)
            stats["branch"] += 1
            children = []
            for out, d, s2 in branch_transitions(max_state, is_root):
                ptm[s][r] = (out, d, s2)
                children.append(build_cert(ptm, max(max_state, s2), False))
            ptm[s][r] = None
            return ("N", k, children)
        c = step_partial(ptm, c)
        trace.append(c)

    lp = find_loop(ptm, trace)
    if lp is not None:
        stats[f"loop_{lp[0]}"] += 1
        return lp

    ng = find_ngram(ptm, max_w=3)
    if ng is not None:
        stats[f"ngram_w{ng[0]}"] += 1
        return ("G", ng)

    ctl = find_ctl3(ptm)
    if ctl is not None:
        stats["ctl3"] += 1
        return ("K", ctl)

    raise RuntimeError(f"Undecided BB(2,3) machine: {ptm}")


# ---- Lean serialization ----

def fmt_atom3(a):
    if a[0] == "d":
        return f"d{a[1]}"
    if a[0] == "s1":
        return f"s{a[1]}"
    if a[0] == "s2":
        return f"p{a[1]}{a[2]}"
    raise ValueError(a)


def fmt_pat3(pat):
    return "[" + ", ".join(fmt_atom3(a) for a in pat) + "]"


def fmt_cert(node):
    tag = node[0]
    if tag == "H":
        return f"H {node[1]}"
    if tag == "C":
        return f"C {node[1]} {node[2]}"
    if tag == "R":
        return f"R {node[1]} {node[2]} {node[3]}"
    if tag == "L":
        return f"L {node[1]} {node[2]} {node[3]}"
    if tag == "G":
        w, sL, sR, sCfg = node[1]
        sL_s = "[" + ", ".join(str(x) for x in sL) + "]"
        sR_s = "[" + ", ".join(str(x) for x in sR) + "]"
        sCfg_s = "[" + ", ".join(f"({s}, {lw}, {rw})" for s, lw, rw in sCfg) + "]"
        return f"G ⟨{w}, {sL_s}, {sR_s}, {sCfg_s}⟩"
    if tag == "K":
        inv = node[1]
        entries = ", ".join(f"E {s} {fmt_pat3(L)} {fmt_pat3(R)}" for s, L, R in inv)
        return f"K [{entries}]"
    if tag == "N":
        k, children = node[1], node[2]
        return f"N {k} [" + ", ".join(fmt_cert(ch) for ch in children) + "]"
    raise ValueError(tag)


def fmt_tr(tr):
    out, d, s2 = tr
    return f"⟨⟨{out}, by omega⟩, ⟨{d}, by omega⟩, ⟨{s2}, by omega⟩⟩"


def emit_lean(root_cert, out_path: Path):
    total_nodes = sum(stats.values())
    lines = [
        "import BeaverFoundations.TNF",
        "",
        "/-!",
        "# Precomputed TNF Certificate Tree for `BB(2, 3) ≤ 38`",
        "",
        f"This file is generated by `scripts/gen_bb2x3_cert.py`. It contains the {total_nodes:,}-node",
        "Tree Normal Form certificate for `BB(2, 3) ≤ 38` (using mirror symmetry,",
        "state-permutation symmetry, last-undefined-transition pruning, Loops, base-3 `NGramCPS`,",
        "and base-3 Closed Tape Languages), verified purely by Lean's kernel (`by decide`).",
        "-/",
        "",
        "namespace BeaverFoundations.BB2x3Cert",
        "",
        "private abbrev H := TNFCert3.haltLeaf",
        "private abbrev C (t0 p : ℕ) : TNFCert3 := .loop (.cycler t0 p)",
        "private abbrev R (t0 p w0 : ℕ) : TNFCert3 := .loop (.transR t0 p w0)",
        "private abbrev L (t0 p w0 : ℕ) : TNFCert3 := .loop (.transL t0 p w0)",
        "private abbrev G := TNFCert3.ngram",
        "private abbrev K := TNFCert3.ctl3",
        "private abbrev N := TNFCert3.branch",
        "private abbrev E (s : ℕ) (l r : TapePat3) : CTLEntry3 := ⟨s, l, r⟩",
        "private abbrev d0 : TapeAtom3 := .dig ⟨0, by omega⟩",
        "private abbrev d1 : TapeAtom3 := .dig ⟨1, by omega⟩",
        "private abbrev d2 : TapeAtom3 := .dig ⟨2, by omega⟩",
        "private abbrev s0 : TapeAtom3 := .star1 ⟨0, by omega⟩",
        "private abbrev s1 : TapeAtom3 := .star1 ⟨1, by omega⟩",
        "private abbrev s2 : TapeAtom3 := .star1 ⟨2, by omega⟩",
    ]
    for a in range(3):
        for b in range(3):
            lines.append(f"private abbrev p{a}{b} : TapeAtom3 := .star2 ⟨{a}, by omega⟩ ⟨{b}, by omega⟩")
    lines.append("")

    # Shard at depth 2 so each `by decide` lemma is fast and independent!
    assert root_cert[0] == "N" and root_cert[1] == 0
    r_trs = branch_transitions(0, True)
    r_children = root_cert[2]
    assert len(r_trs) == len(r_children)

    def mk_cons_proof(onames):
        res = "verifyTNF3Children_nil _ _ _ _ _"
        for on in reversed(onames):
            res = f"verifyTNF3Children_cons _ _ _ _ _ _ _ _ _ _ rfl {on} ({res})"
        return res

    r_names = []
    for i, (tr0, ch0) in enumerate(zip(r_trs, r_children)):
        ptm1_expr = f"(updatePTM (emptyPTM 2 3) ⟨0, by omega⟩ ⟨0, by omega⟩ {fmt_tr(tr0)})"
        ms1 = max(0, tr0[2])
        if ch0[0] != "N":
            cname = f"cert_r{i}"
            oname = f"ok_r{i}"
            lines.append(f"private def {cname} : TNFCert3 := {fmt_cert(ch0)}")
            lines.append(f"private lemma {oname} : verifyTNF3Node 38 {ptm1_expr} {ms1} false {cname} = true := by decide")
            lines.append("")
            r_names.append((cname, oname))
        else:
            # Find which slot (s1, r1) is hit at step ch0[1]
            ptm1 = [[None] * M for _ in range(N)]
            ptm1[0][0] = tr0
            c1 = run_partial(ptm1, (0, 0, 0), ch0[1])
            s1, r1 = c1[0], c1[2] % M
            s_trs = branch_transitions(ms1, False)
            s_children = ch0[2]
            assert len(s_trs) == len(s_children)
            s_names = []
            for j, (tr1, ch1) in enumerate(zip(s_trs, s_children)):
                ptm2_expr = f"(updatePTM {ptm1_expr} ⟨{s1}, by omega⟩ ⟨{r1}, by omega⟩ {fmt_tr(tr1)})"
                ms2 = max(ms1, tr1[2])
                cname = f"cert_r{i}_s{j}"
                oname = f"ok_r{i}_s{j}"
                term = f"verifyTNF3Node 38 {ptm2_expr} {ms2} false {cname}"
                lines.append(f"private def {cname} : TNFCert3 := {fmt_cert(ch1)}")
                lines.append(f"private lemma {oname} : {term} = true := by decide")
                lines.append("")
                s_names.append((cname, oname))
            rcname = f"cert_r{i}"
            roname = f"ok_r{i}"
            clist = ", ".join(cn for cn, _ in s_names)
            rterm = f"verifyTNF3Node 38 {ptm1_expr} {ms1} false {rcname}"
            lines.append(f"private def {rcname} : TNFCert3 := N {ch0[1]} [{clist}]")
            lines.append(f"private lemma {roname} : {rterm} = true := by")
            lines.append(f"  unfold {rcname}")
            lines.append(f"  exact verifyTNF3Node_branch _ _ _ _ _ _ ⟨{s1}, by omega⟩ ⟨{r1}, by omega⟩ _ (by decide) (by decide) rfl")
            lines.append(f"    ({mk_cons_proof([on for _, on in s_names])})")
            lines.append("")
            r_names.append((rcname, roname))

    top_list = ", ".join(cn for cn, _ in r_names)
    lines.append(f"/-- The {total_nodes:,}-node TNF certificate tree for `BB(2, 3) ≤ 38`. -/")
    lines.append(f"def bb2x3Cert : TNFCert3 := N 0 [{top_list}]")
    lines.append("")
    lines.append("/-- Pure kernel-verified soundness check for `bb2x3Cert`. -/")
    lines.append("theorem bb2x3Cert_ok : verifyTNF3 2 38 bb2x3Cert = true := by")
    lines.append("  unfold verifyTNF3 bb2x3Cert")
    lines.append("  exact verifyTNF3Node_branch _ _ _ _ _ _ ⟨0, by omega⟩ ⟨0, by omega⟩ _ (by decide) (by decide) rfl")
    lines.append(f"    ({mk_cons_proof([on for _, on in r_names])})")
    lines.append("")
    lines.append("end BeaverFoundations.BB2x3Cert")
    lines.append("")

    out_path.write_text("\n".join(lines))
    print(f"Wrote {out_path} ({total_nodes} nodes): {dict(stats)}")


def main():
    ptm = [[None] * M for _ in range(N)]
    root_cert = build_cert(ptm, 0, True)
    repo_root = Path(__file__).resolve().parent.parent
    emit_lean(root_cert, repo_root / "BeaverFoundations" / "BB2x3Cert.lean")


if __name__ == "__main__":
    main()
