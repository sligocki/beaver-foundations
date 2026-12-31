#!/usr/bin/env python3
"""Generate sharded Lean 4 TNF certificate files for BB(4, 2) <= 107.

Runs `scripts/bb4_solver.c` to enumerate all 858,909 TNF nodes and solve all
haltLeaf, Loops, and NGramCPS (w=1..4) leaves, then solves every remaining leaf
via Finite Automata Reduction (`FAR`, binary DFAs with <= 64 states), verifies
every FAR certificate against an exact mirror of Lean's `checkFAR`, and emits
parallel shard modules under `BeaverFoundations/BB4Cert/` plus the top-level
`BeaverFoundations/BB4Cert.lean`.

Usage:
    python3 scripts/gen_bb4_cert.py
    python3 scripts/gen_bb4_cert.py --tree /tmp/bb4_tree.txt
"""

import argparse
from collections import Counter, deque
from pathlib import Path
import subprocess
import tempfile

N = 4
M = 2
B = 107


def parse_tm_str(line: str):
    parts = line.split("_")
    ptm = [[None, None] for _ in range(N)]
    for s, p in enumerate(parts):
        for r in range(2):
            tok = p[3 * r : 3 * r + 3]
            if tok != "---":
                ptm[s][r] = (int(tok[0]), 1 if tok[1] == "R" else 0, ord(tok[2]) - ord("A"))
    return ptm


def step_partial(ptm, c):
    s, L, R = c
    if s >= N:
        return None
    tr = ptm[s][R % 2]
    if tr is None:
        return None
    out, d, nxt = tr
    if d == 1:
        return (nxt, 2 * L + out, R // 2)
    else:
        return (nxt, L // 2, L % 2 + 2 * out + 4 * (R // 2))


def run_partial(ptm, c, k):
    for _ in range(k):
        c = step_partial(ptm, c)
        if c is None:
            return None
    return c


def branch_transitions(max_state: int, is_root: bool):
    dirs = [1] if is_root else [0, 1]
    states = [s for s in range(N) if s <= max_state + 1]
    return [(out, d, s) for out in range(2) for d in dirs for s in states]


# ---- FAR synthesis (Augmented NGramCPS -> DFA projection -> exact checkFAR) ----

def run_aug_ngram(ptm, w, h_len, lru=False, max_cfg=30000):
    blank = (0, ())
    w0 = (blank,) * w
    S_L = {w0}
    S_R = {w0}
    S_cfg = {(0, w0, w0)}
    by_lo_L = {w0[:-1]: [w0]}
    by_lo_R = {w0[:-1]: [w0]}
    changed = True
    while changed:
        changed = False
        if len(S_cfg) > max_cfg:
            return None
        for s, lw, rw in list(S_cfg):
            r_sym = rw[0]
            r = r_sym[0]
            tr = ptm[s][r]
            if tr is None or tr[2] >= N:
                return None
            out, d, nxt = tr
            if lru:
                h_old = tuple(x for x in r_sym[1] if x != (s, r))
                new_hist = ((s, r),) + h_old
            else:
                new_hist = ((s, r),) + r_sym[1][: h_len - 1] if h_len > 0 else ()
            out_sym = (out, new_hist)
            if d == 1:
                lw2 = (out_sym,) + lw[:-1]
                if lw2 not in S_L:
                    S_L.add(lw2)
                    by_lo_L.setdefault(lw2[:-1], []).append(lw2)
                    changed = True
                rw_hi = rw[1:]
                for r2 in by_lo_R.get(rw_hi, ()):
                    st = (nxt, lw2, r2)
                    if st not in S_cfg:
                        S_cfg.add(st)
                        changed = True
            else:
                l_sym = lw[0]
                rmid = (out_sym,) + rw[1:]
                rw2 = (l_sym, out_sym) + rw[1:-1] if w >= 2 else (l_sym,)
                if rmid not in S_R:
                    S_R.add(rmid)
                    by_lo_R.setdefault(rmid[:-1], []).append(rmid)
                    changed = True
                if rw2 not in S_R:
                    S_R.add(rw2)
                    by_lo_R.setdefault(rw2[:-1], []).append(rw2)
                    changed = True
                lw_hi = lw[1:]
                for l2 in by_lo_L.get(lw_hi, ()):
                    st = (nxt, l2, rw2)
                    if st not in S_cfg:
                        S_cfg.add(st)
                        changed = True
    return (S_L, S_R, S_cfg)


def ngram_to_dfa(S_words, w):
    blank = (0, ())
    w0 = (blank,) * w
    by_hi = {}
    for v in S_words:
        by_hi.setdefault(v[1:], []).append(v)
    nfa = {}
    for u in S_words:
        t0, t1 = [], []
        for v in by_hi.get(u[:-1], ()):
            if v[0][0] == 0:
                t0.append(v)
            else:
                t1.append(v)
        nfa[u] = (t0, t1)
    start = {w0}
    while True:
        nxt = set(start)
        for u in start:
            for v in nfa[u][0]:
                nxt.add(v)
        if nxt == start:
            break
        start = nxt
    fstart = frozenset(start)
    state_id = {fstart: 0}
    states = [fstart]
    delta = []
    idx = 0
    while idx < len(states):
        if len(states) > 64:
            return None
        st = states[idx]
        idx += 1
        row = []
        for b in (0, 1):
            nxt = set()
            for u in st:
                for v in nfa[u][b]:
                    nxt.add(v)
            fnxt = frozenset(nxt)
            if fnxt not in state_id:
                state_id[fnxt] = len(states)
                states.append(fnxt)
            row.append(state_id[fnxt])
        delta.append((row[0], row[1]))
    if len(delta) > 64 or delta[0][0] != 0:
        return None
    return delta


def solve_plain_ngram(ptm, max_w=8):
    """Try plain overlapping NGramCPS for w = 5..max_w (exact mirror of Lean checkNGramCPS)."""
    for w in range(5, max_w + 1):
        P = 1 << w
        mask = P - 1
        Plo = 1 << (w - 1)
        sL = {0}
        sR = {0}
        sCfg = {(0, 0, 0)}
        changed = True
        ok = True
        while changed and ok:
            changed = False
            if len(sCfg) > 250:
                ok = False
                break
            for s, lw, rw in list(sCfg):
                tr = ptm[s][rw & 1]
                if tr is None or tr[2] >= N:
                    ok = False
                    break
                out, d, nxt = tr
                if d == 1:
                    lw2 = ((lw << 1) | out) & mask
                    if lw2 not in sL:
                        sL.add(lw2)
                        changed = True
                    rwHi = rw >> 1
                    for r2 in (rwHi, rwHi | Plo):
                        if r2 in sR and (nxt, lw2, r2) not in sCfg:
                            sCfg.add((nxt, lw2, r2))
                            changed = True
                else:
                    lbit = lw & 1
                    rmid = ((rw >> 1) << 1) | out
                    rw2 = ((rmid << 1) | lbit) & mask
                    if rmid not in sR:
                        sR.add(rmid)
                        changed = True
                    if rw2 not in sR:
                        sR.add(rw2)
                        changed = True
                    lwHi = lw >> 1
                    for l2 in (lwHi, lwHi | Plo):
                        if l2 in sL and (nxt, l2, rw2) not in sCfg:
                            sCfg.add((nxt, l2, rw2))
                            changed = True
        if ok:
            return ("G", w, sorted(sL), sorted(sR), sorted(sCfg))
    return None


def check_far_dfa(ptm, dL, dR):
    QL = len(dL)
    QR = len(dR)
    if not (1 <= QL <= 64 and 1 <= QR <= 64 and dL[0][0] == 0 and dR[0][0] == 0):
        return None
    invL = [[[] for _ in range(2)] for _ in range(QL)]
    for q in range(QL):
        invL[dL[q][0]][0].append(q)
        invL[dL[q][1]][1].append(q)
    invR = [[[] for _ in range(2)] for _ in range(QR)]
    for q in range(QR):
        invR[dR[q][0]][0].append(q)
        invR[dR[q][1]][1].append(q)
    S = {(0, 0, 0)}
    q = deque([(0, 0, 0)])
    while q:
        s, qL, qR = q.popleft()
        for r in (0, 1):
            for qR_prev in invR[qR][r]:
                tr = ptm[s][r]
                if tr is None or tr[2] >= N:
                    return None
                out, d, nxt = tr
                if d == 1:
                    st = (nxt, dL[qL][out], qR_prev)
                    if st not in S:
                        S.add(st)
                        q.append(st)
                else:
                    qR_mid = dR[qR_prev][out]
                    for l in (0, 1):
                        for qL_prev in invL[qL][l]:
                            st = (nxt, qL_prev, dR[qR_mid][l])
                            if st not in S:
                                S.add(st)
                                q.append(st)
    return sorted(S)


def verify_far_lean(ptm, dL, dR, sCfg):
    QL, QR = len(dL), len(dR)
    if not (1 <= QL <= 64 and 1 <= QR <= 64 and dL[0][0] == 0 and dR[0][0] == 0):
        return False
    if any(a >= QL or b >= QL for a, b in dL):
        return False
    if any(a >= QR or b >= QR for a, b in dR):
        return False
    sSet = set(sCfg)
    if (0, 0, 0) not in sSet:
        return False
    for s, qL, qR in sCfg:
        if not (0 <= s < N and 0 <= qL < QL and 0 <= qR < QR):
            return False
        for qR_prev in range(QR):
            r0, r1 = dR[qR_prev]
            for r, rq in ((0, r0), (1, r1)):
                if rq == qR:
                    tr = ptm[s][r]
                    if tr is None or tr[2] >= N:
                        return False
                    out, d, nxt = tr
                    if d == 1:
                        if (nxt, dL[qL][out], qR_prev) not in sSet:
                            return False
                    else:
                        qRmid = dR[qR_prev][out]
                        for qL_prev in range(QL):
                            l0, l1 = dL[qL_prev]
                            if l0 == qL and (nxt, qL_prev, dR[qRmid][0]) not in sSet:
                                return False
                            if l1 == qL and (nxt, qL_prev, dR[qRmid][1]) not in sSet:
                                return False
    return True


FAR_SCHEDULE = [
    (False, 1, 2, 4000),
    (False, 1, 3, 6000),
    (False, 0, 5, 6000),
    (False, 1, 4, 8000),
    (False, 2, 2, 8000),
    (False, 2, 3, 12000),
    (False, 2, 4, 16000),
    (False, 3, 2, 20000),
    (False, 3, 3, 30000),
    (False, 3, 4, 30000),
    (False, 4, 3, 40000),
    (True, 0, 2, 20000),
    (True, 0, 3, 30000),
    (True, 0, 4, 30000),
]

RLE_DFA_PARAMS = [
    (2, 1, 2, 2, 1),
    (2, 1, 3, 2, 2),
    (3, 1, 2, 3, 1),
    (3, 1, 3, 3, 1),
    (4, 1, 2, 3, 1),
    (4, 1, 3, 2, 2),
]

_rle_dfa_cache = {}


def make_rle_dfa(max_blocks, pre1, per1, pre0, per0):
    key = (max_blocks, pre1, per1, pre0, per0)
    if key in _rle_dfa_cache:
        return _rle_dfa_cache[key]

    def step_c(c, pre, per):
        return c + 1 if c < pre + per else pre + 1

    init = ()
    sid = {init: 0}
    states = [init]
    delta = []
    idx = 0
    while idx < len(states):
        st = states[idx]
        idx += 1
        row = []
        for b in (0, 1):
            if st == "SINK":
                nxt = "SINK"
            elif st == ():
                nxt = () if b == 0 else ((1, 1),)
            else:
                lb, lc = st[-1]
                if b == lb:
                    nc = step_c(lc, pre1, per1) if b == 1 else step_c(lc, pre0, per0)
                    nxt = st[:-1] + ((b, nc),)
                else:
                    nxt = "SINK" if len(st) >= max_blocks else st + ((b, 1),)
            if nxt not in sid:
                sid[nxt] = len(states)
                states.append(nxt)
            row.append(sid[nxt])
        delta.append((row[0], row[1]))
    _rle_dfa_cache[key] = delta
    return delta


def prune_dfa_to_observed(delta, strs):
    obs = {0}
    for x in strs:
        q = 0
        for ch in x:
            q = delta[q][1 if ch == "1" else 0]
            obs.add(q)
    keep = sorted(obs)
    remap = {q: i for i, q in enumerate(keep)}
    sink = len(keep)
    nd = [(remap.get(delta[q][0], sink), remap.get(delta[q][1], sink)) for q in keep]
    nd.append((sink, sink))
    return nd


def solve_rle_far(ptm):
    tape = {}
    s, pos = 0, 0
    obsL, obsR = set(), set()
    for _ in range(5000):
        r = tape.get(pos, 0)
        minp = min(tape.keys(), default=pos)
        maxp = max(tape.keys(), default=pos)
        obsL.add("".join(str(tape.get(p, 0)) for p in range(minp, pos)).lstrip("0"))
        obsR.add("".join(str(tape.get(p, 0)) for p in range(maxp, pos - 1, -1)).lstrip("0"))
        tr = ptm[s][r]
        if tr is None or tr[2] >= N:
            return None
        out, d, nxt = tr
        tape[pos] = out
        pos += 1 if d == 1 else -1
        s = nxt
    for pL in RLE_DFA_PARAMS:
        dL = prune_dfa_to_observed(make_rle_dfa(*pL), obsL)
        if len(dL) > 64:
            continue
        for pR in RLE_DFA_PARAMS:
            dR = prune_dfa_to_observed(make_rle_dfa(*pR), obsR)
            if len(dR) > 64:
                continue
            sCfg = check_far_dfa(ptm, dL, dR)
            if sCfg is not None:
                assert verify_far_lean(ptm, dL, dR, sCfg)
                return (dL, dR, sCfg)
    return None


far_cache = {}


def solve_far(tm_str: str):
    if tm_str in far_cache:
        return far_cache[tm_str]
    ptm = parse_tm_str(tm_str)
    for lru, h_len, w, max_cfg in FAR_SCHEDULE:
        res = run_aug_ngram(ptm, w, h_len, lru=lru, max_cfg=max_cfg)
        if res is not None:
            S_L, S_R, _ = res
            dL = ngram_to_dfa(S_L, w)
            dR = ngram_to_dfa(S_R, w)
            if dL is not None and dR is not None:
                sCfg = check_far_dfa(ptm, dL, dR)
                if sCfg is not None:
                    assert verify_far_lean(ptm, dL, dR, sCfg)
                    far_cache[tm_str] = (dL, dR, sCfg)
                    return far_cache[tm_str]
    rle_res = solve_rle_far(ptm)
    if rle_res is not None:
        far_cache[tm_str] = rle_res
        return rle_res
    raise RuntimeError(f"FAR failed to solve BB(4,2) machine: {tm_str}")


# ---- Tree parsing ----

stats = Counter()


def parse_tree_file(path: Path):
    with path.open() as f:
        it = iter(f)

        def read_node():
            line = next(it).strip()
            parts = line.split()
            tag = parts[0]
            if tag == "H":
                stats["haltLeaf"] += 1
                return ("H", int(parts[1]))
            if tag == "C":
                stats["loop_C"] += 1
                return ("C", int(parts[1]), int(parts[2]))
            if tag == "R":
                stats["loop_R"] += 1
                return ("R", int(parts[1]), int(parts[2]), int(parts[3]))
            if tag == "L":
                stats["loop_L"] += 1
                return ("L", int(parts[1]), int(parts[2]), int(parts[3]))
            if tag == "G":
                w = int(parts[1])
                sL_mask = int(parts[2])
                sR_mask = int(parts[3])
                P = 1 << w
                sL = [x for x in range(P) if (sL_mask >> x) & 1]
                sR = [x for x in range(P) if (sR_mask >> x) & 1]
                sCfg = []
                for tok in parts[4:]:
                    s_s, lw_s, rm_s = tok.split(":")
                    s_v, lw_v, rm = int(s_s), int(lw_s), int(rm_s)
                    for rw_v in range(P):
                        if (rm >> rw_v) & 1:
                            sCfg.append((s_v, lw_v, rw_v))
                stats[f"ngram_w{w}"] += 1
                return ("G", w, sL, sR, sCfg)
            if tag == "U":
                tm_str = parts[1]
                ptm = parse_tm_str(tm_str)
                ng = solve_plain_ngram(ptm, max_w=8)
                if ng is not None:
                    stats[f"ngram_w{ng[1]}"] += 1
                    return ng
                dL, dR, sCfg = solve_far(tm_str)
                stats["far"] += 1
                return ("F", dL, dR, sCfg)
            if tag == "N":
                k = int(parts[1])
                nch = int(parts[2])
                stats["branch"] += 1
                children = [read_node() for _ in range(nch)]
                return ("N", k, children)
            raise ValueError(f"Unknown tag: {tag}")

        return read_node()


def count_nodes(node) -> int:
    if node[0] != "N":
        return 1
    return 1 + sum(count_nodes(ch) for ch in node[2])


def node_cost(node) -> int:
    tag = node[0]
    if tag == "N":
        return 1 + sum(node_cost(ch) for ch in node[2])
    if tag == "G":
        return 20 + len(node[4])
    if tag == "F":
        return 300 + len(node[3]) * 4
    return 1


# ---- Lean serialization ----

def fmt_tr4(tr):
    out, d, s2 = tr
    return f"tr4 {out} {d} {s2}"


def fmt_ptm4(ptm):
    slots = []
    for s in range(4):
        for r in range(2):
            tr = ptm[s][r]
            slots.append("none" if tr is None else f"some ({fmt_tr4(tr)})")
    return "⟨" + ", ".join(slots) + "⟩"


def fmt_cert_inline(node) -> str:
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
        _, w, sL, sR, sCfg = node
        sL_s = "[" + ", ".join(str(x) for x in sL) + "]"
        sR_s = "[" + ", ".join(str(x) for x in sR) + "]"
        sCfg_s = "[" + ", ".join(f"({s}, {lw}, {rw})" for s, lw, rw in sCfg) + "]"
        return f"G ⟨{w}, {sL_s}, {sR_s}, {sCfg_s}⟩"
    if tag == "F":
        _, dL, dR, sCfg = node
        dL_s = "[" + ", ".join(f"({a}, {b})" for a, b in dL) + "]"
        dR_s = "[" + ", ".join(f"({a}, {b})" for a, b in dR) + "]"
        sCfg_s = "[" + ", ".join(f"({s}, {qL}, {qR})" for s, qL, qR in sCfg) + "]"
        return f"F ⟨{dL_s}, {dR_s}, {sCfg_s}⟩"
    if tag == "N":
        k, children = node[1], node[2]
        return f"N {k} [" + ", ".join(fmt_cert_inline(ch) for ch in children) + "]"
    raise ValueError(tag)


def mk_cons_proof(onames):
    res = "verifyBB4Children_nil"
    for on in reversed(onames):
        res = f"verifyBB4Children_cons {on} ({res})"
    return res


def clone_ptm(ptm):
    return [row[:] for row in ptm]


def emit_shard_module(mod_name: str, ptm, max_state: int, node, out_path: Path, inner_limit: int = 800):
    """Emit one parallel shard `.lean` module proving `cert` and `ok` for `node`."""
    lines = [
        "import BeaverFoundations.BB4Verifier",
        "",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 10000000",
        "",
        f"namespace BeaverFoundations.BB4Cert.{mod_name}",
        "",
        "private abbrev H := BB4Cert.haltLeaf",
        "private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)",
        "private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)",
        "private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)",
        "private abbrev G := BB4Cert.ngram",
        "private abbrev F := BB4Cert.far",
        "private abbrev N := BB4Cert.branch",
        "",
    ]

    counter = [0]

    def emit_sub(cur_ptm, cur_ms: int, cur_node, is_top: bool):
        cost = node_cost(cur_node)
        if cur_node[0] != "N" or cost <= inner_limit:
            idx = counter[0]
            counter[0] += 1
            cname = "cert" if is_top else f"c_{idx}"
            oname = "ok" if is_top else f"ok_{idx}"
            vis = "" if is_top else "private "
            ptm_s = fmt_ptm4(cur_ptm)
            lines.append(f"{vis}def {cname} : BB4Cert := {fmt_cert_inline(cur_node)}")
            lines.append(f"{vis}theorem {oname} : verifyBB4Node {ptm_s} {cur_ms} false {cname} = true := by decide")
            lines.append("")
            return cname, oname

        # Split this branch into its children inside the module!
        k, children = cur_node[1], cur_node[2]
        c_hit = run_partial(cur_ptm, (0, 0, 0), k)
        s_hit, r_hit = c_hit[0], c_hit[2] % 2
        trs = branch_transitions(cur_ms, False)
        assert len(trs) == len(children)
        ch_pairs = []
        for tr, ch in zip(trs, children):
            nxt_ptm = clone_ptm(cur_ptm)
            nxt_ptm[s_hit][r_hit] = tr
            nxt_ms = max(cur_ms, tr[2])
            ch_pairs.append(emit_sub(nxt_ptm, nxt_ms, ch, False))

        idx = counter[0]
        counter[0] += 1
        cname = "cert" if is_top else f"c_{idx}"
        oname = "ok" if is_top else f"ok_{idx}"
        vis = "" if is_top else "private "
        ptm_s = fmt_ptm4(cur_ptm)
        clist = ", ".join(cn for cn, _ in ch_pairs)
        cons = mk_cons_proof([on for _, on in ch_pairs])
        lines.append(f"{vis}def {cname} : BB4Cert := N {k} [{clist}]")
        lines.append(f"{vis}theorem {oname} : verifyBB4Node {ptm_s} {cur_ms} false {cname} = true := by")
        lines.append(f"  unfold {cname}")
        lines.append(
            f"  exact verifyBB4Node_branch _ _ _ _ _ ({s_hit} : Fin 4) ({r_hit} : Fin 2) _ "
            f"(by decide) (by decide) rfl ({cons})"
        )
        lines.append("")
        return cname, oname

    emit_sub(ptm, max_state, node, True)
    lines.append(f"end BeaverFoundations.BB4Cert.{mod_name}")
    lines.append("")
    out_path.write_text("\n".join(lines))


def emit_all_shards(root_node, repo_root: Path, shard_limit: int = 12000):
    shard_dir = repo_root / "BeaverFoundations" / "BB4Cert"
    shard_dir.mkdir(parents=True, exist_ok=True)
    # Clean any old shard files
    for old in shard_dir.glob("*.lean"):
        old.unlink()

    imports = []
    glue_lines = []

    def walk(path_tag: str, cur_ptm, cur_ms: int, is_root: bool, cur_node, depth: int):
        n_cnt = count_nodes(cur_node)
        # Emit a shard module if not root AND (leaf OR small enough)
        if not is_root and (cur_node[0] != "N" or n_cnt <= shard_limit):
            if cur_node[0] != "N":
                # Trivial leaf: keep inline in BB4Cert.lean!
                cname = f"cert_{path_tag}"
                oname = f"ok_{path_tag}"
                ptm_s = fmt_ptm4(cur_ptm)
                glue_lines.append(f"private def {cname} : BB4Cert := {fmt_cert_inline(cur_node)}")
                glue_lines.append(
                    f"private lemma {oname} : verifyBB4Node {ptm_s} {cur_ms} false {cname} = true := by decide"
                )
                glue_lines.append("")
                return cname, oname
            mod_name = f"S_{path_tag}"
            emit_shard_module(mod_name, cur_ptm, cur_ms, cur_node, shard_dir / f"{mod_name}.lean")
            imports.append(f"import BeaverFoundations.BB4Cert.{mod_name}")
            return f"BB4Cert.{mod_name}.cert", f"BB4Cert.{mod_name}.ok"

        # Branch: recurse on children and glue in BB4Cert.lean!
        k, children = cur_node[1], cur_node[2]
        c_hit = run_partial(cur_ptm, (0, 0, 0), k)
        s_hit, r_hit = c_hit[0], c_hit[2] % 2
        trs = branch_transitions(cur_ms, is_root)
        assert len(trs) == len(children)
        ch_pairs = []
        for idx, (tr, ch) in enumerate(zip(trs, children)):
            nxt_ptm = clone_ptm(cur_ptm)
            nxt_ptm[s_hit][r_hit] = tr
            nxt_ms = max(cur_ms, tr[2])
            ch_tag = f"{path_tag}_{idx}" if path_tag else f"r{idx}"
            ch_pairs.append(walk(ch_tag, nxt_ptm, nxt_ms, False, ch, depth + 1))

        clist = ", ".join(cn for cn, _ in ch_pairs)
        cons = mk_cons_proof([on for _, on in ch_pairs])
        if is_root:
            glue_lines.append(f"/-- The {n_cnt:,}-node TNF certificate tree for `BB(4, 2) ≤ 107`. -/")
            glue_lines.append(f"def bb4Cert : BB4Cert := BB4Cert.branch {k} [{clist}]")
            glue_lines.append("")
            glue_lines.append("/-- Pure kernel-verified soundness check for `bb4Cert`. -/")
            glue_lines.append("theorem bb4Cert_ok : verifyBB4 bb4Cert = true := by")
            glue_lines.append("  unfold verifyBB4 bb4Cert")
            glue_lines.append(
                f"  exact verifyBB4Node_branch _ _ _ _ _ ({s_hit} : Fin 4) ({r_hit} : Fin 2) _ "
                f"(by decide) (by decide) rfl ({cons})"
            )
            glue_lines.append("")
            return "bb4Cert", "bb4Cert_ok"
        else:
            cname = f"cert_{path_tag}"
            oname = f"ok_{path_tag}"
            ptm_s = fmt_ptm4(cur_ptm)
            glue_lines.append(f"private def {cname} : BB4Cert := BB4Cert.branch {k} [{clist}]")
            glue_lines.append(f"private lemma {oname} : verifyBB4Node {ptm_s} {cur_ms} false {cname} = true := by")
            glue_lines.append(f"  unfold {cname}")
            glue_lines.append(
                f"  exact verifyBB4Node_branch _ _ _ _ _ ({s_hit} : Fin 4) ({r_hit} : Fin 2) _ "
                f"(by decide) (by decide) rfl ({cons})"
            )
            glue_lines.append("")
            return cname, oname

    empty_ptm = [[None, None] for _ in range(4)]
    walk("", empty_ptm, 0, True, root_node, 0)

    total_nodes = count_nodes(root_node)
    top_lines = (
        ["import BeaverFoundations.BB4Verifier"]
        + imports
        + [
            "",
            "/-!",
            "# Precomputed TNF Certificate Tree for `BB(4, 2) ≤ 107`",
            "",
            f"This file (and the {len(imports)} parallel shard modules in `BeaverFoundations/BB4Cert/`)",
            f"is generated by `scripts/gen_bb4_cert.py`. It contains the {total_nodes:,}-node",
            "Tree Normal Form certificate for `BB(4, 2) ≤ 107` (using mirror symmetry,",
            "state-permutation symmetry, last-undefined-transition pruning, Loops, `NGramCPS`,",
            "and Finite Automata Reduction `FAR`), verified purely by Lean's kernel (`by decide`).",
            "-/",
            "",
            "namespace BeaverFoundations",
            "",
            "private abbrev H := BB4Cert.haltLeaf",
            "private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)",
            "private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)",
            "private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)",
            "",
        ]
        + glue_lines
        + ["end BeaverFoundations", ""]
    )
    (repo_root / "BeaverFoundations" / "BB4Cert.lean").write_text("\n".join(top_lines))
    print(f"Wrote BB4Cert.lean + {len(imports)} shard modules ({total_nodes:,} nodes): {dict(stats)}")


def main():
    parser = argparse.ArgumentParser(description="Generate BB(4, 2) <= 107 Lean certificate shards.")
    parser.add_argument("--tree", type=Path, default=None, help="Existing bb4_solver tree file")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    tree_path = args.tree
    tmp_dir = None
    if tree_path is None:
        tmp_dir = tempfile.TemporaryDirectory()
        solver_bin = Path(tmp_dir.name) / "bb4_solver"
        tree_path = Path(tmp_dir.name) / "bb4_tree.txt"
        subprocess.run(
            ["cc", "-O3", str(repo_root / "scripts" / "bb4_solver.c"), "-o", str(solver_bin)],
            check=True,
        )
        subprocess.run([str(solver_bin), str(tree_path)], check=True)

    root_node = parse_tree_file(tree_path)
    emit_all_shards(root_node, repo_root)
    if tmp_dir is not None:
        tmp_dir.cleanup()


if __name__ == "__main__":
    main()
