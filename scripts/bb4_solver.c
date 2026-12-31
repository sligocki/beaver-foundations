/*
 * Fast TNF + Loops + NGramCPS solver for BB(4, 2) <= 107.
 *
 * Enumerates all 858,909 TNF nodes (mirror symmetry at root, state-permutation
 * symmetry, last-undefined-transition pruning), emits exact certificates for
 * haltLeaf, Loops (cycler / transR / transL), and overlapping NGramCPS (w=1..4),
 * and marks remaining non-trivial nodes with `U <tm>` for `gen_bb4_cert.py`
 * to solve via Finite Automata Reduction (`FAR`).
 */

#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>

#define N 4
#define B 107
#define SHORT_STEPS 250
#define LONG_STEPS 4200
#define MAX_W 20
#define TAPE_SZ 12000
#define MID 6000

typedef struct { int out, dir, nxt, def; } Trans;
typedef struct { int s; uint64_t L, R; int pos; } Cfg64;

static inline int step64(Trans ptm[N][2], Cfg64 c, Cfg64 *out_c) {
    if (c.s >= N) return 0;
    int r = c.R & 1;
    Trans tr = ptm[c.s][r];
    if (!tr.def) return 0;
    out_c->s = tr.nxt;
    if (tr.dir == 1) {
        out_c->L = (c.L << 1) | tr.out;
        out_c->R = c.R >> 1;
        out_c->pos = c.pos + 1;
    } else {
        out_c->L = c.L >> 1;
        out_c->R = ((c.R >> 1) << 2) | (tr.out << 1) | (c.L & 1);
        out_c->pos = c.pos - 1;
    }
    return 1;
}

/* Exact verification of checkTransCyclerR on byte tape (arbitrary precision!) */
static int verify_trans_r_tape(Trans ptm[N][2], int t0, int p, int w0) {
    if (p <= 0) return 0;
    static uint8_t tape[TAPE_SZ];
    memset(tape, 0, sizeof(tape));
    int pos = MID, s = 0, min_p = MID, max_p = MID;
    for (int t = 0; t < t0; t++) {
        if (s >= N) return 0;
        Trans tr = ptm[s][tape[pos]];
        if (!tr.def) return 0;
        tape[pos] = (uint8_t)tr.out;
        pos += (tr.dir == 1) ? 1 : -1;
        if (pos < min_p) min_p = pos;
        if (pos > max_p) max_p = pos;
        s = tr.nxt;
    }
    if (s >= N) return 0;
    /* Save c0: s0, window L[pos-w0..pos-1], R[pos..max_p] */
    int s0 = s, pos0 = pos;
    int r_len = (max_p >= pos0) ? (max_p - pos0 + 1) : 0;
    uint8_t saved_L[64];
    static uint8_t saved_R[TAPE_SZ];
    if (w0 > 64) return 0;
    for (int i = 0; i < w0; i++) saved_L[i] = tape[pos0 - 1 - i];
    for (int i = 0; i < r_len; i++) saved_R[i] = tape[pos0 + i];

    int w = w0;
    for (int i = 0; i < p; i++) {
        if (s >= N) return 0;
        Trans tr = ptm[s][tape[pos]];
        if (!tr.def) return 0;
        if (tr.dir == 0) {
            if (w == 0) return 0;
            tape[pos] = (uint8_t)tr.out;
            pos--;
            w--;
        } else {
            tape[pos] = (uint8_t)tr.out;
            pos++;
            w++;
        }
        if (pos > max_p) max_p = pos;
        s = tr.nxt;
    }
    if (w < w0 || s != s0 || s >= N) return 0;
    for (int i = 0; i < w0; i++) {
        if (tape[pos - 1 - i] != saved_L[i]) return 0;
    }
    int r_len2 = (max_p >= pos) ? (max_p - pos + 1) : 0;
    int max_r = (r_len > r_len2) ? r_len : r_len2;
    for (int i = 0; i < max_r; i++) {
        uint8_t a = (i < r_len) ? saved_R[i] : 0;
        uint8_t b = (pos + i < TAPE_SZ) ? tape[pos + i] : 0;
        if (a != b) return 0;
    }
    return 1;
}

/* Exact verification of checkTransCyclerL on byte tape (arbitrary precision!) */
static int verify_trans_l_tape(Trans ptm[N][2], int t0, int p, int w0) {
    if (p <= 0 || w0 <= 0 || w0 > 64) return 0;
    static uint8_t tape[TAPE_SZ];
    memset(tape, 0, sizeof(tape));
    int pos = MID, s = 0, min_p = MID, max_p = MID;
    for (int t = 0; t < t0; t++) {
        if (s >= N) return 0;
        Trans tr = ptm[s][tape[pos]];
        if (!tr.def) return 0;
        tape[pos] = (uint8_t)tr.out;
        pos += (tr.dir == 1) ? 1 : -1;
        if (pos < min_p) min_p = pos;
        if (pos > max_p) max_p = pos;
        s = tr.nxt;
    }
    if (s >= N) return 0;
    int s0 = s, pos0 = pos;
    int l_len = (pos0 > min_p) ? (pos0 - min_p) : 0;
    uint8_t saved_R[64];
    static uint8_t saved_L[TAPE_SZ];
    for (int i = 0; i < w0; i++) saved_R[i] = tape[pos0 + i];
    for (int i = 0; i < l_len; i++) saved_L[i] = tape[pos0 - 1 - i];

    int w = w0;
    for (int i = 0; i < p; i++) {
        if (s >= N || w == 0) return 0;
        Trans tr = ptm[s][tape[pos]];
        if (!tr.def) return 0;
        if (tr.dir == 0) {
            tape[pos] = (uint8_t)tr.out;
            pos--;
            w++;
        } else {
            if (w <= 1) return 0;
            tape[pos] = (uint8_t)tr.out;
            pos++;
            w--;
        }
        if (pos < min_p) min_p = pos;
        s = tr.nxt;
    }
    if (w < w0 || s != s0 || s >= N) return 0;
    for (int i = 0; i < w0; i++) {
        if (tape[pos + i] != saved_R[i]) return 0;
    }
    int l_len2 = (pos > min_p) ? (pos - min_p) : 0;
    int max_l = (l_len > l_len2) ? l_len : l_len2;
    for (int i = 0; i < max_l; i++) {
        uint8_t a = (i < l_len) ? saved_L[i] : 0;
        uint8_t b = (pos - 1 - i >= 0) ? tape[pos - 1 - i] : 0;
        if (a != b) return 0;
    }
    return 1;
}

static int verify_cycler_tape(Trans ptm[N][2], int t0, int p) {
    if (p <= 0) return 0;
    static uint8_t tape[TAPE_SZ];
    static uint8_t saved[TAPE_SZ];
    memset(tape, 0, sizeof(tape));
    int pos = MID, s = 0, min_p = MID, max_p = MID;
    for (int t = 0; t < t0; t++) {
        if (s >= N) return 0;
        Trans tr = ptm[s][tape[pos]];
        if (!tr.def) return 0;
        tape[pos] = (uint8_t)tr.out;
        pos += (tr.dir == 1) ? 1 : -1;
        if (pos < min_p) min_p = pos;
        if (pos > max_p) max_p = pos;
        s = tr.nxt;
    }
    if (s >= N) return 0;
    int s0 = s, pos0 = pos, lo0 = min_p, hi0 = max_p;
    memcpy(saved + lo0, tape + lo0, (size_t)(hi0 - lo0 + 1));
    for (int i = 0; i < p; i++) {
        if (s >= N) return 0;
        Trans tr = ptm[s][tape[pos]];
        if (!tr.def) return 0;
        tape[pos] = (uint8_t)tr.out;
        pos += (tr.dir == 1) ? 1 : -1;
        if (pos < min_p) min_p = pos;
        if (pos > max_p) max_p = pos;
        s = tr.nxt;
    }
    if (s != s0 || pos != pos0 || s >= N) return 0;
    for (int i = min_p; i <= max_p; i++) {
        uint8_t a = (i >= lo0 && i <= hi0) ? saved[i] : 0;
        if (tape[i] != a) return 0;
    }
    return 1;
}

/* Fast loop detection on short 64-bit trace (if tape width < 60, 100% exact!) */
static int find_loop_short(Trans ptm[N][2], Cfg64 *tr, int len,
                           int *out_type, int *out_t0, int *out_p, int *out_w0) {
    /* Find the prefix length where pos stays within width < 58 so 64-bit L, R are exact */
    int min_all = 0, max_all = 0, safe_len = 0;
    for (int i = 0; i < len; i++) {
        if (tr[i].pos < min_all) min_all = tr[i].pos;
        if (tr[i].pos > max_all) max_all = tr[i].pos;
        if (max_all - min_all >= 58) break;
        safe_len = i + 1;
    }
    if (safe_len < 2) return 0;

    int lims[2] = { 60, safe_len };
    for (int pass = 0; pass < 2; pass++) {
        int Llim = (lims[pass] < safe_len) ? lims[pass] : safe_len;
        for (int t1 = 1; t1 < Llim; t1++) {
            int s1 = tr[t1].s;
            uint64_t L1 = tr[t1].L, R1 = tr[t1].R;
            int min_p = tr[t1].pos, max_p = tr[t1].pos;
            for (int t0 = t1 - 1; t0 >= 0; t0--) {
                if (tr[t0].pos < min_p) min_p = tr[t0].pos;
                if (tr[t0].pos > max_p) max_p = tr[t0].pos;
                if (tr[t0].s != s1) continue;
                if (tr[t0].L == L1 && tr[t0].R == R1) {
                    *out_type = 1; *out_t0 = t0; *out_p = t1 - t0; *out_w0 = 0;
                    return 1;
                }
                if (tr[t0].R == R1 && tr[t1].pos > tr[t0].pos) {
                    int w0 = tr[t0].pos - min_p;
                    if (w0 <= MAX_W) {
                        uint64_t mask = (w0 == 0) ? 0 : ((1ULL << w0) - 1);
                        if ((tr[t0].L & mask) == (L1 & mask)) {
                            *out_type = 2; *out_t0 = t0; *out_p = t1 - t0; *out_w0 = w0;
                            return 1;
                        }
                    }
                }
                if (tr[t0].L == L1 && tr[t1].pos < tr[t0].pos) {
                    int w0 = max_p - tr[t0].pos + 1;
                    if (w0 >= 1 && w0 <= MAX_W) {
                        uint64_t mask = (1ULL << w0) - 1;
                        if ((tr[t0].R & mask) == (R1 & mask)) {
                            *out_type = 3; *out_t0 = t0; *out_p = t1 - t0; *out_w0 = w0;
                            return 1;
                        }
                    }
                }
            }
        }
    }
    return 0;
}

static uint64_t zobrist[TAPE_SZ];
static void init_zobrist(void) {
    uint64_t seed = 0x123456789abcdef1ULL;
    for (int i = 0; i < TAPE_SZ; i++) {
        seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
        zobrist[i] = seed;
    }
}

/* Long loop detection up to LONG_STEPS on exact byte tape */
static int find_loop_long(Trans ptm[N][2], int *out_type, int *out_t0, int *out_p, int *out_w0) {
    static uint8_t tape[TAPE_SZ];
    static int hs[LONG_STEPS + 1], hp[LONG_STEPS + 1];
    static uint64_t hh[LONG_STEPS + 1];
    memset(tape, 0, sizeof(tape));
    int pos = MID, s = 0;
    uint64_t h = 0;
    for (int t = 0; t <= LONG_STEPS; t++) {
        hs[t] = s; hp[t] = pos; hh[t] = h;
        for (int t0 = t - 1; t0 >= 0; t0--) {
            if (hs[t0] == s && hp[t0] == pos && hh[t0] == h) {
                if (verify_cycler_tape(ptm, t0, t - t0)) {
                    *out_type = 1; *out_t0 = t0; *out_p = t - t0; *out_w0 = 0;
                    return 1;
                }
            }
        }
        if (s >= N) return 0;
        int r = tape[pos];
        Trans tr = ptm[s][r];
        if (!tr.def) return 0;
        if (tr.out != r) h ^= zobrist[pos];
        tape[pos] = (uint8_t)tr.out;
        pos += (tr.dir == 1) ? 1 : -1;
        s = tr.nxt;
    }
    /* Detect translated cycler from periodic tail of (hs, hp) */
    for (int p = 1; p <= 400; p++) {
        int d = hp[LONG_STEPS] - hp[LONG_STEPS - p];
        if (d == 0) continue;
        int ok = 1;
        int check_len = 2 * p + 40;
        if (check_len > LONG_STEPS - p) check_len = LONG_STEPS - p;
        for (int i = 0; i < check_len; i++) {
            int t = LONG_STEPS - i;
            if (hs[t] != hs[t - p] || hp[t] - hp[t - p] != d) { ok = 0; break; }
        }
        if (!ok) continue;
        /* Find earliest t0 where periodic behavior starts */
        int t0 = LONG_STEPS - p;
        while (t0 > 0 && hs[t0 - 1] == hs[t0 - 1 + p] && hp[t0 - 1 + p] - hp[t0 - 1] == d) {
            t0--;
        }
        /* Try tc = t0 + k * p up to LONG_STEPS - p until the head clears old tape */
        for (int tc = t0; tc + p <= LONG_STEPS; tc += p) {
            if (d > 0) {
                int min_p = hp[tc];
                for (int i = tc; i <= tc + p; i++) if (hp[i] < min_p) min_p = hp[i];
                int w0 = hp[tc] - min_p;
                if (w0 <= 60 && verify_trans_r_tape(ptm, tc, p, w0)) {
                    *out_type = 2; *out_t0 = tc; *out_p = p; *out_w0 = w0;
                    return 1;
                }
            } else {
                int max_p = hp[tc];
                for (int i = tc; i <= tc + p; i++) if (hp[i] > max_p) max_p = hp[i];
                int w0 = max_p - hp[tc] + 1;
                if (w0 >= 1 && w0 <= 60 && verify_trans_l_tape(ptm, tc, p, w0)) {
                    *out_type = 3; *out_t0 = tc; *out_p = p; *out_w0 = w0;
                    return 1;
                }
            }
        }
    }
    return 0;
}

/* Overlapping NGramCPS for w = 1..4 */
static int find_ngram(Trans ptm[N][2], int max_w,
                      int *out_w, uint64_t *out_sL, uint64_t *out_sR, uint64_t out_sCfg[N][16]) {
    for (int w = 1; w <= max_w; w++) {
        int P = 1 << w;
        int mask = P - 1;
        uint64_t S_cfg[N][16];
        uint64_t S_L = 1ULL, S_R = 1ULL;
        memset(S_cfg, 0, sizeof(S_cfg));
        S_cfg[0][0] = 1ULL;
        int changed = 1, ok = 1;
        while (changed && ok) {
            changed = 0;
            for (int s = 0; s < N && ok; s++)
            for (int lw = 0; lw < P && ok; lw++) {
                uint64_t rmask = S_cfg[s][lw];
                while (rmask) {
                    int rw = __builtin_ctzll(rmask);
                    rmask &= rmask - 1;
                    int r = rw & 1;
                    Trans tr = ptm[s][r];
                    if (!tr.def || tr.nxt >= N) { ok = 0; break; }
                    if (tr.dir == 1) {
                        int lw2 = ((lw << 1) | tr.out) & mask;
                        if (!(S_L & (1ULL << lw2))) { S_L |= (1ULL << lw2); changed = 1; }
                        int rw_hi = rw >> 1;
                        int r2a = rw_hi, r2b = rw_hi | (1 << (w - 1));
                        uint64_t add = 0;
                        if (S_R & (1ULL << r2a)) add |= (1ULL << r2a);
                        if (S_R & (1ULL << r2b)) add |= (1ULL << r2b);
                        if ((S_cfg[tr.nxt][lw2] | add) != S_cfg[tr.nxt][lw2]) {
                            S_cfg[tr.nxt][lw2] |= add; changed = 1;
                        }
                    } else {
                        int lbit = lw & 1;
                        int rmid = (((rw >> 1) << 1) | tr.out) & mask;
                        int rw2 = (((rw >> 1) << 2) | (tr.out << 1) | lbit) & mask;
                        if (!(S_R & (1ULL << rmid))) { S_R |= (1ULL << rmid); changed = 1; }
                        if (!(S_R & (1ULL << rw2))) { S_R |= (1ULL << rw2); changed = 1; }
                        int lw_hi = lw >> 1;
                        int l2a = lw_hi, l2b = lw_hi | (1 << (w - 1));
                        if (S_L & (1ULL << l2a)) {
                            if (!(S_cfg[tr.nxt][l2a] & (1ULL << rw2))) {
                                S_cfg[tr.nxt][l2a] |= (1ULL << rw2); changed = 1;
                            }
                        }
                        if (S_L & (1ULL << l2b)) {
                            if (!(S_cfg[tr.nxt][l2b] & (1ULL << rw2))) {
                                S_cfg[tr.nxt][l2b] |= (1ULL << rw2); changed = 1;
                            }
                        }
                    }
                }
            }
        }
        if (ok) {
            *out_w = w; *out_sL = S_L; *out_sR = S_R;
            memcpy(out_sCfg, S_cfg, sizeof(S_cfg));
            return 1;
        }
    }
    return 0;
}

static FILE *out_fp;
static long long c_branch = 0, c_halt = 0, c_loop = 0, c_ngram = 0, c_unk = 0;

static void tnf(Trans ptm[N][2], int max_state, int undef_cnt, int is_root) {
    Cfg64 tr[SHORT_STEPS + 1];
    tr[0] = (Cfg64){0, 0, 0, 0};
    for (int k = 0; k < SHORT_STEPS; k++) {
        int s = tr[k].s;
        int r = tr[k].R & 1;
        if (!ptm[s][r].def) {
            if (k + 1 > B) { fprintf(stderr, "ERROR: halt at %d\n", k + 1); exit(1); }
            if (undef_cnt <= 1) {
                c_halt++;
                fprintf(out_fp, "H %d\n", k);
                return;
            }
            c_branch++;
            int d_lo = is_root ? 1 : 0;
            int s_hi = (max_state + 1 < N - 1) ? max_state + 1 : N - 1;
            int nch = 2 * (2 - d_lo) * (s_hi + 1);
            fprintf(out_fp, "N %d %d\n", k, nch);
            for (int out = 0; out < 2; out++)
            for (int d = d_lo; d < 2; d++)
            for (int s2 = 0; s2 <= s_hi; s2++) {
                ptm[s][r] = (Trans){out, d, s2, 1};
                tnf(ptm, s2 > max_state ? s2 : max_state, undef_cnt - 1, 0);
            }
            ptm[s][r].def = 0;
            return;
        }
        step64(ptm, tr[k], &tr[k + 1]);
    }

    int ltype = 0, lt0 = 0, lp = 0, lw0 = 0;
    if (find_loop_short(ptm, tr, SHORT_STEPS + 1, &ltype, &lt0, &lp, &lw0)) {
        c_loop++;
        if (ltype == 1) fprintf(out_fp, "C %d %d\n", lt0, lp);
        else if (ltype == 2) fprintf(out_fp, "R %d %d %d\n", lt0, lp, lw0);
        else fprintf(out_fp, "L %d %d %d\n", lt0, lp, lw0);
        return;
    }

    int ng_w = 0;
    uint64_t ng_sL = 0, ng_sR = 0, ng_sCfg[N][16];
    if (find_ngram(ptm, 4, &ng_w, &ng_sL, &ng_sR, ng_sCfg)) {
        c_ngram++;
        fprintf(out_fp, "G %d %llu %llu", ng_w, (unsigned long long)ng_sL, (unsigned long long)ng_sR);
        int P = 1 << ng_w;
        for (int s = 0; s < N; s++)
            for (int lw = 0; lw < P; lw++)
                if (ng_sCfg[s][lw])
                    fprintf(out_fp, " %d:%d:%llu", s, lw, (unsigned long long)ng_sCfg[s][lw]);
        fputc('\n', out_fp);
        return;
    }

    if (find_loop_long(ptm, &ltype, &lt0, &lp, &lw0)) {
        c_loop++;
        if (ltype == 1) fprintf(out_fp, "C %d %d\n", lt0, lp);
        else if (ltype == 2) fprintf(out_fp, "R %d %d %d\n", lt0, lp, lw0);
        else fprintf(out_fp, "L %d %d %d\n", lt0, lp, lw0);
        return;
    }

    c_unk++;
    fprintf(out_fp, "U ");
    for (int s = 0; s < N; s++) {
        if (s > 0) fputc('_', out_fp);
        for (int r = 0; r < 2; r++)
            if (ptm[s][r].def)
                fprintf(out_fp, "%d%c%c", ptm[s][r].out, ptm[s][r].dir ? 'R' : 'L', 'A' + ptm[s][r].nxt);
            else
                fprintf(out_fp, "---");
    }
    fputc('\n', out_fp);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <output_tree_file>\n", argv[0]);
        return 1;
    }
    init_zobrist();
    out_fp = fopen(argv[1], "w");
    if (!out_fp) { perror("fopen"); return 1; }
    Trans ptm[N][2];
    memset(ptm, 0, sizeof(ptm));
    tnf(ptm, 0, 2 * N, 1);
    fclose(out_fp);
    long long tot = c_branch + c_halt + c_loop + c_ngram + c_unk;
    printf("branch=%lld halt=%lld loop=%lld ngram=%lld unk=%lld TOTAL=%lld\n",
           c_branch, c_halt, c_loop, c_ngram, c_unk, tot);
    return 0;
}
