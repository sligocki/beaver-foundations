import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r1_8_15_3

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

def cert : BB4Cert := N 5 [C 0 6, C 1 5, N 8 [C 0 9, C 1 8, C 6 3, C 5 4, C 0 9, C 1 8, C 6 3, C 5 4, N 10 [C 0 11, C 1 10, C 6 5, C 5 6, C 0 11, C 1 10, C 6 5, C 5 6, C 9 2, L 1 10 1, C 2 9, L 5 6 1, C 3 12, H 18, H 14, C 7 4], L 1 8 1, C 2 7, L 5 4 1, C 3 10, N 11 [H 12, C 1 12, C 8 4, C 4 8, C 7 10, C 3 12, R 6 6 0, R 5 7 1, H 12, L 1 12 1, C 10 2, L 4 8 1, C 3 14, R 9 3 1, R 6 6 0, R 7 5 1], R 6 3 0, C 7 2], C 5 1, C 0 6, C 1 5, R 5 2 0, C 5 1, N 7 [C 0 8, C 1 7, N 10 [L 0 11 2, L 1 10 1, L 8 3 2, L 5 6 1, C 0 12, C 7 4, H 11, C 4 7, L 6 5 2, L 1 10 1, L 2 9 2, L 5 6 1, C 3 14, H 12, H 11, C 3 8], C 5 3, C 0 8, C 1 7, N 10 [L 0 11 2, L 1 10 1, L 8 3 2, C 2 12, C 0 12, C 7 4, H 11, C 4 7, H 13, L 1 10 1, L 2 9 2, H 14, C 3 14, R 7 4 0, H 11, C 3 8], C 5 3, C 6 2, L 1 7 1, C 2 6, L 5 3 1, C 3 9, N 9 [L 0 10 2, L 1 9 1, H 12, L 5 5 2, H 10, C 7 3, H 13, C 4 6, H 15, L 1 9 1, L 2 8 2, L 3 14 1, H 10, R 7 3 0, H 13, C 3 7], N 10 [L 0 12 2, C 3 11, H 11, L 4 7 2, R 0 12 2, R 7 4 0, H 11, C 4 10, H 14, H 12, H 11, L 3 14 1, C 3 15, R 7 4 0, H 11, C 3 9], N 9 [L 0 10 2, L 1 9 1, L 8 3 1, L 5 5 2, C 0 11, C 7 3, H 10, C 4 6, C 3 9, L 1 9 1, L 2 8 2, L 3 10 1, C 3 13, R 7 3 0, H 10, C 3 7]], L 1 5 1, C 2 4, L 5 1 1, C 3 7, N 7 [L 0 8 2, L 1 7 1, N 10 [H 11, C 1 12, L 11 5 1, C 3 8, L 19 5 1, C 3 12, L 21 5 1, R 5 6 1, H 11, L 1 12 1, L 11 5 1, L 3 8 1, C 3 14, L 13 5 1, L 17 5 1, L 15 5 1], L 5 3 2, N 8 [C 0 9, C 1 8, R 5 5 0, C 5 4, C 0 9, C 1 8, R 5 5 0, C 5 4, H 10, L 1 8 1, C 2 7, H 10, C 3 10, C 6 3, R 5 5 0, R 5 4 0], N 8 [C 0 9, C 1 8, R 5 5 0, C 5 4, C 0 9, C 1 8, R 5 5 0, C 5 4, C 8 2, L 1 8 1, C 2 7, L 4 7 1, C 3 10, C 6 3, R 5 5 0, R 5 4 0], R 5 5 0, C 4 4, N 9 [L 0 10 2, L 1 9 1, H 14, L 5 5 2, H 10, C 1 10, H 17, C 4 6, C 8 2, L 1 9 1, L 2 8 2, L 4 8 1, H 10, H 13, H 11, C 3 7], L 1 7 1, L 2 6 2, N 9 [H 10, L 1 10 1, L 7 3 1, L 4 6 1, H 10, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 17 16 1, L 4 10 1, H 10, L 1 10 1, L 7 3 1, L 4 6 1, H 10, L 3 10 1, L 3 8 1, C 3 8], N 8 [C 0 10, H 9, C 3 11, C 4 5, R 0 9 1, C 3 9, R 5 5 0, R 5 4 0, H 11, H 9, C 7 2, L 4 5 1, C 3 11, R 6 3 1, R 5 5 0, R 5 4 0], N 8 [H 9, C 1 9, C 6 4, C 4 5, R 0 9 1, C 3 9, R 5 5 0, R 5 4 0, H 9, L 1 9 1, C 7 2, L 4 5 1, C 3 11, R 6 3 1, R 5 5 0, R 5 4 0], R 5 5 0, C 3 5], R 5 2 0, R 5 1 0]
theorem ok : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 3), none, none, some (tr4 0 0 3)⟩ 3 false cert = true := by decide

end BeaverFoundations.BB4Cert.S_r1_8_15_3
