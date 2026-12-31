import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r1_11_11_7

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

def cert : BB4Cert := N 5 [C 0 6, C 1 5, L 5 2 1, C 5 1, C 0 6, C 1 5, N 8 [C 0 9, C 1 8, C 6 3, C 5 4, C 0 9, C 1 8, C 6 3, C 5 4, N 10 [C 0 11, C 1 10, C 6 5, C 5 6, C 0 11, C 1 10, C 6 5, C 5 6, C 9 2, H 13, L 6 5 1, C 7 4, R 0 11 0, R 1 10 0, C 2 9, R 5 6 0], N 11 [C 9 4, C 3 12, L 6 6 1, L 5 7 2, H 12, C 1 12, C 8 4, C 4 8, C 11 2, L 9 3 2, L 6 6 1, L 7 5 2, H 12, R 1 12 0, C 10 2, R 4 8 0], L 6 3 1, C 7 2, R 0 9 0, R 1 8 0, C 2 7, R 5 4 0], C 5 1, N 7 [C 0 8, C 1 7, L 5 4 1, C 5 3, C 0 8, C 1 7, N 12 [C 0 13, C 1 12, C 8 5, C 5 8, C 0 13, C 1 12, C 8 5, C 5 8, C 6 7, C 11 4, L 8 5 1, C 9 4, R 0 13 0, R 1 12 0, C 2 11, H 14], C 5 3, C 6 2, N 9 [H 10, C 7 3, L 5 7 1, C 4 6, R 0 10 0, R 1 9 0, H 12, R 5 5 1, H 10, L 7 3 1, L 5 7 1, C 3 7, R 0 10 0, R 1 9 0, R 2 8 1, H 11], L 5 4 1, L 5 3 1, R 0 8 0, R 1 7 0, C 2 6, N 9 [H 12, C 3 10, R 14 12 0, L 5 5 2, C 0 11, C 7 3, H 10, C 4 6, R 4 8 0, H 11, R 3 12 1, R 3 10 0, R 0 11 0, R 7 3 0, H 10, R 4 6 0]], N 7 [N 8 [C 0 9, C 1 8, L 5 5 1, C 5 4, C 0 9, C 1 8, L 5 5 1, C 5 4, H 10, C 6 3, L 5 5 1, L 5 4 1, R 0 9 0, R 1 8 0, C 2 7, H 10], N 8 [C 0 9, C 1 8, L 5 5 1, C 5 4, C 0 9, C 1 8, L 5 5 1, C 5 4, C 8 2, C 6 3, L 5 5 1, L 5 4 1, R 0 9 0, R 1 8 0, C 2 7, R 4 7 0], L 5 5 1, C 4 4, R 0 8 0, R 1 7 0, N 10 [R 12 5 0, C 3 12, R 21 5 0, L 5 6 2, H 11, C 1 12, R 11 5 0, C 3 8, C 10 2, R 13 5 0, R 17 5 0, R 15 5 0, H 11, R 1 12 0, R 11 5 0, R 3 8 0], R 5 3 1, N 8 [C 6 4, C 3 9, L 5 5 1, L 5 4 1, C 0 10, H 9, H 11, C 4 5, H 10, L 6 3 2, L 5 5 1, L 5 4 1, R 0 10 0, H 9, C 7 2, R 4 5 0], N 8 [C 6 4, C 3 9, L 5 5 1, L 5 4 1, H 9, C 1 9, C 6 4, C 4 5, C 8 2, L 6 3 2, L 5 5 1, L 5 4 1, H 9, R 1 9 0, C 7 2, R 4 5 0], L 5 5 1, C 3 5, R 0 8 0, R 1 7 0, R 2 6 1, N 9 [H 10, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 17 16 0, R 4 10 0, H 10, R 1 10 0, R 7 3 0, R 4 6 0, H 10, R 3 10 0, R 3 8 0, C 3 8, H 10, R 1 10 0, R 7 3 0, R 4 6 0]], L 5 2 1, L 5 1 1, R 0 6 0, R 1 5 0, C 2 4, R 5 1 0]
theorem ok : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, none, some (tr4 0 1 3)⟩ 3 false cert = true := by decide

end BeaverFoundations.BB4Cert.S_r1_11_11_7
