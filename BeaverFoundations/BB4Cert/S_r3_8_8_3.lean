import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_8_8_3

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 6 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 0 0 0)⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := N 7 [L 0 8 2, L 6 2 1, L 7 1 1, N 8 [L 0 9 2, L 6 3 1, L 7 2 1, L 8 1 1, L 3 6 2, L 6 3 1, C 7 2, L 5 5 1, L 3 6 2, L 6 3 1, L 7 2 1, L 8 1 1, H 17, L 1 8 1, L 5 5 1, L 4 7 1], N 8 [L 0 9 2, L 6 3 1, L 0 10 2, H 9, L 0 9 2, H 16, C 0 17, H 9, L 3 6 2, L 6 3 1, C 7 2, H 9, R 13 6 0, L 1 8 1, C 1 12, H 9], N 9 [L 0 10 2, L 6 4 1, L 6 5 1, L 9 1 1, L 0 10 2, C 6 4, C 20 5, C 17 1, L 3 7 2, L 6 4 1, L 7 3 2, L 9 1 1, H 13, L 1 9 1, R 20 5 0, R 21 1 0], L 2 6 1, L 5 3 1, L 3 5 2, L 6 2 1, L 7 1 1, N 8 [L 0 9 2, L 6 3 1, L 7 2 1, L 8 1 1, H 9, L 6 5 1, L 2 7 1, L 5 4 1, L 3 6 2, L 6 3 1, L 7 2 1, L 8 1 1, H 9, L 4 5 1, H 10, R 33 1 0], N 8 [L 0 10 2, H 10, L 2 7 1, L 5 4 1, H 16, H 16, H 14, H 9, L 3 7 2, H 10, L 2 7 1, L 5 4 1, R 13 6 0, L 4 8 1, H 16, H 9], L 4 4 1, N 9 [L 0 10 2, L 6 4 1, L 2 12 1, H 10, L 0 11 2, H 11, L 2 8 1, L 5 5 1, L 3 7 2, L 6 4 1, L 7 3 2, H 10, R 15 6 0, L 4 6 1, C 8 2, H 12], N 10 [L 0 11 2, L 6 5 1, L 2 11 1, L 10 1 1, L 0 11 2, L 6 5 1, R 20 2 0, C 20 1, L 3 8 2, L 6 5 1, L 7 4 2, L 10 1 1, H 14, L 1 10 1, H 16, R 21 1 0]]
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 0 0 1)⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := N 6 [L 0 7 2, L 6 2 1, L 6 1 1, N 7 [L 0 8 2, L 6 3 1, L 6 2 1, L 7 1 1, L 0 8 2, L 6 3 1, C 6 2, C 13 1, L 3 5 2, L 6 3 1, L 6 2 1, L 7 1 1, H 11, L 1 7 1, L 5 4 1, H 13], L 0 7 2, N 10 [L 0 11 2, L 7 4 1, L 6 5 2, L 10 1 1, L 0 11 2, C 7 4, C 16 5, C 18 1, L 3 8 2, L 7 4 1, L 8 3 2, L 10 1 1, H 14, L 1 10 1, R 16 5 0, H 15], C 13 1, N 7 [L 0 8 2, L 5 5 1, C 6 2, L 7 1 1, C 0 13, C 14 5, C 10 2, C 11 1, L 3 5 2, L 5 5 1, C 5 4, L 7 1 1, H 20, L 1 7 1, R 10 2 0, H 11], L 3 4 2, L 6 2 1, L 6 1 1, N 7 [L 0 8 2, L 6 3 1, L 6 2 1, L 7 1 1, H 8, L 6 5 1, L 2 6 1, L 5 3 1, L 3 5 2, L 6 3 1, L 6 2 1, L 7 1 1, H 8, L 4 4 1, H 9, L 2 7 1], N 10 [L 0 11 2, H 15, L 2 13 1, H 11, C 0 14, H 12, L 2 9 1, L 2 14 1, L 3 8 2, H 15, L 2 11 1, H 11, R 11 6 0, L 4 7 1, C 9 2, L 2 10 1], L 1 6 1, N 10 [L 0 13 2, H 38, L 15 12 1, L 5 21 3, R 0 12 2, H 12, R 21 1 0, R 12 1 0, L 3 10 3, L 4 7 2, L 11 3 1, H 25, R 10 6 0, R 17 1 0, C 9 2, R 22 1 0], N 7 [H 8, L 2 11 1, L 2 6 1, L 5 3 1, H 20, H 12, R 18 2 0, R 11 1 0, H 8, L 2 11 1, L 2 6 1, L 5 3 1, H 12, H 10, H 11, H 11]]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 0 0 2)⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := N 6 [L 0 7 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 6 4 1, L 2 7 1, L 5 4 1, L 3 6 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 4 5 1, H 10, L 5 5 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 6 2 1, L 0 8 2, L 6 5 1, C 16 1, C 6 2, L 3 5 2, L 7 2 1, L 7 1 1, L 6 2 1, H 11, L 1 7 1, H 12, L 2 7 1], L 6 1 1, L 0 7 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 6 3 2, H 9, C 6 4, L 2 7 1, C 5 4, L 3 6 2, L 7 2 1, L 8 1 1, L 6 5 2, H 9, L 4 5 1, H 10, L 5 5 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, C 6 2, C 0 13, C 12 5, C 14 1, C 13 2, L 3 5 2, L 7 2 1, L 7 1 1, L 2 7 1, H 17, L 1 7 1, H 10, R 14 2 0], C 10 1, L 3 4 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 6 4 1, L 2 7 1, L 5 4 1, L 3 6 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 4 5 1, H 10, L 5 5 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 6 2 1, H 8, L 6 3 1, L 2 6 1, L 5 3 1, L 3 5 2, L 7 2 1, L 7 1 1, L 6 2 1, H 8, L 4 4 1, H 9, L 5 4 1], L 6 1 1, N 10 [L 0 11 2, H 12, H 11, L 5 10 2, C 0 14, L 5 11 2, L 2 9 1, L 5 11 2, L 3 8 2, H 12, H 11, L 5 13 2, R 11 6 0, L 4 7 1, C 9 2, L 5 7 2], L 1 6 1, N 7 [H 8, L 6 3 2, L 2 6 1, L 5 3 1, L 19 9 2, R 12 5 0, R 14 1 0, H 10, H 8, L 6 3 2, L 2 6 1, L 5 3 1, H 18, H 10, H 10, H 10], R 13 1 0]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 0 0 3)⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := C 0 9
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 0 1 0)⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := N 7 [L 0 8 2, L 6 2 1, L 7 1 1, N 8 [L 0 9 2, L 6 3 1, L 7 2 1, L 8 1 1, C 3 6, L 6 3 1, C 7 2, C 12 1, L 3 6 2, L 6 3 1, L 7 2 1, L 8 1 1, L 5 9 2, L 1 8 1, L 5 5 2, R 12 1 0], N 8 [L 0 9 2, L 6 3 1, C 0 17, H 9, C 0 10, H 10, C 0 17, H 13, C 3 6, L 6 3 1, C 7 2, H 9, R 8 6 0, C 1 13, C 8 2, H 13], N 9 [L 0 10 2, L 6 4 1, L 6 5 1, L 9 1 1, C 0 17, C 6 4, C 10 5, C 15 1, L 3 7 2, L 6 4 1, L 7 3 2, L 9 1 1, H 20, L 1 9 1, R 10 5 0, R 15 1 0], C 2 6, N 10 [C 0 11, C 11 3, C 10 2, C 10 1, C 0 11, C 11 3, C 10 2, C 10 1, C 13 3, C 6 5, C 11 3, L 10 1 1, H 14, C 1 10, R 10 2 0, R 10 1 0], L 3 5 2, L 6 2 1, L 7 1 1, N 8 [L 0 9 2, L 6 3 1, L 7 2 1, L 8 1 1, H 9, L 6 5 1, L 2 7 1, C 19 1, L 3 6 2, L 6 3 1, L 7 2 1, L 8 1 1, H 9, L 4 5 1, H 10, R 9 7 0], N 8 [L 0 10 2, H 10, L 2 7 1, C 5 4, R 0 10 1, H 10, R 2 19 1, H 13, L 3 7 2, H 10, L 2 7 1, H 11, R 8 6 0, R 4 13 1, C 8 2, H 13], C 4 4, N 9 [L 0 10 2, L 6 4 1, L 2 12 1, H 10, C 0 12, H 11, C 2 8, H 12, L 3 7 2, L 6 4 1, L 7 3 2, H 10, R 8 6 1, C 4 6, C 8 2, H 12], N 10 [H 11, R 13 3 1, R 14 3 0, R 11 3 0, R 0 11 1, R 11 3 1, R 10 2 0, R 10 1 0, H 11, L 6 7 2, C 2 9, L 13 1 1, H 14, H 13, R 10 2 0, R 10 1 0]]
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 6 [L 0 7 2, L 6 2 1, L 6 1 1, N 7 [L 0 8 2, L 6 3 1, L 6 2 1, L 7 1 1, C 0 13, L 6 3 1, C 6 2, C 11 1, L 3 5 2, L 6 3 1, L 6 2 1, L 7 1 1, H 16, L 1 7 1, C 5 4, R 11 1 0], N 7 [C 0 8, C 6 3, C 0 9, H 8, C 0 8, C 6 3, C 0 9, H 8, C 0 12, L 6 3 2, C 6 2, H 8, R 7 6 0, C 1 7, R 0 9 1, H 8], N 8 [C 0 9, C 6 4, C 6 5, C 8 1, C 0 9, C 6 4, C 6 5, C 8 1, C 6 8, L 6 4 2, C 6 3, L 8 1 1, H 12, C 1 8, R 6 5 0, R 8 1 0], C 11 1, N 9 [C 0 10, C 6 5, C 8 2, C 9 1, C 0 10, C 6 5, C 8 2, C 9 1, C 7 5, C 7 9, C 6 4, L 9 1 1, H 13, C 1 9, R 8 2 0, R 9 1 0], C 3 4, L 6 2 1, L 6 1 1, N 7 [L 0 8 2, L 6 3 1, L 6 2 1, L 7 1 1, H 8, L 6 5 1, C 2 6, C 12 3, L 3 5 2, L 6 3 1, L 6 2 1, L 7 1 1, H 8, C 4 4, H 9, R 12 3 0], N 7 [C 0 9, H 9, R 3 15 0, H 14, R 0 8 1, R 6 3 0, R 2 11 1, H 8, C 3 6, H 9, C 2 6, H 18, R 7 6 0, C 4 7, C 11 2, H 8], C 1 9, N 8 [L 0 9 2, L 6 4 2, C 9 8, H 9, C 0 10, H 10, R 13 1 0, R 10 1 0, C 3 6, L 6 4 2, L 6 3 2, H 9, R 8 6 0, R 11 1 0, C 7 2, R 10 1 0], N 9 [H 10, C 6 9, C 7 6, R 7 3 0, R 0 10 1, R 6 5 0, R 8 2 0, R 9 1 0, H 10, L 7 13 3, R 2 8 1, R 7 7 0, H 13, H 12, R 8 2 0, R 9 1 0]]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 0 1 2)⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := N 6 [L 0 7 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 6 4 1, L 2 7 1, C 5 4, L 3 6 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 4 5 1, H 10, L 1 10 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 6 2 1, C 0 13, L 6 5 1, C 14 1, C 6 2, L 3 5 2, L 7 2 1, L 7 1 1, L 6 2 1, H 16, L 1 7 1, H 10, L 2 7 1], L 6 1 1, N 7 [C 0 8, H 9, H 8, C 0 9, C 0 8, H 9, H 8, C 0 9, C 0 12, H 9, H 8, C 6 2, R 7 6 0, C 1 7, H 8, R 0 9 1], N 10 [L 0 11 2, L 9 2 1, L 10 1 1, L 8 3 2, H 11, C 7 4, C 8 7, C 8 4, C 3 8, L 9 2 1, L 10 1 1, L 6 5 2, H 11, C 8 5, H 12, R 8 4 0], N 12 [C 0 13, L 12 2 1, C 12 1, C 11 2, C 0 13, C 11 5, C 12 1, C 11 2, C 8 5, L 12 2 1, L 12 1 1, C 6 7, H 16, C 1 12, R 12 1 0, R 11 2 0], C 8 1, C 3 4, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 6 4 1, L 2 7 1, C 10 5, L 3 6 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 4 5 1, H 10, R 10 5 0], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 6 2 1, H 8, L 6 3 1, C 2 6, C 9 3, L 3 5 2, L 7 2 1, L 7 1 1, L 6 2 1, H 8, C 4 4, H 9, R 9 3 0], L 6 1 1, N 7 [C 0 9, H 15, H 17, R 3 12 0, R 0 8 1, H 9, H 8, R 8 7 0, C 3 6, R 20 52 0, C 2 6, C 8 11, R 7 6 0, C 4 7, H 8, R 8 7 0], C 1 9, N 8 [L 0 9 2, H 10, H 9, H 10, C 0 10, H 11, H 14, H 11, C 3 6, H 10, H 9, L 6 3 2, R 8 6 0, H 12, C 7 2, H 11], R 8 1 0]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 0 1 3)⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := L 3 3 2
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 0 0)⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := N 7 [L 0 8 2, L 6 2 1, L 7 1 1, N 8 [L 0 9 2, L 6 3 1, L 7 2 1, L 8 1 1, L 3 6 2, L 6 3 1, C 7 2, L 5 5 1, L 3 6 2, L 6 3 1, L 7 2 1, L 8 1 1, L 8 5 3, L 1 8 1, L 5 5 1, L 4 7 1], N 8 [L 0 9 2, L 6 3 1, L 3 7 2, H 9, C 0 17, H 10, L 2 7 1, C 5 4, L 3 6 2, L 6 3 1, C 7 2, H 9, C 4 9, L 4 5 1, C 8 2, H 11], N 9 [L 0 10 2, L 6 4 1, L 6 5 1, L 9 1 1, L 3 7 2, C 6 4, C 18 5, C 5 6, L 3 7 2, L 6 4 1, L 7 3 2, L 9 1 1, L 8 5 2, L 1 9 1, R 18 5 0, L 4 8 1], L 2 6 1, L 5 3 1, L 3 5 2, L 6 2 1, L 7 1 1, N 8 [L 0 9 2, L 6 3 1, L 7 2 1, L 8 1 1, H 9, L 6 5 1, L 2 7 1, L 5 4 1, L 3 6 2, L 6 3 1, L 7 2 1, L 8 1 1, H 9, L 4 5 1, H 10, L 4 10 1], N 8 [L 0 10 2, H 10, L 2 7 1, L 5 4 1, R 3 74 3, H 10, H 14, L 1 9 1, L 3 7 2, H 10, L 2 7 1, L 5 4 1, H 16, H 12, C 8 2, L 4 6 1], L 4 4 1, N 9 [L 0 10 2, L 6 4 1, L 2 12 1, H 10, C 0 21, H 11, L 2 8 1, L 5 5 1, L 3 7 2, L 6 4 1, L 7 3 2, H 10, H 18, L 4 6 1, C 8 2, H 12], N 10 [L 0 11 2, L 6 5 1, L 2 11 1, L 10 1 1, L 3 8 2, L 6 5 1, C 7 4, L 5 7 1, L 3 8 2, L 6 5 1, L 7 4 2, L 10 1 1, L 8 5 1, L 1 10 1, L 4 9 1, L 4 9 1]]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 0 1)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 6 [L 0 7 2, L 6 2 1, L 6 1 1, N 7 [L 0 8 2, L 6 3 1, L 6 2 1, L 7 1 1, L 3 5 2, L 6 3 1, C 6 2, C 5 4, L 3 5 2, L 6 3 1, L 6 2 1, L 7 1 1, L 2 9 1, L 1 7 1, L 5 4 1, H 11], N 7 [L 0 8 2, L 6 3 2, L 0 9 2, H 8, C 0 13, H 12, C 0 11, H 8, L 3 5 2, L 6 3 2, C 6 2, H 8, C 2 9, L 1 7 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 8], N 8 [L 0 9 2, L 6 4 2, L 6 5 2, L 8 1 1, L 0 9 2, C 6 4, C 14 5, C 14 1, L 3 6 2, L 6 4 2, L 6 3 2, L 8 1 1, H 12, L 1 8 1, R 14 5 0, H 13], L 2 5 1, C 5 2, L 3 4 2, L 6 2 1, L 6 1 1, N 7 [L 0 8 2, L 6 3 1, L 6 2 1, L 7 1 1, H 8, L 6 5 1, L 2 6 1, L 5 3 1, L 3 5 2, L 6 3 1, L 6 2 1, L 7 1 1, H 8, L 4 4 1, H 9, L 2 7 1], N 7 [L 0 9 2, H 9, L 2 6 1, L 5 3 1, C 3 52, H 12, R 2 13 2, H 8, L 3 6 2, H 9, L 2 6 1, L 5 3 1, R 11 6 1, L 4 7 1, C 13 2, H 8], L 4 3 1, N 8 [L 0 9 2, L 6 4 2, L 2 11 1, H 9, C 0 17, H 10, L 2 7 1, C 5 4, L 3 6 2, L 6 4 2, L 6 3 2, H 9, R 13 6 1, L 4 5 1, C 7 2, L 2 8 1], L 2 6 1]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 0 2)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := N 6 [L 0 7 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 6 4 1, L 2 7 1, L 5 4 1, L 3 6 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 4 5 1, H 10, L 5 5 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 6 2 1, L 3 5 2, L 6 5 1, L 2 7 1, C 6 2, L 3 5 2, L 7 2 1, L 7 1 1, L 6 2 1, L 5 6 1, L 1 7 1, H 10, L 2 7 1], L 6 1 1, N 7 [L 0 8 2, H 9, H 8, L 0 9 2, C 0 13, H 9, H 8, C 0 11, L 3 5 2, H 9, H 8, C 6 2, R 13 6 0, L 1 7 1, H 8, C 16 4], N 10 [L 0 11 2, L 9 2 1, L 10 1 1, L 8 3 2, H 11, C 7 4, L 2 9 1, C 5 6, L 3 8 2, L 9 2 1, L 10 1 1, L 6 5 2, H 11, L 4 7 1, H 12, L 5 7 1], L 2 5 1, C 5 2, L 3 4 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 6 4 1, L 2 7 1, L 5 4 1, L 3 6 2, L 7 2 1, L 8 1 1, L 6 3 1, H 9, L 4 5 1, H 10, L 5 5 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 6 2 1, H 8, L 6 3 1, L 2 6 1, L 5 3 1, L 3 5 2, L 7 2 1, L 7 1 1, L 6 2 1, H 8, L 4 4 1, H 9, L 5 4 1], L 6 1 1, N 7 [L 0 9 2, H 15, L 2 6 1, L 5 3 1, R 23 15 0, H 9, H 8, R 8 11 0, L 3 6 2, L 5 8 1, L 2 6 1, L 5 3 1, R 14 6 0, L 4 7 1, H 8, L 18 5 1], L 4 3 1, N 8 [L 0 9 2, H 10, H 9, H 10, C 0 17, H 11, L 2 7 1, C 5 4, L 3 6 2, H 10, H 9, L 6 3 2, R 18 6 0, L 4 5 1, C 7 2, L 5 5 1], L 5 3 1]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 0 3)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := L 0 14 3
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := N 14 [L 0 15 3, H 16, H 15, L 14 1 1, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (4, 4), (8, 9), (10, 11), (12, 13), (4, 4), (4, 14), (15, 16), (4, 4), (4, 4), (4, 4), (17, 18), (19, 20), (21, 22), (4, 4), (4, 23), (24, 25), (4, 4), (4, 4), (4, 4), (17, 18), (19, 20)], [(0, 0, 0), (0, 0, 6), (0, 0, 8), (0, 0, 15), (0, 0, 17), (0, 0, 24), (0, 1, 2), (0, 1, 7), (0, 1, 10), (0, 1, 16), (0, 1, 19), (0, 1, 25), (0, 3, 0), (0, 3, 6), (0, 3, 8), (0, 3, 15), (0, 3, 17), (0, 3, 24), (0, 4, 2), (0, 4, 7), (0, 4, 10), (0, 4, 16), (0, 4, 19), (0, 4, 25), (0, 5, 0), (0, 5, 6), (0, 5, 8), (0, 5, 15), (0, 5, 17), (0, 5, 24), (0, 6, 2), (0, 6, 7), (0, 6, 10), (0, 6, 16), (0, 6, 19), (0, 6, 25), (1, 0, 9), (1, 0, 18), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 11), (1, 1, 15), (1, 1, 20), (1, 1, 24), (1, 3, 1), (1, 3, 7), (1, 3, 9), (1, 3, 16), (1, 3, 18), (1, 3, 25), (1, 4, 0), (1, 4, 3), (1, 4, 6), (1, 4, 11), (1, 4, 15), (1, 4, 20), (1, 4, 24), (1, 5, 1), (1, 5, 7), (1, 5, 9), (1, 5, 16), (1, 5, 18), (1, 5, 25), (1, 6, 0), (1, 6, 3), (1, 6, 6), (1, 6, 11), (1, 6, 15), (1, 6, 20), (1, 6, 24), (2, 0, 3), (2, 0, 11), (2, 0, 20), (2, 3, 3), (2, 3, 11), (2, 3, 20), (2, 5, 3), (2, 5, 11), (2, 5, 20), (3, 0, 5), (3, 0, 12), (3, 0, 14), (3, 0, 21), (3, 0, 23), (3, 1, 1), (3, 1, 9), (3, 1, 13), (3, 1, 18), (3, 1, 22), (3, 3, 5), (3, 3, 14), (3, 3, 23), (3, 4, 1), (3, 4, 9), (3, 4, 13), (3, 4, 18), (3, 4, 22), (3, 5, 5), (3, 5, 14), (3, 5, 23), (3, 6, 1), (3, 6, 9), (3, 6, 13), (3, 6, 18), (3, 6, 22)]⟩, H 16, H 15, C 20 1, H 23, H 16, H 15, L 14 1 1, H 20, L 1 14 2, H 15, H 32]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 21 [L 0 22 3, L 21 2 1, L 21 1 1, H 22, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 25, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 22, L 14 8 3, L 21 2 1, L 21 1 1, H 22, L 78 24 1, L 80 18 1, L 11 12 1, H 22]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := R 3 11 0
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := R 0 15 1
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := N 14 [H 17, H 18, H 25, L 21 1 1, R 6 9 0, H 16, H 15, R 8 8 0, L 15 9 2, H 18, L 2 13 3, H 18, R 6 9 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 2), (0, 3, 3), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 3), (2, 2, 3), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (3, 2, 0), (3, 2, 1), (3, 3, 0), (3, 3, 1)]⟩, H 15, R 8 8 0]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := R 2 11 1
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := N 15 [R 9 7 1, R 1 15 2, H 16, R 8 9 0, R 0 16 1, H 17, H 16, R 15 1 0, R 6 10 0, R 3 18 0, H 16, R 8 11 0, R 9 7 1, R 1 15 2, H 16, R 15 1 0]
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := N 14 [L 0 15 3, H 16, H 15, L 14 1 1, R 15 15 0, H 16, H 15, H 32, H 23, H 16, H 15, L 14 1 1, R 15 15 0, R 21 15 1, H 15, R 18 15 1]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (4, 4), (4, 8), (9, 10), (4, 4), (4, 11), (12, 13), (4, 4), (4, 14), (15, 16), (4, 4), (4, 11), (12, 13)], [(0, 0, 0), (0, 0, 6), (0, 0, 12), (0, 1, 2), (0, 1, 7), (0, 1, 9), (0, 1, 13), (0, 1, 15), (0, 3, 0), (0, 3, 6), (0, 3, 12), (0, 4, 2), (0, 4, 7), (0, 4, 9), (0, 4, 13), (0, 4, 15), (0, 5, 0), (0, 5, 6), (0, 5, 12), (0, 6, 2), (0, 6, 7), (0, 6, 9), (0, 6, 13), (0, 6, 15), (1, 1, 0), (1, 1, 3), (1, 1, 10), (1, 1, 16), (1, 3, 1), (1, 3, 7), (1, 3, 13), (1, 4, 0), (1, 4, 3), (1, 4, 10), (1, 4, 16), (1, 5, 1), (1, 5, 7), (1, 5, 13), (1, 6, 0), (1, 6, 3), (1, 6, 10), (1, 6, 16), (2, 0, 3), (2, 0, 10), (2, 0, 16), (2, 3, 3), (2, 3, 10), (2, 3, 16), (2, 5, 3), (2, 5, 10), (2, 5, 16), (3, 0, 5), (3, 0, 11), (3, 1, 1), (3, 1, 8), (3, 1, 14), (3, 3, 5), (3, 3, 11), (3, 4, 1), (3, 4, 8), (3, 4, 14), (3, 5, 5), (3, 5, 11), (3, 6, 1), (3, 6, 8), (3, 6, 14)]⟩
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := C 12 2
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := R 9 6 1
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := R 4 9 1
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := C 11 2
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := N 15 [C 14 2, R 7 9 1, R 8 10 0, R 8 8 0, R 0 16 1, H 17, H 16, R 15 1 0, R 8 9 0, R 4 12 1, R 11 5 1, R 13 3 0, R 9 7 1, R 10 6 2, H 16, R 15 1 0]
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := N 12 [c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27]
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_28 = true := by
  unfold c_28
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_nil)))))))))))))))))

private def c_29 : BB4Cert := L 1 5 1
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := N 6 [N 7 [L 0 8 2, L 0 10 2, L 0 9 2, H 8, C 0 13, L 0 10 2, L 0 9 2, H 8, L 3 5 2, L 0 10 2, L 0 9 2, H 8, R 12 6 0, L 1 7 1, C 6 2, H 8], N 8 [L 0 9 2, L 9 2 1, L 9 2 1, L 8 1 1, L 0 9 2, L 9 2 1, L 9 2 1, C 14 1, L 3 6 2, L 9 2 1, L 9 2 1, L 8 1 1, H 12, L 1 8 1, L 6 3 1, R 23 1 0], L 2 5 1, C 5 2, N 7 [L 0 12 2, C 1 7, R 0 9 1, H 8, R 0 8 1, R 6 3 0, R 0 9 1, H 8, R 0 12 1, L 1 7 1, C 6 2, H 8, R 7 6 0, R 1 7 2, R 0 9 1, H 8], N 8 [H 9, C 9 4, C 6 9, C 6 6, R 0 9 1, C 6 4, R 6 5 0, R 8 1 0, H 9, L 9 4 1, C 2 7, H 11, H 12, H 11, R 6 5 0, R 8 1 0], R 11 1 0, N 9 [H 13, R 1 9 2, C 8 2, C 7 4, R 0 10 1, R 6 5 0, R 8 2 0, R 9 1 0, R 7 5 0, H 18, R 6 4 0, H 13, H 13, R 1 9 2, R 8 2 0, R 9 1 0], N 7 [L 0 8 2, L 3 7 2, L 3 6 2, H 8, C 0 10, H 9, C 2 6, C 10 3, L 3 5 2, L 3 7 2, L 3 6 2, H 8, R 7 6 0, C 4 4, C 7 2, R 10 3 0], N 8 [L 0 9 2, L 9 2 1, L 9 2 1, L 8 1 1, C 3 6, L 9 2 1, L 9 2 1, H 12, L 3 6 2, L 9 2 1, L 9 2 1, L 8 1 1, L 4 9 1, L 1 8 1, L 6 3 1, H 12], L 2 5 1, N 9 [L 0 10 2, H 12, H 11, H 10, C 0 12, H 11, C 2 8, C 10 5, L 3 7 2, H 12, H 11, H 10, R 8 6 1, C 4 6, C 8 2, R 10 5 0], N 7 [C 0 10, H 16, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, R 5 12 0, R 0 8 1, R 6 3 0, R 2 11 1, H 8, L 3 7 3, C 4 4, L 2 10 2, H 14, R 7 6 0, R 4 7 1, C 11 2, H 8], N 12 [L 0 14 3, H 14, L 80 18 1, R 4 11 1, R 0 15 1, H 14, R 2 11 1, R 8 8 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 14, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 16, R 10 6 2, R 4 9 1, C 11 2, R 8 8 0], N 8 [L 0 10 2, H 10, L 6 14 2, C 5 4, R 0 10 1, H 10, R 13 1 0, R 10 1 0, L 3 7 3, H 10, L 2 7 2, H 12, R 8 6 0, R 11 1 0, C 7 2, R 10 1 0], N 9 [H 10, C 7 4, H 11, R 7 3 0, R 0 10 1, R 6 5 0, R 8 2 0, R 9 1 0, H 10, R 4 6 1, H 11, H 12, H 13, H 12, R 8 2 0, R 9 1 0]]
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 2)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := N 7 [L 0 8 2, H 9, H 8, L 0 9 2, C 0 13, H 9, H 8, L 0 9 2, L 3 5 2, H 9, H 8, L 0 9 2, R 12 6 0, L 1 7 1, H 8, C 6 2]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 0), some (tr4 1 1 3)⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := N 10 [L 0 11 2, L 9 2 1, L 10 1 1, L 8 3 1, H 11, L 7 4 1, L 2 9 1, L 5 6 2, L 3 8 2, L 9 2 1, L 10 1 1, L 8 3 1, H 11, L 4 7 1, H 12, L 4 9 1]
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 1), some (tr4 1 1 3)⟩ 3 false c_32 = true := by decide

private def c_33 : BB4Cert := L 2 5 1
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 2), some (tr4 1 1 3)⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := C 5 2
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3), some (tr4 1 1 3)⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := N 7 [L 0 12 2, C 1 7, H 8, R 0 9 1, R 0 8 1, H 9, H 8, R 0 9 1, R 0 12 1, L 1 7 1, H 8, C 6 2, R 7 6 0, R 1 7 2, H 8, R 0 9 1]
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 1 0), some (tr4 1 1 3)⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := N 10 [H 11, L 13 2 1, L 8 7 2, C 5 6, H 11, C 7 4, R 8 7 0, R 8 4 0, H 11, L 13 2 1, L 2 9 2, R 8 6 1, H 11, R 8 5 0, H 12, R 8 4 0]
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 1 1), some (tr4 1 1 3)⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := N 12 [H 16, H 15, H 15, C 11 2, R 0 13 1, R 11 5 0, R 12 1 0, R 11 2 0, R 8 5 0, H 15, H 15, R 6 7 0, H 16, R 1 12 2, R 12 1 0, R 11 2 0]
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 3)⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := R 8 1 0
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 3)⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := N 7 [L 0 8 2, H 9, H 8, L 3 6 2, C 0 10, L 3 7 2, C 2 6, R 9 3 0, L 3 5 2, H 9, H 8, L 3 6 2, R 7 6 0, C 4 4, C 7 2, R 9 3 0]
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 1 0 0), some (tr4 1 1 3)⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := N 10 [L 0 11 2, L 9 2 1, L 10 1 1, L 8 3 1, H 11, L 7 4 1, L 2 9 1, L 4 10 1, L 3 8 2, L 9 2 1, L 10 1 1, L 8 3 1, H 11, L 4 7 1, H 12, L 4 13 1]
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 1 0 1), some (tr4 1 1 3)⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := L 2 5 1
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 1 1 3)⟩ 3 false c_41 = true := by decide

private def c_42 : BB4Cert := R 8 3 0
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 1 3)⟩ 3 false c_42 = true := by decide

private def c_43 : BB4Cert := N 7 [C 0 10, H 22, H 10, R 5 12 0, R 0 8 1, H 9, H 8, R 8 7 0, L 3 7 3, C 4 4, H 10, R 8 9 0, R 7 6 0, R 4 7 1, H 8, R 8 7 0]
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 1 1 0), some (tr4 1 1 3)⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := N 12 [L 0 14 3, L 1 14 2, H 21, R 4 11 1, R 0 15 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 3), (2, 2, 3), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 3, 0), (3, 3, 1), (3, 3, 2)]⟩, R 2 11 1, R 8 6 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 21 15 1, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (4, 4), (4, 8), (9, 10), (4, 4), (4, 11), (12, 13), (4, 4), (4, 14), (15, 16), (4, 4), (4, 11), (12, 13)], [(0, 0, 0), (0, 0, 6), (0, 0, 12), (0, 1, 7), (0, 1, 13), (0, 4, 7), (0, 4, 13), (0, 6, 7), (0, 6, 13), (1, 1, 0), (1, 1, 3), (1, 1, 10), (1, 1, 16), (1, 3, 1), (1, 3, 7), (1, 3, 13), (1, 4, 0), (1, 4, 3), (1, 4, 10), (1, 4, 16), (1, 5, 1), (1, 5, 7), (1, 5, 13), (1, 6, 0), (1, 6, 3), (1, 6, 10), (1, 6, 16), (2, 0, 3), (2, 0, 10), (2, 0, 16), (2, 3, 3), (2, 3, 10), (2, 3, 16), (2, 5, 3), (2, 5, 10), (2, 5, 16), (3, 0, 5), (3, 0, 11), (3, 1, 1), (3, 1, 2), (3, 1, 8), (3, 1, 9), (3, 1, 14), (3, 1, 15), (3, 3, 0), (3, 3, 5), (3, 3, 6), (3, 3, 11), (3, 3, 12), (3, 4, 1), (3, 4, 2), (3, 4, 8), (3, 4, 9), (3, 4, 14), (3, 4, 15), (3, 5, 0), (3, 5, 5), (3, 5, 6), (3, 5, 11), (3, 5, 12), (3, 6, 1), (3, 6, 2), (3, 6, 8), (3, 6, 9), (3, 6, 14), (3, 6, 15)]⟩, R 8 8 1, R 10 6 2, R 4 9 1, C 11 2, R 8 6 0]
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 1 3)⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := N 8 [L 0 10 2, H 11, H 14, C 5 4, R 0 10 1, H 11, H 14, H 11, L 3 7 3, H 11, L 2 7 2, H 13, R 8 6 0, H 12, C 7 2, H 11]
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 1 1 2), some (tr4 1 1 3)⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := R 8 1 0
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 1 3)⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := N 6 [c_31, c_32, c_33, c_34, c_35, c_36, c_37, c_38, c_39, c_40, c_41, c_42, c_43, c_44, c_45, c_46]
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, some (tr4 1 1 3)⟩ 3 false c_47 = true := by
  unfold c_47
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_31 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_nil)))))))))))))))))

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_28, c_29, c_30, c_47]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), none, none⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_47 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_8_8_3
