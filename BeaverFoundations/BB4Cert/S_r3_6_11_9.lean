import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_6_11_9

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 5 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 0), none, some (tr4 1 0 1), none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := L 4 4 1
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 1), none, some (tr4 1 0 1), none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := N 5 [L 0 6 2, L 6 4 1, L 5 1 1, N 6 [L 0 7 2, L 7 4 1, L 5 2 1, L 6 1 1, L 0 7 2, L 7 4 1, C 5 2, H 9, L 7 4 2, L 7 4 1, L 5 2 1, L 6 1 1, L 11 4 1, L 1 6 1, H 8, H 9], L 6 4 2, L 6 4 1, L 7 4 1, N 6 [L 0 7 2, L 7 4 1, C 5 2, L 6 1 1, R 0 10 1, L 10 4 1, L 7 4 1, H 7, L 7 4 2, L 7 4 1, H 8, L 6 1 1, L 19 4 1, L 7 4 1, C 3 4, H 7], L 6 4 2, L 6 4 1, L 5 1 1, N 6 [L 0 7 2, L 7 4 1, L 5 2 1, L 6 1 1, H 9, L 4 3 1, L 7 4 1, H 7, L 7 4 2, L 7 4 1, L 5 2 1, L 6 1 1, H 9, L 7 4 1, L 3 4 1, H 7], C 3 5, L 1 5 1, L 8 4 1, N 6 [H 9, L 4 3 1, L 7 4 1, H 7, R 0 10 1, L 14 4 1, L 1 7 1, H 7, L 2 5 2, L 4 3 1, L 7 4 1, H 7, L 18 4 1, C 3 5, L 8 4 1, H 7]]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 2), none, some (tr4 1 0 1), none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := N 5 [L 0 6 2, N 9 [L 0 10 2, L 6 4 1, H 10, L 5 5 1, L 0 10 2, C 6 4, H 10, L 5 5 1, L 7 3 2, L 6 4 1, H 10, L 5 5 1, R 26 9 1, L 1 9 1, H 10, L 4 7 1], N 6 [L 0 7 2, H 10, L 6 1 1, L 5 2 1, L 0 7 2, H 10, H 13, C 5 2, H 9, H 10, L 6 1 1, L 5 2 1, H 12, L 1 6 1, H 11, H 12], L 5 1 1, N 8 [C 0 9, C 6 4, H 9, C 0 10, C 0 9, C 6 4, H 9, C 0 10, C 6 3, L 6 4 2, H 9, H 11, R 6 9 0, C 1 8, H 9, R 0 10 1], N 9 [L 0 10 2, L 6 4 1, H 10, L 5 5 2, C 0 13, C 6 4, H 10, C 12 5, L 7 3 2, L 6 4 1, H 10, L 4 7 1, R 8 9 1, L 1 9 1, H 10, R 12 5 0], N 6 [L 0 7 2, H 10, L 6 1 1, C 5 2, R 0 9 1, H 13, H 11, H 7, H 9, H 10, L 6 1 1, H 12, H 14, H 8, C 3 4, H 7], N 7 [C 0 8, C 7 4, H 8, C 8 1, C 0 8, C 7 4, H 8, C 8 1, C 7 3, L 7 4 1, H 8, C 6 2, R 7 9 0, C 1 7, H 8, R 8 1 0], N 8 [L 0 9 2, L 6 4 2, H 9, L 5 4 1, L 0 9 2, C 6 4, H 9, C 5 4, L 6 3 2, L 6 4 2, H 9, L 5 4 1, R 16 9 1, L 1 8 1, H 9, L 2 8 2], N 9 [L 0 10 2, L 6 4 1, H 10, L 5 5 1, L 0 13 2, C 6 4, H 10, L 5 5 1, L 7 3 2, L 6 4 1, H 10, L 5 5 1, R 20 9 1, L 1 9 1, H 10, L 4 7 1], N 6 [L 0 7 2, H 10, L 6 1 1, L 5 2 1, H 34, L 4 3 1, H 11, H 7, H 9, H 10, L 6 1 1, L 5 2 1, H 16, H 8, L 3 4 1, H 7], L 5 1 1, N 8 [H 10, L 15 4 1, H 14, L 9 7 2, R 0 9 1, C 6 4, H 9, H 18, C 2 7, C 4 5, H 14, H 17, R 6 9 0, L 1 13 1, H 9, H 18], L 1 5 1, N 6 [C 6 2, L 4 3 1, H 11, H 7, R 0 9 1, H 13, L 1 7 1, H 7, L 2 5 2, L 4 3 1, H 11, H 7, H 14, H 8, H 9, H 7], N 7 [H 9, C 8 4, C 3 5, R 10 1 0, R 0 8 1, C 7 4, H 8, R 8 1 0, L 10 3 1, L 8 4 1, L 3 5 1, L 8 3 1, R 7 9 0, L 7 19 2, H 8, R 8 1 0]]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 3), none, some (tr4 1 0 1), none, none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := N 6 [C 5 2, C 0 8, C 2 16, N 7 [C 0 8, R 0 11 1, H 9, H 8, C 0 8, R 0 11 0, H 9, H 8, R 0 10 0, C 2 16, H 9, H 8, R 0 8 0, C 1 7, C 6 2, H 8], R 0 7 0, R 0 10 0, R 6 1 0, N 7 [R 0 8 0, C 1 7, C 6 2, H 9, R 0 8 0, R 0 11 0, R 6 2 0, R 7 1 0, R 0 10 0, C 2 10, H 9, H 9, R 0 8 0, R 1 7 1, R 6 2 0, R 7 1 0], C 2 5, C 4 3, R 2 9 1, N 7 [C 2 11, R 0 13 1, H 9, H 8, C 5 3, C 0 9, R 4 7 0, H 9, R 4 5 0, R 2 9 1, H 9, H 8, R 5 3 0, R 0 9 0, C 3 5, H 9], R 0 7 0, R 1 6 1, R 6 1 0, N 7 [R 5 3 0, R 0 9 0, C 3 5, H 8, R 0 8 0, R 0 11 0, R 6 2 0, R 7 1 0, R 2 6 0, R 4 4 0, C 2 8, H 8, R 0 8 0, R 1 7 1, R 6 2 0, R 7 1 0]]
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 0), none, some (tr4 1 0 1), none, none⟩ 2 false c_4 = true := by decide

private def c_5 : BB4Cert := R 5 3 0
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 1), none, some (tr4 1 0 1), none, none⟩ 2 false c_5 = true := by decide

private def c_6 : BB4Cert := L 1 9 1
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 2), none, some (tr4 1 0 1), none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := N 5 [C 0 6, N 9 [C 1 15, C 1 9, H 10, C 5 6, R 0 10 1, R 6 4 1, H 10, R 9 1 0, R 7 3 0, L 1 9 1, H 10, L 5 6 1, R 1 15 2, R 1 9 2, H 10, R 9 1 0], N 6 [C 0 7, H 10, C 6 1, H 7, C 0 7, H 10, C 6 1, H 7, H 9, C 4 8, L 6 1 1, H 7, R 0 7 0, C 1 6, R 6 1 0, H 7], N 6 [C 0 7, C 1 10, H 7, C 6 1, C 0 7, R 6 4 0, H 7, C 6 1, R 6 3 1, C 4 8, H 7, L 6 1 1, R 0 7 0, C 1 6, H 7, R 6 1 0], C 0 6, N 9 [R 0 10 0, C 1 9, H 10, C 5 6, R 0 10 0, R 6 4 1, H 10, R 9 1 0, R 7 3 0, R 4 15 0, H 10, C 4 8, R 0 10 0, R 1 9 1, H 10, R 9 1 0], N 6 [C 0 7, H 10, C 6 1, H 7, C 0 7, H 10, C 6 1, H 7, H 9, R 4 5 0, L 6 1 1, H 7, R 0 7 0, C 1 6, R 6 1 0, H 7], N 6 [C 0 7, C 1 10, H 7, C 6 1, C 0 7, R 6 4 0, H 7, C 6 1, R 6 3 1, R 4 5 0, H 7, L 6 1 1, R 0 7 0, C 1 6, H 7, R 6 1 0], N 8 [R 0 9 0, C 1 8, H 9, C 5 5, R 0 9 0, R 6 4 0, H 9, R 8 1 0, R 6 3 0, R 4 11 0, H 9, R 10 15 1, R 0 9 0, R 1 8 1, H 9, R 8 1 0], L 1 9 1, N 6 [L 0 7 2, H 10, L 6 1 1, H 7, R 0 9 0, H 8, L 1 13 1, C 5 2, L 2 9 2, L 4 8 2, L 6 1 1, H 7, R 0 9 0, H 8, C 3 4, L 3 12 1], N 6 [L 0 7 2, L 1 10 1, H 7, L 6 1 1, H 8, R 7 4 0, L 1 13 1, C 5 2, L 2 9 2, L 4 8 2, H 7, L 6 1 1, H 8, R 1 8 1, C 3 4, L 5 3 1], R 0 6 0, C 1 5, N 6 [C 6 2, H 8, C 3 16, C 5 2, R 0 7 0, H 10, R 6 1 0, H 7, C 2 5, C 4 3, R 3 9 2, C 3 5, R 0 7 0, R 1 6 1, R 6 1 0, H 7], N 6 [H 8, C 1 12, C 3 18, C 5 2, R 0 7 0, R 6 4 0, H 7, R 6 1 0, C 2 5, C 4 3, R 10 5 0, R 5 3 0, R 0 7 0, R 1 6 1, H 7, R 6 1 0]]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 3), none, some (tr4 1 0 1), none, none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := L 2 5 2
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 0), none, some (tr4 1 0 1), none, none⟩ 2 false c_8 = true := by decide

private def c_9 : BB4Cert := L 4 4 1
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 1), none, some (tr4 1 0 1), none, none⟩ 2 false c_9 = true := by decide

private def c_10 : BB4Cert := N 5 [L 0 6 2, L 6 4 1, L 5 1 1, N 6 [L 0 7 2, L 7 4 1, L 5 2 1, L 6 1 1, L 7 4 2, L 7 4 1, C 5 2, H 8, L 7 4 2, L 7 4 1, L 5 2 1, L 6 1 1, L 3 6 1, L 1 6 1, H 8, H 8], C 2 4, C 4 2, L 6 4 1, N 6 [L 0 7 2, L 7 4 1, H 8, H 7, H 9, L 10 4 1, L 7 4 1, H 8, L 7 4 2, L 7 4 1, C 5 2, H 7, H 9, L 7 4 1, C 3 4, H 8], L 6 4 2, L 6 4 1, L 5 1 1, N 6 [L 0 7 2, L 7 4 1, L 5 2 1, L 6 1 1, L 2 5 2, L 4 3 1, L 7 4 1, H 7, L 7 4 2, L 7 4 1, L 5 2 1, L 6 1 1, L 9 4 1, L 7 4 1, L 3 4 1, H 7], L 8 4 1, L 6 4 1, L 3 3 1, N 6 [H 12, L 4 3 1, L 7 4 1, H 8, H 9, L 14 4 1, L 1 7 1, H 8, L 2 5 2, L 4 3 1, L 7 4 1, H 8, H 9, L 3 5 1, L 8 4 1, H 8]]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 2), none, some (tr4 1 0 1), none, none⟩ 2 false c_10 = true := by decide

private def c_11 : BB4Cert := N 5 [L 0 6 2, N 9 [L 0 10 2, L 6 4 1, H 10, L 5 5 1, H 11, L 4 6 1, L 6 5 1, C 5 6, L 7 3 2, L 6 4 1, H 10, L 5 5 1, H 11, C 8 2, L 3 7 1, C 8 4], N 6 [L 0 7 2, H 10, L 6 1 1, L 5 2 1, H 9, H 10, H 12, C 5 2, H 9, H 10, L 6 1 1, L 5 2 1, H 9, L 1 6 1, H 10, H 12], L 5 1 1, C 2 4, C 4 2, N 10 [L 0 11 2, L 7 4 1, H 11, H 12, L 2 9 2, L 4 7 1, L 6 5 1, H 15, L 8 3 2, L 7 4 1, H 11, L 5 6 2, C 9 4, C 9 2, L 3 8 1, H 15], N 6 [L 0 7 2, L 6 4 1, H 7, C 10 1, H 8, C 6 7, L 6 5 2, C 8 1, L 6 3 1, L 6 4 1, H 7, C 5 2, H 8, C 6 2, C 3 4, R 8 1 0], N 8 [L 0 9 2, L 6 4 2, H 9, L 5 4 1, L 2 7 2, L 4 5 1, L 6 5 2, C 10 5, L 6 3 2, L 6 4 2, H 9, L 5 4 1, C 7 4, C 7 2, L 3 6 1, R 9 7 0], N 9 [L 0 10 2, L 6 4 1, H 10, L 5 5 1, L 2 8 2, L 4 6 1, L 6 5 1, C 11 7, L 7 3 2, L 6 4 1, H 10, L 5 5 1, C 8 4, C 8 2, L 3 7 1, R 11 5 0], N 6 [L 0 7 2, H 10, L 6 1 1, L 5 2 1, L 2 5 2, L 4 3 1, H 11, H 7, H 9, H 10, L 6 1 1, L 5 2 1, H 10, H 8, L 3 4 1, H 7], L 5 1 1, N 9 [L 0 10 2, L 8 4 1, H 10, L 6 12 2, C 2 8, C 4 6, L 8 5 1, C 6 9, L 8 3 1, L 8 4 1, H 10, L 5 5 3, C 6 4, C 8 2, L 3 7 1, R 6 9 1], N 7 [L 0 8 2, L 6 4 1, H 8, L 1 8 1, C 2 6, C 4 4, L 6 5 1, C 1 10, L 6 3 1, L 6 4 1, H 8, L 5 3 2, C 6 4, C 6 2, L 3 5 1, R 6 8 1], L 3 3 1, N 6 [H 8, L 4 3 1, H 12, R 15 1 0, H 8, R 6 7 0, L 1 7 1, R 8 1 0, L 2 5 2, L 4 3 1, H 12, L 5 3 2, H 8, C 6 2, L 3 7 1, R 8 1 0]]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 1), none, none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := N 6 [C 5 2, R 0 8 0, C 3 4, N 7 [C 0 11, R 0 9 0, C 3 12, H 9, R 0 8 0, R 0 11 0, H 9, H 8, C 2 6, C 4 4, C 11 8, H 9, R 0 8 0, R 1 7 1, C 6 2, H 8], R 0 7 0, R 0 10 0, R 6 1 0, N 7 [R 0 8 0, R 1 7 1, C 6 2, H 9, R 0 8 0, R 0 11 0, R 6 2 0, R 7 1 0, R 0 10 0, R 2 10 0, H 9, H 9, R 0 8 0, R 1 7 1, R 6 2 0, R 7 1 0], R 2 5 0, R 4 3 0, R 2 7 0, N 7 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, R 0 11 0, L 3 12 2, H 9, R 5 3 0, R 0 9 0, R 2 11 0, H 9, R 2 9 0, R 2 7 0, R 11 11 0, H 9, R 5 3 0, R 0 9 0, R 3 5 1, H 9], R 0 7 0, R 1 6 1, R 6 1 0, N 7 [R 5 3 0, R 0 9 0, R 3 5 1, H 8, R 0 8 0, R 0 11 0, R 6 2 0, R 7 1 0, R 2 6 0, R 4 4 0, R 2 8 0, H 8, R 0 8 0, R 1 7 1, R 6 2 0, R 7 1 0]]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 0), none, some (tr4 1 0 1), none, none⟩ 2 false c_12 = true := by decide

private def c_13 : BB4Cert := R 1 5 1
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 1), none, some (tr4 1 0 1), none, none⟩ 2 false c_13 = true := by decide

private def c_14 : BB4Cert := C 3 2
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 2), none, some (tr4 1 0 1), none, none⟩ 2 false c_14 = true := by decide

private def c_15 : BB4Cert := N 5 [N 7 [C 6 2, H 9, C 3 12, C 0 9, R 0 8 0, H 11, R 7 1 0, H 8, C 2 6, C 4 4, L 3 12 1, L 0 9 2, R 0 8 0, R 1 7 1, R 7 1 0, H 8], N 7 [H 9, C 6 2, C 3 12, C 5 8, R 0 8 0, R 6 4 0, H 8, R 7 1 0, C 2 6, C 4 4, L 3 12 1, L 5 8 1, R 0 8 0, R 1 7 1, H 8, R 7 1 0], C 3 8, N 7 [C 0 8, C 10 2, H 8, C 7 1, C 0 8, R 7 4 0, H 8, C 7 1, C 5 10, C 5 7, H 8, L 7 1 1, C 5 9, C 1 7, H 8, R 7 1 0], R 0 6 0, N 9 [H 11, C 8 2, R 3 7 1, R 5 5 0, R 0 10 0, R 6 4 1, H 10, R 9 1 0, R 2 8 0, R 4 6 0, R 4 17 0, R 8 3 0, R 0 10 0, R 1 9 1, H 10, R 9 1 0], N 6 [R 0 7 0, C 1 6, C 3 12, H 7, R 0 7 0, H 10, R 6 1 0, H 7, H 9, C 7 6, C 11 6, H 7, R 0 7 0, R 1 6 1, R 6 1 0, H 7], N 6 [R 0 7 0, C 1 6, H 7, C 9 1, R 0 7 0, R 6 4 0, H 7, R 6 1 0, R 2 8 0, R 4 12 0, H 7, L 11 1 1, R 0 7 0, R 1 6 1, H 7, R 6 1 0], C 2 4, C 4 2, L 3 8 1, N 7 [L 0 8 2, C 10 2, H 8, L 7 1 1, C 2 6, C 4 4, L 5 8 1, C 6 2, L 5 6 1, L 5 7 1, H 8, L 7 1 1, L 5 7 1, L 5 5 1, L 3 5 1, L 5 3 1], R 0 6 0, R 1 5 1, N 6 [C 6 2, H 8, C 3 4, C 5 2, R 0 7 0, H 10, R 6 1 0, H 7, R 2 5 0, R 4 3 0, R 3 7 1, R 3 5 1, R 0 7 0, R 1 6 1, R 6 1 0, H 7], N 6 [H 8, C 6 2, C 3 4, C 5 2, R 0 7 0, R 6 4 0, H 7, R 6 1 0, R 2 5 0, R 4 3 0, R 5 5 1, R 5 3 0, R 0 7 0, R 1 6 1, H 7, R 6 1 0]]
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 1), none, none⟩ 3 false c_15 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, none, some (tr4 1 0 1), none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_6_11_9
