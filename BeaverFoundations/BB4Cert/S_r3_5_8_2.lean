import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_5_8_2

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := N 6 [C 0 7, C 0 12, C 0 11, N 7 [C 0 8, C 0 13, C 0 12, C 7 1, C 0 8, C 0 13, C 0 12, C 7 1, C 0 11, C 0 10, L 0 12 3, L 7 1 1, H 15, C 1 7, L 6 3 1, R 7 1 0], C 0 7, C 0 12, C 0 11, N 7 [C 0 8, C 0 13, C 0 12, C 7 1, C 0 8, C 0 13, C 0 12, C 7 1, C 0 11, C 0 10, L 0 12 3, L 7 1 1, R 0 8 0, C 1 7, H 10, R 7 1 0], C 0 10, C 0 9, L 0 11 3, N 7 [H 18, L 0 13 3, L 0 12 3, L 7 1 1, C 6 2, C 0 13, C 0 9, H 8, L 0 11 3, H 20, L 0 12 3, L 7 1 1, H 9, C 0 10, C 5 3, H 8], R 0 7 0, C 1 6, C 5 4, N 7 [C 6 2, C 0 13, C 0 9, H 8, R 0 8 0, R 0 13 0, C 2 6, R 7 1 0, H 9, L 0 13 3, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (0, 3, 2), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 1), (2, 3, 3), (3, 1, 0), (3, 1, 2), (3, 3, 0), (3, 3, 2)]⟩, H 8, R 0 8 0, R 1 7 1, H 10, R 7 1 0]]
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 0 0), none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := C 7 5
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 0 1), none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := C 6 4
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 0 2), none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := N 6 [C 0 7, N 12 [C 0 13, C 7 6, C 8 5, C 12 1, C 0 13, C 7 6, C 8 5, C 12 1, C 9 4, C 11 3, L 8 5 1, L 12 1 1, C 8 13, C 1 12, H 14, R 12 1 0], N 11 [C 0 12, C 7 6, C 7 5, C 11 1, C 0 12, C 7 6, C 7 5, C 11 1, C 8 4, C 10 3, L 7 5 1, L 11 1 1, C 10 9, C 1 11, H 13, R 11 1 0], N 7 [C 0 8, C 7 6, C 7 5, C 7 1, C 0 8, C 7 6, C 7 5, C 7 1, C 7 4, C 7 3, L 7 5 1, L 7 1 1, C 6 9, C 1 7, H 9, R 7 1 0], C 0 7, N 12 [C 0 13, C 7 6, C 8 5, C 12 1, C 0 13, C 7 6, C 8 5, C 12 1, C 9 4, C 11 3, L 8 5 1, L 12 1 1, R 0 13 0, C 1 12, H 14, R 12 1 0], N 11 [C 0 12, C 7 6, C 7 5, C 11 1, C 0 12, C 7 6, C 7 5, C 11 1, C 8 4, C 10 3, L 7 5 1, L 11 1 1, C 2 17, C 1 11, H 13, R 11 1 0], N 7 [C 0 8, C 7 6, C 7 5, C 7 1, C 0 8, C 7 6, C 7 5, C 7 1, C 7 4, C 7 3, L 7 5 1, L 7 1 1, R 0 8 0, C 1 7, H 9, R 7 1 0], N 10 [C 0 11, C 7 6, C 7 5, C 10 1, C 0 11, C 7 6, C 7 5, C 10 1, C 7 4, C 9 3, L 7 5 2, L 10 1 1, H 18, C 1 10, H 12, R 10 1 0], N 9 [C 0 10, C 8 6, C 8 5, C 9 1, C 0 10, C 8 6, C 8 5, C 9 1, C 8 4, C 7 3, L 8 5 1, L 9 1 1, L 8 13 3, C 1 9, H 11, R 9 1 0], N 11 [L 0 12 3, L 7 6 1, L 7 5 1, L 11 1 1, H 24, C 7 6, L 7 5 1, C 6 8, L 8 4 2, L 10 3 1, L 7 5 1, L 11 1 1, L 3 24 2, L 1 11 2, H 13, L 5 16 1], N 7 [H 12, L 7 6 1, L 7 5 1, L 7 1 1, H 8, C 9 6, C 8 5, C 6 2, L 7 4 1, L 7 3 1, L 7 5 1, L 7 1 1, H 8, C 1 10, C 5 3, L 6 3 1], R 0 7 0, C 1 6, N 8 [H 12, H 14, H 13, H 9, C 0 10, H 14, H 10, C 6 3, H 12, H 11, H 13, H 9, R 0 10 0, H 11, C 5 4, R 6 3 0], N 7 [H 8, C 9 6, C 8 5, C 6 2, R 0 8 0, C 7 6, C 2 6, R 7 1 0, H 8, L 12 3 1, L 8 5 1, R 6 3 0, R 0 8 0, R 1 7 1, H 9, R 7 1 0]]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 0 3), none, none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 6 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 1 0), none, none⟩ 2 false c_4 = true := by decide

private def c_5 : BB4Cert := R 1 5 0
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 1 1), none, none⟩ 2 false c_5 = true := by decide

private def c_6 : BB4Cert := C 2 4
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 1 2), none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := N 6 [R 0 7 0, C 1 6, N 8 [C 2 11, L 10 5 1, L 9 5 1, L 9 5 1, C 0 10, C 10 5, C 9 5, H 9, L 9 5 2, H 11, L 9 5 1, L 9 5 1, R 0 10 0, C 9 5, C 5 4, H 9], N 8 [C 0 9, C 14 1, C 13 1, C 9 1, C 0 9, C 14 1, C 13 1, C 9 1, C 12 1, C 11 1, L 13 1 1, L 9 1 1, R 0 9 0, C 1 8, H 10, C 7 2], R 0 7 0, R 1 6 0, R 2 5 1, R 6 1 0, C 3 4, R 5 3 0, N 8 [H 12, L 10 5 1, L 9 5 1, L 9 5 1, C 0 11, L 10 5 1, H 10, H 9, L 9 5 2, H 11, L 9 5 1, L 9 5 1, R 0 11 0, L 9 5 1, H 10, H 9], N 8 [R 0 13 1, L 14 1 1, L 13 1 1, L 9 1 1, H 9, L 14 1 1, L 15 1 1, L 11 1 1, L 12 1 1, L 17 1 1, L 13 1 1, L 9 1 1, H 9, L 11 1 1, H 12, R 9 3 0], R 0 7 0, R 1 6 0, N 8 [R 5 6 0, R 5 10 0, L 9 7 1, H 12, R 0 10 0, C 2 8, R 5 4 0, H 9, R 5 8 0, H 11, H 17, H 11, R 0 10 0, R 4 5 1, R 5 4 0, H 9], R 6 1 0]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 1 3), none, none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 6 [C 3 7, L 9 3 2, L 8 3 2, N 7 [L 0 8 3, L 10 3 2, L 9 3 2, L 7 1 1, C 8 3, C 9 3, L 9 3 2, H 9, L 8 3 2, L 9 3 1, L 9 3 2, L 7 1 1, C 3 5, C 3 7, L 6 3 1, H 9], C 0 8, C 9 3, C 7 3, N 7 [C 0 8, C 10 3, C 9 3, H 8, C 0 8, C 10 3, C 9 3, H 8, C 8 3, C 9 3, L 9 3 2, H 8, R 0 8 0, C 1 7, C 6 3, H 8], L 7 3 2, L 8 3 1, L 8 3 2, N 7 [L 3 8 2, L 10 3 2, L 9 3 2, L 7 1 1, C 6 2, L 10 3 2, L 8 3 1, H 8, L 8 3 2, L 9 3 1, L 9 3 2, L 7 1 1, H 9, L 8 3 1, L 5 3 1, H 8], R 0 8 0, C 7 3, C 5 2, N 7 [H 9, C 10 3, C 8 3, H 9, R 0 8 0, C 3 10, C 2 6, H 8, C 6 2, L 10 3 2, L 8 3 1, H 9, R 0 8 0, R 1 7 1, R 6 3 0, H 8]]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_8 = true := by decide

private def c_9 : BB4Cert := C 10 2
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 1), none, none⟩ 2 false c_9 = true := by decide

private def c_10 : BB4Cert := L 6 4 1
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 2), none, none⟩ 2 false c_10 = true := by decide

private def c_11 : BB4Cert := N 6 [N 10 [H 11, L 12 6 1, L 11 5 1, L 0 12 3, H 11, H 13, C 9 2, H 19, H 11, L 15 3 1, L 11 5 1, L 6 5 2, H 11, C 4 7, H 13, H 12], N 12 [H 17, L 7 6 2, L 8 5 1, L 12 1 1, H 13, L 8 6 1, C 11 2, L 6 7 1, L 9 4 2, L 11 3 1, L 8 5 1, L 12 1 1, H 13, L 10 3 1, L 5 8 1, L 8 7 1], N 11 [H 16, L 7 6 1, L 7 5 1, L 11 1 1, H 12, L 7 6 1, C 10 2, L 6 6 1, L 8 4 2, L 10 3 1, L 7 5 1, L 11 1 1, H 12, L 9 3 1, L 5 7 1, L 10 3 1], N 7 [L 0 8 3, L 7 6 1, L 7 5 1, L 7 1 1, H 12, C 9 6, C 11 2, C 10 1, L 7 4 1, L 7 3 1, L 7 5 1, L 7 1 1, C 3 5, C 4 7, H 9, R 12 1 0], N 7 [C 0 8, H 13, H 12, H 8, C 0 8, H 13, H 12, H 8, H 11, H 10, H 12, H 8, R 0 8 0, C 1 7, C 5 5, H 8], N 12 [H 17, L 8 6 1, L 8 5 1, L 12 1 1, H 13, C 7 6, C 11 2, C 8 7, L 9 4 2, L 11 3 1, L 8 5 1, L 12 1 1, H 13, C 10 3, C 5 8, R 8 7 2], N 8 [H 13, L 7 6 1, L 7 5 1, L 8 1 1, H 9, C 7 6, C 7 2, C 7 6, L 7 4 1, L 7 3 1, L 7 5 1, L 8 1 1, H 9, C 7 3, C 5 4, C 2 8], N 8 [C 0 9, L 8 6 1, L 8 5 1, C 8 1, C 0 9, C 10 6, C 12 2, C 8 1, L 8 4 1, L 8 3 1, L 8 5 1, L 8 1 1, R 0 9 0, C 1 8, H 10, R 8 1 0], N 10 [H 15, L 7 6 2, L 7 5 2, L 10 1 1, H 11, L 7 6 2, C 9 2, L 6 5 1, L 7 4 2, L 9 3 1, L 7 5 2, L 10 1 1, H 11, L 8 3 1, L 5 6 1, H 12], N 9 [H 14, L 8 6 1, L 8 5 1, L 9 1 1, H 10, L 8 6 1, C 8 2, C 6 4, L 8 4 1, L 7 3 2, L 8 5 1, L 9 1 1, H 10, L 8 3 1, L 5 5 1, L 8 7 1], N 11 [H 16, L 7 6 1, L 7 5 1, L 11 1 1, H 12, L 7 6 1, C 10 2, L 6 6 1, L 8 4 2, L 10 3 1, L 7 5 1, L 11 1 1, H 12, L 9 3 1, L 5 7 1, L 10 3 1], N 7 [H 12, L 7 6 1, L 7 5 1, L 7 1 1, H 8, L 7 6 2, C 7 2, C 6 2, L 7 4 1, L 7 3 1, L 7 5 1, L 7 1 1, H 8, L 7 3 2, L 5 3 1, L 6 3 1], N 7 [C 0 9, H 13, H 9, R 0 9 0, R 0 8 0, H 13, C 2 6, H 8, H 12, H 13, H 9, C 6 2, R 0 8 0, R 1 7 1, R 5 5 1, H 8], N 9 [H 14, L 7 6 1, L 7 5 1, L 9 1 1, H 10, C 7 6, C 8 2, C 1 10, L 7 4 1, L 8 3 1, L 7 5 1, L 9 1 1, H 10, C 7 3, C 5 5, C 4 13], C 5 2, N 8 [H 9, L 9 6 1, C 5 4, C 7 2, R 0 9 0, H 17, R 2 7 2, R 8 1 0, H 9, L 10 3 1, R 6 5 0, R 6 3 0, R 0 9 0, R 1 8 1, H 10, R 8 1 0]]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 3), none, none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := R 0 6 0
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 1 0), none, none⟩ 2 false c_12 = true := by decide

private def c_13 : BB4Cert := R 1 5 0
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 1 1), none, none⟩ 2 false c_13 = true := by decide

private def c_14 : BB4Cert := N 7 [L 0 9 3, L 9 7 1, L 8 6 2, N 8 [L 0 9 3, H 16, H 15, H 9, H 14, H 13, H 15, H 9, H 14, H 13, H 15, H 9, C 3 6, H 13, H 11, H 9], R 0 9 0, C 9 7, R 5 3 0, N 8 [R 0 9 0, C 1 8, C 9 7, H 9, R 0 9 0, R 1 8 0, R 2 7 1, H 9, C 3 6, R 5 5 0, L 9 7 1, H 9, R 0 9 0, R 1 8 0, R 6 3 1, H 9], L 8 5 1, L 5 12 2, R 5 5 1, N 8 [R 5 7 2, H 16, H 15, H 9, H 10, H 16, C 5 5, H 11, H 14, H 23, H 15, H 9, C 7 2, H 13, R 5 5 1, H 11], R 0 9 0, C 4 4, R 5 3 0, N 8 [H 10, C 9 8, C 5 4, H 11, R 0 9 0, R 1 8 0, R 2 7 1, H 9, C 7 2, L 9 8 1, R 5 5 0, H 11, R 0 9 0, R 1 8 0, R 6 3 1, H 9]]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_14 = true := by decide

private def c_15 : BB4Cert := N 6 [N 7 [C 0 9, C 9 7, C 8 6, H 8, R 0 8 0, R 1 7 0, C 2 6, R 0 9 0, L 8 5 1, C 12 4, H 9, H 8, R 0 8 0, R 1 7 0, R 5 5 0, C 6 2], C 7 6, C 5 2, N 7 [H 8, C 9 7, C 8 6, C 9 1, R 0 8 0, R 1 7 0, C 2 6, C 11 1, H 8, C 12 4, C 7 2, L 9 1 1, R 0 8 0, R 1 7 0, H 9, C 6 2], R 0 7 0, R 1 6 0, R 2 5 1, R 6 1 0, N 7 [L 0 9 3, L 9 7 1, L 8 6 2, H 8, R 0 9 0, C 10 7, R 5 3 0, H 8, L 8 5 1, H 17, H 9, H 8, R 0 9 0, C 4 4, R 5 3 0, H 8], L 7 6 1, N 8 [H 9, C 9 8, C 5 4, L 9 9 1, R 0 9 0, R 1 8 0, R 2 7 1, H 11, H 9, L 9 8 1, C 7 2, L 9 9 1, R 0 9 0, R 1 8 0, H 10, R 6 3 1], N 7 [H 8, L 9 7 1, L 8 6 2, L 9 1 1, H 8, H 10, R 5 3 0, L 16 1 1, H 8, L 7 10 1, C 7 2, L 9 1 1, H 8, C 4 4, R 5 3 0, R 6 3 1], R 0 7 0, R 1 6 0, N 8 [L 0 11 4, L 9 8 2, R 5 6 0, H 9, R 0 10 0, C 10 11, R 5 4 0, H 9, H 16, H 13, H 10, H 9, R 0 10 0, R 4 5 1, R 5 4 0, H 9], R 6 1 0]
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 1 3), none, none⟩ 3 false c_15 = true := by decide

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0), none, none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_5_8_2
