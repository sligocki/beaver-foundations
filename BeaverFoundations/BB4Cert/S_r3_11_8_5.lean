import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_11_8_5

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := R 0 5 0
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := C 1 4
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 0 0 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := N 11 [C 0 12, C 5 8, C 8 4, N 12 [C 0 13, C 5 9, C 8 5, C 12 1, C 0 13, C 5 9, C 8 5, C 12 1, C 9 4, H 15, L 8 5 1, L 12 1 1, C 2 16, C 1 12, C 5 8, R 12 1 0], C 0 12, C 5 8, C 8 4, N 12 [C 0 13, C 5 9, C 8 5, C 12 1, C 0 13, C 5 9, C 8 5, C 12 1, C 9 4, R 11 3 0, L 8 5 1, L 12 1 1, C 2 16, C 1 12, C 5 8, R 12 1 0], C 9 3, L 7 7 1, L 8 4 1, N 12 [H 16, L 5 9 1, L 8 5 1, L 12 1 1, C 5 10, C 7 6, C 11 2, H 13, L 9 4 2, H 15, L 8 5 1, L 12 1 1, H 22, C 10 3, H 14, H 13], C 2 15, C 1 11, C 5 7, N 12 [C 5 10, C 7 6, C 11 2, H 13, R 0 13 1, R 5 9 2, R 8 5 1, R 12 1 0, C 6 7, L 7 6 1, H 14, H 13, C 2 19, C 2 15, C 2 11, R 12 1 0]]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := N 5 [C 0 12, C 6 5, N 6 [C 0 7, H 15, H 10, H 11, C 0 7, H 15, H 10, H 11, H 9, H 14, H 10, H 11, R 0 7 0, C 1 6, H 14, C 5 2], N 6 [C 0 7, C 11 1, C 6 4, C 7 1, C 0 7, C 11 1, C 6 4, C 7 1, C 6 3, H 8, L 6 4 1, L 7 1 1, R 0 7 0, C 1 6, C 10 1, C 5 2], R 0 6 0, R 1 5 0, N 9 [C 0 20, C 10 9, H 10, C 10 5, R 0 10 0, R 1 9 0, C 6 4, R 5 5 0, C 14 3, H 17, H 10, H 12, R 0 10 0, R 1 9 0, C 2 8, R 5 5 0], R 5 1 0, N 11 [C 0 12, C 6 8, C 9 4, C 8 4, C 0 12, C 6 8, C 9 4, C 8 4, C 9 3, H 13, L 9 4 2, L 8 4 1, C 3 15, C 1 11, C 6 7, C 5 7], N 9 [C 6 8, L 6 4 1, H 14, H 10, H 12, R 10 7 0, H 13, H 13, L 6 5 1, L 6 4 1, H 14, H 10, H 12, H 18, L 2 8 1, H 12], N 6 [H 23, H 15, H 10, H 11, H 16, H 12, H 11, H 7, H 9, H 14, H 10, H 11, H 20, H 8, C 2 6, H 7], N 6 [H 9, L 11 1 1, L 6 4 1, L 7 1 1, L 12 1 1, L 8 1 1, H 7, L 8 1 1, L 6 3 1, H 8, L 6 4 1, L 7 1 1, C 3 12, C 1 8, H 7, R 5 3 1], R 0 6 0, R 1 5 0, C 2 4, R 5 1 0]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 5 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_4 = true := by decide

private def c_5 : BB4Cert := R 1 4 0
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_5 = true := by decide

private def c_6 : BB4Cert := R 4 3 0
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := N 5 [R 0 6 0, R 1 5 0, C 2 8, N 8 [C 0 9, C 13 1, C 6 6, C 9 1, C 0 9, C 13 1, C 6 6, C 9 1, C 6 5, H 10, C 8 8, L 9 1 1, R 0 9 0, C 1 8, C 12 1, C 7 2], R 0 6 0, R 1 5 0, R 4 4 0, R 5 1 0, R 4 3 0, N 7 [R 1 8 0, C 4 4, C 14 8, H 8, R 0 8 0, R 1 7 0, R 4 6 0, R 5 3 1, R 3 5 0, H 9, H 12, H 8, R 0 8 0, R 1 7 0, R 2 6 1, H 10], N 9 [R 0 10 0, R 1 9 0, C 2 8, H 11, R 0 10 0, R 1 9 0, R 8 8 0, R 5 5 2, R 8 7 0, H 11, C 6 8, H 11, R 0 10 0, R 1 9 0, R 2 8 1, H 11], N 8 [H 11, L 28 1 1, L 6 6 1, L 9 1 1, C 0 12, L 12 1 1, H 9, L 12 1 1, R 13 11 0, H 10, C 8 8, L 9 1 1, R 0 12 0, R 1 16 1, H 9, R 10 3 0], R 0 6 0, R 1 5 0, R 2 4 1, R 5 1 0]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := C 3 4
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_8 = true := by decide

private def c_9 : BB4Cert := N 6 [R 1 7 0, L 8 3 1, L 7 7 1, N 7 [C 0 16, C 8 7, H 9, H 9, R 0 8 0, R 1 7 0, L 11 7 1, H 8, L 9 6 1, L 9 3 2, H 9, H 9, R 0 8 0, R 1 7 0, C 2 6, H 8], R 0 7 0, R 1 6 0, R 16 7 0, N 7 [R 0 8 0, R 1 7 0, C 2 6, H 9, R 0 8 0, R 1 7 0, H 14, R 7 1 0, H 15, R 5 3 0, H 13, H 9, R 0 8 0, R 1 7 0, R 2 6 1, R 7 1 0], C 3 4, L 8 3 1, L 7 7 1, N 7 [C 5 8, L 8 7 1, H 9, H 9, R 1 8 0, C 4 4, H 9, H 9, L 9 6 1, L 9 3 2, H 9, H 9, R 1 8 0, L 9 5 1, C 6 2, H 9], R 0 7 0, R 1 6 0, R 2 5 1, N 7 [R 1 8 0, H 13, C 6 2, H 8, R 0 8 0, R 1 7 0, H 17, R 7 1 0, R 3 5 0, H 13, H 9, H 8, R 0 8 0, R 1 7 0, R 2 6 1, R 7 1 0]]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_9 = true := by decide

private def c_10 : BB4Cert := R 16 15 0
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 0 0), none, none⟩ 2 false c_10 = true := by decide

private def c_11 : BB4Cert := L 5 8 1
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 0 1), none, none⟩ 2 false c_11 = true := by decide

private def c_12 : BB4Cert := L 8 4 1
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 0 2), none, none⟩ 2 false c_12 = true := by decide

private def c_13 : BB4Cert := N 12 [L 0 13 3, L 5 9 1, L 8 5 1, L 12 1 1, C 9 4, H 15, L 8 5 1, H 14, L 9 4 2, H 15, L 8 5 1, L 12 1 1, H 16, H 15, L 5 8 1, H 14]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 0 3), none, none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := C 6 6
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 0), none, none⟩ 2 false c_14 = true := by decide

private def c_15 : BB4Cert := L 7 5 1
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 1), none, none⟩ 2 false c_15 = true := by decide

private def c_16 : BB4Cert := C 13 5
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 2), none, none⟩ 2 false c_16 = true := by decide

private def c_17 : BB4Cert := N 12 [F ⟨[(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (7, 8)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (7, 4), (8, 9), (4, 4), (4, 4), (10, 11), (7, 4), (12, 9), (4, 4)], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 0, 8), (0, 0, 11), (0, 0, 12), (0, 1, 3), (0, 1, 9), (0, 3, 0), (0, 3, 6), (0, 3, 7), (0, 3, 11), (0, 6, 3), (0, 6, 9), (0, 8, 0), (0, 8, 6), (0, 8, 7), (0, 8, 11), (0, 10, 3), (0, 10, 9), (1, 0, 3), (1, 0, 9), (1, 1, 0), (1, 1, 5), (1, 1, 6), (1, 1, 10), (1, 1, 11), (1, 2, 1), (1, 2, 6), (1, 2, 11), (1, 5, 3), (1, 5, 9), (1, 6, 0), (1, 6, 5), (1, 6, 10), (1, 7, 1), (1, 7, 6), (1, 7, 11), (1, 9, 3), (1, 9, 9), (1, 10, 0), (1, 10, 5), (1, 10, 10), (2, 0, 5), (2, 0, 9), (2, 0, 10), (2, 1, 2), (2, 1, 8), (2, 1, 12), (2, 3, 0), (2, 3, 3), (2, 3, 5), (2, 3, 9), (2, 3, 10), (2, 6, 2), (2, 6, 8), (2, 6, 12), (2, 8, 0), (2, 8, 3), (2, 8, 5), (2, 8, 9), (2, 8, 10), (2, 10, 2), (2, 10, 8), (2, 10, 12), (3, 0, 6), (3, 0, 11), (3, 5, 1), (3, 5, 6), (3, 5, 11), (3, 9, 1), (3, 9, 6), (3, 9, 11)]⟩, L 5 9 1, L 8 5 1, H 13, C 13 10, C 7 6, C 13 5, H 15, C 9 4, H 21, L 8 5 1, H 13, C 3 10, C 1 18, H 24, H 15]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), none, none⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := L 9 3 2
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_18 = true := by decide

private def c_19 : BB4Cert := L 7 7 1
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 0 1), none, none⟩ 2 false c_19 = true := by decide

private def c_20 : BB4Cert := L 8 4 1
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 0 2), none, none⟩ 2 false c_20 = true := by decide

private def c_21 : BB4Cert := N 12 [H 16, L 5 9 1, L 8 5 1, L 12 1 1, L 6 7 2, L 7 6 1, C 11 2, H 13, L 9 4 2, H 15, L 8 5 1, L 12 1 1, L 3 10 2, L 10 3 1, H 14, H 13]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 0 3), none, none⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := L 3 9 2
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 0), none, none⟩ 2 false c_22 = true := by decide

private def c_23 : BB4Cert := C 10 2
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), none, none⟩ 2 false c_23 = true := by decide

private def c_24 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_24 = true := by decide

private def c_25 : BB4Cert := N 12 [H 30, L 7 6 1, H 14, H 14, R 13 10 1, L 4 9 1, R 13 5 0, H 15, L 6 7 2, L 7 6 1, C 11 2, H 14, L 2 13 1, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 3), (0, 1, 7), (0, 3, 3), (0, 3, 7), (0, 7, 3), (0, 7, 7), (1, 0, 3), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 6, 1), (1, 6, 3), (1, 6, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 6), (2, 0, 7), (2, 1, 2), (2, 1, 3), (2, 1, 6), (2, 1, 7), (2, 3, 0), (2, 3, 2), (2, 3, 3), (2, 3, 6), (2, 3, 7), (2, 7, 0), (2, 7, 2), (2, 7, 3), (2, 7, 6), (2, 7, 7), (3, 1, 3), (3, 1, 7), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, F ⟨[(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (7, 8)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (11, 12), (4, 4), (9, 10)], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 0, 10), (0, 0, 11), (0, 1, 3), (0, 1, 8), (0, 1, 12), (0, 3, 6), (0, 3, 10), (0, 6, 3), (0, 6, 8), (0, 6, 12), (0, 8, 6), (0, 8, 10), (0, 10, 3), (0, 10, 8), (0, 10, 12), (1, 0, 3), (1, 0, 8), (1, 0, 12), (1, 1, 0), (1, 1, 6), (1, 1, 10), (1, 2, 1), (1, 2, 6), (1, 2, 10), (1, 5, 3), (1, 5, 8), (1, 5, 12), (1, 7, 1), (1, 7, 6), (1, 7, 10), (1, 9, 3), (1, 9, 8), (1, 9, 12), (2, 0, 5), (2, 0, 8), (2, 0, 9), (2, 0, 12), (2, 1, 2), (2, 1, 7), (2, 1, 11), (2, 3, 0), (2, 3, 3), (2, 3, 5), (2, 3, 8), (2, 3, 9), (2, 3, 12), (2, 6, 2), (2, 6, 7), (2, 6, 11), (2, 8, 0), (2, 8, 3), (2, 8, 5), (2, 8, 8), (2, 8, 9), (2, 8, 12), (2, 10, 2), (2, 10, 7), (2, 10, 11), (3, 1, 6), (3, 1, 10), (3, 6, 1), (3, 6, 6), (3, 6, 10), (3, 10, 1), (3, 10, 6), (3, 10, 10)]⟩, H 15]
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 3), none, none⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := N 11 [c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25]
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_26 = true := by
  unfold c_26
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_nil)))))))))))))))))

private def c_27 : BB4Cert := N 5 [N 8 [R 7 9 0, H 15, H 13, H 9, R 0 9 0, R 7 8 0, H 12, R 0 10 0, C 3 12, H 15, H 13, H 9, R 0 9 0, R 1 8 1, C 2 7, R 7 10 0], L 6 5 1, N 6 [L 0 7 3, H 15, H 10, H 11, H 9, H 21, H 10, H 11, H 9, H 14, H 10, H 11, H 9, R 1 8 1, H 14, C 5 2], N 6 [L 0 7 3, L 11 1 1, L 6 4 1, L 7 1 1, L 15 1 1, H 8, H 11, L 7 1 1, L 6 3 1, H 8, L 6 4 1, L 7 1 1, H 20, H 8, L 10 1 1, C 5 2], R 1 6 0, C 4 2, N 6 [R 0 7 0, C 1 6, H 15, H 11, R 0 7 0, R 1 6 0, H 10, H 11, H 9, H 10, H 15, C 5 2, R 0 7 0, R 1 6 0, R 2 5 1, H 11], N 6 [R 0 7 0, C 1 6, L 11 4 1, R 7 1 0, R 0 7 0, R 1 6 0, H 11, R 7 1 0, L 13 3 1, H 8, L 11 4 1, C 5 2, R 0 7 0, R 1 6 0, R 2 5 1, R 7 1 0], N 11 [H 14, L 6 8 2, L 9 4 2, L 8 4 1, C 6 6, L 7 5 1, H 12, C 13 5, L 9 3 2, H 13, L 9 4 2, L 8 4 1, L 3 9 2, C 10 2, H 12, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 3), (0, 1, 7), (0, 3, 3), (0, 3, 7), (0, 7, 3), (0, 7, 7), (1, 0, 3), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 6, 1), (1, 6, 3), (1, 6, 7), (2, 3, 0), (3, 0, 6), (3, 0, 7), (3, 1, 2), (3, 1, 3), (3, 1, 6), (3, 1, 7), (3, 3, 1), (3, 3, 2), (3, 3, 3), (3, 3, 6), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 2), (3, 7, 3), (3, 7, 6), (3, 7, 7)]⟩], N 9 [C 14 11, L 6 4 1, H 14, H 10, R 15 8 1, L 4 6 1, H 16, H 10, L 6 5 1, L 6 4 1, H 14, H 10, H 14, H 11, H 18, H 10], N 6 [H 22, H 15, H 10, H 11, H 13, H 12, H 12, H 7, H 9, H 14, H 10, H 11, C 3 4, H 8, R 2 7 2, H 7], N 6 [H 9, L 11 1 1, L 6 4 1, L 7 1 1, L 9 1 1, L 8 1 1, H 7, L 9 1 1, L 6 3 1, H 8, L 6 4 1, L 7 1 1, C 3 4, C 6 2, H 7, R 7 3 0], R 1 6 0, N 7 [H 10, L 8 7 1, H 8, L 1 9 2, R 1 8 0, C 4 4, H 8, R 1 9 0, L 11 3 1, H 13, H 8, L 8 3 1, R 1 8 0, C 6 2, H 8, R 1 9 0], N 6 [R 1 7 0, H 8, H 12, H 7, R 0 7 0, R 1 6 0, H 10, R 2 6 1, C 3 4, H 8, H 12, H 7, R 0 7 0, R 1 6 0, R 2 5 1, R 2 6 1], N 6 [R 1 7 0, L 12 3 1, H 7, R 9 1 0, R 0 7 0, R 1 6 0, H 11, R 7 1 0, C 3 4, H 10, H 7, L 7 3 1, R 0 7 0, R 1 6 0, R 2 5 1, R 7 1 0]]
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := R 0 5 0
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_28 = true := by decide

private def c_29 : BB4Cert := R 1 4 0
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_29 = true := by decide

private def c_30 : BB4Cert := R 2 3 1
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_30 = true := by decide

private def c_31 : BB4Cert := N 5 [R 1 6 0, C 4 2, N 6 [R 0 7 0, C 1 6, C 11 6, H 15, R 0 7 0, R 1 6 0, R 4 5 0, C 2 12, C 3 8, H 10, H 10, H 15, R 0 7 0, R 1 6 0, R 2 5 1, C 5 2], N 6 [R 0 7 0, C 1 6, H 17, C 9 1, R 0 7 0, R 1 6 0, R 4 5 0, C 11 1, C 3 8, H 8, H 11, L 9 1 1, R 0 7 0, R 1 6 0, R 2 5 1, C 5 2], R 0 6 0, R 1 5 0, R 4 4 0, R 5 1 0, R 3 3 0, N 7 [R 1 8 0, C 4 4, H 8, H 15, R 0 8 0, R 1 7 0, R 4 6 0, H 10, R 3 5 0, C 6 2, H 8, H 15, R 0 8 0, R 1 7 0, R 2 6 1, R 5 3 1], N 6 [R 1 10 0, H 11, L 11 6 1, H 13, R 1 7 0, R 4 3 0, R 4 6 0, H 7, H 9, H 10, H 10, H 13, R 1 7 0, R 4 3 0, R 2 6 1, H 7], N 6 [H 9, C 4 8, H 17, L 9 1 1, R 1 7 0, R 4 3 0, H 7, L 17 1 1, R 3 7 0, H 8, H 11, L 9 1 1, R 1 7 0, R 4 3 0, H 7, R 5 3 1], R 0 6 0, R 1 5 0, R 2 4 1, R 5 1 0]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_31 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_26, c_27, c_28, c_29, c_30, c_31]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_11_8_5
