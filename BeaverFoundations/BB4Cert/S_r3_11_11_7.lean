import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_11_11_7

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := R 0 6 0
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 0 0), some (tr4 0 1 3)⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := R 1 5 0
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 0 1), some (tr4 0 1 3)⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := N 8 [L 21 2 1, L 13 2 1, L 9 2 1, L 9 2 1, N 10 [H 11, L 16 2 1, C 0 12, L 12 2 1, R 0 11 0, L 21 2 1, C 6 5, L 15 2 1, H 11, H 14, H 12, L 13 2 1, R 0 11 0, R 1 10 1, C 2 9, R 0 13 0], L 21 2 1, L 9 2 1, L 9 2 1, N 10 [H 11, L 16 2 1, L 8 3 1, L 12 2 1, R 0 13 1, H 13, L 6 5 1, L 15 2 1, H 11, H 14, L 8 3 1, L 13 2 1, H 22, H 13, L 21 2 1, H 13], N 11 [H 16, L 17 2 1, L 12 2 1, L 12 2 1, H 12, L 21 2 1, C 8 4, L 13 2 1, H 14, L 9 3 2, L 12 2 1, L 12 2 1, H 12, R 10 14 1, C 10 2, L 17 2 1], L 9 2 1, L 9 2 1, N 10 [H 11, L 17 2 1, R 0 12 0, L 16 2 1, R 0 11 0, R 0 29 0, R 6 5 2, C 2 10, H 11, H 15, H 12, C 3 8, R 0 11 0, R 1 10 1, R 2 9 2, R 0 13 0], R 1 10 1, L 13 2 1, C 7 2]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 0 2), some (tr4 0 1 3)⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := C 9 1
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 0 3), some (tr4 0 1 3)⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 6 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 1 0), some (tr4 0 1 3)⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := R 1 5 0
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 8 [R 0 9 0, R 1 8 0, C 19 3, C 5 4, R 0 9 0, R 1 8 0, R 6 3 1, R 5 4 0, N 10 [H 11, R 1 11 0, H 18, R 4 7 0, R 0 11 0, R 1 10 0, R 6 5 1, R 5 6 0, H 11, H 14, H 18, R 3 8 0, R 0 11 0, R 1 10 0, R 2 9 1, R 5 6 0], N 11 [H 16, R 3 12 0, L 18 6 1, L 27 7 2, H 12, R 1 12 0, C 8 4, R 4 8 0, H 14, L 18 3 1, L 18 6 1, L 29 5 2, H 12, R 1 12 0, C 10 2, R 4 8 0], L 22 3 1, C 7 2, R 0 9 0, R 1 8 0, R 2 7 1, R 5 4 0]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 1 2), some (tr4 0 1 3)⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := R 5 1 0
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 0 1 3)⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 7 [N 8 [R 0 9 0, C 1 8, L 12 5 1, L 10 4 1, R 0 9 0, R 1 8 0, H 17, C 5 4, L 12 3 1, H 10, L 13 5 1, L 10 4 1, R 0 9 0, R 1 8 0, R 2 7 1, R 4 7 0], C 1 8, N 8 [R 0 9 0, C 1 8, L 12 5 1, H 10, R 0 9 0, R 1 8 0, H 16, C 5 4, H 12, L 11 8 1, L 13 5 1, H 10, R 0 9 0, R 1 8 0, R 2 7 1, H 10], C 4 4, R 0 8 0, R 1 7 0, N 10 [H 13, R 3 12 0, H 17, L 11 6 1, R 0 13 0, H 12, H 11, R 3 8 0, H 13, H 12, H 27, H 16, R 0 13 0, H 12, H 11, R 3 8 0], R 5 3 1, N 8 [H 11, R 3 9 0, L 12 5 1, L 10 4 1, R 0 10 0, C 6 4, H 9, R 4 5 0, L 12 3 1, H 10, L 14 5 1, L 10 4 1, R 0 10 0, C 7 2, H 9, R 4 5 0], N 10 [H 11, L 12 3 1, L 11 8 1, L 15 7 1, H 11, R 1 13 0, R 22 9 0, R 4 7 1, H 11, L 12 3 1, L 11 8 1, R 3 9 0, H 11, L 12 5 1, R 2 10 1, R 22 18 0], N 8 [H 12, R 3 9 0, L 12 5 1, H 10, H 9, H 12, R 8 7 0, R 4 5 0, H 12, L 11 8 1, L 14 5 1, H 10, H 9, C 7 2, R 2 8 1, R 4 5 0], R 3 5 0, R 0 8 0, R 1 7 0, R 2 6 1, N 9 [R 3 12 0, R 3 14 0, H 10, R 4 10 0, R 0 11 0, R 7 3 0, H 10, R 4 6 0, R 3 10 0, R 3 8 0, H 10, R 3 8 0, R 0 11 0, R 7 3 0, H 10, R 4 6 0]]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 1 3)⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := N 7 [N 8 [R 0 9 0, C 1 8, L 12 5 1, H 10, R 0 9 0, R 1 8 0, H 16, C 5 4, H 10, H 12, L 13 5 1, H 10, R 0 9 0, R 1 8 0, R 2 7 1, H 10], N 8 [R 0 9 0, C 1 8, L 12 5 1, L 10 4 1, R 0 9 0, R 1 8 0, L 24 5 1, C 5 4, H 11, L 12 3 1, L 13 5 1, L 10 4 1, R 0 9 0, R 1 8 0, R 2 7 1, R 4 7 0], L 12 5 1, C 4 4, R 0 8 0, R 1 7 0, N 10 [R 12 5 0, R 3 12 0, R 17 5 0, L 11 6 1, H 11, R 1 12 0, R 11 5 0, R 3 8 0, H 13, R 13 5 0, R 29 5 0, R 19 5 0, H 11, R 1 12 0, R 11 5 0, R 3 8 0], R 5 3 1, N 8 [L 0 15 4, R 3 9 0, L 12 5 1, H 10, R 0 10 0, H 9, H 11, R 4 5 0, H 10, H 12, L 14 5 1, H 10, R 0 10 0, H 9, C 7 2, R 4 5 0], N 8 [H 13, R 3 9 0, L 12 5 1, L 10 4 1, H 9, R 1 9 0, C 6 4, R 4 5 0, H 11, L 12 3 1, L 14 5 1, L 10 4 1, H 9, R 1 9 0, C 7 2, R 4 5 0], L 14 5 1, R 3 5 0, R 0 8 0, R 1 7 0, R 2 6 1, N 9 [H 10, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 3 16 1, R 4 10 0, H 10, R 1 10 0, R 7 3 0, R 4 6 0, H 10, R 3 10 0, R 3 8 0, R 3 8 0, H 10, R 1 10 0, R 7 3 0, R 4 6 0]]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 12 [L 0 14 4, H 13, L 0 14 4, L 14 2 1, H 14, L 36 2 1, L 6 7 1, L 20 2 1, H 15, H 13, L 8 5 2, L 15 2 1, H 14, R 10 18 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 2), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, L 7 9 1]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := L 16 2 1
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := L 9 2 1
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := L 9 2 1
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 9 [R 0 14 0, L 16 2 1, L 10 2 1, L 10 2 1, C 0 12, H 10, L 12 2 1, L 12 2 1, H 11, R 0 18 0, L 10 2 1, L 10 2 1, R 0 12 0, H 10, L 24 2 1, C 3 7]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 1 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := N 9 [R 0 14 0, L 16 2 1, L 10 2 1, L 10 2 1, H 10, L 16 2 1, L 12 2 1, L 12 2 1, H 12, L 61 2 1, L 10 2 1, L 10 2 1, H 10, R 1 11 1, L 24 2 1, C 3 7]
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := L 12 2 1
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := L 12 2 1
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := H 11
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := L 16 2 1
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 0 1), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := L 8 3 1
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := L 12 2 1
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := H 11
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (5, 5), (6, 7), (5, 5), (8, 7), (5, 5), (8, 7)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 6), (4, 4)], [(0, 0, 0), (0, 0, 9), (1, 1, 0), (1, 1, 8), (1, 2, 6), (1, 4, 3), (1, 4, 8), (1, 6, 1), (1, 6, 6), (1, 8, 0), (1, 8, 1), (1, 8, 3), (1, 8, 6), (1, 8, 8), (2, 0, 2), (2, 0, 7), (2, 0, 8), (2, 1, 7), (2, 2, 2), (2, 2, 7), (2, 3, 0), (2, 4, 7), (2, 6, 2), (2, 6, 7), (2, 7, 0), (2, 8, 2), (2, 8, 7), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 0, 5), (3, 0, 6), (3, 0, 8), (3, 0, 9), (3, 1, 3), (3, 1, 5), (3, 1, 9), (3, 2, 1), (3, 2, 9), (3, 4, 0), (3, 4, 3), (3, 4, 5), (3, 4, 9), (3, 6, 1), (3, 6, 3), (3, 6, 5), (3, 6, 9), (3, 8, 0), (3, 8, 1), (3, 8, 3), (3, 8, 5), (3, 8, 9)]⟩
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := H 23
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (5, 5), (6, 5), (5, 5), (7, 5), (7, 5)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 6), (4, 4)], [(0, 0, 0), (0, 0, 9), (1, 1, 0), (1, 1, 8), (2, 0, 2), (2, 0, 7), (2, 0, 8), (2, 1, 7), (2, 2, 2), (2, 2, 7), (2, 3, 0), (2, 4, 7), (2, 6, 2), (2, 6, 7), (2, 7, 2), (2, 7, 7), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 0, 5), (3, 0, 6), (3, 0, 8), (3, 0, 9), (3, 1, 3), (3, 1, 5), (3, 1, 9), (3, 2, 1), (3, 2, 6), (3, 2, 9), (3, 4, 0), (3, 4, 3), (3, 4, 5), (3, 4, 8), (3, 4, 9), (3, 6, 1), (3, 6, 5), (3, 6, 6), (3, 6, 9), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 5), (3, 7, 6), (3, 7, 8), (3, 7, 9)]⟩
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := H 11
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := H 14
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := L 8 3 1
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := L 16 2 1
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := H 11
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := H 22
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := H 12
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_32 = true := by decide

private def c_33 : BB4Cert := L 36 2 1
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := N 10 [c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_31, c_32, c_33]
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_34 = true := by
  unfold c_34
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_nil)))))))))))))))))

private def c_35 : BB4Cert := N 11 [H 16, L 20 2 1, L 12 2 1, L 12 2 1, H 12, L 20 2 1, C 8 4, L 16 2 1, H 14, L 9 3 2, L 12 2 1, L 12 2 1, H 12, R 10 13 1, C 10 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩]
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := L 9 2 1
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := L 9 2 1
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := N 9 [G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 3), (0, 1, 5), (0, 1, 7), (0, 2, 0), (0, 2, 1), (0, 2, 5), (0, 3, 0), (0, 3, 1), (0, 3, 3), (0, 3, 5), (0, 3, 7), (0, 4, 0), (0, 4, 1), (0, 4, 5), (0, 5, 0), (0, 5, 1), (0, 5, 3), (0, 5, 5), (0, 5, 7), (0, 6, 0), (0, 6, 1), (0, 6, 5), (0, 7, 0), (0, 7, 1), (0, 7, 3), (0, 7, 5), (0, 7, 7), (1, 1, 0), (1, 1, 4), (1, 3, 0), (1, 3, 4), (1, 5, 0), (1, 5, 4), (1, 7, 0), (1, 7, 4), (2, 0, 2), (2, 0, 6), (2, 0, 7), (2, 1, 6), (2, 1, 7), (2, 2, 2), (2, 2, 6), (2, 2, 7), (2, 3, 0), (2, 3, 2), (2, 3, 4), (2, 3, 6), (2, 3, 7), (2, 4, 2), (2, 4, 6), (2, 4, 7), (2, 5, 6), (2, 5, 7), (2, 6, 2), (2, 6, 6), (2, 6, 7), (2, 7, 0), (2, 7, 2), (2, 7, 4), (2, 7, 6), (2, 7, 7), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 0, 4), (3, 0, 5), (3, 0, 6), (3, 0, 7), (3, 1, 3), (3, 1, 6), (3, 1, 7), (3, 2, 1), (3, 2, 3), (3, 2, 5), (3, 2, 6), (3, 2, 7), (3, 3, 3), (3, 3, 6), (3, 3, 7), (3, 4, 0), (3, 4, 1), (3, 4, 2), (3, 4, 3), (3, 4, 4), (3, 4, 5), (3, 4, 6), (3, 4, 7), (3, 5, 3), (3, 5, 6), (3, 5, 7), (3, 6, 1), (3, 6, 3), (3, 6, 5), (3, 6, 6), (3, 6, 7), (3, 7, 3), (3, 7, 6), (3, 7, 7)]⟩, H 10, H 12, L 11 2 1, R 0 12 0, H 10, R 0 17 0, L 21 2 1, H 12, H 10, C 8 2, L 14 2 1, R 0 12 0, H 10, R 2 10 2, R 3 7 1]
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := N 9 [H 10, L 15 2 1, R 1 14 1, L 11 2 1, H 10, L 29 2 1, R 1 16 1, L 21 2 1, H 10, L 9 5 1, C 8 2, L 14 2 1, H 10, R 1 11 1, R 2 10 2, R 3 7 1]
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := R 2 10 2
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := L 21 2 1
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_41 = true := by decide

private def c_42 : BB4Cert := N 8 [c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_34, c_35, c_36, c_37, c_38, c_39, c_40, c_41]
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_42 = true := by
  unfold c_42
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_41 (verifyBB4Children_nil)))))))))))))))))

private def c_43 : BB4Cert := L 12 1 1
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 0 3), some (tr4 0 1 3)⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := R 0 6 0
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 1 0), some (tr4 0 1 3)⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := R 1 5 0
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 0 1 3)⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := R 2 4 1
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 1 2), some (tr4 0 1 3)⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := R 5 1 0
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 1 3), some (tr4 0 1 3)⟩ 3 false c_47 = true := by decide

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_42, c_43, c_44, c_45, c_46, c_47]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, none, some (tr4 0 1 3)⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_11_11_7
