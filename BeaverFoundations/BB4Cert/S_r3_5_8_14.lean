import BeaverFoundations.BB4Verifier

set_option maxRecDepth 100000

namespace BeaverFoundations.BB4Cert.S_r3_5_8_14

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 9 4
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := L 9 9 1
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 0), none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := L 7 11 2
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 1), none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := L 7 15 2
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 2), none, none⟩ 2 false c_3 = true := by decide

private def c_4 : BB4Cert := N 18 [L 7 16 2, L 10 9 2, H 20, H 20, R 0 23 1, H 21, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 6), (0, 1, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 5), (1, 3, 7), (1, 7, 1), (1, 7, 3), (1, 7, 5), (1, 7, 7), (2, 0, 2), (2, 0, 6), (2, 1, 2), (2, 1, 6), (2, 2, 0), (2, 2, 2), (2, 2, 4), (2, 2, 6), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 5), (2, 3, 6), (2, 3, 7), (2, 6, 0), (2, 6, 2), (2, 6, 4), (2, 6, 6), (2, 7, 0), (2, 7, 1), (2, 7, 2), (2, 7, 3), (2, 7, 4), (2, 7, 5), (2, 7, 6), (2, 7, 7), (3, 1, 1), (3, 1, 5), (3, 3, 1), (3, 3, 5), (3, 7, 1), (3, 7, 5)]⟩, H 19, L 12 7 2, H 24, H 20, H 20, G ⟨4, [0, 1, 2, 3, 7, 14, 15], [0, 1, 2, 3, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 14), (0, 0, 15), (0, 1, 2), (0, 1, 7), (0, 1, 15), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 3, 14), (0, 3, 15), (0, 7, 2), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 15, 0), (0, 15, 2), (0, 15, 3), (0, 15, 6), (0, 15, 7), (0, 15, 14), (0, 15, 15), (1, 0, 12), (1, 0, 13), (1, 1, 0), (1, 1, 5), (1, 1, 7), (1, 1, 13), (1, 1, 15), (1, 3, 1), (1, 3, 5), (1, 3, 13), (1, 7, 1), (1, 7, 3), (1, 7, 5), (1, 7, 7), (1, 7, 13), (1, 7, 15), (1, 15, 0), (1, 15, 1), (1, 15, 3), (1, 15, 5), (1, 15, 7), (1, 15, 13), (1, 15, 15), (2, 0, 6), (2, 0, 14), (2, 1, 6), (2, 1, 14), (2, 2, 0), (2, 3, 2), (2, 3, 3), (2, 3, 6), (2, 3, 7), (2, 3, 14), (2, 3, 15), (2, 7, 0), (2, 7, 2), (2, 7, 6), (2, 7, 14), (2, 14, 0), (2, 15, 0), (2, 15, 1), (2, 15, 2), (2, 15, 3), (2, 15, 6), (2, 15, 7), (2, 15, 14), (2, 15, 15), (3, 1, 5), (3, 1, 13), (3, 7, 1), (3, 7, 5), (3, 7, 13), (3, 15, 1), (3, 15, 5), (3, 15, 13)]⟩, H 21, L 8 11 1, H 19]
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 3), none, none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := R 0 24 1
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 0), none, none⟩ 2 false c_5 = true := by decide

private def c_6 : BB4Cert := R 18 22 0
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 1), none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := R 18 14 0
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 2), none, none⟩ 2 false c_7 = true := by decide

private def c_8 : BB4Cert := N 18 [H 22, H 24, L 8 11 1, H 19, R 0 35 1, H 27, H 20, H 20, H 22, H 24, L 8 11 1, H 19, H 28, R 1 30 2, H 20, H 20]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 3), none, none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := L 9 9 1
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_9 = true := by decide

private def c_10 : BB4Cert := C 16 2
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 1), none, none⟩ 2 false c_10 = true := by decide

private def c_11 : BB4Cert := L 14 6 2
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 2), none, none⟩ 2 false c_11 = true := by decide

private def c_12 : BB4Cert := N 18 [L 7 16 2, L 10 9 2, H 20, H 20, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 6), (0, 1, 7), (0, 2, 1), (0, 2, 3), (0, 2, 5), (0, 2, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 6, 1), (0, 6, 3), (0, 6, 5), (0, 6, 7), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 7), (1, 3, 0), (1, 3, 1), (1, 3, 3), (1, 3, 4), (1, 3, 5), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 4), (1, 7, 5), (1, 7, 7), (2, 0, 2), (2, 0, 6), (2, 1, 2), (2, 1, 6), (2, 2, 0), (2, 2, 2), (2, 2, 4), (2, 2, 6), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 5), (2, 3, 6), (2, 3, 7), (2, 6, 0), (2, 6, 2), (2, 6, 4), (2, 6, 6), (2, 7, 0), (2, 7, 1), (2, 7, 2), (2, 7, 3), (2, 7, 4), (2, 7, 5), (2, 7, 6), (2, 7, 7), (3, 1, 3), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, R 22 9 0, H 20, H 22, L 12 7 2, H 24, H 20, H 20, L 6 13 1, G ⟨3, [0, 1, 2, 3, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 6), (0, 1, 7), (0, 3, 3), (0, 3, 7), (0, 7, 3), (0, 7, 7), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 5), (1, 3, 7), (1, 7, 1), (1, 7, 3), (1, 7, 5), (1, 7, 7), (2, 0, 2), (2, 0, 6), (2, 1, 2), (2, 1, 6), (2, 2, 0), (2, 2, 2), (2, 2, 4), (2, 2, 6), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 5), (2, 3, 6), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 2), (2, 7, 3), (2, 7, 4), (2, 7, 5), (2, 7, 6), (2, 7, 7), (3, 1, 3), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, C 17 2, H 22]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 3), none, none⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := L 4 15 2
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 0), none, none⟩ 2 false c_13 = true := by decide

private def c_14 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 1), none, none⟩ 2 false c_14 = true := by decide

private def c_15 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_15 = true := by decide

private def c_16 : BB4Cert := L 6 13 1
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 0)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := L 4 15 2
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 1)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := H 20
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 2)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := H 22
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 3)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 8), (4, 9), (10, 11), (4, 12), (4, 8), (13, 14), (4, 4), (4, 15), (4, 4)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (4, 4), (8, 9), (10, 11), (4, 4), (4, 4), (12, 13), (14, 15), (4, 4), (4, 4), (4, 16), (17, 18), (4, 4), (19, 20), (21, 22), (4, 4), (4, 4), (4, 13), (23, 15), (4, 16)], [(0, 0, 0), (0, 0, 11), (0, 0, 14), (0, 0, 18), (0, 0, 21), (0, 1, 2), (0, 1, 7), (0, 1, 15), (0, 3, 3), (0, 3, 11), (0, 3, 22), (0, 5, 2), (0, 5, 7), (0, 5, 10), (0, 5, 18), (0, 5, 21), (0, 6, 1), (0, 6, 7), (0, 6, 18), (0, 7, 3), (0, 7, 15), (0, 8, 11), (0, 8, 22), (0, 9, 2), (0, 9, 7), (0, 9, 10), (0, 9, 14), (0, 9, 18), (0, 9, 21), (0, 10, 0), (0, 10, 1), (0, 10, 7), (0, 10, 11), (0, 10, 18), (0, 11, 3), (0, 11, 15), (0, 12, 2), (0, 12, 7), (0, 14, 3), (1, 0, 9), (1, 0, 12), (1, 0, 16), (1, 0, 19), (1, 1, 0), (1, 1, 5), (1, 1, 11), (1, 1, 13), (1, 1, 18), (1, 3, 1), (1, 3, 9), (1, 3, 20), (1, 5, 0), (1, 5, 5), (1, 5, 8), (1, 5, 16), (1, 5, 19), (1, 7, 1), (1, 7, 7), (1, 7, 13), (1, 7, 18), (1, 8, 9), (1, 8, 20), (1, 9, 0), (1, 9, 5), (1, 9, 8), (1, 9, 12), (1, 9, 16), (1, 9, 19), (1, 10, 9), (1, 11, 1), (1, 11, 7), (1, 11, 11), (1, 11, 13), (1, 11, 18), (1, 12, 0), (1, 12, 5), (1, 14, 1), (2, 0, 10), (2, 0, 17), (2, 1, 6), (2, 1, 14), (2, 1, 23), (2, 2, 0), (2, 3, 2), (2, 3, 7), (2, 3, 10), (2, 3, 15), (2, 3, 21), (2, 5, 0), (2, 5, 6), (2, 5, 17), (2, 6, 0), (2, 6, 6), (2, 6, 17), (2, 7, 2), (2, 7, 14), (2, 7, 23), (2, 8, 0), (2, 8, 3), (2, 8, 7), (2, 8, 10), (2, 8, 15), (2, 8, 21), (2, 9, 6), (2, 9, 17), (2, 10, 0), (2, 10, 6), (2, 10, 10), (2, 10, 17), (2, 11, 2), (2, 11, 14), (2, 11, 23), (2, 12, 6), (2, 13, 0), (2, 14, 2), (2, 15, 0), (3, 5, 3), (3, 5, 11), (3, 5, 22), (3, 9, 1), (3, 9, 3), (3, 9, 11), (3, 9, 22)]⟩
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 0)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := H 27
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 1)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := H 20
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 2)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := H 20
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 3)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := L 6 13 1
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 0)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := H 24
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 1)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := C 17 2
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 2)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := H 22
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 3)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := L 4 19 2
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 0)⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (4, 6), (7, 8), (4, 4), (4, 9), (4, 6)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (4, 4), (4, 8), (9, 10), (4, 4), (11, 12), (13, 14), (4, 4), (4, 4), (4, 15), (16, 17), (4, 4), (18, 19), (20, 21), (4, 4), (4, 4), (18, 22), (23, 24), (4, 4), (4, 15), (16, 17)], [(0, 0, 0), (0, 0, 10), (0, 0, 13), (0, 0, 17), (0, 0, 20), (0, 0, 21), (0, 0, 23), (0, 1, 2), (0, 1, 7), (0, 1, 14), (0, 1, 17), (0, 1, 24), (0, 3, 3), (0, 3, 10), (0, 3, 14), (0, 3, 21), (0, 3, 24), (0, 5, 7), (0, 5, 10), (0, 5, 17), (0, 5, 21), (0, 6, 2), (0, 6, 3), (0, 6, 7), (0, 6, 14), (0, 6, 17), (0, 6, 24), (0, 8, 3), (0, 8, 10), (0, 8, 14), (0, 8, 21), (0, 8, 24), (0, 9, 7), (0, 9, 10), (0, 9, 17), (0, 9, 21), (1, 0, 8), (1, 0, 11), (1, 0, 15), (1, 0, 18), (1, 0, 19), (1, 1, 0), (1, 1, 5), (1, 1, 10), (1, 1, 12), (1, 1, 15), (1, 1, 17), (1, 1, 21), (1, 1, 22), (1, 3, 1), (1, 3, 8), (1, 3, 12), (1, 3, 19), (1, 3, 22), (1, 5, 5), (1, 5, 8), (1, 5, 15), (1, 5, 19), (1, 6, 0), (1, 6, 1), (1, 6, 5), (1, 6, 7), (1, 6, 10), (1, 6, 12), (1, 6, 15), (1, 6, 17), (1, 6, 21), (1, 6, 22), (1, 8, 1), (1, 8, 8), (1, 8, 12), (1, 8, 19), (1, 8, 22), (1, 9, 5), (1, 9, 8), (1, 9, 15), (1, 9, 19), (2, 0, 9), (2, 0, 16), (2, 0, 20), (2, 1, 6), (2, 1, 13), (2, 1, 16), (2, 1, 23), (2, 2, 0), (2, 3, 2), (2, 3, 7), (2, 3, 9), (2, 3, 13), (2, 3, 14), (2, 3, 17), (2, 3, 20), (2, 3, 23), (2, 3, 24), (2, 5, 0), (2, 5, 6), (2, 5, 9), (2, 5, 16), (2, 5, 20), (2, 6, 2), (2, 6, 6), (2, 6, 13), (2, 6, 16), (2, 6, 23), (2, 7, 0), (2, 8, 0), (2, 8, 2), (2, 8, 3), (2, 8, 7), (2, 8, 9), (2, 8, 13), (2, 8, 14), (2, 8, 17), (2, 8, 20), (2, 8, 23), (2, 8, 24), (2, 9, 0), (2, 9, 6), (2, 9, 9), (2, 9, 16), (2, 9, 20), (3, 5, 3), (3, 5, 10), (3, 5, 14), (3, 5, 21), (3, 5, 24), (3, 9, 1), (3, 9, 3), (3, 9, 10), (3, 9, 14), (3, 9, 21), (3, 9, 24)]⟩
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 1)⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := H 20
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 2)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := H 20
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 3)⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := N 18 [c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_31]
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, none⟩ 3 false c_32 = true := by
  unfold c_32
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

private def c_33 : BB4Cert := N 17 [c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_32]
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_33 = true := by
  unfold c_33
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_32 (verifyBB4Children_nil)))))))))))))))))

private def c_34 : BB4Cert := N 7 [L 6 15 1, L 11 7 2, L 8 6 1, N 8 [L 0 9 4, H 16, H 15, H 9, H 12, H 22, H 15, H 9, H 14, H 11, H 15, H 9, H 12, R 1 14 1, H 17, H 9], R 3 5 0, R 1 9 0, R 2 10 1, N 8 [R 0 13 0, R 1 14 0, L 11 7 2, H 10, C 2 8, R 1 21 0, R 2 9 1, H 9, R 3 10 0, H 11, H 22, H 10, R 0 12 0, R 4 5 1, H 25, H 9], L 10 5 3, C 7 2, L 7 6 1, N 8 [H 12, H 24, H 15, H 9, H 16, H 18, H 10, H 10, H 20, H 11, H 15, H 9, H 11, H 13, C 7 2, H 10], R 3 5 0, R 1 9 0, L 8 8 1, N 8 [L 9 8 1, L 9 10 2, C 7 2, H 9, L 10 10 1, L 54 24 1, R 2 9 1, H 9, L 9 8 1, H 11, H 10, H 9, R 0 12 0, R 4 5 1, R 5 6 2, H 9]]
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_34 = true := by decide

private def c_35 : BB4Cert := N 7 [N 9 [L 0 10 4, H 22, H 21, L 9 1 1, H 15, H 22, H 21, C 0 14, H 20, H 11, H 13, L 9 1 1, H 15, L 1 9 3, L 8 3 1, C 0 18], N 11 [H 17, L 12 7 3, L 12 7 2, L 11 1 1, L 12 7 3, H 13, H 15, L 13 7 2, L 12 7 3, H 13, H 15, L 11 1 1, L 3 9 3, H 13, L 9 3 1, L 14 7 2], N 8 [L 0 9 4, L 10 6 2, L 9 6 2, H 9, R 0 12 0, L 21 6 1, L 9 6 2, H 9, L 9 6 3, C 8 2, L 8 6 1, H 9, R 0 12 0, R 1 13 1, H 11, H 9], N 9 [L 0 10 4, L 8 8 1, L 8 7 1, L 9 1 1, H 15, H 22, L 8 7 2, C 14 1, L 8 6 1, H 11, H 13, L 9 1 1, H 15, L 1 9 3, L 9 3 2, R 18 1 0], R 3 5 0, N 9 [R 0 10 0, R 1 9 0, C 2 8, H 10, R 0 10 0, R 1 9 0, R 2 8 1, H 10, R 3 7 0, C 8 2, L 14 6 1, H 10, R 0 10 0, R 1 9 0, H 12, H 10], N 11 [C 2 12, C 4 8, C 12 12, R 2 11 1, R 0 12 0, R 1 11 0, R 2 10 1, H 12, C 6 6, C 10 2, L 12 6 1, H 14, R 0 12 0, R 1 11 0, R 5 7 2, H 12], N 8 [H 11, H 13, L 11 7 1, L 11 1 1, R 0 11 0, H 14, H 9, R 10 1 0, H 11, H 10, H 15, L 14 1 1, R 0 12 0, R 4 5 1, H 9, R 10 1 0], N 9 [H 15, L 12 5 3, L 11 5 3, L 9 1 1, L 10 5 3, H 11, H 13, L 11 5 2, L 10 5 3, H 11, H 13, L 9 1 1, L 3 7 3, H 11, L 8 3 1, L 12 5 1], N 9 [H 11, H 13, L 10 8 1, H 13, R 9 7 0, R 9 11 0, R 2 12 2, H 10, H 11, C 8 2, L 9 6 1, H 13, R 3 7 1, R 1 11 1, H 17, H 10], N 8 [H 22, L 10 8 2, L 8 12 1, H 9, H 10, H 12, R 2 12 2, H 14, L 9 6 3, C 8 2, L 8 6 1, H 9, L 57 24 1, G ⟨5, [0, 1, 2, 3, 7, 14, 15, 23, 26, 27, 29, 30, 31], [0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31], [(0, 0, 0), (0, 0, 22), (0, 1, 2), (0, 1, 7), (0, 1, 15), (0, 1, 31), (0, 3, 3), (0, 3, 7), (0, 3, 15), (0, 3, 23), (0, 3, 31), (0, 7, 2), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 7, 23), (0, 7, 31), (0, 15, 2), (0, 15, 3), (0, 15, 7), (0, 15, 15), (0, 15, 23), (0, 15, 31), (0, 23, 2), (0, 23, 3), (0, 23, 7), (0, 23, 15), (0, 23, 23), (0, 23, 31), (0, 27, 3), (0, 27, 7), (0, 27, 15), (0, 27, 23), (0, 27, 31), (0, 29, 2), (0, 29, 3), (0, 29, 7), (0, 29, 15), (0, 29, 31), (0, 31, 2), (0, 31, 3), (0, 31, 7), (0, 31, 15), (0, 31, 23), (0, 31, 31), (1, 1, 0), (1, 1, 5), (1, 1, 11), (1, 1, 13), (1, 1, 27), (1, 1, 29), (1, 3, 1), (1, 3, 5), (1, 3, 13), (1, 3, 29), (1, 7, 2), (1, 7, 5), (1, 7, 6), (1, 7, 13), (1, 7, 14), (1, 7, 22), (1, 7, 29), (1, 7, 30), (1, 15, 1), (1, 15, 5), (1, 15, 13), (1, 15, 29), (1, 23, 0), (1, 23, 1), (1, 23, 2), (1, 23, 3), (1, 23, 5), (1, 23, 6), (1, 23, 7), (1, 23, 11), (1, 23, 13), (1, 23, 14), (1, 23, 15), (1, 23, 22), (1, 23, 23), (1, 23, 27), (1, 23, 29), (1, 23, 30), (1, 23, 31), (1, 27, 1), (1, 27, 5), (1, 27, 13), (1, 27, 29), (1, 29, 0), (1, 29, 1), (1, 29, 3), (1, 29, 5), (1, 29, 7), (1, 29, 11), (1, 29, 13), (1, 29, 15), (1, 29, 23), (1, 29, 27), (1, 29, 29), (1, 29, 31), (1, 31, 0), (1, 31, 1), (1, 31, 2), (1, 31, 3), (1, 31, 5), (1, 31, 6), (1, 31, 7), (1, 31, 11), (1, 31, 13), (1, 31, 14), (1, 31, 15), (1, 31, 22), (1, 31, 23), (1, 31, 27), (1, 31, 29), (1, 31, 30), (1, 31, 31), (2, 0, 11), (2, 0, 26), (2, 0, 27), (2, 1, 11), (2, 1, 27), (2, 2, 0), (2, 3, 2), (2, 3, 5), (2, 3, 6), (2, 3, 11), (2, 3, 13), (2, 3, 14), (2, 3, 22), (2, 3, 27), (2, 3, 29), (2, 3, 30), (2, 7, 0), (2, 7, 2), (2, 7, 6), (2, 7, 10), (2, 7, 11), (2, 7, 14), (2, 7, 22), (2, 7, 26), (2, 7, 27), (2, 7, 30), (2, 14, 0), (2, 14, 1), (2, 14, 3), (2, 14, 7), (2, 14, 11), (2, 14, 15), (2, 14, 23), (2, 14, 27), (2, 14, 31), (2, 15, 0), (2, 15, 1), (2, 15, 2), (2, 15, 3), (2, 15, 5), (2, 15, 6), (2, 15, 7), (2, 15, 10), (2, 15, 11), (2, 15, 13), (2, 15, 14), (2, 15, 15), (2, 15, 22), (2, 15, 23), (2, 15, 26), (2, 15, 27), (2, 15, 29), (2, 15, 30), (2, 15, 31), (2, 23, 0), (2, 23, 2), (2, 23, 6), (2, 23, 10), (2, 23, 11), (2, 23, 14), (2, 23, 22), (2, 23, 26), (2, 23, 27), (2, 23, 30), (2, 26, 0), (2, 27, 0), (2, 27, 1), (2, 27, 2), (2, 27, 3), (2, 27, 5), (2, 27, 6), (2, 27, 7), (2, 27, 11), (2, 27, 13), (2, 27, 14), (2, 27, 15), (2, 27, 22), (2, 27, 23), (2, 27, 27), (2, 27, 29), (2, 27, 30), (2, 27, 31), (2, 29, 11), (2, 29, 27), (2, 30, 0), (2, 30, 1), (2, 30, 3), (2, 30, 7), (2, 30, 11), (2, 30, 15), (2, 30, 23), (2, 30, 27), (2, 30, 31), (2, 31, 0), (2, 31, 1), (2, 31, 2), (2, 31, 3), (2, 31, 5), (2, 31, 6), (2, 31, 7), (2, 31, 10), (2, 31, 11), (2, 31, 13), (2, 31, 14), (2, 31, 15), (2, 31, 22), (2, 31, 23), (2, 31, 26), (2, 31, 27), (2, 31, 29), (2, 31, 30), (2, 31, 31), (3, 0, 13), (3, 0, 29), (3, 1, 5), (3, 1, 13), (3, 1, 29), (3, 3, 5), (3, 3, 13), (3, 3, 29), (3, 7, 5), (3, 7, 13), (3, 7, 29), (3, 14, 5), (3, 14, 13), (3, 14, 29), (3, 15, 5), (3, 15, 13), (3, 15, 29), (3, 23, 5), (3, 23, 13), (3, 23, 29), (3, 27, 5), (3, 27, 13), (3, 27, 29), (3, 29, 5), (3, 29, 13), (3, 29, 29), (3, 30, 5), (3, 30, 13), (3, 30, 29), (3, 31, 5), (3, 31, 13), (3, 31, 29)]⟩, L 5 12 1, C 7 2], N 9 [H 12, H 14, L 8 7 1, L 9 1 1, H 22, H 11, H 10, C 8 2, H 12, H 11, H 13, L 9 1 1, L 8 3 1, H 11, H 10, L 7 3 1], R 3 5 0, N 9 [R 0 10 0, R 1 9 0, H 17, H 10, R 0 10 0, R 1 9 0, R 2 8 1, H 10, R 3 7 0, C 8 2, H 17, H 10, R 0 10 0, R 1 9 0, H 12, H 10], N 13 [H 19, L 8 10 1, L 8 9 1, L 13 1 1, H 16, H 15, H 17, H 16, L 8 8 1, H 15, H 17, L 13 1 1, H 16, H 15, L 11 3 1, H 16], N 8 [L 0 14 4, L 9 12 2, H 9, C 7 2, R 0 11 0, H 14, H 9, R 10 1 0, L 9 8 1, H 10, H 9, R 10 3 0, R 0 12 0, R 4 5 1, H 9, R 10 1 0]]
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := R 0 8 0
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_36 = true := by decide

private def c_37 : BB4Cert := R 4 3 0
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_37 = true := by decide

private def c_38 : BB4Cert := N 7 [R 0 8 0, R 1 7 0, C 8 9, N 8 [C 2 8, C 9 13, H 10, H 9, R 0 9 0, R 1 8 0, R 2 7 1, R 8 1 0, C 9 9, H 11, H 10, H 9, R 0 9 0, R 1 8 0, C 5 4, R 8 1 0], R 0 8 0, R 1 7 0, R 2 6 1, N 8 [R 0 9 0, R 1 8 0, R 2 7 1, H 11, R 0 9 0, R 1 8 0, R 2 7 1, R 8 1 0, R 3 6 0, R 7 3 0, H 17, H 11, R 0 9 0, R 1 8 0, R 5 4 1, R 8 1 0], R 3 5 0, C 7 2, L 13 6 1, N 8 [H 14, H 24, H 10, H 9, R 2 8 1, R 4 5 0, C 7 2, H 9, H 18, H 11, H 10, H 9, R 2 8 1, R 4 5 0, H 10, H 9], R 0 8 0, R 1 7 0, R 5 3 1, N 8 [R 2 8 1, R 4 5 0, C 7 2, H 9, R 0 9 0, R 1 8 0, R 2 7 1, R 8 1 0, R 6 3 0, R 7 3 0, H 10, H 9, R 0 9 0, R 1 8 0, R 5 4 1, R 8 1 0]]
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_38 = true := by decide

private def c_39 : BB4Cert := N 7 [R 0 8 0, R 1 7 0, C 8 9, N 8 [R 0 11 0, C 9 13, H 9, C 11 1, R 0 9 0, R 1 8 0, R 2 7 1, R 8 1 0, C 9 9, H 10, H 9, L 11 1 1, R 0 9 0, R 1 8 0, C 5 4, R 8 1 0], R 0 8 0, R 1 7 0, R 2 6 1, N 8 [R 0 9 0, R 1 8 0, R 2 7 1, C 15 1, R 0 9 0, R 1 8 0, R 2 7 1, R 8 1 0, R 3 6 0, H 10, H 12, L 26 1 1, R 0 9 0, R 1 8 0, R 5 4 1, R 8 1 0], R 3 5 0, N 9 [R 0 10 0, R 1 9 0, C 10 13, H 10, R 0 10 0, R 1 9 0, R 2 8 1, H 10, R 3 7 0, C 8 2, L 19 6 1, H 10, R 0 10 0, R 1 9 0, R 5 5 1, H 10], N 17 [H 19, L 8 11 1, L 8 15 1, H 20, R 0 24 1, R 18 22 0, R 18 14 0, L 7 11 1, L 9 9 2, C 16 2, L 14 6 2, H 20, L 5 15 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, C 17 2], N 8 [H 13, H 23, H 9, L 11 1 1, R 0 11 0, R 4 5 0, H 9, C 7 2, H 17, H 10, H 9, L 11 1 1, R 0 11 0, R 4 5 0, H 9, L 11 3 1], R 0 8 0, R 1 7 0, R 5 3 1, N 8 [R 0 11 0, R 4 5 0, H 9, C 7 2, R 0 9 0, R 1 8 0, R 2 7 1, R 8 1 0, R 6 3 0, H 10, H 9, R 7 3 0, R 0 9 0, R 1 8 0, R 5 4 1, R 8 1 0]]
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := L 7 5 1
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 0), none, none⟩ 2 false c_40 = true := by decide

private def c_41 : BB4Cert := L 7 7 1
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 1), none, none⟩ 2 false c_41 = true := by decide

private def c_42 : BB4Cert := L 7 11 1
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 2), none, none⟩ 2 false c_42 = true := by decide

private def c_43 : BB4Cert := N 12 [L 7 10 1, L 8 7 2, H 14, H 14, R 0 17 1, H 15, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 6), (0, 1, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 4), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 5), (1, 3, 7), (1, 7, 1), (1, 7, 3), (1, 7, 5), (1, 7, 7), (2, 2, 0), (2, 2, 2), (2, 2, 4), (2, 2, 6), (2, 3, 1), (2, 3, 3), (2, 3, 5), (2, 3, 7), (2, 6, 0), (2, 6, 2), (2, 6, 4), (2, 6, 6), (2, 7, 0), (2, 7, 1), (2, 7, 2), (2, 7, 3), (2, 7, 4), (2, 7, 5), (2, 7, 6), (2, 7, 7), (3, 1, 1), (3, 1, 5), (3, 3, 1), (3, 3, 5), (3, 7, 1), (3, 7, 5)]⟩, H 13, L 8 5 2, H 18, H 14, H 14, G ⟨4, [0, 1, 2, 3, 7, 14, 15], [0, 1, 2, 3, 5, 6, 7, 13, 14, 15], [(0, 0, 0), (0, 0, 14), (0, 0, 15), (0, 1, 2), (0, 1, 7), (0, 1, 15), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 3, 14), (0, 3, 15), (0, 7, 2), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 15, 0), (0, 15, 2), (0, 15, 3), (0, 15, 6), (0, 15, 7), (0, 15, 14), (0, 15, 15), (1, 1, 0), (1, 1, 7), (1, 1, 15), (1, 3, 1), (1, 7, 1), (1, 7, 3), (1, 7, 7), (1, 7, 15), (1, 15, 0), (1, 15, 1), (1, 15, 3), (1, 15, 7), (1, 15, 15), (2, 2, 0), (2, 3, 3), (2, 3, 7), (2, 3, 15), (2, 7, 0), (2, 14, 0), (2, 15, 0), (2, 15, 1), (2, 15, 3), (2, 15, 7), (2, 15, 15), (3, 1, 5), (3, 1, 13), (3, 7, 1), (3, 7, 5), (3, 7, 13), (3, 15, 1), (3, 15, 5), (3, 15, 13)]⟩, H 15, L 7 7 1, H 13]
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 3), none, none⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := R 0 16 1
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 0), none, none⟩ 2 false c_44 = true := by decide

private def c_45 : BB4Cert := R 12 16 0
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 1), none, none⟩ 2 false c_45 = true := by decide

private def c_46 : BB4Cert := R 12 10 0
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 2), none, none⟩ 2 false c_46 = true := by decide

private def c_47 : BB4Cert := N 12 [H 16, H 18, L 7 7 2, H 13, R 0 23 1, H 19, H 14, H 14, H 16, H 18, L 7 7 2, H 13, H 18, R 1 20 2, H 14, H 14]
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 3), none, none⟩ 3 false c_47 = true := by decide

private def c_48 : BB4Cert := L 7 5 1
private theorem ok_48 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_48 = true := by decide

private def c_49 : BB4Cert := C 10 2
private theorem ok_49 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 1), none, none⟩ 2 false c_49 = true := by decide

private def c_50 : BB4Cert := L 9 6 3
private theorem ok_50 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 2), none, none⟩ 2 false c_50 = true := by decide

private def c_51 : BB4Cert := N 12 [L 7 10 1, L 8 7 2, H 14, H 14, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 6), (0, 1, 7), (0, 2, 1), (0, 2, 3), (0, 2, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 6, 1), (0, 6, 3), (0, 6, 7), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 2, 0), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 1, 3), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, R 16 7 0, H 14, H 16, L 8 5 2, H 18, H 14, H 14, L 6 7 1, G ⟨3, [0, 1, 2, 3, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 7), (0, 3, 3), (0, 3, 7), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 2, 0), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 1, 3), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, C 11 2, H 16]
private theorem ok_51 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 3), none, none⟩ 3 false c_51 = true := by decide

private def c_52 : BB4Cert := L 6 7 1
private theorem ok_52 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 0), none, none⟩ 2 false c_52 = true := by decide

private def c_53 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_53 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 1), none, none⟩ 2 false c_53 = true := by decide

private def c_54 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_54 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_54 = true := by decide

private def c_55 : BB4Cert := L 6 7 1
private theorem ok_55 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 0)⟩ 3 false c_55 = true := by decide

private def c_56 : BB4Cert := L 4 9 2
private theorem ok_56 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 1)⟩ 3 false c_56 = true := by decide

private def c_57 : BB4Cert := H 14
private theorem ok_57 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 2)⟩ 3 false c_57 = true := by decide

private def c_58 : BB4Cert := H 16
private theorem ok_58 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 3)⟩ 3 false c_58 = true := by decide

private def c_59 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 8), (4, 9), (10, 11), (4, 12), (4, 4), (4, 13), (6, 7), (4, 4)], [(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (8, 9), (4, 4), (4, 10), (6, 7)], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 0, 8), (0, 0, 10), (0, 1, 2), (0, 1, 5), (0, 1, 9), (0, 3, 3), (0, 3, 7), (0, 5, 2), (0, 5, 5), (0, 5, 6), (0, 5, 8), (0, 5, 10), (0, 6, 0), (0, 6, 1), (0, 6, 5), (0, 6, 7), (0, 6, 10), (0, 7, 3), (0, 7, 9), (0, 8, 2), (0, 8, 5), (0, 9, 7), (0, 11, 3), (0, 12, 2), (0, 12, 5), (0, 12, 6), (0, 12, 8), (0, 12, 10), (1, 1, 0), (1, 1, 5), (1, 1, 7), (1, 1, 10), (1, 3, 1), (1, 7, 1), (1, 7, 5), (1, 7, 7), (1, 7, 10), (1, 8, 0), (1, 11, 1), (2, 2, 0), (2, 3, 3), (2, 3, 5), (2, 3, 9), (2, 3, 10), (2, 5, 0), (2, 9, 0), (2, 9, 3), (2, 9, 5), (2, 9, 9), (2, 9, 10), (2, 10, 0), (2, 13, 0), (3, 5, 1), (3, 5, 3), (3, 5, 7), (3, 5, 9), (3, 12, 1), (3, 12, 3), (3, 12, 7), (3, 12, 9)]⟩
private theorem ok_59 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 0)⟩ 3 false c_59 = true := by decide

private def c_60 : BB4Cert := H 19
private theorem ok_60 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 1)⟩ 3 false c_60 = true := by decide

private def c_61 : BB4Cert := H 14
private theorem ok_61 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 2)⟩ 3 false c_61 = true := by decide

private def c_62 : BB4Cert := H 14
private theorem ok_62 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 3)⟩ 3 false c_62 = true := by decide

private def c_63 : BB4Cert := L 6 7 1
private theorem ok_63 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 0)⟩ 3 false c_63 = true := by decide

private def c_64 : BB4Cert := H 18
private theorem ok_64 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 1)⟩ 3 false c_64 = true := by decide

private def c_65 : BB4Cert := C 11 2
private theorem ok_65 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 2)⟩ 3 false c_65 = true := by decide

private def c_66 : BB4Cert := H 16
private theorem ok_66 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 3)⟩ 3 false c_66 = true := by decide

private def c_67 : BB4Cert := L 6 9 2
private theorem ok_67 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 0)⟩ 3 false c_67 = true := by decide

private def c_68 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (4, 6), (4, 7), (4, 8), (4, 9), (10, 11), (4, 4), (4, 12), (4, 9)], [(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (4, 6), (7, 8), (4, 4), (4, 9), (10, 11), (4, 4), (10, 12), (4, 13), (10, 11)], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 0, 9), (0, 0, 10), (0, 0, 11), (0, 0, 13), (0, 1, 2), (0, 1, 5), (0, 1, 8), (0, 1, 12), (0, 1, 13), (0, 3, 3), (0, 3, 6), (0, 3, 11), (0, 3, 12), (0, 5, 5), (0, 5, 9), (0, 5, 11), (0, 5, 13), (0, 6, 3), (0, 6, 8), (0, 6, 9), (0, 6, 12), (0, 6, 13), (0, 7, 6), (0, 7, 8), (0, 7, 11), (0, 7, 12), (0, 8, 5), (0, 8, 6), (0, 8, 9), (0, 8, 11), (0, 8, 13), (0, 9, 2), (0, 9, 3), (0, 9, 5), (0, 9, 8), (0, 9, 9), (0, 9, 12), (0, 9, 13), (0, 11, 3), (0, 11, 6), (0, 11, 8), (0, 11, 11), (0, 11, 12), (0, 12, 5), (0, 12, 6), (0, 12, 9), (0, 12, 11), (0, 12, 13), (1, 1, 0), (1, 1, 6), (1, 1, 9), (1, 1, 11), (1, 1, 13), (1, 3, 1), (1, 6, 1), (1, 6, 5), (1, 6, 6), (1, 6, 9), (1, 6, 11), (1, 6, 13), (1, 9, 0), (1, 9, 1), (1, 9, 5), (1, 9, 6), (1, 9, 9), (1, 9, 11), (1, 9, 13), (1, 11, 1), (2, 2, 0), (2, 3, 5), (2, 3, 8), (2, 3, 9), (2, 3, 12), (2, 3, 13), (2, 5, 0), (2, 7, 0), (2, 7, 3), (2, 7, 5), (2, 7, 8), (2, 7, 9), (2, 7, 12), (2, 7, 13), (2, 10, 0), (2, 11, 0), (2, 11, 3), (2, 11, 5), (2, 11, 8), (2, 11, 9), (2, 11, 12), (2, 11, 13), (2, 12, 0), (3, 5, 3), (3, 5, 6), (3, 5, 8), (3, 5, 11), (3, 5, 12), (3, 8, 1), (3, 8, 3), (3, 8, 6), (3, 8, 8), (3, 8, 11), (3, 8, 12), (3, 12, 1), (3, 12, 3), (3, 12, 6), (3, 12, 8), (3, 12, 11), (3, 12, 12)]⟩
private theorem ok_68 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 1)⟩ 3 false c_68 = true := by decide

private def c_69 : BB4Cert := H 14
private theorem ok_69 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 2)⟩ 3 false c_69 = true := by decide

private def c_70 : BB4Cert := H 14
private theorem ok_70 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 3)⟩ 3 false c_70 = true := by decide

private def c_71 : BB4Cert := N 12 [c_55, c_56, c_57, c_58, c_59, c_60, c_61, c_62, c_63, c_64, c_65, c_66, c_67, c_68, c_69, c_70]
private theorem ok_71 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 1 3), none, none⟩ 3 false c_71 = true := by
  unfold c_71
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_55 (verifyBB4Children_cons ok_56 (verifyBB4Children_cons ok_57 (verifyBB4Children_cons ok_58 (verifyBB4Children_cons ok_59 (verifyBB4Children_cons ok_60 (verifyBB4Children_cons ok_61 (verifyBB4Children_cons ok_62 (verifyBB4Children_cons ok_63 (verifyBB4Children_cons ok_64 (verifyBB4Children_cons ok_65 (verifyBB4Children_cons ok_66 (verifyBB4Children_cons ok_67 (verifyBB4Children_cons ok_68 (verifyBB4Children_cons ok_69 (verifyBB4Children_cons ok_70 (verifyBB4Children_nil)))))))))))))))))

private def c_72 : BB4Cert := N 11 [c_40, c_41, c_42, c_43, c_44, c_45, c_46, c_47, c_48, c_49, c_50, c_51, c_52, c_53, c_54, c_71]
private theorem ok_72 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_72 = true := by
  unfold c_72
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_cons ok_48 (verifyBB4Children_cons ok_49 (verifyBB4Children_cons ok_50 (verifyBB4Children_cons ok_51 (verifyBB4Children_cons ok_52 (verifyBB4Children_cons ok_53 (verifyBB4Children_cons ok_54 (verifyBB4Children_cons ok_71 (verifyBB4Children_nil)))))))))))))))))

private def c_73 : BB4Cert := N 8 [L 0 15 4, L 7 15 2, L 9 8 1, N 9 [H 13, H 15, H 11, H 11, R 3 7 0, H 12, R 2 13 1, H 10, H 13, H 15, H 11, H 11, R 3 7 0, H 12, H 19, H 10], R 0 12 0, R 8 5 0, R 2 8 1, N 9 [R 0 10 0, R 1 9 0, C 10 13, H 10, R 0 10 0, R 1 9 0, R 2 8 1, H 10, R 3 7 0, H 12, L 7 15 3, H 10, R 0 10 0, R 1 9 0, R 8 5 0, H 10], L 7 9 2, C 7 2, L 7 6 2, N 9 [H 13, H 15, H 11, H 11, H 13, H 18, H 11, H 12, H 13, H 15, H 11, H 11, C 6 4, R 4 9 1, C 8 2, H 12], R 0 12 0, R 4 5 1, R 5 5 2, N 9 [H 13, C 4 6, H 11, H 13, R 0 10 0, R 1 9 0, R 2 8 1, H 10, C 6 4, H 12, C 8 2, H 13, R 0 10 0, R 1 9 0, R 5 5 2, H 10]]
private theorem ok_73 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_73 = true := by decide

private def c_74 : BB4Cert := N 7 [L 24 13 1, L 11 9 2, L 8 6 1, N 8 [H 18, H 16, H 15, H 9, R 0 13 0, H 11, R 2 17 2, H 9, H 14, H 11, H 15, H 9, R 0 13 0, H 11, H 19, H 9], L 10 9 2, R 1 9 0, R 2 8 1, N 8 [H 12, H 14, L 16 7 1, H 9, H 14, R 1 16 0, H 10, H 10, H 12, H 14, L 11 9 3, H 9, R 0 12 0, R 4 5 1, H 10, H 10], L 10 5 3, C 7 2, L 7 6 1, N 8 [H 12, L 10 8 2, H 15, H 9, L 9 8 1, R 9 11 0, H 10, H 12, L 9 6 3, H 11, H 15, H 9, H 11, R 4 11 2, C 7 2, H 12], C 6 2, R 1 9 0, R 5 5 2, N 8 [H 17, L 4 18 2, H 10, H 11, L 5 18 1, H 41, H 10, H 10, L 6 12 1, H 14, C 7 2, H 11, R 0 12 0, R 4 5 1, H 10, H 10]]
private theorem ok_74 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_74 = true := by decide

private def c_75 : BB4Cert := N 7 [N 9 [H 12, H 14, H 18, L 9 1 1, C 8 2, H 15, H 10, H 16, H 12, H 11, H 13, L 9 1 1, H 14, H 16, H 10, L 7 3 1], N 11 [H 14, H 16, H 22, L 11 1 1, C 10 2, H 13, H 12, H 17, H 14, H 13, H 15, L 11 1 1, H 18, H 13, H 12, L 7 5 1], N 8 [L 6 9 1, L 10 6 2, L 9 6 2, H 9, R 0 12 0, H 14, L 20 6 1, H 9, L 9 6 3, C 8 2, L 8 6 1, H 9, R 0 12 0, H 17, H 11, H 9], N 9 [L 0 10 4, L 8 8 1, L 8 7 1, L 9 1 1, H 12, H 14, H 20, C 16 1, L 8 6 1, H 11, H 13, L 9 1 1, H 12, H 14, H 13, R 27 1 0], N 9 [H 14, H 18, H 10, H 13, C 8 2, H 11, H 10, R 0 14 0, H 14, H 11, H 10, L 12 1 1, C 6 4, H 11, H 10, R 0 14 0], N 9 [H 11, H 13, H 13, R 1 10 0, R 0 10 0, R 1 9 0, R 2 8 1, H 10, H 11, C 8 2, H 13, H 14, R 0 10 0, R 1 9 0, R 5 5 2, H 10], N 8 [R 0 12 0, C 4 10, H 11, H 9, H 10, H 12, R 2 8 1, R 2 8 1, C 6 6, C 8 2, H 11, H 9, R 0 12 0, R 4 5 1, R 5 5 2, R 2 8 1], N 10 [R 0 11 0, R 1 10 0, R 2 9 1, C 15 1, R 0 11 0, R 1 10 0, R 2 9 1, R 10 1 0, R 3 8 0, H 12, H 14, L 19 1 1, R 0 11 0, R 1 10 0, H 14, R 10 1 0], N 9 [H 12, H 14, H 18, L 9 1 1, C 8 2, H 11, H 10, H 13, H 12, H 11, H 13, L 9 1 1, H 14, H 11, H 10, L 7 3 1], N 9 [H 11, H 13, L 10 8 1, H 13, H 11, R 9 11 0, R 9 10 0, H 16, H 11, C 8 2, L 9 6 1, H 13, C 6 4, R 1 11 1, R 5 7 3, H 16], N 8 [L 44 6 1, L 10 8 2, L 8 12 1, H 9, H 10, H 14, R 9 12 0, L 9 8 2, L 9 6 3, C 8 2, L 8 6 1, H 9, L 6 12 1, R 4 7 2, R 5 7 3, C 7 2], N 9 [H 12, H 14, L 8 7 1, L 9 1 1, C 9 2, H 11, H 10, C 8 2, H 12, H 11, H 13, L 9 1 1, L 8 3 1, H 11, H 10, L 7 3 1], C 6 2, N 9 [C 4 8, C 4 6, C 10 10, R 1 10 0, R 0 10 0, R 1 9 0, R 2 8 1, H 10, C 6 4, C 8 2, L 10 6 1, R 4 7 1, R 0 10 0, R 1 9 0, R 5 5 2, H 10], N 8 [H 13, H 17, L 9 8 1, H 17, H 10, H 12, R 2 8 1, H 12, H 13, C 8 2, L 8 6 1, C 7 2, R 0 12 0, R 4 5 1, R 5 5 2, R 5 5 2], N 10 [C 8 4, R 4 7 1, H 11, C 9 2, R 0 11 0, R 1 10 0, R 2 9 1, R 10 1 0, R 6 5 1, H 12, H 11, R 8 3 0, R 0 11 0, R 1 10 0, R 5 6 2, R 10 1 0]]
private theorem ok_75 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 3 false c_75 = true := by decide

private def c_76 : BB4Cert := R 0 8 0
private theorem ok_76 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_76 = true := by decide

private def c_77 : BB4Cert := R 4 3 0
private theorem ok_77 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_77 = true := by decide

private def c_78 : BB4Cert := N 7 [C 5 4, C 4 4, C 8 8, N 8 [C 0 19, C 9 13, H 19, H 11, R 0 9 0, R 1 8 0, R 2 7 1, H 9, C 9 9, H 17, H 17, H 11, R 0 9 0, R 1 8 0, C 5 4, H 9], R 0 8 0, R 1 7 0, R 2 6 1, N 8 [R 0 9 0, R 1 8 0, C 5 4, H 10, R 0 9 0, R 1 8 0, R 2 7 1, R 8 1 0, R 3 6 0, R 7 3 0, H 12, H 10, R 0 9 0, R 1 8 0, R 5 4 1, R 8 1 0], C 6 2, C 7 2, L 8 6 1, N 8 [H 22, L 12 11 1, H 19, H 11, R 5 5 1, R 4 5 0, H 10, H 10, L 10 7 1, H 17, H 17, H 11, R 5 5 1, R 4 5 0, C 7 2, H 10], R 0 8 0, R 1 7 0, R 5 3 1, N 8 [R 5 5 1, R 4 5 0, C 7 2, H 9, R 0 9 0, R 1 8 0, R 2 7 1, R 8 1 0, R 6 3 0, R 7 3 0, H 10, H 9, R 0 9 0, R 1 8 0, R 5 4 1, R 8 1 0]]
private theorem ok_78 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_78 = true := by decide

private def c_79 : BB4Cert := N 7 [N 9 [C 8 2, C 4 6, H 10, C 0 17, R 0 10 0, R 1 9 0, R 2 8 1, R 9 1 0, C 6 4, H 11, H 10, H 19, R 0 10 0, R 1 9 0, R 5 5 1, R 9 1 0], C 4 4, N 8 [H 10, C 9 13, C 9 8, H 11, R 0 9 0, R 1 8 0, R 2 7 1, H 9, C 9 9, C 8 2, L 8 6 1, H 11, R 0 9 0, R 1 8 0, C 5 4, H 9], N 11 [C 0 12, C 8 10, C 8 9, C 11 1, C 0 12, C 8 10, C 8 9, C 11 1, C 8 8, H 13, H 15, L 11 1 1, C 7 13, C 1 11, C 9 5, R 11 1 0], R 0 8 0, R 1 7 0, R 2 6 1, N 8 [R 0 9 0, R 1 8 0, C 5 4, C 17 1, R 0 9 0, R 1 8 0, R 2 7 1, R 8 1 0, R 3 6 0, H 10, H 17, L 35 1 1, R 0 9 0, R 1 8 0, R 5 4 1, R 8 1 0], C 6 2, N 9 [H 11, C 4 6, C 10 10, H 19, R 0 10 0, R 1 9 0, R 2 8 1, H 10, C 6 4, C 8 2, L 10 6 1, H 19, R 0 10 0, R 1 9 0, R 5 5 1, H 10], N 8 [H 10, L 8 15 1, L 9 8 1, H 11, H 10, R 4 5 0, R 2 8 1, L 8 15 2, L 8 9 1, C 8 2, L 8 6 1, H 11, H 10, R 4 5 0, R 5 5 1, C 7 2], N 11 [H 14, H 16, L 8 9 1, L 11 1 1, C 9 4, H 13, H 12, C 10 2, H 14, H 13, H 15, L 11 1 1, L 8 5 1, H 13, H 12, L 9 3 1], R 0 8 0, R 1 7 0, R 5 3 1, N 8 [C 8 2, R 4 5 0, H 9, C 7 2, R 0 9 0, R 1 8 0, R 2 7 1, R 8 1 0, R 6 3 0, H 10, H 9, R 7 3 0, R 0 9 0, R 1 8 0, R 5 4 1, R 8 1 0]]
private theorem ok_79 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 3 false c_79 = true := by decide

def cert : BB4Cert := N 6 [c_0, c_33, c_34, c_35, c_36, c_37, c_38, c_39, c_72, c_73, c_74, c_75, c_76, c_77, c_78, c_79]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_72 (verifyBB4Children_cons ok_73 (verifyBB4Children_cons ok_74 (verifyBB4Children_cons ok_75 (verifyBB4Children_cons ok_76 (verifyBB4Children_cons ok_77 (verifyBB4Children_cons ok_78 (verifyBB4Children_cons ok_79 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_5_8_14
