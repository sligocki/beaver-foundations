import BeaverFoundations.BB4Verifier

set_option maxRecDepth 100000

namespace BeaverFoundations.BB4Cert.S_r3_11_3_3

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := C 0 6
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 0 0 0), some (tr4 0 0 3)⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := C 4 4
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 0 0 1), some (tr4 0 0 3)⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := C 5 2
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 0 0 2), some (tr4 0 0 3)⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := C 5 1
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 0 0 3), some (tr4 0 0 3)⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := C 0 6
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := C 4 4
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 0 1 1), some (tr4 0 0 3)⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := C 5 2
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 0 1 2), some (tr4 0 0 3)⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := C 5 1
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 0 1 3), some (tr4 0 0 3)⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 8 [C 0 9, C 4 7, C 5 5, C 5 4, C 0 9, C 4 7, C 5 5, C 5 4, C 6 3, H 10, L 5 5 1, L 5 4 1, C 3 10, C 1 8, C 4 6, C 3 8]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := C 4 7
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 0 1), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 8 [C 0 9, C 4 7, C 5 5, C 5 4, C 0 9, C 4 7, C 5 5, C 5 4, C 6 3, L 5 8 1, L 5 5 1, L 5 4 1, C 3 10, C 1 8, C 4 6, H 10]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := C 4 4
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := N 14 [H 17, H 23, H 21, G ⟨4, [0, 1, 2, 3, 5, 10, 11], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 10), (0, 0, 11), (0, 2, 0), (0, 2, 2), (0, 2, 3), (0, 2, 10), (0, 2, 11), (0, 10, 0), (0, 10, 2), (0, 10, 3), (0, 10, 10), (0, 10, 11), (1, 1, 0), (1, 1, 1), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 5), (2, 3, 0), (2, 11, 0), (3, 0, 0), (3, 0, 1), (3, 0, 4), (3, 1, 0), (3, 1, 1), (3, 1, 4), (3, 2, 1), (3, 5, 0), (3, 5, 1), (3, 5, 4), (3, 10, 1)]⟩, C 0 16, C 0 16, H 15, C 4 11, G ⟨3, [0, 1, 2, 3, 5, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 2, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 5, 2), (0, 5, 3), (0, 5, 6), (0, 5, 7), (0, 6, 0), (0, 6, 1), (0, 6, 3), (0, 6, 7), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 5, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 3, 0), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (3, 2, 1), (3, 3, 0), (3, 5, 0), (3, 5, 1), (3, 6, 1), (3, 7, 0)]⟩, H 16, L 12 11 1, L 13 6 1, C 3 18, C 7 8, H 15, C 3 12]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := N 12 [H 15, L 4 11 2, L 5 9 3, H 17, C 0 14, C 4 12, H 13, C 4 9, G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 2, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 4, 2), (0, 4, 3), (0, 4, 6), (0, 4, 7), (0, 5, 2), (0, 5, 3), (0, 5, 6), (0, 5, 7), (0, 6, 2), (0, 6, 3), (0, 6, 6), (0, 6, 7), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 7), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 2, 0), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 7), (1, 5, 1), (1, 5, 3), (1, 5, 7), (1, 6, 0), (1, 6, 1), (1, 6, 3), (1, 6, 7), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 1, 0), (2, 3, 0), (2, 5, 0), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (3, 2, 0), (3, 2, 1), (3, 3, 0), (3, 4, 0), (3, 4, 1), (3, 5, 0), (3, 5, 1), (3, 6, 0), (3, 6, 1), (3, 7, 0)]⟩, H 14, H 18, F ⟨[(0, 1), (2, 3), (4, 5), (6, 6), (7, 6), (8, 6), (6, 6), (9, 10), (11, 12), (7, 6), (8, 6), (7, 6), (8, 6)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (5, 6)], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 7), (0, 0, 8), (0, 2, 2), (0, 2, 3), (0, 2, 7), (0, 2, 8), (0, 7, 2), (0, 7, 3), (0, 7, 7), (0, 7, 8), (0, 8, 2), (0, 8, 3), (0, 8, 7), (0, 8, 8), (1, 1, 0), (1, 1, 1), (1, 1, 6), (1, 2, 0), (1, 2, 3), (1, 2, 8), (1, 4, 1), (1, 4, 6), (1, 5, 1), (1, 5, 6), (1, 7, 0), (1, 7, 3), (1, 7, 8), (1, 8, 0), (1, 8, 3), (1, 8, 8), (1, 9, 1), (1, 9, 6), (1, 10, 1), (1, 10, 6), (1, 11, 1), (1, 11, 6), (1, 12, 1), (1, 12, 6), (2, 3, 0), (2, 5, 0), (2, 10, 0), (2, 12, 0), (3, 0, 0), (3, 0, 1), (3, 0, 5), (3, 1, 0), (3, 1, 1), (3, 1, 5), (3, 2, 1), (3, 4, 0), (3, 4, 5), (3, 5, 0), (3, 5, 5), (3, 7, 1), (3, 8, 1), (3, 9, 0), (3, 9, 5), (3, 10, 0), (3, 10, 5), (3, 11, 0), (3, 11, 5), (3, 12, 0), (3, 12, 5)]⟩, C 3 16, C 7 6, H 13, C 3 10]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 10 [H 13, L 4 9 1, L 5 7 2, L 5 6 2, C 0 12, C 5 8, H 11, C 4 7, H 13, H 12, L 5 7 2, H 14, C 3 14, C 7 4, H 11, C 3 8]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := R 5 3 1
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := N 8 [H 11, L 4 7 1, L 5 5 1, L 5 4 1, C 0 10, C 6 4, H 9, C 4 5, L 6 3 2, H 10, L 5 5 1, L 5 4 1, C 3 12, C 7 2, H 9, C 3 6]
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := N 10 [H 11, L 8 3 1, L 5 8 1, L 4 7 1, H 11, H 18, G ⟨4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 6, 7, 14, 15], [(0, 0, 0), (0, 0, 2), (0, 1, 2), (0, 2, 2), (0, 3, 2), (0, 4, 2), (0, 5, 2), (0, 6, 2), (0, 7, 2), (0, 8, 2), (0, 9, 2), (0, 10, 2), (0, 11, 2), (0, 12, 2), (0, 13, 2), (0, 14, 2), (0, 15, 2), (1, 0, 3), (1, 0, 6), (1, 0, 7), (1, 0, 14), (1, 0, 15), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 6), (1, 1, 7), (1, 1, 14), (1, 1, 15), (1, 2, 3), (1, 2, 6), (1, 2, 7), (1, 2, 14), (1, 2, 15), (1, 3, 1), (1, 3, 3), (1, 3, 6), (1, 3, 7), (1, 3, 14), (1, 3, 15), (1, 4, 3), (1, 4, 6), (1, 4, 7), (1, 4, 14), (1, 4, 15), (1, 5, 1), (1, 5, 3), (1, 5, 6), (1, 5, 7), (1, 5, 14), (1, 5, 15), (1, 6, 3), (1, 6, 6), (1, 6, 7), (1, 6, 14), (1, 6, 15), (1, 7, 1), (1, 7, 3), (1, 7, 6), (1, 7, 7), (1, 7, 14), (1, 7, 15), (1, 8, 3), (1, 8, 6), (1, 8, 7), (1, 8, 14), (1, 8, 15), (1, 9, 1), (1, 9, 3), (1, 9, 6), (1, 9, 7), (1, 9, 14), (1, 9, 15), (1, 10, 3), (1, 10, 6), (1, 10, 7), (1, 10, 14), (1, 10, 15), (1, 11, 1), (1, 11, 3), (1, 11, 6), (1, 11, 7), (1, 11, 14), (1, 11, 15), (1, 12, 3), (1, 12, 6), (1, 12, 7), (1, 12, 14), (1, 12, 15), (1, 13, 1), (1, 13, 3), (1, 13, 6), (1, 13, 7), (1, 13, 14), (1, 13, 15), (1, 14, 3), (1, 14, 6), (1, 14, 7), (1, 14, 14), (1, 14, 15), (1, 15, 1), (1, 15, 3), (1, 15, 6), (1, 15, 7), (1, 15, 14), (1, 15, 15), (2, 0, 0), (2, 0, 1), (2, 0, 3), (2, 0, 7), (2, 0, 15), (2, 1, 3), (2, 1, 7), (2, 1, 15), (2, 2, 1), (2, 2, 3), (2, 2, 7), (2, 2, 15), (2, 3, 0), (2, 3, 3), (2, 3, 7), (2, 3, 15), (2, 4, 0), (2, 4, 1), (2, 4, 3), (2, 4, 7), (2, 4, 15), (2, 5, 3), (2, 5, 7), (2, 5, 15), (2, 6, 1), (2, 6, 3), (2, 6, 7), (2, 6, 15), (2, 7, 3), (2, 7, 7), (2, 7, 15), (2, 8, 0), (2, 8, 1), (2, 8, 3), (2, 8, 7), (2, 8, 15), (2, 9, 3), (2, 9, 7), (2, 9, 15), (2, 10, 1), (2, 10, 3), (2, 10, 7), (2, 10, 15), (2, 11, 3), (2, 11, 7), (2, 11, 15), (2, 12, 0), (2, 12, 1), (2, 12, 3), (2, 12, 7), (2, 12, 15), (2, 13, 3), (2, 13, 7), (2, 13, 15), (2, 14, 1), (2, 14, 3), (2, 14, 7), (2, 14, 15), (2, 15, 3), (2, 15, 7), (2, 15, 15), (3, 0, 0), (3, 0, 1), (3, 1, 1), (3, 2, 0), (3, 4, 0), (3, 4, 1), (3, 6, 0), (3, 8, 0), (3, 8, 1), (3, 9, 1), (3, 10, 0), (3, 12, 0), (3, 12, 1), (3, 14, 0)]⟩, H 13, H 11, L 8 3 1, L 5 8 1, L 4 7 1, H 11, L 7 5 1, C 3 11, C 3 9]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := N 8 [H 12, L 4 7 1, L 5 5 1, L 5 4 1, H 9, L 5 6 1, C 5 6, C 4 5, L 6 3 2, L 5 8 1, L 5 5 1, L 5 4 1, H 9, C 7 2, C 2 8, C 3 6]
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := L 4 4 1
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := C 3 10
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := C 3 8
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := C 2 6
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := N 9 [L 0 11 3, L 4 11 1, H 10, L 4 6 1, R 0 11 2, R 7 3 0, H 10, C 4 9, L 3 11 1, L 3 8 1, H 10, L 4 6 1, C 3 14, R 7 3 0, H 10, C 3 8]
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := N 7 [c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23]
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_24 = true := by
  unfold c_24
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_nil)))))))))))))))))

private def c_25 : BB4Cert := N 7 [N 8 [C 0 9, C 4 7, C 5 5, C 5 4, C 0 9, C 4 7, C 5 5, C 5 4, H 10, C 6 3, L 5 5 1, L 5 4 1, C 3 10, C 1 8, C 4 6, H 10], N 8 [C 0 9, C 4 7, C 5 5, C 5 4, C 0 9, C 4 7, C 5 5, C 5 4, H 11, C 6 3, L 5 5 1, L 5 4 1, C 3 10, C 1 8, C 4 6, C 3 8], C 5 5, C 4 4, N 14 [H 25, L 1 31 2, L 4 45 3, C 12 8, H 15, C 4 14, C 0 16, C 4 11, H 17, H 17, H 22, H 18, H 15, C 3 16, C 7 8, C 3 12], N 12 [H 21, L 4 11 2, L 5 9 3, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 13, C 4 12, C 4 12, C 4 9, H 15, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 9 11 1, L 11 6 1, H 13, C 3 14, C 7 6, C 3 10], N 10 [H 17, L 4 9 1, L 5 7 2, L 5 6 2, H 11, C 4 10, C 5 8, C 4 7, H 13, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 5 7 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 11, C 3 12, C 7 4, C 3 8], R 5 3 1, N 8 [L 0 14 3, L 4 7 1, L 5 5 1, L 5 4 1, C 0 10, H 9, H 11, C 4 5, H 10, L 6 3 2, L 5 5 1, L 5 4 1, C 3 12, H 9, C 7 2, C 3 6], N 8 [H 13, L 4 7 1, L 5 5 1, L 5 4 1, H 9, C 4 8, C 6 4, C 4 5, H 11, L 6 3 2, L 5 5 1, L 5 4 1, H 9, C 3 10, C 7 2, C 3 6], L 5 5 1, L 4 4 1, C 3 10, C 3 8, C 2 6, N 9 [H 10, L 4 9 1, L 5 9 2, L 4 6 1, H 10, R 4 9 2, R 7 3 0, C 4 9, H 10, L 3 11 1, L 3 8 1, L 4 6 1, H 10, C 3 12, R 7 3 0, C 3 8]]
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 1 0 1), some (tr4 0 0 3)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := L 5 2 1
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 1 0 2), some (tr4 0 0 3)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := L 5 1 1
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 1 0 3), some (tr4 0 0 3)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := C 3 7
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 1 1 0), some (tr4 0 0 3)⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := C 1 5
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 1 1 1), some (tr4 0 0 3)⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := C 4 3
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 1 1 2), some (tr4 0 0 3)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := R 5 1 0
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 0 0 3)⟩ 3 false c_31 = true := by decide

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_31]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 1 2), none, some (tr4 0 0 3), none, none, some (tr4 0 0 3)⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_11_3_3
