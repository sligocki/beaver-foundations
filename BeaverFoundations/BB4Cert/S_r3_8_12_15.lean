import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_8_12_15

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := C 3 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 0 0 0), none⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := N 5 [C 0 9, N 8 [H 13, L 7 2 1, L 8 1 1, L 7 3 1, C 6 5, C 6 3, C 5 11, H 9, L 5 5 1, L 7 2 1, L 8 1 1, L 7 3 1, C 3 6, C 5 4, C 5 12, H 9], R 0 7 0, N 6 [C 0 7, H 8, H 7, H 9, C 0 7, H 8, H 7, H 9, C 5 3, H 8, H 7, H 9, R 0 7 0, C 1 6, H 7, H 11], R 0 6 0, N 7 [H 17, L 9 2 1, R 5 5 1, H 8, R 3 5 0, R 5 3 0, R 0 9 0, H 8, H 9, L 11 2 1, H 10, H 8, R 3 5 0, R 5 3 0, R 0 9 0, H 8], N 6 [R 0 7 0, C 1 6, R 0 9 0, L 9 3 1, R 0 7 0, R 5 4 0, R 6 1 0, H 10, R 5 3 0, H 10, H 10, L 9 3 1, R 0 7 0, R 1 6 1, R 6 1 0, R 4 3 1], C 1 6, N 7 [C 5 7, C 5 5, R 0 9 0, H 11, R 0 8 0, H 9, H 8, C 1 8, C 6 2, L 5 5 1, C 2 6, H 11, R 0 8 0, R 1 7 1, H 8, C 4 4], N 8 [H 13, L 7 2 1, L 8 1 1, L 7 3 1, H 10, L 6 3 1, H 11, H 9, L 5 5 1, L 7 2 1, L 8 1 1, L 7 3 1, H 10, L 5 4 1, H 11, H 9], C 2 4, N 6 [C 3 9, H 8, H 7, H 9, H 12, H 10, R 0 8 0, H 10, L 5 3 1, H 8, H 7, H 9, C 3 4, C 5 2, R 0 8 0, C 4 4], R 0 6 0, R 1 5 1, N 6 [C 3 4, C 5 2, R 0 8 0, H 7, R 0 7 0, R 5 4 0, R 6 1 0, R 1 7 1, H 8, R 0 9 0, R 2 5 0, H 7, R 0 7 0, R 1 6 1, R 6 1 0, R 4 3 1], C 4 2]
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 0 0 1), none⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := R 0 6 0
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 0 0 2), none⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := N 5 [C 0 9, N 6 [C 0 7, H 8, H 7, C 7 1, C 0 7, H 8, H 7, C 7 1, C 5 5, H 8, H 7, L 7 1 1, R 0 7 0, C 1 6, H 7, H 10], R 0 7 0, C 7 1, R 0 6 0, N 7 [H 18, H 8, H 10, L 11 1 1, R 3 5 0, H 8, R 0 9 0, R 5 3 0, H 10, H 8, R 5 5 1, H 9, R 3 5 0, H 8, R 0 9 0, R 5 3 0], N 6 [R 0 7 0, C 1 6, R 0 9 0, C 10 1, R 0 7 0, H 9, R 6 1 0, C 12 1, H 8, R 5 5 1, R 5 5 1, L 10 1 1, R 0 7 0, R 1 6 1, R 6 1 0, R 4 3 1], C 9 1, C 5 2, N 6 [H 17, H 8, H 7, L 7 1 1, H 11, H 9, R 0 8 0, H 9, L 5 5 1, H 8, H 7, L 7 1 1, C 3 4, R 1 7 1, R 0 8 0, C 5 2], C 2 4, L 7 1 1, R 0 6 0, R 1 5 1, N 6 [C 3 4, H 7, R 0 8 0, C 5 2, R 0 7 0, H 9, R 6 1 0, C 4 4, R 5 3 0, H 7, R 2 5 0, R 0 9 0, R 0 7 0, R 1 6 1, R 6 1 0, R 4 3 1], C 4 2]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 0 0 3), none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 5 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 0 1 0), none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := N 6 [N 9 [R 0 10 0, R 1 9 1, C 3 8, C 4 6, R 0 10 0, H 16, R 0 11 0, H 17, H 13, H 13, C 6 4, C 8 2, R 0 10 0, R 1 9 1, R 3 8 0, R 4 6 1], N 7 [H 23, L 9 2 1, H 13, H 8, R 0 10 0, L 11 2 1, C 5 10, G ⟨4, [0, 1, 2, 3, 4, 6, 7, 8, 12, 14, 15], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 1, 1), (0, 1, 5), (0, 3, 5), (0, 7, 5), (0, 15, 5), (1, 0, 0), (1, 0, 1), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 4), (1, 1, 5), (1, 2, 4), (1, 3, 4), (1, 3, 5), (1, 4, 1), (1, 4, 4), (1, 4, 5), (1, 6, 0), (1, 6, 1), (1, 6, 4), (1, 6, 5), (1, 7, 4), (1, 7, 5), (1, 8, 0), (1, 8, 1), (1, 8, 4), (1, 8, 5), (1, 12, 1), (1, 12, 4), (1, 12, 5), (1, 14, 1), (1, 14, 4), (1, 14, 5), (1, 15, 4), (1, 15, 5), (2, 0, 2), (2, 0, 3), (2, 0, 10), (2, 0, 11), (2, 1, 10), (2, 1, 11), (2, 2, 10), (2, 3, 2), (2, 3, 10), (2, 3, 11), (2, 4, 2), (2, 4, 10), (2, 6, 10), (2, 7, 10), (2, 7, 11), (2, 8, 2), (2, 8, 3), (2, 8, 10), (2, 8, 11), (2, 12, 2), (2, 12, 10), (2, 14, 10), (2, 15, 10), (2, 15, 11), (3, 0, 0), (3, 0, 2), (3, 0, 10), (3, 2, 2), (3, 2, 10), (3, 3, 0), (3, 3, 2), (3, 3, 10), (3, 6, 2), (3, 6, 10), (3, 7, 2), (3, 7, 10), (3, 8, 0), (3, 8, 2), (3, 8, 10), (3, 12, 0), (3, 12, 2), (3, 12, 10), (3, 14, 2), (3, 14, 10), (3, 15, 2), (3, 15, 10)]⟩, H 9, L 9 2 1, C 6 6, H 8, R 0 10 0, H 11, C 6 2, R 4 6 1], N 9 [R 3 7 0, L 14 1 1, R 0 11 0, H 10, R 0 10 0, R 5 5 2, R 0 13 0, H 19, H 11, L 14 1 1, R 2 8 0, H 10, R 0 10 0, R 1 9 1, R 0 12 0, R 4 6 1], N 7 [H 18, H 8, R 0 15 0, L 9 3 2, H 9, L 11 3 1, L 13 3 1, H 9, C 7 2, H 8, H 11, H 10, H 9, R 1 11 1, C 6 2, H 9], R 3 4 0, N 7 [R 0 8 0, R 1 7 1, C 5 4, C 4 4, R 0 8 0, R 5 3 1, R 5 4 1, R 4 4 0, H 11, H 11, C 6 2, C 7 2, R 0 8 0, R 1 7 1, R 5 4 1, R 4 4 0], R 0 8 0, N 7 [R 0 8 0, R 1 7 1, R 4 5 0, C 4 4, R 0 8 0, R 5 3 1, R 4 5 0, R 4 4 0, H 9, H 12, C 6 2, H 9, R 0 8 0, R 1 7 1, R 4 5 0, R 4 4 0], N 8 [H 11, H 9, H 11, H 15, R 3 6 0, H 9, R 0 10 0, H 14, C 7 2, H 9, R 2 10 0, H 12, R 3 6 0, H 9, R 0 10 0, R 4 6 1], N 7 [H 15, L 9 2 1, R 0 15 0, H 8, H 9, L 19 2 1, R 2 6 0, H 8, H 9, L 9 2 1, H 10, H 8, H 9, R 1 9 1, R 2 6 0, H 8], N 9 [R 3 7 0, H 10, R 0 11 0, L 15 1 1, R 0 10 0, R 5 5 2, R 6 5 1, G ⟨3, [0, 1, 3, 4, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 1), (0, 3, 3), (0, 3, 7), (0, 7, 3), (0, 7, 7), (1, 0, 0), (1, 1, 0), (1, 4, 0), (1, 6, 0), (2, 0, 2), (2, 0, 3), (2, 0, 6), (2, 1, 7), (2, 3, 2), (2, 3, 6), (2, 3, 7), (2, 4, 2), (2, 4, 3), (2, 4, 6), (2, 6, 2), (2, 6, 6), (2, 7, 2), (2, 7, 6), (2, 7, 7), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 0, 7), (3, 3, 0), (3, 4, 0), (3, 4, 1), (3, 4, 3), (3, 4, 7), (3, 6, 0), (3, 6, 1), (3, 6, 3), (3, 6, 7), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, C 8 2, H 10, R 2 8 0, H 14, R 0 10 0, R 1 9 1, R 2 9 0, R 4 6 1], N 7 [H 10, H 8, H 10, H 13, R 0 10 0, H 8, R 2 6 0, H 14, C 7 2, H 8, R 2 12 0, H 10, R 0 10 0, H 8, R 2 6 0, R 4 6 1], R 3 4 0, N 7 [R 3 5 0, C 9 4, R 0 9 0, H 8, R 0 8 0, R 5 3 1, R 1 8 1, R 4 4 0, H 9, L 9 4 1, R 2 6 0, H 8, R 0 8 0, R 1 7 1, R 1 8 1, R 4 4 0], R 0 8 0, N 7 [R 3 5 0, H 8, R 0 9 0, C 9 5, R 0 8 0, R 5 3 1, R 4 5 0, R 4 4 0, C 7 2, H 8, R 2 6 0, H 12, R 0 8 0, R 1 7 1, R 4 5 0, R 4 4 0]]
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 0 1 1), none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 5 [R 0 6 0, R 1 5 1, R 0 8 0, C 4 2, R 0 6 0, N 8 [R 0 9 0, R 1 11 1, C 5 4, R 4 5 0, R 0 9 0, R 6 3 1, R 5 4 0, R 4 5 0, H 12, H 15, C 7 2, R 0 11 0, R 0 9 0, R 1 8 1, R 5 4 0, R 4 5 0], R 5 1 0, R 4 2 0, N 7 [R 3 5 0, L 9 5 1, R 0 9 0, H 8, R 0 8 0, H 11, R 5 3 1, R 4 4 0, H 9, L 9 5 1, R 2 6 0, H 8, R 0 8 0, R 1 7 1, H 10, R 4 4 0], N 9 [R 3 7 0, H 10, R 0 11 0, L 14 2 1, R 0 10 0, H 12, R 5 5 2, H 14, C 8 2, H 10, R 2 8 0, C 10 6, R 0 10 0, R 1 9 1, H 11, R 4 6 1], N 9 [R 3 7 0, H 10, R 0 11 0, L 14 1 1, R 0 10 0, R 6 5 1, R 5 5 2, G ⟨3, [0, 1, 3, 4, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 1), (0, 3, 3), (0, 3, 7), (0, 7, 3), (0, 7, 7), (1, 1, 0), (2, 0, 0), (2, 0, 2), (2, 0, 3), (2, 0, 6), (2, 1, 7), (2, 3, 2), (2, 3, 6), (2, 3, 7), (2, 4, 0), (2, 4, 2), (2, 4, 3), (2, 4, 6), (2, 6, 0), (2, 6, 2), (2, 6, 6), (2, 7, 2), (2, 7, 6), (2, 7, 7), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 0, 7), (3, 3, 0), (3, 4, 0), (3, 4, 1), (3, 4, 3), (3, 4, 7), (3, 6, 0), (3, 6, 1), (3, 6, 3), (3, 6, 7), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, C 8 2, H 10, R 2 8 0, C 10 6, R 0 10 0, R 1 9 1, R 2 9 0, R 4 6 1], R 0 8 0, R 0 6 0, R 1 5 1, R 5 1 0, R 4 2 0]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 0 1 2), none⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := R 4 1 0
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 0 1 3), none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 6 [C 3 4, N 7 [C 0 13, H 10, R 0 9 0, H 10, R 0 8 0, H 9, H 8, R 7 3 0, C 7 5, H 10, C 2 6, H 10, R 0 8 0, R 1 7 1, H 8, C 4 4], R 0 8 0, N 11 [C 7 8, H 14, C 6 14, C 8 4, C 7 16, H 13, H 12, R 9 3 1, C 7 6, H 14, C 2 10, L 8 4 1, C 6 14, C 6 12, H 12, C 4 8], R 0 7 0, N 8 [H 13, H 9, H 11, H 17, R 3 6 0, H 9, R 0 10 0, R 6 3 0, H 11, H 9, R 5 5 0, H 10, R 3 6 0, H 9, R 0 10 0, R 6 3 0], N 7 [R 0 8 0, R 1 7 1, R 0 10 0, C 4 4, R 0 8 0, H 10, R 7 1 0, H 10, H 9, R 5 5 0, R 5 5 0, R 0 12 0, R 0 8 0, R 1 7 1, R 7 1 0, R 4 4 1], N 9 [R 3 7 0, H 14, R 0 11 0, C 6 4, R 0 10 0, H 11, H 10, R 7 3 1, R 5 5 0, H 14, R 2 8 0, R 6 5 0, R 0 10 0, R 1 9 1, H 10, R 4 6 1], C 5 2, N 7 [L 5 11 2, H 10, R 0 12 0, H 10, R 3 5 0, H 10, R 0 9 0, C 5 6, L 7 5 1, H 10, C 5 4, H 10, R 3 5 0, R 1 8 1, R 0 9 0, C 6 2], R 2 5 0, N 11 [L 7 8 1, H 14, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 8 4 1, L 7 10 1, H 16, L 7 12 2, L 7 8 1, L 7 6 1, H 14, L 5 8 2, L 8 4 1, L 6 8 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 6 10 1, L 6 6 1], R 0 7 0, R 1 6 1, N 7 [R 3 5 0, H 8, R 0 9 0, C 6 2, R 0 8 0, H 10, R 7 1 0, H 10, R 5 3 0, H 8, R 2 6 0, R 0 10 0, R 0 8 0, R 1 7 1, R 7 1 0, R 4 4 1], R 4 3 1]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 1 0 0), none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := L 3 11 2
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 0 0 0)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := L 5 9 1
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 0 0 1)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := L 3 17 2
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 0 0 2)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := H 18
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 0 0 3)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := R 0 22 1
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 0 1 0)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (7, 8), (2, 2), (2, 9), (7, 8)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (4, 4), (8, 9), (10, 11), (4, 4), (4, 4), (4, 12), (13, 14), (4, 4), (15, 16), (17, 18), (4, 4), (4, 4), (4, 12), (13, 14)], [(0, 0, 0), (0, 0, 5), (0, 0, 8), (0, 0, 12), (0, 0, 15), (0, 1, 1), (0, 1, 7), (0, 1, 9), (0, 1, 14), (0, 1, 16), (0, 3, 0), (0, 3, 5), (0, 3, 8), (0, 3, 12), (0, 3, 15), (0, 5, 1), (0, 5, 7), (0, 5, 9), (0, 5, 14), (0, 5, 16), (0, 6, 0), (0, 6, 5), (0, 6, 8), (0, 6, 12), (0, 6, 15), (0, 8, 1), (0, 8, 7), (0, 8, 9), (0, 8, 14), (0, 8, 16), (0, 9, 0), (0, 9, 5), (0, 9, 8), (0, 9, 12), (0, 9, 15), (1, 0, 7), (1, 0, 14), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 11), (1, 1, 13), (1, 1, 18), (1, 3, 7), (1, 3, 14), (1, 4, 1), (1, 4, 7), (1, 4, 14), (1, 5, 0), (1, 5, 3), (1, 5, 6), (1, 5, 11), (1, 5, 13), (1, 5, 18), (1, 6, 7), (1, 6, 14), (1, 7, 1), (1, 7, 7), (1, 7, 14), (1, 8, 0), (1, 8, 3), (1, 8, 6), (1, 8, 11), (1, 8, 13), (1, 8, 18), (1, 9, 7), (1, 9, 14), (2, 0, 3), (2, 0, 11), (2, 0, 18), (2, 3, 3), (2, 3, 11), (2, 3, 18), (2, 6, 3), (2, 6, 11), (2, 6, 18), (2, 9, 3), (2, 9, 11), (2, 9, 18), (3, 1, 2), (3, 1, 10), (3, 1, 17), (3, 3, 0), (3, 3, 3), (3, 3, 6), (3, 3, 11), (3, 3, 13), (3, 3, 18), (3, 5, 2), (3, 5, 10), (3, 5, 17), (3, 6, 0), (3, 6, 3), (3, 6, 6), (3, 6, 11), (3, 6, 13), (3, 6, 18), (3, 8, 2), (3, 8, 10), (3, 8, 17), (3, 9, 0), (3, 9, 3), (3, 9, 6), (3, 9, 11), (3, 9, 13), (3, 9, 18)]⟩
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 0 1 1)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := R 2 30 1
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 0 1 2)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := H 17
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := C 12 2
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 1 0 0)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := L 5 9 1
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 1 0 1)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 1, 0), (3, 1, 1)]⟩
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 1 0 2)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := H 18
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 1 0 3)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 1, 0), (3, 1, 1)]⟩
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 1 1 0)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := L 3 15 2
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 1 1 1)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 6)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (4, 4), (8, 9), (10, 11), (4, 4), (4, 4), (4, 12), (13, 14), (4, 4), (4, 15), (16, 17), (4, 4), (18, 19), (20, 21), (4, 4), (4, 4), (18, 22), (23, 24), (4, 4), (4, 15), (16, 17)], [(0, 0, 0), (0, 0, 5), (0, 0, 8), (0, 0, 15), (0, 0, 18), (0, 0, 19), (0, 1, 1), (0, 1, 7), (0, 1, 12), (0, 1, 15), (0, 1, 17), (0, 1, 21), (0, 1, 22), (0, 3, 9), (0, 3, 12), (0, 3, 19), (0, 3, 22), (0, 4, 5), (0, 4, 9), (0, 4, 15), (0, 4, 19), (0, 5, 0), (0, 5, 5), (0, 5, 7), (0, 5, 11), (0, 5, 12), (0, 5, 15), (0, 5, 17), (0, 5, 21), (0, 5, 22), (0, 6, 1), (0, 6, 9), (0, 6, 12), (0, 6, 19), (0, 6, 22), (0, 7, 5), (0, 7, 9), (0, 7, 15), (0, 7, 19), (0, 8, 0), (0, 8, 1), (0, 8, 5), (0, 8, 7), (0, 8, 11), (0, 8, 12), (0, 8, 15), (0, 8, 17), (0, 8, 21), (0, 8, 22), (1, 0, 7), (1, 0, 17), (1, 0, 21), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 14), (1, 1, 16), (1, 1, 17), (1, 1, 20), (1, 1, 24), (1, 3, 11), (1, 3, 14), (1, 3, 21), (1, 3, 24), (1, 4, 7), (1, 4, 11), (1, 4, 17), (1, 4, 21), (1, 5, 3), (1, 5, 7), (1, 5, 14), (1, 5, 17), (1, 5, 24), (1, 6, 0), (1, 6, 3), (1, 6, 11), (1, 6, 14), (1, 6, 21), (1, 6, 24), (1, 7, 7), (1, 7, 11), (1, 7, 17), (1, 7, 21), (1, 8, 3), (1, 8, 7), (1, 8, 14), (1, 8, 17), (1, 8, 24), (2, 0, 3), (2, 0, 11), (2, 0, 21), (2, 0, 24), (2, 4, 1), (2, 4, 11), (2, 4, 14), (2, 4, 21), (2, 4, 24), (2, 5, 3), (2, 7, 1), (2, 7, 3), (2, 7, 11), (2, 7, 14), (2, 7, 21), (2, 7, 24), (2, 8, 3), (3, 1, 2), (3, 1, 13), (3, 1, 16), (3, 1, 23), (3, 3, 0), (3, 3, 3), (3, 3, 10), (3, 3, 13), (3, 3, 14), (3, 3, 17), (3, 3, 20), (3, 3, 23), (3, 3, 24), (3, 4, 6), (3, 4, 10), (3, 4, 16), (3, 4, 20), (3, 5, 2), (3, 5, 6), (3, 5, 13), (3, 5, 16), (3, 5, 23), (3, 6, 0), (3, 6, 2), (3, 6, 3), (3, 6, 7), (3, 6, 10), (3, 6, 13), (3, 6, 14), (3, 6, 17), (3, 6, 20), (3, 6, 23), (3, 6, 24), (3, 7, 0), (3, 7, 6), (3, 7, 10), (3, 7, 16), (3, 7, 20), (3, 8, 2), (3, 8, 6), (3, 8, 13), (3, 8, 16), (3, 8, 23)]⟩
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 1 1 2)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 1, 0), (3, 1, 1)]⟩
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), some (tr4 1 1 3)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := N 13 [c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24]
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_25 = true := by
  unfold c_25
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_nil)))))))))))))))))

private def c_26 : BB4Cert := N 8 [H 13, L 7 2 1, L 8 1 1, L 7 3 1, L 6 5 1, L 6 3 1, H 14, H 9, L 5 5 1, L 7 2 1, L 8 1 1, L 7 3 1, L 3 6 2, L 5 4 1, H 14, H 9]
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 1), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := R 0 10 0
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 2), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := N 6 [L 0 7 3, H 8, H 7, H 9, C 0 10, H 8, H 7, H 9, L 5 3 1, H 8, H 7, H 9, R 0 10 0, R 1 10 1, H 7, H 11]
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := R 3 3 0
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := N 8 [H 13, L 21 2 1, H 15, L 12 3 1, R 3 6 0, R 6 3 0, R 0 10 0, H 9, R 5 5 0, H 12, H 12, L 14 3 1, R 3 6 0, R 6 3 0, R 0 10 0, H 9]
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 1), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := R 0 7 0
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := N 6 [R 0 7 0, C 1 6, H 7, H 12, R 0 7 0, H 8, H 7, H 9, C 12 2, C 5 6, H 7, H 12, R 0 7 0, R 1 6 1, H 7, R 4 3 1]
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_32 = true := by decide

private def c_33 : BB4Cert := N 7 [L 5 7 1, L 5 5 1, R 0 14 0, H 11, R 5 7 1, H 14, R 0 9 0, H 11, C 6 2, L 5 5 1, R 2 9 0, H 11, R 3 5 1, R 1 10 1, R 0 9 0, R 4 5 2]
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := N 8 [H 13, L 7 2 1, L 8 1 1, L 7 3 1, H 10, L 6 3 1, H 11, H 9, L 5 5 1, L 7 2 1, L 8 1 1, L 7 3 1, H 10, L 5 4 1, H 11, H 9]
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 0 1), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := N 8 [C 3 6, C 2 8, R 0 10 0, H 13, R 0 9 0, H 10, H 9, R 6 5 0, C 7 2, C 5 4, R 2 7 0, H 13, R 0 9 0, R 1 8 1, H 9, R 4 5 2]
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 0 2), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := N 6 [L 3 9 2, H 8, H 7, H 9, R 0 9 0, H 10, C 2 5, H 11, L 5 3 1, H 8, H 7, H 9, R 0 9 0, C 5 2, R 2 5 0, R 4 5 2]
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 0 3), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := R 3 3 0
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := R 1 6 1
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := R 0 7 0
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := N 6 [C 3 4, C 4 4, R 0 8 0, H 11, R 0 7 0, H 8, H 7, R 6 5 1, C 6 2, C 5 2, R 2 5 0, H 11, R 0 7 0, R 1 6 1, H 7, R 4 3 1]
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 1 3), none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := N 5 [c_25, c_26, c_27, c_28, c_29, c_30, c_31, c_32, c_33, c_34, c_35, c_36, c_37, c_38, c_39, c_40]
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 1 0 1), none⟩ 3 false c_41 = true := by
  unfold c_41
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_nil)))))))))))))))))

private def c_42 : BB4Cert := R 2 3 0
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 1 0 2), none⟩ 3 false c_42 = true := by decide

private def c_43 : BB4Cert := N 5 [L 3 11 2, N 6 [L 0 7 3, H 8, H 7, L 7 1 1, R 0 9 0, H 8, H 7, L 7 1 1, L 5 5 1, H 8, H 7, L 7 1 1, R 0 9 0, R 1 11 1, H 7, H 10], N 8 [C 3 6, H 12, R 0 10 0, R 0 11 0, R 0 9 0, H 10, H 9, H 16, R 0 12 0, H 12, R 2 7 0, C 5 4, R 0 9 0, R 1 8 1, H 9, R 4 5 2], L 7 1 1, R 3 3 0, N 6 [R 0 7 0, C 1 6, H 7, L 10 1 1, R 0 7 0, H 8, H 7, L 14 1 1, H 12, H 12, H 7, L 10 1 1, R 0 7 0, R 1 6 1, H 7, R 4 3 1], R 0 7 0, L 14 1 1, C 5 2, N 6 [H 17, H 8, H 7, L 7 1 1, H 14, H 10, C 2 5, H 9, L 5 5 1, H 8, H 7, L 7 1 1, R 3 7 1, R 1 8 1, R 2 5 0, C 5 2], R 2 7 0, L 7 1 1, R 3 3 0, N 6 [C 3 4, H 10, R 0 8 0, R 1 7 1, R 0 7 0, H 8, H 7, R 1 11 1, R 1 8 1, H 10, R 2 5 0, C 5 2, R 0 7 0, R 1 6 1, H 7, R 4 3 1], R 0 7 0, R 4 3 1]
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 1 0 3), none⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := R 0 5 0
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 1 1 0), none⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := R 1 4 1
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 1 1 1), none⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := N 5 [R 3 3 0, N 6 [C 3 4, L 9 2 1, R 0 8 0, H 7, R 0 7 0, L 13 2 1, R 1 7 1, R 4 3 0, H 8, L 9 2 1, R 2 5 0, H 7, R 0 7 0, R 1 6 1, C 5 2, R 4 3 0], R 0 7 0, N 6 [C 3 4, H 7, R 0 8 0, C 8 3, R 0 7 0, L 11 5 1, C 4 4, R 4 3 0, C 6 2, H 7, R 2 5 0, L 6 7 1, R 0 7 0, R 1 6 1, C 5 2, R 4 3 0], R 0 6 0, N 8 [R 0 9 0, R 1 8 1, C 5 4, R 4 5 0, R 0 9 0, R 6 3 1, R 5 4 0, R 4 5 0, H 12, H 12, C 7 2, R 0 11 0, R 0 9 0, R 1 8 1, R 5 4 0, R 4 5 0], R 5 1 0, R 4 2 0, N 7 [R 3 5 0, H 8, R 0 9 0, C 9 5, R 0 8 0, H 12, H 10, R 4 4 0, C 6 2, H 8, R 2 6 0, L 6 7 2, R 0 8 0, R 1 7 1, R 5 3 1, R 4 4 0], N 6 [R 0 10 0, L 9 2 1, R 0 11 0, H 7, R 3 4 0, H 13, R 0 8 0, H 7, H 8, L 9 2 1, H 9, H 7, R 3 4 0, R 1 7 1, R 0 8 0, H 7], R 2 4 0, N 6 [R 0 10 0, H 7, H 9, L 8 3 1, R 3 4 0, H 7, R 0 8 0, R 4 4 0, C 6 2, H 7, R 2 8 0, L 6 7 1, R 3 4 0, H 7, R 0 8 0, R 4 4 0], R 0 6 0, R 1 5 1, R 5 1 0, R 4 2 0]
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 1 1 2), none⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := R 4 1 0
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), some (tr4 1 1 3), none⟩ 3 false c_47 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_41, c_42, c_43, c_44, c_45, c_46, c_47]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), none, none, some (tr4 1 1 0), none, none⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_8_12_15
