import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_8_8_9

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 8 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 0 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := L 6 2 1
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 0 0 1), some (tr4 1 0 0), none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := L 7 1 1
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 0 0 2), some (tr4 1 0 0), none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := N 8 [L 0 9 2, L 6 3 1, L 7 2 1, L 8 1 1, L 3 6 2, L 6 3 1, C 7 2, N 10 [L 0 11 2, L 6 5 1, C 27 1, C 20 1, H 11, C 5 6, L 2 9 1, C 14 1, L 3 8 2, L 6 5 1, C 7 4, C 9 2, H 11, L 4 7 1, H 12, R 14 1 0], L 3 6 2, L 6 3 1, L 7 2 1, L 8 1 1, L 4 7 1, L 1 8 1, N 10 [L 0 11 2, L 6 5 1, L 7 4 1, L 8 3 2, L 3 8 2, L 6 5 1, C 7 4, H 13, L 3 8 2, L 6 5 1, L 7 4 1, H 13, L 4 9 1, L 1 10 1, C 9 2, H 13], N 10 [H 11, L 4 7 1, H 12, R 52 1 0, H 11, H 14, L 4 11 1, R 14 1 0, H 11, L 4 7 1, H 12, L 11 3 1, H 11, L 4 9 1, H 12, R 14 1 0]]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 0 0 3), some (tr4 1 0 0), none, none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := N 8 [L 0 9 2, L 6 3 1, L 3 7 2, N 9 [L 0 10 2, L 6 4 1, L 0 11 2, L 9 1 1, L 3 7 2, C 6 4, C 0 20, H 11, L 3 7 2, L 6 4 1, L 7 3 2, L 9 1 1, L 4 8 1, L 1 9 1, G ⟨4, [0, 1, 2, 3, 6, 7, 13, 14, 15], [0, 1, 2, 3, 4, 6, 7, 12, 14, 15], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 0, 15), (0, 2, 3), (0, 2, 7), (0, 2, 15), (0, 3, 6), (0, 6, 1), (0, 6, 3), (0, 6, 7), (0, 6, 15), (0, 7, 6), (0, 14, 0), (0, 14, 1), (0, 14, 3), (0, 14, 7), (0, 14, 15), (0, 15, 6), (1, 0, 7), (1, 0, 14), (1, 0, 15), (1, 1, 0), (1, 1, 3), (1, 1, 15), (1, 3, 7), (1, 3, 15), (1, 7, 3), (1, 7, 7), (1, 7, 15), (1, 13, 0), (1, 15, 3), (1, 15, 7), (1, 15, 15), (2, 0, 3), (2, 0, 14), (2, 1, 6), (2, 1, 14), (2, 3, 2), (2, 3, 6), (2, 3, 14), (2, 6, 3), (2, 7, 0), (2, 7, 2), (2, 7, 6), (2, 7, 14), (2, 14, 3), (2, 15, 0), (2, 15, 2), (2, 15, 6), (2, 15, 14), (3, 0, 12), (3, 1, 4), (3, 1, 12), (3, 3, 0), (3, 3, 4), (3, 3, 12), (3, 7, 0), (3, 7, 4), (3, 7, 12), (3, 15, 0), (3, 15, 4), (3, 15, 12)]⟩, H 11], C 0 12, C 5 4, L 2 7 1, N 9 [L 0 10 2, H 13, C 3 8, H 10, C 0 12, H 23, C 2 8, H 12, L 3 7 2, C 6 4, H 18, H 10, H 18, C 4 6, C 8 21, H 12], L 3 6 2, L 6 3 1, C 7 2, N 9 [L 0 10 2, L 6 4 1, L 3 8 2, L 9 1 1, C 8 2, L 5 5 1, L 2 8 1, H 10, L 3 7 2, L 6 4 1, L 7 3 2, L 9 1 1, H 11, L 4 6 1, L 8 3 1, H 10], R 9 6 0, L 4 5 1, C 8 2, N 9 [H 11, L 5 5 1, L 2 8 1, H 11, F ⟨[(0, 1), (2, 3), (3, 4), (3, 3), (5, 6), (3, 7), (3, 3), (8, 3), (3, 9), (5, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 2), (8, 9), (2, 2), (2, 10), (11, 12), (2, 2), (6, 7)], [(0, 0, 0), (0, 0, 4), (0, 0, 7), (0, 0, 11), (0, 2, 3), (0, 2, 10), (0, 4, 4), (0, 4, 11), (0, 5, 0), (0, 5, 7), (0, 8, 3), (0, 8, 10), (0, 9, 4), (0, 9, 11), (1, 0, 5), (1, 0, 6), (1, 0, 12), (1, 1, 0), (1, 1, 3), (1, 1, 8), (1, 1, 10), (1, 2, 7), (1, 4, 5), (1, 4, 12), (1, 6, 3), (1, 6, 10), (1, 7, 0), (1, 7, 8), (1, 8, 7), (1, 9, 5), (1, 9, 12), (2, 0, 3), (2, 0, 8), (2, 0, 10), (2, 5, 3), (2, 5, 10), (3, 1, 5), (3, 1, 12), (3, 4, 1), (3, 4, 9), (3, 7, 5), (3, 7, 12), (3, 9, 1), (3, 9, 9)]⟩, L 1 10 1, L 4 9 1, H 12, C 8 2, L 5 5 1, L 2 8 1, H 11, H 18, L 4 7 1, G ⟨3, [0, 1, 3, 5, 6, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 1, 3), (0, 1, 7), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 5, 3), (0, 5, 7), (0, 6, 0), (0, 6, 7), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 6), (1, 3, 7), (1, 5, 0), (1, 5, 7), (1, 6, 7), (1, 7, 3), (1, 7, 6), (1, 7, 7), (2, 0, 3), (2, 0, 6), (2, 1, 7), (2, 3, 0), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 5, 7), (2, 6, 3), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 5, 3), (3, 5, 7), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, H 12]]
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 0 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_4 = true := by decide

private def c_5 : BB4Cert := L 5 3 1
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 0 1 1), some (tr4 1 0 0), none, none⟩ 2 false c_5 = true := by decide

private def c_6 : BB4Cert := L 2 6 1
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 0 1 2), some (tr4 1 0 0), none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := N 8 [L 0 9 2, L 6 3 1, N 10 [L 0 11 2, L 6 5 1, C 9 2, L 10 1 1, H 11, C 5 6, L 2 9 1, C 19 1, L 3 8 2, L 6 5 1, C 7 4, L 10 1 1, H 11, L 4 7 1, H 12, L 2 10 1], N 9 [L 0 10 2, L 6 4 1, C 9 2, L 9 1 1, L 3 7 2, C 6 4, C 18 2, C 18 1, L 3 7 2, L 6 4 1, L 7 3 2, L 9 1 1, L 4 8 1, L 1 9 1, R 18 2 0, R 36 1 0], N 9 [L 0 10 2, C 3 10, H 11, H 10, C 0 12, C 0 23, C 2 8, H 12, L 3 7 2, C 6 4, C 0 18, H 10, R 9 6 0, C 4 6, C 9 2, H 12], C 5 4, L 2 7 1, N 12 [C 0 13, C 11 4, C 12 2, C 12 1, C 0 13, C 11 4, C 12 2, C 12 1, C 9 9, C 10 5, C 11 3, L 12 1 1, H 16, C 1 12, R 12 2 0, R 12 1 0], L 3 6 2, L 6 3 1, C 7 2, N 9 [L 0 10 2, L 6 4 1, C 9 2, L 9 1 1, H 10, L 5 5 1, L 2 8 1, C 8 2, L 3 7 2, L 6 4 1, L 7 3 2, L 9 1 1, H 10, L 4 6 1, H 11, L 8 3 1], N 9 [L 0 11 2, L 5 5 1, L 2 8 1, L 4 9 1, R 0 12 3, L 1 10 1, L 4 9 1, H 12, L 3 8 2, L 5 5 1, L 2 8 1, C 8 2, R 9 6 0, L 4 7 1, C 9 2, H 12], L 4 5 1, N 10 [L 0 11 2, L 1 17 1, H 12, H 11, C 0 14, C 5 6, L 2 9 1, H 19, L 3 8 2, L 6 5 2, C 7 4, H 11, R 11 6 0, L 4 7 1, C 9 2, H 19], N 12 [H 13, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 2), (2, 0, 3), (3, 0, 1), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 14, C 11 2, G ⟨4, [0, 1, 3, 7, 13, 14, 15], [0, 1, 3, 6, 7, 14, 15], [(0, 0, 0), (0, 0, 6), (0, 7, 6), (0, 14, 0), (0, 15, 6), (1, 0, 7), (1, 0, 14), (1, 0, 15), (1, 1, 0), (1, 1, 3), (1, 1, 15), (1, 3, 15), (1, 7, 7), (1, 7, 15), (1, 13, 0), (1, 15, 3), (1, 15, 7), (1, 15, 15), (2, 0, 3), (2, 0, 14), (2, 14, 3), (3, 0, 7), (3, 0, 15), (3, 1, 3), (3, 1, 7), (3, 1, 15), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 3, 15), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7), (3, 7, 15), (3, 15, 0), (3, 15, 1), (3, 15, 3), (3, 15, 7), (3, 15, 15)]⟩, R 11 4 0, R 12 2 0, R 12 1 0, H 13, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 3), (2, 0, 2), (2, 0, 3), (3, 0, 1), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 14, R 10 3 0, H 16, H 15, R 12 2 0, R 12 1 0]]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 0 1 3), some (tr4 1 0 0), none, none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := L 3 5 2
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_8 = true := by decide

private def c_9 : BB4Cert := L 6 2 1
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 0 1), some (tr4 1 0 0), none, none⟩ 2 false c_9 = true := by decide

private def c_10 : BB4Cert := L 7 1 1
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 1 0 0), none, none⟩ 2 false c_10 = true := by decide

private def c_11 : BB4Cert := N 8 [L 0 9 2, L 6 3 1, L 7 2 1, L 8 1 1, N 9 [L 0 10 2, L 6 4 1, L 7 3 1, L 3 8 2, C 0 14, L 5 5 1, L 2 8 1, H 10, L 3 7 2, L 6 4 1, L 7 3 1, C 8 2, R 11 6 0, L 4 6 1, C 9 2, H 10], L 5 4 1, L 2 7 1, N 9 [L 0 10 2, L 6 4 1, L 7 3 1, C 22 1, H 10, L 5 5 1, L 2 8 1, C 14 1, L 3 7 2, L 6 4 1, L 7 3 1, C 8 2, H 10, L 4 6 1, H 11, R 14 1 0], L 3 6 2, L 6 3 1, L 7 2 1, L 8 1 1, N 9 [L 0 11 2, L 5 5 1, L 2 8 1, H 10, R 0 14 4, L 1 10 1, L 4 9 1, H 10, L 3 8 2, L 5 5 1, L 2 8 1, H 10, R 11 6 0, L 4 7 1, C 9 2, H 10], L 4 5 1, N 10 [L 0 11 2, L 6 5 1, L 7 4 1, H 13, C 0 16, L 5 6 1, L 2 9 1, H 11, L 3 8 2, L 6 5 1, L 7 4 1, L 8 3 2, R 13 6 0, L 4 7 1, C 9 2, H 11], N 9 [H 10, L 5 5 1, L 2 8 1, R 63 1 0, H 10, L 1 10 1, L 4 9 1, R 14 1 0, H 10, L 5 5 1, L 2 8 1, L 8 3 2, H 10, L 4 7 1, H 11, R 14 1 0]]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 0 0), none, none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := N 8 [L 0 10 2, L 5 4 1, L 2 7 1, N 9 [L 0 10 2, L 6 4 1, H 15, H 10, L 3 7 2, C 6 4, H 24, H 10, L 3 7 2, L 6 4 1, L 7 3 2, H 10, L 4 8 1, L 1 9 1, R 11 12 1, H 10], R 0 12 3, L 1 9 1, L 4 8 1, N 9 [L 0 15 2, L 1 9 1, L 4 10 1, H 10, R 0 12 3, H 23, L 1 13 1, H 12, L 4 8 1, L 1 9 1, H 18, H 10, H 18, L 1 11 1, R 10 9 1, H 12], L 3 7 2, L 5 4 1, L 2 7 1, N 9 [L 0 10 2, L 6 4 1, L 4 9 1, H 10, H 11, L 5 5 1, L 2 8 1, H 14, L 3 7 2, L 6 4 1, L 7 3 2, H 10, C 8 2, L 4 6 1, H 12, H 14], R 9 6 0, L 4 6 1, C 8 2, N 9 [H 11, L 4 6 1, L 2 11 1, H 12, H 28, L 1 15 1, L 4 10 1, H 12, C 8 2, L 4 6 1, L 2 11 1, H 12, H 18, L 4 8 1, R 10 9 1, H 12]]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_12 = true := by decide

private def c_13 : BB4Cert := L 4 4 1
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 1), some (tr4 1 0 0), none, none⟩ 2 false c_13 = true := by decide

private def c_14 : BB4Cert := N 9 [L 0 10 2, L 6 4 1, L 2 12 1, N 10 [L 0 11 2, L 6 5 1, H 16, L 10 1 1, L 3 8 2, L 6 5 1, C 7 4, H 12, L 3 8 2, L 6 5 1, L 7 4 2, L 10 1 1, L 4 9 1, L 1 10 1, H 14, H 12], C 0 14, L 5 5 1, L 2 8 1, N 10 [L 0 11 2, L 6 5 1, R 26 1 0, H 11, H 14, C 5 6, L 2 9 1, H 14, L 3 8 2, L 6 5 1, C 7 4, H 11, H 14, L 4 7 1, R 20 1 0, H 14], L 3 7 2, L 6 4 1, L 7 3 2, N 10 [L 0 11 2, L 6 5 1, H 15, L 10 1 1, C 9 2, L 5 6 1, L 2 9 1, H 11, L 3 8 2, L 6 5 1, L 7 4 2, L 10 1 1, H 12, L 4 7 1, L 8 3 1, H 11], R 11 6 0, L 4 6 1, C 8 2, N 10 [H 12, L 5 6 1, L 2 9 1, H 12, H 14, L 1 11 1, L 4 10 1, H 14, C 9 2, L 5 6 1, L 2 9 1, H 12, H 14, L 4 8 1, R 20 1 0, H 14]]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 2), some (tr4 1 0 0), none, none⟩ 2 false c_14 = true := by decide

private def c_15 : BB4Cert := N 9 [L 0 10 2, L 6 4 1, H 11, H 10, L 3 7 2, C 6 4, H 20, H 10, L 3 7 2, L 6 4 1, L 7 3 2, H 10, L 4 8 1, L 1 9 1, H 20, H 10]
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 0 0)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := L 5 4 1
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 0 1)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := L 2 7 1
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 0 2)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := N 10 [L 0 11 2, L 6 5 1, L 2 11 1, L 10 1 1, L 0 11 2, L 6 5 1, L 4 12 1, C 20 1, L 3 8 2, L 6 5 1, L 7 4 2, L 10 1 1, H 14, L 1 10 1, H 14, R 43 1 0]
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 0 3)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := N 9 [L 0 14 2, L 1 9 1, H 11, H 10, R 0 12 3, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, L 1 13 1, H 12, L 4 8 1, L 1 9 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 10, R 9 6 0, L 1 11 1, C 9 2, H 12]
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 0)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := L 1 9 1
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := L 4 8 1
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 2)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := N 12 [R 0 13 3, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 7), (3, 3), (8, 3), (9, 3), (10, 11), (12, 13), (6, 7), (3, 3), (6, 7), (3, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (11, 12), (4, 4), (7, 8)], [(0, 0, 0), (0, 0, 5), (0, 0, 11), (0, 2, 5), (0, 2, 11), (0, 8, 5), (0, 8, 11), (0, 9, 5), (0, 9, 11), (1, 0, 6), (1, 0, 7), (1, 0, 12), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 1, 10), (1, 2, 6), (1, 2, 12), (1, 5, 3), (1, 5, 10), (1, 6, 0), (1, 6, 7), (1, 7, 0), (1, 7, 7), (1, 8, 6), (1, 8, 12), (1, 9, 6), (1, 9, 12), (1, 11, 3), (1, 11, 10), (1, 13, 3), (1, 13, 10), (2, 0, 3), (2, 0, 9), (2, 0, 10), (2, 4, 2), (2, 4, 3), (2, 4, 9), (2, 4, 10), (2, 10, 2), (2, 10, 3), (2, 10, 9), (2, 10, 10), (2, 12, 2), (2, 12, 3), (2, 12, 9), (2, 12, 10), (3, 1, 8), (3, 2, 6), (3, 2, 12), (3, 4, 3), (3, 4, 10), (3, 6, 1), (3, 6, 8), (3, 7, 1), (3, 7, 8), (3, 8, 0), (3, 8, 6), (3, 8, 12), (3, 9, 0), (3, 9, 6), (3, 9, 12), (3, 10, 3), (3, 10, 10), (3, 12, 3), (3, 12, 10)]⟩, H 33, C 18 1, R 0 13 3, R 11 4 0, R 12 2 0, R 12 1 0, R 9 9 0, R 10 5 0, R 11 3 0, L 23 1 1, H 16, R 1 12 4, R 12 2 0, R 12 1 0]
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 3)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := N 9 [L 0 10 2, L 6 4 1, H 11, H 10, C 0 14, L 5 5 1, L 2 8 1, L 3 8 2, L 3 7 2, L 6 4 1, L 7 3 2, H 10, R 11 6 0, L 4 6 1, C 9 2, C 8 2]
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 0 0)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := L 5 4 1
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 0 1)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := L 2 7 1
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 0 2)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := N 10 [L 0 11 2, L 6 5 1, L 2 11 1, L 10 1 1, H 11, L 5 6 1, L 2 9 1, C 9 2, L 3 8 2, L 6 5 1, L 7 4 2, L 10 1 1, H 11, L 4 7 1, H 12, L 8 3 1]
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 0 3)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := N 9 [L 0 12 2, L 4 6 1, H 13, L 4 10 1, R 0 12 3, L 5 9 2, L 4 10 1, H 12, L 3 9 2, L 4 6 1, L 7 5 3, C 8 2, R 9 6 0, L 4 8 1, C 9 2, H 12]
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := L 4 6 1
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := N 10 [L 0 12 2, L 5 6 1, L 2 9 1, H 25, R 0 14 3, L 1 11 1, L 4 10 1, H 19, L 3 9 2, L 5 6 1, L 2 9 1, H 14, R 11 6 0, L 4 8 1, C 9 2, H 19]
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 2)⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := N 12 [H 13, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 2), (2, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 14, C 11 2, G ⟨4, [0, 1, 3, 7, 13, 14, 15], [0, 1, 3, 6, 7, 14, 15], [(0, 0, 0), (0, 0, 6), (0, 7, 6), (0, 14, 0), (0, 15, 6), (1, 0, 7), (1, 0, 14), (1, 0, 15), (1, 1, 0), (1, 1, 3), (1, 1, 15), (1, 3, 15), (1, 7, 7), (1, 7, 15), (1, 13, 0), (1, 15, 3), (1, 15, 7), (1, 15, 15), (2, 0, 3), (2, 0, 14), (2, 14, 3), (3, 1, 7), (3, 1, 15), (3, 3, 3), (3, 3, 7), (3, 3, 15), (3, 7, 1), (3, 7, 3), (3, 7, 7), (3, 7, 15), (3, 15, 0), (3, 15, 1), (3, 15, 3), (3, 15, 7), (3, 15, 15)]⟩, R 11 4 0, R 12 2 0, R 12 1 0, H 13, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 3), (2, 0, 2), (2, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 14, R 10 3 0, H 16, H 15, R 12 2 0, R 12 1 0]
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 3)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := N 8 [c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27, c_28, c_29, c_30]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, none⟩ 3 false c_31 = true := by
  unfold c_31
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_nil)))))))))))))))))

def cert : BB4Cert := N 7 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_31]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), none, some (tr4 1 0 0), none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_8_8_9
