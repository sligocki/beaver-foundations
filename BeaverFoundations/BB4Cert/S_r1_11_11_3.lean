import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r1_11_11_3

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 5 3
private theorem ok_0 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 0 0), some (tr4 0 0 3)⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := L 1 4 2
private theorem ok_1 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 0 1), some (tr4 0 0 3)⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := L 4 2 1
private theorem ok_2 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 0 2), some (tr4 0 0 3)⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := L 4 1 1
private theorem ok_3 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 0 3), some (tr4 0 0 3)⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := N 6 [C 0 7, C 1 6, N 9 [C 0 10, C 1 9, C 7 3, C 0 11, C 0 10, C 1 9, C 7 3, C 0 11, C 5 5, H 11, L 7 3 1, C 8 2, R 0 10 0, H 17, C 2 8, R 0 11 0], C 0 8, C 0 7, C 1 6, N 9 [C 0 10, C 1 9, C 7 3, C 0 11, C 0 10, C 1 9, C 7 3, C 0 11, C 5 5, H 11, L 7 3 1, C 8 2, R 0 10 0, H 17, C 2 8, R 0 11 0], C 0 8, C 5 2, N 8 [H 9, C 6 3, H 12, C 0 11, R 0 9 0, R 1 8 1, H 11, R 0 10 0, H 9, L 6 3 1, H 12, C 3 6, R 0 9 0, L 21 5 2, C 7 7, R 0 10 0], N 9 [H 12, L 1 9 2, L 7 3 1, C 4 6, C 0 11, C 6 4, H 10, C 0 12, L 5 5 2, H 11, L 7 3 1, C 8 2, R 0 11 0, H 11, H 10, C 0 13], N 8 [C 0 9, C 1 8, C 7 3, C 0 10, C 0 9, C 1 8, C 7 3, C 0 10, C 5 4, H 10, L 7 3 2, C 7 2, R 0 9 0, H 16, C 2 7, R 0 10 0], R 0 7 0, N 14 [H 15, C 6 9, H 18, C 0 17, R 0 15 0, R 1 14 1, H 17, R 0 16 0, H 15, C 15 14, H 18, C 3 12, R 0 15 0, C 15 14, C 8 7, R 0 16 0], C 2 5, R 0 8 0]
private theorem ok_4 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := N 6 [N 7 [C 0 8, C 1 7, H 10, C 1 8, C 0 8, C 1 7, H 10, C 1 8, H 9, C 5 3, H 10, H 9, R 0 8 0, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, C 2 6, R 1 8 1], N 7 [C 0 8, C 1 7, C 7 3, C 1 8, C 0 8, C 1 7, C 7 3, C 1 8, C 7 2, C 5 3, L 7 3 1, C 7 2, R 0 8 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 2 6, R 1 8 1], N 10 [C 0 11, C 1 10, C 8 3, C 1 11, C 0 11, C 1 10, C 8 3, C 1 11, C 10 2, C 5 6, L 8 3 1, C 9 2, C 2 17, L 1 15 2, C 2 9, C 2 17], C 1 8, R 0 7 0, R 1 6 1, N 9 [R 0 10 0, R 1 24 1, C 2 8, R 1 10 1, R 0 10 0, R 1 9 1, R 7 3 1, R 1 10 1, C 9 2, R 5 5 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 8 2, R 0 10 0, R 6 15 0, R 2 8 2, R 1 10 1], R 1 7 1, N 7 [C 5 4, L 1 7 2, H 10, C 4 4, C 0 9, H 8, H 10, C 1 9, H 9, L 5 3 2, H 10, H 9, R 0 9 0, H 8, C 6 2, C 1 10], N 7 [C 5 4, L 1 7 2, L 7 3 1, C 4 4, H 8, C 1 8, C 5 4, C 1 9, C 7 2, L 5 3 2, L 7 3 1, C 7 2, H 8, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 6 2, C 1 10], N 10 [L 5 7 2, L 1 10 2, L 8 3 1, L 4 7 3, H 11, C 1 12, C 7 4, C 3 8, C 10 2, L 5 6 2, L 8 3 1, C 9 2, H 11, L 1 19 4, L 6 5 1, L 1 13 2], C 3 4, R 0 7 0, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (9, 10), (6, 6), (4, 5), (6, 6), (4, 5), (6, 6)], [(0, 0, 0), (1, 0, 0), (1, 0, 2), (1, 0, 7), (1, 0, 9), (1, 3, 0), (1, 3, 2), (1, 3, 7), (1, 3, 9), (2, 1, 0), (2, 1, 1), (2, 1, 4), (2, 1, 5), (2, 4, 0), (2, 4, 1), (2, 4, 4), (2, 4, 5), (3, 0, 3), (3, 0, 4), (3, 0, 8), (3, 0, 10), (3, 1, 5), (3, 3, 3), (3, 3, 8), (3, 3, 10), (3, 4, 5)]⟩, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (1, 0, 0), (1, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, R 1 7 1]
private theorem ok_5 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 1 1), some (tr4 0 0 3)⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 7 [N 11 [C 0 12, C 1 11, C 0 15, C 0 16, C 0 12, C 1 11, C 0 15, C 0 16, H 13, C 9 3, C 5 7, C 0 14, R 0 12 0, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, C 2 10, R 0 16 0], L 1 7 2, L 5 3 1, C 4 4, N 8 [C 0 9, C 1 8, C 0 12, C 0 13, C 0 9, C 1 8, C 0 12, C 0 13, H 10, R 0 11 0, C 5 4, C 0 11, R 0 9 0, H 18, C 2 7, R 0 13 0], N 8 [C 0 9, C 1 8, C 1 11, C 1 12, C 0 9, C 1 8, C 1 11, C 1 12, C 8 2, R 1 10 1, C 5 4, C 1 10, R 0 9 0, R 1 18 1, C 2 7, R 1 12 1], C 8 3, C 9 4, N 9 [H 13, L 1 9 2, L 5 5 1, C 4 6, H 10, C 1 10, C 10 5, C 11 6, C 8 2, H 12, L 5 5 1, C 6 4, H 10, H 34, H 11, R 12 6 0], N 10 [C 8 4, L 1 10 2, L 5 6 1, L 4 7 2, H 11, C 1 12, C 7 4, C 3 8, C 10 2, L 8 3 2, L 5 6 1, L 6 5 2, H 11, L 16 13 1, C 9 2, L 3 9 1], L 5 3 1, C 6 2, N 8 [C 0 10, H 9, R 0 10 0, R 0 14 0, R 0 9 0, R 1 8 1, R 0 12 0, R 0 13 0, H 11, H 9, C 7 2, C 3 6, R 0 9 0, R 0 21 0, H 17, R 0 13 0], N 8 [H 9, C 1 9, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 0 9 0, R 1 8 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 9, L 8 5 1, C 7 2, C 3 6, R 0 9 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩], G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (1, 0, 0), (1, 0, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, R 10 4 0]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 1 2), some (tr4 0 0 3)⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := C 7 1
private theorem ok_7 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 0 0 3)⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := L 0 7 3
private theorem ok_8 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := L 1 6 2
private theorem ok_9 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 1), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := L 4 4 1
private theorem ok_10 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := L 4 3 1
private theorem ok_11 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := C 0 9
private theorem ok_12 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := N 8 [H 9, C 1 9, C 1 14, C 1 12, R 0 9 1, H 13, H 11, R 1 11 2, H 9, C 1 10, C 1 16, C 3 6, H 14, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (9, 10), (6, 6), (11, 12), (6, 6), (13, 14), (6, 6), (7, 8), (15, 10), (7, 8), (15, 10), (13, 14)], [(0, 0, 0), (0, 0, 9), (0, 0, 15), (1, 0, 0), (1, 0, 2), (1, 0, 5), (1, 0, 7), (1, 0, 9), (1, 0, 12), (1, 0, 14), (1, 0, 15), (1, 3, 0), (1, 3, 2), (1, 3, 7), (1, 3, 9), (1, 3, 15), (1, 5, 0), (1, 5, 2), (1, 5, 7), (1, 5, 9), (1, 5, 15), (2, 1, 0), (2, 1, 1), (2, 1, 4), (2, 1, 5), (2, 1, 11), (2, 1, 12), (2, 1, 13), (2, 1, 14), (2, 4, 0), (2, 4, 1), (2, 4, 4), (2, 4, 5), (2, 4, 11), (2, 4, 12), (2, 4, 13), (2, 4, 14), (3, 0, 3), (3, 0, 4), (3, 0, 8), (3, 0, 10), (3, 0, 11), (3, 0, 13), (3, 1, 5), (3, 1, 12), (3, 1, 14), (3, 3, 3), (3, 3, 8), (3, 3, 10), (3, 4, 5), (3, 4, 12), (3, 4, 14), (3, 5, 3), (3, 5, 8), (3, 5, 10)]⟩, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 10]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 11 [H 15, L 1 11 2, L 7 5 1, C 4 8, H 12, C 1 17, C 12 5, C 13 8, C 12 7, C 10 4, L 7 5 1, C 8 4, H 12, H 15, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 23]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := C 11 3
private theorem ok_15 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := C 5 2
private theorem ok_16 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := N 8 [H 9, L 6 3 1, L 4 7 1, L 3 6 1, R 0 13 1, H 15, H 11, H 16, H 9, L 6 3 1, L 4 7 1, L 3 6 1, H 18, L 15 10 1, L 3 8 1, H 10]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := L 4 4 1
private theorem ok_18 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := L 4 3 1
private theorem ok_19 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := N 14 [H 17, H 24, F ⟨[(0, 1), (2, 3), (3, 4), (3, 3), (5, 3), (3, 6), (7, 3), (3, 4)], [(0, 1), (2, 3), (4, 5), (6, 6), (6, 6), (7, 8), (6, 6), (9, 10), (6, 6), (6, 6), (11, 12), (13, 14), (6, 6), (6, 6), (15, 16), (9, 10), (6, 6)], [(0, 0, 0), (0, 0, 7), (0, 0, 15), (0, 1, 2), (0, 1, 11), (0, 2, 8), (0, 2, 16), (0, 4, 0), (0, 4, 7), (0, 4, 15), (0, 6, 2), (0, 6, 11), (0, 7, 8), (0, 7, 16), (1, 0, 0), (1, 0, 5), (1, 0, 14), (1, 2, 1), (1, 2, 10), (1, 5, 0), (1, 5, 5), (1, 5, 14), (1, 7, 1), (1, 7, 10), (2, 1, 0), (2, 1, 9), (2, 6, 0), (2, 6, 9), (3, 0, 3), (3, 0, 4), (3, 0, 12), (3, 0, 13), (3, 4, 4), (3, 4, 13), (3, 5, 3), (3, 5, 12)]⟩, G ⟨4, [0, 1, 2, 5, 10], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 10), (0, 0, 11), (0, 1, 2), (0, 1, 10), (0, 2, 11), (0, 5, 0), (0, 5, 2), (0, 5, 10), (0, 10, 11), (1, 0, 0), (1, 0, 5), (1, 2, 1), (1, 2, 5), (1, 10, 0), (1, 10, 1), (1, 10, 5), (2, 1, 0), (2, 5, 0), (3, 0, 3), (3, 0, 4), (3, 1, 4), (3, 2, 3), (3, 5, 4), (3, 10, 3)]⟩, R 7 9 0, R 6 9 0, H 15, H 21, C 14 4, H 16, H 23, L 15 14 1, R 7 9 0, R 6 9 0, H 15, L 16 11 1]
private theorem ok_20 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := N 8 [H 9, L 13 7 1, L 19 7 1, L 9 7 1, R 0 9 1, H 13, H 11, H 17, H 9, L 15 7 1, L 25 7 1, L 9 7 1, H 14, L 13 7 1, L 11 7 1, H 10]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := L 2 5 1
private theorem ok_22 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := N 8 [H 11, L 1 8 2, L 3 11 1, L 4 5 2, C 0 11, C 14 3, H 9, C 3 6, L 3 9 1, H 10, L 3 11 1, L 3 10 1, R 9 12 0, R 15 3 0, H 9, L 3 7 1]
private theorem ok_23 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := N 6 [c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23]
private theorem ok_24 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_24 = true := by
  unfold c_24
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_nil)))))))))))))))))

private def c_25 : BB4Cert := N 6 [N 7 [L 0 8 3, L 1 7 2, L 4 5 1, L 4 4 1, C 0 12, L 1 7 2, L 4 5 1, C 4 4, H 9, L 5 3 2, L 4 5 1, L 4 4 1, H 17, L 3 8 1, L 2 6 1, H 9], N 7 [L 0 8 3, L 1 7 2, L 4 5 1, L 4 4 1, C 0 12, L 1 7 2, L 4 5 1, C 4 4, C 7 2, L 5 3 2, L 4 5 1, L 4 4 1, H 18, L 3 8 1, L 2 6 1, L 3 8 1], L 4 5 1, L 3 4 1, N 8 [R 0 9 1, L 1 13 2, H 16, R 0 12 1, R 0 9 1, R 1 8 2, H 13, R 0 12 1, C 7 2, R 0 11 1, H 16, H 12, H 15, R 0 19 1, R 2 7 3, R 0 16 1], N 13 [R 5 10 0, L 23 15 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 14, R 7 8 0, R 6 8 0, L 23 9 1, C 13 2, R 5 12 0, L 13 17 1, L 13 6 1, H 14, R 7 8 0, R 6 8 0, L 15 10 1], N 9 [R 13 5 0, L 1 9 2, R 21 5 0, L 4 6 2, H 10, C 1 12, R 11 5 0, L 3 7 1, C 9 2, R 13 5 0, R 17 5 0, R 15 5 0, H 10, L 16 14 1, R 11 5 0, L 3 8 1], N 12 [H 13, L 1 13 2, L 14 7 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 13, R 1 13 2, R 13 3 0, R 17 3 1, H 13, L 13 5 2, C 3 11, L 3 10 2, H 13, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 13 3 0, R 16 3 1], N 7 [C 5 4, L 1 7 2, L 4 5 1, L 4 4 1, H 10, H 8, H 10, L 3 5 1, H 9, L 5 3 2, L 4 5 1, L 4 4 1, H 10, H 8, C 6 2, L 3 6 1], N 7 [C 5 4, L 1 7 2, L 4 5 1, L 4 4 1, H 8, C 1 12, C 5 4, L 3 5 1, C 7 2, L 5 3 2, L 4 5 1, L 4 4 1, H 8, L 17 10 1, C 6 2, L 3 6 1], L 4 5 1, L 3 4 1, N 8 [H 15, L 1 23 2, L 2 32 3, G ⟨7, [0, 1, 3, 6, 13, 27, 54, 91, 109], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 18, 19, 20, 21, 36, 37, 40, 41, 72, 73, 82, 83], [(0, 0, 0), (0, 3, 2), (0, 3, 4), (0, 3, 36), (0, 27, 0), (0, 27, 4), (0, 27, 20), (0, 27, 36), (0, 91, 0), (0, 91, 2), (0, 91, 4), (0, 91, 20), (0, 91, 36), (1, 0, 0), (1, 0, 10), (1, 0, 18), (1, 1, 3), (1, 1, 19), (1, 1, 83), (1, 6, 1), (1, 6, 2), (1, 6, 18), (1, 6, 82), (1, 13, 3), (1, 13, 11), (1, 13, 19), (1, 13, 83), (1, 54, 0), (1, 54, 1), (1, 54, 2), (1, 54, 10), (1, 54, 18), (1, 54, 82), (1, 109, 3), (1, 109, 11), (1, 109, 19), (1, 109, 83), (2, 1, 0), (2, 1, 5), (2, 1, 9), (2, 1, 73), (2, 13, 1), (2, 13, 9), (2, 13, 41), (2, 13, 73), (2, 109, 0), (2, 109, 1), (2, 109, 5), (2, 109, 9), (2, 109, 41), (2, 109, 73), (3, 0, 3), (3, 0, 4), (3, 0, 5), (3, 0, 8), (3, 0, 37), (3, 0, 72), (3, 3, 0), (3, 3, 8), (3, 3, 40), (3, 3, 72), (3, 6, 5), (3, 6, 21), (3, 6, 37), (3, 27, 0), (3, 27, 4), (3, 27, 8), (3, 27, 40), (3, 27, 72), (3, 54, 3), (3, 54, 5), (3, 54, 21), (3, 54, 37), (3, 91, 0), (3, 91, 4), (3, 91, 8), (3, 91, 40), (3, 91, 72)]⟩, R 0 9 1, R 1 8 2, H 13, L 34 13 1, C 7 2, H 22, H 18, L 3 8 2, H 15, R 76 9 0, R 6 7 0, L 12 12 1], L 13 8 1, L 3 6 1, N 8 [H 9, L 1 9 2, L 3 15 1, L 3 6 1, H 9, R 1 10 2, C 12 3, L 3 9 1, H 9, L 3 11 1, L 3 8 1, L 3 6 1, H 9, L 14 12 1, R 16 3 0, L 3 8 1]]
private theorem ok_25 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 0 1), some (tr4 0 0 3)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := L 4 2 1
private theorem ok_26 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 0 2), some (tr4 0 0 3)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := L 4 1 1
private theorem ok_27 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 0 3), some (tr4 0 0 3)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := N 6 [R 0 7 0, N 14 [H 15, C 6 9, C 2 14, L 27 13 1, R 0 15 1, L 37 13 1, H 17, L 53 13 1, H 15, L 6 9 1, L 2 14 1, L 15 13 2, L 39 13 1, L 31 13 1, R 8 7 3, L 41 13 1], C 2 5, R 0 8 0, R 0 7 0, R 1 6 1, N 9 [R 0 11 0, C 6 4, H 10, R 0 12 0, R 0 10 0, R 1 9 1, R 7 3 1, R 0 11 0, H 13, H 11, H 10, R 3 7 1, R 0 10 0, H 23, H 16, R 0 11 0], R 0 8 0, C 5 2, N 8 [H 9, L 10 3 1, H 13, C 9 13, R 0 9 0, R 1 8 1, H 11, R 0 10 0, H 9, L 10 3 1, H 13, L 15 13 2, R 0 9 0, L 31 17 1, L 26 15 1, R 0 10 0], L 2 5 1, N 8 [C 0 11, C 3 7, H 9, C 9 13, R 0 9 0, R 1 8 1, R 7 3 0, R 0 10 0, L 9 5 1, L 3 7 2, H 9, H 14, R 0 9 0, H 26, H 23, R 0 10 0], R 0 7 0, N 14 [H 15, R 6 9 1, C 2 22, R 0 17 0, R 0 15 0, R 1 14 1, H 17, R 0 16 0, H 15, R 15 14 1, L 126 65 1, R 3 12 1, R 0 15 0, R 15 14 3, R 8 7 3, R 0 16 0], R 2 5 2, R 0 8 0]
private theorem ok_28 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 1 0), some (tr4 0 0 3)⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := N 6 [N 7 [C 0 9, H 8, C 0 9, L 8 5 2, R 0 8 0, R 1 7 1, H 10, L 17 5 1, H 10, H 8, H 15, C 3 5, R 0 8 0, L 11 5 1, L 8 5 1, L 13 5 1], N 7 [H 8, C 1 8, C 1 8, L 8 5 2, R 0 8 0, R 1 7 1, R 7 3 0, L 17 5 1, H 8, L 8 3 1, L 1 8 2, C 3 5, R 0 8 0, L 11 5 1, L 8 5 1, L 13 5 1], N 11 [H 12, C 1 12, C 8 4, L 12 5 2, C 2 19, C 6 12, R 9 3 1, L 21 5 1, H 12, L 7 7 1, L 8 4 1, C 3 9, C 6 14, L 15 5 1, L 12 5 1, L 17 5 1], L 7 5 1, R 0 7 0, R 1 6 1, N 9 [H 10, C 1 12, C 6 4, L 11 5 1, R 0 10 0, R 1 9 1, R 7 3 1, L 21 5 1, H 10, R 16 7 0, R 6 5 0, L 11 5 1, R 0 10 0, L 15 5 1, L 13 5 1, L 17 5 1], L 17 5 1, N 7 [L 0 9 3, H 8, H 10, L 8 5 2, R 0 9 0, H 8, H 10, L 13 5 1, H 10, H 8, H 10, L 3 5 2, R 0 9 0, H 8, C 6 2, L 9 5 1], N 7 [H 8, L 1 8 2, L 7 7 1, L 8 5 2, H 8, R 1 8 1, C 5 4, L 13 5 1, H 8, L 8 3 1, L 7 7 1, L 3 5 2, H 8, L 13 5 1, C 6 2, L 9 5 1], N 11 [H 12, L 1 12 2, L 8 4 1, L 12 5 2, H 12, R 1 14 3, L 2 11 1, L 6 10 1, H 12, L 7 7 1, L 8 4 1, L 3 9 2, H 12, L 21 5 1, L 6 6 1, L 13 5 1], L 7 5 1, R 0 7 0, L 11 5 1, L 9 5 1, L 13 5 1]
private theorem ok_29 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 0 0 3)⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := L 2 3 1
private theorem ok_30 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 1 2), some (tr4 0 0 3)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := R 9 1 0
private theorem ok_31 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, some (tr4 1 1 3), some (tr4 0 0 3)⟩ 3 false c_31 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_31]
theorem ok : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, none, some (tr4 0 0 3)⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r1_11_11_3
