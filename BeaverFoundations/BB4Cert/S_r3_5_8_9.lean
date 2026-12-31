import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_5_8_9

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1)]⟩
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 0 0), none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := L 5 7 1
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 0 1), none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := L 5 6 1
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 0 2), none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := N 9 [L 0 10 3, L 5 8 1, L 5 7 1, L 9 1 1, C 5 6, C 10 11, L 5 7 1, N 11 [R 15 1 0, C 5 10, L 5 9 1, C 15 1, H 12, C 15 1, C 13 1, C 13 1, C 5 8, C 19 1, L 5 9 1, C 10 2, H 12, C 1 18, H 15, R 13 1 0], L 5 6 1, L 7 3 2, L 5 7 1, L 9 1 1, L 3 7 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0)]⟩, N 11 [L 0 19 3, L 5 10 1, L 5 9 1, L 9 3 2, C 0 15, C 6 6, C 8 4, H 12, L 5 8 1, L 7 5 2, L 5 9 1, H 14, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 2), (3, 0, 0), (3, 1, 0), (3, 2, 0), (3, 3, 0)]⟩, L 5 7 1, H 13, H 12], N 11 [H 12, L 5 7 1, L 5 11 1, R 23 1 0, H 12, R 15 1 0, R 13 1 0, R 13 1 0, H 12, L 5 7 1, L 5 11 1, L 12 3 1, H 12, L 4 9 1, H 15, R 13 1 0]]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 0 3), none, none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := N 9 [R 0 13 1, C 5 8, L 5 7 1, N 10 [L 0 11 3, L 5 9 1, L 5 8 1, L 10 1 1, C 0 18, C 0 13, C 5 8, H 12, L 5 7 1, C 0 22, L 5 8 1, L 10 1 1, C 3 8, R 0 13 1, L 9 3 1, H 12], C 0 11, C 0 13, C 0 11, N 10 [C 0 11, H 19, H 18, H 11, C 0 11, H 19, H 18, H 11, H 17, C 0 13, C 5 8, H 11, H 24, C 1 10, C 9 3, H 11], C 5 6, C 0 15, L 5 7 1, N 10 [R 0 19 1, L 5 9 1, L 5 8 1, L 10 1 1, C 9 2, C 0 19, C 0 15, H 11, L 5 7 1, C 7 4, L 5 8 1, L 10 1 1, H 12, C 5 6, R 0 15 1, H 11], G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1)]⟩, C 1 14, R 0 11 1, N 10 [H 12, C 0 14, C 0 12, H 12, R 0 11 1, H 19, C 2 9, H 11, C 9 2, H 15, H 13, H 12, F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 5)], [(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 8), (9, 10), (4, 4), (4, 11), (9, 10)], [(0, 0, 0), (0, 0, 3), (0, 0, 7), (0, 0, 10), (0, 1, 2), (0, 3, 0), (0, 3, 3), (0, 3, 7), (0, 3, 10), (0, 5, 2), (0, 7, 0), (0, 7, 3), (0, 7, 7), (0, 7, 10), (1, 0, 5), (1, 0, 6), (1, 0, 8), (1, 0, 9), (1, 0, 11), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 1, 10), (1, 3, 1), (1, 3, 5), (1, 3, 8), (1, 3, 11), (1, 5, 0), (1, 5, 3), (1, 5, 7), (1, 5, 10), (1, 7, 1), (1, 7, 5), (1, 7, 8), (1, 7, 11), (2, 0, 5), (2, 0, 8), (2, 0, 11), (2, 2, 0), (2, 6, 0), (3, 1, 1), (3, 1, 5), (3, 1, 8), (3, 1, 11), (3, 5, 1), (3, 5, 5), (3, 5, 8), (3, 5, 11)]⟩, C 4 18, R 9 3 0, H 11]]
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 1 0), none, none⟩ 2 false c_4 = true := by decide

private def c_5 : BB4Cert := C 9 10
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 1 1), none, none⟩ 2 false c_5 = true := by decide

private def c_6 : BB4Cert := C 9 7
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 1 2), none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := N 9 [N 13 [R 0 14 1, R 0 22 1, C 2 12, C 0 17, R 0 14 1, R 0 22 1, R 0 21 1, R 13 1 0, R 0 20 1, R 11 3 0, R 0 26 1, R 7 11 0, R 0 29 1, R 1 13 2, H 15, R 13 1 0], C 5 8, L 5 7 1, N 10 [L 0 11 3, L 5 9 1, L 5 8 1, L 10 1 1, C 0 18, C 13 9, C 5 8, C 13 1, L 5 7 1, C 17 3, L 5 8 1, L 10 1 1, C 3 8, R 1 13 2, H 12, R 15 1 0], N 10 [C 0 11, C 0 19, C 0 18, H 11, C 0 11, C 0 19, C 0 18, H 11, C 0 17, H 13, C 5 8, H 11, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 0, 7), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 1, 7), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 2), (0, 7, 3), (0, 7, 7), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 0), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 2, 0), (2, 6, 0), (3, 0, 1), (3, 0, 3), (3, 0, 7)]⟩, C 1 10, H 14, H 11], N 13 [C 0 14, C 14 8, C 14 8, C 13 1, C 0 14, C 14 8, C 14 8, C 13 1, C 14 8, C 11 3, C 5 11, L 13 1 1, C 25 8, C 1 13, H 15, R 13 1 0], N 11 [C 0 12, C 13 7, C 12 7, C 11 1, C 0 12, C 13 7, C 12 7, C 11 1, C 12 7, C 10 3, C 5 9, L 11 1 1, C 23 7, C 1 11, H 13, R 11 1 0], N 11 [C 0 12, C 10 9, C 10 8, C 11 1, C 0 12, C 10 9, C 10 8, C 11 1, C 10 7, C 11 3, C 5 9, L 11 1 1, C 9 14, C 1 11, H 13, R 11 1 0], C 5 6, N 15 [C 0 16, C 10 11, C 10 10, C 15 1, C 0 16, C 10 11, C 10 10, C 15 1, C 10 9, C 13 3, C 5 13, L 15 1 1, C 7 20, C 1 15, H 17, R 15 1 0], L 5 7 1, N 10 [R 0 20 1, L 5 9 1, L 5 8 1, L 10 1 1, H 11, C 11 13, C 11 10, C 9 2, L 5 7 1, C 7 4, L 5 8 1, L 10 1 1, H 11, C 5 6, H 17, L 9 3 1], N 10 [C 0 12, H 14, H 12, C 3 22, R 0 11 1, H 34, C 2 9, H 11, C 5 8, C 6 21, C 8 17, C 9 2, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 1, 7), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 2), (0, 7, 3), (0, 7, 7), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 0), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 2, 0), (2, 6, 0), (3, 0, 1), (3, 0, 3), (3, 0, 7)]⟩, C 4 18, H 14, H 11], C 1 14, N 11 [H 26, C 1 11, H 13, H 15, R 0 12 1, H 21, H 20, R 11 1 0, C 3 9, R 10 3 0, H 13, H 17, H 26, R 1 11 2, H 13, R 11 1 0], N 11 [H 12, C 12 13, H 15, C 10 2, R 0 12 1, R 10 9 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 11 1 0, H 12, C 5 7, R 10 3 0, R 9 3 0, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (0, 7, 0), (0, 7, 2), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 2, 0), (2, 6, 0), (3, 0, 1), (3, 0, 3), (3, 0, 7), (3, 1, 0), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 0), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 13, R 11 1 0]]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 1 3), none, none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := L 5 5 1
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_8 = true := by decide

private def c_9 : BB4Cert := C 7 2
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 0 1), none, none⟩ 2 false c_9 = true := by decide

private def c_10 : BB4Cert := L 5 6 1
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 0 2), none, none⟩ 2 false c_10 = true := by decide

private def c_11 : BB4Cert := N 9 [N 14 [L 0 15 3, L 5 13 1, L 5 12 1, L 0 16 3, L 5 11 1, C 7 8, L 5 12 1, C 9 6, L 5 11 1, L 7 8 2, L 5 12 1, L 9 6 2, L 3 12 2, C 11 4, H 18, C 13 2], L 5 8 1, L 5 7 1, L 9 1 1, N 10 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0)]⟩, L 5 9 1, L 5 8 1, C 5 8, C 0 13, C 11 14, C 11 11, H 11, L 5 7 1, C 7 4, L 5 8 1, C 9 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0)]⟩, C 5 6, H 12, H 11], C 6 4, C 8 2, N 10 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0)]⟩, L 5 9 1, L 5 8 1, C 17 1, H 11, C 11 14, C 11 11, C 13 1, L 5 7 1, C 7 4, L 5 8 1, C 9 2, H 11, C 5 6, C 10 2, R 13 1 0], L 5 6 1, L 7 3 2, L 5 7 1, L 9 1 1, N 10 [L 0 12 3, L 6 5 1, L 8 3 1, H 11, R 0 13 1, R 11 14 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0)]⟩, H 11, L 5 8 1, L 6 5 1, L 8 3 1, H 11, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0)]⟩, L 4 7 1, H 12, H 11], L 5 5 1, N 11 [H 18, L 5 10 1, L 5 9 1, H 14, H 12, C 6 6, C 8 4, H 17, L 5 8 1, L 7 5 2, L 5 9 1, L 9 3 2, H 12, L 5 7 1, C 10 2, H 17], N 10 [H 11, L 6 5 1, L 8 3 1, R 30 1 0, H 11, R 11 14 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0), (3, 1, 1)]⟩, R 13 1 0, H 11, L 6 5 1, L 8 3 1, L 9 3 2, H 11, L 4 7 1, C 10 2, R 13 1 0]]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 0 3), none, none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := N 9 [L 0 11 3, C 3 10, C 3 8, N 10 [L 0 11 3, L 5 9 1, L 5 8 1, H 11, C 0 18, C 25 9, C 5 8, H 11, L 5 7 1, C 3 10, L 5 8 1, H 11, C 3 8, R 1 28 2, H 13, H 11], R 0 11 1, R 24 8 1, R 2 22 3, N 10 [R 11 15 2, C 1 10, H 21, H 11, R 0 11 1, H 19, H 18, H 11, C 3 8, H 28, L 5 11 2, H 11, H 24, R 1 10 2, R 9 3 0, H 11], L 5 7 1, C 6 4, C 8 2, N 10 [R 7 25 0, L 5 9 1, L 5 8 1, H 11, H 12, C 6 25, C 8 19, H 13, L 5 7 1, C 7 4, L 5 8 1, H 11, C 9 2, C 5 6, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 1), (2, 3, 3), (3, 0, 3), (3, 1, 3), (3, 2, 3), (3, 3, 3)]⟩, H 13], G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1)]⟩, C 4 6, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, N 10 [H 12, H 16, C 17 10, H 13, R 0 11 1, H 19, R 11 13 4, H 11, C 9 2, C 5 6, H 13, H 13, H 28, C 15 8, R 9 3 0, H 11]]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 0), none, none⟩ 2 false c_12 = true := by decide

private def c_13 : BB4Cert := C 5 4
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 1), none, none⟩ 2 false c_13 = true := by decide

private def c_14 : BB4Cert := L 0 15 4
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_14 = true := by decide

private def c_15 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_15 = true := by decide

private def c_16 : BB4Cert := L 13 12 2
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_16 = true := by decide

private def c_17 : BB4Cert := N 13 [H 15, H 19, H 17, H 15, R 9 9 0, H 18, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 5, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 5), (1, 3, 7), (1, 7, 3), (1, 7, 7), (2, 0, 2), (2, 0, 3), (2, 0, 6), (2, 0, 7), (2, 1, 1), (2, 1, 3), (2, 1, 5), (2, 1, 7), (2, 2, 0), (2, 2, 2), (2, 2, 6), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 5), (2, 3, 6), (2, 3, 7), (2, 6, 2), (2, 6, 6), (2, 7, 0), (2, 7, 1), (2, 7, 2), (2, 7, 3), (2, 7, 5), (2, 7, 6), (2, 7, 7), (3, 0, 5), (3, 1, 5), (3, 3, 5), (3, 7, 5)]⟩, H 14, H 15, H 25, L 5 16 3, H 15, G ⟨3, [0, 1, 2, 3, 7], [0, 1, 2, 3, 5, 6, 7], [(0, 0, 0), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 5), (1, 3, 7), (1, 7, 1), (1, 7, 3), (1, 7, 5), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 1, 1), (2, 1, 3), (2, 1, 5), (2, 1, 7), (2, 2, 0), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 5), (2, 3, 6), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 2), (2, 7, 3), (2, 7, 5), (2, 7, 6), (2, 7, 7), (3, 0, 5), (3, 1, 5), (3, 3, 5), (3, 7, 5)]⟩, H 18, H 19, H 14]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := R 0 14 1
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_18 = true := by decide

private def c_19 : BB4Cert := R 10 5 0
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_19 = true := by decide

private def c_20 : BB4Cert := R 10 3 0
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_20 = true := by decide

private def c_21 : BB4Cert := N 13 [G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 3), (0, 1, 0), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 3), (0, 3, 0), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, C 14 13, H 14, R 0 14 1, R 9 11 0, R 9 10 0, H 14, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, R 10 5 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, H 14, R 8 16 0, R 1 13 2, R 11 3 1, H 14]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_22 = true := by decide

private def c_23 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_23 = true := by decide

private def c_24 : BB4Cert := R 8 5 0
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_24 = true := by decide

private def c_25 : BB4Cert := N 13 [H 15, H 19, H 17, H 15, H 15, R 9 7 0, R 9 5 0, H 16, H 15, G ⟨3, [0, 1, 2, 3, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 2), (0, 1, 3), (0, 3, 3), (0, 7, 3), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 7), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 1, 1), (2, 1, 3), (2, 1, 7), (2, 2, 0), (2, 3, 0), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 0, 7), (3, 1, 7), (3, 3, 7), (3, 7, 7)]⟩, R 8 7 0, H 15, C 12 2, G ⟨3, [0, 1, 2, 3, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 2), (0, 1, 3), (0, 3, 3), (0, 7, 3), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 3), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 1, 1), (2, 1, 3), (2, 1, 7), (2, 2, 0), (2, 3, 0), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 0, 7), (3, 1, 7), (3, 3, 7), (3, 7, 7)]⟩, R 9 5 0, H 16]
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_26 = true := by decide

private def c_27 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_27 = true := by decide

private def c_28 : BB4Cert := R 10 3 0
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_28 = true := by decide

private def c_29 : BB4Cert := N 13 [H 15, C 4 10, C 10 4, H 17, R 0 14 1, R 9 11 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 14, C 12 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, R 9 5 0, H 17, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 2), (0, 1, 3), (0, 3, 2), (0, 3, 3), (0, 7, 0), (0, 7, 2), (0, 7, 3), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 1, 1), (2, 1, 3), (2, 1, 7), (2, 2, 0), (2, 3, 0), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 6, 0), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 3, 1), (3, 7, 1)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, R 11 3 1, H 14]
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := N 12 [c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27, c_28, c_29]
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_30 = true := by
  unfold c_30
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_nil)))))))))))))))))

private def c_31 : BB4Cert := N 10 [L 0 11 3, L 5 9 1, L 5 8 1, H 11, C 0 18, H 13, C 5 8, H 11, L 5 7 1, H 13, L 5 8 1, H 11, C 3 8, H 13, H 19, H 11]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 0)⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := N 13 [H 14, C 10 4, C 12 2, L 5 13 1, H 14, R 14 12 1, R 2 14 3, C 1 14, H 14, C 6 8, C 8 6, L 5 13 1, H 14, C 4 10, H 17, R 23 1 0]
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 1)⟩ 3 false c_32 = true := by decide

private def c_33 : BB4Cert := N 11 [H 12, C 10 4, C 10 2, L 5 10 1, H 12, R 14 10 0, R 2 12 3, H 14, H 12, C 6 6, C 8 4, L 5 10 1, H 12, C 4 8, H 15, R 14 1 0]
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 2)⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := N 11 [L 0 12 3, L 5 10 1, L 5 9 1, L 11 1 1, R 0 16 1, C 5 10, L 5 9 1, C 15 1, L 5 8 1, L 6 9 2, L 5 9 1, L 11 1 1, R 7 24 0, L 1 11 2, H 13, R 18 1 0]
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 0 3)⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := N 10 [H 26, C 1 10, G ⟨5, [0, 1, 2, 3, 5, 10, 11, 21], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 20, 21, 22], [(0, 0, 0), (0, 0, 3), (0, 0, 10), (0, 0, 11), (0, 1, 2), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 2, 10), (0, 2, 11), (0, 5, 2), (0, 10, 0), (0, 10, 1), (0, 10, 2), (0, 10, 3), (0, 10, 10), (0, 10, 11), (0, 21, 2), (1, 0, 7), (1, 0, 11), (1, 0, 14), (1, 0, 22), (1, 1, 0), (1, 1, 3), (1, 1, 5), (1, 1, 6), (1, 1, 14), (1, 1, 21), (1, 1, 22), (1, 2, 3), (1, 2, 7), (1, 2, 11), (1, 3, 1), (1, 5, 1), (1, 5, 3), (1, 5, 5), (1, 5, 6), (1, 5, 14), (1, 5, 21), (1, 5, 22), (1, 10, 3), (1, 10, 7), (1, 10, 11), (1, 11, 1), (1, 21, 0), (1, 21, 1), (1, 21, 3), (1, 21, 5), (1, 21, 6), (1, 21, 14), (1, 21, 21), (1, 21, 22), (2, 0, 4), (2, 0, 7), (2, 0, 11), (2, 0, 20), (2, 1, 0), (2, 1, 4), (2, 1, 20), (2, 2, 0), (2, 2, 3), (2, 2, 7), (2, 2, 11), (2, 5, 0), (2, 5, 4), (2, 5, 20), (2, 10, 0), (2, 10, 3), (2, 10, 7), (2, 10, 11), (2, 21, 0), (2, 21, 4), (2, 21, 20), (3, 1, 3), (3, 1, 5), (3, 1, 21), (3, 5, 1), (3, 5, 3), (3, 5, 5), (3, 5, 21), (3, 21, 1), (3, 21, 3), (3, 21, 5), (3, 21, 21)]⟩, H 11, R 0 11 1, R 0 19 1, R 0 18 1, H 11, C 3 8, H 13, L 5 10 2, H 11, G ⟨3, [0, 1, 2, 3, 5, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 2, 7), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (0, 3, 7), (0, 5, 0), (0, 5, 1), (0, 5, 2), (0, 5, 3), (0, 5, 7), (0, 7, 0), (0, 7, 1), (0, 7, 2), (0, 7, 3), (0, 7, 7), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 7), (1, 2, 7), (1, 3, 0), (1, 3, 1), (1, 3, 3), (1, 3, 6), (1, 3, 7), (1, 5, 0), (1, 5, 3), (1, 5, 6), (1, 5, 7), (1, 6, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 6), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 2, 0), (2, 2, 3), (2, 2, 7), (2, 6, 0), (2, 6, 3), (2, 6, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 5, 1), (3, 5, 3), (3, 5, 7)]⟩, R 1 10 2, H 14, H 11]
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 0)⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := N 13 [H 14, C 10 4, C 12 2, R 14 8 0, R 0 14 1, R 14 8 1, R 2 12 3, R 13 1 0, H 14, R 14 8 1, R 14 8 0, R 9 5 0, R 6 20 1, R 24 8 1, H 15, R 13 1 0]
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 1)⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := N 11 [H 12, C 10 4, C 10 2, R 2 18 3, R 0 12 1, R 2 18 3, R 2 10 3, R 11 1 0, H 12, R 2 14 3, R 2 12 3, R 9 3 0, R 8 16 0, R 2 22 3, H 13, R 11 1 0]
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 2)⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := N 11 [R 0 12 1, R 1 20 2, C 2 10, C 15 1, R 0 12 1, R 10 9 0, R 10 8 0, R 11 1 0, R 3 16 2, R 10 8 0, R 5 20 2, L 18 1 1, R 9 14 0, R 1 11 2, H 13, R 11 1 0]
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 3)⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := N 10 [H 19, L 5 9 1, L 5 8 1, H 11, C 0 13, H 19, H 15, C 5 8, L 5 7 1, C 7 4, L 5 8 1, H 11, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 7), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 1, 7), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 2), (0, 7, 3), (0, 7, 7), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 2, 0), (2, 6, 0), (3, 1, 1), (3, 1, 3), (3, 1, 7)]⟩, C 5 6, H 15, C 9 2]
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 0)⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := C 6 4
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 1)⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := C 8 2
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 2)⟩ 3 false c_41 = true := by decide

private def c_42 : BB4Cert := N 11 [H 18, L 5 10 1, L 5 9 1, L 11 1 1, H 12, C 6 6, C 8 4, C 10 2, L 5 8 1, L 7 5 3, L 5 9 1, L 11 1 1, H 12, L 5 7 1, L 9 5 1, L 9 3 1]
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 3)⟩ 3 false c_42 = true := by decide

private def c_43 : BB4Cert := N 10 [C 0 13, C 21 14, H 12, C 17 10, R 0 11 1, R 15 17 1, H 22, H 11, L 5 9 2, C 5 6, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 2), (0, 7, 3), (0, 7, 7), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 1, 3), (2, 1, 7), (2, 2, 0), (2, 3, 3), (2, 3, 7), (2, 6, 0), (2, 7, 3), (2, 7, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, C 9 2, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 2), (0, 7, 3), (0, 7, 7), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 2, 0), (2, 6, 0), (3, 1, 1), (3, 1, 3), (3, 1, 7)]⟩, C 15 8, H 14, H 11]
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 0)⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := C 4 6
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 1)⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := H 12
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 0 0 0), some (tr4 1 1 2)⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := C 4 8
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 0 0 1), some (tr4 1 1 2)⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := C 10 2
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 1 1 2)⟩ 3 false c_47 = true := by decide

private def c_48 : BB4Cert := H 14
private theorem ok_48 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 0 0 3), some (tr4 1 1 2)⟩ 3 false c_48 = true := by decide

private def c_49 : BB4Cert := R 0 12 1
private theorem ok_49 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 0 1 0), some (tr4 1 1 2)⟩ 3 false c_49 = true := by decide

private def c_50 : BB4Cert := H 21
private theorem ok_50 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 1 1 2)⟩ 3 false c_50 = true := by decide

private def c_51 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 5)], [(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 8), (9, 10), (4, 4), (4, 8)], [(0, 0, 0), (0, 1, 2), (0, 5, 2), (1, 0, 5), (1, 0, 6), (1, 0, 8), (1, 0, 9), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 1, 10), (1, 3, 1), (1, 3, 5), (1, 3, 8), (1, 5, 3), (1, 5, 7), (1, 5, 10), (1, 7, 1), (1, 7, 5), (1, 7, 8), (2, 0, 5), (2, 0, 8), (2, 2, 0), (2, 3, 1), (2, 3, 5), (2, 3, 8), (2, 6, 0), (2, 7, 1), (2, 7, 5), (2, 7, 8), (3, 1, 3), (3, 1, 7), (3, 1, 10), (3, 5, 0), (3, 5, 3), (3, 5, 7), (3, 5, 10)]⟩
private theorem ok_51 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 0 1 2), some (tr4 1 1 2)⟩ 3 false c_51 = true := by decide

private def c_52 : BB4Cert := R 11 1 0
private theorem ok_52 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 0 1 3), some (tr4 1 1 2)⟩ 3 false c_52 = true := by decide

private def c_53 : BB4Cert := H 12
private theorem ok_53 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 1 2)⟩ 3 false c_53 = true := by decide

private def c_54 : BB4Cert := H 21
private theorem ok_54 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 1 1 2)⟩ 3 false c_54 = true := by decide

private def c_55 : BB4Cert := H 15
private theorem ok_55 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 1 2)⟩ 3 false c_55 = true := by decide

private def c_56 : BB4Cert := R 9 3 0
private theorem ok_56 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 0 3), some (tr4 1 1 2)⟩ 3 false c_56 = true := by decide

private def c_57 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (4, 6), (4, 7), (8, 9), (4, 4), (4, 7)], [(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 8), (4, 9), (4, 10), (11, 12), (4, 4), (4, 10)], [(0, 0, 0), (0, 1, 2), (0, 6, 0), (0, 7, 2), (0, 9, 0), (1, 0, 5), (1, 0, 6), (1, 0, 10), (1, 0, 11), (1, 1, 0), (1, 1, 3), (1, 1, 9), (1, 1, 12), (1, 3, 1), (1, 3, 8), (1, 3, 10), (1, 5, 7), (1, 5, 9), (1, 5, 12), (1, 6, 5), (1, 6, 8), (1, 6, 10), (1, 7, 0), (1, 7, 3), (1, 7, 7), (1, 7, 9), (1, 7, 12), (1, 9, 1), (1, 9, 5), (1, 9, 8), (1, 9, 10), (2, 0, 5), (2, 0, 10), (2, 2, 0), (2, 3, 1), (2, 3, 8), (2, 3, 10), (2, 6, 5), (2, 6, 8), (2, 6, 10), (2, 8, 0), (2, 9, 1), (2, 9, 5), (2, 9, 8), (2, 9, 10), (3, 1, 3), (3, 1, 9), (3, 1, 12), (3, 5, 0), (3, 5, 7), (3, 5, 9), (3, 5, 12), (3, 7, 0), (3, 7, 3), (3, 7, 7), (3, 7, 9), (3, 7, 12)]⟩
private theorem ok_57 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 1 2)⟩ 3 false c_57 = true := by decide

private def c_58 : BB4Cert := H 29
private theorem ok_58 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 1 1), some (tr4 1 1 2)⟩ 3 false c_58 = true := by decide

private def c_59 : BB4Cert := H 13
private theorem ok_59 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 1 2), some (tr4 1 1 2)⟩ 3 false c_59 = true := by decide

private def c_60 : BB4Cert := R 11 1 0
private theorem ok_60 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 1 3), some (tr4 1 1 2)⟩ 3 false c_60 = true := by decide

private def c_61 : BB4Cert := N 11 [c_45, c_46, c_47, c_48, c_49, c_50, c_51, c_52, c_53, c_54, c_55, c_56, c_57, c_58, c_59, c_60]
private theorem ok_61 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 2)⟩ 3 false c_61 = true := by
  unfold c_61
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_cons ok_48 (verifyBB4Children_cons ok_49 (verifyBB4Children_cons ok_50 (verifyBB4Children_cons ok_51 (verifyBB4Children_cons ok_52 (verifyBB4Children_cons ok_53 (verifyBB4Children_cons ok_54 (verifyBB4Children_cons ok_55 (verifyBB4Children_cons ok_56 (verifyBB4Children_cons ok_57 (verifyBB4Children_cons ok_58 (verifyBB4Children_cons ok_59 (verifyBB4Children_cons ok_60 (verifyBB4Children_nil)))))))))))))))))

private def c_62 : BB4Cert := N 11 [H 12, C 4 8, C 11 2, C 10 2, R 0 12 1, R 10 9 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 11 1 0, H 12, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 10 3 0, R 9 3 0, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 1, 2), (0, 3, 2), (0, 7, 0), (0, 7, 2), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 2, 0), (2, 6, 0), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 0), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 13, R 11 1 0]
private theorem ok_62 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 3)⟩ 3 false c_62 = true := by decide

private def c_63 : BB4Cert := N 9 [c_31, c_32, c_33, c_34, c_35, c_36, c_37, c_38, c_39, c_40, c_41, c_42, c_43, c_44, c_61, c_62]
private theorem ok_63 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 1 3), none, none⟩ 3 false c_63 = true := by
  unfold c_63
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_31 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_61 (verifyBB4Children_cons ok_62 (verifyBB4Children_nil)))))))))))))))))

def cert : BB4Cert := N 8 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_30, c_63]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0), none, none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_63 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_5_8_9
