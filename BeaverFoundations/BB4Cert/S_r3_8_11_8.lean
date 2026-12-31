import BeaverFoundations.BB4Verifier

set_option maxRecDepth 100000

namespace BeaverFoundations.BB4Cert.S_r3_8_11_8

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := N 6 [L 0 7 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, L 6 3 1, L 0 10 2, L 2 7 1, H 9, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 0 11 2, L 5 4 1, H 10, H 9], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, L 0 8 2, L 0 11 2, C 2 8, L 3 5 1, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, H 11, L 1 7 1, H 11, L 6 3 1], L 3 4 1, C 0 13, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, L 0 11 2, L 0 10 2, L 2 7 1, H 9, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, H 14, C 5 4, H 10, H 9], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, C 0 17, L 0 9 2, C 2 6, H 8, C 4 4, L 7 2 1, L 7 1 1, L 3 5 1, C 2 10, C 1 13, H 9, H 8], C 3 4, L 4 3 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, L 6 3 1, L 0 10 2, L 2 7 1, H 9, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 0 11 2, L 5 4 1, H 10, H 9], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, C 6 2, L 0 9 2, L 2 6 1, H 8, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, L 2 7 1, L 5 3 1, H 9, H 8], L 3 4 1, N 16 [R 6 11 0, H 24, H 19, L 18 8 1, R 12 6 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 3), (2, 2, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, R 12 10 1, R 10 10 0, R 12 8 1, R 4 15 0, H 19, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 12 6 0, R 8 9 1, C 15 2, R 12 9 0], L 1 6 1, N 7 [C 6 2, L 0 9 2, L 2 6 1, H 8, H 10, H 12, H 12, H 8, H 10, L 0 9 2, L 2 6 1, H 8, H 10, H 16, H 9, H 8], N 9 [C 6 4, L 0 11 2, L 2 8 1, L 3 8 1, R 7 8 1, L 0 16 2, C 7 4, R 11 7 0, C 8 2, L 0 11 2, L 2 8 1, L 3 8 1, R 9 6 0, R 9 13 0, C 9 2, R 11 3 0]]
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, N 9 [L 0 10 2, L 7 3 1, L 0 11 2, L 3 7 1, L 0 10 2, C 24 3, C 0 25, L 3 7 1, L 4 6 2, L 7 3 1, C 8 2, L 3 7 1, H 13, L 1 9 1, L 1 13 1, H 12], L 6 3 1, L 2 7 1, N 9 [L 0 10 2, L 7 3 1, L 3 8 1, L 3 7 1, L 0 10 2, C 24 3, C 3 8, L 3 7 1, L 4 6 2, L 7 3 1, C 8 2, L 3 7 1, H 14, L 1 9 1, L 5 9 1, H 11], L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, N 9 [L 0 11 2, L 6 4 1, L 2 8 1, H 10, C 0 20, H 19, L 1 14 1, L 5 8 1, L 4 7 2, L 6 4 1, L 2 8 1, H 10, H 13, H 12, H 24, H 12], L 5 4 1, N 10 [L 0 11 2, L 7 4 1, L 2 13 1, L 3 8 1, H 11, L 6 5 1, L 2 9 1, L 3 9 1, L 4 7 2, L 7 4 1, L 8 3 2, L 3 8 1, H 11, L 5 6 1, C 9 2, H 13], N 9 [H 10, L 6 4 1, L 2 8 1, L 3 8 1, H 14, L 1 20 1, H 12, L 5 8 1, H 10, L 6 4 1, L 2 8 1, L 3 8 1, H 14, L 5 8 1, H 12, H 11]]
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 1), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := L 2 4 1
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := N 6 [L 0 7 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, H 9, L 3 7 1, L 2 7 1, L 6 3 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, H 9, L 5 4 1, L 6 4 1, L 3 8 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, L 0 8 2, L 3 8 1, C 2 8, L 3 5 1, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, L 2 14 1, L 1 7 1, L 2 16 1, H 9], L 3 4 1, C 0 13, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, H 9, L 3 7 1, L 2 7 1, C 25 3, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, H 9, C 5 4, L 3 9 1, H 12], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, H 8, C 7 8, C 2 6, C 15 5, C 4 4, L 7 2 1, L 7 1 1, L 3 5 1, H 8, C 1 13, C 2 8, H 11], C 3 4, L 4 3 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, H 9, L 3 7 1, L 2 7 1, L 6 3 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, H 9, L 5 4 1, L 6 4 1, L 3 8 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, H 8, L 3 6 1, L 2 6 1, C 6 2, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, H 8, L 5 3 1, L 6 3 1, L 2 7 1], L 3 4 1, N 17 [L 0 21 3, L 25 10 2, L 18 16 1, R 9 9 0, R 0 19 2, C 23 13, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 6), (0, 1, 7), (0, 3, 0), (0, 3, 2), (0, 3, 3), (0, 3, 4), (0, 3, 6), (0, 3, 7), (0, 7, 0), (0, 7, 2), (0, 7, 3), (0, 7, 4), (0, 7, 6), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 4), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 5), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 7, 5), (1, 7, 6), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 2, 3), (2, 2, 7), (2, 3, 3), (2, 3, 7), (2, 6, 1), (2, 6, 3), (2, 6, 5), (2, 6, 7), (2, 7, 3), (2, 7, 7), (3, 0, 5), (3, 0, 6), (3, 1, 1), (3, 1, 5), (3, 1, 6), (3, 1, 7), (3, 3, 1), (3, 3, 2), (3, 3, 5), (3, 3, 6), (3, 3, 7), (3, 7, 1), (3, 7, 2), (3, 7, 5), (3, 7, 6), (3, 7, 7)]⟩, R 12 6 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 5 13 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, C 16 2, R 13 6 1, R 11 7 1, H 21, R 12 6 0], L 1 6 1, N 7 [H 8, L 3 6 1, L 2 6 1, C 6 2, H 8, H 10, H 10, C 8 2, H 8, L 3 6 1, L 2 6 1, C 8 2, H 8, C 15 2, C 8 2, C 8 2], N 8 [L 0 9 2, H 10, H 9, L 3 6 1, C 0 12, L 3 7 1, L 2 7 1, R 11 3 0, L 4 5 2, H 10, H 9, L 3 6 1, R 10 9 0, C 5 4, R 12 5 0, R 11 3 0]]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := N 10 [L 0 11 2, H 12, H 11, L 0 23 2, L 0 12 2, L 0 13 2, L 2 9 1, C 10 25, L 4 7 3, H 12, H 11, L 3 8 2, L 0 13 2, C 5 6, C 9 2, L 0 19 3]
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := L 1 6 1
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 7 [L 0 10 2, L 0 9 2, L 2 6 1, H 8, R 4 12 0, R 0 16 2, R 14 1 0, H 22, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 2, 7), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (1, 5, 7), (2, 0, 3), (2, 0, 4), (2, 1, 0), (2, 1, 4), (2, 2, 3), (2, 2, 7), (2, 5, 0), (2, 5, 4), (3, 0, 6), (3, 1, 6), (3, 5, 6)]⟩, L 10 2 1, L 2 6 1, H 8, H 16, H 10, H 10, L 2 8 1]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 2, 7), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (1, 5, 7), (2, 0, 3), (2, 2, 3), (2, 2, 7), (3, 0, 4), (3, 0, 6), (3, 1, 0), (3, 1, 4), (3, 1, 6), (3, 5, 0), (3, 5, 4), (3, 5, 6)]⟩
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := R 0 8 2
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := R 0 8 2
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 12 [G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 2, 1), (2, 2, 3), (3, 0, 2), (3, 1, 2), (3, 2, 2), (3, 3, 2)]⟩, R 2 26 2, H 16, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 2, 1), (2, 2, 3), (3, 0, 0), (3, 0, 2), (3, 1, 2), (3, 2, 0), (3, 2, 2), (3, 3, 2)]⟩, R 0 13 2, R 0 16 2, R 12 1 0, R 2 24 2, R 2 23 2, R 2 15 2, H 16, R 8 5 1, H 16, R 1 12 3, R 12 1 0, R 6 8 1]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := N 7 [L 0 14 2, H 9, H 8, R 39 15 1, R 0 8 2, H 9, H 8, R 7 11 0, R 4 12 0, H 9, H 8, R 3 23 1, R 6 6 0, R 1 7 3, H 8, R 6 3 0]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 3), (2, 2, 3), (3, 0, 2), (3, 1, 2), (3, 2, 2), (3, 3, 2)]⟩
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := L 1 6 1
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 7 [L 0 10 2, L 21 2 1, L 2 6 1, H 8, C 6 2, R 0 12 2, L 2 10 1, H 8, L 4 6 3, L 10 2 1, L 2 6 1, H 8, H 10, H 18, H 9, H 8]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := L 3 6 2
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := R 6 22 0
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 0)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := G ⟨8, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 18, 22, 23, 25, 27, 28, 29, 30, 31, 37, 45, 46, 47, 50, 55, 57, 59, 60, 61, 62, 63, 75, 91, 92, 93, 94, 95, 101, 109, 110, 111, 114, 118, 119, 121, 123, 124, 125, 126, 127, 150, 182, 185, 187, 188, 189, 190, 191, 203, 219, 220, 221, 222, 223, 229, 237, 238, 239, 242, 247, 249, 251, 252, 253, 254, 255], [0, 1, 3, 6, 7, 12, 13, 14, 27, 54, 55, 108, 109, 110, 182, 183, 219], [(0, 0, 0), (0, 0, 14), (0, 0, 54), (0, 0, 110), (0, 0, 182), (0, 1, 110), (0, 2, 3), (0, 2, 13), (0, 2, 27), (0, 2, 109), (0, 2, 219), (0, 3, 110), (0, 4, 6), (0, 4, 54), (0, 4, 182), (0, 5, 1), (0, 5, 6), (0, 5, 13), (0, 5, 54), (0, 5, 109), (0, 5, 182), (0, 6, 27), (0, 6, 219), (0, 7, 110), (0, 11, 0), (0, 11, 6), (0, 11, 54), (0, 11, 182), (0, 12, 54), (0, 12, 182), (0, 13, 13), (0, 13, 109), (0, 14, 27), (0, 14, 219), (0, 15, 110), (0, 18, 1), (0, 18, 13), (0, 18, 109), (0, 22, 1), (0, 22, 13), (0, 22, 109), (0, 23, 110), (0, 27, 6), (0, 27, 54), (0, 27, 182), (0, 28, 54), (0, 28, 182), (0, 29, 13), (0, 29, 109), (0, 30, 27), (0, 30, 219), (0, 31, 110), (0, 37, 0), (0, 37, 6), (0, 37, 54), (0, 37, 182), (0, 45, 0), (0, 45, 6), (0, 45, 54), (0, 45, 182), (0, 46, 1), (0, 46, 13), (0, 46, 109), (0, 47, 110), (0, 50, 13), (0, 50, 109), (0, 55, 110), (0, 59, 6), (0, 59, 54), (0, 59, 182), (0, 60, 54), (0, 60, 182), (0, 61, 13), (0, 61, 109), (0, 62, 27), (0, 62, 219), (0, 63, 110), (0, 92, 54), (0, 92, 182), (0, 93, 0), (0, 93, 6), (0, 93, 54), (0, 93, 182), (0, 94, 27), (0, 94, 219), (0, 95, 110), (0, 101, 6), (0, 101, 54), (0, 101, 182), (0, 109, 0), (0, 109, 6), (0, 109, 54), (0, 109, 182), (0, 110, 1), (0, 110, 13), (0, 110, 109), (0, 111, 110), (0, 114, 13), (0, 114, 109), (0, 118, 1), (0, 118, 13), (0, 118, 109), (0, 119, 110), (0, 123, 6), (0, 123, 54), (0, 123, 182), (0, 124, 54), (0, 124, 182), (0, 125, 13), (0, 125, 109), (0, 126, 27), (0, 126, 219), (0, 127, 110), (0, 150, 1), (0, 150, 13), (0, 150, 109), (0, 182, 1), (0, 182, 13), (0, 182, 109), (0, 188, 54), (0, 188, 182), (0, 189, 13), (0, 189, 109), (0, 190, 27), (0, 190, 219), (0, 191, 110), (0, 220, 54), (0, 220, 182), (0, 221, 0), (0, 221, 6), (0, 221, 54), (0, 221, 182), (0, 222, 27), (0, 222, 219), (0, 223, 110), (0, 229, 6), (0, 229, 54), (0, 229, 182), (0, 237, 0), (0, 237, 6), (0, 237, 54), (0, 237, 182), (0, 238, 1), (0, 238, 13), (0, 238, 109), (0, 239, 110), (0, 242, 13), (0, 242, 109), (0, 247, 110), (0, 251, 6), (0, 251, 54), (0, 251, 182), (0, 252, 54), (0, 252, 182), (0, 253, 13), (0, 253, 109), (0, 254, 27), (0, 254, 219), (0, 255, 110), (1, 0, 109), (1, 1, 0), (1, 1, 7), (1, 1, 27), (1, 1, 55), (1, 1, 108), (1, 1, 183), (1, 1, 219), (1, 2, 13), (1, 2, 109), (1, 3, 55), (1, 3, 183), (1, 6, 109), (1, 7, 55), (1, 7, 108), (1, 7, 183), (1, 9, 3), (1, 9, 12), (1, 9, 27), (1, 9, 108), (1, 9, 219), (1, 11, 3), (1, 11, 12), (1, 11, 27), (1, 11, 108), (1, 11, 219), (1, 14, 109), (1, 15, 55), (1, 15, 183), (1, 23, 0), (1, 23, 3), (1, 23, 12), (1, 23, 27), (1, 23, 108), (1, 23, 219), (1, 25, 27), (1, 25, 108), (1, 25, 219), (1, 30, 109), (1, 31, 55), (1, 31, 183), (1, 46, 109), (1, 47, 55), (1, 47, 183), (1, 55, 3), (1, 55, 12), (1, 55, 27), (1, 55, 108), (1, 55, 219), (1, 57, 27), (1, 57, 108), (1, 57, 219), (1, 59, 12), (1, 59, 108), (1, 62, 109), (1, 63, 55), (1, 63, 183), (1, 75, 0), (1, 75, 3), (1, 75, 12), (1, 75, 27), (1, 75, 108), (1, 75, 219), (1, 91, 0), (1, 91, 3), (1, 91, 12), (1, 91, 27), (1, 91, 108), (1, 91, 219), (1, 94, 109), (1, 95, 55), (1, 95, 183), (1, 110, 109), (1, 111, 55), (1, 111, 183), (1, 119, 3), (1, 119, 12), (1, 119, 27), (1, 119, 108), (1, 119, 219), (1, 121, 27), (1, 121, 108), (1, 121, 219), (1, 126, 109), (1, 127, 55), (1, 127, 183), (1, 185, 27), (1, 185, 108), (1, 185, 219), (1, 187, 0), (1, 187, 3), (1, 187, 12), (1, 187, 27), (1, 187, 108), (1, 187, 219), (1, 190, 109), (1, 191, 55), (1, 191, 183), (1, 203, 3), (1, 203, 12), (1, 203, 27), (1, 203, 108), (1, 203, 219), (1, 219, 0), (1, 219, 3), (1, 219, 12), (1, 219, 27), (1, 219, 108), (1, 219, 219), (1, 222, 109), (1, 223, 55), (1, 223, 183), (1, 238, 109), (1, 239, 55), (1, 239, 183), (1, 247, 3), (1, 247, 12), (1, 247, 27), (1, 247, 108), (1, 247, 219), (1, 249, 27), (1, 249, 108), (1, 249, 219), (1, 254, 109), (1, 255, 55), (1, 255, 183), (2, 0, 3), (2, 0, 219), (2, 3, 219), (2, 4, 27), (2, 4, 219), (2, 5, 27), (2, 5, 219), (2, 11, 3), (2, 11, 27), (2, 11, 219), (2, 12, 219), (2, 27, 27), (2, 27, 219), (2, 28, 219), (2, 29, 27), (2, 29, 219), (2, 37, 3), (2, 37, 27), (2, 37, 219), (2, 45, 3), (2, 45, 27), (2, 45, 219), (2, 59, 27), (2, 59, 219), (2, 60, 219), (2, 92, 219), (2, 93, 3), (2, 93, 27), (2, 93, 219), (2, 101, 27), (2, 101, 219), (2, 109, 3), (2, 109, 27), (2, 109, 219), (2, 123, 27), (2, 123, 219), (2, 124, 219), (2, 187, 27), (2, 187, 219), (2, 188, 219), (2, 220, 219), (2, 221, 3), (2, 221, 27), (2, 221, 219), (2, 229, 27), (2, 229, 219), (2, 237, 3), (2, 237, 27), (2, 237, 219), (2, 251, 27), (2, 251, 219), (2, 252, 219), (3, 0, 6), (3, 0, 182), (3, 1, 183), (3, 2, 54), (3, 2, 55), (3, 2, 182), (3, 2, 183), (3, 5, 7), (3, 5, 55), (3, 5, 183), (3, 6, 182), (3, 13, 55), (3, 13, 183), (3, 14, 55), (3, 14, 182), (3, 14, 183), (3, 18, 7), (3, 18, 55), (3, 18, 183), (3, 22, 7), (3, 22, 55), (3, 22, 183), (3, 29, 55), (3, 29, 183), (3, 30, 182), (3, 46, 7), (3, 46, 55), (3, 46, 182), (3, 46, 183), (3, 50, 55), (3, 50, 183), (3, 61, 55), (3, 61, 183), (3, 62, 182), (3, 93, 55), (3, 93, 183), (3, 94, 182), (3, 110, 7), (3, 110, 55), (3, 110, 182), (3, 110, 183), (3, 114, 55), (3, 114, 183), (3, 118, 7), (3, 118, 55), (3, 118, 183), (3, 125, 55), (3, 125, 183), (3, 126, 182), (3, 150, 7), (3, 150, 55), (3, 150, 183), (3, 182, 7), (3, 182, 55), (3, 182, 183), (3, 189, 55), (3, 189, 183), (3, 190, 182), (3, 221, 55), (3, 221, 183), (3, 222, 182), (3, 238, 7), (3, 238, 55), (3, 238, 182), (3, 238, 183), (3, 242, 55), (3, 242, 183), (3, 253, 55), (3, 253, 183), (3, 254, 182)]⟩
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 1)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := H 24
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 2)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := L 43 18 1
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := R 6 6 0
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 0)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := R 7 6 0
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 1)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := R 6 10 0
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := R 6 17 0
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 3)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := R 6 8 0
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := R 6 8 0
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 1)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (4, 6), (4, 4), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 11), (4, 9)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 2), (8, 9), (2, 2), (10, 11), (2, 2), (8, 9)], [(0, 0, 0), (0, 0, 6), (0, 0, 10), (0, 0, 11), (0, 1, 9), (0, 2, 3), (0, 2, 7), (0, 2, 11), (0, 3, 7), (0, 3, 11), (0, 5, 1), (0, 5, 5), (0, 5, 9), (0, 6, 5), (0, 6, 9), (0, 7, 0), (0, 7, 3), (0, 7, 7), (0, 7, 11), (0, 8, 3), (0, 8, 7), (0, 8, 11), (0, 9, 1), (0, 9, 5), (0, 9, 9), (0, 10, 1), (0, 10, 5), (0, 10, 9), (0, 11, 0), (0, 11, 3), (0, 11, 7), (0, 11, 11), (1, 1, 0), (1, 1, 5), (1, 1, 9), (1, 9, 0), (2, 0, 3), (2, 0, 11), (2, 2, 7), (2, 2, 11), (2, 3, 11), (2, 7, 3), (2, 7, 7), (2, 7, 11), (2, 8, 7), (2, 8, 11), (2, 11, 3), (2, 11, 7), (2, 11, 11), (3, 0, 4), (3, 0, 8), (3, 1, 8), (3, 1, 9), (3, 5, 5), (3, 5, 9), (3, 6, 9), (3, 9, 5), (3, 9, 9), (3, 10, 5), (3, 10, 9)]⟩
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 3)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := R 6 6 0
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 0)⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := R 7 6 0
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 1)⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := C 10 2
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 2)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := R 6 9 0
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 3)⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := N 11 [c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_31]
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_32 = true := by
  unfold c_32
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

private def c_33 : BB4Cert := R 5 8 0
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := N 8 [L 0 13 2, L 1 8 1, H 9, G ⟨5, [0, 1, 2, 5, 10, 21], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15, 20, 21, 26, 27, 28, 29], [(0, 0, 0), (0, 0, 10), (0, 0, 11), (0, 0, 14), (0, 0, 27), (0, 2, 2), (0, 2, 3), (0, 2, 10), (0, 2, 11), (0, 2, 15), (0, 2, 26), (0, 2, 27), (0, 10, 0), (0, 10, 2), (0, 10, 3), (0, 10, 10), (0, 10, 11), (0, 10, 14), (0, 10, 15), (0, 10, 26), (0, 10, 27), (1, 1, 0), (1, 1, 5), (1, 1, 7), (1, 1, 21), (1, 5, 1), (1, 5, 5), (1, 5, 21), (1, 5, 29), (1, 21, 0), (1, 21, 1), (1, 21, 5), (1, 21, 7), (1, 21, 21), (1, 21, 29), (2, 0, 3), (2, 1, 5), (2, 1, 21), (2, 1, 29), (2, 5, 1), (2, 5, 5), (2, 5, 7), (2, 5, 21), (2, 5, 29), (2, 10, 3), (2, 21, 1), (2, 21, 5), (2, 21, 7), (2, 21, 21), (2, 21, 29), (3, 0, 6), (3, 0, 11), (3, 0, 20), (3, 0, 27), (3, 1, 4), (3, 1, 20), (3, 1, 28), (3, 2, 3), (3, 2, 11), (3, 2, 15), (3, 2, 27), (3, 5, 4), (3, 5, 6), (3, 5, 20), (3, 5, 28), (3, 10, 3), (3, 10, 11), (3, 10, 15), (3, 10, 27), (3, 21, 4), (3, 21, 6), (3, 21, 20), (3, 21, 28)]⟩, H 10, R 0 10 2, H 14, R 8 13 0, H 12, L 1 8 1, H 9, L 3 10 3, H 10, R 5 12 0, C 7 2, R 6 5 0]
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := N 7 [C 6 4, R 0 9 2, L 6 12 2, L 9 10 1, R 6 8 0, H 9, H 8, R 7 11 0, C 6 2, R 6 5 0, L 2 10 2, L 3 10 3, R 6 6 0, R 6 8 0, H 8, R 6 3 0]
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := N 6 [c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_32, c_33, c_34, c_35]
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_36 = true := by
  unfold c_36
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_nil)))))))))))))))))

private def c_37 : BB4Cert := N 14 [R 23 11 0, R 37 11 0, L 0 16 3, L 14 6 1, C 0 19, R 15 11 0, R 19 11 0, H 15, R 17 11 0, R 27 11 0, R 25 11 0, R 19 11 0, H 22, R 15 11 0, H 16, H 15]
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := L 13 2 1
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 0 0 1), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := L 10 8 1
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := N 15 [H 16, L 17 8 1, H 24, L 16 6 1, H 22, L 16 8 1, H 18, R 3 13 1, H 16, L 18 8 1, L 2 14 3, L 3 14 4, H 22, H 34, C 14 2, H 17]
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := N 10 [R 0 11 2, C 1 16, R 0 12 2, L 18 8 1, R 0 11 2, R 8 3 1, R 0 12 2, R 7 6 0, R 7 5 0, F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (4, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (0, 1), (7, 8), (0, 1), (7, 8)], [(0, 0, 0), (0, 0, 7), (0, 2, 3), (0, 2, 6), (0, 2, 8), (0, 4, 1), (0, 4, 3), (0, 4, 6), (0, 4, 8), (1, 1, 0), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 1, 8), (1, 2, 2), (1, 2, 3), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 2, 8), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 4, 8), (2, 0, 3), (2, 0, 8), (2, 1, 5), (2, 1, 7), (2, 2, 2), (2, 2, 5), (2, 2, 7), (2, 4, 2), (2, 4, 5), (2, 4, 7), (3, 0, 5), (3, 0, 7)]⟩, C 9 2, R 6 7 0, H 14, R 1 10 3, H 18, H 13]
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_41 = true := by decide

private def c_42 : BB4Cert := R 7 3 0
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_42 = true := by decide

private def c_43 : BB4Cert := R 6 7 0
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 0 1 2), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := N 10 [R 0 11 2, C 1 16, R 7 7 0, H 18, R 0 11 2, R 8 3 1, R 7 7 0, R 7 6 0, R 7 5 0, F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (4, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (0, 1), (7, 8), (0, 1), (7, 8)], [(0, 0, 0), (0, 0, 7), (1, 1, 0), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 1, 8), (1, 2, 2), (1, 2, 3), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 2, 8), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 4, 8), (2, 0, 3), (2, 0, 8), (2, 1, 5), (2, 1, 7), (2, 2, 2), (2, 2, 5), (2, 2, 7), (2, 4, 2), (2, 4, 5), (2, 4, 7), (3, 0, 5), (3, 0, 7), (3, 2, 3), (3, 2, 6), (3, 2, 8), (3, 4, 1), (3, 4, 3), (3, 4, 6), (3, 4, 8)]⟩, C 9 2, R 6 7 0, H 15, R 1 10 3, R 7 7 0, H 12]
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := R 6 5 0
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := L 17 2 1
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (4, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (0, 1), (7, 8), (0, 1), (7, 8)], [(0, 0, 0), (0, 0, 7), (1, 1, 0), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 1, 8), (1, 2, 3), (1, 2, 6), (1, 2, 8), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 4, 8), (2, 0, 3), (2, 0, 8), (2, 1, 5), (2, 1, 7), (2, 2, 2), (2, 2, 5), (2, 2, 7), (2, 4, 2), (2, 4, 5), (2, 4, 7), (3, 0, 5), (3, 0, 7)]⟩
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_47 = true := by decide

private def c_48 : BB4Cert := R 3 7 1
private theorem ok_48 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_48 = true := by decide

private def c_49 : BB4Cert := N 10 [F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 7), (3, 3), (8, 3), (9, 3), (10, 11), (12, 13), (6, 7), (3, 3), (6, 7), (3, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (9, 4), (4, 10), (4, 4), (11, 12), (4, 4), (7, 8)], [(0, 0, 0), (0, 0, 7), (0, 0, 8), (0, 0, 9), (0, 2, 0), (0, 2, 9), (0, 4, 1), (0, 4, 7), (0, 4, 8), (0, 7, 1), (0, 8, 0), (0, 8, 9), (0, 9, 0), (0, 9, 9), (0, 10, 1), (0, 10, 7), (0, 10, 8), (0, 12, 1), (0, 12, 7), (0, 12, 8), (1, 1, 0), (1, 1, 6), (1, 1, 7), (1, 1, 12), (1, 2, 3), (1, 2, 10), (1, 4, 1), (1, 4, 8), (1, 5, 0), (1, 5, 7), (1, 6, 0), (1, 6, 6), (1, 6, 12), (1, 7, 6), (1, 7, 12), (1, 8, 3), (1, 8, 10), (1, 9, 3), (1, 9, 10), (1, 10, 1), (1, 10, 8), (1, 11, 0), (1, 11, 7), (1, 12, 1), (1, 12, 8), (1, 13, 0), (1, 13, 7), (2, 0, 3), (2, 0, 10), (2, 2, 3), (2, 2, 10), (2, 4, 2), (2, 8, 3), (2, 8, 10), (2, 9, 3), (2, 9, 10), (2, 10, 2), (2, 12, 2), (3, 0, 5), (3, 0, 11), (3, 1, 5), (3, 1, 11), (3, 6, 5), (3, 6, 11), (3, 7, 5), (3, 7, 11)]⟩, C 7 4, L 13 21 4, H 11, R 0 19 2, R 8 3 1, H 15, R 7 6 0, R 6 7 0, R 6 5 0, R 2 9 2, H 11, H 14, H 13, H 15, H 13]
private theorem ok_49 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 1 1 0), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_49 = true := by decide

private def c_50 : BB4Cert := R 7 3 0
private theorem ok_50 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_50 = true := by decide

private def c_51 : BB4Cert := N 11 [H 16, L 17 4 1, H 18, L 19 8 1, H 12, R 7 5 0, R 6 9 0, R 7 8 0, R 6 7 0, L 21 4 1, F ⟨[(0, 1), (2, 3), (4, 5), (6, 6), (4, 5), (6, 6), (6, 6)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (4, 5)], [(0, 0, 0), (0, 0, 4), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 2, 1), (1, 2, 3), (1, 2, 5), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 5), (2, 0, 3), (2, 0, 5), (2, 1, 4), (2, 2, 2), (2, 2, 4), (2, 3, 3), (2, 3, 5), (2, 4, 2), (2, 4, 4), (2, 5, 1), (2, 5, 3), (2, 5, 5), (3, 0, 4), (3, 1, 5), (3, 2, 3), (3, 2, 5), (3, 4, 3), (3, 4, 5)]⟩, R 3 9 1, H 12, R 7 5 0, C 10 2, H 14]
private theorem ok_51 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_51 = true := by decide

private def c_52 : BB4Cert := N 10 [H 11, C 7 4, H 21, C 18 8, H 15, R 8 3 1, H 13, R 7 6 0, H 11, R 6 5 0, R 2 9 2, R 3 9 1, H 15, R 6 8 0, H 13, H 12]
private theorem ok_52 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_52 = true := by decide

private def c_53 : BB4Cert := N 9 [c_37, c_38, c_39, c_40, c_41, c_42, c_43, c_44, c_45, c_46, c_47, c_48, c_49, c_50, c_51, c_52]
private theorem ok_53 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_53 = true := by
  unfold c_53
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_cons ok_48 (verifyBB4Children_cons ok_49 (verifyBB4Children_cons ok_50 (verifyBB4Children_cons ok_51 (verifyBB4Children_cons ok_52 (verifyBB4Children_nil)))))))))))))))))

private def c_54 : BB4Cert := L 0 9 2
private theorem ok_54 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_54 = true := by decide

private def c_55 : BB4Cert := N 10 [L 0 11 2, L 9 2 1, L 10 1 1, L 7 8 1, L 8 3 1, C 2 12, L 2 9 1, H 11, L 4 7 3, L 9 2 1, L 10 1 1, L 3 8 2, H 33, L 1 16 1, H 12, H 11]
private theorem ok_55 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_55 = true := by decide

private def c_56 : BB4Cert := N 9 [L 0 10 2, L 9 2 1, L 9 1 1, L 7 7 1, C 4 6, L 2 11 1, L 2 9 1, L 3 7 2, L 2 16 1, L 9 2 1, L 9 1 1, L 3 7 2, L 2 13 1, L 1 9 1, H 12, L 7 3 1]
private theorem ok_56 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_56 = true := by decide

private def c_57 : BB4Cert := N 12 [H 16, L 1 12 1, L 2 12 1, L 7 6 1, H 37, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (2, 3), (4, 5)], [(0, 1), (2, 3), (2, 2), (4, 5), (0, 1), (6, 7), (8, 9), (4, 10), (0, 1), (6, 7), (11, 12), (8, 9), (11, 12)], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 0, 11), (0, 0, 12), (0, 2, 6), (0, 2, 7), (0, 2, 11), (0, 2, 12), (0, 6, 6), (0, 6, 7), (0, 6, 11), (0, 6, 12), (1, 1, 0), (1, 1, 4), (1, 1, 5), (1, 1, 8), (1, 1, 9), (1, 1, 10), (1, 1, 12), (1, 4, 5), (1, 4, 9), (1, 4, 10), (1, 4, 12), (1, 5, 5), (1, 5, 9), (1, 5, 10), (1, 5, 12), (2, 0, 3), (2, 0, 7), (2, 0, 12), (2, 2, 3), (2, 2, 6), (2, 2, 7), (2, 2, 10), (2, 2, 11), (2, 2, 12), (2, 6, 3), (2, 6, 6), (2, 6, 7), (2, 6, 10), (2, 6, 11), (2, 6, 12), (3, 0, 4), (3, 0, 8), (3, 0, 11), (3, 1, 4), (3, 1, 8), (3, 1, 11), (3, 4, 4), (3, 4, 8), (3, 4, 11), (3, 5, 4), (3, 5, 8), (3, 5, 11)]⟩, H 20, H 13, H 18, L 1 12 1, L 2 12 1, L 7 6 1, H 14, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 3), (0, 2, 7), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (1, 5, 7), (2, 0, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 2, 5), (2, 2, 6), (2, 2, 7), (3, 0, 4), (3, 0, 6), (3, 1, 2), (3, 1, 4), (3, 1, 6), (3, 5, 2), (3, 5, 4), (3, 5, 6)]⟩, H 14, H 13]
private theorem ok_57 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_57 = true := by decide

private def c_58 : BB4Cert := C 0 12
private theorem ok_58 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_58 = true := by decide

private def c_59 : BB4Cert := C 2 8
private theorem ok_59 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_59 = true := by decide

private def c_60 : BB4Cert := L 2 7 1
private theorem ok_60 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_60 = true := by decide

private def c_61 : BB4Cert := N 9 [L 0 10 2, H 11, H 10, H 13, C 0 12, H 20, C 2 8, H 15, C 4 6, H 11, H 10, L 3 7 2, R 9 6 0, H 16, C 9 2, R 11 3 0]
private theorem ok_61 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_61 = true := by decide

private def c_62 : BB4Cert := L 4 5 3
private theorem ok_62 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_62 = true := by decide

private def c_63 : BB4Cert := N 10 [L 0 11 2, L 9 2 1, L 10 1 1, L 7 8 1, L 8 3 1, L 2 10 1, L 2 9 1, H 11, L 4 7 3, L 9 2 1, L 10 1 1, L 3 8 2, L 2 11 1, L 5 6 2, H 12, H 11]
private theorem ok_63 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_63 = true := by decide

private def c_64 : BB4Cert := N 9 [L 0 10 2, L 9 2 1, L 9 1 1, L 7 7 1, C 8 2, L 2 9 1, L 2 8 1, H 10, L 4 6 3, L 9 2 1, L 9 1 1, L 3 7 2, L 2 9 1, L 5 5 2, H 11, H 10]
private theorem ok_64 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_64 = true := by decide

private def c_65 : BB4Cert := L 3 6 2
private theorem ok_65 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_65 = true := by decide

private def c_66 : BB4Cert := N 15 [R 9 12 0, H 17, H 29, H 22, R 10 6 0, R 9 14 0, R 6 10 2, H 21, R 8 8 0, R 8 12 0, F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (4, 6), (4, 7), (4, 8), (4, 7)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 2), (8, 9), (2, 2), (10, 11), (2, 2), (8, 9)], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 0, 10), (0, 0, 11), (0, 1, 5), (0, 1, 9), (0, 3, 3), (0, 3, 7), (0, 3, 11), (0, 5, 1), (0, 5, 5), (0, 5, 9), (0, 6, 0), (0, 6, 3), (0, 6, 7), (0, 6, 11), (0, 7, 1), (0, 7, 5), (0, 7, 9), (0, 8, 0), (0, 8, 3), (0, 8, 7), (0, 8, 11), (1, 1, 0), (1, 1, 5), (1, 1, 9), (1, 7, 0), (2, 0, 3), (2, 0, 11), (2, 2, 3), (2, 2, 7), (2, 2, 11), (2, 3, 7), (2, 3, 11), (2, 6, 3), (2, 6, 7), (2, 6, 11), (2, 8, 3), (2, 8, 7), (2, 8, 11), (3, 0, 4), (3, 0, 8), (3, 1, 4), (3, 1, 8), (3, 1, 9), (3, 5, 5), (3, 5, 9), (3, 7, 5), (3, 7, 9)]⟩, G ⟨3, [0, 1, 2, 3, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 3), (0, 1, 7), (0, 3, 1), (0, 3, 3), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 7, 0), (2, 0, 3), (2, 2, 1), (2, 2, 3), (2, 2, 7), (2, 3, 3), (2, 7, 3), (3, 0, 6), (3, 0, 7), (3, 1, 2), (3, 1, 6), (3, 1, 7), (3, 3, 7), (3, 7, 7)]⟩, R 10 6 0, R 9 10 0, C 14 2, R 10 9 0]
private theorem ok_66 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_66 = true := by decide

private def c_67 : BB4Cert := C 5 4
private theorem ok_67 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_67 = true := by decide

private def c_68 : BB4Cert := N 10 [L 0 11 2, H 12, H 11, H 14, H 18, C 2 10, L 2 9 1, H 17, L 4 7 3, H 12, H 11, L 3 8 2, H 18, C 5 6, C 9 2, R 12 5 0]
private theorem ok_68 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_68 = true := by decide

private def c_69 : BB4Cert := N 9 [C 7 4, H 11, L 2 8 1, H 14, R 6 8 2, H 20, C 6 4, H 15, C 8 2, L 2 9 1, L 2 8 1, L 3 8 2, R 9 6 0, H 16, C 9 2, R 11 3 0]
private theorem ok_69 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_69 = true := by decide

private def c_70 : BB4Cert := N 8 [c_54, c_55, c_56, c_57, c_58, c_59, c_60, c_61, c_62, c_63, c_64, c_65, c_66, c_67, c_68, c_69]
private theorem ok_70 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_70 = true := by
  unfold c_70
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_54 (verifyBB4Children_cons ok_55 (verifyBB4Children_cons ok_56 (verifyBB4Children_cons ok_57 (verifyBB4Children_cons ok_58 (verifyBB4Children_cons ok_59 (verifyBB4Children_cons ok_60 (verifyBB4Children_cons ok_61 (verifyBB4Children_cons ok_62 (verifyBB4Children_cons ok_63 (verifyBB4Children_cons ok_64 (verifyBB4Children_cons ok_65 (verifyBB4Children_cons ok_66 (verifyBB4Children_cons ok_67 (verifyBB4Children_cons ok_68 (verifyBB4Children_cons ok_69 (verifyBB4Children_nil)))))))))))))))))

private def c_71 : BB4Cert := N 6 [L 0 11 2, L 1 6 1, N 7 [H 8, R 17 3 0, L 2 6 1, L 29 15 1, R 8 3 0, R 15 3 0, R 14 1 0, R 13 3 1, H 8, L 10 2 1, L 2 6 1, L 3 7 2, R 8 3 0, L 1 11 1, L 15 12 1, H 9], N 8 [L 0 9 2, H 10, H 9, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 10 3 0, R 16 3 0, L 2 7 1, R 29 3 1, L 4 5 3, H 10, H 9, L 3 6 2, R 10 3 0, R 16 3 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 2, 3), (2, 3, 1), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 31 3 1], N 7 [L 0 13 2, H 9, H 8, R 8 3 1, R 0 8 2, H 9, H 8, R 8 3 1, R 8 3 0, H 9, H 8, R 0 12 2, R 7 6 0, R 1 7 3, H 8, R 9 8 0], R 7 3 0, N 12 [H 17, C 8 8, C 17 8, R 13 3 1, R 0 13 2, R 15 3 0, R 12 1 0, R 13 3 1, R 13 3 0, R 2 15 2, H 44, R 8 5 1, R 2 15 2, R 1 12 3, R 12 1 0, H 14], R 8 3 1, R 10 3 0, L 1 6 1, N 7 [H 8, C 3 6, L 2 6 1, L 2 17 1, H 8, R 11 3 0, H 10, C 6 2, H 8, L 10 2 1, L 2 6 1, L 3 7 2, H 8, R 11 3 0, L 2 8 1, L 2 11 1], N 8 [L 0 9 2, H 10, H 9, L 3 16 2, C 0 12, C 3 8, L 2 7 1, L 3 7 2, L 4 5 3, H 10, H 9, L 3 6 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 5 4, L 3 8 2, L 3 8 2], N 7 [L 0 15 2, R 8 3 0, H 11, R 15 3 0, R 0 16 2, H 9, H 8, R 8 3 1, R 4 14 0, R 5 10 0, H 11, C 6 2, R 7 6 0, R 12 3 0, H 8, R 9 6 0], R 7 3 0, C 6 2, N 9 [L 0 21 3, H 22, H 13, L 21 18 2, R 0 11 2, R 10 3 0, R 2 11 2, R 7 3 0, R 4 7 0, R 5 5 0, H 13, R 6 5 0, R 6 9 0, R 10 3 0, R 6 5 0, R 7 3 0]]
private theorem ok_71 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 3), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_71 = true := by decide

private def c_72 : BB4Cert := L 0 7 2
private theorem ok_72 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_72 = true := by decide

private def c_73 : BB4Cert := N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, L 6 3 1, L 4 6 2, L 2 7 1, H 9, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 4 7 2, L 5 4 1, H 10, H 9]
private theorem ok_73 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_73 = true := by decide

private def c_74 : BB4Cert := N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, C 4 4, L 4 7 2, L 2 7 1, L 3 5 1, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, L 2 9 1, L 1 7 1, H 10, L 6 3 1]
private theorem ok_74 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_74 = true := by decide

private def c_75 : BB4Cert := L 3 4 1
private theorem ok_75 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_75 = true := by decide

private def c_76 : BB4Cert := C 0 10
private theorem ok_76 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_76 = true := by decide

private def c_77 : BB4Cert := C 4 4
private theorem ok_77 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_77 = true := by decide

private def c_78 : BB4Cert := L 2 5 1
private theorem ok_78 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_78 = true := by decide

private def c_79 : BB4Cert := N 7 [L 0 8 2, H 9, H 8, L 3 5 1, C 0 10, H 19, C 2 6, C 9 5, C 4 4, H 9, H 8, L 3 5 1, R 7 6 0, C 1 13, C 7 2, R 9 3 0]
private theorem ok_79 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_79 = true := by decide

private def c_80 : BB4Cert := L 4 3 2
private theorem ok_80 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_80 = true := by decide

private def c_81 : BB4Cert := N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, L 6 3 1, L 4 6 2, L 2 7 1, H 9, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 4 7 2, L 5 4 1, H 10, H 9]
private theorem ok_81 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_81 = true := by decide

private def c_82 : BB4Cert := N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, C 6 2, L 4 5 2, L 2 6 1, H 8, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, L 2 7 1, L 5 3 1, H 9, H 8]
private theorem ok_82 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_82 = true := by decide

private def c_83 : BB4Cert := L 3 4 1
private theorem ok_83 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_83 = true := by decide

private def c_84 : BB4Cert := R 7 10 0
private theorem ok_84 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 0)⟩ 3 false c_84 = true := by decide

private def c_85 : BB4Cert := R 7 12 0
private theorem ok_85 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 1)⟩ 3 false c_85 = true := by decide

private def c_86 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 9)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 6), (7, 8), (9, 10), (2, 2), (2, 2), (2, 11), (2, 2), (12, 13), (2, 11), (14, 15), (2, 2), (2, 2)], [(0, 0, 0), (0, 0, 7), (0, 0, 8), (0, 0, 14), (0, 0, 15), (0, 1, 5), (0, 1, 13), (0, 3, 3), (0, 3, 11), (0, 4, 1), (0, 4, 9), (0, 4, 10), (0, 4, 12), (0, 4, 13), (0, 5, 0), (0, 5, 6), (0, 5, 11), (0, 6, 4), (0, 6, 5), (0, 6, 9), (0, 6, 10), (0, 6, 12), (0, 6, 13), (0, 7, 3), (0, 7, 6), (0, 7, 11), (0, 8, 1), (0, 8, 4), (0, 8, 5), (0, 8, 9), (0, 8, 10), (0, 8, 12), (0, 8, 13), (0, 9, 0), (0, 9, 3), (0, 9, 6), (0, 9, 11), (0, 10, 1), (0, 10, 4), (0, 10, 5), (0, 10, 9), (0, 10, 10), (0, 10, 12), (0, 10, 13), (1, 1, 0), (1, 1, 5), (1, 1, 13), (1, 5, 6), (1, 5, 11), (1, 6, 0), (1, 7, 3), (1, 7, 6), (1, 7, 11), (1, 9, 3), (1, 9, 6), (1, 9, 11), (1, 10, 0), (2, 0, 3), (2, 0, 11), (2, 3, 6), (2, 3, 11), (2, 5, 3), (2, 5, 11), (2, 7, 6), (2, 7, 11), (2, 9, 3), (2, 9, 6), (2, 9, 11), (3, 0, 4), (3, 0, 12), (3, 1, 10), (3, 1, 13), (3, 4, 5), (3, 4, 13), (3, 6, 10), (3, 6, 13), (3, 8, 5), (3, 8, 10), (3, 8, 13), (3, 10, 5), (3, 10, 10), (3, 10, 13)]⟩
private theorem ok_86 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 2)⟩ 3 false c_86 = true := by decide

private def c_87 : BB4Cert := L 15 10 1
private theorem ok_87 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_87 = true := by decide

private def c_88 : BB4Cert := R 8 6 0
private theorem ok_88 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 0)⟩ 3 false c_88 = true := by decide

private def c_89 : BB4Cert := R 7 10 0
private theorem ok_89 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 1)⟩ 3 false c_89 = true := by decide

private def c_90 : BB4Cert := R 6 10 0
private theorem ok_90 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_90 = true := by decide

private def c_91 : BB4Cert := R 8 11 0
private theorem ok_91 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 3)⟩ 3 false c_91 = true := by decide

private def c_92 : BB4Cert := R 6 8 0
private theorem ok_92 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_92 = true := by decide

private def c_93 : BB4Cert := R 6 10 0
private theorem ok_93 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 1)⟩ 3 false c_93 = true := by decide

private def c_94 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 2), (8, 9), (2, 2), (10, 11), (2, 2), (8, 9)], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 0, 10), (0, 0, 11), (0, 1, 5), (0, 1, 9), (0, 3, 3), (0, 3, 7), (0, 3, 11), (0, 4, 1), (0, 4, 5), (0, 4, 9), (0, 5, 0), (0, 5, 3), (0, 5, 7), (0, 5, 11), (0, 6, 1), (0, 6, 5), (0, 6, 9), (0, 7, 0), (0, 7, 3), (0, 7, 7), (0, 7, 11), (1, 1, 0), (1, 1, 5), (1, 1, 9), (1, 6, 0), (2, 0, 3), (2, 0, 11), (2, 3, 7), (2, 3, 11), (2, 5, 3), (2, 5, 7), (2, 5, 11), (2, 7, 3), (2, 7, 7), (2, 7, 11), (3, 0, 4), (3, 0, 8), (3, 1, 9), (3, 4, 5), (3, 4, 9), (3, 6, 5), (3, 6, 9)]⟩
private theorem ok_94 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2)⟩ 3 false c_94 = true := by decide

private def c_95 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩
private theorem ok_95 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 3)⟩ 3 false c_95 = true := by decide

private def c_96 : BB4Cert := R 8 6 0
private theorem ok_96 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 0)⟩ 3 false c_96 = true := by decide

private def c_97 : BB4Cert := R 7 8 0
private theorem ok_97 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 1)⟩ 3 false c_97 = true := by decide

private def c_98 : BB4Cert := C 12 2
private theorem ok_98 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 2)⟩ 3 false c_98 = true := by decide

private def c_99 : BB4Cert := R 8 9 0
private theorem ok_99 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 3)⟩ 3 false c_99 = true := by decide

private def c_100 : BB4Cert := N 13 [c_84, c_85, c_86, c_87, c_88, c_89, c_90, c_91, c_92, c_93, c_94, c_95, c_96, c_97, c_98, c_99]
private theorem ok_100 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_100 = true := by
  unfold c_100
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_84 (verifyBB4Children_cons ok_85 (verifyBB4Children_cons ok_86 (verifyBB4Children_cons ok_87 (verifyBB4Children_cons ok_88 (verifyBB4Children_cons ok_89 (verifyBB4Children_cons ok_90 (verifyBB4Children_cons ok_91 (verifyBB4Children_cons ok_92 (verifyBB4Children_cons ok_93 (verifyBB4Children_cons ok_94 (verifyBB4Children_cons ok_95 (verifyBB4Children_cons ok_96 (verifyBB4Children_cons ok_97 (verifyBB4Children_cons ok_98 (verifyBB4Children_cons ok_99 (verifyBB4Children_nil)))))))))))))))))

private def c_101 : BB4Cert := C 5 2
private theorem ok_101 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_101 = true := by decide

private def c_102 : BB4Cert := N 8 [L 0 9 2, H 10, H 9, L 3 6 1, H 16, C 4 6, L 2 7 1, C 10 7, L 4 5 2, H 10, H 9, L 3 6 1, H 16, C 5 4, C 7 2, R 10 5 0]
private theorem ok_102 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_102 = true := by decide

private def c_103 : BB4Cert := N 7 [C 6 4, L 4 5 2, L 2 6 1, L 3 6 1, R 6 8 0, H 19, C 6 4, R 9 5 0, C 6 2, L 4 5 2, L 2 6 1, L 3 6 1, R 7 6 0, R 7 9 0, C 7 2, R 9 3 0]
private theorem ok_103 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_103 = true := by decide

private def c_104 : BB4Cert := N 6 [c_72, c_73, c_74, c_75, c_76, c_77, c_78, c_79, c_80, c_81, c_82, c_83, c_100, c_101, c_102, c_103]
private theorem ok_104 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_104 = true := by
  unfold c_104
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_72 (verifyBB4Children_cons ok_73 (verifyBB4Children_cons ok_74 (verifyBB4Children_cons ok_75 (verifyBB4Children_cons ok_76 (verifyBB4Children_cons ok_77 (verifyBB4Children_cons ok_78 (verifyBB4Children_cons ok_79 (verifyBB4Children_cons ok_80 (verifyBB4Children_cons ok_81 (verifyBB4Children_cons ok_82 (verifyBB4Children_cons ok_83 (verifyBB4Children_cons ok_100 (verifyBB4Children_cons ok_101 (verifyBB4Children_cons ok_102 (verifyBB4Children_cons ok_103 (verifyBB4Children_nil)))))))))))))))))

private def c_105 : BB4Cert := N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, N 9 [L 0 10 2, L 7 3 1, L 4 7 2, L 3 7 1, C 0 14, C 6 4, L 2 8 1, H 10, L 4 6 2, L 7 3 1, C 8 2, L 3 7 1, H 17, L 5 5 1, H 11, H 10], L 6 3 1, L 2 7 1, N 9 [L 0 10 2, L 7 3 1, L 3 8 1, L 3 7 1, H 10, C 6 4, L 2 8 1, C 11 9, L 4 6 2, L 7 3 1, C 8 2, L 3 7 1, H 10, L 5 5 1, C 9 2, H 15], L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, N 9 [L 0 11 2, L 6 4 1, L 2 8 1, H 10, R 0 14 4, L 1 10 1, L 2 11 1, H 10, L 4 7 2, L 6 4 1, L 2 8 1, H 10, H 17, L 5 6 1, H 11, H 10], L 5 4 1, N 10 [L 0 11 2, L 7 4 1, L 2 13 1, L 3 8 1, H 11, L 6 5 1, L 2 9 1, C 12 11, L 4 7 2, L 7 4 1, L 8 3 2, L 3 8 1, H 11, L 5 6 1, C 9 2, H 17], N 9 [H 10, L 6 4 1, L 2 8 1, L 3 8 1, H 10, L 1 10 1, H 12, R 11 9 0, H 10, L 6 4 1, L 2 8 1, L 3 8 1, H 10, L 5 6 1, C 9 2, H 15]]
private theorem ok_105 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_105 = true := by decide

private def c_106 : BB4Cert := L 2 4 1
private theorem ok_106 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_106 = true := by decide

private def c_107 : BB4Cert := N 6 [L 0 7 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, H 9, L 3 7 1, L 2 7 1, L 6 3 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, H 9, L 5 4 1, L 6 4 1, L 3 8 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, C 4 4, L 3 8 1, L 2 7 1, L 3 5 1, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, L 2 9 1, L 1 7 1, L 2 9 1, H 9], L 3 4 1, N 7 [L 0 8 2, H 9, H 8, L 3 5 1, C 0 10, C 3 6, C 2 6, C 8 5, C 4 4, H 9, H 8, L 3 5 1, R 8 6 0, C 1 13, H 14, R 11 8 0], L 3 5 1, L 2 5 1, C 8 5, L 4 3 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, H 9, L 3 7 1, L 2 7 1, L 6 3 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, H 9, L 5 4 1, L 6 4 1, L 3 8 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, H 8, L 3 6 1, L 2 6 1, C 6 2, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, H 8, L 5 3 1, L 6 3 1, L 2 7 1], L 3 4 1, N 7 [L 0 9 2, L 3 6 1, L 2 6 1, R 11 11 0, R 0 10 2, L 3 9 2, L 2 9 1, R 8 5 0, L 4 5 2, L 3 6 1, L 2 6 1, C 6 2, R 8 6 0, R 9 7 0, H 14, R 11 6 0], C 5 2, C 6 2, N 11 [L 0 15 3, L 13 14 3, L 13 14 3, L 15 10 2, R 0 13 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 3), (1, 3, 1), (1, 3, 3), (2, 0, 3), (2, 2, 3), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 2, 1), (2, 2, 3), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 9 3 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 5 7 1, R 6 7 0, R 7 5 0, R 7 9 0, R 8 5 0, R 8 5 0, R 9 3 0]]
private theorem ok_107 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 3), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_107 = true := by decide

private def c_108 : BB4Cert := L 0 9 2
private theorem ok_108 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_108 = true := by decide

private def c_109 : BB4Cert := H 22
private theorem ok_109 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 0)⟩ 3 false c_109 = true := by decide

private def c_110 : BB4Cert := R 9 9 1
private theorem ok_110 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 1)⟩ 3 false c_110 = true := by decide

private def c_111 : BB4Cert := L 14 10 1
private theorem ok_111 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 2)⟩ 3 false c_111 = true := by decide

private def c_112 : BB4Cert := L 15 8 1
private theorem ok_112 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_112 = true := by decide

private def c_113 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (2, 3)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 5), (2, 3), (0, 1), (8, 9), (0, 1), (8, 9)], [(0, 0, 0), (0, 0, 8), (0, 2, 3), (0, 2, 7), (0, 2, 9), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (0, 3, 4), (0, 3, 5), (0, 3, 6), (0, 3, 7), (0, 3, 8), (0, 3, 9), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 1, 8), (1, 1, 9), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (1, 5, 7), (1, 5, 8), (1, 5, 9), (2, 0, 3), (2, 0, 9), (2, 3, 3), (2, 3, 7), (2, 3, 9), (3, 0, 6), (3, 0, 8), (3, 1, 7), (3, 1, 9), (3, 5, 7), (3, 5, 9)]⟩
private theorem ok_113 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 0)⟩ 3 false c_113 = true := by decide

private def c_114 : BB4Cert := R 9 7 0
private theorem ok_114 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 1)⟩ 3 false c_114 = true := by decide

private def c_115 : BB4Cert := R 4 14 0
private theorem ok_115 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_115 = true := by decide

private def c_116 : BB4Cert := R 8 9 0
private theorem ok_116 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 3)⟩ 3 false c_116 = true := by decide

private def c_117 : BB4Cert := R 4 12 0
private theorem ok_117 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_117 = true := by decide

private def c_118 : BB4Cert := R 9 11 1
private theorem ok_118 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 1)⟩ 3 false c_118 = true := by decide

private def c_119 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (4, 4), (0, 1), (8, 9), (0, 1), (10, 11), (0, 1), (12, 13), (0, 1), (12, 13)], [(0, 0, 0), (0, 0, 8), (0, 0, 12), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 3, 8), (0, 3, 9), (0, 3, 10), (0, 3, 11), (0, 3, 12), (0, 3, 13), (1, 1, 0), (1, 1, 1), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 1, 8), (1, 1, 10), (1, 1, 11), (1, 1, 12), (1, 1, 13), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 4, 8), (1, 4, 9), (1, 4, 10), (1, 4, 11), (1, 4, 12), (1, 4, 13), (2, 0, 3), (2, 0, 9), (2, 0, 11), (2, 0, 13), (2, 3, 3), (2, 3, 9), (2, 3, 11), (2, 3, 13), (3, 0, 6), (3, 0, 10), (3, 0, 12), (3, 1, 7), (3, 1, 11), (3, 1, 13), (3, 4, 7), (3, 4, 11), (3, 4, 13)]⟩
private theorem ok_119 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2)⟩ 3 false c_119 = true := by decide

private def c_120 : BB4Cert := G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩
private theorem ok_120 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 3)⟩ 3 false c_120 = true := by decide

private def c_121 : BB4Cert := R 6 8 1
private theorem ok_121 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 0)⟩ 3 false c_121 = true := by decide

private def c_122 : BB4Cert := R 9 7 0
private theorem ok_122 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 1)⟩ 3 false c_122 = true := by decide

private def c_123 : BB4Cert := C 12 2
private theorem ok_123 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 2)⟩ 3 false c_123 = true := by decide

private def c_124 : BB4Cert := R 6 11 1
private theorem ok_124 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 3)⟩ 3 false c_124 = true := by decide

private def c_125 : BB4Cert := N 13 [c_109, c_110, c_111, c_112, c_113, c_114, c_115, c_116, c_117, c_118, c_119, c_120, c_121, c_122, c_123, c_124]
private theorem ok_125 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_125 = true := by
  unfold c_125
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_109 (verifyBB4Children_cons ok_110 (verifyBB4Children_cons ok_111 (verifyBB4Children_cons ok_112 (verifyBB4Children_cons ok_113 (verifyBB4Children_cons ok_114 (verifyBB4Children_cons ok_115 (verifyBB4Children_cons ok_116 (verifyBB4Children_cons ok_117 (verifyBB4Children_cons ok_118 (verifyBB4Children_cons ok_119 (verifyBB4Children_cons ok_120 (verifyBB4Children_cons ok_121 (verifyBB4Children_cons ok_122 (verifyBB4Children_cons ok_123 (verifyBB4Children_cons ok_124 (verifyBB4Children_nil)))))))))))))))))

private def c_126 : BB4Cert := N 8 [L 0 9 2, H 10, H 9, L 23 8 1, H 10, C 20 14, L 2 7 1, R 15 9 0, L 4 5 3, H 10, H 9, L 3 6 2, L 2 8 1, R 11 9 0, C 7 2, L 2 10 1]
private theorem ok_126 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_126 = true := by decide

private def c_127 : BB4Cert := N 7 [L 7 8 1, H 14, L 2 6 1, L 7 8 1, R 24 12 0, H 9, H 8, R 12 9 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 12, L 2 6 1, L 3 6 2, R 6 8 1, C 5 6, H 8, L 6 18 1]
private theorem ok_127 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_127 = true := by decide

private def c_128 : BB4Cert := R 0 8 2
private theorem ok_128 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_128 = true := by decide

private def c_129 : BB4Cert := N 11 [H 18, H 16, H 12, H 19, R 6 6 0, H 15, R 2 10 2, R 7 9 0, R 4 8 0, H 16, H 12, H 19, R 6 6 0, H 15, C 10 2, R 6 9 0]
private theorem ok_129 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_129 = true := by decide

private def c_130 : BB4Cert := L 2 11 2
private theorem ok_130 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_130 = true := by decide

private def c_131 : BB4Cert := N 7 [C 3 10, H 12, H 8, L 13 8 2, R 0 8 2, H 9, H 8, R 7 9 0, R 4 12 0, H 12, H 8, L 3 11 3, R 6 6 0, R 12 9 0, H 8, R 6 3 0]
private theorem ok_131 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_131 = true := by decide

private def c_132 : BB4Cert := L 4 5 3
private theorem ok_132 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_132 = true := by decide

private def c_133 : BB4Cert := C 5 2
private theorem ok_133 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_133 = true := by decide

private def c_134 : BB4Cert := N 8 [L 0 9 2, H 10, H 9, L 17 8 1, H 10, L 2 9 1, L 2 7 1, R 9 9 0, L 4 5 3, H 10, H 9, L 3 6 2, L 2 8 1, C 5 4, C 7 2, R 6 7 2]
private theorem ok_134 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_134 = true := by decide

private def c_135 : BB4Cert := N 7 [L 3 6 2, R 7 12 1, L 2 6 1, L 7 8 1, L 3 8 2, R 7 8 0, L 3 8 2, R 7 9 0, L 3 6 2, H 12, L 2 6 1, L 3 6 2, C 6 2, R 7 8 0, C 7 2, R 6 5 1]
private theorem ok_135 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_135 = true := by decide

private def c_136 : BB4Cert := R 7 8 1
private theorem ok_136 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 0)⟩ 3 false c_136 = true := by decide

private def c_137 : BB4Cert := R 7 8 1
private theorem ok_137 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 1)⟩ 3 false c_137 = true := by decide

private def c_138 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 7)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 6), (7, 2), (8, 9), (2, 2), (2, 10), (2, 2), (11, 12), (2, 10), (7, 2)], [(0, 0, 0), (0, 0, 7), (0, 3, 3), (0, 3, 10), (0, 4, 1), (0, 4, 8), (0, 4, 11), (0, 5, 0), (0, 6, 4), (0, 6, 8), (0, 6, 11), (0, 7, 0), (0, 8, 1), (0, 8, 4), (0, 8, 8), (0, 8, 11), (1, 1, 0), (1, 1, 5), (1, 1, 12), (1, 5, 6), (1, 5, 10), (1, 6, 0), (1, 7, 3), (1, 7, 6), (1, 7, 10), (1, 8, 0), (2, 0, 3), (2, 0, 10), (2, 3, 6), (2, 3, 10), (2, 5, 3), (2, 5, 6), (2, 5, 10), (2, 7, 3), (2, 7, 6), (2, 7, 10), (3, 0, 4), (3, 0, 11), (3, 1, 9), (3, 1, 12), (3, 4, 5), (3, 4, 9), (3, 4, 12), (3, 6, 5), (3, 6, 9), (3, 6, 12), (3, 8, 5), (3, 8, 9), (3, 8, 12)]⟩
private theorem ok_138 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 2)⟩ 3 false c_138 = true := by decide

private def c_139 : BB4Cert := L 13 8 1
private theorem ok_139 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_139 = true := by decide

private def c_140 : BB4Cert := R 6 6 0
private theorem ok_140 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 0)⟩ 3 false c_140 = true := by decide

private def c_141 : BB4Cert := R 7 6 0
private theorem ok_141 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 1)⟩ 3 false c_141 = true := by decide

private def c_142 : BB4Cert := R 6 10 0
private theorem ok_142 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_142 = true := by decide

private def c_143 : BB4Cert := R 8 9 1
private theorem ok_143 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 3)⟩ 3 false c_143 = true := by decide

private def c_144 : BB4Cert := R 6 8 0
private theorem ok_144 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_144 = true := by decide

private def c_145 : BB4Cert := R 6 8 0
private theorem ok_145 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 1)⟩ 3 false c_145 = true := by decide

private def c_146 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 2), (2, 8), (2, 9), (10, 11), (2, 2), (6, 9)], [(0, 0, 0), (0, 0, 6), (0, 3, 3), (0, 3, 9), (0, 4, 1), (0, 4, 8), (0, 4, 11), (0, 5, 0), (0, 5, 7), (0, 5, 9), (0, 6, 1), (0, 6, 5), (0, 6, 8), (0, 6, 11), (0, 7, 0), (0, 7, 3), (0, 7, 7), (0, 7, 9), (1, 1, 0), (1, 1, 5), (1, 1, 11), (1, 6, 0), (2, 0, 3), (2, 0, 9), (2, 3, 7), (2, 3, 9), (2, 5, 3), (2, 5, 7), (2, 5, 9), (2, 7, 3), (2, 7, 7), (2, 7, 9), (3, 0, 4), (3, 0, 10), (3, 1, 8), (3, 1, 11), (3, 4, 5), (3, 4, 8), (3, 4, 11), (3, 6, 5), (3, 6, 8), (3, 6, 11)]⟩
private theorem ok_146 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2)⟩ 3 false c_146 = true := by decide

private def c_147 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩
private theorem ok_147 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 3)⟩ 3 false c_147 = true := by decide

private def c_148 : BB4Cert := R 6 6 0
private theorem ok_148 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 0)⟩ 3 false c_148 = true := by decide

private def c_149 : BB4Cert := R 7 6 0
private theorem ok_149 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 1)⟩ 3 false c_149 = true := by decide

private def c_150 : BB4Cert := C 10 2
private theorem ok_150 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 2)⟩ 3 false c_150 = true := by decide

private def c_151 : BB4Cert := R 6 9 0
private theorem ok_151 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 3)⟩ 3 false c_151 = true := by decide

private def c_152 : BB4Cert := N 11 [c_136, c_137, c_138, c_139, c_140, c_141, c_142, c_143, c_144, c_145, c_146, c_147, c_148, c_149, c_150, c_151]
private theorem ok_152 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_152 = true := by
  unfold c_152
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_136 (verifyBB4Children_cons ok_137 (verifyBB4Children_cons ok_138 (verifyBB4Children_cons ok_139 (verifyBB4Children_cons ok_140 (verifyBB4Children_cons ok_141 (verifyBB4Children_cons ok_142 (verifyBB4Children_cons ok_143 (verifyBB4Children_cons ok_144 (verifyBB4Children_cons ok_145 (verifyBB4Children_cons ok_146 (verifyBB4Children_cons ok_147 (verifyBB4Children_cons ok_148 (verifyBB4Children_cons ok_149 (verifyBB4Children_cons ok_150 (verifyBB4Children_cons ok_151 (verifyBB4Children_nil)))))))))))))))))

private def c_153 : BB4Cert := N 11 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 9 7 3, L 12 8 1, L 13 8 1, R 6 6 0, R 9 5 2, R 5 10 0, R 7 9 0, R 5 8 0, R 9 7 3, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (2, 2), (4, 5), (0, 1), (6, 7), (0, 1), (4, 8), (9, 10), (0, 1), (9, 10)], [(0, 0, 0), (0, 0, 6), (0, 0, 9), (0, 3, 3), (0, 3, 7), (0, 3, 8), (0, 3, 10), (0, 5, 0), (0, 5, 1), (0, 5, 3), (0, 5, 4), (0, 5, 5), (0, 5, 6), (0, 5, 7), (0, 5, 8), (0, 5, 9), (0, 5, 10), (1, 1, 0), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 1, 8), (1, 1, 9), (1, 1, 10), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 4), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 4, 8), (1, 4, 9), (1, 4, 10), (2, 0, 3), (2, 0, 7), (2, 0, 8), (2, 0, 10), (2, 3, 3), (2, 3, 7), (2, 3, 8), (2, 3, 10), (2, 5, 3), (2, 5, 7), (2, 5, 8), (2, 5, 10), (3, 0, 4), (3, 0, 9), (3, 1, 5), (3, 1, 8), (3, 1, 10), (3, 4, 5), (3, 4, 8), (3, 4, 10)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 6 6 0, R 9 5 2, C 10 2, R 6 9 0]
private theorem ok_153 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_153 = true := by decide

private def c_154 : BB4Cert := N 8 [H 10, H 20, H 11, L 9 8 1, H 10, H 16, L 2 17 2, R 8 9 0, L 4 11 4, C 5 4, H 11, L 3 8 3, H 10, H 16, C 7 2, R 6 5 0]
private theorem ok_154 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_154 = true := by decide

private def c_155 : BB4Cert := N 7 [C 6 4, R 6 12 1, L 6 10 2, L 9 8 1, R 6 8 0, H 9, H 8, R 7 9 0, C 6 2, R 6 5 0, L 2 8 2, L 3 8 3, R 6 6 0, R 6 8 0, H 8, R 6 3 0]
private theorem ok_155 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_155 = true := by decide

private def c_156 : BB4Cert := N 6 [c_108, c_125, c_126, c_127, c_128, c_129, c_130, c_131, c_132, c_133, c_134, c_135, c_152, c_153, c_154, c_155]
private theorem ok_156 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 0), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_156 = true := by
  unfold c_156
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_108 (verifyBB4Children_cons ok_125 (verifyBB4Children_cons ok_126 (verifyBB4Children_cons ok_127 (verifyBB4Children_cons ok_128 (verifyBB4Children_cons ok_129 (verifyBB4Children_cons ok_130 (verifyBB4Children_cons ok_131 (verifyBB4Children_cons ok_132 (verifyBB4Children_cons ok_133 (verifyBB4Children_cons ok_134 (verifyBB4Children_cons ok_135 (verifyBB4Children_cons ok_152 (verifyBB4Children_cons ok_153 (verifyBB4Children_cons ok_154 (verifyBB4Children_cons ok_155 (verifyBB4Children_nil)))))))))))))))))

private def c_157 : BB4Cert := N 11 [L 0 13 3, L 1 12 2, H 21, L 0 13 3, R 6 7 1, H 13, H 12, R 3 9 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (6, 7), (8, 9), (2, 2), (2, 10), (2, 2), (11, 12), (2, 2), (6, 7), (8, 9)], [(0, 0, 0), (0, 0, 6), (0, 0, 8), (0, 1, 7), (0, 4, 7), (0, 6, 7), (1, 0, 10), (1, 1, 0), (1, 1, 4), (1, 1, 5), (1, 1, 7), (1, 1, 11), (1, 1, 12), (1, 3, 3), (1, 3, 4), (1, 3, 9), (1, 3, 10), (1, 3, 11), (1, 4, 1), (1, 4, 5), (1, 4, 7), (1, 4, 12), (1, 5, 0), (1, 5, 3), (1, 5, 4), (1, 5, 9), (1, 5, 10), (1, 5, 11), (1, 6, 1), (1, 6, 5), (1, 6, 7), (1, 6, 12), (1, 7, 0), (1, 7, 3), (1, 7, 4), (1, 7, 9), (1, 7, 10), (1, 7, 11), (2, 0, 3), (2, 0, 9), (2, 1, 9), (2, 4, 3), (2, 4, 9), (2, 6, 3), (2, 6, 9), (3, 0, 4), (3, 0, 11), (3, 0, 12), (3, 3, 5), (3, 3, 12), (3, 5, 5), (3, 5, 12), (3, 7, 5), (3, 7, 12)]⟩, L 2 10 3, L 26 8 1, R 6 7 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 12, C 10 4]
private theorem ok_157 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 0)⟩ 3 false c_157 = true := by decide

private def c_158 : BB4Cert := N 16 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, L 15 2 1, L 16 1 1, L 11 8 2, H 17, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, L 14 3 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, L 15 2 1, L 16 1 1, L 3 14 4, H 17, L 11 6 2, L 13 4 1, L 1 18 2]
private theorem ok_158 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 1)⟩ 3 false c_158 = true := by decide

private def c_159 : BB4Cert := N 13 [L 0 14 3, L 13 2 1, L 13 1 1, L 11 7 1, L 28 8 1, L 32 8 1, L 15 8 2, L 14 8 3, L 11 6 1, L 13 2 1, L 13 1 1, L 14 8 3, L 15 8 2, L 25 8 1, L 15 8 1, H 15]
private theorem ok_159 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 2)⟩ 3 false c_159 = true := by decide

private def c_160 : BB4Cert := L 12 6 1
private theorem ok_160 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_160 = true := by decide

private def c_161 : BB4Cert := N 11 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 17, H 12, L 15 7 3, R 0 13 2, R 1 12 3, R 6 9 0, R 0 13 2, R 6 7 0, H 17, H 12, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 8 6 2, R 7 5 1, H 15, R 10 8 0]
private theorem ok_161 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 0)⟩ 3 false c_161 = true := by decide

private def c_162 : BB4Cert := R 6 5 0
private theorem ok_162 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 1)⟩ 3 false c_162 = true := by decide

private def c_163 : BB4Cert := L 0 15 3
private theorem ok_163 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_163 = true := by decide

private def c_164 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (2, 7), (8, 9), (2, 2), (2, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 8), (2, 9), (2, 2), (10, 11), (2, 2), (12, 7), (2, 8)], [(0, 0, 0), (0, 0, 6), (0, 0, 12), (0, 1, 7), (0, 6, 7), (1, 0, 8), (1, 1, 0), (1, 1, 5), (1, 1, 6), (1, 1, 11), (1, 1, 12), (1, 3, 3), (1, 3, 9), (1, 5, 1), (1, 5, 7), (1, 5, 8), (1, 6, 0), (1, 6, 5), (1, 6, 6), (1, 6, 11), (1, 6, 12), (1, 7, 3), (1, 7, 9), (1, 9, 1), (1, 9, 7), (1, 9, 8), (2, 0, 3), (2, 0, 9), (2, 4, 3), (2, 4, 9), (2, 5, 3), (2, 5, 9), (2, 8, 3), (2, 8, 9), (2, 9, 3), (2, 9, 9), (3, 0, 4), (3, 0, 10), (3, 3, 4), (3, 3, 5), (3, 3, 10), (3, 3, 11), (3, 7, 4), (3, 7, 5), (3, 7, 10), (3, 7, 11)]⟩
private theorem ok_164 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_164 = true := by decide

private def c_165 : BB4Cert := H 25
private theorem ok_165 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_165 = true := by decide

private def c_166 : BB4Cert := H 15
private theorem ok_166 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_166 = true := by decide

private def c_167 : BB4Cert := R 0 17 2
private theorem ok_167 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_167 = true := by decide

private def c_168 : BB4Cert := R 5 9 0
private theorem ok_168 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_168 = true := by decide

private def c_169 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 3), (2, 2, 1), (2, 2, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩
private theorem ok_169 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_169 = true := by decide

private def c_170 : BB4Cert := R 2 13 2
private theorem ok_170 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_170 = true := by decide

private def c_171 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 3), (2, 2, 1), (2, 2, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩
private theorem ok_171 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_171 = true := by decide

private def c_172 : BB4Cert := R 5 11 1
private theorem ok_172 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_172 = true := by decide

private def c_173 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (2, 7), (8, 9), (2, 2), (2, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 2), (2, 8), (9, 10), (2, 2), (6, 7)], [(0, 0, 0), (0, 0, 6), (0, 1, 7), (0, 6, 7), (1, 1, 0), (1, 1, 5), (1, 1, 10), (1, 3, 3), (1, 3, 8), (1, 5, 1), (1, 5, 7), (1, 6, 0), (1, 6, 5), (1, 6, 10), (1, 7, 3), (1, 7, 8), (1, 9, 1), (1, 9, 7), (2, 0, 3), (2, 0, 8), (2, 4, 3), (2, 4, 8), (2, 5, 3), (2, 5, 8), (2, 8, 3), (2, 8, 8), (2, 9, 3), (2, 9, 8), (3, 0, 4), (3, 0, 9), (3, 3, 4), (3, 3, 5), (3, 3, 9), (3, 3, 10), (3, 7, 4), (3, 7, 5), (3, 7, 9), (3, 7, 10)]⟩
private theorem ok_173 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_173 = true := by decide

private def c_174 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 3), (2, 2, 1), (2, 2, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩
private theorem ok_174 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_174 = true := by decide

private def c_175 : BB4Cert := R 8 10 3
private theorem ok_175 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_175 = true := by decide

private def c_176 : BB4Cert := R 5 9 0
private theorem ok_176 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_176 = true := by decide

private def c_177 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 2, 1), (2, 2, 3), (2, 3, 1), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩
private theorem ok_177 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_177 = true := by decide

private def c_178 : BB4Cert := C 10 4
private theorem ok_178 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_178 = true := by decide

private def c_179 : BB4Cert := N 13 [c_163, c_164, c_165, c_166, c_167, c_168, c_169, c_170, c_171, c_172, c_173, c_174, c_175, c_176, c_177, c_178]
private theorem ok_179 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_179 = true := by
  unfold c_179
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_163 (verifyBB4Children_cons ok_164 (verifyBB4Children_cons ok_165 (verifyBB4Children_cons ok_166 (verifyBB4Children_cons ok_167 (verifyBB4Children_cons ok_168 (verifyBB4Children_cons ok_169 (verifyBB4Children_cons ok_170 (verifyBB4Children_cons ok_171 (verifyBB4Children_cons ok_172 (verifyBB4Children_cons ok_173 (verifyBB4Children_cons ok_174 (verifyBB4Children_cons ok_175 (verifyBB4Children_cons ok_176 (verifyBB4Children_cons ok_177 (verifyBB4Children_cons ok_178 (verifyBB4Children_nil)))))))))))))))))

private def c_180 : BB4Cert := R 7 8 1
private theorem ok_180 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 3)⟩ 3 false c_180 = true := by decide

private def c_181 : BB4Cert := L 0 13 3
private theorem ok_181 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_181 = true := by decide

private def c_182 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 8), (2, 9), (2, 2), (10, 11), (2, 2), (12, 7), (2, 8)], [(0, 0, 0), (0, 0, 6), (0, 0, 12), (0, 1, 7), (0, 5, 7), (0, 8, 7), (1, 0, 8), (1, 1, 0), (1, 1, 5), (1, 1, 6), (1, 1, 11), (1, 1, 12), (1, 3, 3), (1, 3, 9), (1, 4, 1), (1, 4, 7), (1, 4, 8), (1, 5, 0), (1, 5, 5), (1, 5, 6), (1, 5, 11), (1, 5, 12), (1, 6, 3), (1, 6, 9), (1, 7, 1), (1, 7, 7), (1, 7, 8), (1, 8, 0), (1, 8, 5), (1, 8, 6), (1, 8, 11), (1, 8, 12), (2, 0, 3), (2, 0, 9), (2, 4, 3), (2, 4, 9), (2, 7, 3), (2, 7, 9), (3, 0, 4), (3, 0, 10), (3, 3, 5), (3, 3, 11), (3, 6, 5), (3, 6, 11)]⟩
private theorem ok_182 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_182 = true := by decide

private def c_183 : BB4Cert := H 21
private theorem ok_183 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_183 = true := by decide

private def c_184 : BB4Cert := L 29 17 1
private theorem ok_184 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_184 = true := by decide

private def c_185 : BB4Cert := R 0 15 2
private theorem ok_185 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_185 = true := by decide

private def c_186 : BB4Cert := R 5 7 0
private theorem ok_186 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_186 = true := by decide

private def c_187 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 3), (2, 2, 1), (2, 2, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩
private theorem ok_187 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_187 = true := by decide

private def c_188 : BB4Cert := R 4 9 0
private theorem ok_188 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_188 = true := by decide

private def c_189 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩
private theorem ok_189 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_189 = true := by decide

private def c_190 : BB4Cert := R 5 9 1
private theorem ok_190 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_190 = true := by decide

private def c_191 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 2), (2, 8), (9, 10), (2, 2), (6, 7)], [(0, 0, 0), (0, 0, 6), (0, 1, 7), (0, 5, 7), (0, 8, 7), (1, 1, 0), (1, 1, 5), (1, 1, 10), (1, 3, 3), (1, 3, 8), (1, 4, 1), (1, 4, 7), (1, 5, 0), (1, 5, 5), (1, 5, 10), (1, 6, 3), (1, 6, 8), (1, 7, 1), (1, 7, 7), (1, 8, 0), (1, 8, 5), (1, 8, 10), (2, 0, 3), (2, 0, 8), (2, 4, 3), (2, 4, 8), (2, 7, 3), (2, 7, 8), (3, 0, 4), (3, 0, 9), (3, 3, 5), (3, 3, 10), (3, 6, 5), (3, 6, 10)]⟩
private theorem ok_191 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_191 = true := by decide

private def c_192 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩
private theorem ok_192 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_192 = true := by decide

private def c_193 : BB4Cert := R 8 8 3
private theorem ok_193 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_193 = true := by decide

private def c_194 : BB4Cert := R 5 7 0
private theorem ok_194 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_194 = true := by decide

private def c_195 : BB4Cert := G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 1), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩
private theorem ok_195 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_195 = true := by decide

private def c_196 : BB4Cert := C 10 2
private theorem ok_196 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_196 = true := by decide

private def c_197 : BB4Cert := N 11 [c_181, c_182, c_183, c_184, c_185, c_186, c_187, c_188, c_189, c_190, c_191, c_192, c_193, c_194, c_195, c_196]
private theorem ok_197 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_197 = true := by
  unfold c_197
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_181 (verifyBB4Children_cons ok_182 (verifyBB4Children_cons ok_183 (verifyBB4Children_cons ok_184 (verifyBB4Children_cons ok_185 (verifyBB4Children_cons ok_186 (verifyBB4Children_cons ok_187 (verifyBB4Children_cons ok_188 (verifyBB4Children_cons ok_189 (verifyBB4Children_cons ok_190 (verifyBB4Children_cons ok_191 (verifyBB4Children_cons ok_192 (verifyBB4Children_cons ok_193 (verifyBB4Children_cons ok_194 (verifyBB4Children_cons ok_195 (verifyBB4Children_cons ok_196 (verifyBB4Children_nil)))))))))))))))))

private def c_198 : BB4Cert := R 5 7 0
private theorem ok_198 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 1)⟩ 3 false c_198 = true := by decide

private def c_199 : BB4Cert := N 13 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, L 13 2 1, L 13 1 1, L 11 7 1, H 14, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, C 12 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, L 13 2 1, L 13 1 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, H 14, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, L 11 3 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 3)]⟩]
private theorem ok_199 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2)⟩ 3 false c_199 = true := by decide

private def c_200 : BB4Cert := G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩
private theorem ok_200 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 3)⟩ 3 false c_200 = true := by decide

private def c_201 : BB4Cert := N 11 [L 0 15 3, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, L 12 12 1, R 7 7 1, R 0 13 2, R 5 12 0, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 7), (0, 3, 3), (0, 3, 7), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 3), (2, 0, 7), (2, 2, 3), (2, 2, 7), (2, 3, 3), (2, 6, 1), (2, 6, 3), (2, 6, 7), (2, 7, 3), (3, 0, 6), (3, 1, 6), (3, 1, 7), (3, 3, 2), (3, 3, 6), (3, 3, 7), (3, 7, 2), (3, 7, 6), (3, 7, 7)]⟩, R 8 6 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 5 7 0, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, C 10 2, R 8 6 2, R 7 5 1, H 15, R 8 6 2]
private theorem ok_201 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 0)⟩ 3 false c_201 = true := by decide

private def c_202 : BB4Cert := R 6 5 0
private theorem ok_202 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 1)⟩ 3 false c_202 = true := by decide

private def c_203 : BB4Cert := C 9 2
private theorem ok_203 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 2)⟩ 3 false c_203 = true := by decide

private def c_204 : BB4Cert := N 14 [L 0 19 4, R 10 9 0, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 1), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 0 16 2, R 5 15 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 3), (2, 2, 1), (2, 2, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 12 3 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 5 10 0, R 10 7 0, R 10 5 0, R 8 9 2, R 7 8 1, R 11 5 0, R 12 3 0]
private theorem ok_204 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 3)⟩ 3 false c_204 = true := by decide

private def c_205 : BB4Cert := N 10 [c_157, c_158, c_159, c_160, c_161, c_162, c_179, c_180, c_197, c_198, c_199, c_200, c_201, c_202, c_203, c_204]
private theorem ok_205 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_205 = true := by
  unfold c_205
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_157 (verifyBB4Children_cons ok_158 (verifyBB4Children_cons ok_159 (verifyBB4Children_cons ok_160 (verifyBB4Children_cons ok_161 (verifyBB4Children_cons ok_162 (verifyBB4Children_cons ok_179 (verifyBB4Children_cons ok_180 (verifyBB4Children_cons ok_197 (verifyBB4Children_cons ok_198 (verifyBB4Children_cons ok_199 (verifyBB4Children_cons ok_200 (verifyBB4Children_cons ok_201 (verifyBB4Children_cons ok_202 (verifyBB4Children_cons ok_203 (verifyBB4Children_cons ok_204 (verifyBB4Children_nil)))))))))))))))))

private def c_206 : BB4Cert := N 8 [L 0 9 2, H 10, H 9, H 12, H 16, H 10, H 9, C 3 6, H 11, H 10, H 9, L 3 6 2, H 16, L 1 8 1, H 9, C 7 4]
private theorem ok_206 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 0)⟩ 3 false c_206 = true := by decide

private def c_207 : BB4Cert := N 9 [H 10, C 8 2, L 2 8 1, L 7 10 1, H 10, L 1 12 1, H 12, L 1 10 1, H 10, L 13 2 1, L 2 8 1, L 3 10 2, H 10, R 6 12 2, C 6 4, H 17]
private theorem ok_207 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 1)⟩ 3 false c_207 = true := by decide

private def c_208 : BB4Cert := L 2 6 1
private theorem ok_208 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 2)⟩ 3 false c_208 = true := by decide

private def c_209 : BB4Cert := H 13
private theorem ok_209 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_209 = true := by decide

private def c_210 : BB4Cert := C 11 2
private theorem ok_210 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 0 1), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_210 = true := by decide

private def c_211 : BB4Cert := L 8 6 1
private theorem ok_211 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_211 = true := by decide

private def c_212 : BB4Cert := L 7 6 1
private theorem ok_212 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_212 = true := by decide

private def c_213 : BB4Cert := H 19
private theorem ok_213 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_213 = true := by decide

private def c_214 : BB4Cert := H 19
private theorem ok_214 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_214 = true := by decide

private def c_215 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (6, 2), (2, 7), (8, 9), (10, 11), (6, 2), (2, 7), (6, 2), (2, 7)], [(0, 1), (2, 3), (2, 2), (4, 5), (6, 7), (8, 9), (10, 11), (2, 3), (0, 1), (4, 12), (6, 7), (8, 9), (13, 14), (6, 7), (13, 14)], [(0, 0, 0), (0, 0, 8), (0, 0, 13), (0, 3, 8), (0, 3, 13), (0, 6, 8), (0, 6, 13), (0, 7, 8), (0, 7, 13), (1, 1, 0), (1, 1, 5), (1, 1, 8), (1, 1, 11), (1, 1, 12), (1, 1, 14), (1, 5, 5), (1, 5, 11), (1, 5, 12), (1, 5, 14), (1, 9, 5), (1, 9, 11), (1, 9, 12), (1, 9, 14), (1, 11, 5), (1, 11, 11), (1, 11, 12), (1, 11, 14), (2, 0, 3), (2, 0, 12), (2, 3, 3), (2, 3, 6), (2, 3, 9), (2, 3, 12), (2, 3, 14), (2, 4, 4), (2, 4, 10), (2, 4, 13), (2, 6, 3), (2, 6, 6), (2, 6, 9), (2, 6, 12), (2, 6, 14), (2, 7, 3), (2, 7, 6), (2, 7, 9), (2, 7, 12), (2, 7, 14), (2, 8, 4), (2, 8, 10), (2, 8, 13), (2, 10, 4), (2, 10, 10), (2, 10, 13), (3, 0, 4), (3, 0, 7), (3, 0, 10), (3, 0, 13), (3, 1, 5), (3, 1, 11), (3, 1, 12), (3, 1, 14), (3, 3, 7), (3, 4, 4), (3, 4, 10), (3, 4, 13), (3, 5, 5), (3, 5, 11), (3, 5, 12), (3, 5, 14), (3, 6, 7), (3, 7, 7), (3, 8, 4), (3, 8, 10), (3, 8, 13), (3, 9, 5), (3, 9, 11), (3, 9, 12), (3, 9, 14), (3, 10, 4), (3, 10, 10), (3, 10, 13), (3, 11, 5), (3, 11, 11), (3, 11, 12), (3, 11, 14)]⟩
private theorem ok_215 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_215 = true := by decide

private def c_216 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (4, 5)], [(0, 1), (2, 3), (2, 2), (4, 5), (6, 7), (8, 9), (10, 11), (2, 3), (0, 1), (4, 12), (6, 7), (8, 9), (13, 14), (6, 7), (13, 14)], [(0, 0, 0), (0, 0, 8), (0, 0, 13), (0, 3, 8), (0, 3, 13), (0, 6, 8), (0, 6, 13), (1, 1, 0), (1, 1, 5), (1, 1, 8), (1, 1, 11), (1, 1, 12), (1, 1, 14), (1, 5, 5), (1, 5, 11), (1, 5, 12), (1, 5, 14), (2, 0, 3), (2, 0, 12), (2, 3, 3), (2, 3, 6), (2, 3, 9), (2, 3, 12), (2, 3, 14), (2, 6, 3), (2, 6, 6), (2, 6, 9), (2, 6, 12), (2, 6, 14), (3, 0, 4), (3, 0, 7), (3, 0, 10), (3, 0, 13), (3, 1, 5), (3, 1, 11), (3, 1, 12), (3, 1, 14), (3, 3, 7), (3, 4, 4), (3, 4, 10), (3, 4, 13), (3, 5, 5), (3, 5, 11), (3, 5, 12), (3, 5, 14), (3, 6, 7)]⟩
private theorem ok_216 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_216 = true := by decide

private def c_217 : BB4Cert := H 13
private theorem ok_217 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_217 = true := by decide

private def c_218 : BB4Cert := L 5 8 2
private theorem ok_218 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_218 = true := by decide

private def c_219 : BB4Cert := L 8 6 1
private theorem ok_219 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_219 = true := by decide

private def c_220 : BB4Cert := L 7 6 1
private theorem ok_220 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_220 = true := by decide

private def c_221 : BB4Cert := L 18 10 1
private theorem ok_221 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_221 = true := by decide

private def c_222 : BB4Cert := L 6 8 1
private theorem ok_222 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_222 = true := by decide

private def c_223 : BB4Cert := G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (2, 0, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩
private theorem ok_223 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_223 = true := by decide

private def c_224 : BB4Cert := H 14
private theorem ok_224 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_224 = true := by decide

private def c_225 : BB4Cert := N 12 [c_209, c_210, c_211, c_212, c_213, c_214, c_215, c_216, c_217, c_218, c_219, c_220, c_221, c_222, c_223, c_224]
private theorem ok_225 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_225 = true := by
  unfold c_225
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_209 (verifyBB4Children_cons ok_210 (verifyBB4Children_cons ok_211 (verifyBB4Children_cons ok_212 (verifyBB4Children_cons ok_213 (verifyBB4Children_cons ok_214 (verifyBB4Children_cons ok_215 (verifyBB4Children_cons ok_216 (verifyBB4Children_cons ok_217 (verifyBB4Children_cons ok_218 (verifyBB4Children_cons ok_219 (verifyBB4Children_cons ok_220 (verifyBB4Children_cons ok_221 (verifyBB4Children_cons ok_222 (verifyBB4Children_cons ok_223 (verifyBB4Children_cons ok_224 (verifyBB4Children_nil)))))))))))))))))

private def c_226 : BB4Cert := N 8 [L 0 14 2, L 1 8 1, H 9, H 14, R 0 10 2, H 10, H 16, R 0 10 2, H 16, L 1 8 1, H 9, L 3 8 2, R 6 6 1, H 10, H 12, R 7 8 0]
private theorem ok_226 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 0)⟩ 3 false c_226 = true := by decide

private def c_227 : BB4Cert := N 12 [H 13, C 11 2, H 23, L 22 10 1, H 17, R 11 4 0, R 12 1 0, R 11 4 0, H 13, R 8 5 0, R 2 11 2, R 10 3 0, R 6 9 1, R 6 8 1, R 12 1 0, H 14]
private theorem ok_227 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 1)⟩ 3 false c_227 = true := by decide

private def c_228 : BB4Cert := N 10 [L 0 11 2, H 12, H 11, H 14, C 0 14, C 2 12, L 2 9 1, C 2 10, L 4 7 3, H 12, H 11, L 3 8 2, R 6 10 2, C 5 6, L 2 11 1, C 7 4]
private theorem ok_228 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2)⟩ 3 false c_228 = true := by decide

private def c_229 : BB4Cert := N 13 [H 14, C 12 2, R 8 7 0, R 9 5 0, H 18, R 12 4 0, R 13 1 0, R 10 4 1, H 14, R 8 8 0, R 6 8 1, R 8 6 0, R 6 10 1, R 6 9 1, R 13 1 0, H 15]
private theorem ok_229 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 3)⟩ 3 false c_229 = true := by decide

private def c_230 : BB4Cert := N 8 [L 0 9 2, H 10, H 9, H 12, C 0 12, C 4 8, L 2 7 1, C 4 6, L 4 5 3, H 10, H 9, L 3 6 2, R 6 8 2, C 5 4, L 4 7 3, C 7 2]
private theorem ok_230 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_230 = true := by decide

private def c_231 : BB4Cert := N 12 [L 0 13 2, L 11 2 1, L 12 1 1, L 7 10 1, H 13, L 8 5 2, L 2 11 1, L 10 3 1, L 4 9 3, L 11 2 1, L 12 1 1, L 3 10 2, H 13, L 5 8 2, L 9 4 1, L 7 6 1]
private theorem ok_231 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 1)⟩ 3 false c_231 = true := by decide

private def c_232 : BB4Cert := L 2 6 1
private theorem ok_232 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 2)⟩ 3 false c_232 = true := by decide

private def c_233 : BB4Cert := L 3 6 2
private theorem ok_233 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 3)⟩ 3 false c_233 = true := by decide

private def c_234 : BB4Cert := N 8 [L 0 11 2, H 10, L 2 10 1, H 12, R 0 10 2, H 10, L 2 13 2, R 6 6 1, L 4 7 3, C 5 4, L 2 10 1, C 7 2, R 6 6 1, H 10, H 12, R 6 6 1]
private theorem ok_234 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 0)⟩ 3 false c_234 = true := by decide

private def c_235 : BB4Cert := N 12 [H 13, C 11 2, C 9 4, R 6 9 1, H 17, R 11 4 0, R 12 1 0, R 11 4 0, H 13, R 8 5 0, R 6 7 1, R 10 3 0, R 6 9 1, R 6 8 1, R 12 1 0, H 14]
private theorem ok_235 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 1)⟩ 3 false c_235 = true := by decide

private def c_236 : BB4Cert := C 6 2
private theorem ok_236 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 2)⟩ 3 false c_236 = true := by decide

private def c_237 : BB4Cert := N 11 [L 0 15 3, H 13, L 12 14 2, H 24, R 0 13 2, H 13, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 7), (0, 3, 3), (0, 3, 7), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (2, 0, 3), (2, 0, 7), (2, 2, 3), (2, 2, 7), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 6, 1), (2, 6, 3), (2, 6, 7), (3, 0, 6), (3, 1, 3), (3, 1, 6), (3, 1, 7), (3, 3, 1), (3, 3, 2), (3, 3, 3), (3, 3, 6), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 2), (3, 7, 3), (3, 7, 6), (3, 7, 7)]⟩, R 9 3 0, G ⟨3, [0, 1, 3, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 7), (0, 3, 3), (0, 3, 7), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (2, 0, 3), (2, 3, 1), (2, 3, 3), (2, 3, 7), (3, 0, 6), (3, 1, 3), (3, 1, 7), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, R 5 7 0, R 7 7 0, R 7 5 0, R 6 9 1, H 13, R 8 5 0, R 9 3 0]
private theorem ok_237 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 3)⟩ 3 false c_237 = true := by decide

private def c_238 : BB4Cert := N 7 [c_206, c_207, c_208, c_225, c_226, c_227, c_228, c_229, c_230, c_231, c_232, c_233, c_234, c_235, c_236, c_237]
private theorem ok_238 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_238 = true := by
  unfold c_238
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_206 (verifyBB4Children_cons ok_207 (verifyBB4Children_cons ok_208 (verifyBB4Children_cons ok_225 (verifyBB4Children_cons ok_226 (verifyBB4Children_cons ok_227 (verifyBB4Children_cons ok_228 (verifyBB4Children_cons ok_229 (verifyBB4Children_cons ok_230 (verifyBB4Children_cons ok_231 (verifyBB4Children_cons ok_232 (verifyBB4Children_cons ok_233 (verifyBB4Children_cons ok_234 (verifyBB4Children_cons ok_235 (verifyBB4Children_cons ok_236 (verifyBB4Children_cons ok_237 (verifyBB4Children_nil)))))))))))))))))

private def c_239 : BB4Cert := N 6 [N 7 [L 0 9 2, H 12, L 2 6 1, L 0 9 2, R 0 13 2, H 9, H 8, R 3 21 1, L 4 5 3, H 12, L 2 6 1, L 0 9 2, R 12 9 1, L 0 11 2, H 8, C 6 4], N 9 [L 0 11 2, H 14, L 2 8 1, H 12, R 0 12 2, R 12 3 0, L 2 11 1, L 1 10 1, L 4 7 3, H 16, L 2 8 1, H 12, R 9 10 0, R 12 3 0, H 18, C 6 4], N 9 [L 0 10 2, L 9 2 1, L 9 1 1, H 14, H 13, L 2 12 1, L 2 9 1, L 3 7 2, H 13, L 9 2 1, L 9 1 1, L 3 7 2, H 13, L 1 9 1, L 2 11 1, H 11], N 13 [L 0 15 2, H 18, L 2 12 1, L 8 6 1, L 6 16 1, R 25 3 0, L 2 15 1, L 8 9 1, L 4 11 3, L 7 8 1, L 2 12 1, L 8 6 1, L 6 12 1, R 29 3 0, L 7 8 1, L 6 8 1], N 7 [L 0 18 2, H 13, H 8, C 8 5, R 0 8 2, H 9, H 8, R 0 14 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 13, H 8, L 3 9 3, R 7 6 0, R 5 7 0, H 8, R 9 8 0], N 9 [R 5 9 0, H 16, H 10, H 14, R 0 11 2, R 7 3 0, H 16, H 12, H 14, H 18, H 10, H 18, H 18, R 7 3 0, R 6 5 0, H 12], N 9 [L 0 11 2, H 14, H 15, H 11, R 0 12 2, H 12, L 2 11 2, H 16, L 4 7 4, H 16, L 2 8 2, L 2 9 2, R 9 10 0, H 12, L 2 15 2, C 6 4], N 12 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 3 18, R 24 12 0, R 7 10 0, R 0 14 2, R 10 3 0, R 2 14 2, R 7 6 0, R 4 10 0, R 5 8 0, R 23 12 0, R 6 8 0, R 6 12 0, R 10 3 0, R 6 8 0, R 7 6 0], N 7 [L 0 9 2, H 12, L 2 6 1, L 7 5 1, R 0 10 2, R 10 3 0, L 2 9 1, R 12 5 0, L 4 5 3, H 12, L 2 6 1, L 4 5 3, R 7 8 0, R 10 3 0, L 4 9 3, C 6 2], C 5 2, N 9 [L 0 10 2, L 9 2 1, L 9 1 1, H 14, H 10, L 2 10 1, L 2 8 1, C 8 2, L 4 6 3, L 9 2 1, L 9 1 1, L 3 7 2, H 10, L 5 5 2, L 7 3 1, L 2 9 1], L 3 6 2, N 7 [C 0 11, H 18, L 6 16 2, R 13 5 1, R 0 16 2, H 9, H 8, R 12 6 0, L 4 7 4, R 5 10 0, L 2 12 2, C 6 2, R 7 6 0, R 11 3 0, H 8, R 9 6 0], N 9 [L 0 13 3, H 20, R 73 5 0, R 5 9 0, R 0 11 2, R 7 3 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 3), (2, 2, 1), (2, 2, 3), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 15 5 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 5 5 0, R 5 7 0, R 10 5 0, R 12 5 2, R 7 3 0, R 6 5 0, R 10 5 1], C 6 2, N 9 [L 0 13 3, H 20, L 12 12 2, L 14 8 1, R 0 11 2, R 8 3 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 2, 1), (2, 2, 3), (3, 0, 2), (3, 1, 2), (3, 2, 2), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 7 3 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 5 5 0, R 6 7 1, R 6 5 0, R 6 9 0, R 8 3 1, R 6 5 0, R 7 3 0]]
private theorem ok_239 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 3), none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_239 = true := by decide

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_3, c_36, c_53, c_70, c_71, c_104, c_105, c_106, c_107, c_156, c_205, c_238, c_239]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_53 (verifyBB4Children_cons ok_70 (verifyBB4Children_cons ok_71 (verifyBB4Children_cons ok_104 (verifyBB4Children_cons ok_105 (verifyBB4Children_cons ok_106 (verifyBB4Children_cons ok_107 (verifyBB4Children_cons ok_156 (verifyBB4Children_cons ok_205 (verifyBB4Children_cons ok_238 (verifyBB4Children_cons ok_239 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_8_11_8
