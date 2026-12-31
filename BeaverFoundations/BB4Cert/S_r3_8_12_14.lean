import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_8_12_14

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := C 3 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 0 0 0), some (tr4 1 1 0), none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := N 5 [C 0 9, L 7 2 1, R 0 7 0, N 6 [C 0 7, L 7 2 1, L 7 2 1, H 7, C 0 7, L 7 2 1, L 7 2 1, H 7, C 5 3, L 7 2 1, L 7 2 1, H 7, R 0 7 0, C 1 6, H 9, H 7], R 0 6 0, L 9 2 1, C 1 6, N 6 [R 0 7 0, C 1 6, L 10 2 1, H 8, R 0 7 0, G ⟨4, [0, 1, 2, 3, 4, 8], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 1, 1), (0, 1, 5), (1, 0, 0), (1, 0, 1), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 2, 4), (1, 4, 0), (1, 4, 1), (1, 4, 4), (1, 4, 5), (1, 8, 4), (1, 8, 5), (2, 0, 2), (2, 0, 3), (2, 0, 10), (2, 0, 11), (2, 1, 10), (2, 2, 2), (2, 2, 10), (2, 3, 0), (2, 3, 2), (2, 3, 10), (2, 4, 10), (2, 8, 2), (2, 8, 3), (2, 8, 10), (2, 8, 11), (3, 0, 0), (3, 0, 2), (3, 0, 10), (3, 2, 0), (3, 2, 2), (3, 2, 10), (3, 8, 0), (3, 8, 2), (3, 8, 10)]⟩, R 0 13 0, R 6 1 0, R 5 3 0, R 0 11 0, L 10 2 1, H 8, R 0 7 0, R 1 6 1, R 4 3 1, R 6 1 0], R 0 8 0, L 7 2 1, C 2 4, N 6 [H 26, L 7 2 1, L 7 2 1, H 7, H 10, H 8, R 0 8 0, H 8, L 5 3 1, L 7 2 1, L 7 2 1, H 7, C 3 4, C 5 2, R 0 8 0, H 8], R 0 6 0, R 1 5 1, C 4 2, N 6 [C 3 4, C 5 2, R 0 8 0, H 7, R 0 7 0, R 5 6 0, R 1 7 1, R 6 1 0, R 0 9 0, H 8, R 2 5 0, H 7, R 0 7 0, R 1 6 1, R 4 3 1, R 6 1 0]]
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 0 0 1), some (tr4 1 1 0), none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := R 0 6 0
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 0 0 2), some (tr4 1 1 0), none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := N 5 [C 0 9, N 6 [C 0 7, H 9, H 8, H 7, C 0 7, H 9, H 8, H 7, R 8 9 1, H 9, H 8, H 7, R 0 7 0, C 1 6, H 11, H 7], R 0 7 0, N 7 [C 0 8, L 7 3 1, C 7 2, C 7 1, C 0 8, L 7 3 2, C 7 2, C 7 1, H 9, L 7 3 1, L 7 2 1, L 7 1 1, C 5 9, C 1 7, C 6 3, R 7 1 0], R 0 6 0, N 11 [L 0 12 3, L 9 3 1, L 10 2 1, L 11 1 1, H 13, L 9 3 1, C 10 2, H 14, H 13, L 9 3 1, L 10 2 1, L 11 1 1, H 13, G ⟨4, [0, 1, 2, 3, 6, 7, 14, 15], [0, 1, 2, 3, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 1, 1), (0, 1, 7), (0, 1, 15), (0, 7, 1), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 15, 0), (0, 15, 1), (0, 15, 3), (0, 15, 7), (0, 15, 15), (1, 0, 2), (1, 0, 6), (1, 0, 14), (1, 1, 0), (1, 1, 6), (1, 1, 14), (1, 2, 0), (1, 2, 6), (1, 2, 14), (1, 6, 2), (1, 6, 6), (1, 6, 14), (1, 14, 0), (1, 14, 2), (1, 14, 6), (1, 14, 14), (1, 15, 0), (2, 0, 3), (2, 0, 6), (2, 0, 14), (2, 0, 15), (2, 1, 2), (2, 1, 14), (2, 3, 0), (2, 3, 3), (2, 3, 6), (2, 3, 7), (2, 3, 14), (2, 3, 15), (2, 7, 2), (2, 7, 3), (2, 7, 6), (2, 7, 14), (2, 15, 0), (2, 15, 1), (2, 15, 2), (2, 15, 3), (2, 15, 6), (2, 15, 7), (2, 15, 14), (2, 15, 15), (3, 0, 5), (3, 0, 12), (3, 0, 13), (3, 1, 1), (3, 1, 13), (3, 3, 5), (3, 3, 13), (3, 7, 1), (3, 7, 5), (3, 7, 13), (3, 15, 1), (3, 15, 5), (3, 15, 13)]⟩, L 7 5 1, H 14], N 7 [C 0 13, H 8, R 0 9 0, C 10 1, R 0 8 0, L 11 3 1, C 6 2, R 7 1 0, R 0 10 0, H 8, C 2 6, R 0 10 0, R 0 8 0, R 1 7 1, C 4 4, R 7 1 0], N 6 [R 0 7 0, C 1 6, C 9 2, C 9 1, R 0 7 0, H 14, C 6 2, R 6 1 0, H 8, R 0 11 0, L 9 2 1, L 11 1 1, R 0 7 0, R 1 6 1, R 4 3 1, R 6 1 0], R 0 8 0, N 6 [H 28, H 9, H 8, H 7, H 12, H 10, R 0 8 0, H 10, C 8 6, H 9, H 8, H 7, C 3 4, R 1 7 1, R 0 8 0, C 5 2], C 2 4, N 7 [G ⟨4, [0, 1, 3, 7, 15], [0, 1, 3, 6, 7, 12, 14, 15], [(0, 0, 0), (0, 0, 12), (0, 1, 1), (0, 1, 7), (0, 1, 15), (0, 7, 1), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 15, 0), (0, 15, 1), (0, 15, 3), (0, 15, 7), (0, 15, 15), (1, 1, 0), (1, 1, 6), (1, 1, 14), (1, 15, 0), (2, 0, 3), (2, 0, 15), (2, 3, 0), (2, 3, 3), (2, 3, 7), (2, 3, 15), (2, 7, 3), (2, 15, 0), (2, 15, 1), (2, 15, 3), (2, 15, 7), (2, 15, 15), (3, 0, 3), (3, 0, 6), (3, 0, 14), (3, 0, 15), (3, 1, 1), (3, 1, 7), (3, 1, 15), (3, 3, 3), (3, 3, 7), (3, 3, 15), (3, 7, 1), (3, 7, 3), (3, 7, 7), (3, 7, 15), (3, 15, 1), (3, 15, 3), (3, 15, 7), (3, 15, 15)]⟩, L 7 3 1, L 7 2 1, L 7 1 1, G ⟨3, [0, 1, 3, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 7), (0, 1, 1), (0, 3, 0), (0, 3, 1), (0, 3, 3), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 7, 0), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 1, 7), (2, 3, 0), (2, 3, 3), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 0, 3), (3, 0, 6), (3, 0, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, H 8, C 2 6, C 6 2, H 9, L 7 3 1, L 7 2 1, L 7 1 1, G ⟨3, [0, 1, 3, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 1, 1), (0, 1, 3), (0, 1, 7), (0, 7, 0), (0, 7, 1), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 7, 0), (2, 0, 3), (2, 3, 0), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 0, 3), (3, 0, 6), (3, 0, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, H 8, G ⟨3, [0, 1, 3, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 1, 1), (0, 3, 1), (0, 3, 3), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 7, 0), (2, 0, 3), (2, 1, 3), (2, 1, 7), (2, 3, 0), (2, 3, 3), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 0, 3), (3, 0, 6), (3, 0, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, L 5 3 1], R 0 6 0, R 1 5 1, C 4 2, N 6 [C 3 4, H 7, R 0 8 0, C 5 2, R 0 7 0, H 11, C 6 2, R 6 1 0, R 0 9 0, H 7, R 2 5 0, R 5 3 0, R 0 7 0, R 1 6 1, R 4 3 1, R 6 1 0]]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 0 0 3), some (tr4 1 1 0), none, none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 5 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 0 1 0), some (tr4 1 1 0), none, none⟩ 2 false c_4 = true := by decide

private def c_5 : BB4Cert := N 7 [R 0 8 0, R 1 7 1, C 4 4, N 8 [C 3 6, H 10, R 0 10 0, H 9, R 0 9 0, C 5 4, R 4 5 0, R 8 1 0, R 0 11 0, H 10, R 2 7 0, H 9, R 0 9 0, R 1 8 1, R 4 5 0, R 8 1 0], R 0 8 0, R 5 3 1, R 4 4 0, N 8 [R 0 9 0, C 5 4, R 4 5 0, H 11, R 0 9 0, R 5 4 1, R 4 5 0, R 8 1 0, R 7 3 0, H 12, R 6 3 0, H 11, R 0 9 0, R 1 8 1, R 4 5 0, R 8 1 0], R 0 12 0, R 0 12 0, C 6 2, N 8 [C 6 4, H 10, H 12, H 9, R 3 6 0, C 7 2, R 0 10 0, H 9, R 2 8 0, H 10, R 0 12 0, H 9, R 3 6 0, H 10, R 0 10 0, H 9], R 0 8 0, R 1 7 1, R 4 4 0, N 8 [R 3 6 0, C 7 2, R 0 10 0, H 9, R 0 9 0, R 5 4 1, R 4 5 0, R 8 1 0, R 0 11 0, H 10, R 2 7 0, H 9, R 0 9 0, R 1 8 1, R 4 5 0, R 8 1 0]]
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 0 1 1), some (tr4 1 1 0), none, none⟩ 2 false c_5 = true := by decide

private def c_6 : BB4Cert := R 4 1 0
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 0 1 2), some (tr4 1 1 0), none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := N 5 [R 0 6 0, R 1 5 1, C 4 2, N 7 [C 0 13, H 8, R 0 9 0, C 9 1, R 0 8 0, R 7 3 0, C 14 1, C 11 1, R 0 10 0, H 8, C 2 6, L 9 1 1, R 0 8 0, R 1 7 1, C 4 4, C 6 2], R 0 6 0, N 8 [R 0 9 0, R 1 11 1, R 4 5 0, C 5 4, R 0 9 0, R 6 3 1, R 4 5 0, R 5 4 0, H 10, R 2 13 0, C 7 2, H 10, R 0 9 0, R 1 8 1, R 4 5 0, R 5 4 0], R 4 2 0, R 5 1 0, N 7 [R 3 5 0, H 13, R 0 9 0, H 8, R 0 8 0, H 10, R 4 4 0, R 5 3 1, R 0 10 0, H 13, R 2 6 0, H 8, R 0 8 0, R 1 7 1, R 4 4 0, R 0 11 0], R 0 10 0, N 7 [R 0 8 0, R 1 7 1, C 4 4, R 2 7 0, R 0 8 0, R 6 3 0, R 4 4 0, R 5 3 1, H 9, R 0 12 0, C 6 2, R 0 12 0, R 0 8 0, R 1 7 1, R 4 4 0, R 2 7 0], N 7 [R 0 16 0, H 8, H 10, L 9 1 1, R 0 10 0, H 8, R 2 6 0, L 19 1 1, R 0 12 0, H 8, R 2 8 0, L 9 1 1, R 0 10 0, H 8, R 2 6 0, R 8 3 0], R 0 6 0, R 1 5 1, R 4 2 0, R 5 1 0]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 0 1 3), some (tr4 1 1 0), none, none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := R 0 7 0
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 0), some (tr4 1 1 0), none, none⟩ 2 false c_8 = true := by decide

private def c_9 : BB4Cert := N 5 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, L 7 2 1, R 0 10 0, N 6 [L 0 7 3, L 7 2 1, L 7 2 1, H 7, C 0 10, L 7 2 1, L 7 2 1, H 7, L 5 3 1, L 7 2 1, L 7 2 1, H 7, R 0 10 0, R 0 11 0, H 9, H 7], R 3 3 0, R 2 10 0, R 0 7 0, N 6 [R 0 7 0, C 1 6, L 10 2 1, H 7, R 0 7 0, R 2 10 0, C 2 10, H 7, H 9, R 0 11 0, L 10 2 1, H 7, R 0 7 0, R 1 6 1, R 4 3 1, H 7], R 2 5 0, L 7 2 1, R 0 9 0, N 6 [F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (6, 7), (2, 3), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 6), (0, 1, 1), (0, 1, 5), (0, 1, 7), (0, 4, 1), (0, 4, 5), (0, 4, 7), (1, 1, 0), (1, 1, 3), (1, 1, 4), (1, 1, 6), (1, 4, 3), (2, 0, 3), (2, 3, 0), (2, 3, 3), (2, 3, 4), (2, 3, 6), (3, 0, 5), (3, 3, 5)]⟩, L 7 2 1, L 7 2 1, H 7, R 0 9 0, H 8, C 2 5, H 9, L 5 3 1, L 7 2 1, L 7 2 1, H 7, R 0 9 0, C 5 2, R 2 5 0, H 9], R 3 3 0, R 1 6 1, R 0 7 0, N 6 [C 3 4, H 8, R 0 8 0, H 9, R 0 7 0, H 12, R 0 12 0, H 7, R 0 9 0, C 5 2, R 2 5 0, H 9, R 0 7 0, R 1 6 1, R 4 3 1, H 7]]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 1), some (tr4 1 1 0), none, none⟩ 2 false c_9 = true := by decide

private def c_10 : BB4Cert := R 2 3 0
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 2), some (tr4 1 1 0), none, none⟩ 2 false c_10 = true := by decide

private def c_11 : BB4Cert := G ⟨4, [0, 1, 3, 7, 15], [0, 1, 2, 3, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 5), (0, 0, 12), (0, 0, 13), (0, 1, 1), (0, 1, 7), (0, 1, 13), (0, 1, 15), (0, 3, 5), (0, 3, 13), (0, 7, 1), (0, 7, 3), (0, 7, 5), (0, 7, 7), (0, 7, 13), (0, 7, 15), (0, 15, 0), (0, 15, 1), (0, 15, 3), (0, 15, 5), (0, 15, 7), (0, 15, 13), (0, 15, 15), (1, 1, 0), (1, 1, 6), (1, 1, 14), (1, 15, 0), (2, 0, 3), (2, 0, 15), (2, 1, 2), (2, 1, 6), (2, 1, 14), (2, 3, 0), (2, 3, 3), (2, 3, 6), (2, 3, 7), (2, 3, 14), (2, 3, 15), (2, 7, 2), (2, 7, 3), (2, 7, 6), (2, 7, 14), (2, 15, 0), (2, 15, 1), (2, 15, 2), (2, 15, 3), (2, 15, 6), (2, 15, 7), (2, 15, 14), (2, 15, 15), (3, 0, 7), (3, 0, 15), (3, 1, 3), (3, 1, 15), (3, 3, 7), (3, 3, 15), (3, 7, 3), (3, 7, 7), (3, 7, 15), (3, 15, 3), (3, 15, 7), (3, 15, 15)]⟩
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 0 0 0)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := N 6 [L 0 7 3, H 9, H 8, H 7, R 0 9 0, H 9, H 8, H 7, R 8 13 1, H 9, H 8, H 7, R 0 9 0, R 0 11 0, H 11, H 7]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 0 0 1)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := N 8 [C 3 6, H 13, R 0 10 0, R 0 11 0, R 0 9 0, H 18, H 10, H 9, R 0 11 0, H 13, R 2 7 0, C 5 4, R 0 9 0, R 1 8 1, R 4 5 2, H 9]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 0 0 2)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 7 [L 0 8 3, L 7 3 1, L 7 2 1, L 7 1 1, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 4)], [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (6, 6), (6, 6), (6, 6), (10, 11), (12, 13), (14, 15), (6, 16), (17, 18), (6, 19), (8, 9), (6, 6), (6, 6), (8, 9), (6, 6), (6, 6)], [(0, 0, 0), (0, 0, 4), (0, 0, 14), (0, 0, 17), (0, 1, 1), (0, 1, 3), (0, 1, 11), (0, 1, 13), (0, 4, 0), (0, 4, 4), (0, 4, 14), (0, 4, 17), (0, 5, 1), (0, 5, 3), (0, 5, 11), (0, 5, 13), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 1, 12), (1, 5, 0), (1, 5, 2), (1, 5, 10), (1, 5, 12), (2, 0, 3), (2, 0, 7), (2, 0, 16), (2, 0, 19), (2, 3, 0), (2, 3, 1), (2, 3, 8), (2, 3, 9), (2, 4, 3), (2, 4, 7), (2, 4, 16), (2, 4, 19), (2, 6, 0), (2, 6, 1), (2, 6, 8), (2, 6, 9), (3, 0, 5), (3, 0, 8), (3, 0, 15), (3, 0, 18), (3, 1, 3), (3, 1, 11), (3, 1, 13), (3, 3, 9), (3, 4, 5), (3, 4, 15), (3, 4, 18), (3, 5, 3), (3, 5, 11), (3, 5, 13), (3, 6, 9)]⟩, H 11, H 12, C 11 1, H 9, L 7 3 1, L 7 2 1, L 7 1 1, L 21 9 1, L 1 7 2, L 6 3 1, R 14 1 0]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 0 0 3)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := R 3 3 0
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 0 1 0)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := N 6 [R 0 7 0, C 1 6, H 11, H 7, R 0 7 0, H 9, H 8, H 7, R 0 11 0, R 0 11 0, H 11, H 7, R 0 7 0, R 1 6 1, R 4 3 1, H 7]
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 0 1 1)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := R 0 7 0
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 0 1 2)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := N 7 [R 0 8 0, L 13 3 1, H 12, C 11 1, R 0 8 0, H 11, R 0 11 0, R 7 1 0, H 9, L 14 3 1, R 2 10 0, L 14 1 1, R 0 8 0, R 1 7 1, R 4 4 1, R 7 1 0]
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 0 1 3)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := R 2 5 0
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 0 0)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := N 6 [F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (6, 7), (2, 3), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 6), (0, 1, 1), (0, 1, 5), (0, 1, 7), (0, 4, 1), (0, 4, 5), (0, 4, 7), (1, 0, 5), (1, 1, 0), (1, 1, 4), (1, 1, 6), (1, 3, 5), (2, 0, 3), (2, 3, 0), (2, 3, 3), (2, 3, 4), (2, 3, 6), (3, 1, 3), (3, 4, 3)]⟩, H 9, H 8, H 7, R 0 9 0, H 11, C 2 5, H 10, R 8 11 1, H 9, H 8, H 7, R 0 9 0, R 1 8 1, R 2 5 0, C 5 2]
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 0 1)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := R 0 9 0
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 0 2)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := N 7 [G ⟨4, [0, 1, 3, 7, 15], [0, 1, 3, 7, 12, 14, 15], [(0, 0, 0), (0, 0, 12), (0, 1, 1), (0, 1, 7), (0, 1, 15), (0, 7, 1), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 15, 0), (0, 15, 1), (0, 15, 3), (0, 15, 7), (0, 15, 15), (1, 1, 0), (1, 1, 14), (1, 15, 0), (2, 0, 3), (2, 0, 15), (2, 3, 0), (2, 3, 3), (2, 3, 7), (2, 3, 15), (2, 7, 3), (2, 15, 0), (2, 15, 1), (2, 15, 3), (2, 15, 7), (2, 15, 15), (3, 0, 7), (3, 0, 14), (3, 0, 15), (3, 1, 3), (3, 1, 15), (3, 3, 7), (3, 3, 15), (3, 7, 3), (3, 7, 7), (3, 7, 15), (3, 15, 3), (3, 15, 7), (3, 15, 15)]⟩, L 7 3 1, L 7 2 1, L 7 1 1, G ⟨3, [0, 1, 3, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 7), (0, 1, 1), (0, 3, 0), (0, 3, 1), (0, 3, 3), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 7, 0), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 1, 7), (2, 3, 0), (2, 3, 3), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 0, 6), (3, 0, 7), (3, 1, 3), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, H 8, G ⟨3, [0, 1, 3, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 1, 1), (0, 1, 3), (0, 1, 7), (0, 7, 0), (0, 7, 1), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 7, 0), (2, 0, 3), (2, 0, 7), (2, 3, 0), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 0, 6), (3, 0, 7), (3, 1, 3), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, C 6 2, H 9, L 7 3 1, L 7 2 1, L 7 1 1, G ⟨3, [0, 1, 3, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 1, 1), (0, 1, 3), (0, 1, 7), (0, 7, 0), (0, 7, 1), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 7, 0), (2, 0, 3), (2, 3, 0), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 0, 6), (3, 0, 7), (3, 1, 3), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, H 8, G ⟨3, [0, 1, 3, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 1, 1), (0, 3, 1), (0, 3, 3), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 7, 0), (2, 0, 3), (2, 1, 3), (2, 1, 7), (2, 3, 0), (2, 3, 3), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 0, 6), (3, 0, 7), (3, 1, 3), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, L 5 3 1]
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 0 3)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := R 3 3 0
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 1 0)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := N 6 [C 3 4, H 11, R 0 8 0, R 1 7 1, R 0 7 0, H 14, H 8, H 7, R 0 9 0, H 11, R 2 5 0, C 5 2, R 0 7 0, R 1 6 1, R 4 3 1, H 7]
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 1 1)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := R 0 7 0
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 1 2)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := N 7 [R 3 5 0, H 8, R 0 9 0, C 6 2, R 0 8 0, R 5 6 0, R 0 11 0, R 7 1 0, R 0 10 0, H 8, R 2 6 0, R 5 3 0, R 0 8 0, R 1 7 1, R 4 4 1, R 7 1 0]
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 1 3)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := N 5 [c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26]
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, none⟩ 3 false c_27 = true := by
  unfold c_27
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_nil)))))))))))))))))

private def c_28 : BB4Cert := R 0 5 0
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 1 0), some (tr4 1 1 0), none, none⟩ 2 false c_28 = true := by decide

private def c_29 : BB4Cert := R 1 4 1
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 1 1), some (tr4 1 1 0), none, none⟩ 2 false c_29 = true := by decide

private def c_30 : BB4Cert := R 4 1 0
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 1 2), some (tr4 1 1 0), none, none⟩ 2 false c_30 = true := by decide

private def c_31 : BB4Cert := N 5 [R 3 3 0, N 6 [C 3 4, H 11, R 0 8 0, H 7, R 0 7 0, H 9, R 4 3 0, R 1 7 1, R 0 9 0, H 11, R 2 5 0, H 7, R 0 7 0, R 1 6 1, R 4 3 0, C 5 2], R 0 7 0, N 6 [C 3 4, H 7, R 0 8 0, C 9 1, R 0 7 0, R 6 3 0, R 4 3 0, C 13 1, R 0 9 0, H 7, R 2 5 0, L 9 1 1, R 0 7 0, R 1 6 1, R 4 3 0, C 5 2], R 0 6 0, N 8 [R 3 6 0, H 9, R 0 10 0, C 11 5, R 0 9 0, R 6 3 1, R 4 5 0, R 5 4 0, R 0 11 0, H 9, R 2 7 0, H 14, R 0 9 0, R 1 8 1, R 4 5 0, R 5 4 0], R 4 2 0, R 5 1 0, R 0 8 0, N 6 [H 9, H 11, R 0 11 0, H 7, R 3 4 0, H 10, R 0 8 0, H 7, R 2 6 0, H 11, R 0 10 0, H 7, R 3 4 0, R 1 7 1, R 0 8 0, H 7], R 2 4 0, N 6 [R 3 7 0, H 7, H 9, L 9 1 1, R 3 4 0, H 7, R 0 8 0, L 26 1 1, R 2 6 0, H 7, R 0 10 0, L 9 1 1, R 3 4 0, H 7, R 0 8 0, R 5 3 1], R 0 6 0, R 1 5 1, R 4 2 0, R 5 1 0]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, some (tr4 1 1 3), some (tr4 1 1 0), none, none⟩ 3 false c_31 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_27, c_28, c_29, c_30, c_31]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), none, none, some (tr4 1 1 0), none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_8_12_14
