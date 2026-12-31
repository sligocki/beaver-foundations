import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r1_11_11_6

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := C 0 5
private theorem ok_0 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 0 0), none, some (tr4 0 1 2)⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := C 1 4
private theorem ok_1 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 0 1), none, some (tr4 0 1 2)⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := N 6 [C 4 6, L 1 6 2, L 5 2 1, L 6 1 1, N 7 [C 0 8, C 1 7, C 5 3, C 0 9, C 0 8, C 1 7, C 5 3, C 0 9, H 9, C 4 6, L 5 3 1, C 6 2, R 0 8 0, C 2 10, C 2 6, R 0 9 0], N 7 [C 0 8, C 1 7, C 5 3, C 1 8, C 0 8, C 1 7, C 5 3, C 1 8, C 7 2, C 4 6, L 5 3 1, C 6 2, R 0 8 0, C 2 10, C 2 6, R 1 8 1], C 4 3, C 5 3, N 8 [C 4 8, L 1 8 2, L 5 4 1, L 6 3 1, H 9, C 1 9, C 4 5, C 5 5, C 7 2, L 4 7 1, L 5 4 1, L 6 3 1, H 9, C 2 15, C 4 6, H 12], L 4 5 1, L 5 2 1, L 6 1 1, N 7 [C 0 9, H 8, C 4 4, C 5 4, R 0 8 0, R 1 7 1, R 5 3 1, R 0 9 0, H 10, H 8, L 4 4 1, C 3 5, R 0 8 0, C 2 13, C 2 9, R 0 9 0], N 7 [H 8, C 1 8, C 4 4, C 5 4, R 0 8 0, R 1 7 1, R 5 3 1, R 2 11 2, H 8, L 4 7 1, L 4 4 1, C 3 5, R 0 8 0, C 2 13, C 2 9, C 2 17], C 4 4, R 5 3 1]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 0 2), none, some (tr4 0 1 2)⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := N 5 [C 0 6, C 1 5, L 5 2 1, C 5 1, C 0 6, C 1 5, C 4 4, C 5 1, N 7 [C 0 8, C 1 7, L 5 4 1, C 5 3, C 0 8, C 1 7, C 4 8, C 5 3, C 6 2, L 5 7 1, L 5 4 1, L 5 3 1, R 0 8 0, H 13, C 2 6, H 9], L 5 5 1, L 5 2 1, L 5 1 1, R 0 6 0, R 1 5 0, C 2 4, R 5 1 0]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 0 3), none, some (tr4 0 1 2)⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := C 0 5
private theorem ok_4 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 1 0), none, some (tr4 0 1 2)⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := C 1 4
private theorem ok_5 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 1 1), none, some (tr4 0 1 2)⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 6 [N 12 [C 4 14, R 4 18 1, L 5 8 2, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 2, 0), (0, 2, 1), (1, 0, 0), (1, 0, 2), (1, 2, 0), (1, 2, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 2), (3, 2, 3)]⟩, H 14, C 8 5, R 4 14 1, C 6 7, H 14, L 8 5 3, R 17 18 0, L 6 7 3, H 14, R 8 5 0, C 4 12, C 11 2], C 4 7, L 5 2 1, L 6 1 1, N 7 [C 0 8, C 1 7, C 5 3, C 0 9, C 0 8, C 1 7, C 5 3, C 0 9, H 9, R 4 5 0, L 5 3 1, C 6 2, R 0 8 0, R 1 7 0, C 2 6, R 0 9 0], N 7 [C 0 8, C 1 7, C 5 3, C 1 8, C 0 8, C 1 7, C 5 3, C 1 8, C 7 2, R 4 5 0, L 5 3 1, C 6 2, R 0 8 0, R 1 7 0, C 2 6, R 1 8 0], C 4 3, C 5 3, N 8 [H 14, C 4 9, L 5 4 1, L 6 3 1, H 9, C 1 9, C 4 5, C 5 5, C 7 2, R 4 7 1, L 5 4 1, L 6 3 1, H 9, R 1 9 0, H 12, H 12], R 4 5 1, L 5 2 1, L 6 1 1, N 7 [C 0 9, H 8, C 4 4, C 5 4, R 0 8 0, R 1 7 0, R 5 3 1, R 0 9 0, H 10, H 8, C 4 5, C 3 5, R 0 8 0, R 1 7 0, R 2 6 1, R 0 9 0], N 7 [H 8, C 1 8, C 4 4, C 5 4, R 0 8 0, R 1 7 0, R 5 3 1, R 1 8 0, H 8, R 4 7 1, C 4 5, C 3 5, R 0 8 0, R 1 7 0, R 2 6 1, R 1 8 0], R 4 3 0, R 5 3 1]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 1 2), none, some (tr4 0 1 2)⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := N 5 [C 0 6, C 1 5, L 5 2 1, C 5 1, C 0 6, C 1 5, C 4 4, C 5 1, N 7 [C 0 8, C 1 7, L 5 4 1, C 5 3, C 0 8, C 1 7, C 4 8, C 5 3, C 6 2, R 4 5 0, L 5 4 1, L 5 3 1, R 0 8 0, R 1 7 0, C 2 6, H 9], R 4 3 0, L 5 2 1, L 5 1 1, R 0 6 0, R 1 5 0, C 2 4, R 5 1 0]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 0 1 3), none, some (tr4 0 1 2)⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 6 [C 0 7, C 1 6, N 8 [H 12, L 1 8 2, L 7 2 1, L 8 1 1, H 9, C 6 3, C 4 5, C 7 3, L 5 4 2, H 11, L 7 2 1, L 8 1 1, H 9, C 4 6, H 10, R 7 3 1], N 7 [C 0 8, C 1 7, L 7 2 1, C 7 1, C 0 8, C 1 7, C 4 6, C 7 1, C 5 3, H 10, L 7 2 1, L 7 1 1, R 0 8 0, R 1 7 0, C 2 6, R 7 1 0], C 0 7, C 1 6, N 8 [H 12, C 4 11, L 7 2 1, L 8 1 1, H 9, C 6 3, C 4 5, C 7 3, C 4 7, H 11, L 7 2 1, L 8 1 1, H 9, R 6 3 0, H 10, R 7 3 1], N 7 [C 0 8, C 1 7, L 7 2 1, C 7 1, C 0 8, C 1 7, C 4 6, C 7 1, C 5 3, H 10, L 7 2 1, L 7 1 1, R 0 8 0, R 1 7 0, C 2 6, R 7 1 0], C 5 2, N 9 [C 7 4, L 1 9 2, H 11, H 10, C 0 11, C 6 4, C 4 6, H 12, L 5 5 2, L 7 3 2, H 11, H 10, R 0 11 0, L 6 5 1, C 8 2, H 12], N 8 [H 12, L 1 8 2, L 7 2 1, L 8 1 1, H 9, L 6 3 1, L 4 5 1, C 3 6, L 5 4 2, H 11, L 7 2 1, L 8 1 1, H 9, L 4 6 1, H 10, L 2 11 1], N 7 [H 11, L 1 7 2, L 7 2 1, L 7 1 1, H 8, C 6 2, C 4 4, C 7 3, L 5 3 2, H 10, L 7 2 1, L 7 1 1, H 8, C 3 6, H 9, R 7 3 0], R 0 7 0, R 1 6 0, C 2 5, N 7 [H 8, C 6 2, C 4 4, L 10 1 1, R 0 8 0, R 1 7 0, R 4 6 1, R 7 1 0, H 8, R 3 10 0, R 3 14 0, C 3 5, R 0 8 0, R 1 7 0, R 2 6 1, R 7 1 0]]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), none, some (tr4 0 1 2)⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := N 7 [C 5 4, L 1 7 2, N 9 [L 5 6 2, L 1 9 2, L 8 2 1, L 9 1 1, H 10, L 7 3 1, L 4 6 1, C 3 10, L 7 4 1, L 5 5 2, L 8 2 1, L 9 1 1, H 10, L 4 7 1, L 6 4 1, L 6 12 1], N 8 [L 0 9 3, L 1 8 2, L 8 2 1, L 8 1 1, C 0 12, C 5 4, L 4 7 1, C 9 3, L 7 3 1, L 5 4 2, L 8 2 1, L 8 1 1, R 0 12 0, C 11 4, L 2 7 1, R 9 3 0], N 8 [C 0 9, C 1 8, H 10, H 9, C 0 9, C 1 8, H 10, H 9, C 0 11, C 5 4, H 10, H 9, R 0 9 0, R 1 8 0, C 2 7, H 9], C 1 8, C 4 4, N 10 [C 5 7, C 3 15, L 9 2 1, L 10 1 1, H 11, C 1 12, C 4 7, C 8 3, C 7 5, C 3 11, L 9 2 1, L 10 1 1, H 11, R 1 12 0, C 6 5, R 8 3 0], C 7 2, L 5 3 2, N 9 [L 5 6 2, L 1 9 2, L 8 2 1, L 9 1 1, H 10, L 7 3 1, L 4 6 1, L 3 7 2, L 7 4 1, L 5 5 2, L 8 2 1, L 9 1 1, H 10, L 4 7 1, L 6 4 1, L 4 11 1], N 8 [L 5 5 2, L 1 8 2, L 8 2 1, L 8 1 1, H 9, C 7 2, L 4 5 1, C 3 6, L 7 3 1, L 5 4 2, L 8 2 1, L 8 1 1, H 9, L 3 7 2, L 6 3 1, L 3 11 2], N 8 [C 0 10, R 0 10 0, C 4 5, H 11, R 0 9 0, R 1 8 0, H 10, H 9, C 7 4, C 7 2, L 4 5 1, C 3 6, R 0 9 0, R 1 8 0, R 2 7 1, H 9], R 1 8 0, C 6 2, N 10 [H 11, C 10 2, L 4 7 2, L 13 1 1, H 11, R 1 12 0, R 4 7 1, R 8 3 0, H 11, R 3 9 0, R 13 15 1, R 3 13 0, H 11, R 1 12 0, R 6 5 1, R 8 3 0]]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 1), none, some (tr4 0 1 2)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 6 [L 4 6 1, L 1 6 2, L 5 2 1, L 6 1 1, N 7 [L 4 7 1, L 1 7 2, L 5 3 1, H 10, C 0 9, H 8, C 4 4, C 0 13, H 9, L 4 6 1, L 5 3 1, C 6 2, R 0 9 0, H 8, L 4 5 1, R 0 13 0], N 7 [L 4 7 1, L 1 7 2, L 5 3 1, L 4 7 1, H 8, C 1 8, C 4 4, C 1 12, C 7 2, L 4 6 1, L 5 3 1, C 6 2, H 8, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 4 5 1, R 1 12 1], L 4 3 1, C 3 4, N 8 [L 4 8 1, L 1 8 2, L 5 4 1, L 6 3 1, H 9, C 1 10, L 4 5 1, C 3 6, C 7 2, L 4 7 1, L 5 4 1, L 6 3 1, H 9, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 6), (1, 0, 0), (1, 0, 3), (1, 0, 7), (1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 3, 0), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 0, 6), (2, 0, 7), (2, 1, 0), (2, 1, 6), (2, 2, 3), (2, 2, 7), (2, 3, 2), (2, 3, 6), (2, 6, 1), (2, 6, 3), (2, 6, 7), (2, 7, 0), (2, 7, 2), (2, 7, 6), (3, 0, 3), (3, 0, 6), (3, 0, 7), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, L 4 6 1, L 2 9 1], L 4 5 1, L 5 2 1, L 6 1 1, N 7 [L 0 9 3, H 8, L 4 4 1, C 5 4, R 0 9 0, H 8, L 2 7 1, R 0 13 0, H 10, H 8, L 4 4 1, L 3 5 2, R 0 9 0, H 8, L 4 6 1, R 0 13 0], N 7 [H 8, L 1 8 2, L 4 4 1, C 5 4, H 8, R 1 8 1, L 2 7 1, R 3 20 1, H 8, L 4 7 1, L 4 4 1, L 3 5 2, H 8, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 4 6 1, L 24 11 2], L 4 4 1, L 2 7 1]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 2), none, some (tr4 0 1 2)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := N 5 [C 3 6, L 1 5 2, L 5 2 1, L 5 1 1, N 6 [C 0 7, C 1 6, C 5 3, C 0 8, C 0 7, C 1 6, C 5 3, C 0 8, H 8, C 3 6, L 5 3 2, C 5 2, R 0 7 0, R 1 6 0, C 2 5, R 0 8 0], N 6 [C 0 7, C 1 6, C 5 3, C 1 7, C 0 7, C 1 6, C 5 3, C 1 7, C 6 2, C 3 6, L 5 3 2, C 5 2, R 0 7 0, R 1 6 0, C 2 5, R 1 7 0], C 4 2, C 5 3, N 7 [C 3 8, L 1 7 2, L 5 4 1, L 5 3 1, H 8, C 1 8, C 4 4, C 5 5, C 6 2, L 3 7 2, L 5 4 1, L 5 3 1, H 8, H 14, C 3 6, H 11], L 3 5 2, L 5 2 1, L 5 1 1, N 6 [C 0 8, H 7, C 4 3, C 5 4, R 0 7 0, R 1 6 0, R 5 3 0, R 0 8 0, H 9, H 7, L 4 3 1, C 3 4, R 0 7 0, R 1 6 0, R 2 5 1, R 0 8 0], N 6 [H 7, C 1 7, C 4 3, C 5 4, R 0 7 0, R 1 6 0, R 5 3 0, R 1 7 0, H 7, L 3 7 2, L 4 3 1, C 3 4, R 0 7 0, R 1 6 0, R 2 5 1, R 1 7 0], C 3 4, R 5 3 0]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 0 3), none, some (tr4 0 1 2)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := R 0 5 0
private theorem ok_12 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 0 1 2)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := R 1 4 0
private theorem ok_13 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 0 1 2)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := C 2 3
private theorem ok_14 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 0 1 2)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := N 5 [N 6 [C 0 7, C 1 6, C 4 10, C 0 8, C 0 7, C 1 6, R 3 31 0, C 0 8, H 8, H 11, L 5 14 1, C 3 10, R 0 7 0, R 1 6 0, C 2 5, C 5 2], N 6 [C 0 7, C 1 6, L 5 10 1, C 1 7, C 0 7, C 1 6, R 3 20 0, C 1 7, C 6 2, L 9 7 1, L 5 17 1, L 5 9 1, R 0 7 0, R 1 6 0, C 2 5, C 5 2], C 4 2, L 8 1 1, R 0 6 0, R 1 5 0, R 4 4 0, R 5 1 0, N 6 [R 3 32 0, R 3 16 0, H 10, H 9, C 0 8, H 7, C 4 3, H 11, H 8, H 13, H 10, H 9, R 0 8 0, H 7, R 4 3 0, R 3 8 0], N 6 [H 12, R 3 16 0, L 4 11 2, L 21 11 1, H 7, C 1 7, C 4 3, R 3 13 0, C 6 2, R 70 16 0, R 10 9 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 7, R 1 7 0, R 4 3 0, R 3 8 0], R 3 8 0, C 3 3, R 0 6 0, R 1 5 0, R 2 4 1, R 5 1 0]
private theorem ok_15 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), some (tr4 1 1 3), none, some (tr4 0 1 2)⟩ 3 false c_15 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15]
theorem ok : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, none, some (tr4 0 1 2)⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r1_11_11_6
