import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_11_8_3

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 5 3
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 0 0 0)⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := N 8 [L 0 9 3, L 5 4 2, N 11 [L 7 5 1, L 5 8 2, H 12, L 4 8 1, H 14, H 16, H 18, L 6 7 1, L 7 5 1, H 14, H 12, L 4 8 1, H 14, L 1 16 2, L 2 10 1, H 13], L 8 1 1, N 10 [L 0 13 3, L 5 7 2, H 11, L 4 7 1, G ⟨5, [0, 1, 2, 3, 5, 10, 11, 21], [0, 1, 2, 3, 4, 5, 8, 10, 11, 20, 21], [(0, 0, 0), (0, 0, 10), (0, 0, 11), (0, 1, 3), (0, 1, 11), (0, 2, 2), (0, 2, 10), (0, 5, 3), (0, 5, 11), (0, 10, 0), (0, 10, 2), (0, 10, 10), (0, 21, 3), (0, 21, 11), (1, 0, 8), (1, 1, 0), (1, 1, 5), (1, 1, 8), (1, 1, 21), (1, 5, 1), (1, 5, 5), (1, 5, 8), (1, 5, 21), (1, 21, 0), (1, 21, 1), (1, 21, 5), (1, 21, 8), (1, 21, 21), (2, 1, 4), (2, 1, 20), (2, 3, 0), (2, 3, 4), (2, 3, 20), (2, 11, 0), (2, 11, 4), (2, 11, 20), (3, 0, 5), (3, 0, 20), (3, 0, 21), (3, 2, 5), (3, 2, 21), (3, 10, 5), (3, 10, 21)]⟩, H 12, H 14, R 0 14 2, C 7 4, H 13, H 11, L 4 7 1, H 21, H 12, L 2 9 1, R 8 16 0], N 10 [C 5 8, H 11, H 14, L 4 7 1, H 12, R 11 6 0, H 13, H 12, C 7 4, H 11, H 14, L 4 7 1, H 12, H 17, L 2 9 1, H 12], N 11 [L 7 5 1, L 5 8 2, H 12, L 4 8 1, H 35, H 14, H 12, L 1 12 2, L 7 5 1, H 14, H 12, L 4 8 1, H 23, H 14, H 12, R 19 4 0], C 4 6, N 10 [L 7 4 1, L 5 7 2, H 11, L 4 7 1, G ⟨5, [0, 1, 2, 3, 5, 10, 11, 21], [0, 1, 2, 3, 4, 5, 8, 10, 11, 20, 21], [(0, 0, 0), (0, 0, 10), (0, 0, 11), (0, 1, 3), (0, 1, 11), (0, 2, 2), (0, 2, 10), (0, 5, 3), (0, 5, 11), (0, 10, 0), (0, 10, 2), (0, 10, 10), (0, 21, 3), (0, 21, 11), (1, 0, 8), (1, 1, 0), (1, 1, 5), (1, 1, 8), (1, 1, 21), (1, 5, 1), (1, 5, 5), (1, 5, 8), (1, 5, 21), (1, 21, 0), (1, 21, 1), (1, 21, 5), (1, 21, 8), (1, 21, 21), (2, 1, 4), (2, 1, 20), (2, 3, 0), (2, 3, 4), (2, 3, 20), (2, 11, 0), (2, 11, 4), (2, 11, 20), (3, 0, 5), (3, 0, 20), (3, 0, 21), (3, 2, 5), (3, 2, 21), (3, 10, 5), (3, 10, 21)]⟩, H 12, H 14, C 8 12, L 7 4 1, H 13, H 11, L 4 7 1, H 23, H 12, L 2 9 1, L 3 9 1], N 10 [L 7 4 1, H 11, H 14, L 4 7 1, H 12, H 19, H 13, H 19, L 7 4 1, H 11, H 14, L 4 7 1, H 12, H 19, L 2 9 1, H 12], N 11 [L 7 5 1, L 5 8 2, H 12, L 4 8 1, H 14, H 14, H 12, L 1 12 2, L 7 5 1, H 14, H 12, L 4 8 1, H 23, H 14, H 12, H 15], L 8 1 1, N 10 [L 3 8 1, L 5 8 2, H 11, L 11 7 2, H 29, H 12, H 14, R 14 10 2, L 3 8 1, H 14, H 11, L 3 11 1, H 21, H 12, L 6 9 2, R 14 10 0], N 10 [L 3 8 1, H 11, H 15, H 12, H 12, R 11 6 0, H 13, H 12, L 3 8 1, H 11, H 15, H 12, H 12, H 17, H 14, H 12], L 6 3 1, N 11 [R 24 1 0, L 5 8 2, H 12, L 4 8 1, H 14, H 20, H 18, R 16 1 0, L 7 5 2, H 14, H 12, L 4 8 1, H 14, L 1 16 2, L 2 10 1, R 16 1 0]]
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 0 0 1)⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := N 9 [L 0 10 3, L 8 4 1, L 5 5 1, L 9 1 1, L 0 10 3, H 15, L 5 5 1, C 19 1, L 6 4 2, H 11, L 5 5 1, L 9 1 1, H 15, L 1 9 2, L 8 3 1, H 15]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := N 12 [L 0 13 3, L 9 4 2, L 5 8 1, L 12 1 1, L 6 7 2, H 14, L 5 8 1, L 4 10 1, L 6 7 2, H 14, L 5 8 1, L 12 1 1, L 7 8 1, H 14, L 10 3 1, H 15]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 0 1), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := N 8 [L 0 9 3, H 12, L 5 4 1, H 9, L 0 9 3, H 12, C 5 4, H 9, L 6 3 2, L 5 7 1, L 5 4 1, H 9, R 20 9 0, L 1 8 2, H 11, H 9]
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := L 4 4 1
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 10 [H 15, H 19, H 15, H 13, H 21, H 14, R 6 20 0, H 11, H 15, H 13, H 15, H 13, R 8 9 0, H 27, H 17, H 11]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := N 11 [L 0 14 3, L 13 4 2, H 12, L 4 8 2, R 14 6 0, H 13, R 15 8 0, H 18, H 17, H 15, H 12, H 17, R 14 6 0, H 13, L 2 10 1, H 14]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 14 [F ⟨[(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (11, 12), (4, 4), (13, 14), (4, 4), (9, 10)], [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 7), (7, 7), (7, 7), (11, 12), (13, 7), (7, 7), (14, 15), (16, 7), (7, 7), (17, 18), (19, 7), (7, 7), (11, 12), (13, 7), (7, 7)], [(0, 0, 0), (0, 0, 13), (0, 1, 3), (0, 1, 10), (0, 1, 12), (0, 1, 19), (0, 3, 6), (0, 3, 16), (0, 6, 0), (0, 6, 13), (0, 8, 3), (0, 8, 10), (0, 8, 12), (0, 8, 19), (0, 10, 6), (0, 10, 16), (0, 12, 0), (0, 12, 13), (0, 14, 3), (0, 14, 10), (0, 14, 12), (0, 14, 19), (1, 1, 0), (1, 1, 9), (1, 1, 18), (1, 3, 5), (1, 3, 15), (1, 6, 3), (1, 6, 12), (1, 8, 0), (1, 8, 9), (1, 8, 18), (1, 10, 5), (1, 10, 15), (1, 12, 3), (1, 12, 12), (1, 14, 0), (1, 14, 9), (1, 14, 18), (2, 0, 8), (2, 0, 17), (2, 2, 4), (2, 2, 14), (2, 3, 0), (2, 3, 9), (2, 3, 18), (2, 5, 2), (2, 5, 11), (2, 7, 1), (2, 7, 8), (2, 7, 17), (2, 9, 4), (2, 9, 14), (2, 10, 0), (2, 10, 9), (2, 10, 18), (2, 11, 2), (2, 11, 11), (2, 13, 1), (2, 13, 8), (2, 13, 17), (3, 0, 5), (3, 0, 15), (3, 6, 5), (3, 6, 15), (3, 12, 5), (3, 12, 15)]⟩, C 5 16, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 2), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 7, 2), (0, 7, 3), (0, 7, 6), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 3, 1), (1, 3, 3), (1, 3, 5), (1, 3, 7), (1, 7, 1), (1, 7, 3), (1, 7, 5), (1, 7, 7), (2, 0, 0), (2, 0, 1), (2, 1, 1), (2, 2, 0), (2, 2, 2), (2, 2, 4), (2, 2, 6), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 4), (2, 3, 6), (2, 6, 0), (2, 6, 1), (2, 6, 2), (2, 6, 3), (2, 6, 4), (2, 6, 5), (2, 6, 6), (2, 6, 7), (2, 7, 0), (2, 7, 1), (2, 7, 4), (3, 0, 5), (3, 1, 5), (3, 3, 5), (3, 7, 5)]⟩, H 15, R 0 15 2, H 18, R 15 3 1, H 15, R 15 3 0, C 13 4, H 25, H 15, R 14 9 0, G ⟨8, [0, 1, 2, 3, 6, 7, 14, 29, 58, 59, 118, 119, 186, 187, 221, 238], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 18, 19, 36, 37, 38, 39, 50, 51, 73, 76, 77, 78, 100, 101, 102, 103, 152, 153, 154, 201, 204, 205, 206], [(0, 0, 0), (0, 0, 18), (0, 0, 50), (0, 1, 3), (0, 1, 10), (0, 1, 39), (0, 1, 103), (0, 1, 154), (0, 3, 6), (0, 3, 19), (0, 3, 51), (0, 3, 78), (0, 3, 206), (0, 29, 3), (0, 29, 10), (0, 29, 39), (0, 29, 103), (0, 29, 154), (0, 59, 6), (0, 59, 19), (0, 59, 51), (0, 59, 78), (0, 59, 206), (0, 187, 6), (0, 187, 19), (0, 187, 51), (0, 187, 78), (0, 187, 206), (0, 221, 3), (0, 221, 10), (0, 221, 39), (0, 221, 103), (0, 221, 154), (1, 1, 0), (1, 1, 9), (1, 1, 36), (1, 1, 100), (1, 1, 153), (1, 3, 5), (1, 3, 77), (1, 3, 205), (1, 7, 3), (1, 7, 39), (1, 7, 103), (1, 29, 0), (1, 29, 9), (1, 29, 36), (1, 29, 100), (1, 29, 153), (1, 59, 5), (1, 59, 77), (1, 59, 205), (1, 119, 3), (1, 119, 39), (1, 119, 103), (1, 187, 5), (1, 187, 77), (1, 187, 205), (1, 221, 0), (1, 221, 9), (1, 221, 36), (1, 221, 100), (1, 221, 153), (2, 0, 8), (2, 0, 73), (2, 0, 152), (2, 0, 201), (2, 2, 4), (2, 2, 76), (2, 2, 204), (2, 3, 0), (2, 3, 18), (2, 3, 50), (2, 6, 2), (2, 6, 38), (2, 6, 102), (2, 7, 8), (2, 7, 152), (2, 14, 1), (2, 14, 19), (2, 14, 51), (2, 14, 73), (2, 14, 201), (2, 58, 4), (2, 58, 76), (2, 58, 204), (2, 59, 0), (2, 59, 18), (2, 59, 50), (2, 118, 2), (2, 118, 38), (2, 118, 102), (2, 119, 8), (2, 119, 152), (2, 186, 4), (2, 186, 76), (2, 186, 204), (2, 187, 0), (2, 187, 18), (2, 187, 50), (2, 238, 1), (2, 238, 19), (2, 238, 51), (2, 238, 73), (2, 238, 201), (3, 0, 5), (3, 0, 77), (3, 0, 205), (3, 1, 37), (3, 1, 101), (3, 14, 5), (3, 14, 77), (3, 14, 205), (3, 29, 37), (3, 29, 101), (3, 221, 37), (3, 221, 101), (3, 238, 5), (3, 238, 77), (3, 238, 205)]⟩, H 17, H 15]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := N 8 [H 14, L 1 8 2, L 5 7 2, L 4 6 1, R 0 12 2, H 10, C 2 18, R 14 1 0, H 18, H 10, L 9 7 1, L 4 6 1, H 17, H 10, L 2 10 1, H 11]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 9 [L 0 10 3, L 8 4 1, L 5 5 1, L 9 1 1, C 6 4, H 11, L 5 5 1, L 4 7 1, L 6 4 2, H 11, L 5 5 1, L 9 1 1, L 3 9 1, H 11, L 8 3 1, H 12]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := N 10 [H 12, L 8 3 1, L 5 7 1, L 4 7 1, H 12, H 17, R 25 7 0, H 14, H 12, L 8 3 1, L 5 7 1, L 4 7 1, R 46 9 0, L 7 5 1, H 18, H 13]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := N 8 [L 3 9 1, H 12, L 5 4 1, H 9, H 10, L 5 5 1, C 19 5, L 4 5 1, L 6 3 2, L 5 7 1, L 5 4 1, H 9, L 3 6 1, C 7 2, L 2 8 1, H 11]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := L 4 4 1
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 10 [H 15, H 42, L 13 10 2, H 15, H 39, H 14, R 12 11 0, H 11, H 15, L 20 12 2, L 14 6 1, H 15, R 8 9 0, L 10 34 3, H 21, H 11]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := N 12 [L 0 13 3, H 16, L 5 8 3, H 13, H 17, H 16, R 18 13 0, H 13, L 6 7 4, L 7 9 3, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, H 13, R 18 9 0, L 1 12 2, H 15, H 13]
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := L 2 6 1
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := N 8 [L 3 6 1, C 7 2, H 9, H 10, G ⟨5, [0, 1, 3, 6, 13, 22, 27], [0, 1, 2, 3, 4, 5, 8, 9, 18, 19], [(0, 0, 0), (0, 0, 18), (0, 1, 3), (0, 1, 19), (0, 6, 2), (0, 6, 18), (0, 13, 3), (0, 13, 19), (0, 22, 0), (0, 22, 2), (0, 22, 18), (1, 1, 0), (1, 1, 9), (1, 13, 0), (1, 13, 1), (1, 13, 9), (2, 0, 8), (2, 3, 0), (2, 3, 8), (2, 27, 0), (2, 27, 8), (3, 0, 5), (3, 3, 4), (3, 6, 5), (3, 22, 5), (3, 27, 0), (3, 27, 4)]⟩, H 10, H 13, R 14 1 0, L 3 6 1, H 11, H 9, H 10, H 17, H 10, H 12, H 11]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := N 7 [c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17]
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_18 = true := by
  unfold c_18
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_nil)))))))))))))))))

private def c_19 : BB4Cert := L 0 6 3
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 0), some (tr4 0 0 3)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := L 5 4 1
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 1), some (tr4 0 0 3)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := N 8 [L 5 5 1, L 5 8 1, H 9, L 4 5 1, H 15, H 13, H 18, L 5 7 1, L 5 5 1, H 11, H 9, L 4 5 1, L 4 11 2, L 4 9 1, L 2 7 1, H 10]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 2), some (tr4 0 0 3)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := L 5 1 1
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 3), some (tr4 0 0 3)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := C 0 12
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := H 9
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 1), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := H 13
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 2), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := C 0 12
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 3), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := R 0 9 1
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 0), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := H 14
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 1), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := H 11
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := R 0 10 1
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := C 3 6
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 0), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := H 9
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 1), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_32 = true := by decide

private def c_33 : BB4Cert := H 13
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := C 4 6
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 4)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (6, 6), (6, 6), (9, 10), (11, 12), (13, 14), (6, 6), (15, 16), (6, 6), (17, 18), (6, 6), (7, 8), (6, 6), (9, 10), (11, 12)], [(0, 0, 0), (0, 0, 4), (0, 0, 13), (0, 0, 15), (0, 1, 3), (0, 1, 12), (0, 4, 0), (0, 4, 4), (0, 4, 13), (0, 4, 15), (0, 5, 3), (0, 5, 12), (1, 1, 0), (1, 1, 2), (1, 1, 9), (1, 1, 11), (1, 5, 0), (1, 5, 2), (1, 5, 9), (1, 5, 11), (2, 3, 0), (2, 3, 1), (2, 3, 7), (2, 3, 8), (2, 3, 17), (2, 3, 18), (2, 6, 0), (2, 6, 1), (2, 6, 7), (2, 6, 8), (2, 6, 17), (2, 6, 18), (3, 0, 5), (3, 0, 7), (3, 0, 14), (3, 0, 16), (3, 0, 17), (3, 1, 10), (3, 3, 8), (3, 3, 18), (3, 4, 5), (3, 4, 14), (3, 4, 16), (3, 5, 10), (3, 6, 8), (3, 6, 18)]⟩
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 0), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (9, 10), (6, 6), (11, 12), (6, 6), (13, 14), (6, 6), (15, 16), (17, 18), (7, 8), (9, 10), (11, 12), (6, 6), (13, 14), (6, 6)], [(0, 0, 0), (0, 0, 4), (0, 0, 11), (0, 0, 13), (0, 1, 3), (0, 1, 10), (0, 1, 18), (0, 4, 3), (0, 4, 10), (0, 4, 18), (0, 6, 3), (0, 6, 10), (0, 6, 18), (1, 1, 0), (1, 1, 2), (1, 1, 7), (1, 1, 9), (1, 1, 15), (1, 1, 17), (1, 4, 0), (1, 4, 2), (1, 4, 7), (1, 4, 9), (1, 4, 15), (1, 4, 17), (1, 6, 0), (1, 6, 2), (1, 6, 7), (1, 6, 9), (1, 6, 15), (1, 6, 17), (2, 3, 0), (2, 3, 1), (2, 3, 4), (2, 3, 5), (2, 3, 11), (2, 3, 12), (2, 3, 13), (2, 3, 14), (2, 5, 0), (2, 5, 1), (2, 5, 4), (2, 5, 5), (2, 5, 11), (2, 5, 12), (2, 5, 13), (2, 5, 14), (3, 0, 5), (3, 0, 7), (3, 0, 12), (3, 0, 14), (3, 0, 15), (3, 1, 8), (3, 1, 16), (3, 3, 5), (3, 3, 12), (3, 3, 14), (3, 4, 8), (3, 4, 16), (3, 5, 5), (3, 5, 12), (3, 5, 14), (3, 6, 8), (3, 6, 16)]⟩
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 4), (0, 1, 3), (0, 1, 7), (0, 3, 3), (0, 3, 7), (0, 7, 3), (0, 7, 7), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 1, 6), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 2), (2, 7, 3), (2, 7, 4), (2, 7, 5), (2, 7, 6), (2, 7, 7), (3, 0, 0), (3, 0, 1), (3, 0, 5), (3, 1, 1), (3, 1, 5), (3, 3, 1), (3, 3, 5), (3, 7, 1), (3, 7, 5)]⟩
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := R 0 10 1
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := N 8 [c_23, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_31, c_32, c_33, c_34, c_35, c_36, c_37, c_38]
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_39 = true := by
  unfold c_39
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_nil)))))))))))))))))

private def c_40 : BB4Cert := N 11 [C 5 8, H 12, H 15, C 4 8, R 0 20 1, H 12, H 15, R 13 7 0, C 8 4, H 12, H 15, C 9 4, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 6)], [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 10), (11, 10), (10, 10), (12, 13), (14, 15), (10, 10), (10, 10), (16, 17), (10, 10), (18, 19), (10, 10), (20, 21), (10, 10), (22, 23), (10, 10), (24, 25), (26, 27), (12, 13), (14, 15), (16, 17), (10, 10), (18, 19), (10, 10)], [(0, 0, 0), (0, 0, 3), (0, 0, 7), (0, 0, 15), (0, 0, 27), (0, 1, 3), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 16), (0, 3, 18), (0, 4, 3), (0, 4, 15), (0, 4, 27), (0, 6, 0), (0, 6, 4), (0, 6, 16), (0, 6, 18), (0, 7, 3), (0, 7, 15), (0, 7, 27), (1, 0, 0), (1, 0, 2), (1, 0, 4), (1, 0, 6), (1, 0, 12), (1, 0, 14), (1, 0, 24), (1, 0, 26), (1, 1, 0), (1, 4, 0), (1, 4, 2), (1, 4, 12), (1, 4, 14), (1, 4, 24), (1, 4, 26), (1, 7, 0), (1, 7, 2), (1, 7, 12), (1, 7, 14), (1, 7, 24), (1, 7, 26), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 8), (2, 1, 9), (2, 1, 20), (2, 1, 21), (2, 1, 22), (2, 1, 23), (2, 3, 0), (2, 5, 0), (2, 5, 1), (2, 5, 8), (2, 5, 9), (2, 5, 20), (2, 5, 21), (2, 5, 22), (2, 5, 23), (2, 8, 0), (2, 8, 1), (2, 8, 8), (2, 8, 9), (2, 8, 20), (2, 8, 21), (2, 8, 22), (2, 8, 23), (3, 0, 0), (3, 0, 1), (3, 0, 4), (3, 0, 5), (3, 0, 8), (3, 0, 11), (3, 0, 13), (3, 0, 16), (3, 0, 18), (3, 0, 25), (3, 1, 1), (3, 1, 9), (3, 1, 21), (3, 1, 23), (3, 3, 5), (3, 3, 17), (3, 3, 19), (3, 4, 13), (3, 4, 25), (3, 5, 9), (3, 5, 21), (3, 5, 23), (3, 6, 5), (3, 6, 17), (3, 6, 19), (3, 7, 13), (3, 7, 25), (3, 8, 9), (3, 8, 21), (3, 8, 23)]⟩, H 12, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 3), (0, 1, 3), (0, 3, 3), (1, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, R 15 7 0]
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 1), some (tr4 0 0 3)⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := N 8 [L 5 5 2, L 5 8 2, H 9, L 4 5 1, R 0 11 1, H 10, H 12, H 10, L 5 5 2, H 11, H 9, L 4 5 1, L 17 11 2, H 10, L 2 7 1, H 10]
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 2), some (tr4 0 0 3)⟩ 3 false c_41 = true := by decide

private def c_42 : BB4Cert := C 9 1
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 3), some (tr4 0 0 3)⟩ 3 false c_42 = true := by decide

private def c_43 : BB4Cert := N 7 [L 5 4 1, L 5 7 1, H 8, L 4 4 1, H 10, H 17, H 14, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 2), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 7, 2), (0, 7, 3), (0, 7, 6), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 3, 1), (1, 3, 3), (1, 3, 5), (1, 3, 7), (1, 7, 1), (1, 7, 3), (1, 7, 5), (1, 7, 7), (2, 3, 0), (2, 3, 2), (2, 3, 4), (2, 3, 6), (3, 0, 0), (3, 0, 1), (3, 0, 5), (3, 1, 1), (3, 1, 5), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 2, 6), (3, 3, 0), (3, 3, 1), (3, 3, 4), (3, 3, 5), (3, 6, 0), (3, 6, 1), (3, 6, 2), (3, 6, 3), (3, 6, 4), (3, 6, 5), (3, 6, 6), (3, 6, 7), (3, 7, 0), (3, 7, 1), (3, 7, 4), (3, 7, 5)]⟩, L 5 4 1, H 10, H 8, L 4 4 1, H 10, L 4 8 2, L 2 6 1, L 3 6 1]
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := N 7 [L 5 4 1, H 8, H 11, L 4 4 1, H 17, H 12, H 10, H 16, L 5 4 1, H 8, H 11, L 4 4 1, L 18 10 1, L 4 8 2, L 2 6 1, H 9]
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 1), some (tr4 0 0 3)⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := N 8 [L 5 5 1, L 5 8 1, H 9, L 4 5 1, H 11, H 22, H 9, H 11, L 5 5 1, H 11, H 9, L 4 5 1, L 4 7 1, L 4 11 2, H 9, L 4 7 1]
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 2), some (tr4 0 0 3)⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := L 5 1 1
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 0 0 3)⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := N 8 [L 9 7 1, H 9, H 14, L 10 7 2, R 0 9 1, H 14, H 11, L 24 7 2, L 9 7 1, H 9, H 14, L 10 7 2, L 16 7 2, L 14 7 2, L 12 7 2, L 18 7 2]
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 0), some (tr4 0 0 3)⟩ 3 false c_47 = true := by decide

private def c_48 : BB4Cert := L 1 5 2
private theorem ok_48 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 1), some (tr4 0 0 3)⟩ 3 false c_48 = true := by decide

private def c_49 : BB4Cert := L 5 3 2
private theorem ok_49 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 2), some (tr4 0 0 3)⟩ 3 false c_49 = true := by decide

private def c_50 : BB4Cert := R 12 1 0
private theorem ok_50 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 3), some (tr4 0 0 3)⟩ 3 false c_50 = true := by decide

private def c_51 : BB4Cert := N 5 [c_19, c_20, c_21, c_22, c_39, c_40, c_41, c_42, c_43, c_44, c_45, c_46, c_47, c_48, c_49, c_50]
private theorem ok_51 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 0 0 3)⟩ 3 false c_51 = true := by
  unfold c_51
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_cons ok_48 (verifyBB4Children_cons ok_49 (verifyBB4Children_cons ok_50 (verifyBB4Children_nil)))))))))))))))))

private def c_52 : BB4Cert := N 6 [N 8 [C 0 9, L 7 4 1, C 5 5, C 8 1, C 0 9, H 14, C 5 5, C 8 1, C 5 4, H 10, L 5 5 2, L 8 1 1, R 0 9 0, C 1 8, L 7 3 1, R 8 1 0], N 11 [L 0 12 3, L 8 4 2, L 5 8 2, L 11 1 1, C 5 7, H 13, L 5 8 2, C 0 14, L 5 7 2, H 13, L 5 8 2, L 11 1 1, C 6 8, H 13, L 9 3 1, R 0 14 1], N 7 [C 0 8, H 11, C 5 4, H 8, C 0 8, H 11, C 5 4, H 8, C 5 3, L 5 7 2, L 5 4 2, H 8, R 0 8 0, C 1 7, H 10, H 8], C 0 8, R 0 7 0, N 10 [L 0 13 5, L 12 4 2, H 11, H 14, R 5 6 0, H 12, R 6 8 0, R 0 13 0, H 16, H 14, H 11, L 13 1 1, R 5 6 0, H 12, G ⟨4, [0, 1, 2, 3, 4, 5, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 0, 14), (0, 0, 15), (0, 1, 3), (0, 1, 7), (0, 1, 15), (0, 2, 3), (0, 2, 7), (0, 2, 15), (0, 4, 3), (0, 4, 7), (0, 4, 15), (0, 8, 2), (0, 8, 3), (0, 8, 6), (0, 8, 7), (0, 8, 14), (0, 8, 15), (0, 9, 3), (0, 9, 7), (0, 9, 15), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 7), (1, 0, 15), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 1, 15), (1, 2, 0), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 2, 15), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 7), (1, 4, 15), (1, 8, 0), (1, 8, 1), (1, 8, 3), (1, 8, 7), (1, 8, 15), (2, 1, 0), (2, 1, 2), (2, 1, 6), (2, 1, 14), (2, 3, 0), (2, 3, 2), (2, 3, 6), (2, 3, 14), (2, 5, 0), (2, 5, 2), (2, 5, 6), (2, 5, 14), (2, 9, 0), (2, 9, 2), (2, 9, 6), (2, 9, 14), (3, 0, 4), (3, 0, 5), (3, 0, 12), (3, 0, 13), (3, 1, 4), (3, 1, 12), (3, 2, 4), (3, 2, 12), (3, 4, 4), (3, 4, 5), (3, 4, 12), (3, 4, 13), (3, 8, 4), (3, 8, 5), (3, 8, 12), (3, 8, 13), (3, 9, 4), (3, 9, 12)]⟩, R 0 13 0], R 5 3 0, N 7 [R 0 8 0, C 1 7, L 5 7 3, C 0 10, R 0 8 0, H 13, R 5 4 0, R 7 1 0, R 5 3 0, H 9, R 0 18 2, L 11 1 1, R 0 8 0, R 1 7 1, R 0 17 0, R 7 1 0], N 8 [L 0 9 3, L 7 4 1, L 5 5 2, L 8 1 1, C 5 4, H 10, L 5 5 2, C 0 11, L 5 4 2, H 10, L 5 5 2, L 8 1 1, C 3 8, H 10, L 7 3 1, R 0 11 0], N 9 [H 11, L 7 3 1, L 5 7 2, C 4 6, H 11, H 16, R 5 7 1, R 0 11 0, H 11, L 7 3 1, L 5 7 2, H 12, R 0 12 0, L 6 5 1, R 2 9 2, R 0 11 0], N 7 [C 0 13, H 11, L 5 4 2, H 8, H 9, L 5 5 2, C 5 5, C 0 9, L 5 3 2, L 5 7 2, L 5 4 2, H 8, C 0 10, C 6 2, C 2 7, R 0 9 0], N 9 [C 0 10, L 8 4 1, C 5 6, C 9 1, C 0 10, H 15, C 5 6, C 9 1, C 5 5, H 11, L 5 6 2, L 9 1 1, R 0 10 0, C 1 9, L 8 3 1, R 9 1 0], R 0 7 0, R 1 6 1, C 2 5, N 7 [C 0 10, C 6 2, H 8, R 0 9 0, R 0 8 0, H 13, R 5 4 0, R 7 1 0, C 3 5, R 0 10 0, H 8, L 13 1 1, R 0 8 0, R 1 7 1, R 2 6 2, R 7 1 0]]
private theorem ok_52 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 0 1 0)⟩ 3 false c_52 = true := by decide

private def c_53 : BB4Cert := N 6 [N 8 [C 0 9, L 7 4 1, H 11, C 8 1, C 0 9, C 5 8, H 11, C 8 1, H 10, C 5 4, H 11, L 8 1 1, R 0 9 0, C 1 8, L 7 3 1, R 8 1 0], N 7 [C 0 8, H 11, H 15, H 8, C 0 8, H 11, R 7 3 0, H 8, H 11, C 5 3, H 15, H 8, R 0 8 0, C 1 7, H 10, H 8], N 10 [H 12, H 15, C 7 4, H 15, R 0 11 1, H 14, R 8 3 1, H 11, H 12, L 5 7 2, L 7 4 1, H 13, C 2 17, H 20, C 2 9, H 11], N 11 [C 4 15, L 8 4 2, H 14, L 11 1 1, H 13, C 5 7, H 14, C 7 6, H 13, L 5 7 3, H 14, L 11 1 1, H 13, R 5 7 0, L 9 3 1, R 7 6 0], R 0 7 0, N 10 [L 0 13 5, H 11, H 18, L 15 1 1, H 12, R 5 6 0, H 13, R 7 6 1, H 14, H 11, H 12, H 12, H 12, R 5 6 0, H 16, R 7 6 1], N 9 [H 15, H 15, C 6 4, H 14, R 0 10 0, H 13, R 7 3 1, H 10, C 3 7, R 14 7 0, R 6 5 0, H 12, R 0 10 0, R 1 9 1, R 2 8 2, H 10], N 7 [R 0 8 0, C 1 7, H 13, L 13 1 1, R 0 8 0, R 5 7 0, H 10, R 7 1 0, H 9, R 5 3 0, H 13, H 10, R 0 8 0, R 1 7 1, H 30, R 7 1 0], N 8 [L 0 9 3, L 7 4 1, H 11, L 8 1 1, H 10, C 5 4, H 11, C 7 6, H 10, L 5 4 2, H 11, L 8 1 1, H 10, C 3 8, L 7 3 1, R 7 6 1], N 7 [H 13, H 11, L 5 7 2, H 8, H 9, H 12, C 5 4, H 12, H 11, L 5 3 2, L 5 7 2, H 8, H 13, R 1 8 1, C 6 2, H 12], N 10 [H 12, H 15, L 7 4 1, L 4 7 3, H 12, H 16, H 14, H 13, H 12, L 5 7 2, L 7 4 1, H 13, H 18, H 28, L 6 6 1, H 13], N 8 [C 0 9, H 12, H 13, H 9, C 0 9, H 12, R 8 3 0, H 9, H 12, C 5 4, H 13, H 9, R 0 9 0, C 1 8, H 11, H 9], R 0 7 0, R 1 6 1, C 2 5, N 7 [R 4 35 0, H 8, C 6 2, L 17 1 1, R 0 8 0, R 5 7 0, H 10, R 7 1 0, C 3 5, H 8, R 4 11 0, H 9, R 0 8 0, R 1 7 1, R 2 6 2, R 7 1 0]]
private theorem ok_53 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 0 1 1)⟩ 3 false c_53 = true := by decide

private def c_54 : BB4Cert := N 7 [N 9 [L 0 10 3, L 8 4 1, L 5 5 1, L 9 1 1, H 12, H 15, L 5 5 1, C 17 1, L 6 4 2, H 11, L 5 5 1, L 9 1 1, H 12, L 1 9 2, L 8 3 1, R 32 1 0], N 12 [L 0 13 3, L 9 4 2, L 5 8 1, L 12 1 1, L 6 7 2, H 14, L 5 8 1, C 4 10, L 6 7 2, H 14, L 5 8 1, L 12 1 1, L 7 8 1, H 14, L 10 3 1, L 7 12 1], N 8 [L 0 9 3, H 12, L 5 4 1, H 9, C 0 12, H 14, C 5 4, H 9, L 6 3 2, L 5 7 1, L 5 4 1, H 9, R 0 12 0, R 1 10 1, H 11, H 9], C 4 4, N 9 [C 0 12, C 0 11, H 10, R 0 14 0, R 0 10 0, H 15, R 0 13 0, R 9 1 0, G ⟨5, [0, 1, 2, 3, 4, 5, 10, 11, 20, 21], [0, 1, 2, 3, 4, 5, 6, 10, 11, 20, 21], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 10), (0, 0, 11), (0, 1, 3), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 2, 10), (0, 2, 11), (0, 5, 3), (0, 10, 0), (0, 10, 1), (0, 10, 2), (0, 10, 3), (0, 10, 6), (0, 10, 10), (0, 10, 11), (0, 21, 3), (1, 1, 0), (1, 1, 3), (1, 1, 5), (1, 1, 21), (1, 5, 1), (1, 5, 3), (1, 5, 5), (1, 5, 21), (1, 21, 0), (1, 21, 1), (1, 21, 3), (1, 21, 5), (1, 21, 21), (2, 0, 2), (2, 3, 0), (2, 4, 2), (2, 11, 0), (2, 20, 2), (3, 0, 4), (3, 0, 5), (3, 0, 20), (3, 1, 0), (3, 1, 4), (3, 1, 20), (3, 2, 5), (3, 5, 0), (3, 5, 4), (3, 5, 20), (3, 10, 5), (3, 21, 0), (3, 21, 4), (3, 21, 20)]⟩, H 14, H 10, H 11, R 0 10 0, R 1 9 1, C 2 8, R 9 1 0], N 12 [R 7 14 0, H 22, H 23, H 27, R 8 6 0, H 14, R 5 8 1, R 8 9 0, H 16, H 14, H 21, H 15, R 8 6 0, H 14, G ⟨4, [0, 1, 2, 3, 4, 5, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 0, 14), (0, 0, 15), (0, 1, 3), (0, 1, 15), (0, 2, 7), (0, 2, 15), (0, 4, 3), (0, 4, 6), (0, 4, 7), (0, 4, 14), (0, 4, 15), (0, 8, 3), (0, 8, 6), (0, 8, 7), (0, 8, 14), (0, 8, 15), (0, 9, 3), (0, 9, 15), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 7), (1, 0, 15), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 1, 15), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 2, 15), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 7), (1, 4, 15), (1, 8, 0), (1, 8, 1), (1, 8, 3), (1, 8, 7), (1, 8, 15), (1, 9, 3), (1, 9, 7), (1, 9, 15), (2, 0, 2), (2, 0, 6), (2, 0, 14), (2, 1, 0), (2, 1, 2), (2, 1, 6), (2, 1, 14), (2, 3, 0), (2, 3, 6), (2, 3, 14), (2, 5, 2), (2, 5, 6), (2, 5, 14), (2, 8, 2), (2, 8, 6), (2, 8, 14), (2, 9, 0), (2, 9, 2), (2, 9, 6), (2, 9, 14), (3, 0, 4), (3, 0, 5), (3, 0, 12), (3, 0, 13), (3, 1, 12), (3, 2, 4), (3, 2, 12), (3, 4, 4), (3, 4, 5), (3, 4, 12), (3, 4, 13), (3, 8, 4), (3, 8, 5), (3, 8, 12), (3, 8, 13), (3, 9, 12)]⟩, R 8 9 0], N 8 [R 0 9 0, C 1 8, H 11, H 9, R 0 9 0, H 12, R 9 3 1, H 9, R 9 3 0, C 7 4, H 11, H 9, R 0 9 0, R 1 8 1, H 11, H 9], N 12 [R 0 13 0, R 1 12 1, H 16, C 8 6, R 0 13 0, H 18, R 9 4 1, R 12 1 0, R 10 3 0, H 14, H 16, H 15, R 0 13 0, R 1 12 1, H 23, R 12 1 0], N 9 [L 0 10 3, L 8 4 1, L 5 5 1, L 9 1 1, C 6 4, H 11, L 5 5 1, H 12, L 6 4 2, H 11, L 5 5 1, L 9 1 1, L 3 9 1, H 11, L 8 3 1, H 12], N 10 [H 12, L 8 3 1, L 5 7 1, L 4 7 2, H 12, H 20, R 11 7 0, H 13, H 12, L 8 3 1, L 5 7 1, H 13, L 7 9 1, L 7 5 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 2), (2, 1, 1), (2, 1, 3), (2, 2, 0), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 1, 1), (3, 2, 1), (3, 3, 1)]⟩, H 13], N 8 [L 3 9 1, H 12, L 5 4 1, H 9, H 10, L 5 5 1, C 9 5, H 11, L 6 3 2, L 5 7 1, L 5 4 1, H 9, C 3 6, C 7 2, R 2 9 2, H 11], N 9 [C 0 20, H 13, L 5 5 1, H 10, H 11, H 11, C 10 5, H 16, C 6 4, H 13, L 5 5 1, H 10, R 0 17 0, C 1 12, C 2 9, H 16], R 0 13 0, R 1 8 1, N 8 [C 2 12, C 2 8, C 2 12, R 2 11 2, R 0 9 0, H 12, R 2 10 2, H 9, C 3 6, C 7 2, L 5 6 2, H 11, R 0 9 0, R 1 8 1, R 2 7 2, H 9], N 12 [C 8 6, C 11 2, H 13, R 8 5 0, R 0 13 0, H 18, R 9 4 1, R 12 1 0, R 3 10 1, R 7 6 0, H 13, H 14, R 0 13 0, R 1 12 1, R 2 11 2, R 12 1 0]]
private theorem ok_54 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 0 1 2)⟩ 3 false c_54 = true := by decide

private def c_55 : BB4Cert := N 8 [C 0 12, H 9, H 13, R 0 11 0, R 0 9 0, F ⟨[(0, 1), (2, 3), (2, 2), (4, 2), (2, 5), (6, 2), (2, 5)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (9, 10), (6, 6), (11, 12), (6, 6), (4, 5), (6, 6), (7, 8), (9, 10)], [(0, 0, 0), (0, 0, 4), (0, 0, 11), (0, 1, 3), (0, 1, 8), (0, 1, 10), (0, 4, 3), (0, 4, 8), (0, 4, 10), (0, 6, 3), (0, 6, 8), (0, 6, 10), (1, 1, 0), (1, 1, 2), (1, 1, 7), (1, 1, 9), (1, 4, 0), (1, 4, 2), (1, 4, 7), (1, 4, 9), (1, 6, 0), (1, 6, 2), (1, 6, 7), (1, 6, 9), (2, 3, 0), (2, 3, 1), (2, 3, 4), (2, 3, 5), (2, 3, 11), (2, 3, 12), (2, 5, 0), (2, 5, 1), (2, 5, 4), (2, 5, 5), (2, 5, 11), (2, 5, 12), (3, 0, 2), (3, 0, 5), (3, 0, 7), (3, 0, 9), (3, 0, 12), (3, 3, 4), (3, 3, 11), (3, 5, 4), (3, 5, 11)]⟩, H 11, R 0 10 0, C 3 6, H 9, H 13, R 0 12 0, R 0 9 0, R 1 8 1, R 2 7 2, R 0 13 0]
private theorem ok_55 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 0), some (tr4 0 1 3)⟩ 3 false c_55 = true := by decide

private def c_56 : BB4Cert := L 5 4 1
private theorem ok_56 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 1), some (tr4 0 1 3)⟩ 3 false c_56 = true := by decide

private def c_57 : BB4Cert := N 8 [L 5 5 1, L 5 8 1, H 9, L 4 5 2, R 0 11 1, H 10, H 12, L 5 7 1, L 5 5 1, H 11, H 9, C 4 6, F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (4, 5)], [(0, 1), (2, 3), (4, 5), (6, 6), (6, 6), (7, 8), (6, 6), (4, 5), (6, 6)], [(0, 0, 0), (0, 0, 7), (0, 1, 3), (0, 1, 8), (0, 3, 2), (0, 3, 7), (0, 5, 3), (0, 5, 8), (0, 6, 0), (0, 6, 2), (0, 6, 7), (1, 1, 0), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 5), (2, 0, 4), (2, 3, 0), (2, 3, 4), (2, 6, 0), (2, 6, 4), (3, 0, 2), (3, 0, 5), (3, 0, 7), (3, 3, 5), (3, 4, 2), (3, 4, 7), (3, 6, 5)]⟩, H 10, L 2 7 1, H 10]
private theorem ok_57 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 2), some (tr4 0 1 3)⟩ 3 false c_57 = true := by decide

private def c_58 : BB4Cert := L 5 1 1
private theorem ok_58 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 3), some (tr4 0 1 3)⟩ 3 false c_58 = true := by decide

private def c_59 : BB4Cert := C 0 8
private theorem ok_59 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 0), some (tr4 0 1 3)⟩ 3 false c_59 = true := by decide

private def c_60 : BB4Cert := N 6 [C 0 7, H 12, H 10, H 13, C 0 7, H 12, R 6 3 0, H 13, H 12, H 8, H 10, C 5 2, R 0 7 0, C 1 6, H 11, H 13]
private theorem ok_60 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_60 = true := by decide

private def c_61 : BB4Cert := N 6 [C 0 7, H 13, H 9, H 10, C 0 7, H 13, H 9, H 10, H 8, H 9, H 9, C 5 2, R 0 7 0, C 1 6, H 12, H 10]
private theorem ok_61 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 2), some (tr4 0 1 3)⟩ 3 false c_61 = true := by decide

private def c_62 : BB4Cert := C 7 1
private theorem ok_62 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 3), some (tr4 0 1 3)⟩ 3 false c_62 = true := by decide

private def c_63 : BB4Cert := N 7 [L 5 4 1, L 5 7 1, H 8, C 4 4, G ⟨5, [0, 1, 2, 3, 4, 5, 10, 11, 20, 21], [0, 1, 2, 3, 4, 5, 6, 10, 11, 20, 21], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 10), (0, 0, 11), (0, 1, 3), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 2, 10), (0, 2, 11), (0, 5, 3), (0, 10, 0), (0, 10, 1), (0, 10, 2), (0, 10, 3), (0, 10, 6), (0, 10, 10), (0, 10, 11), (0, 21, 3), (1, 1, 0), (1, 1, 3), (1, 1, 5), (1, 1, 21), (1, 5, 1), (1, 5, 3), (1, 5, 5), (1, 5, 21), (1, 21, 0), (1, 21, 1), (1, 21, 3), (1, 21, 5), (1, 21, 21), (2, 3, 0), (2, 11, 0), (3, 0, 2), (3, 0, 4), (3, 0, 5), (3, 0, 20), (3, 1, 0), (3, 1, 4), (3, 1, 20), (3, 2, 5), (3, 4, 2), (3, 5, 0), (3, 5, 4), (3, 5, 20), (3, 10, 5), (3, 20, 2), (3, 21, 0), (3, 21, 4), (3, 21, 20)]⟩, H 16, H 8, R 9 3 1, L 5 4 1, H 10, H 8, C 9 5, R 0 13 0, R 1 8 1, H 8, R 3 10 1]
private theorem ok_63 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 0), some (tr4 0 1 3)⟩ 3 false c_63 = true := by decide

private def c_64 : BB4Cert := N 7 [L 5 4 1, H 8, H 11, C 4 4, H 10, H 8, H 11, R 9 3 1, L 5 4 1, H 8, H 11, C 9 5, R 0 13 0, H 8, R 2 7 2, H 13]
private theorem ok_64 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_64 = true := by decide

private def c_65 : BB4Cert := N 8 [L 5 5 1, L 5 8 1, H 9, L 4 5 2, H 11, H 20, H 9, R 10 5 1, L 5 5 1, H 11, H 9, C 10 7, L 5 9 1, H 28, H 9, R 30 16 0]
private theorem ok_65 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_65 = true := by decide

private def c_66 : BB4Cert := L 5 1 1
private theorem ok_66 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 0 1 3)⟩ 3 false c_66 = true := by decide

private def c_67 : BB4Cert := R 0 9 0
private theorem ok_67 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 0), some (tr4 0 1 3)⟩ 3 false c_67 = true := by decide

private def c_68 : BB4Cert := N 6 [C 1 8, H 13, H 7, C 1 8, R 0 7 0, H 12, R 6 3 0, R 1 7 1, H 10, H 9, H 7, C 1 9, R 0 7 0, R 1 6 1, C 2 5, R 1 7 1]
private theorem ok_68 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 1), some (tr4 0 1 3)⟩ 3 false c_68 = true := by decide

private def c_69 : BB4Cert := N 6 [L 7 3 1, H 7, H 10, L 8 3 2, R 0 7 0, H 16, H 9, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 3), (0, 1, 3), (0, 2, 3), (0, 3, 3), (1, 1, 0), (1, 1, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1)]⟩, L 7 3 1, H 7, H 10, L 9 3 2, R 0 7 0, R 1 6 1, C 2 5, R 2 6 2]
private theorem ok_69 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 2), some (tr4 0 1 3)⟩ 3 false c_69 = true := by decide

private def c_70 : BB4Cert := R 7 1 0
private theorem ok_70 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 3), some (tr4 0 1 3)⟩ 3 false c_70 = true := by decide

private def c_71 : BB4Cert := N 5 [c_55, c_56, c_57, c_58, c_59, c_60, c_61, c_62, c_63, c_64, c_65, c_66, c_67, c_68, c_69, c_70]
private theorem ok_71 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 0 1 3)⟩ 3 false c_71 = true := by
  unfold c_71
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_55 (verifyBB4Children_cons ok_56 (verifyBB4Children_cons ok_57 (verifyBB4Children_cons ok_58 (verifyBB4Children_cons ok_59 (verifyBB4Children_cons ok_60 (verifyBB4Children_cons ok_61 (verifyBB4Children_cons ok_62 (verifyBB4Children_cons ok_63 (verifyBB4Children_cons ok_64 (verifyBB4Children_cons ok_65 (verifyBB4Children_cons ok_66 (verifyBB4Children_cons ok_67 (verifyBB4Children_cons ok_68 (verifyBB4Children_cons ok_69 (verifyBB4Children_cons ok_70 (verifyBB4Children_nil)))))))))))))))))

private def c_72 : BB4Cert := N 8 [L 0 9 3, L 7 4 1, L 5 5 2, L 8 1 1, L 0 9 3, H 14, L 5 5 2, C 16 1, L 5 4 2, H 10, L 5 5 2, L 8 1 1, L 3 15 1, L 1 8 2, L 7 3 1, L 3 12 2]
private theorem ok_72 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_72 = true := by decide

private def c_73 : BB4Cert := N 11 [L 0 12 3, L 8 4 2, L 5 8 2, L 11 1 1, L 5 7 2, H 13, L 5 8 2, L 4 9 1, L 5 7 2, H 13, L 5 8 2, L 11 1 1, L 6 8 1, H 13, L 9 3 1, L 3 11 1]
private theorem ok_73 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 0 1), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_73 = true := by decide

private def c_74 : BB4Cert := N 7 [L 0 8 3, H 11, L 5 4 2, H 8, R 0 11 1, H 11, C 5 4, H 8, L 5 3 2, L 5 7 2, L 5 4 2, H 8, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 4)], [(0, 1), (2, 3), (4, 5), (6, 6), (6, 7), (8, 9), (6, 6), (6, 6), (6, 10), (6, 6), (11, 12), (13, 14), (6, 6), (6, 15), (16, 17), (6, 6), (6, 18), (6, 6), (11, 12)], [(0, 0, 0), (0, 0, 8), (0, 0, 16), (0, 1, 3), (0, 1, 4), (0, 1, 12), (0, 1, 13), (0, 4, 9), (0, 4, 17), (0, 5, 0), (0, 5, 8), (0, 5, 16), (0, 6, 3), (0, 6, 4), (0, 6, 12), (0, 6, 13), (1, 1, 0), (1, 1, 5), (1, 1, 14), (1, 3, 2), (1, 3, 11), (1, 6, 0), (1, 6, 5), (1, 6, 14), (1, 7, 2), (1, 7, 11), (2, 0, 7), (2, 0, 15), (2, 3, 0), (2, 4, 1), (2, 4, 10), (2, 4, 18), (2, 5, 7), (2, 5, 15), (2, 7, 0), (3, 0, 5), (3, 0, 14), (3, 3, 10), (3, 3, 18), (3, 5, 5), (3, 5, 14), (3, 7, 10), (3, 7, 18)]⟩, L 1 7 2, H 10, H 8]
private theorem ok_74 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_74 = true := by decide

private def c_75 : BB4Cert := L 4 3 1
private theorem ok_75 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_75 = true := by decide

private def c_76 : BB4Cert := R 0 9 1
private theorem ok_76 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_76 = true := by decide

private def c_77 : BB4Cert := N 8 [H 10, H 13, H 12, H 15, R 0 9 1, H 12, H 15, H 9, H 10, H 14, H 12, H 16, H 25, H 14, R 2 7 3, H 9]
private theorem ok_77 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_77 = true := by decide

private def c_78 : BB4Cert := N 10 [L 3 13 3, H 16, C 2 9, H 11, R 0 11 1, H 14, R 11 3 1, H 11, R 11 3 0, C 9 4, L 2 9 1, H 11, H 17, R 1 10 2, H 13, H 11]
private theorem ok_78 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_78 = true := by decide

private def c_79 : BB4Cert := N 7 [H 10, L 1 7 2, L 5 7 3, L 4 5 2, R 0 10 1, H 15, H 8, R 11 1 0, R 11 3 0, H 9, L 2 16 1, L 27 1 1, R 5 15 0, R 1 9 2, H 8, L 3 16 2]
private theorem ok_79 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_79 = true := by decide

private def c_80 : BB4Cert := N 8 [L 0 9 3, L 7 4 1, L 5 5 2, L 8 1 1, C 5 4, H 10, L 5 5 2, C 4 6, L 5 4 2, H 10, L 5 5 2, L 8 1 1, L 3 8 1, H 10, L 7 3 1, L 3 8 1]
private theorem ok_80 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_80 = true := by decide

private def c_81 : BB4Cert := N 9 [H 11, L 7 3 1, L 5 7 2, L 4 6 1, H 11, H 18, R 17 7 0, L 6 7 1, H 11, L 7 3 1, L 5 7 2, L 4 6 1, H 13, L 6 5 1, H 15, L 3 8 1]
private theorem ok_81 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_81 = true := by decide

private def c_82 : BB4Cert := N 7 [L 3 8 1, H 11, L 5 4 2, H 8, H 9, L 5 5 2, C 13 5, C 4 4, L 5 3 2, L 5 7 2, L 5 4 2, H 8, L 3 5 1, C 6 2, L 2 7 1, H 10]
private theorem ok_82 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_82 = true := by decide

private def c_83 : BB4Cert := L 4 3 1
private theorem ok_83 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_83 = true := by decide

private def c_84 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (4, 5), (4, 4), (4, 4), (6, 7), (4, 8), (4, 4), (6, 7)], [(0, 0, 0), (0, 0, 6), (0, 1, 3), (0, 1, 7), (0, 3, 2), (0, 3, 6), (0, 4, 3), (0, 4, 7), (0, 5, 0), (0, 5, 2), (0, 5, 6), (1, 1, 0), (1, 1, 5), (1, 1, 8), (1, 4, 0), (1, 4, 1), (1, 4, 5), (1, 4, 8), (2, 3, 0), (2, 5, 0), (3, 0, 5), (3, 0, 8), (3, 3, 5), (3, 3, 8), (3, 5, 5), (3, 5, 8)]⟩
private theorem ok_84 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_84 = true := by decide

private def c_85 : BB4Cert := H 12
private theorem ok_85 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 0), none, some (tr4 1 0 0)⟩ 3 false c_85 = true := by decide

private def c_86 : BB4Cert := L 3 11 3
private theorem ok_86 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 1), none, some (tr4 1 0 0)⟩ 3 false c_86 = true := by decide

private def c_87 : BB4Cert := H 20
private theorem ok_87 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 2), none, some (tr4 1 0 0)⟩ 3 false c_87 = true := by decide

private def c_88 : BB4Cert := C 3 7
private theorem ok_88 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 3), none, some (tr4 1 0 0)⟩ 3 false c_88 = true := by decide

private def c_89 : BB4Cert := R 0 9 1
private theorem ok_89 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 0), none, some (tr4 1 0 0)⟩ 3 false c_89 = true := by decide

private def c_90 : BB4Cert := H 12
private theorem ok_90 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 1), none, some (tr4 1 0 0)⟩ 3 false c_90 = true := by decide

private def c_91 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (5, 6), (2, 2), (2, 7), (2, 8), (2, 9), (5, 6)], [(0, 1), (2, 3), (4, 5), (4, 4), (4, 4), (6, 7), (4, 8), (9, 4), (10, 11), (4, 4), (4, 12), (4, 4), (13, 14), (4, 8), (9, 4)], [(0, 0, 0), (0, 0, 6), (0, 0, 13), (0, 1, 3), (0, 1, 11), (0, 4, 2), (0, 4, 7), (0, 4, 9), (0, 4, 14), (0, 7, 3), (0, 7, 11), (0, 9, 2), (0, 9, 7), (0, 9, 9), (0, 9, 14), (1, 1, 0), (1, 1, 5), (1, 1, 12), (1, 3, 2), (1, 3, 10), (1, 6, 1), (1, 6, 7), (1, 6, 14), (1, 7, 0), (1, 7, 5), (1, 7, 12), (1, 8, 2), (1, 8, 10), (2, 3, 0), (2, 4, 1), (2, 4, 8), (2, 5, 0), (2, 5, 6), (2, 5, 13), (2, 8, 0), (2, 9, 1), (2, 9, 8), (3, 0, 5), (3, 0, 12), (3, 3, 8), (3, 6, 5), (3, 6, 12), (3, 8, 8)]⟩
private theorem ok_91 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), none, some (tr4 1 0 0)⟩ 3 false c_91 = true := by decide

private def c_92 : BB4Cert := H 9
private theorem ok_92 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 3), none, some (tr4 1 0 0)⟩ 3 false c_92 = true := by decide

private def c_93 : BB4Cert := H 12
private theorem ok_93 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 0), none, some (tr4 1 0 0)⟩ 3 false c_93 = true := by decide

private def c_94 : BB4Cert := H 18
private theorem ok_94 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 1), none, some (tr4 1 0 0)⟩ 3 false c_94 = true := by decide

private def c_95 : BB4Cert := H 28
private theorem ok_95 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), none, some (tr4 1 0 0)⟩ 3 false c_95 = true := by decide

private def c_96 : BB4Cert := L 3 7 2
private theorem ok_96 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_96 = true := by decide

private def c_97 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 5)], [(0, 1), (2, 3), (4, 5), (4, 4), (4, 4), (6, 7), (4, 8), (4, 4), (9, 10), (4, 11), (4, 4), (12, 13), (4, 8), (4, 4)], [(0, 0, 0), (0, 0, 6), (0, 0, 12), (0, 1, 3), (0, 1, 10), (0, 4, 7), (0, 4, 13), (0, 5, 0), (0, 5, 6), (0, 5, 12), (0, 6, 3), (0, 6, 10), (0, 8, 7), (0, 8, 13), (1, 1, 0), (1, 1, 5), (1, 1, 11), (1, 3, 2), (1, 3, 9), (1, 6, 0), (1, 6, 5), (1, 6, 11), (1, 7, 2), (1, 7, 9), (2, 3, 0), (2, 4, 1), (2, 4, 8), (2, 7, 0), (2, 8, 1), (2, 8, 8), (3, 0, 5), (3, 0, 11), (3, 3, 8), (3, 5, 5), (3, 5, 11), (3, 7, 8)]⟩
private theorem ok_97 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 0), none, some (tr4 1 0 0)⟩ 3 false c_97 = true := by decide

private def c_98 : BB4Cert := H 16
private theorem ok_98 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_98 = true := by decide

private def c_99 : BB4Cert := L 3 9 3
private theorem ok_99 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_99 = true := by decide

private def c_100 : BB4Cert := H 9
private theorem ok_100 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 0)⟩ 3 false c_100 = true := by decide

private def c_101 : BB4Cert := N 8 [c_85, c_86, c_87, c_88, c_89, c_90, c_91, c_92, c_93, c_94, c_95, c_96, c_97, c_98, c_99, c_100]
private theorem ok_101 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_101 = true := by
  unfold c_101
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_85 (verifyBB4Children_cons ok_86 (verifyBB4Children_cons ok_87 (verifyBB4Children_cons ok_88 (verifyBB4Children_cons ok_89 (verifyBB4Children_cons ok_90 (verifyBB4Children_cons ok_91 (verifyBB4Children_cons ok_92 (verifyBB4Children_cons ok_93 (verifyBB4Children_cons ok_94 (verifyBB4Children_cons ok_95 (verifyBB4Children_cons ok_96 (verifyBB4Children_cons ok_97 (verifyBB4Children_cons ok_98 (verifyBB4Children_cons ok_99 (verifyBB4Children_cons ok_100 (verifyBB4Children_nil)))))))))))))))))

private def c_102 : BB4Cert := L 2 5 1
private theorem ok_102 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_102 = true := by decide

private def c_103 : BB4Cert := N 7 [L 3 5 1, C 6 2, H 8, L 10 1 1, R 0 10 1, H 15, H 8, R 11 1 0, L 3 5 1, L 3 7 1, H 8, L 10 1 1, C 3 7, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (4, 5), (4, 4), (4, 4), (6, 7), (4, 8), (4, 4), (6, 7)], [(0, 0, 0), (0, 0, 6), (0, 1, 3), (0, 1, 7), (0, 4, 3), (0, 4, 7), (0, 6, 3), (0, 6, 7), (1, 1, 0), (1, 1, 5), (1, 1, 8), (1, 4, 1), (1, 4, 5), (1, 4, 8), (1, 6, 0), (1, 6, 1), (1, 6, 5), (1, 6, 8), (2, 3, 0), (2, 5, 0), (3, 0, 5), (3, 0, 8), (3, 3, 2), (3, 3, 5), (3, 3, 6), (3, 3, 8), (3, 5, 0), (3, 5, 2), (3, 5, 5), (3, 5, 6), (3, 5, 8)]⟩, H 8, L 3 12 2]
private theorem ok_103 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_103 = true := by decide

private def c_104 : BB4Cert := N 6 [c_72, c_73, c_74, c_75, c_76, c_77, c_78, c_79, c_80, c_81, c_82, c_83, c_84, c_101, c_102, c_103]
private theorem ok_104 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_104 = true := by
  unfold c_104
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_72 (verifyBB4Children_cons ok_73 (verifyBB4Children_cons ok_74 (verifyBB4Children_cons ok_75 (verifyBB4Children_cons ok_76 (verifyBB4Children_cons ok_77 (verifyBB4Children_cons ok_78 (verifyBB4Children_cons ok_79 (verifyBB4Children_cons ok_80 (verifyBB4Children_cons ok_81 (verifyBB4Children_cons ok_82 (verifyBB4Children_cons ok_83 (verifyBB4Children_cons ok_84 (verifyBB4Children_cons ok_101 (verifyBB4Children_cons ok_102 (verifyBB4Children_cons ok_103 (verifyBB4Children_nil)))))))))))))))))

private def c_105 : BB4Cert := N 8 [L 0 9 3, L 7 4 1, H 11, L 8 1 1, L 0 9 3, C 5 8, H 11, C 16 1, H 10, L 5 4 2, H 11, L 8 1 1, H 14, L 1 8 2, L 7 3 1, H 13]
private theorem ok_105 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 0), none, some (tr4 1 0 1)⟩ 3 false c_105 = true := by decide

private def c_106 : BB4Cert := N 7 [L 0 8 3, H 11, H 15, H 8, R 0 12 1, H 11, H 24, H 8, H 11, L 5 3 2, H 15, H 8, L 21 11 1, L 1 7 2, H 10, H 8]
private theorem ok_106 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 1), none, some (tr4 1 0 1)⟩ 3 false c_106 = true := by decide

private def c_107 : BB4Cert := N 10 [H 12, H 15, L 7 4 1, L 4 7 1, L 6 12 2, H 14, H 28, H 11, H 12, L 5 7 2, L 7 4 1, L 4 7 1, L 3 17 1, L 6 14 1, L 2 9 1, H 11]
private theorem ok_107 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 2), none, some (tr4 1 0 1)⟩ 3 false c_107 = true := by decide

private def c_108 : BB4Cert := L 4 3 1
private theorem ok_108 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 3), none, some (tr4 1 0 1)⟩ 3 false c_108 = true := by decide

private def c_109 : BB4Cert := N 8 [H 10, C 1 9, R 0 10 1, R 0 12 1, R 0 9 1, H 12, R 7 3 0, H 9, H 10, H 13, H 11, H 13, R 0 38 1, R 0 17 1, R 2 7 3, H 9]
private theorem ok_109 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 0), none, some (tr4 1 0 1)⟩ 3 false c_109 = true := by decide

private def c_110 : BB4Cert := N 12 [L 0 17 5, H 13, H 23, H 21, H 14, R 7 6 0, H 15, R 7 8 0, H 18, H 13, H 14, H 16, H 14, R 7 6 0, H 20, H 15]
private theorem ok_110 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 1), none, some (tr4 1 0 1)⟩ 3 false c_110 = true := by decide

private def c_111 : BB4Cert := N 9 [L 3 7 1, H 15, C 6 4, H 12, H 11, H 14, R 11 3 1, H 16, L 3 7 1, R 15 7 0, R 11 5 0, H 12, L 9 19 3, R 10 11 1, R 6 12 0, C 9 2]
private theorem ok_111 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 2), none, some (tr4 1 0 1)⟩ 3 false c_111 = true := by decide

private def c_112 : BB4Cert := N 7 [H 17, L 1 7 2, H 13, L 4 5 2, R 0 10 1, H 8, H 12, R 11 1 0, H 9, R 11 3 0, H 13, H 24, H 18, H 8, H 30, H 9]
private theorem ok_112 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 3), none, some (tr4 1 0 1)⟩ 3 false c_112 = true := by decide

private def c_113 : BB4Cert := N 8 [L 0 9 3, L 7 4 1, H 11, L 8 1 1, H 10, C 5 4, H 11, C 4 6, H 10, L 5 4 2, H 11, L 8 1 1, H 10, L 3 8 1, L 7 3 1, H 11]
private theorem ok_113 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 0), none, some (tr4 1 0 1)⟩ 3 false c_113 = true := by decide

private def c_114 : BB4Cert := N 7 [H 13, H 11, L 5 7 2, H 8, H 9, H 16, C 5 4, C 4 4, H 11, L 5 3 2, L 5 7 2, H 8, L 3 5 1, R 7 10 0, C 6 2, C 7 2]
private theorem ok_114 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 1), none, some (tr4 1 0 1)⟩ 3 false c_114 = true := by decide

private def c_115 : BB4Cert := N 10 [H 12, H 15, L 7 4 1, L 4 7 1, H 12, H 24, H 14, L 6 8 1, H 12, L 5 7 2, L 7 4 1, L 4 7 1, L 3 11 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 3), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, L 6 6 1, C 10 2]
private theorem ok_115 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 2), none, some (tr4 1 0 1)⟩ 3 false c_115 = true := by decide

private def c_116 : BB4Cert := L 4 3 1
private theorem ok_116 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 1)⟩ 3 false c_116 = true := by decide

private def c_117 : BB4Cert := N 8 [F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 5)], [(0, 1), (2, 3), (4, 5), (6, 6), (6, 7), (8, 9), (6, 6), (10, 11), (12, 13), (6, 6), (4, 14), (6, 6), (6, 15), (6, 6), (6, 6), (16, 9), (12, 13)], [(0, 0, 0), (0, 0, 4), (0, 1, 3), (0, 1, 13), (0, 3, 1), (0, 3, 2), (0, 3, 5), (0, 3, 12), (0, 3, 14), (0, 4, 0), (0, 4, 4), (0, 5, 3), (0, 5, 13), (0, 6, 1), (0, 6, 2), (0, 6, 5), (0, 6, 12), (0, 6, 14), (0, 7, 0), (0, 7, 4), (1, 0, 3), (1, 0, 8), (1, 0, 11), (1, 0, 16), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 3, 9), (1, 4, 1), (1, 4, 3), (1, 4, 8), (1, 4, 11), (1, 4, 16), (1, 5, 0), (1, 5, 2), (1, 5, 10), (1, 6, 9), (1, 7, 1), (1, 7, 3), (1, 7, 8), (1, 7, 11), (1, 7, 16), (2, 1, 5), (2, 1, 15), (2, 3, 0), (2, 3, 1), (2, 3, 7), (2, 5, 5), (2, 5, 15), (2, 6, 0), (2, 6, 1), (2, 6, 7), (3, 0, 5), (3, 0, 15), (3, 1, 1), (3, 1, 7), (3, 4, 5), (3, 4, 15), (3, 5, 1), (3, 5, 7), (3, 7, 5), (3, 7, 15)]⟩, H 15, R 9 13 1, C 4 7, R 0 9 1, H 12, R 7 3 0, H 9, H 15, L 11 5 2, C 3 11, H 17, L 18 13 1, R 9 9 2, R 6 7 0, H 9]
private theorem ok_117 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 0), none, some (tr4 1 0 1)⟩ 3 false c_117 = true := by decide

private def c_118 : BB4Cert := N 13 [L 11 18 1, H 19, R 5 10 0, H 16, H 15, R 7 8 0, R 6 8 0, R 4 10 1, H 25, L 13 5 1, C 13 2, H 16, L 17 9 1, R 7 8 0, R 6 8 0, C 12 2]
private theorem ok_118 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 1), none, some (tr4 1 0 1)⟩ 3 false c_118 = true := by decide

private def c_119 : BB4Cert := L 2 5 1
private theorem ok_119 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 2), none, some (tr4 1 0 1)⟩ 3 false c_119 = true := by decide

private def c_120 : BB4Cert := N 7 [L 3 5 1, H 8, C 6 2, H 9, R 0 10 1, H 8, H 12, R 11 1 0, L 3 5 1, H 8, H 10, H 9, H 10, H 8, H 13, H 9]
private theorem ok_120 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 0 1)⟩ 3 false c_120 = true := by decide

private def c_121 : BB4Cert := N 6 [c_105, c_106, c_107, c_108, c_109, c_110, c_111, c_112, c_113, c_114, c_115, c_116, c_117, c_118, c_119, c_120]
private theorem ok_121 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 1 0 1)⟩ 3 false c_121 = true := by
  unfold c_121
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_105 (verifyBB4Children_cons ok_106 (verifyBB4Children_cons ok_107 (verifyBB4Children_cons ok_108 (verifyBB4Children_cons ok_109 (verifyBB4Children_cons ok_110 (verifyBB4Children_cons ok_111 (verifyBB4Children_cons ok_112 (verifyBB4Children_cons ok_113 (verifyBB4Children_cons ok_114 (verifyBB4Children_cons ok_115 (verifyBB4Children_cons ok_116 (verifyBB4Children_cons ok_117 (verifyBB4Children_cons ok_118 (verifyBB4Children_cons ok_119 (verifyBB4Children_cons ok_120 (verifyBB4Children_nil)))))))))))))))))

private def c_122 : BB4Cert := N 7 [N 9 [L 0 10 3, L 8 4 1, L 5 5 1, L 9 1 1, H 12, H 15, L 5 5 1, C 4 8, L 6 4 2, H 11, L 5 5 1, L 9 1 1, H 12, L 1 9 2, L 8 3 1, H 13], N 12 [L 0 13 3, L 9 4 2, L 5 8 1, L 12 1 1, L 6 7 2, H 14, L 5 8 1, L 4 10 1, L 6 7 2, H 14, L 5 8 1, L 12 1 1, L 7 8 1, H 14, L 10 3 1, H 15], N 8 [L 0 9 3, H 12, L 5 4 1, H 9, H 34, H 16, C 5 4, H 9, L 6 3 2, L 5 7 1, L 5 4 1, H 9, L 27 18 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, H 11, H 9], L 4 4 1, N 9 [L 0 12 3, L 0 11 3, H 10, L 4 6 1, H 12, H 15, R 5 23 1, R 17 1 0, H 18, H 14, H 10, L 4 6 1, H 12, H 14, L 2 8 1, H 13], N 10 [H 12, H 15, H 18, H 19, H 18, H 14, H 17, H 11, H 12, H 16, H 20, H 20, H 29, R 8 8 0, R 2 9 4, H 11], N 8 [L 3 15 1, L 1 8 2, H 11, H 9, R 9 3 0, H 14, R 13 3 1, H 9, R 15 3 0, C 7 4, H 11, H 9, R 9 3 0, H 51, H 11, H 9], N 11 [L 0 12 3, L 9 4 1, L 9 7 1, L 11 1 1, C 6 6, H 13, L 5 7 2, L 4 9 1, L 2 16 1, H 13, L 5 7 2, L 11 1 1, L 2 13 1, H 13, L 9 3 1, H 14], N 9 [L 0 10 3, L 8 4 1, L 5 5 1, L 9 1 1, C 6 4, H 11, L 5 5 1, L 4 7 1, L 6 4 2, H 11, L 5 5 1, L 9 1 1, L 3 9 1, H 11, L 8 3 1, H 12], N 10 [H 12, L 8 3 1, L 5 7 1, L 4 7 1, H 12, H 22, R 19 7 0, H 14, H 12, L 8 3 1, L 5 7 1, L 4 7 1, L 3 11 1, L 7 5 1, L 2 21 1, C 10 2], N 8 [L 3 9 1, H 12, L 5 4 1, H 9, H 10, L 5 5 1, C 15 5, L 4 5 1, L 6 3 2, L 5 7 1, L 5 4 1, H 9, L 3 6 1, C 7 2, L 2 14 1, C 8 2], L 4 4 1, N 10 [L 3 11 1, H 14, L 20 20 1, H 11, H 12, H 18, R 15 17 0, L 4 7 1, L 6 5 3, L 3 11 1, L 5 6 2, H 11, L 3 8 1, R 15 9 2, L 2 10 1, C 9 2], N 10 [H 15, H 38, L 11 16 1, H 15, H 21, H 14, R 13 10 1, H 11, H 15, R 7 12 0, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, H 15, L 23 14 1, R 8 8 0, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, H 11], N 8 [L 3 6 1, L 2 8 1, L 2 12 1, H 11, G ⟨5, [0, 1, 3, 6, 13, 22, 27], [0, 1, 2, 3, 5, 10, 11, 13, 22, 23, 26, 27], [(0, 0, 0), (0, 0, 22), (0, 1, 3), (0, 1, 23), (0, 6, 2), (0, 6, 22), (0, 13, 3), (0, 13, 23), (0, 22, 2), (0, 22, 22), (1, 1, 0), (1, 1, 11), (1, 1, 27), (1, 13, 1), (1, 13, 11), (1, 13, 27), (2, 0, 10), (2, 0, 26), (2, 3, 0), (2, 3, 5), (2, 3, 10), (2, 3, 13), (2, 3, 26), (2, 27, 0), (2, 27, 5), (2, 27, 10), (2, 27, 13), (2, 27, 26), (3, 0, 5), (3, 0, 13), (3, 6, 5), (3, 6, 13), (3, 22, 5), (3, 22, 13)]⟩, H 14, R 8 12 0, H 9, L 3 6 1, C 7 2, L 5 6 2, H 11, L 11 18 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, L 2 12 1, H 9], N 9 [H 11, H 11, H 14, L 4 6 1, H 11, H 11, H 20, H 13, H 11, L 9 5 1, L 5 6 2, L 4 6 1, L 3 10 1, H 11, L 2 14 1, C 8 2]]
private theorem ok_122 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 1 0 2)⟩ 3 false c_122 = true := by decide

private def c_123 : BB4Cert := N 5 [N 8 [L 3 6 1, H 9, H 13, L 4 6 1, H 10, L 15 10 1, H 11, L 20 20 1, L 3 6 1, H 9, H 13, L 4 6 1, H 10, H 23, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, L 11 8 1], L 5 4 1, N 8 [L 5 5 1, L 5 8 1, H 9, L 4 5 1, H 19, H 10, H 12, L 5 7 1, L 5 5 1, H 11, H 9, L 4 5 1, L 20 11 1, H 10, L 2 7 1, H 10], L 5 1 1, N 10 [C 0 16, H 11, H 15, H 17, R 0 11 1, H 16, H 13, R 0 12 1, C 3 8, H 11, H 15, H 17, H 23, H 21, H 19, R 0 12 1], N 6 [L 0 7 3, H 12, H 10, H 13, R 0 9 1, H 8, H 10, H 15, H 12, H 8, H 10, C 5 2, H 39, H 8, H 11, H 15], N 6 [L 0 7 3, H 13, H 9, H 10, H 8, H 15, H 9, H 12, H 8, H 9, H 9, C 5 2, H 8, H 17, H 12, H 12], C 4 2, N 7 [L 5 4 1, L 5 7 1, H 8, L 4 4 1, H 18, H 10, H 8, L 3 16 1, L 5 4 1, H 10, H 8, L 4 4 1, L 4 6 1, H 10, H 8, L 4 6 1], N 7 [L 5 4 1, H 8, H 11, L 4 4 1, H 10, H 8, H 11, H 10, L 5 4 1, H 8, H 11, L 4 4 1, L 4 6 1, H 8, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 3), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 2), (2, 1, 1), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, L 4 6 1], N 8 [L 5 5 1, L 5 8 1, H 9, L 4 5 1, H 11, H 12, H 9, H 11, L 5 5 1, H 11, H 9, L 4 5 1, L 4 7 1, H 12, H 9, L 4 7 1], L 5 1 1, L 3 3 1, N 6 [L 1 8 2, H 13, H 7, L 4 3 1, R 0 9 1, H 8, H 10, R 1 9 2, H 10, H 9, H 7, L 4 3 1, L 16 5 1, H 8, L 2 5 1, L 15 5 1], N 6 [L 7 3 1, H 7, H 10, L 4 3 1, H 8, H 20, H 9, R 15 18 1, L 7 3 1, H 7, H 10, L 4 3 1, H 8, H 18, L 2 5 1, L 13 5 1], L 4 3 1]
private theorem ok_123 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 1 0 3)⟩ 3 false c_123 = true := by decide

private def c_124 : BB4Cert := N 6 [R 0 9 0, N 12 [L 0 13 3, L 9 4 2, L 7 8 1, L 12 1 1, C 7 7, H 14, L 7 8 1, C 6 16, L 7 7 1, H 14, L 7 8 1, L 12 1 1, C 5 8, H 14, L 10 3 1, C 6 18], N 7 [H 9, H 16, C 8 4, R 0 9 0, R 0 8 0, H 11, C 5 4, H 8, H 9, L 7 7 1, L 8 4 1, R 0 11 0, R 0 8 0, R 1 7 1, C 2 6, H 8], R 0 8 0, R 0 7 0, N 10 [R 13 12 0, L 17 4 2, H 11, H 14, R 5 6 0, H 12, R 6 8 0, R 0 13 0, H 16, H 14, H 11, H 16, R 5 6 0, H 12, G ⟨4, [0, 1, 3, 6, 7, 8, 9, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 3), (0, 0, 7), (0, 0, 15), (0, 1, 2), (0, 1, 3), (0, 3, 6), (0, 3, 7), (0, 3, 14), (0, 3, 15), (0, 6, 3), (0, 6, 7), (0, 6, 15), (0, 7, 6), (0, 7, 7), (0, 7, 14), (0, 7, 15), (0, 8, 3), (0, 8, 7), (0, 8, 15), (0, 9, 2), (0, 9, 3), (0, 12, 3), (0, 12, 7), (0, 12, 15), (0, 14, 3), (0, 14, 7), (0, 14, 15), (0, 15, 6), (0, 15, 7), (0, 15, 14), (0, 15, 15), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 7), (1, 0, 15), (1, 1, 0), (1, 3, 1), (1, 6, 0), (1, 7, 3), (1, 7, 7), (1, 7, 15), (1, 8, 0), (1, 8, 1), (1, 8, 3), (1, 8, 7), (1, 8, 15), (1, 12, 0), (1, 12, 1), (1, 12, 3), (1, 12, 7), (1, 12, 15), (1, 14, 1), (1, 14, 3), (1, 14, 7), (1, 14, 15), (1, 15, 3), (1, 15, 7), (1, 15, 15), (2, 1, 0), (2, 1, 2), (2, 1, 6), (2, 1, 14), (2, 3, 0), (2, 7, 2), (2, 7, 6), (2, 7, 14), (2, 9, 0), (2, 9, 2), (2, 9, 6), (2, 9, 14), (2, 13, 0), (2, 13, 2), (2, 13, 6), (2, 13, 14), (2, 15, 2), (2, 15, 6), (2, 15, 14), (3, 0, 4), (3, 0, 5), (3, 0, 12), (3, 1, 13), (3, 3, 4), (3, 3, 12), (3, 3, 13), (3, 6, 4), (3, 6, 12), (3, 7, 4), (3, 7, 12), (3, 7, 13), (3, 8, 4), (3, 8, 5), (3, 8, 12), (3, 9, 13), (3, 12, 4), (3, 12, 5), (3, 12, 12), (3, 14, 4), (3, 14, 12), (3, 15, 4), (3, 15, 12), (3, 15, 13)]⟩, R 0 13 0], R 5 3 0, N 7 [R 0 8 0, R 1 7 1, C 2 6, R 0 10 0, R 0 8 0, H 13, R 5 4 0, R 7 1 0, R 5 3 0, H 9, R 0 14 0, R 3 7 1, R 0 8 0, R 1 7 1, R 0 17 0, R 7 1 0], C 3 4, N 10 [H 12, L 8 3 1, L 7 7 1, L 4 7 3, H 12, H 20, R 11 7 0, R 3 24 2, H 12, L 8 3 1, L 7 7 1, L 3 9 2, L 6 9 1, L 6 5 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 1, 3), (0, 3, 0), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 1, 1), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, L 21 11 1], N 7 [H 9, H 16, L 8 4 1, C 4 4, H 9, H 11, R 5 5 0, R 0 9 0, H 9, L 7 7 1, L 8 4 1, C 3 6, R 0 10 0, C 6 2, R 2 7 2, R 0 9 0], R 0 10 0, R 0 7 0, R 1 6 1, R 2 5 2, N 7 [R 0 10 0, C 6 2, H 8, R 0 9 0, R 0 8 0, H 13, R 5 4 0, R 7 1 0, R 3 5 1, R 0 10 0, H 8, R 0 11 0, R 0 8 0, R 1 7 1, R 2 6 2, R 7 1 0]]
private theorem ok_124 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 1 1 0)⟩ 3 false c_124 = true := by decide

private def c_125 : BB4Cert := C 1 8
private theorem ok_125 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 0), none, some (tr4 1 1 1)⟩ 3 false c_125 = true := by decide

private def c_126 : BB4Cert := N 7 [H 9, H 12, H 12, C 1 8, R 0 8 0, H 11, R 7 3 0, H 8, H 9, L 8 3 1, H 12, C 7 2, R 0 8 0, R 1 7 1, C 2 6, H 8]
private theorem ok_126 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 1), none, some (tr4 1 1 1)⟩ 3 false c_126 = true := by decide

private def c_127 : BB4Cert := N 11 [H 13, H 16, C 8 4, C 1 12, H 23, H 15, R 9 3 1, H 12, H 13, L 7 7 1, L 8 4 1, C 11 2, C 6 14, C 6 12, C 2 10, H 12]
private theorem ok_127 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 2), none, some (tr4 1 1 1)⟩ 3 false c_127 = true := by decide

private def c_128 : BB4Cert := R 1 7 1
private theorem ok_128 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 0 3), none, some (tr4 1 1 1)⟩ 3 false c_128 = true := by decide

private def c_129 : BB4Cert := R 0 7 0
private theorem ok_129 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 0), none, some (tr4 1 1 1)⟩ 3 false c_129 = true := by decide

private def c_130 : BB4Cert := N 10 [F ⟨[(0, 1), (2, 3), (2, 2), (4, 2), (2, 5), (4, 2)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (2, 3), (6, 6), (4, 5), (6, 6)], [(0, 0, 0), (0, 1, 3), (0, 1, 8), (0, 4, 3), (0, 4, 8), (1, 1, 0), (1, 1, 2), (1, 1, 7), (1, 4, 0), (1, 4, 2), (1, 4, 7), (2, 3, 0), (2, 3, 1), (2, 3, 4), (2, 3, 5), (2, 5, 0), (2, 5, 1), (2, 5, 4), (2, 5, 5), (3, 0, 5), (3, 3, 4), (3, 5, 4)]⟩, H 11, H 23, H 18, H 12, R 5 6 0, H 13, R 1 12 1, G ⟨4, [0, 1, 3, 5, 6, 10, 13], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 1, 3), (0, 1, 11), (0, 6, 3), (0, 6, 11), (0, 10, 3), (0, 10, 11), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 6, 0), (1, 6, 2), (1, 6, 10), (1, 10, 0), (1, 10, 2), (1, 10, 10), (2, 3, 0), (2, 3, 1), (2, 3, 5), (2, 5, 0), (2, 5, 1), (2, 5, 5), (2, 13, 0), (2, 13, 1), (2, 13, 5), (3, 0, 5), (3, 3, 4), (3, 5, 4), (3, 13, 4)]⟩, H 11, H 12, H 12, H 12, R 5 6 0, H 16, R 1 12 1]
private theorem ok_130 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 1), none, some (tr4 1 1 1)⟩ 3 false c_130 = true := by decide

private def c_131 : BB4Cert := N 9 [R 1 11 1, H 16, C 6 4, R 1 10 1, R 0 10 0, H 13, R 7 3 1, H 10, R 3 7 1, R 16 7 0, R 6 5 0, C 9 2, R 0 10 0, R 1 9 1, R 2 8 2, H 10]
private theorem ok_131 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 2), none, some (tr4 1 1 1)⟩ 3 false c_131 = true := by decide

private def c_132 : BB4Cert := N 7 [R 0 8 0, R 1 7 1, C 2 6, R 1 9 1, R 0 8 0, R 5 7 0, H 10, R 7 1 0, H 9, R 5 3 0, R 1 13 1, H 10, R 0 8 0, R 1 7 1, R 1 16 1, R 7 1 0]
private theorem ok_132 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 0 1 3), none, some (tr4 1 1 1)⟩ 3 false c_132 = true := by decide

private def c_133 : BB4Cert := C 3 4
private theorem ok_133 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_133 = true := by decide

private def c_134 : BB4Cert := N 7 [H 9, H 12, L 7 7 1, C 4 4, H 9, H 12, C 5 4, R 1 8 1, H 9, L 8 3 1, L 7 7 1, C 7 2, R 1 9 1, R 1 8 1, C 6 2, R 1 8 1]
private theorem ok_134 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 1), none, some (tr4 1 1 1)⟩ 3 false c_134 = true := by decide

private def c_135 : BB4Cert := N 11 [H 13, H 16, L 8 4 1, L 4 8 3, H 13, H 18, H 15, H 25, H 13, L 7 7 1, L 8 4 1, C 11 2, L 6 10 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, L 6 6 1, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 6)], [(0, 1), (2, 3), (4, 5), (4, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (11, 12), (4, 4), (13, 10), (4, 4)], [(0, 0, 0), (0, 0, 9), (0, 0, 13), (0, 1, 3), (0, 6, 3), (1, 1, 0), (1, 1, 2), (1, 1, 8), (1, 1, 12), (1, 4, 3), (1, 4, 8), (1, 4, 12), (1, 6, 0), (1, 6, 2), (1, 6, 3), (1, 6, 8), (1, 6, 12), (2, 0, 6), (2, 0, 7), (2, 0, 10), (2, 0, 11), (2, 1, 3), (2, 1, 12), (2, 3, 0), (2, 3, 1), (2, 3, 10), (2, 4, 8), (2, 4, 12), (2, 5, 6), (2, 5, 10), (2, 6, 3), (2, 6, 8), (2, 6, 12), (2, 7, 0), (2, 7, 1), (2, 7, 6), (2, 7, 10), (3, 0, 5), (3, 3, 6), (3, 3, 10), (3, 5, 1), (3, 5, 5), (3, 5, 6), (3, 5, 10), (3, 7, 1), (3, 7, 5), (3, 7, 6), (3, 7, 10)]⟩]
private theorem ok_135 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 2), none, some (tr4 1 1 1)⟩ 3 false c_135 = true := by decide

private def c_136 : BB4Cert := N 8 [C 1 10, H 14, H 13, R 1 9 1, R 0 9 0, H 12, R 8 3 0, H 9, C 3 6, L 9 5 1, H 13, C 7 2, R 0 9 0, R 1 8 1, R 2 7 2, H 9]
private theorem ok_136 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 1)⟩ 3 false c_136 = true := by decide

private def c_137 : BB4Cert := R 0 7 0
private theorem ok_137 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 0), none, some (tr4 1 1 1)⟩ 3 false c_137 = true := by decide

private def c_138 : BB4Cert := R 1 6 1
private theorem ok_138 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 1), none, some (tr4 1 1 1)⟩ 3 false c_138 = true := by decide

private def c_139 : BB4Cert := R 2 5 2
private theorem ok_139 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 2), none, some (tr4 1 1 1)⟩ 3 false c_139 = true := by decide

private def c_140 : BB4Cert := N 7 [R 1 9 1, H 8, C 6 2, R 1 8 1, R 0 8 0, R 5 7 0, H 10, R 7 1 0, R 3 5 1, H 8, R 1 9 1, H 9, R 0 8 0, R 1 7 1, R 2 6 2, R 7 1 0]
private theorem ok_140 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 1)⟩ 3 false c_140 = true := by decide

private def c_141 : BB4Cert := N 6 [c_125, c_126, c_127, c_128, c_129, c_130, c_131, c_132, c_133, c_134, c_135, c_136, c_137, c_138, c_139, c_140]
private theorem ok_141 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 1 1 1)⟩ 3 false c_141 = true := by
  unfold c_141
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_125 (verifyBB4Children_cons ok_126 (verifyBB4Children_cons ok_127 (verifyBB4Children_cons ok_128 (verifyBB4Children_cons ok_129 (verifyBB4Children_cons ok_130 (verifyBB4Children_cons ok_131 (verifyBB4Children_cons ok_132 (verifyBB4Children_cons ok_133 (verifyBB4Children_cons ok_134 (verifyBB4Children_cons ok_135 (verifyBB4Children_cons ok_136 (verifyBB4Children_cons ok_137 (verifyBB4Children_cons ok_138 (verifyBB4Children_cons ok_139 (verifyBB4Children_cons ok_140 (verifyBB4Children_nil)))))))))))))))))

private def c_142 : BB4Cert := L 0 8 3
private theorem ok_142 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 0), some (tr4 1 1 2)⟩ 3 false c_142 = true := by decide

private def c_143 : BB4Cert := L 5 4 1
private theorem ok_143 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 1), some (tr4 1 1 2)⟩ 3 false c_143 = true := by decide

private def c_144 : BB4Cert := N 10 [L 6 5 1, L 5 8 1, H 11, L 4 7 2, H 13, H 15, H 17, L 5 7 1, L 6 5 1, H 13, H 11, H 12, H 13, L 2 13 1, L 2 9 1, H 12]
private theorem ok_144 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 2), some (tr4 1 1 2)⟩ 3 false c_144 = true := by decide

private def c_145 : BB4Cert := L 7 1 1
private theorem ok_145 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 0 3), some (tr4 1 1 2)⟩ 3 false c_145 = true := by decide

private def c_146 : BB4Cert := N 9 [H 14, L 5 7 1, H 10, C 4 6, R 0 12 1, R 10 6 0, H 10, R 0 17 1, C 6 4, H 12, H 10, H 11, C 2 10, G ⟨4, [0, 1, 3, 7, 15], [0, 1, 2, 3, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 0, 14), (0, 0, 15), (0, 1, 3), (0, 1, 15), (0, 3, 7), (0, 3, 15), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 15, 3), (0, 15, 7), (0, 15, 15), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 1, 15), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 3, 15), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (1, 7, 15), (1, 15, 0), (1, 15, 1), (1, 15, 3), (1, 15, 7), (1, 15, 15), (2, 1, 2), (2, 1, 6), (2, 1, 14), (2, 3, 0), (2, 3, 6), (2, 3, 14), (2, 7, 2), (2, 7, 6), (2, 7, 14), (2, 15, 0), (2, 15, 2), (2, 15, 6), (2, 15, 14), (3, 0, 5), (3, 0, 12), (3, 0, 13), (3, 1, 13), (3, 3, 5), (3, 3, 13), (3, 7, 5), (3, 7, 13), (3, 15, 5), (3, 15, 13)]⟩, H 10, H 23]
private theorem ok_146 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 0), some (tr4 1 1 2)⟩ 3 false c_146 = true := by decide

private def c_147 : BB4Cert := N 9 [C 5 8, H 10, H 13, C 4 6, R 0 18 1, H 10, H 13, R 11 7 2, C 6 4, H 10, H 13, C 9 2, C 2 10, H 10, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 3), (0, 1, 3), (0, 3, 3), (1, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, R 23 7 0]
private theorem ok_147 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 1), some (tr4 1 1 2)⟩ 3 false c_147 = true := by decide

private def c_148 : BB4Cert := N 10 [L 6 5 1, L 5 8 1, H 11, L 4 7 2, R 0 21 1, R 11 8 0, H 11, H 12, L 6 5 1, H 13, H 11, H 12, L 2 11 1, G ⟨4, [0, 1, 3, 7, 15], [0, 1, 2, 3, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 7), (0, 0, 14), (0, 0, 15), (0, 1, 3), (0, 1, 15), (0, 3, 7), (0, 3, 15), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 15, 3), (0, 15, 7), (0, 15, 15), (1, 1, 0), (1, 1, 7), (1, 1, 15), (1, 3, 3), (1, 3, 7), (1, 3, 15), (1, 7, 1), (1, 7, 3), (1, 7, 7), (1, 7, 15), (1, 15, 0), (1, 15, 1), (1, 15, 3), (1, 15, 7), (1, 15, 15), (2, 0, 6), (2, 0, 14), (2, 1, 2), (2, 1, 6), (2, 1, 14), (2, 3, 0), (2, 3, 6), (2, 3, 14), (2, 7, 2), (2, 7, 6), (2, 7, 14), (2, 15, 0), (2, 15, 2), (2, 15, 6), (2, 15, 14), (3, 0, 5), (3, 0, 12), (3, 0, 13), (3, 1, 13), (3, 3, 5), (3, 3, 13), (3, 7, 5), (3, 7, 13), (3, 15, 5), (3, 15, 13)]⟩, H 11, H 12]
private theorem ok_148 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 2), some (tr4 1 1 2)⟩ 3 false c_148 = true := by decide

private def c_149 : BB4Cert := N 10 [C 12 1, H 11, H 14, C 11 5, R 0 11 1, R 12 5 2, H 13, R 11 1 0, C 11 5, H 11, H 14, C 9 2, C 2 39, H 24, C 2 9, R 11 1 0]
private theorem ok_149 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 0 1 3), some (tr4 1 1 2)⟩ 3 false c_149 = true := by decide

private def c_150 : BB4Cert := N 9 [L 6 4 1, L 5 7 1, H 10, L 4 6 2, G ⟨5, [0, 1, 2, 3, 5, 10, 11, 21], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 20, 21, 26, 27], [(0, 0, 0), (0, 0, 7), (0, 0, 10), (0, 0, 11), (0, 0, 26), (0, 0, 27), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 2, 7), (0, 2, 10), (0, 2, 11), (0, 2, 26), (0, 2, 27), (0, 5, 3), (0, 10, 0), (0, 10, 1), (0, 10, 2), (0, 10, 3), (0, 10, 6), (0, 10, 7), (0, 10, 10), (0, 10, 11), (0, 10, 26), (0, 10, 27), (0, 21, 3), (1, 1, 0), (1, 1, 5), (1, 1, 13), (1, 1, 21), (1, 5, 1), (1, 5, 3), (1, 5, 5), (1, 5, 13), (1, 5, 21), (1, 21, 0), (1, 21, 1), (1, 21, 3), (1, 21, 5), (1, 21, 13), (1, 21, 21), (2, 1, 2), (2, 3, 0), (2, 5, 2), (2, 11, 0), (2, 21, 2), (3, 0, 5), (3, 0, 12), (3, 0, 20), (3, 1, 4), (3, 1, 12), (3, 1, 20), (3, 2, 5), (3, 5, 0), (3, 5, 4), (3, 5, 12), (3, 5, 20), (3, 10, 5), (3, 21, 0), (3, 21, 4), (3, 21, 12), (3, 21, 20)]⟩, H 11, H 13, H 14, L 6 4 1, H 12, H 10, H 11, L 2 18 1, H 11, L 2 8 1, L 3 8 1]
private theorem ok_150 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 0), some (tr4 1 1 2)⟩ 3 false c_150 = true := by decide

private def c_151 : BB4Cert := N 9 [L 6 4 1, H 10, H 13, L 4 6 2, H 11, H 12, H 12, R 14 3 0, L 6 4 1, H 10, H 13, C 9 2, H 11, H 12, L 2 8 1, H 11]
private theorem ok_151 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 1), some (tr4 1 1 2)⟩ 3 false c_151 = true := by decide

private def c_152 : BB4Cert := N 10 [L 6 5 1, L 5 8 1, H 11, L 4 7 2, H 13, H 13, H 11, H 15, L 6 5 1, H 13, H 11, H 12, L 2 11 1, H 13, H 11, L 2 13 1]
private theorem ok_152 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 2), some (tr4 1 1 2)⟩ 3 false c_152 = true := by decide

private def c_153 : BB4Cert := L 7 1 1
private theorem ok_153 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 1 1 2)⟩ 3 false c_153 = true := by decide

private def c_154 : BB4Cert := N 9 [L 3 7 1, L 5 8 1, H 10, L 2 9 1, G ⟨4, [0, 1, 3, 6, 7, 11, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 7), (0, 0, 15), (0, 1, 3), (0, 1, 6), (0, 1, 14), (0, 1, 15), (0, 3, 7), (0, 3, 15), (0, 6, 1), (0, 6, 3), (0, 6, 7), (0, 6, 15), (0, 7, 0), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (0, 7, 14), (0, 7, 15), (0, 11, 7), (0, 11, 15), (0, 13, 3), (0, 13, 15), (0, 14, 0), (0, 14, 1), (0, 14, 3), (0, 14, 7), (0, 14, 15), (0, 15, 0), (0, 15, 2), (0, 15, 3), (0, 15, 6), (0, 15, 7), (0, 15, 14), (0, 15, 15), (1, 1, 0), (1, 3, 3), (1, 3, 7), (1, 3, 15), (1, 13, 0), (1, 15, 0), (1, 15, 1), (1, 15, 3), (1, 15, 7), (1, 15, 15), (2, 1, 2), (2, 1, 6), (2, 1, 14), (2, 3, 0), (2, 3, 6), (2, 3, 14), (2, 7, 2), (2, 7, 6), (2, 7, 14), (2, 11, 0), (2, 11, 6), (2, 11, 14), (2, 13, 2), (2, 13, 6), (2, 13, 14), (2, 15, 0), (2, 15, 2), (2, 15, 6), (2, 15, 14), (3, 0, 5), (3, 0, 12), (3, 0, 13), (3, 1, 13), (3, 3, 0), (3, 3, 4), (3, 3, 5), (3, 3, 12), (3, 3, 13), (3, 6, 5), (3, 6, 13), (3, 7, 0), (3, 7, 4), (3, 7, 5), (3, 7, 12), (3, 7, 13), (3, 11, 0), (3, 11, 4), (3, 11, 5), (3, 11, 12), (3, 11, 13), (3, 13, 13), (3, 14, 5), (3, 14, 13), (3, 15, 0), (3, 15, 4), (3, 15, 5), (3, 15, 12), (3, 15, 13)]⟩, R 10 6 0, H 10, H 31, L 3 7 1, H 13, H 10, H 11, L 2 13 1, G ⟨4, [0, 1, 3, 7, 15], [0, 1, 2, 3, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 7), (0, 0, 15), (0, 1, 3), (0, 1, 6), (0, 1, 14), (0, 1, 15), (0, 3, 7), (0, 3, 15), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 15, 3), (0, 15, 7), (0, 15, 15), (1, 1, 0), (1, 3, 3), (1, 3, 7), (1, 3, 15), (1, 7, 1), (1, 7, 3), (1, 7, 7), (1, 7, 15), (1, 15, 0), (1, 15, 1), (1, 15, 3), (1, 15, 7), (1, 15, 15), (2, 1, 2), (2, 1, 6), (2, 1, 14), (2, 3, 0), (2, 3, 6), (2, 3, 14), (2, 7, 2), (2, 7, 6), (2, 7, 14), (2, 15, 0), (2, 15, 2), (2, 15, 6), (2, 15, 14), (3, 0, 5), (3, 0, 12), (3, 0, 13), (3, 1, 13), (3, 3, 5), (3, 3, 13), (3, 7, 5), (3, 7, 13), (3, 15, 5), (3, 15, 13)]⟩, H 10, H 26]
private theorem ok_154 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 0), some (tr4 1 1 2)⟩ 3 false c_154 = true := by decide

private def c_155 : BB4Cert := N 9 [L 3 7 1, H 10, H 14, L 2 9 1, G ⟨4, [0, 1, 3, 6, 7, 11, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 7), (0, 0, 15), (0, 1, 3), (0, 1, 15), (0, 3, 7), (0, 3, 15), (0, 6, 1), (0, 6, 3), (0, 6, 7), (0, 6, 15), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 11, 7), (0, 11, 15), (0, 13, 3), (0, 13, 15), (0, 14, 0), (0, 14, 1), (0, 14, 3), (0, 14, 7), (0, 14, 15), (0, 15, 3), (0, 15, 7), (0, 15, 15), (1, 1, 0), (1, 1, 6), (1, 1, 14), (1, 7, 0), (1, 7, 2), (1, 7, 6), (1, 7, 14), (1, 13, 0), (1, 15, 0), (1, 15, 2), (1, 15, 6), (1, 15, 14), (2, 1, 2), (2, 1, 6), (2, 1, 14), (2, 3, 0), (2, 3, 3), (2, 3, 6), (2, 3, 7), (2, 3, 14), (2, 3, 15), (2, 7, 2), (2, 7, 6), (2, 7, 14), (2, 11, 0), (2, 11, 6), (2, 11, 14), (2, 13, 2), (2, 13, 6), (2, 13, 14), (2, 15, 0), (2, 15, 1), (2, 15, 2), (2, 15, 3), (2, 15, 6), (2, 15, 7), (2, 15, 14), (2, 15, 15), (3, 0, 5), (3, 0, 12), (3, 0, 13), (3, 1, 13), (3, 3, 0), (3, 3, 4), (3, 3, 5), (3, 3, 12), (3, 3, 13), (3, 6, 5), (3, 6, 13), (3, 7, 0), (3, 7, 4), (3, 7, 5), (3, 7, 12), (3, 7, 13), (3, 11, 0), (3, 11, 4), (3, 11, 5), (3, 11, 12), (3, 11, 13), (3, 13, 13), (3, 14, 5), (3, 14, 13), (3, 15, 0), (3, 15, 4), (3, 15, 5), (3, 15, 12), (3, 15, 13)]⟩, H 10, H 13, R 1 16 2, L 3 7 1, H 10, H 14, C 9 2, L 2 13 1, H 10, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 3), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 2), (2, 1, 0), (2, 1, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 1, 1), (3, 3, 1)]⟩, G ⟨4, [0, 1, 3, 7, 15], [0, 1, 2, 3, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 7), (0, 0, 15), (0, 1, 3), (0, 1, 15), (0, 3, 7), (0, 3, 15), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 15, 3), (0, 15, 7), (0, 15, 15), (1, 1, 0), (1, 1, 6), (1, 1, 14), (1, 15, 0), (2, 1, 2), (2, 1, 6), (2, 1, 14), (2, 3, 0), (2, 3, 3), (2, 3, 6), (2, 3, 7), (2, 3, 14), (2, 3, 15), (2, 7, 2), (2, 7, 6), (2, 7, 14), (2, 15, 0), (2, 15, 1), (2, 15, 2), (2, 15, 3), (2, 15, 6), (2, 15, 7), (2, 15, 14), (2, 15, 15), (3, 0, 5), (3, 0, 12), (3, 0, 13), (3, 1, 13), (3, 3, 5), (3, 3, 13), (3, 7, 1), (3, 7, 3), (3, 7, 5), (3, 7, 7), (3, 7, 13), (3, 7, 15), (3, 15, 0), (3, 15, 1), (3, 15, 3), (3, 15, 5), (3, 15, 7), (3, 15, 13), (3, 15, 15)]⟩]
private theorem ok_155 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 1), some (tr4 1 1 2)⟩ 3 false c_155 = true := by decide

private def c_156 : BB4Cert := L 5 3 1
private theorem ok_156 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 2), some (tr4 1 1 2)⟩ 3 false c_156 = true := by decide

private def c_157 : BB4Cert := N 10 [C 2 11, H 11, H 16, L 2 13 1, R 0 11 1, H 38, H 13, R 11 1 0, L 2 11 1, H 11, H 16, C 9 2, L 17 17 1, H 30, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 3), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 2), (2, 1, 0), (2, 1, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 11 1 0]
private theorem ok_157 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, some (tr4 1 1 3), some (tr4 1 1 2)⟩ 3 false c_157 = true := by decide

private def c_158 : BB4Cert := N 7 [c_142, c_143, c_144, c_145, c_146, c_147, c_148, c_149, c_150, c_151, c_152, c_153, c_154, c_155, c_156, c_157]
private theorem ok_158 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 1 1 2)⟩ 3 false c_158 = true := by
  unfold c_158
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_142 (verifyBB4Children_cons ok_143 (verifyBB4Children_cons ok_144 (verifyBB4Children_cons ok_145 (verifyBB4Children_cons ok_146 (verifyBB4Children_cons ok_147 (verifyBB4Children_cons ok_148 (verifyBB4Children_cons ok_149 (verifyBB4Children_cons ok_150 (verifyBB4Children_cons ok_151 (verifyBB4Children_cons ok_152 (verifyBB4Children_cons ok_153 (verifyBB4Children_cons ok_154 (verifyBB4Children_cons ok_155 (verifyBB4Children_cons ok_156 (verifyBB4Children_cons ok_157 (verifyBB4Children_nil)))))))))))))))))

private def c_159 : BB4Cert := N 5 [L 0 8 3, N 6 [L 0 7 3, L 7 4 2, H 10, L 7 4 1, R 0 9 0, H 8, H 10, L 7 4 1, L 9 4 1, H 8, H 10, L 7 4 1, R 0 9 0, H 8, L 7 4 1, C 5 2], N 6 [L 0 7 3, H 13, H 9, H 10, H 8, H 20, H 9, H 10, H 8, H 9, H 9, H 10, H 8, R 1 8 1, H 12, C 5 2], C 4 2, R 0 8 0, N 6 [R 0 7 0, C 1 6, H 11, H 13, R 0 7 0, H 12, R 6 3 0, H 13, C 3 6, H 8, H 11, C 5 2, R 0 7 0, R 1 6 1, H 11, H 13], N 6 [R 0 7 0, C 1 6, H 12, H 10, R 0 7 0, H 13, H 9, H 10, H 8, H 9, H 12, C 5 2, R 0 7 0, R 1 6 1, H 12, H 10], R 7 1 0, N 9 [L 6 4 1, L 6 7 1, H 10, L 4 6 2, G ⟨5, [0, 1, 2, 3, 5, 10, 11, 21], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 20, 21, 26, 27], [(0, 0, 0), (0, 0, 7), (0, 0, 10), (0, 0, 11), (0, 0, 26), (0, 0, 27), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 2, 7), (0, 2, 10), (0, 2, 11), (0, 2, 26), (0, 2, 27), (0, 5, 3), (0, 10, 0), (0, 10, 1), (0, 10, 2), (0, 10, 3), (0, 10, 6), (0, 10, 7), (0, 10, 10), (0, 10, 11), (0, 10, 26), (0, 10, 27), (0, 21, 3), (1, 1, 0), (1, 1, 5), (1, 1, 13), (1, 1, 21), (1, 5, 1), (1, 5, 3), (1, 5, 5), (1, 5, 13), (1, 5, 21), (1, 21, 0), (1, 21, 1), (1, 21, 3), (1, 21, 5), (1, 21, 13), (1, 21, 21), (2, 3, 0), (2, 11, 0), (3, 0, 5), (3, 0, 12), (3, 0, 20), (3, 1, 2), (3, 1, 4), (3, 1, 12), (3, 1, 20), (3, 2, 5), (3, 5, 0), (3, 5, 2), (3, 5, 4), (3, 5, 12), (3, 5, 20), (3, 10, 5), (3, 21, 0), (3, 21, 2), (3, 21, 4), (3, 21, 12), (3, 21, 20)]⟩, H 11, H 13, L 3 18 3, L 6 4 1, H 12, H 10, L 3 10 1, L 3 18 2, H 11, L 2 8 1, L 3 8 1], N 6 [H 9, H 12, H 10, H 9, H 10, H 14, H 7, R 8 3 0, H 12, H 8, H 10, H 9, C 3 4, R 1 8 1, H 7, R 8 3 0], N 6 [L 3 7 1, H 13, H 9, H 10, H 11, H 7, H 11, R 8 3 0, H 8, H 9, H 9, H 10, C 3 4, H 7, R 2 7 2, R 8 3 0], R 7 3 0, R 0 9 0, N 6 [R 1 9 1, H 14, H 7, R 1 8 1, R 0 7 0, H 12, R 6 3 0, R 1 7 1, C 3 4, H 10, H 7, R 1 9 1, R 0 7 0, R 1 6 1, R 2 5 2, R 1 7 1], N 6 [C 2 8, H 7, H 11, R 2 7 2, R 0 7 0, H 16, H 9, R 2 16 2, C 3 4, H 7, H 11, R 2 8 2, R 0 7 0, R 1 6 1, R 2 5 2, R 2 6 2], R 7 1 0]
private theorem ok_159 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, some (tr4 1 1 3)⟩ 3 false c_159 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_18, c_51, c_52, c_53, c_54, c_71, c_104, c_121, c_122, c_123, c_124, c_141, c_158, c_159]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, none⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_51 (verifyBB4Children_cons ok_52 (verifyBB4Children_cons ok_53 (verifyBB4Children_cons ok_54 (verifyBB4Children_cons ok_71 (verifyBB4Children_cons ok_104 (verifyBB4Children_cons ok_121 (verifyBB4Children_cons ok_122 (verifyBB4Children_cons ok_123 (verifyBB4Children_cons ok_124 (verifyBB4Children_cons ok_141 (verifyBB4Children_cons ok_158 (verifyBB4Children_cons ok_159 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_11_8_3
