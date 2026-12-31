import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_8_8_4

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 10 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := C 1 5
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := N 6 [C 0 9, C 0 8, L 19 1 1, N 7 [C 0 8, H 10, H 9, H 8, C 0 8, H 10, H 9, H 8, H 20, H 10, H 9, H 8, H 13, C 1 7, C 6 2, H 8], R 0 7 1, R 0 10 1, R 6 1 0, N 7 [L 0 14 2, C 1 7, C 6 2, H 9, R 0 8 1, H 10, R 6 2 0, R 7 1 0, R 0 10 1, L 1 7 1, H 9, H 9, R 0 20 1, R 1 7 2, R 6 2 0, R 7 1 0], R 9 13 0, L 9 2 1, C 2 5, N 7 [L 0 8 2, H 10, H 9, H 8, H 10, C 0 9, R 0 11 1, H 9, C 3 5, H 10, H 9, H 8, H 24, R 0 9 1, H 11, H 9], R 3 11 1, L 1 10 1, R 6 1 0, N 7 [L 22 3 1, R 0 9 1, R 12 15 1, H 8, R 0 8 1, H 10, R 6 2 0, R 7 1 0, R 10 30 1, C 4 4, L 2 10 2, H 8, L 11 5 1, R 3 11 1, R 6 2 0, R 7 1 0]]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := C 0 9
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 0 0 0), none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := C 0 8
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 0 0 1), none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := N 20 [L 0 21 2, L 20 2 1, L 20 1 1, L 19 2 1, L 0 21 2, C 8 16, C 7 16, C 19 2, L 8 13 4, L 20 2 1, L 20 1 1, L 19 2 1, L 17 6 1, L 1 20 1, H 25, L 6 15 2]
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 0 0 2), none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 7 [C 0 8, H 9, H 8, C 8 1, C 0 8, H 9, H 8, C 8 1, L 19 1 1, H 9, H 8, L 8 1 1, L 12 1 1, C 1 7, H 8, C 6 2]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 0 0 3), none⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := R 0 7 1
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 0 1 0), none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 8 [L 0 13 2, R 0 12 1, R 10 30 1, H 9, C 5 4, R 0 10 1, R 0 12 1, H 9, L 3 10 3, L 12 2 1, L 2 7 2, H 9, H 10, R 0 10 1, H 11, H 9]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 0 1 1), none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := N 7 [L 0 14 2, C 1 7, L 24 1 1, C 6 2, R 0 8 1, R 0 11 1, R 7 1 0, R 6 2 0, R 0 10 1, L 1 7 1, L 2 7 2, R 0 12 1, H 15, R 1 7 2, R 7 1 0, R 6 2 0]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 0 1 2), none⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := R 6 1 0
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 0 1 3), none⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := N 21 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 1 21 2, H 22, L 6 16 3, R 11 11 0, H 23, H 22, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 9 13 0, F ⟨[(0, 1), (2, 3), (3, 4), (3, 3), (5, 6), (3, 7), (8, 3), (9, 3), (3, 3), (3, 10), (11, 12), (3, 13), (14, 3), (9, 3), (3, 3)], [(0, 1), (2, 3), (4, 5), (6, 7), (7, 7), (8, 9), (7, 7), (7, 7), (10, 11), (7, 12), (7, 7), (13, 14), (15, 7), (4, 5), (7, 7), (7, 7)], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 8), (0, 0, 14), (0, 0, 15), (0, 2, 1), (0, 2, 2), (0, 2, 9), (0, 2, 13), (0, 4, 3), (0, 4, 6), (0, 4, 14), (0, 4, 15), (0, 5, 0), (0, 5, 8), (0, 8, 1), (0, 8, 9), (0, 9, 2), (0, 9, 13), (0, 10, 3), (0, 10, 6), (0, 10, 14), (0, 10, 15), (0, 11, 0), (0, 11, 8), (0, 14, 1), (0, 14, 9), (1, 1, 0), (1, 1, 3), (1, 1, 5), (1, 1, 8), (1, 1, 12), (1, 4, 1), (1, 4, 11), (1, 6, 3), (1, 6, 12), (1, 7, 0), (1, 7, 5), (1, 7, 8), (1, 10, 1), (1, 10, 11), (1, 12, 3), (1, 12, 12), (1, 13, 0), (1, 13, 5), (1, 13, 8), (2, 0, 3), (2, 0, 12), (2, 5, 3), (2, 5, 12), (2, 11, 3), (2, 11, 12), (3, 0, 4), (3, 1, 0), (3, 1, 10), (3, 2, 5), (3, 6, 0), (3, 6, 10), (3, 9, 5), (3, 12, 0), (3, 12, 10)]⟩, H 22, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 11 11 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 22, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 1 0 0), none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := N 11 [L 0 12 2, L 10 2 1, L 11 1 1, L 9 3 1, L 8 4 1, C 7 5, C 2 10, H 12, L 3 9 3, L 10 2 1, L 11 1 1, L 9 3 1, H 13, C 4 8, L 8 5 1, H 12]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 1 0 1), none⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := C 2 5
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 1 0 2), none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 7 [L 0 8 2, H 9, H 8, L 8 1 1, L 9 1 1, C 0 9, R 0 11 1, L 9 1 1, C 3 5, H 9, H 8, L 8 1 1, L 14 1 1, R 0 9 1, L 10 1 1, R 6 3 1]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 1 0 3), none⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := N 11 [L 0 12 3, H 13, H 12, L 32 16 2, C 3 9, H 13, H 12, R 3 21 0, R 3 11 1, H 13, H 12, L 10 3 1, R 3 9 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 12, R 6 12 1]
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 1 1 0), none⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := L 1 10 1
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 1 1 1), none⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := N 7 [H 9, R 0 9 1, H 27, H 8, R 0 8 1, R 0 11 1, R 7 1 0, R 6 2 0, H 9, C 4 4, L 2 10 2, H 8, H 12, H 11, R 7 1 0, R 6 2 0]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 1 1 2), none⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := R 6 1 0
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), some (tr4 1 1 3), none⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := N 6 [c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18]
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 3 false c_19 = true := by
  unfold c_19
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_nil)))))))))))))))))

private def c_20 : BB4Cert := R 0 6 1
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_20 = true := by decide

private def c_21 : BB4Cert := N 7 [C 0 15, L 1 7 2, R 0 19 2, N 8 [L 0 13 3, R 0 17 1, R 0 19 2, H 9, R 0 11 1, H 11, C 7 2, H 10, R 0 13 1, L 11 3 1, L 2 7 3, H 9, R 0 11 1, C 0 15, H 10, H 10], R 5 3 0, R 0 9 1, R 0 11 1, N 8 [R 0 9 1, C 1 11, H 10, H 9, R 0 9 1, R 6 3 1, H 10, H 9, R 0 11 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, C 7 2, H 9, R 4 9 0, R 1 8 2, H 10, H 9], R 3 5 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, N 8 [R 19 11 0, C 3 7, R 3 9 1, H 9, R 0 11 1, R 4 5 0, R 2 7 1, H 9, C 0 13, L 13 3 1, F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (5, 3), (4, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (0, 1), (7, 8), (4, 4), (5, 6)], [(0, 0, 0), (0, 0, 5), (0, 2, 1), (0, 2, 6), (0, 5, 1), (0, 5, 6), (1, 1, 0), (1, 1, 3), (1, 1, 5), (1, 1, 8), (1, 4, 0), (1, 4, 3), (1, 4, 5), (1, 4, 8), (2, 0, 3), (2, 0, 8), (2, 2, 2), (2, 2, 7), (2, 5, 2), (2, 5, 7), (3, 1, 5), (3, 4, 5)]⟩, H 9, R 0 11 1, R 4 5 0, R 4 7 0, H 9], R 5 3 0, R 0 9 1, R 0 11 1, N 8 [C 5 4, R 0 10 1, R 0 12 1, H 10, R 0 9 1, R 6 3 1, H 10, H 9, R 0 11 1, R 4 5 0, R 2 7 1, H 10, R 4 9 0, R 4 8 0, H 10, H 9]]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_21 = true := by decide

private def c_22 : BB4Cert := N 6 [R 0 7 1, R 0 12 1, C 9 14, N 7 [C 2 10, C 1 7, H 9, H 9, R 0 8 1, H 13, C 6 2, R 7 1 0, R 0 10 1, R 9 18 1, H 9, H 9, R 2 10 1, R 1 7 2, H 9, R 7 1 0], R 0 7 1, R 0 10 1, R 6 1 0, N 7 [R 0 8 1, H 10, C 6 2, H 11, R 0 8 1, H 10, R 6 2 0, R 7 1 0, R 0 10 1, H 10, H 9, H 11, R 2 10 1, R 1 7 2, R 6 2 0, R 7 1 0], R 0 9 1, C 2 9, R 2 11 2, N 7 [R 0 19 1, L 1 7 2, H 9, H 9, R 5 3 0, R 0 9 1, R 0 11 1, H 8, R 3 5 0, R 2 11 2, H 9, H 9, R 5 3 0, R 0 9 1, R 0 13 1, H 8], R 2 9 1, R 1 6 2, R 6 1 0, N 7 [R 5 3 0, R 0 9 1, R 0 11 1, H 8, R 0 8 1, H 10, R 6 2 0, R 7 1 0, R 0 12 1, R 4 4 0, R 2 6 1, H 8, R 2 10 1, R 2 9 1, R 6 2 0, R 7 1 0]]
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_22 = true := by decide

private def c_23 : BB4Cert := N 6 [R 0 7 1, N 8 [H 19, R 0 12 1, H 25, H 9, C 5 4, R 0 10 1, R 0 12 1, H 9, H 10, H 11, H 13, H 9, H 14, R 0 10 1, H 11, H 9], N 7 [H 12, C 1 7, H 23, H 23, R 0 8 1, R 0 11 1, R 7 1 0, C 6 2, R 0 10 1, H 13, H 13, H 25, H 12, R 1 7 2, R 7 1 0, R 0 12 1], N 9 [C 0 10, H 11, H 10, C 10 1, C 0 10, H 11, H 10, C 10 1, C 9 14, H 11, H 10, L 10 1 1, C 7 9, C 1 9, H 10, C 8 2], R 0 7 1, N 8 [H 15, R 0 16 1, R 0 22 2, H 15, R 5 4 0, R 0 10 1, R 0 12 1, H 9, R 3 6 0, H 13, H 15, R 4 6 0, R 5 4 0, R 0 10 1, H 11, H 9], N 7 [R 0 8 1, H 32, H 27, C 6 2, R 0 8 1, R 0 11 1, R 7 1 0, R 6 2 0, R 0 10 1, H 15, H 15, R 0 12 1, H 12, R 1 7 2, R 7 1 0, R 6 2 0], R 6 1 0, R 0 9 1, N 8 [H 19, C 3 7, R 3 9 1, H 9, H 10, R 4 5 0, R 2 7 1, H 9, H 10, H 11, H 13, H 9, H 10, R 4 5 0, H 11, H 9], N 7 [H 12, L 1 7 2, H 18, L 2 7 3, R 5 3 0, R 0 9 1, R 0 11 1, H 8, R 3 5 0, H 13, H 13, H 13, R 5 3 0, R 0 9 1, H 10, H 8], N 9 [L 46 1 1, H 11, H 10, L 10 1 1, L 13 1 1, H 14, H 15, L 13 1 1, R 3 11 1, H 11, H 10, L 10 1 1, R 10 11 0, R 1 12 2, H 19, R 11 3 0], N 11 [R 0 19 1, H 13, H 12, R 0 15 1, R 5 7 0, R 0 13 1, R 0 15 1, R 6 7 0, R 3 9 0, H 13, H 12, R 5 11 0, R 5 7 0, R 0 13 1, H 15, R 6 7 0], R 1 6 2, N 7 [R 5 3 0, R 0 9 1, R 0 11 1, H 8, R 0 8 1, R 0 11 1, R 7 1 0, R 6 2 0, H 9, R 4 4 0, R 2 6 1, H 8, H 12, H 11, R 7 1 0, R 6 2 0], R 6 1 0]
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := R 0 8 1
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_24 = true := by decide

private def c_25 : BB4Cert := L 1 5 1
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_25 = true := by decide

private def c_26 : BB4Cert := N 6 [L 0 9 2, R 0 10 1, R 8 24 1, N 7 [L 0 8 2, H 10, H 9, H 8, R 0 10 1, H 10, H 9, H 8, R 8 24 1, H 10, H 9, H 8, R 0 10 1, L 1 7 1, C 6 2, H 8], C 5 2, R 0 8 1, R 0 10 1, N 7 [L 0 14 2, C 1 7, H 9, H 8, R 0 8 1, R 6 3 0, H 9, H 8, R 0 10 1, L 1 7 1, C 6 2, H 8, R 2 20 1, R 1 7 2, H 9, H 8], L 3 6 3, L 9 2 1, L 2 5 2, N 7 [L 0 8 2, H 10, H 9, H 8, H 10, H 11, C 2 6, H 10, L 3 5 3, H 10, H 9, H 8, L 2 7 2, C 4 4, H 11, H 10], L 2 10 2, R 0 8 1, L 2 7 2, N 7 [C 2 7, R 0 9 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 10, R 0 8 1, R 6 3 0, H 9, H 8, L 2 7 2, C 4 4, L 2 10 2, H 10, L 11 5 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 9, H 8]]
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_26 = true := by decide

private def c_27 : BB4Cert := N 6 [L 0 9 2, R 0 10 1, R 8 24 1, N 7 [L 0 8 2, H 9, H 8, L 8 1 1, R 0 10 1, H 9, H 8, L 8 1 1, R 8 24 1, H 9, H 8, L 8 1 1, R 0 10 1, L 1 7 1, H 8, C 6 2], C 5 2, R 0 8 1, R 0 10 1, N 7 [L 0 14 2, C 1 7, H 8, R 8 1 0, R 0 8 1, H 9, H 8, R 8 1 0, R 0 10 1, L 1 7 1, H 8, C 6 2, C 13 2, R 1 7 2, H 8, R 8 1 0], L 3 6 3, N 11 [L 0 12 2, L 10 2 1, L 11 1 1, L 9 3 1, L 8 4 1, L 7 5 2, L 2 10 2, H 12, L 3 9 3, L 10 2 1, L 11 1 1, L 9 3 1, H 13, L 4 8 2, L 8 5 1, H 12], L 2 5 2, N 7 [L 0 8 2, H 9, H 8, L 8 1 1, L 9 1 1, L 10 1 1, C 2 6, L 10 1 1, L 3 5 3, H 9, H 8, L 8 1 1, C 7 2, C 4 4, L 10 1 1, R 8 3 0], N 8 [L 0 13 2, R 0 12 1, R 10 30 1, L 8 17 1, C 5 4, R 0 10 1, R 0 12 1, R 8 11 0, L 3 10 3, H 15, L 2 7 2, L 9 3 1, C 7 2, R 0 10 1, L 10 5 1, R 8 9 0], R 0 8 1, N 9 [L 0 10 2, H 11, H 10, H 11, L 10 3 1, L 11 3 1, C 2 8, H 13, L 3 7 3, H 11, H 10, L 10 3 2, C 8 2, C 4 6, L 10 3 1, H 13], N 7 [L 0 10 2, R 0 9 1, H 28, R 10 1 0, R 0 8 1, H 9, H 8, R 8 1 0, L 3 7 3, C 4 4, L 2 10 2, L 8 3 1, C 11 2, R 0 17 1, H 8, R 8 1 0]]
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := R 5 6 0
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_28 = true := by decide

private def c_29 : BB4Cert := R 1 5 2
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_29 = true := by decide

private def c_30 : BB4Cert := N 6 [C 5 2, R 0 8 1, R 0 10 1, N 7 [C 10 2, C 1 7, H 11, H 8, R 0 8 1, H 10, H 9, H 8, R 0 10 1, C 12 2, H 11, H 8, C 10 2, R 1 7 2, C 6 2, H 8], R 0 7 1, R 0 10 1, R 6 1 0, N 7 [C 10 2, R 1 7 2, C 6 2, H 9, R 0 8 1, H 10, R 6 2 0, R 7 1 0, R 0 10 1, C 12 2, H 9, H 9, C 10 2, R 1 7 2, R 6 2 0, R 7 1 0], C 7 2, R 4 3 0, R 2 5 1, N 7 [C 10 2, L 1 7 2, H 11, H 8, R 5 3 0, R 0 9 1, R 0 11 1, H 9, R 3 5 0, C 12 2, H 11, H 8, R 5 3 0, R 0 9 1, C 8 2, H 9], C 9 2, C 8 2, R 6 1 0, N 7 [R 5 3 0, R 0 9 1, C 8 2, H 8, R 0 8 1, H 10, R 6 2 0, R 7 1 0, C 8 2, R 4 4 0, C 8 2, H 8, C 10 2, C 9 2, R 6 2 0, R 7 1 0]]
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false c_30 = true := by decide

private def c_31 : BB4Cert := N 6 [C 5 2, R 0 8 1, R 0 10 1, N 7 [L 0 16 3, C 1 7, H 8, C 10 1, R 0 8 1, H 9, H 8, C 12 1, R 0 10 1, H 19, H 8, L 10 1 1, R 5 8 0, R 1 7 2, H 8, C 6 2], R 0 7 1, N 8 [R 0 12 1, R 0 12 1, R 0 14 1, H 9, R 5 4 0, R 0 10 1, R 0 12 1, H 9, H 10, H 11, H 13, H 9, R 5 4 0, R 0 10 1, H 11, H 9], N 7 [H 12, R 1 7 2, R 0 12 1, C 6 2, R 0 8 1, R 0 11 1, R 7 1 0, R 6 2 0, R 0 10 1, H 13, H 13, R 0 12 1, H 12, R 1 7 2, R 7 1 0, R 6 2 0], R 6 1 0, N 8 [C 5 4, R 0 10 1, R 0 12 1, C 12 18, R 0 9 1, H 10, H 9, R 0 12 1, C 7 2, R 4 5 0, R 2 7 1, L 7 10 2, R 5 9 0, R 0 14 1, H 9, R 6 3 1], R 4 3 0, R 2 5 1, N 7 [L 5 18 2, L 1 7 2, H 8, L 10 1 1, R 5 3 0, R 0 9 1, R 0 11 1, L 18 1 1, R 3 5 0, H 22, H 8, L 10 1 1, R 5 3 0, R 0 9 1, H 11, R 6 3 1], N 11 [R 5 9 0, R 0 15 1, R 0 28 1, L 20 7 1, R 5 7 0, R 0 13 1, R 0 15 1, R 6 7 0, C 10 2, R 4 11 0, R 2 23 1, L 17 5 1, R 5 7 0, R 0 13 1, H 15, R 6 7 0], N 10 [R 0 14 1, R 0 14 1, R 0 16 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 5 6 0, R 0 12 1, R 0 14 1, R 1 12 2, C 9 2, R 4 10 0, R 2 14 1, R 4 14 0, R 5 6 0, R 0 12 1, H 14, R 6 6 1], N 7 [R 5 3 0, R 0 9 1, H 10, H 8, R 0 8 1, R 0 11 1, R 7 1 0, R 6 2 0, H 9, R 4 4 0, H 10, H 8, H 12, H 11, R 7 1 0, R 6 2 0], R 6 1 0]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 3 false c_31 = true := by decide

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_31]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 0), none, some (tr4 1 0 0), none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_8_8_4
