import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_8_15_7

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := R 0 5 0
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 0 0), some (tr4 0 1 3)⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := C 1 4
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 0 1), some (tr4 0 1 3)⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := N 5 [N 6 [C 0 7, H 23, C 0 8, C 0 9, C 0 7, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 0), (1, 2, 2), (1, 3, 0), (1, 3, 2), (2, 0, 0), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 1), (3, 3, 3)]⟩, C 0 8, C 0 9, H 8, H 37, C 2 20, L 0 9 3, R 0 7 0, C 1 6, C 5 2, C 7 2], N 6 [C 0 7, L 7 2 1, L 7 2 1, L 8 2 1, C 0 7, L 7 2 1, L 7 2 1, L 8 2 1, H 9, L 7 2 1, L 7 2 1, L 8 2 1, R 0 7 0, C 1 6, C 5 2, C 7 2], C 6 2, C 7 2, R 0 6 0, N 8 [R 0 9 0, C 1 8, C 5 4, C 9 2, R 0 9 0, R 6 3 1, R 5 4 0, R 4 5 1, H 11, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 7 2, C 9 2, R 0 9 0, R 1 8 1, R 5 4 0, C 9 2], R 5 1 0, C 4 2, N 6 [H 15, H 10, H 9, H 10, C 0 8, H 7, C 7 2, H 11, H 8, H 10, H 9, H 10, R 0 8 0, H 7, C 7 2, C 3 4], N 6 [C 8 6, L 7 2 1, L 7 2 1, L 8 2 1, H 7, L 8 2 1, C 7 2, L 9 2 1, H 9, L 7 2 1, L 7 2 1, L 8 2 1, H 7, R 1 7 1, C 7 2, C 3 4], C 2 4, L 8 2 1, R 0 6 0, R 1 5 1, R 5 1 0, C 6 2]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 1 3)⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := C 7 1
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 0 3), some (tr4 0 1 3)⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 5 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 1 0), some (tr4 0 1 3)⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := R 3 8 0
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 11 [R 0 12 0, L 15 2 1, C 1 12, C 4 8, R 0 12 0, L 17 2 1, C 5 8, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 14, L 15 2 1, C 6 6, C 10 2, R 0 12 0, R 1 11 1, C 11 2, R 10 6 0]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 1), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := N 14 [R 0 38 0, C 1 24, C 7 8, C 9 6, H 15, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 15 10, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 17, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 11 4, C 13 2, H 15, R 1 15 1, R 15 8 0, R 3 12 1]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 12 [G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 2, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 2, 0), (1, 2, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, L 13 3 1, L 13 3 1, L 13 3 2, H 13, L 14 3 1, L 20 3 1, L 14 3 2, H 15, L 13 3 1, L 13 3 1, C 11 2, H 13, R 1 13 1, R 2 50 0, C 3 10]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 3), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := N 7 [R 0 8 0, C 1 10, R 0 9 0, C 4 4, R 0 8 0, R 5 3 1, R 0 9 0, R 4 4 0, H 9, G ⟨3, [0, 1, 2, 4], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 0, 7), (0, 2, 3), (0, 2, 7), (0, 4, 1), (0, 4, 3), (0, 4, 7), (1, 0, 0), (1, 0, 2), (1, 0, 6), (1, 1, 0), (1, 1, 6), (1, 2, 2), (1, 2, 6), (1, 4, 0), (1, 4, 2), (1, 4, 6), (2, 0, 2), (2, 0, 3), (2, 0, 6), (2, 0, 7), (2, 1, 6), (2, 2, 2), (2, 2, 6), (2, 4, 2), (2, 4, 3), (2, 4, 6), (2, 4, 7), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 0, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 7), (3, 4, 0), (3, 4, 1), (3, 4, 3), (3, 4, 7)]⟩, C 6 2, H 9, R 0 8 0, R 1 7 1, R 0 9 0, R 4 4 0]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 0), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 7 [R 0 8 0, C 1 10, C 5 4, C 4 4, R 0 8 0, R 5 3 1, R 5 4 1, R 4 4 0, H 10, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 6 2, C 7 2, R 0 8 0, R 1 7 1, R 5 4 1, R 4 4 0]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := R 4 4 0
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 2), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := R 3 4 0
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 3), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := N 8 [H 9, L 9 5 1, H 13, C 4 8, H 9, R 5 5 2, H 13, R 3 6 0, H 9, L 9 5 1, R 3 8 0, R 3 8 0, H 9, R 1 9 1, H 13, R 3 6 0]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (5, 3), (4, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (7, 8)], [(0, 0, 0), (1, 1, 0), (1, 1, 5), (1, 1, 9), (1, 4, 0), (1, 4, 5), (1, 4, 9), (2, 0, 3), (2, 0, 8), (2, 2, 2), (2, 2, 7), (2, 5, 2), (2, 5, 7), (3, 1, 1), (3, 1, 6), (3, 1, 10), (3, 2, 0), (3, 2, 3), (3, 2, 8), (3, 4, 1), (3, 4, 6), (3, 4, 10), (3, 5, 0), (3, 5, 3), (3, 5, 8)]⟩
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := G ⟨3, [0, 1, 2, 4], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 4, 0), (2, 0, 2), (2, 0, 3), (2, 0, 6), (2, 0, 7), (2, 1, 6), (2, 2, 2), (2, 2, 6), (2, 4, 2), (2, 4, 3), (2, 4, 6), (2, 4, 7), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 0, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 7), (3, 4, 0), (3, 4, 1), (3, 4, 3), (3, 4, 7)]⟩
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 2), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := N 8 [R 3 10 0, L 20 4 1, C 12 3, L 16 5 2, H 9, R 5 5 2, R 3 12 0, R 3 6 0, H 11, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 16 3 1, C 7 2, H 9, R 1 9 1, R 3 12 0, R 3 6 0]
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := N 7 [R 0 9 0, H 8, R 4 5 0, R 3 5 0, R 0 8 0, R 5 3 1, R 0 9 0, R 4 4 0, H 10, H 8, R 2 6 0, R 3 6 0, R 0 8 0, R 1 7 1, R 0 9 0, R 4 4 0]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 0), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := N 7 [H 8, C 1 8, R 4 5 0, R 3 5 0, R 0 8 0, R 5 3 1, R 1 8 1, R 4 4 0, H 8, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 2 6 0, R 3 6 0, R 0 8 0, R 1 7 1, R 1 8 1, R 4 4 0]
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := R 4 4 0
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := R 3 4 0
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 3), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := N 6 [c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_21 = true := by
  unfold c_21
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_nil)))))))))))))))))

private def c_22 : BB4Cert := N 5 [R 0 6 0, N 8 [R 1 16 2, L 9 2 1, L 9 2 1, L 10 2 1, R 0 11 0, L 9 2 1, L 9 2 1, C 1 12, H 11, L 9 2 1, L 9 2 1, R 1 14 2, R 0 11 0, R 1 23 1, C 7 2, R 1 12 1], C 6 4, C 4 2, R 0 6 0, N 8 [R 0 9 0, C 1 14, C 5 4, R 4 5 0, R 0 9 0, R 6 3 1, R 5 4 0, R 4 5 0, H 11, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 7 2, R 4 7 0, R 0 9 0, R 1 8 1, R 5 4 0, R 4 5 0], R 5 1 0, R 4 2 0, N 7 [H 8, C 1 8, R 4 5 0, R 3 5 0, R 0 8 0, H 10, R 5 3 1, R 4 4 0, H 8, L 23 5 1, R 2 6 0, R 3 6 0, R 0 8 0, R 1 7 1, H 9, R 4 4 0], N 8 [F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (5, 3), (5, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (9, 4), (5, 6), (4, 4)], [(0, 0, 0), (0, 0, 9), (1, 0, 8), (1, 1, 0), (1, 1, 7), (1, 2, 2), (1, 2, 7), (1, 4, 2), (1, 4, 7), (1, 5, 2), (1, 5, 7), (2, 0, 3), (2, 0, 6), (2, 1, 5), (2, 2, 5), (2, 4, 0), (2, 4, 5), (2, 5, 0), (2, 5, 5), (3, 1, 1), (3, 1, 3), (3, 1, 8), (3, 2, 0), (3, 2, 1), (3, 2, 6), (3, 4, 0), (3, 4, 3), (3, 4, 8), (3, 5, 0), (3, 5, 1), (3, 5, 3), (3, 5, 6), (3, 5, 8)]⟩, L 9 2 1, L 9 2 1, L 10 2 1, H 9, L 12 2 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 13 2 1, H 11, L 9 2 1, L 9 2 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 9, R 1 11 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩], G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, R 4 4 0, R 0 6 0, R 1 5 1, R 5 1 0, R 4 2 0]
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 1 2), some (tr4 0 1 3)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := R 4 1 0
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 1 3), some (tr4 0 1 3)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := N 6 [N 7 [C 0 9, C 0 9, H 11, C 9 4, R 0 8 0, H 9, H 8, C 4 4, L 8 3 1, C 10 8, C 2 6, L 10 4 1, R 0 8 0, R 1 7 1, H 8, R 3 7 0], N 10 [C 1 19, L 9 2 1, L 10 1 1, L 7 6 1, H 11, C 8 3, H 13, C 7 7, L 7 5 1, L 9 2 1, L 10 1 1, L 7 6 1, H 11, C 7 4, H 13, C 3 8], N 9 [L 0 11 3, H 11, H 13, L 11 6 1, R 0 11 0, H 11, R 7 3 0, R 3 7 0, L 10 5 1, H 11, H 19, L 13 6 1, R 0 11 0, C 6 4, R 7 3 0, R 3 7 0], C 3 4, R 0 7 0, N 8 [H 9, L 13 2 1, H 11, H 17, H 9, R 6 3 0, H 11, R 3 6 0, H 9, L 21 2 1, R 3 8 0, R 3 8 0, H 9, R 6 3 0, H 11, R 3 6 0], N 7 [R 0 8 0, R 1 7 1, H 11, H 9, R 0 8 0, R 6 4 0, R 7 1 0, R 4 4 1, R 5 3 0, R 3 8 0, R 3 8 0, H 9, R 0 8 0, R 1 7 1, R 7 1 0, H 9], R 4 3 1, N 7 [L 0 9 3, H 13, H 11, L 9 4 1, R 0 9 0, C 5 4, R 7 3 0, R 3 5 0, L 8 3 1, H 13, H 15, L 11 4 1, R 0 9 0, C 6 2, R 7 3 0, R 3 5 0], N 10 [R 15 13 0, L 9 2 1, L 10 1 1, L 7 6 1, H 11, L 8 3 1, R 11 18 0, C 12 9, L 7 5 1, L 9 2 1, L 10 1 1, L 7 6 1, H 11, L 7 4 1, R 11 18 0, R 12 9 0], R 2 5 0, R 3 5 0, R 0 7 0, R 1 6 1, N 7 [H 8, C 6 2, H 10, R 3 5 0, R 0 8 0, R 6 4 0, R 7 1 0, R 4 4 1, H 8, H 11, R 2 6 0, R 3 6 0, R 0 8 0, R 1 7 1, R 7 1 0, H 9], N 8 [L 0 11 4, H 16, H 15, R 3 10 0, R 0 10 0, R 6 3 0, R 7 3 1, R 3 6 0, R 14 10 0, R 3 8 0, R 3 8 0, R 3 8 0, R 0 10 0, R 6 3 0, R 7 3 1, R 3 6 0]]
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 3)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := N 12 [R 21 9 0, L 5 11 3, L 0 14 4, R 39 9 0, H 14, R 19 9 0, R 13 9 1, R 21 9 0, H 14, R 29 9 0, L 5 10 3, R 31 9 0, H 14, R 13 9 1, C 11 2, H 14]
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := N 12 [F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (4, 3)], [(0, 1), (2, 3), (4, 5), (2, 3), (6, 7), (2, 3), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 6), (1, 0, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 1, 6), (1, 2, 2), (1, 2, 4), (1, 4, 2), (1, 4, 4), (2, 0, 3), (2, 1, 2), (2, 2, 2), (2, 4, 2), (3, 1, 1), (3, 1, 3), (3, 1, 5), (3, 1, 7), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 2, 4), (3, 2, 5), (3, 2, 6), (3, 2, 7), (3, 4, 0), (3, 4, 1), (3, 4, 2), (3, 4, 3), (3, 4, 4), (3, 4, 5), (3, 4, 6), (3, 4, 7)]⟩, L 13 2 1, L 13 2 1, L 14 2 1, H 15, L 13 2 1, L 13 2 1, L 14 2 1, H 15, L 13 2 1, L 13 2 1, L 14 2 1, H 15, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 11 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩]
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 1), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := N 14 [L 5 26 4, L 16 1 1, L 15 1 1, L 17 1 1, H 15, L 19 1 1, C 6 9, L 20 1 1, H 17, L 16 1 1, L 15 1 1, L 17 1 1, H 15, R 1 17 1, R 6 9 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩]
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := L 13 3 1
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 3), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := N 12 [R 5 9 1, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 2, 1), (0, 2, 3), (1, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 0), (1, 2, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, H 15, H 14, R 0 14 0, H 13, H 15, R 8 5 1, H 14, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 2, 1), (0, 2, 3), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, C 11 2, H 14, R 0 14 0, H 13, H 15, R 3 10 1]
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 0), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := N 12 [R 5 9 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 10 4, L 14 4 1, H 13, R 13 3 0, R 12 3 0, R 8 5 1, H 15, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 11 2, L 14 4 1, H 13, R 1 13 1, R 12 3 0, R 3 10 1]
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := R 2 10 0
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 2), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := R 7 5 0
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 3), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_32 = true := by decide

private def c_33 : BB4Cert := N 12 [H 24, H 16, H 15, H 17, C 0 16, H 13, C 6 7, H 20, H 14, H 16, H 15, H 17, R 0 16 0, H 13, R 6 7 0, H 20]
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := N 12 [F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (4, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (7, 8), (9, 10), (0, 1), (2, 3), (7, 8), (9, 10)], [(0, 0, 0), (0, 0, 7), (1, 0, 10), (1, 1, 0), (1, 1, 2), (1, 1, 5), (1, 1, 7), (1, 1, 9), (1, 2, 2), (1, 2, 9), (1, 4, 2), (1, 4, 9), (2, 0, 3), (2, 0, 6), (2, 0, 10), (2, 1, 5), (2, 1, 9), (2, 2, 5), (2, 2, 9), (2, 4, 5), (2, 4, 9), (3, 1, 1), (3, 1, 3), (3, 1, 6), (3, 1, 8), (3, 1, 10), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 5), (3, 2, 6), (3, 2, 7), (3, 2, 8), (3, 2, 9), (3, 2, 10), (3, 4, 0), (3, 4, 1), (3, 4, 3), (3, 4, 5), (3, 4, 6), (3, 4, 7), (3, 4, 8), (3, 4, 9), (3, 4, 10)]⟩, L 13 2 1, L 13 2 1, L 14 2 1, H 13, L 16 2 1, C 6 7, L 17 2 1, H 15, L 13 2 1, L 13 2 1, L 14 2 1, H 13, R 1 15 1, R 6 7 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩]
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 2), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := L 16 3 1
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := N 12 [L 0 15 4, H 13, H 15, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 1), (3, 3, 3)]⟩, R 0 14 0, H 13, H 15, R 8 5 1, H 16, H 13, R 6 7 0, R 7 7 0, R 0 14 0, H 13, H 15, R 3 10 1]
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 0), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := N 12 [H 13, L 13 4 1, R 23 13 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 13, R 13 3 0, R 12 3 0, R 8 5 1, H 13, L 13 4 1, R 6 7 0, R 7 7 0, H 13, R 1 13 1, R 12 3 0, R 3 10 1]
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := R 2 10 0
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := R 7 5 0
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 3), some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := N 11 [c_25, c_26, c_27, c_28, c_29, c_30, c_31, c_32, c_33, c_34, c_35, c_36, c_37, c_38, c_39, c_40]
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_41 = true := by
  unfold c_41
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_nil)))))))))))))))))

private def c_42 : BB4Cert := N 6 [L 0 7 3, R 27 7 0, L 0 8 3, R 27 7 0, H 8, R 13 7 0, R 7 7 1, R 13 7 0, H 8, R 21 7 0, R 19 7 0, R 21 7 0, H 8, R 7 7 1, C 5 2, R 8 7 0]
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_42 = true := by decide

private def c_43 : BB4Cert := N 6 [L 0 7 3, L 7 2 1, L 7 2 1, L 8 2 1, R 0 9 0, L 7 2 1, L 7 2 1, L 8 2 1, H 9, L 7 2 1, L 7 2 1, L 8 2 1, R 0 9 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 5 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩]
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := L 7 2 1
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 3), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := N 6 [R 0 7 0, C 1 6, R 0 8 0, C 2 6, R 0 7 0, R 5 3 0, R 0 8 0, R 4 3 1, H 8, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 2, 1), (0, 2, 3), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, C 5 2, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 2, 1), (0, 2, 3), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, R 0 7 0, R 1 6 1, R 0 8 0, R 2 6 0]
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 0), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := N 6 [R 0 7 0, C 1 6, C 5 4, C 2 6, R 0 7 0, R 5 3 0, R 5 4 0, R 4 3 1, H 9, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 5 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 0 7 0, R 1 6 1, R 5 4 0, R 2 6 0]
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_47 = true := by decide

private def c_48 : BB4Cert := R 2 6 0
private theorem ok_48 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 2), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_48 = true := by decide

private def c_49 : BB4Cert := R 3 3 0
private theorem ok_49 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 3), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_49 = true := by decide

private def c_50 : BB4Cert := N 6 [H 16, H 10, H 9, H 10, C 0 9, H 7, C 2 5, H 12, H 8, H 10, H 9, H 10, R 0 9 0, H 7, R 2 5 0, H 12]
private theorem ok_50 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_50 = true := by decide

private def c_51 : BB4Cert := N 6 [F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (4, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (7, 8), (2, 3), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 7), (1, 0, 6), (1, 1, 0), (1, 1, 5), (1, 1, 7), (1, 2, 5), (1, 4, 5), (2, 0, 3), (2, 1, 2), (2, 2, 2), (2, 4, 2), (3, 1, 1), (3, 1, 6), (3, 1, 8), (3, 2, 0), (3, 2, 3), (3, 2, 5), (3, 2, 7), (3, 4, 0), (3, 4, 1), (3, 4, 3), (3, 4, 5), (3, 4, 6), (3, 4, 7), (3, 4, 8)]⟩, L 7 2 1, L 7 2 1, L 8 2 1, H 7, L 9 2 1, C 2 5, L 10 2 1, H 9, L 7 2 1, L 7 2 1, L 8 2 1, H 7, R 1 8 1, R 2 5 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩]
private theorem ok_51 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_51 = true := by decide

private def c_52 : BB4Cert := G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩
private theorem ok_52 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 2), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_52 = true := by decide

private def c_53 : BB4Cert := L 9 2 1
private theorem ok_53 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_53 = true := by decide

private def c_54 : BB4Cert := N 6 [C 0 9, H 7, R 2 7 0, C 3 4, R 0 7 0, R 5 3 0, R 0 8 0, R 4 3 1, H 10, H 7, R 2 5 0, R 3 5 0, R 0 7 0, R 1 6 1, R 0 8 0, R 2 6 0]
private theorem ok_54 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 0), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_54 = true := by decide

private def c_55 : BB4Cert := N 6 [H 7, C 7 4, R 2 7 0, C 3 4, R 0 7 0, R 5 3 0, R 1 7 1, R 4 3 1, H 7, L 7 4 1, R 2 5 0, R 3 5 0, R 0 7 0, R 1 6 1, R 1 7 1, R 2 6 0]
private theorem ok_55 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_55 = true := by decide

private def c_56 : BB4Cert := R 2 6 0
private theorem ok_56 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_56 = true := by decide

private def c_57 : BB4Cert := R 3 3 0
private theorem ok_57 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 3), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_57 = true := by decide

private def c_58 : BB4Cert := N 5 [c_42, c_43, c_44, c_45, c_46, c_47, c_48, c_49, c_50, c_51, c_52, c_53, c_54, c_55, c_56, c_57]
private theorem ok_58 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_58 = true := by
  unfold c_58
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_cons ok_48 (verifyBB4Children_cons ok_49 (verifyBB4Children_cons ok_50 (verifyBB4Children_cons ok_51 (verifyBB4Children_cons ok_52 (verifyBB4Children_cons ok_53 (verifyBB4Children_cons ok_54 (verifyBB4Children_cons ok_55 (verifyBB4Children_cons ok_56 (verifyBB4Children_cons ok_57 (verifyBB4Children_nil)))))))))))))))))

private def c_59 : BB4Cert := L 9 1 1
private theorem ok_59 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 0 3), some (tr4 0 1 3)⟩ 3 false c_59 = true := by decide

private def c_60 : BB4Cert := R 0 5 0
private theorem ok_60 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 0 1 3)⟩ 3 false c_60 = true := by decide

private def c_61 : BB4Cert := R 1 4 1
private theorem ok_61 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 1 1), some (tr4 0 1 3)⟩ 3 false c_61 = true := by decide

private def c_62 : BB4Cert := N 5 [N 6 [R 0 7 0, C 1 6, C 0 10, C 11 3, R 0 7 0, R 3 10 0, R 0 8 0, R 4 3 0, H 8, H 41, R 14 14 0, R 3 10 0, R 0 7 0, R 1 6 1, C 5 2, R 4 3 0], N 6 [R 0 7 0, C 1 6, L 9 2 1, C 11 3, R 0 7 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 11 2 1, R 4 3 0, H 9, L 17 2 1, L 9 2 1, R 3 10 0, R 0 7 0, R 1 6 1, C 5 2, R 4 3 0], R 4 3 0, R 3 3 0, R 0 6 0, N 8 [R 0 9 0, R 1 8 1, C 5 4, R 4 5 0, R 0 9 0, R 6 3 1, R 5 4 0, R 4 5 0, H 11, R 3 9 0, C 7 2, R 4 7 0, R 0 9 0, R 1 8 1, R 5 4 0, R 4 5 0], R 5 1 0, R 4 2 0, N 6 [R 3 8 0, H 15, H 11, R 2 10 0, R 0 8 0, H 7, R 4 4 0, R 3 4 0, H 8, H 18, H 11, R 2 6 0, R 0 8 0, H 7, R 4 4 0, R 3 4 0], N 6 [R 3 8 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 9 2 1, R 2 10 0, H 7, L 17 2 1, R 4 4 0, R 3 4 0, H 9, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 9 2 1, R 2 6 0, H 7, R 1 7 1, R 4 4 0, R 3 4 0], R 2 4 0, R 3 4 0, R 0 6 0, R 1 5 1, R 5 1 0, R 4 2 0]
private theorem ok_62 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 1 2), some (tr4 0 1 3)⟩ 3 false c_62 = true := by decide

private def c_63 : BB4Cert := R 4 1 0
private theorem ok_63 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 1 3), some (tr4 0 1 3)⟩ 3 false c_63 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_21, c_22, c_23, c_24, c_41, c_58, c_59, c_60, c_61, c_62, c_63]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), none, some (tr4 0 1 3)⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_58 (verifyBB4Children_cons ok_59 (verifyBB4Children_cons ok_60 (verifyBB4Children_cons ok_61 (verifyBB4Children_cons ok_62 (verifyBB4Children_cons ok_63 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_8_15_7
