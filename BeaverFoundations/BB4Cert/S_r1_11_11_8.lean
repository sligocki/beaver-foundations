import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r1_11_11_8

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := N 9 [C 0 10, C 1 9, H 11, H 10, C 0 10, C 1 9, H 11, H 10, C 0 12, C 7 3, H 11, H 10, R 0 10 0, R 7 9 0, C 2 8, H 10]
private theorem ok_0 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 0 0), none, some (tr4 1 0 0)⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := C 0 10
private theorem ok_1 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none, some (tr4 1 0 0)⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := N 11 [C 6 6, L 1 11 2, L 10 2 1, L 11 1 1, H 12, C 0 13, C 9 3, C 0 15, C 4 8, L 7 5 2, L 10 2 1, L 11 1 1, H 12, H 13, C 8 4, H 13]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 0 2), none, some (tr4 1 0 0)⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := C 0 12
private theorem ok_3 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 0 3), none, some (tr4 1 0 0)⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 9 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 1 0), none, some (tr4 1 0 0)⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := R 1 8 1
private theorem ok_5 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 1 1), none, some (tr4 1 0 0)⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 10 [H 11, H 27, L 12 2 1, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 0), (0, 1, 2), (0, 2, 0), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, H 11, R 0 12 0, R 8 3 0, R 0 14 0, H 11, R 13 5 0, L 14 2 1, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 0), (0, 1, 2), (0, 2, 0), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 2, 2), (3, 2, 3)]⟩, H 11, H 12, R 8 3 0, H 12]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 1 2), none, some (tr4 1 0 0)⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := N 9 [R 0 10 0, H 13, C 2 8, C 0 14, R 0 10 0, R 1 9 1, R 8 4 0, R 9 1 0, R 0 12 0, R 7 3 0, R 0 20 0, R 0 20 0, R 0 10 0, H 13, R 2 8 2, R 9 1 0]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 1 3), none, some (tr4 1 0 0)⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 9 [C 6 4, L 1 9 2, H 11, H 10, C 0 11, C 0 11, C 0 13, C 0 13, C 4 6, L 7 3 2, H 11, H 10, R 0 11 0, R 7 11 0, C 8 2, C 9 2]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 0), none, some (tr4 1 0 0)⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := C 5 4
private theorem ok_9 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none, some (tr4 1 0 0)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 11 [L 6 6 3, L 1 11 2, L 10 2 1, L 11 1 1, H 12, L 5 7 2, L 9 3 1, L 3 9 2, L 4 8 3, L 7 5 2, L 10 2 1, L 11 1 1, H 12, H 13, L 8 4 1, H 13]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 2), none, some (tr4 1 0 0)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := C 3 6
private theorem ok_11 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := R 0 9 0
private theorem ok_12 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 0 0)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_13 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_14 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 1), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := C 8 10
private theorem ok_15 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (2, 3), (8, 9), (2, 3), (4, 5), (6, 7)], [(0, 0, 0), (0, 0, 4), (0, 0, 6), (0, 1, 5), (0, 1, 7), (0, 4, 5), (0, 4, 7), (1, 0, 0), (1, 0, 2), (1, 0, 3), (1, 0, 8), (1, 0, 9), (1, 3, 0), (1, 3, 2), (1, 3, 3), (1, 3, 8), (1, 3, 9), (2, 1, 0), (2, 1, 1), (2, 1, 4), (2, 1, 5), (2, 1, 6), (2, 1, 7), (2, 4, 0), (2, 4, 1), (2, 4, 4), (2, 4, 5), (2, 4, 6), (2, 4, 7), (3, 0, 3), (3, 0, 9), (3, 3, 3), (3, 3, 9)]⟩
private theorem ok_16 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := R 0 15 0
private theorem ok_17 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 0), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := R 5 8 1
private theorem ok_18 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := H 17
private theorem ok_19 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := R 3 10 1
private theorem ok_20 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_21 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_22 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 1), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := H 17
private theorem ok_23 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (4, 5), (6, 7), (8, 8), (9, 10), (8, 8), (9, 10), (8, 8), (4, 5), (6, 7)], [(0, 0, 0), (0, 0, 4), (0, 0, 6), (0, 1, 5), (0, 1, 7), (0, 4, 5), (0, 4, 7), (1, 0, 0), (1, 0, 2), (1, 0, 3), (1, 0, 9), (1, 0, 10), (1, 3, 0), (1, 3, 2), (1, 3, 3), (1, 3, 9), (1, 3, 10), (2, 1, 0), (2, 1, 1), (2, 1, 5), (2, 1, 7), (2, 4, 0), (2, 4, 1), (2, 4, 5), (2, 4, 7), (3, 0, 3), (3, 0, 10), (3, 3, 3), (3, 3, 10)]⟩
private theorem ok_24 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := R 0 15 0
private theorem ok_25 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 0), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := R 7 8 0
private theorem ok_26 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := C 10 6
private theorem ok_27 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := C 11 2
private theorem ok_28 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := N 12 [c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27, c_28]
private theorem ok_29 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_29 = true := by
  unfold c_29
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_nil)))))))))))))))))

private def c_30 : BB4Cert := N 11 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, L 1 26 4, H 13, H 12, C 0 14, C 5 7, C 8 5, C 3 9, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, L 78 39 1, H 13, H 12, R 0 14 0, R 7 7 0, R 8 5 1, C 10 2]
private theorem ok_30 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := N 9 [H 10, H 11, C 8 2, H 11, R 0 10 0, R 1 9 1, R 8 4 0, R 9 1 0, H 10, H 11, H 12, H 11, R 0 10 0, H 13, H 12, R 9 1 0]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 3), none, some (tr4 1 0 0)⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := N 8 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_29, c_30, c_31]
private theorem ok_32 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_32 = true := by
  unfold c_32
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

private def c_33 : BB4Cert := L 1 5 2
private theorem ok_33 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := N 7 [N 10 [H 11, L 5 6 1, L 6 6 1, L 3 8 1, H 15, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 4), (0, 0, 6), (0, 1, 6), (0, 5, 6), (1, 0, 0), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 0, 6), (1, 0, 7), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (2, 0, 4), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4), (2, 1, 5), (2, 1, 6), (2, 1, 7), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (2, 5, 6), (2, 5, 7), (3, 0, 2), (3, 0, 3), (3, 0, 7), (3, 2, 3), (3, 2, 7)]⟩, H 13, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 4), (0, 0, 6), (0, 1, 0), (0, 1, 2), (0, 1, 4), (0, 1, 6), (0, 5, 0), (0, 5, 2), (0, 5, 4), (0, 5, 6), (1, 0, 0), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 0, 6), (1, 0, 7), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (2, 0, 4), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4), (2, 1, 5), (2, 1, 6), (2, 1, 7), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (2, 5, 6), (2, 5, 7), (3, 0, 2), (3, 0, 3), (3, 0, 7), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 2, 4), (3, 2, 5), (3, 2, 6), (3, 2, 7)]⟩, H 11, L 5 6 1, L 6 6 1, L 3 8 1, H 15, H 16, H 13, H 12], L 1 7 2, L 6 2 1, L 7 1 1, N 8 [L 0 9 3, L 1 8 2, L 6 3 1, H 12, C 0 14, H 10, H 12, C 0 12, L 4 5 2, H 10, L 6 3 1, C 7 2, C 2 9, H 10, L 2 7 1, R 0 12 1], L 5 3 1, N 8 [L 0 9 3, L 1 8 2, L 6 3 1, C 6 4, C 0 14, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 2, 2), (3, 2, 3)]⟩, C 12 3, C 9 4, L 4 5 2, L 5 6 1, L 6 3 1, C 7 2, C 2 9, H 14, L 2 7 1, R 9 4 0], L 3 5 1, L 4 4 2, N 9 [H 10, L 5 5 1, L 6 5 1, L 3 7 1, H 10, L 2 9 1, R 15 5 0, L 2 11 1, H 10, L 5 5 1, L 6 5 1, L 3 7 1, H 10, H 15, H 13, H 11], L 6 2 1, L 7 1 1, N 8 [L 0 10 3, L 5 4 1, H 9, L 3 6 1, R 0 14 1, H 10, H 12, G ⟨4, [0, 1, 2, 5, 10], [0, 1, 2, 3, 4, 5, 6, 10, 11], [(0, 0, 0), (0, 0, 6), (0, 1, 5), (0, 1, 6), (0, 5, 0), (0, 5, 1), (0, 5, 5), (0, 5, 6), (1, 0, 0), (1, 0, 3), (1, 0, 11), (1, 2, 3), (1, 2, 11), (1, 10, 0), (1, 10, 3), (1, 10, 11), (2, 0, 4), (2, 1, 0), (2, 1, 4), (2, 5, 0), (2, 5, 4), (3, 0, 3), (3, 0, 10), (3, 0, 11), (3, 2, 2), (3, 2, 3), (3, 2, 10), (3, 2, 11), (3, 10, 0), (3, 10, 2), (3, 10, 3), (3, 10, 10), (3, 10, 11)]⟩, L 4 6 2, L 5 4 1, H 9, L 3 6 1, R 8 18 1, H 10, H 12, C 19 2], N 9 [L 0 10 3, L 1 9 2, L 6 4 1, H 14, R 0 13 1, L 1 9 2, C 6 4, H 17, L 4 6 2, L 5 7 1, L 6 4 1, L 7 3 2, H 21, H 13, L 2 8 1, H 17], N 8 [H 9, L 5 4 1, L 6 4 1, L 3 6 1, R 0 14 1, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 1, 6), (0, 5, 6), (1, 0, 0), (1, 0, 3), (1, 0, 4), (1, 0, 7), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (2, 0, 4), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 4), (2, 1, 5), (2, 1, 6), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (2, 5, 6), (2, 5, 7), (3, 0, 2), (3, 0, 3), (3, 0, 7), (3, 2, 3), (3, 2, 7)]⟩, R 12 3 0, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 1, 2), (0, 1, 6), (0, 5, 2), (0, 5, 6), (1, 0, 0), (1, 0, 3), (1, 0, 4), (1, 0, 7), (1, 2, 1), (1, 2, 3), (1, 2, 5), (1, 2, 7), (2, 0, 4), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 4), (2, 1, 5), (2, 1, 6), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (2, 5, 6), (2, 5, 7), (3, 0, 2), (3, 0, 3), (3, 0, 7), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 2, 4), (3, 2, 5), (3, 2, 6), (3, 2, 7)]⟩, H 9, L 5 4 1, L 6 4 1, L 3 6 1, H 13, H 14, H 11, H 14], N 9 [H 12, L 1 9 2, L 6 4 1, L 3 11 1, C 0 18, L 5 5 1, H 10, L 3 7 1, L 4 6 2, H 11, L 6 4 1, L 7 3 2, R 9 18 0, H 11, H 10, C 8 2]]
private theorem ok_34 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := N 6 [L 0 7 3, L 1 6 2, L 6 2 1, L 6 1 1, C 0 10, N 8 [H 9, C 1 10, C 1 13, C 1 12, R 0 9 0, R 1 8 1, R 1 12 1, R 1 9 1, H 9, C 5 4, L 5 7 2, C 3 6, R 0 9 0, H 12, H 11, R 1 9 1], N 9 [H 13, L 1 9 2, L 7 3 1, C 6 4, H 10, C 1 14, C 10 3, C 13 4, C 4 6, L 5 7 1, L 7 3 1, C 8 2, H 10, H 21, H 13, H 11], C 11 1, L 4 3 2, N 8 [H 9, L 5 4 1, L 6 5 1, L 3 6 1, R 0 14 1, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 1, 6), (0, 5, 6), (1, 0, 0), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 0, 7), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 4), (2, 1, 5), (2, 1, 6), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (2, 5, 6), (2, 5, 7), (3, 0, 3), (3, 0, 4), (3, 0, 7), (3, 1, 0), (3, 1, 4), (3, 2, 3), (3, 2, 7), (3, 5, 0), (3, 5, 4)]⟩, L 5 6 1, H 35, H 9, L 5 4 1, L 6 5 1, L 3 6 1, G ⟨8, [0, 1, 3, 6, 13, 27, 54, 109, 182, 219], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 18, 19, 20, 21, 36, 37, 40, 41, 42, 72, 73, 74, 82, 83, 146, 147, 164, 165], [(0, 0, 0), (0, 0, 6), (0, 0, 10), (0, 0, 74), (0, 3, 2), (0, 3, 4), (0, 3, 36), (0, 3, 42), (0, 3, 74), (0, 3, 164), (0, 27, 0), (0, 27, 4), (0, 27, 6), (0, 27, 10), (0, 27, 20), (0, 27, 36), (0, 27, 42), (0, 27, 74), (0, 27, 164), (0, 219, 0), (0, 219, 2), (0, 219, 4), (0, 219, 6), (0, 219, 10), (0, 219, 20), (0, 219, 36), (0, 219, 42), (0, 219, 74), (0, 219, 164), (1, 0, 0), (1, 0, 3), (1, 0, 5), (1, 0, 10), (1, 0, 18), (1, 0, 37), (1, 0, 146), (1, 0, 165), (1, 1, 3), (1, 1, 83), (1, 1, 147), (1, 6, 1), (1, 6, 2), (1, 6, 18), (1, 6, 21), (1, 6, 37), (1, 6, 82), (1, 6, 146), (1, 6, 165), (1, 13, 11), (1, 13, 19), (1, 13, 83), (1, 13, 147), (1, 54, 0), (1, 54, 2), (1, 54, 3), (1, 54, 5), (1, 54, 10), (1, 54, 18), (1, 54, 21), (1, 54, 37), (1, 54, 82), (1, 54, 146), (1, 54, 165), (1, 109, 3), (1, 109, 11), (1, 109, 19), (1, 109, 83), (1, 109, 147), (1, 182, 0), (1, 182, 1), (1, 182, 2), (1, 182, 3), (1, 182, 5), (1, 182, 10), (1, 182, 18), (1, 182, 21), (1, 182, 37), (1, 182, 82), (1, 182, 146), (1, 182, 165), (2, 1, 0), (2, 1, 5), (2, 1, 9), (2, 1, 73), (2, 13, 1), (2, 13, 9), (2, 13, 41), (2, 13, 73), (2, 109, 0), (2, 109, 1), (2, 109, 5), (2, 109, 9), (2, 109, 41), (2, 109, 73), (3, 0, 3), (3, 0, 4), (3, 0, 5), (3, 0, 8), (3, 0, 37), (3, 0, 72), (3, 0, 165), (3, 3, 0), (3, 3, 40), (3, 3, 72), (3, 6, 21), (3, 6, 37), (3, 6, 165), (3, 27, 4), (3, 27, 8), (3, 27, 40), (3, 27, 72), (3, 54, 3), (3, 54, 5), (3, 54, 21), (3, 54, 37), (3, 54, 165), (3, 182, 3), (3, 182, 5), (3, 182, 21), (3, 182, 37), (3, 182, 165), (3, 219, 0), (3, 219, 4), (3, 219, 8), (3, 219, 40), (3, 219, 72)]⟩, H 14, H 11, L 3 8 1], L 6 2 1, L 6 1 1, R 0 10 0, N 8 [H 9, H 17, H 21, H 10, R 0 9 0, R 1 8 1, H 13, H 13, H 9, H 17, H 21, H 10, R 0 9 0, H 12, H 11, H 13], L 2 5 1, N 9 [L 0 11 3, L 1 28 2, H 10, L 6 14 3, R 0 11 0, R 11 1 0, H 10, R 13 1 0, L 4 7 3, L 5 5 2, H 10, L 3 7 2, R 0 11 0, R 17 1 0, H 10, C 8 2]]
private theorem ok_35 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := N 6 [C 0 7, C 1 6, N 8 [H 11, L 1 8 2, L 7 2 1, L 8 1 1, C 6 3, C 0 10, H 9, C 0 12, C 4 5, H 10, L 7 2 1, L 8 1 1, H 10, R 0 10 0, H 9, L 6 4 1], N 7 [C 0 8, C 1 7, L 7 2 1, C 7 1, C 0 8, C 1 7, H 10, C 7 1, C 0 10, H 9, L 7 2 1, L 7 1 1, R 0 8 0, H 14, C 2 6, R 7 1 0], C 0 7, C 1 6, N 8 [H 11, H 15, L 7 2 1, L 8 1 1, C 6 3, C 0 10, H 9, C 0 12, C 4 5, H 10, L 7 2 1, L 8 1 1, R 6 3 0, R 0 10 0, H 9, H 11], N 7 [C 0 8, C 1 7, L 7 2 1, C 7 1, C 0 8, C 1 7, H 10, C 7 1, C 0 10, H 9, L 7 2 1, L 7 1 1, R 0 8 0, C 3 9, C 2 6, R 7 1 0], C 0 9, N 8 [C 6 3, C 0 10, H 11, C 0 12, R 0 9 0, R 1 8 1, H 10, H 9, L 6 3 1, C 5 4, H 11, C 3 6, R 0 9 0, R 5 12 0, R 11 9 1, H 9], N 8 [H 11, L 1 8 2, L 7 2 1, L 8 1 1, L 6 3 1, C 5 4, H 9, C 3 6, L 4 5 3, H 10, L 7 2 1, L 8 1 1, H 10, L 2 9 1, H 9, L 6 4 1], N 7 [H 10, L 1 7 2, L 7 2 1, L 7 1 1, C 6 2, C 0 9, H 8, C 0 11, C 4 4, H 9, L 7 2 1, L 7 1 1, C 3 6, R 0 9 0, H 8, L 6 3 1], R 0 7 0, R 5 6 0, C 2 5, N 7 [C 6 2, C 0 9, H 8, C 0 11, R 0 8 0, R 1 7 1, H 10, R 7 1 0, C 8 2, C 5 3, H 8, C 3 5, R 0 8 0, C 10 2, C 9 2, R 7 1 0]]
private theorem ok_36 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := C 1 6
private theorem ok_37 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := N 6 [C 0 7, C 1 6, N 8 [C 6 6, L 1 8 2, L 7 2 1, L 8 1 1, H 9, C 7 3, C 6 3, C 7 5, C 4 5, L 6 5 1, L 7 2 1, L 8 1 1, H 9, R 7 3 1, C 6 4, H 10], N 7 [C 0 8, C 1 7, L 7 2 1, C 7 1, C 0 8, C 1 7, C 6 4, C 7 1, C 4 8, L 7 7 1, L 7 2 1, L 7 1 1, R 0 8 0, H 11, C 2 6, R 7 1 0], C 0 7, C 1 6, N 8 [H 14, C 6 9, L 7 2 1, L 8 1 1, H 9, C 7 3, C 6 3, C 7 5, C 4 5, R 6 5 1, L 7 2 1, L 8 1 1, H 9, R 7 3 1, R 6 3 0, H 10], N 7 [C 0 8, C 1 7, L 7 2 1, C 7 1, C 0 8, C 1 7, C 6 4, C 7 1, C 4 8, R 6 3 0, L 7 2 1, L 7 1 1, R 0 8 0, H 11, C 2 6, R 7 1 0], N 10 [H 14, C 4 13, L 9 2 1, L 10 1 1, H 11, C 8 3, C 6 5, C 7 5, C 4 7, H 13, L 9 2 1, L 10 1 1, H 11, R 8 3 0, H 12, H 12], C 5 4, N 8 [L 6 6 1, L 1 8 2, L 7 2 1, L 8 1 1, H 9, C 5 4, L 6 3 1, C 3 6, L 4 5 3, L 6 5 1, L 7 2 1, L 8 1 1, H 9, L 2 9 1, L 6 4 1, H 10], N 7 [C 3 8, L 1 7 2, L 7 2 1, L 7 1 1, H 8, C 7 3, C 6 2, C 7 5, C 4 4, L 3 7 2, L 7 2 1, L 7 1 1, H 8, R 7 3 0, C 3 6, H 9], R 0 7 0, N 10 [H 16, F ⟨[(0, 1), (2, 3), (4, 5), (4, 4), (4, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (6, 2), (2, 3), (2, 2)], [(0, 0, 0), (0, 0, 4), (0, 0, 5), (0, 2, 5), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 5, 0), (1, 5, 3), (1, 5, 6), (2, 0, 1), (2, 0, 5), (2, 1, 0), (2, 1, 4), (2, 2, 1), (2, 2, 5), (2, 3, 0), (2, 3, 4), (3, 0, 3), (3, 1, 3), (3, 5, 3)]⟩, H 12, H 11, C 0 13, C 5 6, H 14, C 3 8, H 16, R 5 8 0, H 12, H 11, R 0 13 0, R 5 6 0, H 14, C 9 2], C 2 5, N 7 [H 8, H 18, C 6 2, L 12 1 1, R 0 8 0, R 1 7 1, R 6 4 0, R 7 1 0, H 8, C 5 3, H 10, C 3 5, R 0 8 0, H 11, H 10, R 7 1 0]]
private theorem ok_38 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := N 9 [C 0 10, C 1 9, L 9 2 1, C 9 1, C 0 10, C 1 9, N 12 [C 0 13, C 1 12, C 10 3, C 9 4, C 0 13, C 1 12, C 10 3, C 9 4, C 7 6, C 5 10, L 10 3 1, C 11 2, R 0 13 0, H 16, C 2 11, R 9 4 0], C 9 1, C 7 3, N 11 [H 12, C 8 4, L 9 5 1, C 6 6, R 0 12 0, R 1 11 1, C 3 12, R 9 3 1, H 12, C 5 7, L 9 5 1, C 3 9, R 0 12 0, H 15, H 14, R 5 8 0], L 9 2 1, L 9 1 1, R 0 10 0, N 13 [H 16, C 3 19, R 5 13 0, H 16, C 0 16, C 5 9, H 14, C 3 11, C 3 13, H 15, R 3 17 1, R 3 13 1, R 0 16 0, R 5 9 0, H 14, C 12 2], C 2 8, R 9 1 0]
private theorem ok_39 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := C 4 2
private theorem ok_40 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := N 8 [L 0 9 3, L 1 8 2, H 10, H 9, C 0 14, C 1 11, H 10, H 9, L 4 5 2, L 6 3 2, H 10, H 9, R 0 14 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, L 2 7 1, H 9]
private theorem ok_41 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 0 0), none, some (tr4 1 0 0)⟩ 3 false c_41 = true := by decide

private def c_42 : BB4Cert := L 5 3 1
private theorem ok_42 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 0 1), none, some (tr4 1 0 0)⟩ 3 false c_42 = true := by decide

private def c_43 : BB4Cert := N 10 [L 6 6 2, L 1 10 2, L 9 2 1, L 10 1 1, H 11, L 5 6 1, L 8 3 1, L 3 8 1, L 4 7 2, L 6 5 2, L 9 2 1, L 10 1 1, H 11, L 5 7 1, L 7 4 1, H 12]
private theorem ok_43 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 0 2), none, some (tr4 1 0 0)⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := L 3 5 1
private theorem ok_44 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 0 3), none, some (tr4 1 0 0)⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := N 8 [R 0 9 0, L 1 12 2, C 2 7, H 9, R 0 9 0, R 1 8 1, H 10, H 9, R 0 13 0, R 0 11 0, L 2 7 1, H 9, R 0 9 0, R 5 14 1, R 2 7 2, H 9]
private theorem ok_45 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 0), none, some (tr4 1 0 0)⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := R 1 10 1
private theorem ok_46 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 1), none, some (tr4 1 0 0)⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := H 16
private theorem ok_47 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 0 0 0), some (tr4 1 0 0)⟩ 3 false c_47 = true := by decide

private def c_48 : BB4Cert := H 14
private theorem ok_48 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 0 0 1), some (tr4 1 0 0)⟩ 3 false c_48 = true := by decide

private def c_49 : BB4Cert := L 2 9 2
private theorem ok_49 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 0)⟩ 3 false c_49 = true := by decide

private def c_50 : BB4Cert := L 11 7 1
private theorem ok_50 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 0 0 3), some (tr4 1 0 0)⟩ 3 false c_50 = true := by decide

private def c_51 : BB4Cert := H 11
private theorem ok_51 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 0 1 0), some (tr4 1 0 0)⟩ 3 false c_51 = true := by decide

private def c_52 : BB4Cert := R 8 5 0
private theorem ok_52 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 0 1 1), some (tr4 1 0 0)⟩ 3 false c_52 = true := by decide

private def c_53 : BB4Cert := R 8 3 0
private theorem ok_53 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 0 1 2), some (tr4 1 0 0)⟩ 3 false c_53 = true := by decide

private def c_54 : BB4Cert := R 8 7 0
private theorem ok_54 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_54 = true := by decide

private def c_55 : BB4Cert := R 4 7 0
private theorem ok_55 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 0 0), some (tr4 1 0 0)⟩ 3 false c_55 = true := by decide

private def c_56 : BB4Cert := R 6 5 0
private theorem ok_56 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 0)⟩ 3 false c_56 = true := by decide

private def c_57 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (4, 3)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (4, 5)], [(0, 0, 0), (0, 0, 4), (1, 0, 0), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 0, 5), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 0, 4), (2, 0, 5), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4), (2, 1, 5), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 2, 5), (2, 4, 0), (2, 4, 1), (2, 4, 2), (2, 4, 3), (2, 4, 4), (2, 4, 5), (3, 0, 2), (3, 0, 3), (3, 0, 4), (3, 0, 5), (3, 1, 2), (3, 1, 4), (3, 2, 2), (3, 2, 4), (3, 4, 2), (3, 4, 4)]⟩
private theorem ok_57 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 1 0 0)⟩ 3 false c_57 = true := by decide

private def c_58 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (4, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (0, 1), (7, 8), (0, 1), (7, 8)], [(0, 0, 0), (0, 0, 5), (0, 0, 7), (1, 0, 0), (1, 0, 3), (1, 0, 5), (1, 0, 6), (1, 0, 7), (1, 0, 8), (2, 1, 0), (2, 1, 3), (2, 1, 5), (2, 1, 6), (2, 1, 7), (2, 1, 8), (2, 2, 1), (2, 2, 3), (2, 2, 6), (2, 2, 8), (2, 4, 0), (2, 4, 1), (2, 4, 3), (2, 4, 5), (2, 4, 6), (2, 4, 7), (2, 4, 8), (3, 0, 3), (3, 0, 8), (3, 1, 5), (3, 1, 7), (3, 2, 2), (3, 2, 5), (3, 2, 7), (3, 4, 2), (3, 4, 5), (3, 4, 7)]⟩
private theorem ok_58 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 0 3), some (tr4 1 0 0)⟩ 3 false c_58 = true := by decide

private def c_59 : BB4Cert := H 11
private theorem ok_59 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 1 0), some (tr4 1 0 0)⟩ 3 false c_59 = true := by decide

private def c_60 : BB4Cert := R 5 7 1
private theorem ok_60 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 1 1), some (tr4 1 0 0)⟩ 3 false c_60 = true := by decide

private def c_61 : BB4Cert := R 8 3 0
private theorem ok_61 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 0)⟩ 3 false c_61 = true := by decide

private def c_62 : BB4Cert := H 12
private theorem ok_62 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 1 3), some (tr4 1 0 0)⟩ 3 false c_62 = true := by decide

private def c_63 : BB4Cert := N 10 [c_47, c_48, c_49, c_50, c_51, c_52, c_53, c_54, c_55, c_56, c_57, c_58, c_59, c_60, c_61, c_62]
private theorem ok_63 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 2), none, some (tr4 1 0 0)⟩ 3 false c_63 = true := by
  unfold c_63
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_47 (verifyBB4Children_cons ok_48 (verifyBB4Children_cons ok_49 (verifyBB4Children_cons ok_50 (verifyBB4Children_cons ok_51 (verifyBB4Children_cons ok_52 (verifyBB4Children_cons ok_53 (verifyBB4Children_cons ok_54 (verifyBB4Children_cons ok_55 (verifyBB4Children_cons ok_56 (verifyBB4Children_cons ok_57 (verifyBB4Children_cons ok_58 (verifyBB4Children_cons ok_59 (verifyBB4Children_cons ok_60 (verifyBB4Children_cons ok_61 (verifyBB4Children_cons ok_62 (verifyBB4Children_nil)))))))))))))))))

private def c_64 : BB4Cert := N 13 [R 0 14 0, H 17, H 16, H 16, R 0 14 0, R 1 13 1, R 12 4 0, R 13 1 0, R 9 5 0, R 11 3 0, H 16, H 16, R 0 14 0, H 17, R 2 12 2, R 13 1 0]
private theorem ok_64 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 1 3), none, some (tr4 1 0 0)⟩ 3 false c_64 = true := by decide

private def c_65 : BB4Cert := N 8 [C 6 4, L 1 8 2, H 10, H 9, C 0 11, C 5 4, C 4 6, C 3 6, L 4 5 2, L 6 3 2, H 10, H 9, R 0 11 0, L 5 5 1, C 7 2, C 8 2]
private theorem ok_65 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 0 0), none, some (tr4 1 0 0)⟩ 3 false c_65 = true := by decide

private def c_66 : BB4Cert := L 5 3 1
private theorem ok_66 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 0 1), none, some (tr4 1 0 0)⟩ 3 false c_66 = true := by decide

private def c_67 : BB4Cert := N 10 [L 6 6 2, L 1 10 2, L 9 2 1, L 10 1 1, H 11, L 5 6 1, L 8 3 1, L 3 8 1, L 4 7 2, L 6 5 2, L 9 2 1, L 10 1 1, H 11, L 5 7 1, L 7 4 1, H 12]
private theorem ok_67 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 0 2), none, some (tr4 1 0 0)⟩ 3 false c_67 = true := by decide

private def c_68 : BB4Cert := L 3 5 1
private theorem ok_68 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_68 = true := by decide

private def c_69 : BB4Cert := N 8 [C 0 11, C 5 5, R 0 10 0, H 11, R 0 9 0, R 1 8 1, H 10, H 9, L 4 7 3, L 5 5 2, C 7 2, H 11, R 0 9 0, L 12 7 2, R 7 5 0, H 9]
private theorem ok_69 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 0 0)⟩ 3 false c_69 = true := by decide

private def c_70 : BB4Cert := L 5 5 2
private theorem ok_70 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_70 = true := by decide

private def c_71 : BB4Cert := L 0 30 5
private theorem ok_71 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_71 = true := by decide

private def c_72 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_72 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 1), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_72 = true := by decide

private def c_73 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (2, 2), (4, 5), (0, 6), (2, 7), (2, 3), (4, 5)], [(0, 0, 0), (0, 0, 4), (0, 1, 5), (0, 4, 5), (0, 6, 5), (1, 0, 0), (1, 0, 3), (1, 0, 4), (1, 0, 7), (2, 0, 6), (2, 1, 0), (2, 1, 3), (2, 1, 4), (2, 1, 7), (2, 3, 1), (2, 3, 5), (2, 3, 6), (2, 4, 0), (2, 4, 3), (2, 4, 4), (2, 4, 7), (2, 5, 1), (2, 5, 5), (2, 5, 6), (2, 6, 0), (2, 6, 3), (2, 6, 4), (2, 6, 7), (3, 0, 3), (3, 0, 7), (3, 3, 3), (3, 3, 7), (3, 5, 3), (3, 5, 7)]⟩
private theorem ok_73 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_73 = true := by decide

private def c_74 : BB4Cert := H 20
private theorem ok_74 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_74 = true := by decide

private def c_75 : BB4Cert := R 0 14 0
private theorem ok_75 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 0), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_75 = true := by decide

private def c_76 : BB4Cert := R 5 7 1
private theorem ok_76 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_76 = true := by decide

private def c_77 : BB4Cert := R 7 5 0
private theorem ok_77 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_77 = true := by decide

private def c_78 : BB4Cert := R 3 9 1
private theorem ok_78 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_78 = true := by decide

private def c_79 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_79 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_79 = true := by decide

private def c_80 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_80 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 1), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_80 = true := by decide

private def c_81 : BB4Cert := R 7 7 1
private theorem ok_81 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_81 = true := by decide

private def c_82 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (2, 2), (4, 5), (0, 1), (2, 6), (4, 5)], [(0, 0, 0), (0, 0, 4), (0, 1, 5), (0, 4, 5), (0, 6, 5), (1, 0, 0), (1, 0, 3), (1, 0, 4), (1, 0, 6), (2, 1, 0), (2, 1, 3), (2, 1, 4), (2, 1, 6), (2, 3, 1), (2, 3, 5), (2, 4, 0), (2, 4, 3), (2, 4, 4), (2, 4, 6), (2, 5, 1), (2, 5, 5), (2, 6, 0), (2, 6, 3), (2, 6, 4), (2, 6, 6), (3, 0, 3), (3, 0, 6), (3, 3, 3), (3, 3, 6), (3, 5, 3), (3, 5, 6)]⟩
private theorem ok_82 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_82 = true := by decide

private def c_83 : BB4Cert := R 0 14 0
private theorem ok_83 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 0), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_83 = true := by decide

private def c_84 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_84 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_84 = true := by decide

private def c_85 : BB4Cert := R 7 5 0
private theorem ok_85 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_85 = true := by decide

private def c_86 : BB4Cert := C 10 2
private theorem ok_86 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_86 = true := by decide

private def c_87 : BB4Cert := N 11 [c_71, c_72, c_73, c_74, c_75, c_76, c_77, c_78, c_79, c_80, c_81, c_82, c_83, c_84, c_85, c_86]
private theorem ok_87 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_87 = true := by
  unfold c_87
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_71 (verifyBB4Children_cons ok_72 (verifyBB4Children_cons ok_73 (verifyBB4Children_cons ok_74 (verifyBB4Children_cons ok_75 (verifyBB4Children_cons ok_76 (verifyBB4Children_cons ok_77 (verifyBB4Children_cons ok_78 (verifyBB4Children_cons ok_79 (verifyBB4Children_cons ok_80 (verifyBB4Children_cons ok_81 (verifyBB4Children_cons ok_82 (verifyBB4Children_cons ok_83 (verifyBB4Children_cons ok_84 (verifyBB4Children_cons ok_85 (verifyBB4Children_cons ok_86 (verifyBB4Children_nil)))))))))))))))))

private def c_88 : BB4Cert := N 9 [L 0 11 3, H 13, H 11, H 15, R 0 11 0, H 13, H 11, H 15, L 4 7 3, L 5 5 2, H 14, L 3 7 2, R 0 11 0, L 5 7 2, H 11, C 8 2]
private theorem ok_88 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 1 3), none, some (tr4 1 0 0)⟩ 3 false c_88 = true := by decide

private def c_89 : BB4Cert := N 7 [c_41, c_42, c_43, c_44, c_45, c_46, c_63, c_64, c_65, c_66, c_67, c_68, c_69, c_70, c_87, c_88]
private theorem ok_89 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_89 = true := by
  unfold c_89
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_63 (verifyBB4Children_cons ok_64 (verifyBB4Children_cons ok_65 (verifyBB4Children_cons ok_66 (verifyBB4Children_cons ok_67 (verifyBB4Children_cons ok_68 (verifyBB4Children_cons ok_69 (verifyBB4Children_cons ok_70 (verifyBB4Children_cons ok_87 (verifyBB4Children_cons ok_88 (verifyBB4Children_nil)))))))))))))))))

private def c_90 : BB4Cert := N 7 [N 10 [H 11, L 5 6 1, L 6 6 1, L 3 8 1, H 11, L 2 10 1, H 20, L 2 12 1, H 11, L 5 6 1, L 6 6 1, L 3 8 1, H 11, C 10 2, H 15, H 12], L 1 7 2, L 6 2 1, L 7 1 1, N 8 [H 11, L 1 8 2, L 6 3 1, C 4 6, C 0 11, C 5 4, H 9, C 3 6, L 4 5 2, H 10, L 6 3 1, C 7 2, R 8 13 0, H 10, H 9, C 8 2], L 5 3 1, N 8 [H 12, L 1 8 2, L 6 3 1, C 6 4, H 9, C 5 4, C 10 3, C 3 6, L 4 5 2, L 5 6 1, L 6 3 1, C 7 2, H 9, C 8 2, H 13, H 10], L 3 5 1, L 4 4 2, N 9 [H 10, L 5 5 1, L 6 5 1, L 3 7 1, H 10, L 2 9 1, R 11 5 0, L 2 11 1, H 10, L 5 5 1, L 6 5 1, L 3 7 1, H 10, C 9 2, H 15, H 11], L 6 2 1, L 7 1 1, N 8 [L 0 10 3, L 5 4 1, H 9, L 3 6 1, R 0 11 1, L 2 8 1, H 9, L 2 10 1, L 4 6 2, L 5 4 1, H 9, L 3 6 1, R 8 13 0, H 10, H 9, C 8 2], N 9 [H 13, L 1 9 2, L 6 4 1, H 14, H 10, L 5 5 1, C 11 5, L 3 7 1, L 4 6 2, L 5 7 1, L 6 4 1, L 7 3 2, H 10, C 8 2, H 15, H 11], N 8 [H 9, L 5 4 1, L 6 4 1, L 3 6 1, H 9, L 2 8 1, R 10 3 0, L 2 10 1, H 9, L 5 4 1, L 6 4 1, L 3 6 1, H 9, C 8 2, H 13, H 10], N 9 [H 12, L 1 9 2, L 6 4 1, L 3 11 1, C 0 13, L 5 5 1, H 10, L 3 7 1, L 4 6 2, H 11, L 6 4 1, L 7 3 2, R 9 13 0, H 11, H 10, C 8 2]]
private theorem ok_90 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_90 = true := by decide

private def c_91 : BB4Cert := N 6 [N 9 [H 10, L 5 5 1, L 6 6 2, L 3 7 1, H 10, H 12, H 18, H 14, H 10, L 5 5 1, L 6 6 2, L 3 7 1, H 10, H 12, H 13, H 11], L 1 6 2, L 6 2 1, L 6 1 1, N 7 [H 10, L 1 7 2, L 6 3 2, C 0 14, C 0 9, C 1 10, H 8, C 0 14, C 4 4, H 9, L 6 3 2, C 6 2, R 0 9 0, C 3 6, H 8, C 7 2], C 5 2, N 7 [H 11, L 1 7 2, L 6 3 2, C 6 4, H 8, C 1 10, C 8 3, C 11 4, C 4 4, L 5 5 1, L 6 3 2, C 6 2, H 8, C 3 6, H 11, H 9], C 3 4, L 4 3 2, N 8 [H 9, L 5 4 1, L 6 5 1, L 3 6 1, H 9, L 5 6 1, R 9 5 0, L 5 8 1, H 9, L 5 4 1, L 6 5 1, L 3 6 1, H 9, H 11, H 13, H 10], L 6 2 1, L 6 1 1, N 7 [L 0 9 3, L 5 3 1, H 8, L 3 5 1, R 0 9 0, R 1 10 1, H 8, R 0 14 0, L 4 5 2, L 5 3 1, H 8, L 3 5 1, R 0 9 0, L 3 9 2, H 8, C 7 2], L 3 5 1, N 7 [H 8, L 5 3 1, L 6 4 2, L 3 5 1, H 8, R 1 10 1, R 8 3 0, R 2 12 2, H 8, L 5 3 1, L 6 4 2, L 3 5 1, H 8, H 10, H 11, H 9], N 8 [H 11, L 1 8 2, L 6 4 2, L 3 10 1, C 0 11, C 5 4, H 9, C 3 6, L 4 5 2, H 10, L 6 4 2, L 6 3 2, R 0 11 0, L 3 7 1, H 9, C 7 2]]
private theorem ok_91 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_91 = true := by decide

private def c_92 : BB4Cert := N 6 [C 0 8, R 0 8 0, N 7 [C 0 8, C 1 7, H 9, H 8, C 0 8, C 1 7, H 9, H 8, R 0 10 0, C 5 5, H 9, H 8, R 0 8 0, H 13, C 2 6, H 8], R 0 10 0, R 0 7 0, R 1 6 1, N 8 [H 14, R 0 12 0, H 9, R 0 14 0, R 6 3 0, R 0 10 0, H 9, R 0 12 0, H 10, H 11, H 9, H 13, R 6 3 0, R 0 10 0, H 9, H 11], N 7 [R 0 8 0, C 3 9, C 2 6, R 0 12 0, R 0 8 0, R 1 7 1, H 10, R 7 1 0, R 0 10 0, H 9, R 0 16 0, R 0 16 0, R 0 8 0, R 3 9 1, R 2 6 2, R 7 1 0], C 4 4, C 5 2, N 7 [H 13, L 1 7 2, H 9, H 8, H 10, R 0 9 0, H 10, R 0 11 0, C 4 4, L 5 5 2, H 9, H 8, C 6 2, R 0 9 0, H 13, H 11], C 3 4, R 0 7 0, R 5 6 0, N 10 [C 6 12, R 0 14 0, H 13, R 0 16 0, R 2 10 2, R 0 12 0, H 13, R 0 14 0, C 9 2, R 5 9 0, H 13, C 8 8, R 6 5 1, R 0 12 0, R 7 5 2, H 14], N 7 [C 6 2, R 0 9 0, H 8, C 8 2, R 0 8 0, R 1 7 1, H 10, R 7 1 0, C 8 2, R 5 3 0, H 8, C 8 2, R 0 8 0, C 10 2, C 9 2, R 7 1 0]]
private theorem ok_92 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_92 = true := by decide

private def c_93 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (6, 7), (2, 8), (9, 10), (2, 2), (11, 12), (6, 7), (2, 8), (6, 7), (2, 8)], [(0, 0, 0), (0, 0, 4), (0, 0, 7), (0, 0, 9), (0, 0, 11), (0, 1, 5), (0, 1, 10), (0, 1, 12), (0, 3, 7), (0, 4, 5), (0, 4, 10), (0, 4, 12), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 0, 8), (1, 1, 1), (1, 1, 5), (1, 1, 10), (1, 1, 12), (1, 3, 0), (1, 3, 3), (1, 3, 6), (1, 3, 8), (1, 4, 1), (1, 4, 5), (1, 4, 10), (1, 4, 12), (2, 1, 0), (2, 1, 4), (2, 1, 9), (2, 1, 11), (2, 4, 0), (2, 4, 4), (2, 4, 9), (2, 4, 11), (3, 0, 3), (3, 0, 8), (3, 3, 3), (3, 3, 8)]⟩
private theorem ok_93 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_93 = true := by decide

private def c_94 : BB4Cert := N 13 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, R 6 11 1, H 17, L 25 21 1, C 7 8, R 5 22 0, H 16, R 5 26 0, C 10 4, R 5 10 0, H 17, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, R 6 9 1, R 6 8 1, R 8 7 3, H 19]
private theorem ok_94 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 1), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_94 = true := by decide

private def c_95 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (6, 7), (2, 8), (9, 10), (2, 2), (4, 5), (6, 7), (2, 8)], [(0, 0, 0), (0, 0, 4), (0, 0, 9), (0, 1, 5), (0, 1, 10), (0, 4, 5), (0, 4, 10), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 0, 8), (1, 1, 1), (1, 1, 5), (1, 1, 10), (1, 3, 0), (1, 3, 3), (1, 3, 6), (1, 3, 8), (1, 4, 1), (1, 4, 5), (1, 4, 10), (2, 0, 7), (2, 1, 0), (2, 1, 4), (2, 1, 9), (2, 3, 7), (2, 4, 0), (2, 4, 4), (2, 4, 9), (3, 0, 3), (3, 0, 8), (3, 3, 3), (3, 3, 8)]⟩
private theorem ok_95 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 0), none, some (tr4 1 0 0)⟩ 3 false c_95 = true := by decide

private def c_96 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 7)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (4, 4), (8, 9), (10, 11), (12, 13), (4, 14), (4, 15), (16, 17), (4, 4), (4, 4), (18, 4), (4, 4), (19, 20), (21, 22), (4, 4), (23, 24), (4, 25), (4, 26), (27, 28), (4, 4), (4, 4), (29, 4), (4, 4), (19, 20), (21, 22), (4, 4)], [(0, 0, 0), (0, 0, 6), (0, 0, 18), (0, 0, 29), (0, 1, 7), (0, 1, 17), (0, 1, 28), (0, 4, 7), (0, 4, 17), (0, 4, 28), (0, 6, 7), (0, 6, 17), (0, 6, 28), (0, 8, 7), (0, 8, 17), (0, 8, 28), (1, 0, 0), (1, 0, 3), (1, 0, 12), (1, 0, 14), (1, 0, 23), (1, 0, 25), (1, 1, 1), (1, 1, 9), (1, 1, 13), (1, 1, 20), (1, 1, 24), (1, 3, 0), (1, 3, 5), (1, 3, 6), (1, 3, 8), (1, 3, 15), (1, 3, 16), (1, 3, 19), (1, 3, 26), (1, 3, 27), (1, 4, 1), (1, 4, 2), (1, 4, 9), (1, 4, 10), (1, 4, 13), (1, 4, 20), (1, 4, 21), (1, 4, 24), (1, 5, 0), (1, 5, 5), (1, 5, 6), (1, 5, 8), (1, 5, 15), (1, 5, 16), (1, 5, 19), (1, 5, 26), (1, 5, 27), (1, 6, 1), (1, 6, 2), (1, 6, 9), (1, 6, 10), (1, 6, 13), (1, 6, 20), (1, 6, 21), (1, 6, 24), (1, 7, 0), (1, 7, 5), (1, 7, 6), (1, 7, 8), (1, 7, 15), (1, 7, 16), (1, 7, 19), (1, 7, 26), (1, 7, 27), (1, 8, 1), (1, 8, 2), (1, 8, 9), (1, 8, 10), (1, 8, 13), (1, 8, 20), (1, 8, 21), (1, 8, 24), (2, 0, 9), (2, 0, 20), (2, 1, 0), (2, 1, 8), (2, 1, 19), (2, 3, 9), (2, 3, 20), (2, 4, 0), (2, 4, 3), (2, 4, 6), (2, 4, 11), (2, 4, 16), (2, 4, 22), (2, 4, 27), (2, 5, 1), (2, 5, 7), (2, 5, 9), (2, 5, 17), (2, 5, 20), (2, 5, 28), (2, 6, 0), (2, 6, 3), (2, 6, 6), (2, 6, 11), (2, 6, 16), (2, 6, 22), (2, 6, 27), (2, 7, 1), (2, 7, 7), (2, 7, 9), (2, 7, 17), (2, 7, 20), (2, 7, 28), (2, 8, 0), (2, 8, 3), (2, 8, 6), (2, 8, 11), (2, 8, 16), (2, 8, 22), (2, 8, 27), (3, 0, 3), (3, 0, 14), (3, 0, 25), (3, 3, 3), (3, 3, 11), (3, 3, 22), (3, 5, 3), (3, 5, 11), (3, 5, 22), (3, 7, 3), (3, 7, 11), (3, 7, 22)]⟩
private theorem ok_96 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 1), none, some (tr4 1 0 0)⟩ 3 false c_96 = true := by decide

private def c_97 : BB4Cert := H 13
private theorem ok_97 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 2), none, some (tr4 1 0 0)⟩ 3 false c_97 = true := by decide

private def c_98 : BB4Cert := H 12
private theorem ok_98 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 3), none, some (tr4 1 0 0)⟩ 3 false c_98 = true := by decide

private def c_99 : BB4Cert := C 4 8
private theorem ok_99 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 0), none, some (tr4 1 0 0)⟩ 3 false c_99 = true := by decide

private def c_100 : BB4Cert := G ⟨5, [0, 1, 2, 3, 5, 7, 11, 13, 14, 22, 27, 29], [0, 1, 3, 6, 7, 12, 13, 22, 23, 27], [(0, 0, 0), (0, 0, 6), (0, 0, 22), (0, 1, 7), (0, 1, 23), (0, 2, 7), (0, 2, 23), (0, 14, 7), (0, 14, 23), (0, 22, 7), (0, 22, 23), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 0, 22), (1, 0, 27), (1, 1, 1), (1, 1, 13), (1, 2, 1), (1, 2, 13), (1, 3, 0), (1, 3, 6), (1, 3, 22), (1, 5, 0), (1, 5, 6), (1, 5, 22), (1, 13, 0), (1, 13, 6), (1, 13, 22), (1, 14, 1), (1, 14, 13), (1, 22, 1), (1, 22, 13), (1, 29, 0), (1, 29, 6), (1, 29, 22), (2, 0, 13), (2, 1, 0), (2, 1, 3), (2, 1, 12), (2, 1, 27), (2, 7, 0), (2, 7, 3), (2, 7, 12), (2, 7, 27), (2, 11, 0), (2, 11, 3), (2, 11, 12), (2, 11, 27), (2, 27, 0), (2, 27, 3), (2, 27, 12), (2, 27, 27), (3, 0, 3), (3, 0, 27), (3, 3, 3), (3, 3, 27), (3, 5, 3), (3, 5, 27), (3, 13, 3), (3, 13, 27), (3, 29, 3), (3, 29, 27)]⟩
private theorem ok_100 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 1), none, some (tr4 1 0 0)⟩ 3 false c_100 = true := by decide

private def c_101 : BB4Cert := H 13
private theorem ok_101 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 2), none, some (tr4 1 0 0)⟩ 3 false c_101 = true := by decide

private def c_102 : BB4Cert := H 12
private theorem ok_102 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 3), none, some (tr4 1 0 0)⟩ 3 false c_102 = true := by decide

private def c_103 : BB4Cert := C 10 6
private theorem ok_103 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 0), none, some (tr4 1 0 0)⟩ 3 false c_103 = true := by decide

private def c_104 : BB4Cert := R 13 12 1
private theorem ok_104 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 1), none, some (tr4 1 0 0)⟩ 3 false c_104 = true := by decide

private def c_105 : BB4Cert := H 13
private theorem ok_105 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), none, some (tr4 1 0 0)⟩ 3 false c_105 = true := by decide

private def c_106 : BB4Cert := H 12
private theorem ok_106 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_106 = true := by decide

private def c_107 : BB4Cert := R 4 8 0
private theorem ok_107 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 0 0)⟩ 3 false c_107 = true := by decide

private def c_108 : BB4Cert := R 6 8 1
private theorem ok_108 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_108 = true := by decide

private def c_109 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 6), (2, 7), (2, 2), (8, 9), (2, 6), (2, 7)], [(0, 0, 0), (0, 0, 4), (0, 0, 8), (0, 1, 5), (0, 1, 9), (0, 4, 5), (0, 4, 9), (1, 0, 0), (1, 0, 3), (1, 0, 7), (1, 1, 1), (1, 1, 5), (1, 1, 9), (1, 3, 0), (1, 3, 3), (1, 3, 7), (1, 4, 1), (1, 4, 5), (1, 4, 9), (2, 0, 6), (2, 1, 0), (2, 1, 4), (2, 1, 8), (2, 3, 6), (2, 4, 0), (2, 4, 4), (2, 4, 8), (3, 0, 3), (3, 0, 7), (3, 3, 3), (3, 3, 7)]⟩
private theorem ok_109 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_109 = true := by decide

private def c_110 : BB4Cert := H 12
private theorem ok_110 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 3), none, some (tr4 1 0 0)⟩ 3 false c_110 = true := by decide

private def c_111 : BB4Cert := N 11 [c_95, c_96, c_97, c_98, c_99, c_100, c_101, c_102, c_103, c_104, c_105, c_106, c_107, c_108, c_109, c_110]
private theorem ok_111 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_111 = true := by
  unfold c_111
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_95 (verifyBB4Children_cons ok_96 (verifyBB4Children_cons ok_97 (verifyBB4Children_cons ok_98 (verifyBB4Children_cons ok_99 (verifyBB4Children_cons ok_100 (verifyBB4Children_cons ok_101 (verifyBB4Children_cons ok_102 (verifyBB4Children_cons ok_103 (verifyBB4Children_cons ok_104 (verifyBB4Children_cons ok_105 (verifyBB4Children_cons ok_106 (verifyBB4Children_cons ok_107 (verifyBB4Children_cons ok_108 (verifyBB4Children_cons ok_109 (verifyBB4Children_cons ok_110 (verifyBB4Children_nil)))))))))))))))))

private def c_112 : BB4Cert := H 24
private theorem ok_112 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 0), none, some (tr4 1 0 0)⟩ 3 false c_112 = true := by decide

private def c_113 : BB4Cert := H 26
private theorem ok_113 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 1), none, some (tr4 1 0 0)⟩ 3 false c_113 = true := by decide

private def c_114 : BB4Cert := H 19
private theorem ok_114 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 2), none, some (tr4 1 0 0)⟩ 3 false c_114 = true := by decide

private def c_115 : BB4Cert := H 18
private theorem ok_115 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 3), none, some (tr4 1 0 0)⟩ 3 false c_115 = true := by decide

private def c_116 : BB4Cert := H 17
private theorem ok_116 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 0), none, some (tr4 1 0 0)⟩ 3 false c_116 = true := by decide

private def c_117 : BB4Cert := H 21
private theorem ok_117 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 1), none, some (tr4 1 0 0)⟩ 3 false c_117 = true := by decide

private def c_118 : BB4Cert := H 18
private theorem ok_118 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 2), none, some (tr4 1 0 0)⟩ 3 false c_118 = true := by decide

private def c_119 : BB4Cert := H 23
private theorem ok_119 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 3), none, some (tr4 1 0 0)⟩ 3 false c_119 = true := by decide

private def c_120 : BB4Cert := C 10 6
private theorem ok_120 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 0), none, some (tr4 1 0 0)⟩ 3 false c_120 = true := by decide

private def c_121 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 6), (2, 2), (7, 8), (2, 6), (2, 2)], [(0, 0, 0), (0, 0, 4), (0, 0, 7), (0, 1, 5), (0, 1, 8), (0, 4, 5), (0, 4, 8), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 1, 7), (1, 1, 8), (1, 3, 0), (1, 3, 3), (1, 3, 6), (1, 4, 1), (1, 4, 4), (1, 4, 5), (1, 4, 7), (1, 4, 8), (1, 5, 0), (1, 5, 3), (1, 5, 6), (2, 1, 0), (2, 3, 3), (2, 3, 6), (2, 4, 0), (2, 5, 3), (2, 5, 6), (3, 0, 3), (3, 0, 6), (3, 3, 3), (3, 3, 6), (3, 5, 3), (3, 5, 6)]⟩
private theorem ok_121 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 1), none, some (tr4 1 0 0)⟩ 3 false c_121 = true := by decide

private def c_122 : BB4Cert := H 19
private theorem ok_122 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), none, some (tr4 1 0 0)⟩ 3 false c_122 = true := by decide

private def c_123 : BB4Cert := H 18
private theorem ok_123 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_123 = true := by decide

private def c_124 : BB4Cert := R 0 24 0
private theorem ok_124 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 0 0)⟩ 3 false c_124 = true := by decide

private def c_125 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 6), (2, 2), (7, 8), (2, 9), (2, 2), (7, 8)], [(0, 0, 0), (0, 0, 4), (0, 0, 7), (0, 1, 5), (0, 1, 8), (0, 4, 5), (0, 4, 8), (0, 6, 5), (0, 6, 8), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 0, 9), (1, 1, 1), (1, 1, 4), (1, 1, 7), (1, 3, 0), (1, 4, 1), (1, 4, 4), (1, 4, 7), (1, 5, 0), (1, 6, 1), (1, 6, 4), (1, 6, 7), (1, 7, 0), (2, 1, 0), (2, 3, 3), (2, 3, 6), (2, 3, 9), (2, 4, 0), (2, 5, 3), (2, 5, 6), (2, 5, 9), (2, 6, 0), (2, 7, 3), (2, 7, 6), (2, 7, 9), (3, 0, 3), (3, 0, 6), (3, 0, 9), (3, 3, 3), (3, 3, 6), (3, 3, 9), (3, 5, 3), (3, 5, 6), (3, 5, 9), (3, 7, 3), (3, 7, 6), (3, 7, 9)]⟩
private theorem ok_125 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_125 = true := by decide

private def c_126 : BB4Cert := H 22
private theorem ok_126 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_126 = true := by decide

private def c_127 : BB4Cert := H 20
private theorem ok_127 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 3), none, some (tr4 1 0 0)⟩ 3 false c_127 = true := by decide

private def c_128 : BB4Cert := N 15 [c_112, c_113, c_114, c_115, c_116, c_117, c_118, c_119, c_120, c_121, c_122, c_123, c_124, c_125, c_126, c_127]
private theorem ok_128 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_128 = true := by
  unfold c_128
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_112 (verifyBB4Children_cons ok_113 (verifyBB4Children_cons ok_114 (verifyBB4Children_cons ok_115 (verifyBB4Children_cons ok_116 (verifyBB4Children_cons ok_117 (verifyBB4Children_cons ok_118 (verifyBB4Children_cons ok_119 (verifyBB4Children_cons ok_120 (verifyBB4Children_cons ok_121 (verifyBB4Children_cons ok_122 (verifyBB4Children_cons ok_123 (verifyBB4Children_cons ok_124 (verifyBB4Children_cons ok_125 (verifyBB4Children_cons ok_126 (verifyBB4Children_cons ok_127 (verifyBB4Children_nil)))))))))))))))))

private def c_129 : BB4Cert := R 0 13 0
private theorem ok_129 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_129 = true := by decide

private def c_130 : BB4Cert := R 5 6 0
private theorem ok_130 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_130 = true := by decide

private def c_131 : BB4Cert := N 11 [H 17, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 3), (3, 1, 3), (3, 2, 3), (3, 3, 3)]⟩, H 23, H 12, H 14, R 6 6 0, H 14, R 6 8 0, R 4 8 0, R 5 10 0, F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 5)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (7, 8), (2, 2), (2, 6)], [(0, 0, 0), (0, 0, 4), (0, 0, 7), (0, 1, 5), (0, 1, 8), (0, 5, 5), (0, 5, 8), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 1, 1), (1, 1, 5), (1, 1, 8), (1, 3, 0), (1, 3, 3), (1, 3, 6), (1, 5, 1), (1, 5, 5), (1, 5, 8), (1, 7, 0), (1, 7, 3), (1, 7, 6), (2, 1, 0), (2, 1, 4), (2, 1, 7), (2, 2, 3), (2, 2, 6), (2, 5, 0), (2, 5, 4), (2, 5, 7), (2, 6, 3), (2, 6, 6), (3, 0, 3), (3, 0, 6), (3, 3, 3), (3, 3, 6), (3, 7, 3), (3, 7, 6)]⟩, H 12, H 14, R 6 6 0, R 8 5 2, H 15]
private theorem ok_131 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_131 = true := by decide

private def c_132 : BB4Cert := R 3 8 1
private theorem ok_132 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_132 = true := by decide

private def c_133 : BB4Cert := G ⟨3, [0, 1, 3, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 1, 7), (0, 3, 7), (0, 7, 7), (1, 0, 0), (1, 0, 3), (1, 0, 7), (1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 3, 0), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 1, 0), (2, 7, 0), (3, 0, 3), (3, 3, 3), (3, 7, 3)]⟩
private theorem ok_133 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_133 = true := by decide

private def c_134 : BB4Cert := R 5 8 0
private theorem ok_134 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 1), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_134 = true := by decide

private def c_135 : BB4Cert := N 11 [H 17, R 20 15 2, H 13, H 12, H 14, R 5 8 0, H 16, R 5 10 0, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (7, 8), (2, 2), (2, 6)], [(0, 0, 0), (0, 0, 4), (0, 0, 7), (0, 1, 5), (0, 1, 8), (0, 4, 5), (0, 4, 8), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 1, 1), (1, 1, 5), (1, 1, 8), (1, 3, 0), (1, 3, 3), (1, 3, 6), (1, 4, 1), (1, 4, 5), (1, 4, 8), (2, 0, 6), (2, 1, 0), (2, 3, 6), (2, 4, 0), (3, 0, 3), (3, 3, 3)]⟩, R 13 10 1, H 13, H 12, C 10 2, R 5 8 0, R 8 7 3, H 15]
private theorem ok_135 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_135 = true := by decide

private def c_136 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (7, 8), (2, 2), (2, 6)], [(0, 0, 0), (0, 0, 4), (0, 0, 7), (0, 1, 5), (0, 1, 8), (0, 4, 5), (0, 4, 8), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 1, 1), (1, 1, 5), (1, 1, 8), (1, 3, 0), (1, 3, 3), (1, 3, 6), (1, 4, 1), (1, 4, 5), (1, 4, 8), (2, 1, 0), (2, 4, 0), (3, 0, 3), (3, 0, 6), (3, 3, 3), (3, 3, 6)]⟩
private theorem ok_136 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_136 = true := by decide

private def c_137 : BB4Cert := R 0 13 0
private theorem ok_137 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_137 = true := by decide

private def c_138 : BB4Cert := R 5 6 0
private theorem ok_138 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_138 = true := by decide

private def c_139 : BB4Cert := N 11 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, R 6 9 0, H 15, C 11 16, R 2 11 2, R 6 6 0, H 14, R 6 8 0, C 10 2, R 5 8 0, H 15, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, R 8 5 2, R 6 6 0, R 8 5 2, H 15]
private theorem ok_139 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_139 = true := by decide

private def c_140 : BB4Cert := C 9 2
private theorem ok_140 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_140 = true := by decide

private def c_141 : BB4Cert := N 10 [c_93, c_94, c_111, c_128, c_129, c_130, c_131, c_132, c_133, c_134, c_135, c_136, c_137, c_138, c_139, c_140]
private theorem ok_141 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_141 = true := by
  unfold c_141
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_93 (verifyBB4Children_cons ok_94 (verifyBB4Children_cons ok_111 (verifyBB4Children_cons ok_128 (verifyBB4Children_cons ok_129 (verifyBB4Children_cons ok_130 (verifyBB4Children_cons ok_131 (verifyBB4Children_cons ok_132 (verifyBB4Children_cons ok_133 (verifyBB4Children_cons ok_134 (verifyBB4Children_cons ok_135 (verifyBB4Children_cons ok_136 (verifyBB4Children_cons ok_137 (verifyBB4Children_cons ok_138 (verifyBB4Children_cons ok_139 (verifyBB4Children_cons ok_140 (verifyBB4Children_nil)))))))))))))))))

private def c_142 : BB4Cert := N 7 [C 0 8, C 1 7, H 9, H 8, C 0 8, C 1 7, H 9, H 8, C 2 8, C 6 3, H 9, H 8, R 0 8 0, R 5 7 0, C 2 6, H 8]
private theorem ok_142 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 0 0 0), none, some (tr4 1 0 0)⟩ 3 false c_142 = true := by decide

private def c_143 : BB4Cert := C 2 6
private theorem ok_143 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 0 0 1), none, some (tr4 1 0 0)⟩ 3 false c_143 = true := by decide

private def c_144 : BB4Cert := N 9 [C 6 6, L 1 9 2, L 8 2 1, L 9 1 1, H 10, C 2 9, C 7 3, C 2 11, C 4 6, L 6 5 1, L 8 2 1, L 9 1 1, H 10, H 13, C 6 4, H 11]
private theorem ok_144 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 0 0 2), none, some (tr4 1 0 0)⟩ 3 false c_144 = true := by decide

private def c_145 : BB4Cert := C 2 8
private theorem ok_145 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 0 0 3), none, some (tr4 1 0 0)⟩ 3 false c_145 = true := by decide

private def c_146 : BB4Cert := R 0 7 0
private theorem ok_146 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 0 1 0), none, some (tr4 1 0 0)⟩ 3 false c_146 = true := by decide

private def c_147 : BB4Cert := R 1 6 1
private theorem ok_147 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 0 1 1), none, some (tr4 1 0 0)⟩ 3 false c_147 = true := by decide

private def c_148 : BB4Cert := N 8 [H 9, H 21, L 10 2 1, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 2, 1), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, H 9, R 2 8 2, R 6 3 0, R 2 10 2, H 9, R 10 5 0, L 12 2 1, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 2, 1), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 2, 2), (3, 2, 3)]⟩, H 9, H 12, R 6 3 0, H 10]
private theorem ok_148 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 0 1 2), none, some (tr4 1 0 0)⟩ 3 false c_148 = true := by decide

private def c_149 : BB4Cert := N 7 [R 0 8 0, H 11, C 2 6, C 2 10, R 0 8 0, R 1 7 1, R 6 4 0, R 7 1 0, R 2 8 2, R 6 3 0, R 2 14 2, R 2 14 2, R 0 8 0, H 11, R 2 6 2, R 7 1 0]
private theorem ok_149 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 0 1 3), none, some (tr4 1 0 0)⟩ 3 false c_149 = true := by decide

private def c_150 : BB4Cert := N 7 [C 6 4, L 1 7 2, H 9, H 8, C 0 9, C 2 7, C 2 9, C 2 9, C 4 4, L 6 3 1, H 9, H 8, R 0 9 0, R 5 7 0, C 6 2, C 7 2]
private theorem ok_150 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 0), none, some (tr4 1 0 0)⟩ 3 false c_150 = true := by decide

private def c_151 : BB4Cert := C 5 2
private theorem ok_151 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 1), none, some (tr4 1 0 0)⟩ 3 false c_151 = true := by decide

private def c_152 : BB4Cert := N 9 [L 6 6 1, L 1 9 2, L 8 2 1, L 9 1 1, H 10, L 5 5 2, L 7 3 1, L 3 7 2, L 4 6 3, L 6 5 1, L 8 2 1, L 9 1 1, H 10, L 6 6 1, L 6 4 1, H 11]
private theorem ok_152 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 2), none, some (tr4 1 0 0)⟩ 3 false c_152 = true := by decide

private def c_153 : BB4Cert := C 3 4
private theorem ok_153 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_153 = true := by decide

private def c_154 : BB4Cert := R 0 7 0
private theorem ok_154 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 0), none, some (tr4 1 0 0)⟩ 3 false c_154 = true := by decide

private def c_155 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_155 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_155 = true := by decide

private def c_156 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_156 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_156 = true := by decide

private def c_157 : BB4Cert := R 8 7 3
private theorem ok_157 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_157 = true := by decide

private def c_158 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 6), (2, 3), (4, 5)], [(0, 0, 0), (0, 0, 4), (0, 1, 5), (0, 4, 5), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 3, 0), (1, 3, 3), (1, 3, 6), (2, 1, 0), (2, 1, 1), (2, 1, 4), (2, 1, 5), (2, 4, 0), (2, 4, 1), (2, 4, 4), (2, 4, 5), (3, 0, 3), (3, 0, 6), (3, 3, 3), (3, 3, 6)]⟩
private theorem ok_158 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_158 = true := by decide

private def c_159 : BB4Cert := R 0 13 0
private theorem ok_159 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 0), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_159 = true := by decide

private def c_160 : BB4Cert := R 5 6 0
private theorem ok_160 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_160 = true := by decide

private def c_161 : BB4Cert := R 8 5 2
private theorem ok_161 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_161 = true := by decide

private def c_162 : BB4Cert := R 3 8 1
private theorem ok_162 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_162 = true := by decide

private def c_163 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩
private theorem ok_163 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_163 = true := by decide

private def c_164 : BB4Cert := R 5 8 0
private theorem ok_164 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_164 = true := by decide

private def c_165 : BB4Cert := R 8 7 3
private theorem ok_165 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_165 = true := by decide

private def c_166 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (4, 5)], [(0, 0, 0), (0, 0, 4), (0, 1, 5), (0, 4, 5), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 3, 0), (1, 3, 3), (1, 3, 6), (2, 1, 0), (2, 1, 1), (2, 1, 5), (2, 4, 0), (2, 4, 1), (2, 4, 5), (3, 0, 3), (3, 0, 6), (3, 3, 3), (3, 3, 6)]⟩
private theorem ok_166 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_166 = true := by decide

private def c_167 : BB4Cert := R 0 13 0
private theorem ok_167 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 0), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_167 = true := by decide

private def c_168 : BB4Cert := R 5 6 0
private theorem ok_168 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_168 = true := by decide

private def c_169 : BB4Cert := R 8 5 2
private theorem ok_169 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_169 = true := by decide

private def c_170 : BB4Cert := C 9 2
private theorem ok_170 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_170 = true := by decide

private def c_171 : BB4Cert := N 10 [c_155, c_156, c_157, c_158, c_159, c_160, c_161, c_162, c_163, c_164, c_165, c_166, c_167, c_168, c_169, c_170]
private theorem ok_171 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 1), none, some (tr4 1 0 0)⟩ 3 false c_171 = true := by
  unfold c_171
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_155 (verifyBB4Children_cons ok_156 (verifyBB4Children_cons ok_157 (verifyBB4Children_cons ok_158 (verifyBB4Children_cons ok_159 (verifyBB4Children_cons ok_160 (verifyBB4Children_cons ok_161 (verifyBB4Children_cons ok_162 (verifyBB4Children_cons ok_163 (verifyBB4Children_cons ok_164 (verifyBB4Children_cons ok_165 (verifyBB4Children_cons ok_166 (verifyBB4Children_cons ok_167 (verifyBB4Children_cons ok_168 (verifyBB4Children_cons ok_169 (verifyBB4Children_cons ok_170 (verifyBB4Children_nil)))))))))))))))))

private def c_172 : BB4Cert := N 9 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 11, H 10, C 0 12, C 5 5, C 6 5, C 3 7, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, R 11 7 0, H 11, H 10, R 0 12 0, R 5 5 0, R 6 5 1, C 8 2]
private theorem ok_172 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 2), none, some (tr4 1 0 0)⟩ 3 false c_172 = true := by decide

private def c_173 : BB4Cert := N 7 [H 8, H 11, C 6 2, H 9, R 0 8 0, R 1 7 1, R 6 4 0, R 7 1 0, H 8, R 5 3 0, H 10, H 9, R 0 8 0, H 11, H 10, R 7 1 0]
private theorem ok_173 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 1 3), none, some (tr4 1 0 0)⟩ 3 false c_173 = true := by decide

private def c_174 : BB4Cert := N 6 [c_142, c_143, c_144, c_145, c_146, c_147, c_148, c_149, c_150, c_151, c_152, c_153, c_154, c_171, c_172, c_173]
private theorem ok_174 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_174 = true := by
  unfold c_174
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_142 (verifyBB4Children_cons ok_143 (verifyBB4Children_cons ok_144 (verifyBB4Children_cons ok_145 (verifyBB4Children_cons ok_146 (verifyBB4Children_cons ok_147 (verifyBB4Children_cons ok_148 (verifyBB4Children_cons ok_149 (verifyBB4Children_cons ok_150 (verifyBB4Children_cons ok_151 (verifyBB4Children_cons ok_152 (verifyBB4Children_cons ok_153 (verifyBB4Children_cons ok_154 (verifyBB4Children_cons ok_171 (verifyBB4Children_cons ok_172 (verifyBB4Children_cons ok_173 (verifyBB4Children_nil)))))))))))))))))

private def c_175 : BB4Cert := N 10 [C 0 12, H 12, H 13, H 14, R 0 11 0, R 1 10 1, H 12, H 11, C 7 4, C 5 6, H 13, C 3 8, R 0 11 0, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (2, 10), (8, 9), (2, 10), (11, 12), (13, 13), (6, 7), (8, 9), (2, 10), (13, 13)], [(0, 0, 0), (0, 0, 3), (0, 0, 4), (0, 0, 6), (0, 0, 9), (0, 0, 10), (0, 0, 11), (0, 1, 5), (0, 1, 7), (0, 1, 12), (0, 3, 3), (0, 3, 9), (0, 3, 10), (0, 4, 5), (0, 4, 7), (0, 4, 12), (1, 0, 0), (1, 0, 2), (1, 0, 3), (1, 0, 8), (1, 0, 10), (1, 3, 0), (1, 3, 2), (1, 3, 3), (1, 3, 8), (1, 3, 10), (2, 1, 0), (2, 1, 1), (2, 1, 4), (2, 1, 5), (2, 1, 6), (2, 1, 7), (2, 1, 11), (2, 1, 12), (2, 4, 0), (2, 4, 1), (2, 4, 4), (2, 4, 5), (2, 4, 6), (2, 4, 7), (2, 4, 11), (2, 4, 12), (3, 0, 3), (3, 0, 10), (3, 1, 1), (3, 1, 5), (3, 1, 7), (3, 1, 12), (3, 3, 3), (3, 3, 10), (3, 4, 1), (3, 4, 5), (3, 4, 7), (3, 4, 12)]⟩, G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 0, 6), (0, 0, 7), (0, 1, 1), (0, 1, 5), (0, 1, 7), (0, 3, 1), (0, 3, 5), (0, 3, 7), (0, 7, 1), (0, 7, 5), (0, 7, 7), (1, 0, 0), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 0, 6), (1, 0, 7), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4), (2, 1, 5), (2, 1, 6), (2, 1, 7), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 2), (2, 7, 3), (2, 7, 4), (2, 7, 5), (2, 7, 6), (2, 7, 7), (3, 0, 3), (3, 0, 7), (3, 1, 1), (3, 1, 3), (3, 1, 5), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, H 11]
private theorem ok_175 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_175 = true := by decide

private def c_176 : BB4Cert := L 1 7 2
private theorem ok_176 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 1), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_176 = true := by decide

private def c_177 : BB4Cert := N 9 [H 12, L 1 9 2, L 8 2 1, L 9 1 1, L 7 3 1, G ⟨4, [0, 1, 2, 5, 10], [0, 1, 2, 3, 4, 5, 6, 10, 11], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 11), (0, 1, 6), (0, 2, 3), (0, 2, 11), (0, 5, 6), (0, 10, 3), (0, 10, 11), (1, 0, 0), (1, 0, 3), (1, 0, 5), (1, 0, 11), (1, 2, 1), (1, 2, 3), (1, 2, 5), (1, 2, 11), (1, 10, 0), (1, 10, 1), (1, 10, 3), (1, 10, 5), (1, 10, 11), (2, 0, 4), (2, 1, 0), (2, 1, 4), (2, 5, 0), (2, 5, 4), (3, 0, 3), (3, 0, 10), (3, 0, 11), (3, 1, 1), (3, 1, 2), (3, 1, 5), (3, 1, 10), (3, 2, 3), (3, 2, 11), (3, 5, 0), (3, 5, 1), (3, 5, 2), (3, 5, 5), (3, 5, 10), (3, 10, 3), (3, 10, 11)]⟩, H 10, R 17 1 0, L 4 6 3, H 11, L 8 2 1, L 9 1 1, H 11, H 18, H 10, L 6 4 1]
private theorem ok_177 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_177 = true := by decide

private def c_178 : BB4Cert := N 8 [L 0 9 3, L 1 8 2, L 8 2 1, L 8 1 1, R 0 12 0, H 10, H 11, R 13 1 0, L 7 5 1, H 10, L 8 2 1, L 8 1 1, R 0 12 0, H 10, L 2 7 1, C 9 6]
private theorem ok_178 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_178 = true := by decide

private def c_179 : BB4Cert := C 0 9
private theorem ok_179 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 0), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_179 = true := by decide

private def c_180 : BB4Cert := N 9 [C 1 10, C 8 2, H 10, C 8 4, R 0 10 0, R 1 9 1, H 12, R 9 1 0, C 7 3, C 5 5, H 10, C 3 7, R 0 10 0, R 5 9 0, C 5 8, R 9 1 0]
private theorem ok_180 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_180 = true := by decide

private def c_181 : BB4Cert := N 8 [C 0 9, C 1 8, H 10, H 9, C 0 9, C 1 8, H 10, H 9, H 11, C 5 6, H 10, H 9, R 0 9 0, H 15, C 2 7, H 9]
private theorem ok_181 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_181 = true := by decide

private def c_182 : BB4Cert := N 11 [C 0 14, C 10 2, H 12, C 8 4, R 0 12 0, R 1 11 1, H 14, R 11 1 0, C 7 5, C 5 7, H 12, C 3 9, R 0 12 0, R 3 13 1, C 3 12, R 11 1 0]
private theorem ok_182 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_182 = true := by decide

private def c_183 : BB4Cert := C 4 4
private theorem ok_183 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_183 = true := by decide

private def c_184 : BB4Cert := N 9 [L 7 3 1, H 11, H 12, H 13, R 0 13 0, H 11, H 12, H 13, L 7 3 1, L 5 5 2, H 12, L 3 7 2, L 5 9 2, H 11, G ⟨3, [0, 1, 3, 7], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 1, 7), (0, 3, 7), (0, 7, 7), (1, 0, 0), (1, 0, 3), (1, 0, 6), (1, 0, 7), (1, 1, 7), (1, 3, 7), (1, 7, 7), (2, 1, 0), (2, 1, 3), (2, 1, 7), (2, 3, 1), (2, 3, 3), (2, 3, 7), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 7), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 3), (3, 3, 7), (3, 7, 3), (3, 7, 7)]⟩, L 5 7 2]
private theorem ok_184 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 1), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_184 = true := by decide

private def c_185 : BB4Cert := N 9 [H 12, L 1 9 2, L 8 2 1, L 9 1 1, L 7 3 1, L 5 5 2, H 10, L 3 7 2, L 4 6 3, H 11, L 8 2 1, L 9 1 1, H 11, H 13, H 10, L 6 4 1]
private theorem ok_185 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_185 = true := by decide

private def c_186 : BB4Cert := N 8 [H 11, L 1 8 2, L 8 2 1, L 8 1 1, C 7 2, C 5 4, H 9, C 3 6, L 4 5 3, H 10, L 8 2 1, L 8 1 1, L 3 7 2, L 3 9 2, H 9, L 6 3 1]
private theorem ok_186 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_186 = true := by decide

private def c_187 : BB4Cert := R 0 9 0
private theorem ok_187 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 0), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_187 = true := by decide

private def c_188 : BB4Cert := N 9 [R 5 10 0, C 8 2, H 10, C 6 4, R 0 10 0, R 1 9 1, H 12, R 9 1 0, R 7 3 0, R 5 5 0, H 10, R 5 7 0, R 0 10 0, R 5 9 0, R 5 8 0, R 9 1 0]
private theorem ok_188 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_188 = true := by decide

private def c_189 : BB4Cert := N 8 [C 2 8, H 10, H 11, H 12, R 0 9 0, R 1 8 1, H 10, H 9, C 7 2, C 5 4, H 11, C 3 6, R 0 9 0, H 15, R 8 5 1, H 9]
private theorem ok_189 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_189 = true := by decide

private def c_190 : BB4Cert := C 6 2
private theorem ok_190 : verifyBB4Node ⟨some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_190 = true := by decide

private def c_191 : BB4Cert := N 7 [c_175, c_176, c_177, c_178, c_179, c_180, c_181, c_182, c_183, c_184, c_185, c_186, c_187, c_188, c_189, c_190]
private theorem ok_191 : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false c_191 = true := by
  unfold c_191
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_175 (verifyBB4Children_cons ok_176 (verifyBB4Children_cons ok_177 (verifyBB4Children_cons ok_178 (verifyBB4Children_cons ok_179 (verifyBB4Children_cons ok_180 (verifyBB4Children_cons ok_181 (verifyBB4Children_cons ok_182 (verifyBB4Children_cons ok_183 (verifyBB4Children_cons ok_184 (verifyBB4Children_cons ok_185 (verifyBB4Children_cons ok_186 (verifyBB4Children_cons ok_187 (verifyBB4Children_cons ok_188 (verifyBB4Children_cons ok_189 (verifyBB4Children_cons ok_190 (verifyBB4Children_nil)))))))))))))))))

def cert : BB4Cert := N 5 [c_32, c_33, c_34, c_35, c_36, c_37, c_38, c_39, c_40, c_89, c_90, c_91, c_92, c_141, c_174, c_191]
theorem ok : verifyBB4Node ⟨some (tr4 0 1 1), none, some (tr4 1 1 2), none, some (tr4 1 0 3), none, none, some (tr4 1 0 0)⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_89 (verifyBB4Children_cons ok_90 (verifyBB4Children_cons ok_91 (verifyBB4Children_cons ok_92 (verifyBB4Children_cons ok_141 (verifyBB4Children_cons ok_174 (verifyBB4Children_cons ok_191 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r1_11_11_8
