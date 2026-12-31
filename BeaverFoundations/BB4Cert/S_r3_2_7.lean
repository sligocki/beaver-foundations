import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_2_7

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := C 0 4
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 0 0 0), none⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := C 0 6
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := C 4 2
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 1), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := C 5 1
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := C 3 3
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 3), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := C 0 6
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 0), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := C 4 2
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := C 5 1
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 2), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := C 3 3
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 3), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := N 7 [N 8 [C 0 9, C 4 5, C 5 4, C 3 6, C 0 9, C 4 5, C 5 4, C 3 6, C 6 3, L 4 5 1, L 5 4 1, L 3 6 1, C 1 12, C 1 8, C 1 12, C 0 11], C 4 5, C 2 6, N 8 [C 0 9, C 4 5, C 5 4, C 3 6, C 0 9, C 4 5, C 5 4, C 3 6, C 6 3, L 4 5 1, L 5 4 1, L 3 6 1, C 1 12, C 1 8, H 10, C 3 8], N 14 [L 0 15 2, L 4 11 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 3, 0), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, L 3 12 1, C 0 16, C 0 16, C 2 13, H 15, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 3, 0), (3, 0, 0), (3, 0, 2)]⟩, L 9 13 1, L 13 6 1, L 3 12 1, C 1 22, C 7 8, C 1 16, H 15], N 10 [L 0 11 2, L 4 7 1, L 5 6 2, L 3 8 1, C 0 12, C 4 8, C 2 9, H 11, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 3, 0), (3, 0, 0), (3, 0, 2)]⟩, L 4 7 1, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (4, 5), (6, 7), (0, 1), (8, 8), (4, 5), (2, 3), (8, 8)], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 2, 2), (0, 2, 3), (0, 6, 2), (0, 6, 3), (0, 7, 2), (0, 7, 3), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 7), (1, 2, 0), (1, 2, 3), (1, 2, 4), (1, 4, 1), (1, 4, 7), (1, 5, 1), (1, 5, 7), (1, 6, 0), (1, 6, 3), (1, 6, 4), (1, 7, 0), (1, 7, 3), (1, 7, 4), (2, 0, 0), (2, 0, 1), (2, 0, 6), (2, 1, 0), (2, 1, 6), (2, 4, 0), (2, 4, 6), (2, 5, 0), (2, 5, 6), (3, 0, 0), (3, 0, 4)]⟩, L 3 8 1, C 1 18, C 7 4, C 1 12, H 11], R 5 3 1, C 1 8, N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, C 0 10, C 6 4, C 2 7, H 9, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, C 1 16, C 7 2, C 1 10, H 9], L 4 5 1, N 9 [C 0 10, C 4 6, C 5 5, C 3 7, C 0 10, C 4 6, C 5 5, C 3 7, C 6 4, L 4 6 1, L 5 5 1, L 3 7 1, C 1 13, C 1 9, H 11, C 7 12], N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, H 9, L 3 7 1, C 2 7, C 3 7, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, H 9, C 7 2, C 1 10, C 7 4], C 1 14, C 1 10, N 9 [L 0 11 2, L 4 9 1, L 2 8 2, H 10, R 0 11 2, R 7 3 0, C 2 13, H 10, H 14, H 12, H 11, H 10, C 1 20, R 7 3 0, C 1 14, H 10], C 7 2]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := L 4 2 1
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 1), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := L 5 1 1
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 2), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := L 3 3 1
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 3), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := C 1 9
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := C 1 5
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := R 5 1 0
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := N 7 [C 0 8, C 4 4, C 5 3, C 3 5, C 0 8, C 4 4, C 5 3, C 3 5, N 10 [L 0 11 2, L 4 7 1, L 5 6 2, L 3 8 1, C 0 12, C 7 4, C 2 9, H 11, L 8 3 2, L 4 7 1, H 12, L 3 8 1, C 1 18, C 9 2, C 1 12, H 11], L 4 4 1, N 9 [H 10, C 7 3, C 2 8, C 3 8, C 0 20, C 4 12, R 5 5 1, C 1 10, H 10, L 7 3 1, C 8 4, L 3 8 1, C 1 16, C 1 12, R 9 5 0, C 6 8], L 3 5 1, C 1 11, C 1 7, R 5 3 0, C 6 2]
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 3), some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := N 5 [c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 0 0 1), none⟩ 3 false c_17 = true := by
  unfold c_17
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_nil)))))))))))))))))

private def c_18 : BB4Cert := C 0 5
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := C 4 2
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 1), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := C 4 1
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := C 3 2
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 3), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := C 0 5
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := C 4 2
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := C 4 1
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 2), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := C 3 2
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 3), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := N 7 [C 0 8, C 4 5, C 4 4, C 3 5, C 0 8, C 4 5, C 4 4, C 3 5, C 5 3, L 4 5 1, L 4 4 1, L 3 5 1, R 7 7 0, C 1 7, C 8 4, C 2 7]
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := C 4 5
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := C 2 5
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := N 7 [C 0 8, C 4 5, C 4 4, C 3 5, C 0 8, C 4 5, C 4 4, C 3 5, C 5 3, L 4 5 1, L 4 4 1, L 3 5 1, H 13, C 1 7, H 9, C 2 7]
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := R 0 7 1
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := N 9 [L 0 10 2, L 4 7 2, L 4 6 2, L 3 7 1, C 0 11, C 4 8, C 2 8, H 10, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 3, 0), (3, 0, 0), (3, 0, 2)]⟩, L 4 7 2, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 3), (0, 1)], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 6, 2), (0, 6, 3), (0, 6, 6), (0, 7, 2), (0, 7, 3), (0, 7, 6), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 2, 0), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 6), (1, 4, 1), (1, 4, 5), (1, 5, 1), (1, 5, 5), (1, 6, 0), (1, 6, 2), (1, 6, 3), (1, 6, 4), (1, 6, 6), (1, 7, 0), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 7, 6), (2, 0, 0), (2, 0, 1), (2, 0, 4), (2, 1, 0), (2, 1, 4), (2, 4, 0), (2, 4, 4), (2, 5, 0), (2, 5, 4), (3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6)]⟩, L 3 7 1, R 8 7 1, C 6 4, C 8 4, H 10]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := R 4 3 1
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_32 = true := by decide

private def c_33 : BB4Cert := N 9 [L 0 10 2, L 4 7 2, L 4 6 2, L 3 7 1, C 0 11, C 3 8, C 2 8, H 10, H 12, L 4 7 2, H 13, L 3 7 1, R 7 7 2, C 6 4, C 7 4, H 10]
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := N 7 [L 0 8 2, L 4 5 1, L 4 4 1, L 3 5 1, C 0 9, C 5 4, C 2 6, H 8, L 5 3 2, L 4 5 1, L 4 4 1, L 3 5 1, R 7 7 0, C 6 2, C 7 4, H 8]
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := L 4 5 1
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := N 8 [C 0 9, C 4 6, C 4 5, C 3 6, C 0 9, C 4 6, C 4 5, C 3 6, C 5 4, L 4 6 1, L 4 5 1, L 3 6 1, H 14, C 1 8, H 10, C 2 8]
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := N 7 [L 0 8 2, L 4 5 1, L 4 4 1, L 3 5 1, H 8, L 3 6 1, C 2 6, C 3 6, L 5 3 2, L 4 5 1, L 4 4 1, L 3 5 1, H 8, C 6 2, H 11, H 13]
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := N 12 [L 0 14 3, R 5 9 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, H 13, R 0 14 1, R 6 7 0, R 2 11 1, H 13, L 12 5 1, C 12 2, H 14, H 13, R 7 7 1, R 6 7 0, C 9 4, H 13]
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := N 11 [L 0 12 2, L 4 9 2, L 4 8 2, L 3 9 1, C 0 13, C 1 12, C 2 10, H 12, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, L 4 9 2, H 23, L 3 9 1, R 7 7 2, C 6 6, C 8 4, H 12]
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := N 8 [L 0 10 2, L 4 9 2, L 2 7 2, H 9, R 0 10 1, R 6 3 0, R 2 7 1, H 9, H 13, H 11, H 10, H 9, R 7 7 1, R 6 3 0, C 7 4, H 9]
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := N 11 [L 0 12 2, L 4 9 2, L 4 8 2, L 3 9 1, C 0 13, C 2 12, C 2 10, H 12, H 14, L 4 9 2, H 15, L 3 9 1, R 8 7 1, C 6 6, C 8 4, H 12]
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_41 = true := by decide

private def c_42 : BB4Cert := N 6 [c_26, c_27, c_28, c_29, c_30, c_31, c_32, c_33, c_34, c_35, c_36, c_37, c_38, c_39, c_40, c_41]
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_42 = true := by
  unfold c_42
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_41 (verifyBB4Children_nil)))))))))))))))))

private def c_43 : BB4Cert := L 4 2 1
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 1), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := L 4 1 1
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 2), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := L 3 2 1
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 3), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := R 0 5 0
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := C 1 4
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_47 = true := by decide

private def c_48 : BB4Cert := R 4 1 0
private theorem ok_48 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_48 = true := by decide

private def c_49 : BB4Cert := C 2 4
private theorem ok_49 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 3), some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_49 = true := by decide

private def c_50 : BB4Cert := N 4 [c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_42, c_43, c_44, c_45, c_46, c_47, c_48, c_49]
private theorem ok_50 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 0 0 2), none⟩ 3 false c_50 = true := by
  unfold c_50
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_cons ok_48 (verifyBB4Children_cons ok_49 (verifyBB4Children_nil)))))))))))))))))

private def c_51 : BB4Cert := C 3 1
private theorem ok_51 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 0 0 3), none⟩ 3 false c_51 = true := by decide

private def c_52 : BB4Cert := C 0 4
private theorem ok_52 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 0 1 0), none⟩ 3 false c_52 = true := by decide

private def c_53 : BB4Cert := C 0 6
private theorem ok_53 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_53 = true := by decide

private def c_54 : BB4Cert := C 4 2
private theorem ok_54 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 1), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_54 = true := by decide

private def c_55 : BB4Cert := C 5 1
private theorem ok_55 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_55 = true := by decide

private def c_56 : BB4Cert := C 3 3
private theorem ok_56 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 3), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_56 = true := by decide

private def c_57 : BB4Cert := C 0 6
private theorem ok_57 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_57 = true := by decide

private def c_58 : BB4Cert := C 4 2
private theorem ok_58 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_58 = true := by decide

private def c_59 : BB4Cert := C 5 1
private theorem ok_59 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 2), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_59 = true := by decide

private def c_60 : BB4Cert := C 3 3
private theorem ok_60 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 3), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_60 = true := by decide

private def c_61 : BB4Cert := N 8 [C 0 9, C 4 5, C 5 4, C 3 6, C 0 9, C 4 5, C 5 4, C 3 6, C 6 3, L 4 5 1, L 5 4 1, C 0 11, R 0 9 0, C 1 8, R 2 9 0, H 13]
private theorem ok_61 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_61 = true := by decide

private def c_62 : BB4Cert := C 4 5
private theorem ok_62 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_62 = true := by decide

private def c_63 : BB4Cert := C 2 6
private theorem ok_63 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_63 = true := by decide

private def c_64 : BB4Cert := N 8 [C 0 9, C 4 5, C 5 4, C 3 6, C 0 9, C 4 5, C 5 4, C 3 6, C 6 3, L 4 5 1, L 5 4 1, C 3 8, R 0 9 0, C 1 8, H 10, H 12]
private theorem ok_64 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_64 = true := by decide

private def c_65 : BB4Cert := R 0 8 0
private theorem ok_65 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_65 = true := by decide

private def c_66 : BB4Cert := N 10 [C 4 12, L 4 7 1, L 5 6 2, L 3 8 2, C 0 12, C 4 8, C 2 9, H 11, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 3, 0), (3, 0, 0), (3, 0, 2)]⟩, L 4 7 1, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (0, 1), (7, 3), (0, 1)], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 7), (0, 2, 2), (0, 2, 3), (0, 2, 7), (0, 6, 2), (0, 6, 3), (0, 6, 7), (0, 7, 2), (0, 7, 3), (0, 7, 7), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 5), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 1), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 2, 0), (1, 2, 3), (1, 2, 5), (1, 2, 7), (1, 4, 1), (1, 4, 6), (1, 5, 1), (1, 5, 6), (1, 6, 0), (1, 6, 3), (1, 6, 5), (1, 6, 7), (1, 7, 0), (1, 7, 3), (1, 7, 5), (1, 7, 7), (2, 0, 0), (2, 0, 1), (2, 0, 5), (2, 1, 0), (2, 1, 5), (2, 4, 0), (2, 4, 5), (2, 5, 0), (2, 5, 5), (3, 0, 0), (3, 0, 5), (3, 0, 7)]⟩, C 4 10, R 0 12 0, C 7 4, R 2 9 0, H 11]
private theorem ok_66 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_66 = true := by decide

private def c_67 : BB4Cert := R 5 3 1
private theorem ok_67 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_67 = true := by decide

private def c_68 : BB4Cert := R 3 5 1
private theorem ok_68 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_68 = true := by decide

private def c_69 : BB4Cert := N 8 [C 6 8, L 4 5 1, L 5 4 1, L 3 6 2, C 0 10, C 6 4, C 2 7, H 9, L 6 3 2, L 4 5 1, L 5 4 1, L 6 5 2, R 0 10 0, C 7 2, R 2 7 0, H 9]
private theorem ok_69 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_69 = true := by decide

private def c_70 : BB4Cert := L 4 5 1
private theorem ok_70 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_70 = true := by decide

private def c_71 : BB4Cert := N 9 [C 0 10, C 4 6, C 5 5, C 3 7, C 0 10, C 4 6, C 5 5, C 3 7, C 6 4, L 4 6 1, L 5 5 1, L 5 7 1, R 0 10 0, C 1 9, H 11, H 13]
private theorem ok_71 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_71 = true := by decide

private def c_72 : BB4Cert := N 8 [C 12 2, L 4 5 1, L 5 4 1, L 3 6 2, H 9, C 9 2, C 2 7, C 3 7, L 6 3 2, L 4 5 1, L 5 4 1, C 9 2, H 9, C 7 2, R 2 7 0, H 13]
private theorem ok_72 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_72 = true := by decide

private def c_73 : BB4Cert := R 0 8 0
private theorem ok_73 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_73 = true := by decide

private def c_74 : BB4Cert := R 1 7 1
private theorem ok_74 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_74 = true := by decide

private def c_75 : BB4Cert := N 9 [L 0 11 3, L 4 9 1, R 2 21 0, H 10, R 0 11 0, R 7 3 0, R 2 8 0, H 10, H 14, H 12, H 11, H 10, R 0 11 0, R 7 3 0, R 2 8 0, H 10]
private theorem ok_75 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_75 = true := by decide

private def c_76 : BB4Cert := N 11 [R 21 9 0, R 12 13 0, G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (0, 4, 2), (0, 4, 3), (0, 5, 2), (0, 5, 3), (0, 6, 2), (0, 6, 3), (0, 7, 2), (0, 7, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 3, 1), (1, 3, 5), (1, 4, 1), (1, 4, 5), (1, 5, 1), (1, 5, 5), (1, 6, 0), (1, 6, 1), (1, 6, 2), (1, 6, 4), (1, 6, 5), (1, 7, 1), (1, 7, 5), (2, 0, 0), (2, 0, 1), (2, 0, 4), (2, 0, 5), (2, 1, 0), (2, 1, 4), (2, 1, 5), (2, 2, 4), (2, 2, 5), (2, 3, 0), (2, 3, 4), (2, 3, 5), (2, 4, 0), (2, 4, 1), (2, 4, 4), (2, 4, 5), (2, 5, 0), (2, 5, 4), (2, 5, 5), (2, 6, 4), (2, 6, 5), (2, 7, 0), (2, 7, 4), (2, 7, 5), (3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 2, 2), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 4, 2), (3, 5, 0), (3, 5, 2), (3, 5, 4), (3, 6, 2), (3, 7, 0), (3, 7, 2), (3, 7, 4)]⟩, H 12, R 0 13 0, R 7 5 0, R 2 10 0, H 12, H 15, H 13, H 13, H 12, R 0 13 0, R 7 5 0, R 2 10 0, H 12]
private theorem ok_76 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_76 = true := by decide

private def c_77 : BB4Cert := N 7 [c_61, c_62, c_63, c_64, c_65, c_66, c_67, c_68, c_69, c_70, c_71, c_72, c_73, c_74, c_75, c_76]
private theorem ok_77 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_77 = true := by
  unfold c_77
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_61 (verifyBB4Children_cons ok_62 (verifyBB4Children_cons ok_63 (verifyBB4Children_cons ok_64 (verifyBB4Children_cons ok_65 (verifyBB4Children_cons ok_66 (verifyBB4Children_cons ok_67 (verifyBB4Children_cons ok_68 (verifyBB4Children_cons ok_69 (verifyBB4Children_cons ok_70 (verifyBB4Children_cons ok_71 (verifyBB4Children_cons ok_72 (verifyBB4Children_cons ok_73 (verifyBB4Children_cons ok_74 (verifyBB4Children_cons ok_75 (verifyBB4Children_cons ok_76 (verifyBB4Children_nil)))))))))))))))))

private def c_78 : BB4Cert := L 4 2 1
private theorem ok_78 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 1), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_78 = true := by decide

private def c_79 : BB4Cert := L 5 1 1
private theorem ok_79 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 2), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_79 = true := by decide

private def c_80 : BB4Cert := N 7 [C 0 8, C 4 4, C 5 3, C 3 5, C 0 8, C 4 4, C 5 3, C 3 5, N 10 [C 6 8, L 4 7 1, L 5 6 1, L 3 8 2, C 0 12, C 7 4, C 2 9, H 11, L 8 3 2, L 4 7 1, L 5 6 1, L 6 5 2, R 0 12 0, C 9 2, R 2 9 0, H 11], L 4 4 1, L 5 3 1, C 6 2, R 0 8 0, C 1 7, N 9 [C 6 7, L 4 6 1, L 5 5 2, L 3 7 2, H 10, C 7 3, C 2 8, C 3 8, R 2 10 0, L 4 6 1, L 8 7 1, R 2 10 0, H 10, R 7 3 0, R 2 8 0, R 8 5 1], N 11 [C 6 9, L 4 8 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 12, C 7 5, C 2 10, C 3 10, H 15, C 17 2, C 11 6, C 11 4, H 12, R 7 5 0, R 2 10 0, R 8 5 1]]
private theorem ok_80 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 3), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_80 = true := by decide

private def c_81 : BB4Cert := R 0 6 0
private theorem ok_81 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_81 = true := by decide

private def c_82 : BB4Cert := C 1 5
private theorem ok_82 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_82 = true := by decide

private def c_83 : BB4Cert := R 5 1 0
private theorem ok_83 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_83 = true := by decide

private def c_84 : BB4Cert := R 3 3 0
private theorem ok_84 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 3), some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_84 = true := by decide

private def c_85 : BB4Cert := N 5 [c_53, c_54, c_55, c_56, c_57, c_58, c_59, c_60, c_77, c_78, c_79, c_80, c_81, c_82, c_83, c_84]
private theorem ok_85 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 0 1 1), none⟩ 3 false c_85 = true := by
  unfold c_85
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_53 (verifyBB4Children_cons ok_54 (verifyBB4Children_cons ok_55 (verifyBB4Children_cons ok_56 (verifyBB4Children_cons ok_57 (verifyBB4Children_cons ok_58 (verifyBB4Children_cons ok_59 (verifyBB4Children_cons ok_60 (verifyBB4Children_cons ok_77 (verifyBB4Children_cons ok_78 (verifyBB4Children_cons ok_79 (verifyBB4Children_cons ok_80 (verifyBB4Children_cons ok_81 (verifyBB4Children_cons ok_82 (verifyBB4Children_cons ok_83 (verifyBB4Children_cons ok_84 (verifyBB4Children_nil)))))))))))))))))

private def c_86 : BB4Cert := N 4 [C 0 5, C 4 2, C 4 1, C 3 2, C 0 5, C 4 2, C 4 1, C 3 2, N 6 [N 7 [C 0 8, C 4 5, C 4 4, C 3 5, C 0 8, C 4 5, C 4 4, C 3 5, C 5 3, L 4 5 1, L 4 4 1, C 2 7, R 0 8 0, C 1 7, R 2 8 0, R 3 5 0], C 4 5, C 2 5, N 7 [C 0 8, C 4 5, C 4 4, C 3 5, C 0 8, C 4 5, C 4 4, C 3 5, C 5 3, L 4 5 1, L 4 4 1, C 2 7, R 0 8 0, C 1 7, H 9, R 3 5 0], R 0 7 0, N 9 [C 2 12, L 4 7 2, L 4 6 2, H 22, C 0 11, C 4 8, C 2 8, H 10, G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 2, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 4, 2), (0, 4, 3), (0, 4, 6), (0, 4, 7), (0, 5, 2), (0, 5, 3), (0, 5, 6), (0, 5, 7), (0, 6, 2), (0, 6, 3), (0, 6, 6), (0, 6, 7), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 7), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 2, 0), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 7), (1, 5, 1), (1, 5, 3), (1, 5, 7), (1, 6, 0), (1, 6, 1), (1, 6, 3), (1, 6, 7), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 3, 0), (2, 4, 0), (2, 4, 1), (2, 5, 0), (2, 6, 0), (2, 7, 0), (3, 0, 0)]⟩, L 4 7 2, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (8, 9), (10, 11), (6, 3), (7, 3), (6, 3), (7, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (5, 6)], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 7), (0, 0, 8), (0, 2, 2), (0, 2, 3), (0, 2, 7), (0, 2, 8), (0, 6, 2), (0, 6, 3), (0, 6, 7), (0, 6, 8), (0, 7, 2), (0, 7, 3), (0, 7, 7), (0, 7, 8), (1, 1, 0), (1, 1, 1), (1, 1, 6), (1, 2, 0), (1, 2, 3), (1, 2, 8), (1, 4, 1), (1, 4, 6), (1, 5, 1), (1, 5, 6), (1, 6, 0), (1, 6, 3), (1, 6, 8), (1, 7, 0), (1, 7, 3), (1, 7, 8), (1, 8, 1), (1, 8, 6), (1, 9, 1), (1, 9, 6), (1, 10, 1), (1, 10, 6), (1, 11, 1), (1, 11, 6), (2, 0, 0), (2, 0, 1), (2, 0, 5), (2, 1, 0), (2, 1, 5), (2, 4, 0), (2, 4, 5), (2, 5, 0), (2, 5, 5), (2, 8, 0), (2, 8, 5), (2, 9, 0), (2, 9, 5), (2, 10, 0), (2, 10, 5), (2, 11, 0), (2, 11, 5), (3, 0, 0)]⟩, H 12, R 0 11 0, C 6 4, R 2 8 0, H 10], R 4 3 1, R 3 4 0, N 7 [C 2 10, L 4 5 1, L 4 4 1, L 3 5 2, C 0 9, C 5 4, C 2 6, H 8, L 5 3 2, L 4 5 1, L 4 4 1, H 10, R 0 9 0, C 6 2, R 2 6 0, H 8], L 4 5 1, N 8 [C 0 9, C 4 6, C 4 5, C 3 6, C 0 9, C 4 6, C 4 5, C 3 6, C 5 4, L 4 6 1, L 4 5 1, C 2 8, R 0 9 0, C 1 8, H 10, R 3 6 0], N 7 [C 2 10, L 4 5 1, L 4 4 1, L 3 5 2, H 8, C 2 8, C 2 6, C 3 6, L 5 3 2, L 4 5 1, L 4 4 1, C 2 10, H 8, C 6 2, R 2 6 0, R 3 6 0], R 0 7 0, R 1 6 1, N 8 [R 2 15 0, L 4 9 2, C 2 9, H 9, R 0 10 0, R 6 3 0, R 2 7 0, H 9, H 13, H 11, H 10, H 9, R 0 10 0, R 6 3 0, R 2 7 0, H 9], R 3 4 0], L 4 2 1, L 4 1 1, C 2 4, R 0 5 0, C 1 4, R 4 1 0, R 3 2 0]
private theorem ok_86 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 0 1 2), none⟩ 3 false c_86 = true := by decide

private def c_87 : BB4Cert := C 3 1
private theorem ok_87 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 0 1 3), none⟩ 3 false c_87 = true := by decide

private def c_88 : BB4Cert := N 6 [C 0 7, N 8 [C 0 9, C 7 2, C 8 1, C 3 6, C 0 9, C 7 2, C 8 1, C 3 6, C 4 5, L 7 2 1, L 8 1 1, L 3 6 1, C 0 17, C 1 8, R 8 1 0, L 6 4 1], N 7 [C 0 8, C 7 2, C 7 1, C 3 5, C 0 8, C 7 2, C 7 1, C 3 5, C 4 4, L 7 2 1, L 7 1 1, L 3 5 1, C 2 13, C 1 7, R 7 1 0, L 6 3 1], C 3 4, C 0 7, N 8 [C 0 9, C 7 2, C 8 1, C 3 6, C 0 9, C 7 2, C 8 1, C 3 6, C 4 5, L 7 2 1, L 8 1 1, L 3 6 1, R 0 9 0, C 1 8, R 8 1 0, C 0 12], N 7 [C 0 8, C 7 2, C 7 1, C 3 5, C 0 8, C 7 2, C 7 1, C 3 5, C 4 4, L 7 2 1, L 7 1 1, L 3 5 1, R 0 8 0, C 1 7, R 7 1 0, C 2 8], C 3 4, C 4 3, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, C 4 5, C 7 2, C 2 8, L 3 6 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 0 13 2, L 1 8 1, L 5 10 1, L 6 4 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, C 6 2, C 0 9, C 2 6, H 8, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, H 10, C 5 3, H 14, H 8], L 3 4 1, R 0 7 0, C 1 6, N 7 [C 6 2, C 0 9, C 2 6, H 8, R 0 8 0, C 7 2, R 7 1 0, R 3 5 1, R 2 7 0, L 0 9 2, H 9, H 8, R 0 8 0, R 1 7 1, R 7 1 0, R 2 8 0], N 9 [C 6 4, C 0 11, C 2 8, C 3 8, R 0 10 0, H 11, H 10, R 3 7 1, C 8 2, L 0 11 2, H 12, L 3 8 1, R 0 10 0, R 1 9 1, H 10, R 7 3 1]]
private theorem ok_88 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_88 = true := by decide

private def c_89 : BB4Cert := N 8 [C 0 9, C 7 2, C 8 1, C 3 6, C 0 9, C 7 2, C 8 1, C 3 6, C 4 5, L 7 2 1, L 8 1 1, L 3 6 1, C 5 10, C 1 8, R 8 1 0, N 10 [L 0 11 2, L 7 4 1, L 8 3 2, L 3 8 1, C 0 12, C 6 5, C 2 9, H 11, L 4 7 2, L 7 4 1, H 12, L 3 8 1, C 5 14, C 5 6, C 5 10, H 11]]
private theorem ok_89 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 1), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_89 = true := by decide

private def c_90 : BB4Cert := C 2 4
private theorem ok_90 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 2), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_90 = true := by decide

private def c_91 : BB4Cert := N 6 [C 0 7, N 8 [C 0 9, C 7 2, C 8 1, C 3 6, C 0 9, C 7 2, C 8 1, C 3 6, C 4 5, L 7 2 1, L 8 1 1, L 3 6 1, C 3 14, C 1 8, R 8 1 0, H 10], N 7 [C 0 8, C 7 2, C 7 1, C 3 5, C 0 8, C 7 2, C 7 1, C 3 5, C 4 4, L 7 2 1, L 7 1 1, L 3 5 1, C 2 13, C 1 7, R 7 1 0, H 9], C 3 4, C 0 7, N 8 [C 0 9, C 7 2, C 8 1, C 3 6, C 0 9, C 7 2, C 8 1, C 3 6, C 4 5, L 7 2 1, L 8 1 1, L 3 6 1, R 0 9 0, C 1 8, R 8 1 0, H 10], N 7 [C 0 8, C 7 2, C 7 1, C 3 5, C 0 8, C 7 2, C 7 1, C 3 5, C 4 4, L 7 2 1, L 7 1 1, L 3 5 1, R 0 8 0, C 1 7, R 7 1 0, H 9], C 3 4, C 4 3, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, C 4 5, C 7 2, C 2 8, L 3 6 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 3 10 1, L 1 8 1, L 5 10 1, H 10], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, H 8, C 3 6, C 2 6, C 6 2, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, H 8, C 5 3, C 6 8, C 6 4], L 3 4 1, R 0 7 0, C 1 6, N 7 [H 8, C 3 6, C 2 6, C 6 2, R 0 8 0, C 7 2, R 7 1 0, R 3 5 1, H 8, L 3 6 1, C 6 3, R 2 7 0, R 0 8 0, R 1 7 1, R 7 1 0, H 9], N 8 [L 0 9 2, H 10, H 9, L 3 6 1, C 0 10, C 3 7, C 2 7, C 6 3, L 4 5 2, H 10, H 9, L 3 6 1, R 0 10 0, C 5 4, R 2 7 0, R 6 3 0]]
private theorem ok_91 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_91 = true := by decide

private def c_92 : BB4Cert := R 0 6 0
private theorem ok_92 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 0), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_92 = true := by decide

private def c_93 : BB4Cert := N 8 [C 0 9, C 0 11, C 0 10, C 3 6, C 0 9, C 0 11, C 0 10, C 3 6, C 4 5, L 0 11 3, H 29, H 24, R 0 9 0, C 1 8, C 7 2, H 11]
private theorem ok_93 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_93 = true := by decide

private def c_94 : BB4Cert := C 9 2
private theorem ok_94 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 0 0 1), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_94 = true := by decide

private def c_95 : BB4Cert := C 2 6
private theorem ok_95 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_95 = true := by decide

private def c_96 : BB4Cert := N 8 [C 0 9, C 3 8, C 3 7, C 3 6, C 0 9, C 3 8, C 3 7, C 3 6, C 4 5, L 3 8 2, L 3 7 2, H 16, R 0 9 0, C 1 8, C 7 2, H 10]
private theorem ok_96 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_96 = true := by decide

private def c_97 : BB4Cert := R 0 8 0
private theorem ok_97 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 0 1 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_97 = true := by decide

private def c_98 : BB4Cert := C 6 2
private theorem ok_98 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_98 = true := by decide

private def c_99 : BB4Cert := R 7 1 0
private theorem ok_99 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 0 1 2), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_99 = true := by decide

private def c_100 : BB4Cert := R 3 5 1
private theorem ok_100 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_100 = true := by decide

private def c_101 : BB4Cert := L 0 24 3
private theorem ok_101 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_101 = true := by decide

private def c_102 : BB4Cert := L 4 7 3
private theorem ok_102 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_102 = true := by decide

private def c_103 : BB4Cert := L 4 6 3
private theorem ok_103 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_103 = true := by decide

private def c_104 : BB4Cert := L 3 6 2
private theorem ok_104 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_104 = true := by decide

private def c_105 : BB4Cert := C 0 10
private theorem ok_105 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_105 = true := by decide

private def c_106 : BB4Cert := C 4 8
private theorem ok_106 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_106 = true := by decide

private def c_107 : BB4Cert := C 2 7
private theorem ok_107 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_107 = true := by decide

private def c_108 : BB4Cert := H 9
private theorem ok_108 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_108 = true := by decide

private def c_109 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 3, 0), (3, 0, 0), (3, 0, 2)]⟩
private theorem ok_109 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_109 = true := by decide

private def c_110 : BB4Cert := L 4 7 3
private theorem ok_110 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_110 = true := by decide

private def c_111 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (8, 9), (10, 11), (6, 3), (7, 3), (6, 3), (7, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (5, 6)], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 7), (0, 0, 8), (0, 2, 2), (0, 2, 3), (0, 2, 7), (0, 2, 8), (0, 6, 2), (0, 6, 3), (0, 6, 7), (0, 6, 8), (0, 7, 2), (0, 7, 3), (0, 7, 7), (0, 7, 8), (1, 1, 0), (1, 1, 1), (1, 1, 6), (1, 2, 0), (1, 2, 3), (1, 2, 8), (1, 4, 1), (1, 4, 6), (1, 5, 1), (1, 5, 6), (1, 6, 0), (1, 6, 3), (1, 6, 8), (1, 7, 0), (1, 7, 3), (1, 7, 8), (1, 8, 1), (1, 8, 6), (1, 9, 1), (1, 9, 6), (1, 10, 1), (1, 10, 6), (1, 11, 1), (1, 11, 6), (2, 0, 1), (2, 0, 5), (2, 1, 0), (2, 1, 5), (2, 4, 0), (2, 4, 5), (2, 5, 0), (2, 5, 5), (2, 8, 0), (2, 8, 5), (2, 9, 0), (2, 9, 5), (2, 10, 0), (2, 10, 5), (2, 11, 0), (2, 11, 5), (3, 0, 0)]⟩
private theorem ok_111 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_111 = true := by decide

private def c_112 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (8, 9), (10, 11), (6, 3), (7, 3), (6, 3), (7, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (7, 8)], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 7), (0, 0, 8), (0, 2, 2), (0, 2, 3), (0, 2, 7), (0, 2, 8), (0, 6, 2), (0, 6, 3), (0, 6, 7), (0, 6, 8), (0, 7, 2), (0, 7, 3), (0, 7, 7), (0, 7, 8), (1, 1, 0), (1, 1, 1), (1, 1, 6), (1, 1, 10), (1, 2, 0), (1, 2, 3), (1, 2, 8), (1, 4, 1), (1, 4, 6), (1, 4, 10), (1, 5, 1), (1, 5, 6), (1, 5, 10), (1, 6, 0), (1, 6, 3), (1, 6, 8), (1, 7, 0), (1, 7, 3), (1, 7, 8), (1, 8, 1), (1, 8, 6), (1, 8, 10), (1, 9, 1), (1, 9, 6), (1, 9, 10), (1, 10, 1), (1, 10, 6), (1, 10, 10), (1, 11, 1), (1, 11, 6), (1, 11, 10), (2, 0, 1), (2, 1, 0), (2, 4, 0), (2, 5, 0), (2, 8, 0), (2, 9, 0), (2, 10, 0), (2, 11, 0), (3, 0, 0), (3, 0, 5), (3, 0, 9), (3, 1, 5), (3, 1, 9), (3, 4, 5), (3, 4, 9), (3, 5, 5), (3, 5, 9), (3, 8, 5), (3, 8, 9), (3, 9, 5), (3, 9, 9), (3, 10, 5), (3, 10, 9), (3, 11, 5), (3, 11, 9)]⟩
private theorem ok_112 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_112 = true := by decide

private def c_113 : BB4Cert := R 0 10 0
private theorem ok_113 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_113 = true := by decide

private def c_114 : BB4Cert := C 5 4
private theorem ok_114 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_114 = true := by decide

private def c_115 : BB4Cert := R 2 7 0
private theorem ok_115 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_115 = true := by decide

private def c_116 : BB4Cert := H 9
private theorem ok_116 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_116 = true := by decide

private def c_117 : BB4Cert := N 8 [c_101, c_102, c_103, c_104, c_105, c_106, c_107, c_108, c_109, c_110, c_111, c_112, c_113, c_114, c_115, c_116]
private theorem ok_117 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_117 = true := by
  unfold c_117
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_101 (verifyBB4Children_cons ok_102 (verifyBB4Children_cons ok_103 (verifyBB4Children_cons ok_104 (verifyBB4Children_cons ok_105 (verifyBB4Children_cons ok_106 (verifyBB4Children_cons ok_107 (verifyBB4Children_cons ok_108 (verifyBB4Children_cons ok_109 (verifyBB4Children_cons ok_110 (verifyBB4Children_cons ok_111 (verifyBB4Children_cons ok_112 (verifyBB4Children_cons ok_113 (verifyBB4Children_cons ok_114 (verifyBB4Children_cons ok_115 (verifyBB4Children_cons ok_116 (verifyBB4Children_nil)))))))))))))))))

private def c_118 : BB4Cert := L 10 2 1
private theorem ok_118 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 1), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_118 = true := by decide

private def c_119 : BB4Cert := N 9 [C 0 10, L 11 1 1, L 10 1 1, C 3 7, C 0 10, L 11 1 1, L 10 1 1, C 3 7, C 4 6, L 11 1 1, L 10 1 1, F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (4, 3)], [(0, 1), (2, 3), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 2, 0), (2, 2, 2), (2, 4, 0), (2, 4, 2), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3)]⟩, R 0 10 0, C 1 9, C 7 3, H 11]
private theorem ok_119 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_119 = true := by decide

private def c_120 : BB4Cert := N 8 [H 19, H 18, H 17, L 3 6 2, H 9, H 19, C 2 7, C 3 7, H 15, H 18, H 25, H 23, H 9, C 5 4, R 2 7 0, H 11]
private theorem ok_120 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_120 = true := by decide

private def c_121 : BB4Cert := R 0 8 0
private theorem ok_121 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_121 = true := by decide

private def c_122 : BB4Cert := R 1 7 1
private theorem ok_122 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_122 = true := by decide

private def c_123 : BB4Cert := R 7 1 0
private theorem ok_123 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_123 = true := by decide

private def c_124 : BB4Cert := N 9 [L 0 11 3, L 11 4 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 2)]⟩, H 10, R 0 11 0, R 5 5 0, R 2 8 0, H 10, R 13 7 0, L 13 4 1, H 11, H 10, R 0 11 0, R 5 5 0, R 2 8 0, H 10]
private theorem ok_124 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_124 = true := by decide

private def c_125 : BB4Cert := N 7 [c_93, c_94, c_95, c_96, c_97, c_98, c_99, c_100, c_117, c_118, c_119, c_120, c_121, c_122, c_123, c_124]
private theorem ok_125 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_125 = true := by
  unfold c_125
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_93 (verifyBB4Children_cons ok_94 (verifyBB4Children_cons ok_95 (verifyBB4Children_cons ok_96 (verifyBB4Children_cons ok_97 (verifyBB4Children_cons ok_98 (verifyBB4Children_cons ok_99 (verifyBB4Children_cons ok_100 (verifyBB4Children_cons ok_117 (verifyBB4Children_cons ok_118 (verifyBB4Children_cons ok_119 (verifyBB4Children_cons ok_120 (verifyBB4Children_cons ok_121 (verifyBB4Children_cons ok_122 (verifyBB4Children_cons ok_123 (verifyBB4Children_cons ok_124 (verifyBB4Children_nil)))))))))))))))))

private def c_126 : BB4Cert := N 6 [R 0 7 0, C 1 6, C 2 6, N 8 [R 2 13 1, L 3 8 2, L 3 7 2, L 3 6 2, C 0 10, C 3 8, C 2 7, H 9, R 2 9 1, L 3 8 2, L 3 7 2, H 13, R 0 10 0, C 5 4, R 2 7 0, H 9], R 0 7 0, C 6 2, R 6 1 0, R 3 4 1, R 4 3 0, R 2 10 0, N 9 [R 2 14 0, L 11 1 1, L 10 1 1, L 3 7 2, H 10, L 11 1 1, C 2 8, C 3 8, R 2 10 0, L 11 1 1, L 10 1 1, R 2 16 1, H 10, C 5 5, R 2 8 0, H 12], N 8 [H 16, L 1 20 2, H 18, L 3 6 2, C 0 11, C 2 8, H 10, H 9, H 12, H 19, H 14, H 13, R 0 11 0, R 2 8 0, H 10, H 9], R 0 7 0, R 1 6 1, R 6 1 0, N 8 [R 2 13 0, H 15, H 17, H 15, R 0 10 0, R 5 4 0, R 2 7 0, H 9, R 2 9 0, H 15, H 10, H 15, R 0 10 0, R 5 4 0, R 2 7 0, H 9]]
private theorem ok_126 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 2), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_126 = true := by decide

private def c_127 : BB4Cert := R 3 3 1
private theorem ok_127 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 3), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_127 = true := by decide

private def c_128 : BB4Cert := N 6 [L 0 7 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, L 0 9 2, C 7 2, C 2 9, L 3 6 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 4 13 2, L 1 8 1, L 4 15 3, L 6 4 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, C 4 4, C 7 2, C 2 7, L 3 5 1, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, L 2 9 2, L 1 7 1, H 27, L 6 3 1], L 3 4 1, C 0 8, C 4 4, C 2 5, N 7 [C 0 8, H 9, H 8, C 3 5, C 0 8, H 9, H 8, C 3 5, C 4 4, H 9, H 8, L 3 5 1, R 0 8 0, C 1 7, H 8, C 6 3], L 4 3 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, L 4 5 2, C 7 2, H 11, L 3 6 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 4 9 2, L 1 8 1, H 11, L 6 4 1], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, C 6 2, L 4 5 2, H 9, H 8, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, H 10, L 5 3 1, H 9, H 8], L 3 4 1, R 0 8 0, C 5 2, R 2 5 0, N 7 [C 6 4, C 4 5, C 2 6, C 3 6, R 0 8 0, H 9, H 8, R 3 5 1, C 6 2, L 4 5 2, H 10, L 3 6 1, R 0 8 0, R 1 7 1, H 8, R 6 3 0]]
private theorem ok_128 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 0), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_128 = true := by decide

private def c_129 : BB4Cert := N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, L 4 5 2, C 7 2, N 11 [C 0 12, C 13 1, C 12 1, C 3 9, C 0 12, C 13 1, C 12 1, C 3 9, C 4 8, C 2 13, C 2 11, L 3 9 1, H 25, C 1 11, R 12 1 0, H 13], L 3 6 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 5 6 1, L 1 8 1, N 11 [L 5 14 1, L 5 12 1, R 12 1 0, H 13, R 0 12 2, R 13 1 0, R 12 1 0, R 3 28 5, L 5 10 1, L 5 12 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1)]⟩, H 13, H 32, L 16 14 1, R 12 1 0, H 13], N 10 [L 0 11 2, L 7 4 1, L 8 3 2, L 3 8 1, C 0 14, L 6 5 1, H 12, H 11, L 4 7 2, L 7 4 1, H 12, L 3 8 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 2)]⟩, L 5 6 1, H 12, H 11]]
private theorem ok_129 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 1), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_129 = true := by decide

private def c_130 : BB4Cert := N 7 [C 0 8, N 9 [C 0 10, C 8 2, C 9 1, C 3 7, C 0 10, C 8 2, C 9 1, C 3 7, C 4 6, L 8 2 1, L 9 1 1, L 3 7 1, C 1 17, C 1 9, R 9 1 0, H 11], N 8 [C 0 9, C 8 2, C 8 1, C 3 6, C 0 9, C 8 2, C 8 1, C 3 6, C 4 5, L 8 2 1, L 8 1 1, L 3 6 1, R 0 9 0, C 1 8, R 8 1 0, H 10], C 3 5, C 0 8, N 9 [C 0 10, C 8 2, C 9 1, C 3 7, C 0 10, C 8 2, C 9 1, C 3 7, C 4 6, L 8 2 1, L 9 1 1, L 9 7 1, R 0 10 0, C 1 9, R 9 1 0, H 11], N 8 [C 0 9, C 8 2, C 8 1, C 3 6, C 0 9, C 8 2, C 8 1, C 3 6, C 4 5, L 8 2 1, L 8 1 1, C 2 12, R 0 9 0, C 1 8, R 8 1 0, H 10], C 3 5, C 4 4, N 9 [L 0 10 2, L 8 2 1, L 9 1 1, L 3 7 1, C 4 6, C 8 2, C 2 9, L 3 7 1, L 4 6 2, L 8 2 1, L 9 1 1, L 3 7 1, L 1 13 1, L 1 9 1, L 15 19 2, H 11], N 8 [L 0 9 2, L 8 2 1, L 8 1 1, L 3 6 1, H 9, C 8 2, C 2 7, C 7 2, L 4 5 2, L 8 2 1, L 8 1 1, L 3 6 1, H 9, C 5 4, R 2 7 0, C 6 4], L 3 5 1, R 0 8 0, C 1 7, N 8 [H 9, L 10 2 1, C 2 7, C 7 2, R 0 9 0, C 8 2, R 8 1 0, R 3 6 1, H 9, L 10 2 1, C 6 3, R 2 8 0, R 0 9 0, R 1 8 1, R 8 1 0, H 10], N 9 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 11, H 10, L 3 7 2, C 0 11, H 11, C 2 8, C 7 3, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 11, H 10, R 14 5 0, R 0 11 0, C 5 5, R 2 8 0, R 7 3 0]]
private theorem ok_130 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 2), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_130 = true := by decide

private def c_131 : BB4Cert := N 6 [L 0 7 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, L 0 9 2, C 7 2, C 2 9, L 3 6 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 3 14 1, L 1 8 1, L 5 30 2, H 10], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, C 4 4, C 7 2, C 2 7, L 3 5 1, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, L 2 9 2, L 1 7 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 1)]⟩, H 9], L 3 4 1, N 7 [C 0 8, H 9, H 8, C 3 5, C 0 8, H 9, H 8, C 3 5, C 4 4, H 9, H 8, L 3 5 1, R 0 8 0, C 1 7, H 8, R 0 11 0], L 3 5 1, C 2 5, C 3 5, L 4 3 2, N 8 [L 0 9 2, L 7 2 1, L 8 1 1, L 3 6 1, L 4 5 2, C 7 2, C 2 13, L 3 6 1, L 4 5 2, L 7 2 1, L 8 1 1, L 3 6 1, L 3 10 1, L 1 8 1, L 3 16 1, H 10], N 7 [L 0 8 2, L 7 2 1, L 7 1 1, L 3 5 1, H 8, L 3 6 1, C 2 9, C 6 2, L 4 4 2, L 7 2 1, L 7 1 1, L 3 5 1, H 8, L 5 3 1, R 6 11 1, C 6 4], L 3 4 1, N 7 [C 0 9, L 3 6 1, C 2 6, R 0 9 0, R 0 8 0, H 9, H 8, R 3 5 1, L 4 5 2, L 3 6 1, R 0 10 0, C 6 2, R 0 8 0, R 1 7 1, H 8, R 0 11 0], C 5 2, R 2 5 0, N 9 [L 0 11 3, L 5 14 2, R 6 9 0, L 3 10 2, R 0 11 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 3), (1, 3, 1), (1, 3, 3), (2, 0, 1), (2, 2, 1), (3, 0, 0), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 2 8 0, R 7 3 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 15 7 0, C 6 5, R 6 5 0, R 0 11 0, R 5 5 1, R 2 8 0, R 7 3 0]]
private theorem ok_131 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_131 = true := by decide

private def c_132 : BB4Cert := R 0 6 0
private theorem ok_132 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 0), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_132 = true := by decide

private def c_133 : BB4Cert := R 1 5 1
private theorem ok_133 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 1), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_133 = true := by decide

private def c_134 : BB4Cert := N 6 [N 7 [C 0 9, C 0 13, C 2 6, H 8, R 0 8 0, C 0 13, R 0 9 0, R 3 5 1, H 23, R 2 7 0, H 9, H 8, R 0 8 0, R 1 7 1, C 6 2, H 10], C 5 2, R 2 5 0, N 7 [H 8, C 3 10, C 2 6, C 3 6, R 0 8 0, C 3 10, H 10, R 3 5 1, H 8, R 2 7 0, L 3 8 2, H 15, R 0 8 0, R 1 7 1, C 6 2, H 9], R 0 7 0, C 6 2, R 6 1 0, R 3 4 1, N 7 [L 0 9 3, L 4 9 3, R 2 10 0, H 8, R 0 9 0, R 5 3 0, R 2 6 0, H 8, H 12, H 10, H 9, H 8, R 0 9 0, R 5 3 0, R 2 6 0, H 8], R 2 6 0, N 8 [R 0 9 0, C 1 8, L 12 1 1, H 10, R 0 9 0, L 19 1 1, L 16 1 1, R 3 6 1, R 4 5 0, R 2 12 0, L 12 1 1, H 10, R 0 9 0, R 1 8 1, R 6 3 1, H 10], N 7 [H 8, L 5 20 2, R 2 10 0, L 3 6 2, H 8, R 5 3 0, R 2 6 0, R 3 6 1, H 8, R 2 14 0, L 6 10 1, H 15, H 8, R 5 3 0, R 2 6 0, H 10], R 0 7 0, R 1 6 1, R 6 1 0, N 8 [L 0 11 4, H 11, R 2 11 0, H 9, R 0 10 0, R 5 4 0, R 2 7 0, H 9, H 14, H 11, H 10, H 9, R 0 10 0, R 5 4 0, R 2 7 0, H 9]]
private theorem ok_134 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 2), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_134 = true := by decide

private def c_135 : BB4Cert := N 7 [L 0 9 3, N 12 [L 0 13 3, L 11 2 1, L 12 1 1, L 3 10 2, H 19, C 11 2, H 16, L 3 10 2, L 4 9 3, L 11 2 1, L 12 1 1, H 16, H 19, L 1 12 2, H 16, L 9 4 1], N 12 [C 2 12, C 5 8, R 2 11 0, C 3 12, R 0 13 0, H 14, H 13, R 3 10 1, C 7 6, C 11 2, H 15, L 9 6 2, R 0 13 0, R 1 12 1, H 13, R 6 7 2], N 8 [L 0 9 3, H 10, H 9, L 3 6 2, C 4 5, H 10, H 9, R 3 10 1, L 4 5 3, H 10, H 9, L 8 6 1, R 4 5 0, R 1 14 1, H 9, L 3 8 2], R 0 9 0, R 5 3 0, R 2 6 0, N 8 [R 0 9 0, C 1 8, H 9, C 3 9, R 0 9 0, H 10, H 9, R 3 6 1, R 4 5 0, C 13 2, H 9, L 11 6 1, R 0 9 0, R 1 8 1, H 9, R 6 3 1], N 11 [L 7 5 1, L 5 7 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 1), (2, 1, 1), (2, 2, 1), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, L 3 11 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 19, R 2 10 1, R 3 10 2, L 7 5 1, C 10 2, H 14, L 9 6 3, L 7 7 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 29, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩], N 9 [H 12, H 14, R 2 13 0, L 3 8 2, R 0 17 0, R 8 9 0, R 2 8 0, R 3 8 1, H 12, C 8 2, H 12, L 9 6 1, R 0 13 0, R 5 5 1, R 2 8 0, R 6 5 2], N 9 [C 0 20, H 11, H 10, L 3 7 2, H 11, H 13, C 2 8, C 3 8, C 7 6, H 11, H 10, L 9 6 1, R 0 13 0, C 5 5, R 2 8 0, C 6 5], N 8 [L 7 9 1, H 10, H 9, L 3 6 2, L 6 9 1, H 12, H 11, C 3 8, L 7 5 1, H 10, H 9, L 8 6 1, C 7 2, R 1 10 1, H 11, R 6 5 2], R 0 9 0, R 5 3 0, R 2 6 0, N 8 [C 6 4, C 5 4, R 2 7 0, C 3 8, R 0 9 0, H 10, H 9, R 3 6 1, C 7 2, C 8 2, H 11, L 8 6 1, R 0 9 0, R 1 8 1, H 9, R 6 3 1]]
private theorem ok_135 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 3), none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_135 = true := by decide

private def c_136 : BB4Cert := N 5 [c_88, c_89, c_90, c_91, c_92, c_125, c_126, c_127, c_128, c_129, c_130, c_131, c_132, c_133, c_134, c_135]
private theorem ok_136 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 1 0 0), none⟩ 3 false c_136 = true := by
  unfold c_136
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_88 (verifyBB4Children_cons ok_89 (verifyBB4Children_cons ok_90 (verifyBB4Children_cons ok_91 (verifyBB4Children_cons ok_92 (verifyBB4Children_cons ok_125 (verifyBB4Children_cons ok_126 (verifyBB4Children_cons ok_127 (verifyBB4Children_cons ok_128 (verifyBB4Children_cons ok_129 (verifyBB4Children_cons ok_130 (verifyBB4Children_cons ok_131 (verifyBB4Children_cons ok_132 (verifyBB4Children_cons ok_133 (verifyBB4Children_cons ok_134 (verifyBB4Children_cons ok_135 (verifyBB4Children_nil)))))))))))))))))

private def c_137 : BB4Cert := L 0 6 2
private theorem ok_137 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_137 = true := by decide

private def c_138 : BB4Cert := L 4 2 1
private theorem ok_138 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 1), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_138 = true := by decide

private def c_139 : BB4Cert := L 5 1 1
private theorem ok_139 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_139 = true := by decide

private def c_140 : BB4Cert := L 3 3 1
private theorem ok_140 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 3), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_140 = true := by decide

private def c_141 : BB4Cert := N 7 [N 8 [C 0 9, C 0 11, C 0 10, C 3 6, C 0 9, C 0 11, C 0 10, C 3 6, C 6 3, C 4 5, C 8 2, L 3 6 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, C 1 8, R 0 10 1, L 0 11 2], C 0 11, C 2 6, N 8 [C 0 9, C 0 11, C 0 10, C 3 6, C 0 9, C 0 11, C 0 10, C 3 6, C 6 3, C 4 5, H 10, L 3 6 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 0), (0, 1, 2), (0, 2, 0), (0, 2, 2), (0, 3, 0), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 1, 1), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 3, 1)]⟩, C 1 8, R 0 10 1, L 3 8 1], R 0 8 1, R 0 10 1, R 0 9 1, N 16 [C 8 12, C 1 16, R 0 18 1, C 3 17, R 0 17 1, R 0 19 1, R 0 18 1, R 3 14 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 2), (0, 2, 0), (0, 2, 2), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, C 9 8, H 18, L 11 9 2, R 8 12 3, R 1 16 2, R 0 18 1, R 15 3 0], N 8 [L 0 9 2, L 0 11 2, C 5 4, L 3 6 1, C 0 10, C 6 4, C 2 7, H 9, L 6 3 2, L 4 5 2, C 8 2, L 3 6 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 2, 0), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, C 7 2, H 20, H 9], L 4 5 2, N 9 [C 0 10, C 0 12, C 0 11, C 3 7, C 0 10, C 0 12, C 0 11, C 3 7, C 6 4, C 4 6, H 11, L 3 7 1, H 23, C 1 9, R 0 11 1, H 13], N 8 [L 0 9 2, L 0 11 2, C 5 4, L 3 6 1, H 9, L 3 7 1, C 2 7, C 3 7, L 6 3 2, L 4 5 2, H 10, L 3 6 1, H 9, C 7 2, R 0 22 1, R 8 5 0], N 22 [L 0 25 4, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 2, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, C 13 10, H 23, R 0 24 1, R 0 38 1, R 2 21 1, H 23, L 20 5 3, C 21 2, H 24, H 23, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 2, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 2, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, H 40, H 23], G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 2, 2), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, R 0 9 1, N 10 [H 11, C 7 4, C 9 10, C 3 10, R 0 11 1, R 0 13 1, R 0 12 1, R 3 21 2, H 11, C 9 2, H 14, L 9 8 2, H 29, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 2, 2), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 0 12 1, R 8 3 1]]
private theorem ok_141 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_141 = true := by decide

private def c_142 : BB4Cert := C 4 2
private theorem ok_142 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_142 = true := by decide

private def c_143 : BB4Cert := C 2 5
private theorem ok_143 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 2), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_143 = true := by decide

private def c_144 : BB4Cert := L 3 3 1
private theorem ok_144 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 3), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_144 = true := by decide

private def c_145 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, L 0 9 2, L 4 5 1, C 5 4, L 3 6 1, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, L 1 12 1, L 1 8 1, L 1 12 1, L 0 11 2]
private theorem ok_145 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_145 = true := by decide

private def c_146 : BB4Cert := L 4 5 1
private theorem ok_146 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_146 = true := by decide

private def c_147 : BB4Cert := L 2 6 2
private theorem ok_147 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_147 = true := by decide

private def c_148 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, L 0 9 2, L 4 5 1, C 5 4, L 3 6 1, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, L 1 12 1, L 1 8 1, H 10, L 3 8 1]
private theorem ok_148 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_148 = true := by decide

private def c_149 : BB4Cert := N 16 [L 21 21 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, L 3 17 3, R 8 10 0, R 7 10 0, R 8 19 1, H 17, R 6 14 0, L 20 13 3, L 16 6 1, L 20 14 2, R 8 10 0, R 7 10 0, H 38, H 17]
private theorem ok_149 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_149 = true := by decide

private def c_150 : BB4Cert := N 10 [L 0 11 2, L 4 7 1, L 5 6 2, L 3 8 1, C 0 18, C 4 8, L 2 9 2, H 11, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 3, 0), (3, 0, 0), (3, 0, 2)]⟩, L 4 7 1, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (4, 5), (3, 3), (0, 1), (6, 7), (8, 9), (10, 11), (0, 1), (6, 7), (8, 9), (6, 7)], [(0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 2, 6), (0, 2, 7), (0, 6, 6), (0, 6, 7), (0, 7, 6), (0, 7, 7), (1, 0, 2), (1, 0, 6), (1, 1, 0), (1, 1, 4), (1, 1, 5), (1, 1, 8), (1, 1, 9), (1, 1, 11), (1, 2, 2), (1, 2, 6), (1, 2, 7), (1, 2, 10), (1, 4, 5), (1, 4, 9), (1, 4, 11), (1, 5, 5), (1, 5, 9), (1, 5, 11), (1, 6, 2), (1, 6, 6), (1, 6, 7), (1, 6, 10), (1, 7, 2), (1, 7, 6), (1, 7, 7), (1, 7, 10), (2, 0, 1), (2, 0, 4), (2, 0, 8), (2, 0, 10), (2, 1, 4), (2, 1, 8), (2, 1, 10), (2, 4, 4), (2, 4, 8), (2, 4, 10), (2, 5, 4), (2, 5, 8), (2, 5, 10), (3, 0, 0), (3, 0, 4), (3, 0, 8)]⟩, L 3 8 1, R 70 26 2, C 7 4, L 1 12 1, H 11]
private theorem ok_150 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_150 = true := by decide

private def c_151 : BB4Cert := N 15 [L 0 17 3, L 7 33 4, H 26, H 16, R 17 3 0, R 7 9 0, H 31, H 16, H 20, H 18, H 17, H 16, R 17 3 0, R 7 9 0, H 32, H 16]
private theorem ok_151 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_151 = true := by decide

private def c_152 : BB4Cert := L 1 8 1
private theorem ok_152 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_152 = true := by decide

private def c_153 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, C 0 14, C 6 4, L 2 7 2, H 9, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, C 7 2, L 1 10 1, H 9]
private theorem ok_153 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_153 = true := by decide

private def c_154 : BB4Cert := L 4 5 1
private theorem ok_154 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_154 = true := by decide

private def c_155 : BB4Cert := N 9 [L 0 10 2, L 4 6 1, L 5 5 1, L 3 7 1, C 0 14, C 4 6, C 2 13, L 3 7 1, C 6 4, L 4 6 1, L 5 5 1, L 3 7 1, H 23, L 1 9 1, H 11, R 18 5 0]
private theorem ok_155 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_155 = true := by decide

private def c_156 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, H 9, L 3 7 1, L 2 7 2, L 3 7 1, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, H 9, C 7 2, L 1 10 1, R 13 5 0]
private theorem ok_156 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_156 = true := by decide

private def c_157 : BB4Cert := N 32 [L 0 37 4, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, L 15 18 2, H 33, R 0 36 4, R 34 18 1, H 34, H 33, L 34 5 1, C 31 2, H 34, H 33, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, H 34, H 33]
private theorem ok_157 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 0), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_157 = true := by decide

private def c_158 : BB4Cert := L 1 10 1
private theorem ok_158 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_158 = true := by decide

private def c_159 : BB4Cert := N 9 [L 0 11 2, L 4 9 1, L 2 8 2, H 10, R 0 12 2, H 24, H 11, H 10, H 14, H 12, H 11, H 10, G ⟨5, [0, 1, 2, 3, 6, 7, 14, 15, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 10, 13, 14, 15, 26, 28, 29, 30, 31], [(0, 0, 0), (0, 0, 10), (0, 0, 26), (0, 1, 7), (0, 1, 15), (0, 1, 31), (0, 3, 3), (0, 3, 7), (0, 3, 15), (0, 3, 31), (0, 7, 1), (0, 7, 3), (0, 7, 7), (0, 7, 15), (0, 7, 31), (0, 15, 0), (0, 15, 1), (0, 15, 3), (0, 15, 7), (0, 15, 15), (0, 15, 31), (0, 31, 0), (0, 31, 1), (0, 31, 3), (0, 31, 7), (0, 31, 15), (0, 31, 31), (1, 0, 2), (1, 0, 30), (1, 1, 0), (1, 1, 5), (1, 1, 13), (1, 1, 29), (1, 1, 30), (1, 3, 14), (1, 3, 30), (1, 7, 6), (1, 7, 14), (1, 7, 30), (1, 15, 2), (1, 15, 6), (1, 15, 14), (1, 15, 30), (1, 31, 0), (1, 31, 2), (1, 31, 6), (1, 31, 14), (1, 31, 30), (2, 0, 1), (2, 0, 4), (2, 0, 28), (2, 0, 29), (2, 1, 29), (2, 3, 2), (2, 3, 6), (2, 3, 13), (2, 3, 14), (2, 3, 29), (2, 3, 30), (2, 7, 5), (2, 7, 13), (2, 7, 29), (2, 15, 1), (2, 15, 5), (2, 15, 13), (2, 15, 29), (2, 31, 1), (2, 31, 5), (2, 31, 13), (2, 31, 29), (3, 0, 0), (3, 0, 14), (3, 0, 30), (3, 2, 14), (3, 2, 30), (3, 6, 6), (3, 6, 14), (3, 6, 30), (3, 14, 2), (3, 14, 6), (3, 14, 14), (3, 14, 30), (3, 30, 0), (3, 30, 2), (3, 30, 6), (3, 30, 14), (3, 30, 30)]⟩, H 30, H 11, H 10]
private theorem ok_159 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_159 = true := by decide

private def c_160 : BB4Cert := N 10 [H 11, C 7 4, L 1 12 1, L 3 10 1, H 11, H 17, H 15, H 15, H 11, C 9 2, H 14, L 3 10 1, H 11, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 2), (1, 0, 2), (1, 0, 6), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 3, 2), (1, 3, 3), (1, 3, 6), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 7, 5), (1, 7, 6), (1, 7, 7), (2, 0, 1), (2, 0, 4), (2, 0, 5), (2, 1, 5), (2, 3, 1), (2, 3, 5), (2, 7, 1), (2, 7, 5), (3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 0, 6), (3, 2, 2), (3, 2, 6), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3), (3, 3, 4), (3, 3, 5), (3, 3, 6), (3, 3, 7), (3, 6, 0), (3, 6, 2), (3, 6, 4), (3, 6, 6), (3, 7, 0), (3, 7, 1), (3, 7, 2), (3, 7, 3), (3, 7, 4), (3, 7, 5), (3, 7, 6), (3, 7, 7)]⟩, H 34, R 11 3 0]
private theorem ok_160 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_160 = true := by decide

private def c_161 : BB4Cert := N 7 [c_145, c_146, c_147, c_148, c_149, c_150, c_151, c_152, c_153, c_154, c_155, c_156, c_157, c_158, c_159, c_160]
private theorem ok_161 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_161 = true := by
  unfold c_161
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_145 (verifyBB4Children_cons ok_146 (verifyBB4Children_cons ok_147 (verifyBB4Children_cons ok_148 (verifyBB4Children_cons ok_149 (verifyBB4Children_cons ok_150 (verifyBB4Children_cons ok_151 (verifyBB4Children_cons ok_152 (verifyBB4Children_cons ok_153 (verifyBB4Children_cons ok_154 (verifyBB4Children_cons ok_155 (verifyBB4Children_cons ok_156 (verifyBB4Children_cons ok_157 (verifyBB4Children_cons ok_158 (verifyBB4Children_cons ok_159 (verifyBB4Children_cons ok_160 (verifyBB4Children_nil)))))))))))))))))

private def c_162 : BB4Cert := L 4 2 1
private theorem ok_162 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 1), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_162 = true := by decide

private def c_163 : BB4Cert := L 5 1 1
private theorem ok_163 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 2), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_163 = true := by decide

private def c_164 : BB4Cert := L 3 3 1
private theorem ok_164 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 3), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_164 = true := by decide

private def c_165 : BB4Cert := N 8 [C 0 10, C 0 10, C 2 7, H 9, R 0 9 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 0), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, R 8 15 0, L 1 9 1, L 9 3 1, L 0 10 2, H 10, H 9, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, L 1 11 1, H 31, L 0 14 2]
private theorem ok_165 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_165 = true := by decide

private def c_166 : BB4Cert := L 1 15 1
private theorem ok_166 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 1), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_166 = true := by decide

private def c_167 : BB4Cert := L 1 9 1
private theorem ok_167 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 2), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_167 = true := by decide

private def c_168 : BB4Cert := N 8 [H 9, C 3 7, C 2 7, C 3 7, R 0 9 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 0), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 1, 1), (3, 2, 0), (3, 2, 2), (3, 3, 1)]⟩, H 23, L 1 9 1, H 9, L 3 7 1, H 12, L 3 7 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 1, 1), (3, 2, 0), (3, 2, 2), (3, 3, 1)]⟩, L 1 11 1, H 29, L 3 11 1]
private theorem ok_168 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 3), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_168 = true := by decide

private def c_169 : BB4Cert := R 0 8 1
private theorem ok_169 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 0), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_169 = true := by decide

private def c_170 : BB4Cert := R 28 14 0
private theorem ok_170 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_170 = true := by decide

private def c_171 : BB4Cert := R 2 18 1
private theorem ok_171 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 2), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_171 = true := by decide

private def c_172 : BB4Cert := N 19 [L 8 15 1, L 9 11 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, L 3 23 2, H 20, R 3 18 3, R 2 18 2, R 3 18 3, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, L 9 11 1, H 21, L 14 12 2, H 20, R 103 24 0, R 8 26 4, R 20 3 0]
private theorem ok_172 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_172 = true := by decide

private def c_173 : BB4Cert := N 8 [L 0 10 2, L 1 18 1, L 2 7 2, H 9, R 0 10 1, C 6 4, R 2 7 1, H 9, L 9 3 1, L 4 9 2, H 10, H 9, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 1, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, C 7 2, H 23, H 9]
private theorem ok_173 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_173 = true := by decide

private def c_174 : BB4Cert := L 4 6 2
private theorem ok_174 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 1), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_174 = true := by decide

private def c_175 : BB4Cert := N 9 [L 1 13 1, C 1 9, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (2, 3, 3), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, H 13, R 0 10 1, H 27, R 2 22 1, R 3 7 2, C 6 4, L 1 9 1, H 11, H 13, H 23, R 1 9 2, R 8 19 0, H 13]
private theorem ok_175 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_175 = true := by decide

private def c_176 : BB4Cert := N 8 [H 9, L 3 7 1, L 2 7 2, L 3 7 1, H 9, L 3 9 1, R 2 7 1, R 3 7 2, H 9, L 3 7 1, H 12, L 3 7 1, H 9, C 7 2, R 9 30 3, R 8 5 0]
private theorem ok_176 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_176 = true := by decide

private def c_177 : BB4Cert := N 25 [L 0 29 4, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, L 13 13 2, H 26, R 0 28 2, R 99 114 0, H 27, H 26, L 26 5 1, C 24 2, H 27, H 26, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, H 27, H 26]
private theorem ok_177 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 0), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_177 = true := by decide

private def c_178 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩
private theorem ok_178 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_178 = true := by decide

private def c_179 : BB4Cert := N 30 [L 13 19 1, L 16 15 1, G ⟨4, [0, 1, 2, 3, 6, 7, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 1, 2), (0, 1, 6), (0, 1, 14), (0, 15, 0), (0, 15, 2), (0, 15, 6), (0, 15, 14), (1, 0, 2), (1, 0, 14), (1, 1, 0), (1, 1, 14), (1, 3, 1), (1, 3, 3), (1, 3, 6), (1, 3, 7), (1, 3, 14), (1, 3, 15), (1, 7, 2), (1, 7, 6), (1, 7, 14), (1, 15, 0), (1, 15, 1), (1, 15, 2), (1, 15, 3), (1, 15, 6), (1, 15, 7), (1, 15, 14), (1, 15, 15), (2, 0, 1), (2, 0, 4), (2, 0, 12), (2, 0, 13), (2, 1, 13), (2, 3, 5), (2, 3, 13), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 4), (2, 7, 5), (2, 7, 7), (2, 7, 12), (2, 7, 13), (2, 7, 15), (2, 15, 0), (2, 15, 1), (2, 15, 3), (2, 15, 4), (2, 15, 5), (2, 15, 7), (2, 15, 12), (2, 15, 13), (2, 15, 15), (3, 0, 0), (3, 0, 6), (3, 0, 14), (3, 2, 6), (3, 2, 14), (3, 6, 2), (3, 6, 6), (3, 6, 14), (3, 14, 0), (3, 14, 1), (3, 14, 2), (3, 14, 3), (3, 14, 6), (3, 14, 7), (3, 14, 14), (3, 14, 15)]⟩, L 14 19 2, H 31, R 55 60 0, R 2 60 2, R 3 30 3, G ⟨4, [0, 1, 2, 3, 6, 7, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 1, 2), (0, 1, 6), (0, 1, 14), (0, 7, 2), (0, 7, 6), (0, 7, 14), (0, 15, 0), (0, 15, 2), (0, 15, 6), (0, 15, 14), (1, 0, 2), (1, 0, 14), (1, 1, 0), (1, 1, 14), (1, 3, 1), (1, 3, 3), (1, 3, 6), (1, 3, 7), (1, 3, 14), (1, 3, 15), (1, 7, 2), (1, 7, 6), (1, 7, 14), (1, 15, 0), (1, 15, 1), (1, 15, 2), (1, 15, 3), (1, 15, 6), (1, 15, 7), (1, 15, 14), (1, 15, 15), (2, 0, 1), (2, 0, 4), (2, 0, 12), (2, 0, 13), (2, 1, 13), (2, 3, 5), (2, 3, 13), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 5), (2, 7, 7), (2, 7, 13), (2, 7, 15), (2, 15, 0), (2, 15, 1), (2, 15, 3), (2, 15, 5), (2, 15, 7), (2, 15, 13), (2, 15, 15), (3, 0, 0), (3, 0, 6), (3, 0, 14), (3, 2, 6), (3, 2, 14), (3, 6, 2), (3, 6, 6), (3, 6, 14), (3, 14, 0), (3, 14, 1), (3, 14, 2), (3, 14, 3), (3, 14, 6), (3, 14, 7), (3, 14, 14), (3, 14, 15)]⟩, L 16 15 1, H 32, C 28 4, H 31, R 163 21 0, R 31 17 0, G ⟨4, [0, 1, 2, 3, 6, 7, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 1, 2), (0, 1, 6), (0, 1, 14), (0, 7, 6), (0, 7, 14), (0, 15, 0), (0, 15, 6), (0, 15, 14), (1, 0, 2), (1, 0, 14), (1, 1, 0), (1, 1, 6), (1, 1, 14), (1, 3, 1), (1, 3, 2), (1, 3, 3), (1, 3, 6), (1, 3, 7), (1, 3, 14), (1, 3, 15), (1, 6, 3), (1, 6, 6), (1, 6, 14), (1, 7, 2), (1, 7, 3), (1, 7, 6), (1, 7, 14), (1, 11, 2), (1, 11, 3), (1, 11, 6), (1, 11, 14), (1, 13, 2), (1, 13, 3), (1, 13, 6), (1, 13, 14), (1, 14, 3), (1, 14, 6), (1, 14, 14), (1, 15, 0), (1, 15, 2), (1, 15, 3), (1, 15, 6), (1, 15, 7), (1, 15, 14), (1, 15, 15), (2, 0, 1), (2, 0, 4), (2, 0, 12), (2, 0, 13), (2, 1, 5), (2, 1, 13), (2, 3, 5), (2, 3, 12), (2, 3, 13), (2, 6, 5), (2, 6, 13), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 5), (2, 7, 7), (2, 7, 12), (2, 7, 13), (2, 7, 15), (2, 11, 1), (2, 11, 5), (2, 11, 12), (2, 11, 13), (2, 13, 1), (2, 13, 5), (2, 13, 13), (2, 14, 5), (2, 14, 13), (2, 15, 1), (2, 15, 3), (2, 15, 5), (2, 15, 7), (2, 15, 12), (2, 15, 13), (2, 15, 15), (3, 0, 0), (3, 0, 6), (3, 0, 14), (3, 2, 2), (3, 2, 6), (3, 2, 14), (3, 6, 0), (3, 6, 2), (3, 6, 6), (3, 6, 14), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7), (3, 7, 15), (3, 10, 0), (3, 10, 2), (3, 10, 6), (3, 10, 14), (3, 11, 0), (3, 11, 1), (3, 11, 3), (3, 11, 7), (3, 11, 15), (3, 12, 2), (3, 12, 6), (3, 12, 14), (3, 13, 0), (3, 13, 1), (3, 13, 3), (3, 13, 7), (3, 13, 15), (3, 14, 0), (3, 14, 1), (3, 14, 2), (3, 14, 3), (3, 14, 6), (3, 14, 7), (3, 14, 14), (3, 14, 15), (3, 15, 0), (3, 15, 1), (3, 15, 3), (3, 15, 7), (3, 15, 15)]⟩]
private theorem ok_179 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_179 = true := by decide

private def c_180 : BB4Cert := N 10 [H 11, C 7 4, L 9 13 2, C 3 11, R 0 11 1, R 34 21 0, R 9 13 0, R 3 25 3, H 11, C 9 2, H 14, L 9 9 2, H 32, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 14 42 6, R 8 3 1]
private theorem ok_180 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_180 = true := by decide

private def c_181 : BB4Cert := N 7 [c_165, c_166, c_167, c_168, c_169, c_170, c_171, c_172, c_173, c_174, c_175, c_176, c_177, c_178, c_179, c_180]
private theorem ok_181 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_181 = true := by
  unfold c_181
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_165 (verifyBB4Children_cons ok_166 (verifyBB4Children_cons ok_167 (verifyBB4Children_cons ok_168 (verifyBB4Children_cons ok_169 (verifyBB4Children_cons ok_170 (verifyBB4Children_cons ok_171 (verifyBB4Children_cons ok_172 (verifyBB4Children_cons ok_173 (verifyBB4Children_cons ok_174 (verifyBB4Children_cons ok_175 (verifyBB4Children_cons ok_176 (verifyBB4Children_cons ok_177 (verifyBB4Children_cons ok_178 (verifyBB4Children_cons ok_179 (verifyBB4Children_cons ok_180 (verifyBB4Children_nil)))))))))))))))))

private def c_182 : BB4Cert := L 1 5 1
private theorem ok_182 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_182 = true := by decide

private def c_183 : BB4Cert := L 7 15 2
private theorem ok_183 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 0 0 0)⟩ 3 false c_183 = true := by decide

private def c_184 : BB4Cert := L 9 11 1
private theorem ok_184 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 0 0 1)⟩ 3 false c_184 = true := by decide

private def c_185 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 2), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩
private theorem ok_185 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 0 0 2)⟩ 3 false c_185 = true := by decide

private def c_186 : BB4Cert := N 21 [H 22, L 7 27 2, L 13 9 3, L 3 20 2, H 22, R 4 19 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0)]⟩, L 3 23 2, H 22, L 15 8 3, L 3 21 2, L 3 20 2, H 22, L 7 17 2, L 7 15 2, L 3 22 2]
private theorem ok_186 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 0 0 3)⟩ 3 false c_186 = true := by decide

private def c_187 : BB4Cert := N 20 [G ⟨4, [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 6, 0), (0, 6, 4), (0, 6, 12), (0, 12, 0), (0, 12, 1), (0, 12, 3), (0, 12, 7), (0, 12, 15), (0, 14, 0), (0, 14, 4), (0, 14, 12), (1, 0, 2), (1, 0, 14), (1, 1, 0), (1, 1, 6), (1, 1, 14), (1, 3, 2), (1, 3, 6), (1, 3, 14), (1, 6, 2), (1, 6, 6), (1, 6, 14), (1, 7, 2), (1, 7, 6), (1, 7, 14), (1, 8, 2), (1, 8, 14), (1, 9, 0), (1, 9, 6), (1, 9, 14), (1, 11, 2), (1, 11, 6), (1, 11, 14), (1, 12, 2), (1, 12, 14), (1, 13, 0), (1, 13, 2), (1, 13, 6), (1, 13, 14), (1, 14, 2), (1, 14, 6), (1, 14, 14), (1, 15, 2), (1, 15, 6), (1, 15, 14), (2, 0, 1), (2, 0, 4), (2, 0, 12), (2, 0, 13), (2, 1, 2), (2, 1, 5), (2, 1, 6), (2, 1, 13), (2, 1, 14), (2, 3, 1), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 3, 7), (2, 3, 12), (2, 3, 13), (2, 3, 15), (2, 6, 1), (2, 6, 4), (2, 6, 5), (2, 6, 12), (2, 6, 13), (2, 7, 2), (2, 7, 4), (2, 7, 5), (2, 7, 6), (2, 7, 12), (2, 7, 13), (2, 7, 14), (2, 8, 1), (2, 8, 4), (2, 8, 12), (2, 8, 13), (2, 9, 2), (2, 9, 5), (2, 9, 6), (2, 9, 13), (2, 9, 14), (2, 11, 1), (2, 11, 3), (2, 11, 4), (2, 11, 5), (2, 11, 7), (2, 11, 12), (2, 11, 13), (2, 11, 15), (2, 12, 1), (2, 12, 4), (2, 12, 12), (2, 12, 13), (2, 13, 2), (2, 13, 5), (2, 13, 6), (2, 13, 13), (2, 13, 14), (2, 14, 1), (2, 14, 4), (2, 14, 5), (2, 14, 12), (2, 14, 13), (2, 15, 1), (2, 15, 2), (2, 15, 3), (2, 15, 4), (2, 15, 5), (2, 15, 6), (2, 15, 7), (2, 15, 12), (2, 15, 13), (2, 15, 14), (2, 15, 15), (3, 0, 0), (3, 0, 6), (3, 0, 14), (3, 2, 2), (3, 2, 6), (3, 2, 14), (3, 6, 0), (3, 6, 1), (3, 6, 2), (3, 6, 3), (3, 6, 6), (3, 6, 7), (3, 6, 14), (3, 6, 15), (3, 8, 0), (3, 8, 6), (3, 8, 14), (3, 10, 2), (3, 10, 6), (3, 10, 14), (3, 12, 0), (3, 12, 2), (3, 12, 6), (3, 12, 14), (3, 14, 0), (3, 14, 1), (3, 14, 2), (3, 14, 3), (3, 14, 6), (3, 14, 7), (3, 14, 14), (3, 14, 15)]⟩, R 22 1 0, R 21 1 0, C 8 13, R 0 21 2, R 22 1 0, R 21 1 0, R 3 18 3, H 22, G ⟨4, [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 12, 0), (0, 12, 1), (0, 12, 3), (0, 12, 7), (0, 12, 15), (1, 0, 2), (1, 0, 14), (1, 1, 0), (1, 1, 6), (1, 1, 14), (1, 3, 2), (1, 3, 6), (1, 3, 14), (1, 6, 2), (1, 6, 6), (1, 6, 14), (1, 7, 2), (1, 7, 6), (1, 7, 14), (1, 8, 2), (1, 8, 14), (1, 9, 0), (1, 9, 6), (1, 9, 14), (1, 11, 2), (1, 11, 6), (1, 11, 14), (1, 12, 2), (1, 12, 14), (1, 13, 6), (1, 13, 14), (1, 14, 2), (1, 14, 6), (1, 14, 14), (1, 15, 2), (1, 15, 6), (1, 15, 14), (2, 0, 1), (2, 0, 4), (2, 0, 12), (2, 0, 13), (2, 1, 2), (2, 1, 5), (2, 1, 6), (2, 1, 13), (2, 1, 14), (2, 3, 1), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 3, 7), (2, 3, 12), (2, 3, 13), (2, 3, 15), (2, 6, 4), (2, 6, 12), (2, 6, 13), (2, 7, 2), (2, 7, 4), (2, 7, 5), (2, 7, 6), (2, 7, 12), (2, 7, 13), (2, 7, 14), (2, 8, 1), (2, 8, 4), (2, 8, 12), (2, 8, 13), (2, 9, 2), (2, 9, 5), (2, 9, 6), (2, 9, 13), (2, 9, 14), (2, 11, 1), (2, 11, 3), (2, 11, 4), (2, 11, 5), (2, 11, 7), (2, 11, 12), (2, 11, 13), (2, 11, 15), (2, 12, 1), (2, 12, 4), (2, 12, 12), (2, 12, 13), (2, 13, 2), (2, 13, 5), (2, 13, 6), (2, 13, 13), (2, 13, 14), (2, 14, 4), (2, 14, 12), (2, 14, 13), (2, 15, 1), (2, 15, 2), (2, 15, 3), (2, 15, 4), (2, 15, 5), (2, 15, 6), (2, 15, 7), (2, 15, 12), (2, 15, 13), (2, 15, 14), (2, 15, 15), (3, 0, 0), (3, 0, 6), (3, 0, 14), (3, 2, 2), (3, 2, 6), (3, 2, 14), (3, 6, 0), (3, 6, 1), (3, 6, 2), (3, 6, 3), (3, 6, 6), (3, 6, 7), (3, 6, 14), (3, 6, 15), (3, 8, 0), (3, 8, 6), (3, 8, 14), (3, 10, 2), (3, 10, 6), (3, 10, 14), (3, 12, 6), (3, 12, 14), (3, 14, 0), (3, 14, 1), (3, 14, 2), (3, 14, 3), (3, 14, 6), (3, 14, 7), (3, 14, 14), (3, 14, 15)]⟩, R 0 32 2, L 8 13 1, R 0 33 2, R 1 20 3, R 21 1 0, H 22]
private theorem ok_187 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 0 1 0)⟩ 3 false c_187 = true := by decide

private def c_188 : BB4Cert := N 20 [G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 2, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 2), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, R 22 1 0, R 21 1 0, C 8 13, R 0 21 2, R 22 1 0, R 21 1 0, R 3 18 3, H 23, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1)]⟩, R 33 1 0, L 8 13 1, R 34 1 0, R 1 20 3, R 21 1 0, R 25 1 0]
private theorem ok_188 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 0 1 1)⟩ 3 false c_188 = true := by decide

private def c_189 : BB4Cert := R 2 18 2
private theorem ok_189 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 0 1 2)⟩ 3 false c_189 = true := by decide

private def c_190 : BB4Cert := R 3 18 3
private theorem ok_190 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_190 = true := by decide

private def c_191 : BB4Cert := N 21 [H 22, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1)]⟩, L 7 15 2, H 23, H 22, R 24 1 0, R 59 1 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1)]⟩, H 22, L 15 10 3, C 18 4, H 23, H 22, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1)]⟩, H 23]
private theorem ok_191 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 1 0 0)⟩ 3 false c_191 = true := by decide

private def c_192 : BB4Cert := L 9 11 1
private theorem ok_192 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 1 0 1)⟩ 3 false c_192 = true := by decide

private def c_193 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 2, 2), (1, 3, 2), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩
private theorem ok_193 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 1 0 2)⟩ 3 false c_193 = true := by decide

private def c_194 : BB4Cert := N 21 [H 22, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0)]⟩, L 13 9 3, L 14 9 2, H 22, R 26 1 0, L 11 13 1, L 14 12 2, H 22, L 15 8 3, L 14 10 2, L 14 9 2, H 22, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0)]⟩, C 18 4, L 14 11 2]
private theorem ok_194 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 1 0 3)⟩ 3 false c_194 = true := by decide

private def c_195 : BB4Cert := N 20 [C 7 17, H 21, G ⟨4, [0, 1, 2, 3, 6, 7, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 13, 0), (0, 13, 1), (0, 13, 3), (0, 13, 7), (0, 13, 15), (1, 0, 2), (1, 0, 14), (1, 1, 0), (1, 1, 6), (1, 1, 14), (1, 3, 2), (1, 3, 6), (1, 3, 14), (1, 6, 2), (1, 6, 6), (1, 6, 14), (1, 7, 2), (1, 7, 6), (1, 7, 14), (1, 11, 0), (1, 11, 2), (1, 11, 6), (1, 11, 14), (1, 13, 2), (1, 13, 6), (1, 13, 14), (1, 14, 2), (1, 14, 6), (1, 14, 14), (1, 15, 2), (1, 15, 6), (1, 15, 14), (2, 0, 1), (2, 0, 4), (2, 0, 12), (2, 0, 13), (2, 1, 2), (2, 1, 5), (2, 1, 6), (2, 1, 13), (2, 1, 14), (2, 3, 1), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 3, 7), (2, 3, 12), (2, 3, 13), (2, 3, 15), (2, 6, 1), (2, 6, 5), (2, 6, 13), (2, 7, 2), (2, 7, 4), (2, 7, 5), (2, 7, 6), (2, 7, 12), (2, 7, 13), (2, 7, 14), (2, 11, 4), (2, 11, 5), (2, 11, 12), (2, 11, 13), (2, 13, 1), (2, 13, 5), (2, 13, 13), (2, 14, 1), (2, 14, 5), (2, 14, 13), (2, 15, 1), (2, 15, 2), (2, 15, 3), (2, 15, 4), (2, 15, 5), (2, 15, 6), (2, 15, 7), (2, 15, 12), (2, 15, 13), (2, 15, 14), (2, 15, 15), (3, 0, 0), (3, 0, 6), (3, 0, 14), (3, 2, 2), (3, 2, 6), (3, 2, 14), (3, 6, 0), (3, 6, 1), (3, 6, 2), (3, 6, 3), (3, 6, 6), (3, 6, 7), (3, 6, 14), (3, 6, 15), (3, 10, 0), (3, 10, 2), (3, 10, 6), (3, 10, 14), (3, 12, 0), (3, 12, 2), (3, 12, 6), (3, 12, 14), (3, 14, 0), (3, 14, 1), (3, 14, 2), (3, 14, 3), (3, 14, 6), (3, 14, 7), (3, 14, 14), (3, 14, 15)]⟩, R 21 12 1, R 0 46 2, R 22 1 0, R 21 1 0, R 21 12 3, H 23, H 21, R 21 12 0, C 19 2, R 7 16 3, R 21 12 3, R 21 1 0, H 22]
private theorem ok_195 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 1 1 0)⟩ 3 false c_195 = true := by decide

private def c_196 : BB4Cert := N 20 [H 21, L 7 38 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 1)]⟩, H 45, R 22 1 0, R 21 1 0, R 104 24 1, H 21, L 9 13 2, R 1 22 3, C 19 2, R 7 16 3, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1)]⟩, R 21 1 0, R 7 18 3]
private theorem ok_196 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 1 1 1)⟩ 3 false c_196 = true := by decide

private def c_197 : BB4Cert := R 30 1 0
private theorem ok_197 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 1 1 2)⟩ 3 false c_197 = true := by decide

private def c_198 : BB4Cert := N 22 [H 23, L 23 13 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 20 36 2, H 23, R 25 1 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 20 3 0, H 23, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 18 5 0, R 19 5 0, H 23, R 7 18 3, R 7 16 3, R 20 3 0]
private theorem ok_198 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), some (tr4 1 1 3)⟩ 3 false c_198 = true := by decide

private def c_199 : BB4Cert := N 19 [c_183, c_184, c_185, c_186, c_187, c_188, c_189, c_190, c_191, c_192, c_193, c_194, c_195, c_196, c_197, c_198]
private theorem ok_199 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_199 = true := by
  unfold c_199
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_183 (verifyBB4Children_cons ok_184 (verifyBB4Children_cons ok_185 (verifyBB4Children_cons ok_186 (verifyBB4Children_cons ok_187 (verifyBB4Children_cons ok_188 (verifyBB4Children_cons ok_189 (verifyBB4Children_cons ok_190 (verifyBB4Children_cons ok_191 (verifyBB4Children_cons ok_192 (verifyBB4Children_cons ok_193 (verifyBB4Children_cons ok_194 (verifyBB4Children_cons ok_195 (verifyBB4Children_cons ok_196 (verifyBB4Children_cons ok_197 (verifyBB4Children_cons ok_198 (verifyBB4Children_nil)))))))))))))))))

private def c_200 : BB4Cert := N 7 [L 0 8 2, L 4 4 1, L 5 3 2, L 3 5 1, N 8 [L 0 9 2, L 4 5 1, C 5 4, L 3 6 1, C 0 10, C 0 10, C 2 7, H 9, R 0 14 1, L 4 5 1, H 10, L 3 6 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 2)]⟩, R 0 10 1, H 20, H 9], C 8 5, N 9 [C 0 10, C 2 12, C 2 11, C 3 7, C 0 10, C 2 12, C 2 11, C 3 7, R 2 13 1, C 4 6, C 8 4, L 3 7 1, H 23, C 1 9, R 2 11 1, C 2 10], N 8 [L 0 9 2, L 4 5 1, C 5 4, L 3 6 1, H 9, C 3 7, C 2 7, C 3 7, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 1, 2), (0, 2, 2), (0, 3, 2), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 2)]⟩, L 4 5 1, C 8 4, L 3 6 1, H 9, R 1 20 2, R 20 4 0, R 9 3 0], N 10 [L 0 11 2, L 4 7 1, L 5 6 2, L 3 8 1, C 0 14, C 7 4, H 12, H 11, L 8 3 2, L 4 7 1, H 12, L 3 8 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 2)]⟩, C 9 2, H 12, H 11], L 4 4 1, N 9 [H 10, L 7 3 1, L 2 8 2, L 3 8 1, H 10, R 12 9 0, R 9 15 0, R 3 9 3, H 10, L 7 3 1, C 8 4, L 3 8 1, H 10, R 1 15 3, R 27 13 0, R 10 5 0], L 3 5 1, N 8 [L 0 10 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 2)]⟩, L 2 7 2, H 9, R 0 10 1, R 22 5 0, R 2 7 1, H 9, L 8 5 1, C 7 2, H 10, H 9, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 1), (0, 1, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 2)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 1), (0, 1, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 2)]⟩, H 23, H 9], G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 0), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 2), (3, 3, 0), (3, 3, 2)]⟩, N 9 [L 1 13 1, C 1 9, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 1 13 1, R 0 10 1, R 13 30 1, R 2 22 1, R 3 7 2, G ⟨4, [0, 1, 2, 3, 6, 7, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15], [(0, 0, 0), (0, 1, 2), (0, 1, 6), (0, 1, 14), (0, 7, 2), (0, 7, 6), (0, 7, 14), (0, 15, 2), (0, 15, 6), (0, 15, 14), (1, 0, 2), (1, 0, 7), (1, 0, 14), (1, 0, 15), (1, 1, 0), (1, 1, 14), (1, 3, 1), (1, 3, 3), (1, 3, 6), (1, 3, 7), (1, 3, 14), (1, 3, 15), (1, 7, 2), (1, 7, 3), (1, 7, 6), (1, 7, 14), (1, 15, 1), (1, 15, 2), (1, 15, 3), (1, 15, 6), (1, 15, 7), (1, 15, 14), (1, 15, 15), (2, 0, 1), (2, 0, 4), (2, 0, 12), (2, 0, 13), (2, 1, 3), (2, 1, 7), (2, 1, 13), (2, 1, 15), (2, 3, 5), (2, 3, 13), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 5), (2, 7, 7), (2, 7, 13), (2, 7, 15), (2, 15, 0), (2, 15, 1), (2, 15, 3), (2, 15, 5), (2, 15, 7), (2, 15, 13), (2, 15, 15), (3, 0, 0), (3, 0, 6), (3, 0, 14), (3, 1, 2), (3, 1, 6), (3, 1, 14), (3, 2, 1), (3, 2, 3), (3, 2, 6), (3, 2, 7), (3, 2, 14), (3, 2, 15), (3, 6, 2), (3, 6, 6), (3, 6, 14), (3, 14, 0), (3, 14, 1), (3, 14, 2), (3, 14, 3), (3, 14, 6), (3, 14, 7), (3, 14, 14), (3, 14, 15), (3, 15, 0)]⟩, L 1 9 1, C 8 4, C 6 4, H 23, R 1 9 2, R 8 19 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩], N 8 [H 9, C 6 4, L 2 7 2, L 3 7 1, H 9, R 10 5 1, R 2 7 1, R 3 7 2, H 9, C 7 2, C 8 4, L 3 7 1, H 9, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 35 4 0, R 9 3 0]]
private theorem ok_200 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 3), some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_200 = true := by decide

private def c_201 : BB4Cert := N 5 [c_137, c_138, c_139, c_140, c_141, c_142, c_143, c_144, c_161, c_162, c_163, c_164, c_181, c_182, c_199, c_200]
private theorem ok_201 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 1 0 1), none⟩ 3 false c_201 = true := by
  unfold c_201
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_137 (verifyBB4Children_cons ok_138 (verifyBB4Children_cons ok_139 (verifyBB4Children_cons ok_140 (verifyBB4Children_cons ok_141 (verifyBB4Children_cons ok_142 (verifyBB4Children_cons ok_143 (verifyBB4Children_cons ok_144 (verifyBB4Children_cons ok_161 (verifyBB4Children_cons ok_162 (verifyBB4Children_cons ok_163 (verifyBB4Children_cons ok_164 (verifyBB4Children_cons ok_181 (verifyBB4Children_cons ok_182 (verifyBB4Children_cons ok_199 (verifyBB4Children_cons ok_200 (verifyBB4Children_nil)))))))))))))))))

private def c_202 : BB4Cert := L 0 5 2
private theorem ok_202 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_202 = true := by decide

private def c_203 : BB4Cert := L 4 2 1
private theorem ok_203 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 1), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_203 = true := by decide

private def c_204 : BB4Cert := L 4 1 1
private theorem ok_204 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_204 = true := by decide

private def c_205 : BB4Cert := L 3 2 1
private theorem ok_205 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 3), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_205 = true := by decide

private def c_206 : BB4Cert := N 5 [C 0 6, C 0 8, C 0 7, C 3 3, C 0 6, C 0 8, C 0 7, C 3 3, N 7 [C 5 3, C 0 11, C 2 6, H 8, R 0 8 0, R 0 10 0, R 0 9 0, R 3 5 1, L 5 3 1, L 6 5 2, H 9, H 8, R 0 8 0, R 1 7 1, R 0 9 0, H 10], N 9 [C 5 5, C 0 13, C 2 8, H 10, R 0 10 1, R 0 12 1, R 0 11 1, H 22, L 5 5 1, L 6 5 2, H 11, H 10, C 29 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, R 0 11 1, H 12], C 4 2, L 3 3 1, R 0 6 0, C 1 5, R 0 7 0, N 8 [C 0 9, C 0 11, C 0 10, C 3 6, C 0 9, C 0 11, C 0 10, C 3 6, H 10, H 12, C 4 5, L 8 5 1, R 0 9 0, C 1 8, R 0 10 0, C 6 3]]
private theorem ok_206 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 0), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_206 = true := by decide

private def c_207 : BB4Cert := N 5 [C 0 6, C 6 2, C 6 2, C 3 3, C 0 6, C 6 2, C 6 2, C 3 3, N 8 [L 0 9 2, C 9 2, C 9 2, L 3 6 1, C 0 10, C 5 4, C 2 7, H 9, L 6 3 2, C 9 2, L 4 5 2, L 3 6 1, R 0 10 0, C 7 2, R 2 7 0, H 9], C 6 2, C 4 2, L 3 3 1, R 0 6 0, C 1 5, C 6 2, N 8 [C 0 9, C 9 2, C 9 2, C 3 6, C 0 9, C 9 2, C 9 2, C 3 6, R 5 5 0, C 9 2, C 4 5, L 8 5 1, R 0 9 0, C 1 8, C 9 2, C 6 3]]
private theorem ok_207 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_207 = true := by decide

private def c_208 : BB4Cert := C 2 3
private theorem ok_208 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 2), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_208 = true := by decide

private def c_209 : BB4Cert := N 5 [C 0 6, C 3 5, C 3 4, C 3 3, C 0 6, C 3 5, C 3 4, C 3 3, N 7 [H 8, C 3 8, C 2 6, C 5 3, R 0 8 0, R 3 7 1, R 3 6 1, R 3 5 1, H 8, L 3 8 1, C 5 4, L 5 3 1, R 0 8 0, R 1 7 1, R 3 6 1, R 5 5 1], L 3 5 1, C 4 2, L 3 3 1, R 0 6 0, C 1 5, R 3 4 1, C 5 3]
private theorem ok_209 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 3), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_209 = true := by decide

private def c_210 : BB4Cert := N 6 [N 7 [L 0 8 2, L 4 5 1, L 4 4 1, L 3 5 1, C 0 11, L 4 5 1, C 4 4, L 3 5 1, L 5 3 2, L 4 5 1, L 4 4 1, L 3 5 1, R 10 8 0, L 1 7 1, H 11, H 10], L 4 5 1, L 2 5 2, N 7 [L 0 8 2, L 4 5 1, L 4 4 1, L 3 5 1, C 0 11, L 4 5 1, C 4 4, L 3 5 1, L 5 3 2, L 4 5 1, L 4 4 1, L 3 5 1, H 16, L 1 7 1, H 9, R 11 3 0], N 7 [L 0 14 2, C 1 7, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, H 10, R 0 8 1, R 0 12 1, R 0 11 1, R 3 5 2, R 0 10 1, L 1 7 1, L 4 6 2, H 10, R 7 8 0, R 1 7 2, H 15, H 10], N 14 [L 0 16 3, L 16 7 1, L 29 6 1, H 15, R 0 16 1, C 7 8, R 2 13 1, H 15, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 3, 0), (3, 0, 0), (3, 0, 2)]⟩, L 18 7 1, H 16, H 15, R 14 8 0, C 11 4, H 20, H 15], R 2 5 1, N 7 [H 13, C 1 7, H 9, C 3 8, R 0 8 1, H 14, H 13, R 3 5 2, H 12, L 1 7 1, H 9, L 3 8 1, H 13, R 1 7 2, H 9, R 7 3 0], N 7 [L 0 8 2, L 4 5 1, L 4 4 1, L 3 5 1, C 0 10, C 5 4, H 9, H 8, L 5 3 2, L 4 5 1, L 4 4 1, L 3 5 1, R 7 8 0, C 6 2, H 9, H 8], L 4 5 1, N 8 [L 0 9 2, L 4 6 1, L 4 5 1, L 3 6 1, H 9, C 4 6, C 2 7, C 3 7, C 5 4, L 4 6 1, L 4 5 1, L 3 6 1, H 9, C 1 11, H 12, R 9 3 0], N 7 [L 0 8 2, L 4 5 1, L 4 4 1, L 3 5 1, H 8, L 3 6 1, C 2 12, C 3 7, L 5 3 2, L 4 5 1, L 4 4 1, L 3 5 1, H 8, C 6 2, H 11, R 9 3 0], N 7 [C 0 10, R 5 11 0, L 7 14 1, H 8, R 0 8 1, R 6 12 0, H 18, H 11, L 5 5 3, C 6 2, H 9, H 8, R 7 8 0, R 6 7 0, H 15, H 10], N 12 [L 0 14 3, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, H 13, R 0 15 1, R 6 7 0, H 14, H 13, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 2), (2, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 2), (2, 3, 1), (2, 3, 2), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, R 6 9 1, H 14, H 13, R 8 8 2, R 6 7 0, H 14, H 13], N 10 [L 0 12 3, L 9 9 1, H 17, H 11, R 0 13 1, R 6 5 0, H 12, H 11, H 15, H 13, H 12, H 11, R 7 8 1, R 6 5 0, H 12, H 11], N 7 [H 8, C 1 11, H 11, C 3 7, R 0 8 1, H 10, R 7 6 0, H 10, H 8, C 6 2, H 11, L 3 7 1, H 13, H 12, H 9, R 7 3 0]]
private theorem ok_210 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_210 = true := by decide

private def c_211 : BB4Cert := L 4 2 1
private theorem ok_211 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 1), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_211 = true := by decide

private def c_212 : BB4Cert := L 4 1 1
private theorem ok_212 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 2), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_212 = true := by decide

private def c_213 : BB4Cert := L 3 2 1
private theorem ok_213 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 3), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_213 = true := by decide

private def c_214 : BB4Cert := N 5 [C 0 7, N 6 [C 0 7, C 6 10, C 2 13, C 3 4, C 0 7, R 0 9 0, R 0 8 0, C 3 4, L 8 10 1, L 6 6 1, C 4 3, L 3 4 1, R 0 7 0, C 1 6, R 0 8 0, H 9], C 2 4, N 6 [C 0 7, H 16, C 2 13, C 3 4, C 0 7, R 0 9 0, R 0 8 0, C 3 4, H 8, H 10, C 4 3, L 3 4 1, R 0 7 0, C 1 6, R 0 8 0, C 6 3], R 0 6 0, R 0 8 0, R 0 7 0, R 3 3 1, N 8 [L 6 3 1, L 5 13 1, L 2 7 2, H 9, R 0 12 1, R 8 14 0, R 2 7 1, H 9, L 6 3 1, L 8 6 1, H 10, H 9, L 5 5 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 2), (2, 1, 1), (2, 1, 2), (2, 2, 1), (2, 2, 2), (2, 3, 1), (2, 3, 2), (3, 0, 0), (3, 0, 2), (3, 2, 0), (3, 2, 2)]⟩, H 19, H 9], N 6 [L 0 7 2, L 6 10 1, L 2 13 2, L 3 4 1, R 0 12 1, R 0 10 0, C 2 5, H 7, L 5 9 1, L 6 6 1, L 4 3 2, L 3 4 1, C 5 2, R 1 7 1, R 2 5 0, H 7], N 7 [C 0 8, C 1 17, R 0 9 0, C 3 5, C 0 8, R 0 10 0, R 0 9 0, C 3 5, H 9, H 11, C 4 4, L 3 5 1, R 0 8 0, C 1 7, R 0 9 0, C 6 3], N 6 [L 0 7 2, H 16, H 9, L 3 4 1, L 3 5 1, H 7, C 2 5, C 3 5, H 8, H 10, L 4 3 2, L 3 4 1, C 5 2, H 7, R 2 5 0, R 7 3 0], R 0 6 0, R 1 5 1, R 0 7 0, N 8 [R 0 9 0, C 1 8, R 0 10 0, C 3 9, R 0 9 0, R 0 11 0, R 0 10 0, R 3 6 1, H 10, H 15, R 4 5 0, L 11 6 1, R 0 9 0, R 1 8 1, R 0 10 0, R 6 3 1]]
private theorem ok_214 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_214 = true := by decide

private def c_215 : BB4Cert := N 5 [N 6 [C 0 7, C 1 8, C 1 7, C 3 4, C 0 7, C 1 8, C 1 7, C 3 4, C 5 3, L 1 8 1, C 4 3, L 3 4 1, R 0 7 0, C 1 6, R 1 7 1, H 9], C 1 8, C 2 4, N 6 [C 0 7, C 1 8, C 1 7, C 3 4, C 0 7, C 1 8, C 1 7, C 3 4, C 5 3, L 1 8 1, C 4 3, L 3 4 1, R 0 7 0, C 1 6, R 1 7 1, C 6 3], R 0 6 0, R 1 7 1, R 1 6 1, R 3 3 1, N 6 [L 0 7 2, L 1 8 1, L 1 7 1, L 3 4 1, C 0 8, C 5 4, C 2 5, H 7, L 5 3 1, L 1 8 1, L 4 3 2, L 3 4 1, R 0 8 0, C 5 2, R 2 5 0, H 7], L 1 8 1, N 7 [C 0 8, C 1 9, C 1 8, C 3 5, C 0 8, C 1 9, C 1 8, C 3 5, C 5 4, L 1 9 1, C 4 4, L 3 5 1, R 0 8 0, C 1 7, R 1 8 1, C 6 3], N 6 [L 0 7 2, L 1 8 1, L 1 7 1, L 3 4 1, H 7, L 3 5 1, C 2 5, C 3 5, L 5 3 1, L 1 8 1, L 4 3 2, L 3 4 1, H 7, C 5 2, R 2 5 0, R 7 3 0], R 0 6 0, R 1 5 1, R 1 6 1, N 8 [R 0 9 0, C 1 8, R 1 9 1, C 3 9, R 0 9 0, R 1 10 1, R 1 9 1, R 3 6 1, R 5 5 0, C 13 2, R 4 5 0, L 11 6 1, R 0 9 0, R 1 8 1, R 1 9 1, R 6 3 1]]
private theorem ok_215 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_215 = true := by decide

private def c_216 : BB4Cert := R 2 3 0
private theorem ok_216 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_216 = true := by decide

private def c_217 : BB4Cert := N 5 [N 6 [C 0 7, C 0 12, C 0 11, C 3 4, C 0 7, C 0 12, C 0 11, C 3 4, H 8, L 0 12 2, C 4 3, L 3 4 1, R 0 7 0, C 1 6, R 0 11 0, C 0 10], N 6 [C 0 7, C 7 5, C 7 5, C 3 4, C 0 7, C 7 5, C 7 5, C 3 4, H 9, L 7 5 1, C 4 3, L 3 4 1, R 0 7 0, C 1 6, C 1 10, C 7 5], C 2 4, C 3 4, R 0 6 0, R 5 5 0, R 5 4 0, R 3 3 1, N 6 [L 0 7 2, H 13, H 12, L 3 4 1, C 0 8, H 7, C 2 5, H 9, H 8, H 13, L 4 3 2, L 3 4 1, R 0 8 0, H 7, R 2 5 0, C 5 2], N 6 [L 0 7 2, L 7 5 1, L 7 5 2, L 3 4 1, H 7, L 8 5 1, C 2 5, L 7 5 1, H 9, L 7 5 1, L 4 3 2, L 3 4 1, H 7, R 1 7 1, R 2 5 0, C 5 2], C 4 4, L 3 4 1, R 0 6 0, R 1 5 1, R 5 4 0, R 5 3 0]
private theorem ok_217 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 3), some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_217 = true := by decide

private def c_218 : BB4Cert := N 4 [c_202, c_203, c_204, c_205, c_206, c_207, c_208, c_209, c_210, c_211, c_212, c_213, c_214, c_215, c_216, c_217]
private theorem ok_218 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 1 0 2), none⟩ 3 false c_218 = true := by
  unfold c_218
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_202 (verifyBB4Children_cons ok_203 (verifyBB4Children_cons ok_204 (verifyBB4Children_cons ok_205 (verifyBB4Children_cons ok_206 (verifyBB4Children_cons ok_207 (verifyBB4Children_cons ok_208 (verifyBB4Children_cons ok_209 (verifyBB4Children_cons ok_210 (verifyBB4Children_cons ok_211 (verifyBB4Children_cons ok_212 (verifyBB4Children_cons ok_213 (verifyBB4Children_cons ok_214 (verifyBB4Children_cons ok_215 (verifyBB4Children_cons ok_216 (verifyBB4Children_cons ok_217 (verifyBB4Children_nil)))))))))))))))))

private def c_219 : BB4Cert := L 3 1 1
private theorem ok_219 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 1 0 3), none⟩ 3 false c_219 = true := by decide

private def c_220 : BB4Cert := R 0 4 0
private theorem ok_220 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 1 1 0), none⟩ 3 false c_220 = true := by decide

private def c_221 : BB4Cert := C 1 3
private theorem ok_221 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 1 1 1), none⟩ 3 false c_221 = true := by decide

private def c_222 : BB4Cert := N 5 [C 0 6, C 0 8, C 0 7, C 3 3, C 0 6, C 0 8, C 0 7, C 3 3, N 7 [C 5 3, C 0 11, C 2 6, H 8, R 0 8 0, C 4 5, R 0 9 0, R 3 5 1, L 5 3 1, L 0 11 3, H 9, H 8, R 0 8 0, R 1 7 1, H 27, H 15], L 0 8 3, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 1), (0, 2, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (2, 0, 1), (2, 0, 2), (2, 0, 5), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 4), (2, 1, 5), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 4), (2, 5, 5), (3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 2, 0), (3, 2, 2), (3, 2, 4)]⟩, R 2 5 0, R 0 6 0, C 1 5, C 4 2, R 3 3 0]
private theorem ok_222 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_222 = true := by decide

private def c_223 : BB4Cert := N 5 [C 0 6, C 6 2, C 6 2, C 3 3, C 0 6, C 6 2, C 6 2, C 3 3, N 8 [G ⟨3, [0, 1, 2, 3, 5], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 1, 0), (0, 1, 2), (0, 1, 3), (0, 2, 5), (0, 5, 0), (0, 5, 2), (0, 5, 3), (1, 0, 1), (1, 0, 5), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 2, 1), (1, 2, 5), (1, 3, 0), (1, 3, 1), (1, 3, 4), (1, 3, 5), (2, 0, 1), (2, 0, 5), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 4), (2, 1, 5), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 4), (2, 5, 5), (3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 2, 0), (3, 2, 2), (3, 2, 4)]⟩, L 9 2 1, L 9 2 1, L 3 6 2, C 0 10, C 5 4, C 2 7, H 9, L 6 3 2, L 9 2 1, L 9 2 1, H 11, R 0 10 0, C 7 2, R 2 7 0, H 9], L 6 2 1, L 6 2 1, R 2 5 0, R 0 6 0, C 1 5, C 4 2, R 3 3 0]
private theorem ok_223 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 1), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_223 = true := by decide

private def c_224 : BB4Cert := C 2 3
private theorem ok_224 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_224 = true := by decide

private def c_225 : BB4Cert := N 5 [C 0 6, C 3 5, C 3 4, C 3 3, C 0 6, C 3 5, C 3 4, C 3 3, N 7 [H 8, C 3 8, C 2 6, C 5 3, R 0 8 0, C 4 5, H 12, R 3 5 1, H 8, L 3 8 2, C 5 4, L 5 3 1, R 0 8 0, R 1 7 1, H 10, H 11], L 3 5 2, L 3 4 2, R 2 5 0, R 0 6 0, C 1 5, C 4 2, R 3 3 0]
private theorem ok_225 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 3), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_225 = true := by decide

private def c_226 : BB4Cert := R 0 5 0
private theorem ok_226 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_226 = true := by decide

private def c_227 : BB4Cert := C 4 2
private theorem ok_227 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 1), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_227 = true := by decide

private def c_228 : BB4Cert := R 4 1 0
private theorem ok_228 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 2), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_228 = true := by decide

private def c_229 : BB4Cert := R 3 2 0
private theorem ok_229 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 3), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_229 = true := by decide

private def c_230 : BB4Cert := R 2 8 0
private theorem ok_230 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_230 = true := by decide

private def c_231 : BB4Cert := N 9 [L 5 5 1, L 6 5 1, L 2 8 3, H 10, H 32, L 4 7 1, L 4 39 3, L 1 12 2, L 5 5 1, L 6 5 1, H 11, H 10, H 34, L 1 14 2, L 4 9 1, H 16]
private theorem ok_231 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_231 = true := by decide

private def c_232 : BB4Cert := N 8 [L 5 4 1, L 6 5 1, L 2 7 3, H 9, R 0 11 1, L 4 6 1, R 2 10 1, G ⟨4, [0, 1, 2, 5, 10], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 3), (0, 0, 10), (0, 0, 11), (0, 2, 3), (0, 2, 11), (0, 10, 3), (0, 10, 11), (1, 1, 0), (1, 1, 5), (2, 0, 1), (2, 0, 4), (2, 1, 0), (2, 1, 4), (2, 5, 0), (2, 5, 1), (2, 5, 4), (2, 5, 5), (3, 0, 0), (3, 2, 2), (3, 2, 10), (3, 10, 0), (3, 10, 2), (3, 10, 10)]⟩, L 5 4 1, L 6 5 1, H 10, H 9, G ⟨4, [0, 1, 2, 3, 5, 6, 7, 10, 13, 14, 15], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 3), (0, 0, 10), (0, 0, 11), (0, 1, 11), (0, 2, 3), (0, 2, 11), (0, 3, 2), (0, 3, 10), (0, 3, 11), (0, 6, 3), (0, 6, 11), (0, 7, 11), (0, 10, 3), (0, 10, 11), (0, 14, 3), (0, 14, 11), (0, 15, 0), (0, 15, 2), (0, 15, 10), (0, 15, 11), (1, 1, 0), (1, 1, 5), (1, 7, 1), (1, 7, 5), (1, 15, 0), (1, 15, 1), (1, 15, 5), (2, 0, 1), (2, 0, 4), (2, 0, 5), (2, 1, 0), (2, 1, 1), (2, 1, 4), (2, 1, 5), (2, 3, 4), (2, 3, 5), (2, 5, 0), (2, 5, 1), (2, 5, 4), (2, 5, 5), (2, 7, 1), (2, 7, 4), (2, 7, 5), (2, 13, 0), (2, 13, 1), (2, 13, 4), (2, 13, 5), (2, 15, 1), (2, 15, 4), (2, 15, 5), (3, 0, 0), (3, 0, 2), (3, 0, 10), (3, 2, 0), (3, 2, 2), (3, 2, 10), (3, 6, 2), (3, 6, 10), (3, 10, 0), (3, 10, 2), (3, 10, 10), (3, 14, 0), (3, 14, 2), (3, 14, 10)]⟩, G ⟨4, [0, 1, 2, 3, 5, 10], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 3), (0, 0, 10), (0, 0, 11), (0, 2, 3), (0, 2, 11), (0, 10, 3), (0, 10, 11), (1, 1, 0), (1, 1, 5), (1, 3, 2), (1, 3, 10), (2, 0, 1), (2, 0, 4), (2, 1, 0), (2, 1, 4), (2, 1, 5), (2, 5, 0), (2, 5, 1), (2, 5, 4), (2, 5, 5), (3, 0, 0), (3, 2, 2), (3, 2, 10), (3, 10, 0), (3, 10, 2), (3, 10, 10)]⟩, H 14, G ⟨4, [0, 1, 2, 3, 5, 7, 10, 13, 14], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 3), (0, 0, 10), (0, 0, 11), (0, 2, 3), (0, 2, 11), (0, 3, 11), (0, 10, 3), (0, 10, 11), (0, 14, 3), (0, 14, 11), (1, 1, 0), (1, 1, 5), (2, 0, 1), (2, 0, 4), (2, 1, 0), (2, 1, 4), (2, 1, 5), (2, 5, 0), (2, 5, 1), (2, 5, 4), (2, 5, 5), (2, 7, 1), (2, 7, 4), (2, 7, 5), (2, 13, 0), (2, 13, 1), (2, 13, 4), (2, 13, 5), (3, 0, 0), (3, 2, 2), (3, 2, 10), (3, 3, 2), (3, 3, 10), (3, 10, 0), (3, 10, 2), (3, 10, 10), (3, 14, 0), (3, 14, 2), (3, 14, 10)]⟩]
private theorem ok_232 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_232 = true := by decide

private def c_233 : BB4Cert := L 3 3 2
private theorem ok_233 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_233 = true := by decide

private def c_234 : BB4Cert := C 0 7
private theorem ok_234 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_234 = true := by decide

private def c_235 : BB4Cert := N 6 [C 0 7, C 6 5, C 2 8, C 3 4, C 0 7, C 4 8, R 6 3 0, C 3 4, C 5 4, L 6 5 1, H 11, R 2 6 0, R 0 7 0, C 1 6, C 4 3, R 3 4 0]
private theorem ok_235 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_235 = true := by decide

private def c_236 : BB4Cert := C 2 4
private theorem ok_236 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_236 = true := by decide

private def c_237 : BB4Cert := N 6 [C 0 7, H 10, H 9, C 3 4, C 0 7, H 10, H 9, C 3 4, H 8, H 10, H 9, R 2 6 0, R 0 7 0, C 1 6, C 4 3, R 3 4 0]
private theorem ok_237 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_237 = true := by decide

private def c_238 : BB4Cert := N 7 [L 5 3 1, L 6 5 2, R 2 8 0, H 8, R 0 11 0, G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 2, 7), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 4, 2), (0, 4, 3), (0, 4, 6), (0, 4, 7), (0, 5, 2), (0, 5, 3), (0, 5, 6), (0, 5, 7), (0, 6, 2), (0, 6, 3), (0, 6, 6), (0, 6, 7), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 7), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 2, 0), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 7), (1, 5, 1), (1, 5, 3), (1, 5, 7), (1, 6, 0), (1, 6, 1), (1, 6, 3), (1, 6, 7), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 3, 0), (2, 4, 0), (2, 4, 1), (2, 5, 0), (2, 6, 0), (2, 7, 0), (3, 0, 0)]⟩, R 2 6 0, H 8, L 5 3 1, L 6 5 2, H 9, H 8, L 5 5 2, R 1 8 1, R 2 6 0, H 8]
private theorem ok_238 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_238 = true := by decide

private def c_239 : BB4Cert := N 9 [L 5 5 1, L 6 5 1, L 2 8 3, H 10, H 24, L 4 7 1, H 14, H 12, L 5 5 1, L 6 5 1, H 11, H 10, C 11 2, H 14, H 14, H 12]
private theorem ok_239 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_239 = true := by decide

private def c_240 : BB4Cert := N 8 [L 5 4 1, L 6 5 1, H 12, H 9, L 4 6 1, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (8, 9), (10, 11), (6, 3), (7, 3), (6, 3), (7, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (11, 8), (4, 4)], [(0, 0, 0), (0, 0, 3), (0, 0, 7), (0, 0, 8), (0, 0, 11), (0, 2, 2), (0, 2, 3), (0, 2, 7), (0, 2, 8), (0, 2, 11), (0, 6, 2), (0, 6, 3), (0, 6, 7), (0, 6, 8), (0, 6, 11), (0, 7, 2), (0, 7, 3), (0, 7, 7), (0, 7, 8), (0, 7, 11), (1, 1, 0), (1, 1, 6), (1, 1, 10), (1, 2, 3), (1, 2, 8), (1, 4, 1), (1, 4, 6), (1, 4, 10), (1, 5, 1), (1, 5, 6), (1, 5, 10), (1, 6, 0), (1, 6, 3), (1, 6, 8), (1, 7, 0), (1, 7, 3), (1, 7, 8), (1, 8, 1), (1, 8, 6), (1, 8, 10), (1, 9, 1), (1, 9, 6), (1, 9, 10), (1, 10, 1), (1, 10, 6), (1, 10, 10), (1, 11, 1), (1, 11, 6), (1, 11, 10), (2, 0, 1), (2, 0, 5), (2, 0, 9), (2, 1, 0), (2, 1, 5), (2, 1, 9), (2, 4, 0), (2, 4, 5), (2, 4, 9), (2, 5, 0), (2, 5, 5), (2, 5, 9), (2, 8, 0), (2, 8, 5), (2, 8, 9), (2, 9, 0), (2, 9, 5), (2, 9, 9), (2, 10, 0), (2, 10, 5), (2, 10, 9), (2, 11, 0), (2, 11, 5), (2, 11, 9), (3, 0, 0)]⟩, H 10, H 9, L 5 4 1, L 6 5 1, H 10, H 9, H 11, H 19, H 10, H 9]
private theorem ok_240 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_240 = true := by decide

private def c_241 : BB4Cert := N 8 [R 0 9 0, C 1 8, C 4 5, L 3 10 2, R 0 9 0, H 12, H 11, R 3 6 1, H 10, R 2 10 0, L 4 5 1, R 2 8 0, R 0 9 0, R 1 8 1, R 4 5 2, R 8 6 0]
private theorem ok_241 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_241 = true := by decide

private def c_242 : BB4Cert := R 0 7 0
private theorem ok_242 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_242 = true := by decide

private def c_243 : BB4Cert := N 6 [C 1 7, C 6 5, C 2 5, H 7, R 0 7 0, C 4 4, R 6 3 0, R 3 4 0, C 5 2, L 6 5 1, H 8, H 7, R 0 7 0, R 1 6 1, R 4 3 1, R 3 4 0]
private theorem ok_243 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_243 = true := by decide

private def c_244 : BB4Cert := R 2 4 0
private theorem ok_244 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_244 = true := by decide

private def c_245 : BB4Cert := N 6 [R 3 5 0, H 7, C 2 5, C 3 5, R 0 7 0, C 4 4, H 9, R 3 4 0, C 5 2, H 7, H 11, R 2 10 0, R 0 7 0, R 1 6 1, R 4 3 1, R 3 4 0]
private theorem ok_245 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_245 = true := by decide

private def c_246 : BB4Cert := N 5 [c_230, c_231, c_232, c_233, c_234, c_235, c_236, c_237, c_238, c_239, c_240, c_241, c_242, c_243, c_244, c_245]
private theorem ok_246 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_246 = true := by
  unfold c_246
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_230 (verifyBB4Children_cons ok_231 (verifyBB4Children_cons ok_232 (verifyBB4Children_cons ok_233 (verifyBB4Children_cons ok_234 (verifyBB4Children_cons ok_235 (verifyBB4Children_cons ok_236 (verifyBB4Children_cons ok_237 (verifyBB4Children_cons ok_238 (verifyBB4Children_cons ok_239 (verifyBB4Children_cons ok_240 (verifyBB4Children_cons ok_241 (verifyBB4Children_cons ok_242 (verifyBB4Children_cons ok_243 (verifyBB4Children_cons ok_244 (verifyBB4Children_cons ok_245 (verifyBB4Children_nil)))))))))))))))))

private def c_247 : BB4Cert := N 5 [R 2 8 0, L 6 2 1, L 6 2 1, L 3 3 2, N 6 [C 0 7, L 7 2 1, L 7 2 1, C 3 4, C 0 7, L 7 2 1, L 7 2 1, C 3 4, R 0 9 0, L 7 2 1, L 7 2 1, R 2 6 0, R 0 7 0, C 1 6, C 4 3, R 3 4 0], L 7 2 1, C 2 4, N 6 [C 0 7, L 7 2 1, L 7 2 1, C 3 4, C 0 7, L 7 2 1, L 7 2 1, C 3 4, R 3 6 0, L 7 2 1, L 7 2 1, R 2 6 0, R 0 7 0, C 1 6, C 4 3, R 3 4 0], N 8 [H 14, L 9 2 1, L 9 2 1, L 3 6 2, C 0 11, C 5 4, H 10, H 9, L 6 3 2, L 9 2 1, L 9 2 1, H 11, R 0 11 0, C 7 2, H 10, H 9], L 6 2 1, L 6 2 1, N 8 [R 0 9 0, C 1 8, C 4 5, L 3 10 2, R 0 9 0, R 2 12 0, L 4 7 2, R 3 6 1, H 12, R 2 10 0, L 4 5 1, R 2 8 0, R 0 9 0, R 1 8 1, R 4 5 2, R 8 6 0], N 6 [C 0 8, R 0 8 0, C 2 5, H 7, R 0 7 0, C 4 4, R 2 9 0, R 3 4 0, L 6 5 1, C 5 2, H 8, H 7, R 0 7 0, R 1 6 1, R 4 3 1, R 3 4 0], R 1 6 1, R 2 4 0, N 6 [H 7, R 3 5 0, C 2 5, C 3 5, R 0 7 0, C 4 4, R 2 9 0, R 3 4 0, H 7, C 5 2, L 9 2 1, R 2 10 0, R 0 7 0, R 1 6 1, R 4 3 1, R 3 4 0]]
private theorem ok_247 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 1), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_247 = true := by decide

private def c_248 : BB4Cert := N 6 [C 0 7, L 8 1 1, L 7 1 1, C 3 4, C 0 7, L 8 1 1, L 7 1 1, C 3 4, N 8 [H 9, L 11 1 1, C 2 7, C 6 3, R 0 9 0, C 4 6, R 2 13 0, R 3 6 0, H 9, L 11 1 1, C 5 4, L 6 3 1, R 0 9 0, R 1 8 1, R 4 5 1, R 3 6 0], L 8 1 1, L 7 1 1, R 2 6 0, R 0 7 0, C 1 6, C 4 3, R 3 4 0]
private theorem ok_248 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 2), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_248 = true := by decide

private def c_249 : BB4Cert := N 5 [R 2 8 0, L 1 12 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (2, 3, 3), (3, 0, 0), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, L 3 3 2, N 6 [C 0 7, C 4 12, R 2 7 0, C 3 4, C 0 7, R 2 8 0, R 2 7 0, C 3 4, H 8, G ⟨4, [0, 1, 2, 4, 5, 10], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 4, 1), (0, 4, 5), (1, 0, 2), (1, 0, 10), (1, 1, 0), (1, 2, 2), (1, 2, 10), (1, 10, 2), (1, 10, 10), (2, 0, 1), (2, 0, 4), (2, 1, 0), (2, 1, 4), (2, 1, 5), (2, 5, 0), (2, 5, 1), (2, 5, 4), (2, 5, 5), (3, 0, 0), (3, 0, 3), (3, 0, 10), (3, 0, 11), (3, 2, 2), (3, 2, 3), (3, 2, 10), (3, 2, 11), (3, 10, 0), (3, 10, 2), (3, 10, 3), (3, 10, 10), (3, 10, 11)]⟩, R 0 11 0, R 2 6 0, R 0 7 0, C 1 6, C 4 3, R 3 4 0], N 6 [C 0 7, C 4 12, R 2 7 0, C 3 4, C 0 7, R 2 8 0, R 2 7 0, C 3 4, H 9, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 2 12 0, R 2 6 0, R 0 7 0, C 1 6, C 4 3, R 3 4 0], C 2 4, C 3 4, N 7 [H 8, L 7 11 1, R 2 8 0, L 5 3 1, H 8, R 2 10 0, R 2 6 0, R 3 8 1, H 8, L 7 20 1, C 5 4, L 5 3 1, H 8, R 1 8 1, R 2 6 0, H 9], R 9 12 0, L 4 6 1, R 2 8 0, N 6 [C 0 8, H 7, C 2 5, R 0 8 0, R 0 7 0, C 4 4, R 2 7 0, R 3 4 0, H 9, H 7, R 0 9 0, C 5 2, R 0 7 0, R 1 6 1, R 4 3 1, R 3 4 0], N 6 [H 7, C 1 16, C 2 5, C 1 7, R 0 7 0, C 4 4, R 2 7 0, R 3 4 0, H 7, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 1 8, C 5 2, R 0 7 0, R 1 6 1, R 4 3 1, R 3 4 0], R 2 4 0, R 3 4 0]
private theorem ok_249 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 3), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_249 = true := by decide

private def c_250 : BB4Cert := R 0 5 0
private theorem ok_250 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 0), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_250 = true := by decide

private def c_251 : BB4Cert := R 1 4 1
private theorem ok_251 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_251 = true := by decide

private def c_252 : BB4Cert := R 4 1 0
private theorem ok_252 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_252 = true := by decide

private def c_253 : BB4Cert := R 3 2 0
private theorem ok_253 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 3), some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_253 = true := by decide

private def c_254 : BB4Cert := N 4 [c_222, c_223, c_224, c_225, c_226, c_227, c_228, c_229, c_246, c_247, c_248, c_249, c_250, c_251, c_252, c_253]
private theorem ok_254 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 1 1 2), none⟩ 3 false c_254 = true := by
  unfold c_254
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_222 (verifyBB4Children_cons ok_223 (verifyBB4Children_cons ok_224 (verifyBB4Children_cons ok_225 (verifyBB4Children_cons ok_226 (verifyBB4Children_cons ok_227 (verifyBB4Children_cons ok_228 (verifyBB4Children_cons ok_229 (verifyBB4Children_cons ok_246 (verifyBB4Children_cons ok_247 (verifyBB4Children_cons ok_248 (verifyBB4Children_cons ok_249 (verifyBB4Children_cons ok_250 (verifyBB4Children_cons ok_251 (verifyBB4Children_cons ok_252 (verifyBB4Children_cons ok_253 (verifyBB4Children_nil)))))))))))))))))

private def c_255 : BB4Cert := R 3 1 0
private theorem ok_255 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), some (tr4 1 1 3), none⟩ 3 false c_255 = true := by decide

def cert : BB4Cert := N 3 [c_0, c_17, c_50, c_51, c_52, c_85, c_86, c_87, c_136, c_201, c_218, c_219, c_220, c_221, c_254, c_255]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 0 1 3), none, none⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_50 (verifyBB4Children_cons ok_51 (verifyBB4Children_cons ok_52 (verifyBB4Children_cons ok_85 (verifyBB4Children_cons ok_86 (verifyBB4Children_cons ok_87 (verifyBB4Children_cons ok_136 (verifyBB4Children_cons ok_201 (verifyBB4Children_cons ok_218 (verifyBB4Children_cons ok_219 (verifyBB4Children_cons ok_220 (verifyBB4Children_cons ok_221 (verifyBB4Children_cons ok_254 (verifyBB4Children_cons ok_255 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_2_7
