import BeaverFoundations.BB4Verifier

set_option maxRecDepth 100000

namespace BeaverFoundations.BB4Cert.S_r3_2_11_1

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 6 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := L 4 2 1
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 1), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := L 5 1 1
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := L 3 3 1
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 3), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := L 0 6 2
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := C 4 2
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := C 2 6
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 2), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := L 3 3 1
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 3), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, L 0 9 2, L 4 5 1, C 5 4, L 3 6 1, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, H 12, L 1 8 1, H 12, L 0 11 2]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := L 4 5 1
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := L 2 6 1
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, L 0 9 2, L 4 5 1, C 5 4, L 3 6 1, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, H 13, L 1 8 1, H 10, L 3 8 1]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 3), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := R 14 7 0
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 0), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := N 10 [L 0 11 2, L 4 7 1, L 5 6 2, L 3 8 1, L 0 12 2, C 4 8, L 2 9 1, H 11, G ⟨4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 6, 7, 8, 9, 14, 15], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 0, 14), (0, 0, 15), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 1, 14), (0, 1, 15), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 2, 7), (0, 2, 14), (0, 2, 15), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 3, 14), (0, 3, 15), (0, 4, 2), (0, 4, 3), (0, 4, 6), (0, 4, 7), (0, 4, 14), (0, 4, 15), (0, 5, 2), (0, 5, 3), (0, 5, 6), (0, 5, 7), (0, 5, 14), (0, 5, 15), (0, 6, 2), (0, 6, 3), (0, 6, 6), (0, 6, 7), (0, 6, 14), (0, 6, 15), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (0, 7, 14), (0, 7, 15), (0, 8, 2), (0, 8, 3), (0, 8, 6), (0, 8, 7), (0, 8, 14), (0, 8, 15), (0, 9, 2), (0, 9, 3), (0, 9, 6), (0, 9, 7), (0, 9, 14), (0, 9, 15), (0, 10, 2), (0, 10, 3), (0, 10, 6), (0, 10, 7), (0, 10, 14), (0, 10, 15), (0, 11, 2), (0, 11, 3), (0, 11, 6), (0, 11, 7), (0, 11, 14), (0, 11, 15), (0, 12, 2), (0, 12, 3), (0, 12, 6), (0, 12, 7), (0, 12, 14), (0, 12, 15), (0, 13, 2), (0, 13, 3), (0, 13, 6), (0, 13, 7), (0, 13, 14), (0, 13, 15), (0, 14, 2), (0, 14, 3), (0, 14, 6), (0, 14, 7), (0, 14, 14), (0, 14, 15), (0, 15, 2), (0, 15, 3), (0, 15, 6), (0, 15, 7), (0, 15, 14), (0, 15, 15), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 4), (1, 0, 7), (1, 0, 8), (1, 0, 9), (1, 0, 15), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 1, 8), (1, 1, 9), (1, 1, 15), (1, 2, 0), (1, 2, 1), (1, 2, 3), (1, 2, 4), (1, 2, 7), (1, 2, 8), (1, 2, 9), (1, 2, 15), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 3, 9), (1, 3, 15), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 4), (1, 4, 7), (1, 4, 8), (1, 4, 9), (1, 4, 15), (1, 5, 1), (1, 5, 3), (1, 5, 7), (1, 5, 9), (1, 5, 15), (1, 6, 0), (1, 6, 1), (1, 6, 3), (1, 6, 4), (1, 6, 7), (1, 6, 8), (1, 6, 9), (1, 6, 15), (1, 7, 1), (1, 7, 3), (1, 7, 7), (1, 7, 9), (1, 7, 15), (1, 8, 0), (1, 8, 1), (1, 8, 3), (1, 8, 4), (1, 8, 7), (1, 8, 8), (1, 8, 9), (1, 8, 15), (1, 9, 1), (1, 9, 3), (1, 9, 7), (1, 9, 9), (1, 9, 15), (1, 10, 0), (1, 10, 1), (1, 10, 3), (1, 10, 4), (1, 10, 7), (1, 10, 8), (1, 10, 9), (1, 10, 15), (1, 11, 1), (1, 11, 3), (1, 11, 7), (1, 11, 9), (1, 11, 15), (1, 12, 0), (1, 12, 1), (1, 12, 3), (1, 12, 4), (1, 12, 7), (1, 12, 8), (1, 12, 9), (1, 12, 15), (1, 13, 1), (1, 13, 3), (1, 13, 7), (1, 13, 9), (1, 13, 15), (1, 14, 0), (1, 14, 1), (1, 14, 3), (1, 14, 4), (1, 14, 7), (1, 14, 8), (1, 14, 9), (1, 14, 15), (1, 15, 1), (1, 15, 3), (1, 15, 7), (1, 15, 9), (1, 15, 15), (2, 0, 0), (2, 0, 1), (2, 0, 8), (2, 1, 0), (2, 1, 8), (2, 2, 0), (2, 2, 8), (2, 3, 0), (2, 3, 8), (2, 4, 0), (2, 4, 8), (2, 5, 0), (2, 5, 8), (2, 6, 0), (2, 6, 8), (2, 7, 0), (2, 7, 8), (2, 8, 0), (2, 8, 1), (2, 8, 8), (2, 9, 0), (2, 9, 8), (2, 10, 0), (2, 10, 8), (2, 11, 0), (2, 11, 8), (2, 12, 0), (2, 12, 8), (2, 13, 0), (2, 13, 8), (2, 14, 0), (2, 14, 8), (2, 15, 0), (2, 15, 8), (3, 0, 2), (3, 4, 2), (3, 8, 2), (3, 12, 2)]⟩, L 4 7 1, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (4, 1), (5, 6), (0, 1), (0, 1), (7, 3), (0, 1)], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 7), (0, 2, 2), (0, 2, 3), (0, 2, 7), (0, 6, 2), (0, 6, 3), (0, 6, 7), (0, 7, 2), (0, 7, 3), (0, 7, 7), (1, 0, 4), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 2, 0), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 7), (1, 4, 1), (1, 4, 6), (1, 5, 1), (1, 5, 6), (1, 6, 0), (1, 6, 2), (1, 6, 3), (1, 6, 4), (1, 6, 5), (1, 6, 7), (1, 7, 0), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 7, 5), (1, 7, 7), (2, 0, 0), (2, 0, 1), (2, 0, 5), (2, 1, 0), (2, 1, 4), (2, 1, 5), (2, 4, 0), (2, 4, 4), (2, 4, 5), (2, 5, 0), (2, 5, 4), (2, 5, 5), (3, 0, 2)]⟩, L 3 8 1, H 15, C 7 4, H 12, H 11]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := C 10 6
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := L 1 8 1
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, L 0 10 2, C 6 4, L 2 7 1, H 9, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, H 13, C 7 2, H 10, H 9]
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := L 4 5 1
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := L 2 6 1
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, H 9, L 3 7 1, L 2 7 1, L 3 7 1, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, H 9, C 7 2, C 8 2, C 7 4]
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := N 11 [H 12, R 14 7 0, L 2 10 1, L 3 10 1, H 12, R 14 5 0, R 16 9 0, H 16, H 12, H 13, L 2 10 1, L 3 10 1, H 12, R 14 5 0, C 10 2, R 16 7 0]
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 0), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := N 10 [L 0 11 2, L 4 7 1, L 5 6 2, L 3 8 1, H 11, L 1 11 1, L 2 9 1, L 3 9 1, H 17, L 4 7 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 1), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, L 3 8 1, H 11, C 7 4, C 9 2, C 7 6]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := N 9 [L 0 11 2, L 4 9 1, L 2 8 1, H 10, G ⟨5, [0, 1, 2, 3, 4, 9, 18, 19], [0, 1, 2, 3, 4, 5, 8, 9, 11, 18], [(0, 0, 0), (0, 0, 18), (0, 1, 11), (0, 2, 5), (0, 4, 0), (0, 4, 2), (0, 4, 18), (0, 9, 3), (0, 9, 11), (0, 18, 1), (0, 18, 5), (1, 0, 4), (1, 1, 0), (1, 1, 4), (1, 1, 9), (1, 9, 0), (1, 9, 1), (1, 9, 4), (1, 9, 9), (2, 0, 1), (2, 0, 8), (2, 0, 9), (2, 3, 4), (2, 4, 1), (2, 4, 9), (2, 19, 0), (2, 19, 4), (3, 0, 2), (3, 0, 18), (3, 2, 2), (3, 2, 18), (3, 18, 2), (3, 18, 18)]⟩, H 15, L 2 13 1, H 10, H 14, H 12, L 2 8 1, H 10, H 19, H 15, H 11, H 10]
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := C 7 2
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := N 7 [c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23]
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_24 = true := by
  unfold c_24
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_nil)))))))))))))))))

private def c_25 : BB4Cert := L 4 2 1
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := L 5 1 1
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 2), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := L 3 3 1
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 3), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := N 9 [L 0 10 2, L 4 6 2, N 12 [H 13, L 4 11 2, L 8 5 1, L 2 12 1, R 12 7 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, H 14, L 7 7 1, H 13, L 10 6 3, L 8 5 1, L 2 12 1, G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 1, 4), (0, 7, 0), (0, 7, 2), (0, 7, 4), (1, 0, 4), (1, 1, 0), (1, 1, 4), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 4), (1, 3, 5), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 4), (1, 7, 5), (2, 0, 0), (2, 0, 1), (2, 0, 4), (2, 0, 5), (2, 1, 1), (2, 1, 5), (2, 3, 1), (2, 3, 5), (2, 7, 1), (2, 7, 5), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3), (3, 7, 3)]⟩, L 2 14 1, H 14, C 12 2], L 3 7 1, N 10 [L 0 11 2, L 4 7 2, C 5 6, L 3 8 1, H 12, H 14, R 12 6 0, C 3 8, H 12, H 14, L 2 11 1, L 3 8 1, H 12, L 1 10 1, R 12 6 0, H 12], N 10 [L 0 11 2, L 4 7 2, C 5 6, L 3 8 1, C 10 7, R 14 7 0, H 12, C 3 8, H 13, L 10 6 1, H 12, L 3 8 1, R 12 5 0, L 1 10 1, H 12, C 10 2], L 2 8 1, C 3 8, N 11 [H 12, L 4 9 2, L 2 10 1, L 9 3 1, H 12, H 23, H 16, L 7 9 1, H 12, L 11 6 1, L 2 10 1, L 9 3 1, H 12, H 16, H 14, H 13], N 13 [H 14, L 4 12 2, L 8 6 1, L 3 13 1, H 14, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, H 18, L 7 8 1, H 14, L 10 6 2, L 8 6 1, L 3 13 1, H 14, C 13 6, L 8 12 1, C 13 2], N 11 [L 0 13 2, H 12, L 2 10 1, L 9 3 1, H 14, H 12, H 14, L 7 9 1, H 14, H 12, L 2 10 1, L 9 3 1, H 14, H 12, L 2 12 1, L 8 5 1], L 3 7 1, N 10 [L 0 12 2, H 11, L 2 9 1, C 6 6, H 12, H 14, R 12 6 0, L 1 11 1, H 13, H 11, L 2 9 1, C 9 2, H 12, C 7 4, R 12 6 0, H 12], N 10 [H 11, L 4 8 2, L 2 9 1, L 1 11 1, R 10 7 0, R 14 7 0, H 12, L 1 11 1, H 11, L 10 6 1, L 2 9 1, C 9 2, R 12 5 0, C 7 4, H 12, C 10 2], C 8 2, N 12 [H 13, L 4 10 2, L 2 11 1, L 3 13 1, R 11 7 1, R 16 9 0, H 14, L 1 13 1, H 13, L 12 6 1, L 2 11 1, C 9 4, R 14 7 0, C 7 6, H 14, C 11 2]]
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 0), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := L 1 5 1
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := N 9 [N 10 [L 0 12 2, H 11, L 2 9 1, L 0 12 2, H 12, C 6 6, L 0 18 2, L 1 11 1, H 13, H 11, L 2 9 1, L 0 12 2, H 12, L 0 14 2, C 7 4, H 12], N 10 [H 11, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 2 9 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 10 7 0, C 6 6, L 1 13 1, L 1 11 1, H 11, L 11 6 1, L 2 9 1, L 4 8 3, R 8 7 2, L 4 10 3, C 7 4, C 10 2], L 2 14 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, N 10 [C 0 21, R 16 1 0, R 11 1 0, H 12, H 31, R 12 1 0, R 11 1 0, R 13 1 0, H 12, L 1 20 1, C 7 4, H 12, R 8 5 1, H 14, R 11 1 0, H 12], N 10 [C 0 21, R 16 1 0, R 11 1 0, R 15 1 0, R 29 7 0, R 12 1 0, R 11 1 0, R 13 1 0, H 13, L 1 20 1, C 7 4, L 3 12 2, R 8 5 1, L 1 18 1, R 11 1 0, C 10 2], N 12 [H 13, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 2 11 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 10 7 2, C 6 8, L 1 17 1, L 1 13 1, H 13, L 13 8 1, L 2 11 1, L 2 12 1, R 8 9 2, L 2 14 1, C 7 6, C 11 2], R 13 1 0, N 10 [L 0 12 2, H 11, L 2 9 1, H 13, R 0 13 3, H 11, H 13, H 13, H 13, H 11, L 2 9 1, H 13, R 8 7 2, H 11, H 17, C 9 2], N 10 [H 11, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 2 9 1, L 16 11 1, H 11, R 14 1 0, L 2 21 1, L 1 11 1, H 11, L 11 6 1, L 2 9 1, L 3 15 2, H 11, C 8 6, L 11 8 1, C 9 2], L 10 3 1, L 3 9 2, N 10 [C 0 14, H 11, C 2 15, C 8 6, H 15, R 12 1 0, R 11 1 0, C 1 21, H 15, H 11, L 2 15 1, C 9 2, R 8 5 1, C 8 4, R 11 1 0, H 12], N 10 [H 11, R 15 1 0, C 2 15, C 1 21, R 10 7 1, R 12 1 0, R 11 1 0, C 1 21, H 11, L 11 8 1, L 2 15 1, C 9 2, R 8 5 1, C 8 4, R 11 1 0, C 10 2], C 8 2, N 12 [H 13, R 17 1 0, C 2 21, R 24 1 0, R 12 7 1, R 14 1 0, R 13 1 0, C 1 27, H 13, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 9 6, C 9 4, R 8 7 1, C 8 6, R 13 1 0, C 11 2]]
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := N 7 [L 0 8 2, L 4 4 1, L 5 3 2, L 3 5 1, L 0 8 2, C 4 4, N 12 [H 13, C 13 3, C 2 11, C 16 3, C 9 7, R 14 3 0, R 13 3 0, C 1 13, H 13, C 2 12, L 2 11 1, L 3 11 2, H 17, R 16 3 0, R 13 3 0, R 13 3 1], L 3 5 1, N 10 [L 0 11 2, L 4 7 1, L 5 6 2, L 3 8 1, L 0 12 2, C 7 4, L 2 9 1, H 11, L 8 3 2, L 4 7 1, H 12, L 3 8 1, H 15, C 9 2, H 12, H 11], L 4 4 1, N 9 [H 10, L 7 3 1, L 2 8 1, L 3 8 1, L 12 7 1, L 2 12 1, R 15 5 0, L 1 10 1, H 10, L 7 3 1, L 2 8 1, L 3 8 1, H 14, L 2 12 1, C 13 2, L 2 10 1], L 3 5 1, N 11 [L 0 12 2, L 4 8 2, G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 1, 4), (0, 7, 0), (0, 7, 2), (0, 7, 4), (1, 0, 1), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 4), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 4), (1, 3, 5), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 4), (1, 7, 5), (2, 0, 0), (2, 0, 1), (2, 0, 4), (2, 0, 5), (2, 1, 1), (2, 1, 5), (2, 3, 1), (2, 3, 5), (2, 7, 1), (2, 7, 5), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 2), (3, 1, 3), (3, 1, 4), (3, 3, 3), (3, 7, 3)]⟩, L 3 9 1, H 12, R 14 5 0, L 2 10 1, C 3 10, H 14, H 18, L 2 12 1, L 3 9 1, H 12, R 14 5 0, C 10 2, R 16 7 0], L 1 7 1, N 12 [H 13, R 13 3 0, L 2 13 1, R 18 3 0, R 9 7 1, R 14 3 0, R 13 3 0, R 20 3 0, H 13, L 15 12 1, L 2 13 1, L 3 13 2, H 17, R 16 3 0, R 13 3 0, R 13 3 1], C 6 2]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 3), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_31 = true := by decide

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_31]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_2_11_1
