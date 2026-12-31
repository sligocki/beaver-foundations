import BeaverFoundations.BB4Verifier

set_option maxRecDepth 100000

namespace BeaverFoundations.BB4Cert.S_r3_2_11_9

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 6 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := L 4 2 1
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 1), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := L 5 1 1
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := L 3 3 1
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 0 3), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := N 8 [L 0 9 2, L 0 11 2, L 0 10 2, L 3 6 1, C 0 12, C 0 16, C 0 12, C 3 6, L 6 3 2, L 4 5 2, C 8 2, L 3 6 1, H 15, L 1 8 1, H 20, L 0 11 2]
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := L 0 11 2
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 1), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := L 2 6 1
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 2), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := N 8 [L 0 9 2, L 0 11 2, L 0 10 2, L 3 6 1, C 0 12, C 0 16, H 10, C 3 6, L 6 3 2, L 4 5 2, H 10, L 3 6 1, H 16, L 1 8 1, H 10, L 3 8 1]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 3), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 8 [H 12, C 1 8, C 10 9, L 1 36 1, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (3, 0, 2), (3, 1, 2), (3, 2, 2)]⟩, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (3, 0, 2), (3, 1, 2), (3, 2, 2)]⟩, R 0 10 3, H 20, R 6 11 0, L 1 8 1, C 8 2, L 3 9 2, H 12, C 9 7, H 17, R 7 3 0]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 0), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (3, 0, 2), (3, 1, 2), (3, 2, 2)]⟩
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := L 2 9 1
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 2), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := N 8 [L 0 13 2, C 1 8, L 1 19 1, L 1 17 1, G ⟨4, [0, 1, 2, 4, 9], [0, 1, 2, 3, 6, 10, 11, 12, 13], [(0, 0, 0), (0, 0, 6), (0, 4, 0), (0, 4, 6), (1, 0, 6), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 11), (1, 9, 0), (1, 9, 3), (1, 9, 6), (1, 9, 11), (2, 0, 1), (2, 0, 12), (2, 0, 13), (2, 4, 1), (2, 4, 13), (3, 0, 2), (3, 0, 10), (3, 2, 1), (3, 2, 2), (3, 2, 10), (3, 2, 13)]⟩, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 2, 0), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (2, 2, 1), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, R 0 10 3, C 3 18, L 6 9 4, L 1 8 1, H 10, L 3 9 2, H 13, L 1 15 1, C 15 2, R 7 3 0]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := N 8 [L 0 9 2, L 0 11 2, C 5 4, L 3 6 1, C 0 11, C 6 4, L 2 7 1, H 9, L 6 3 2, L 4 5 2, C 8 2, L 3 6 1, H 14, C 7 2, H 10, H 9]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := L 4 5 2
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 1), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := L 2 6 1
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := N 8 [L 0 9 2, L 0 11 2, C 5 4, L 3 6 1, H 9, L 3 7 1, L 2 7 1, C 9 7, L 6 3 2, L 4 5 2, H 10, L 3 6 1, H 9, C 7 2, C 8 2, R 7 5 1]
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := N 8 [C 0 11, H 13, H 10, H 9, H 22, H 21, H 16, H 12, L 6 5 3, C 7 2, H 10, H 9, H 12, H 11, H 17, R 7 3 0]
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 0), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := N 11 [H 12, L 1 12 1, L 2 10 2, L 12 8 1, H 12, C 7 10, C 7 8, R 8 9 1, H 12, C 7 6, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 6)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (7, 4), (8, 9), (4, 4), (4, 4), (10, 6), (11, 4), (4, 4)], [(0, 0, 0), (0, 0, 5), (0, 0, 10), (1, 0, 5), (1, 0, 10), (1, 1, 0), (1, 1, 3), (1, 1, 9), (1, 3, 1), (1, 3, 6), (1, 4, 0), (1, 4, 3), (1, 4, 9), (1, 5, 1), (1, 5, 6), (1, 6, 0), (1, 6, 3), (1, 6, 9), (1, 7, 1), (1, 7, 6), (2, 0, 1), (2, 0, 6), (2, 0, 7), (2, 0, 11), (2, 3, 1), (2, 3, 6), (2, 5, 1), (2, 5, 6), (2, 7, 1), (2, 7, 6), (3, 0, 2), (3, 0, 8), (3, 1, 3), (3, 1, 9), (3, 4, 3), (3, 4, 9), (3, 6, 3), (3, 6, 9)]⟩, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 1), (2, 3, 1), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, H 12, C 8 4, C 10 2, R 7 7 0]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := N 9 [H 10, H 12, L 2 8 1, G ⟨5, [0, 1, 3, 6, 13, 22, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 18, 19, 24, 25], [(0, 0, 0), (0, 0, 2), (0, 0, 6), (0, 0, 18), (0, 6, 0), (0, 6, 2), (0, 6, 6), (0, 6, 18), (0, 22, 0), (0, 22, 2), (0, 22, 6), (0, 22, 18), (1, 0, 6), (1, 0, 18), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 1, 9), (1, 1, 19), (1, 1, 25), (1, 13, 0), (1, 13, 1), (1, 13, 3), (1, 13, 7), (1, 13, 9), (1, 13, 19), (1, 13, 25), (2, 0, 1), (2, 0, 4), (2, 0, 12), (2, 3, 0), (2, 3, 1), (2, 3, 3), (2, 3, 4), (2, 3, 9), (2, 3, 12), (2, 3, 19), (2, 3, 25), (2, 6, 1), (2, 22, 1), (2, 27, 0), (2, 27, 1), (2, 27, 3), (2, 27, 4), (2, 27, 9), (2, 27, 12), (2, 27, 19), (2, 27, 25), (3, 0, 2), (3, 0, 5), (3, 0, 8), (3, 0, 13), (3, 0, 24), (3, 1, 3), (3, 1, 7), (3, 1, 19), (3, 3, 2), (3, 3, 8), (3, 3, 24), (3, 6, 5), (3, 6, 13), (3, 13, 3), (3, 13, 7), (3, 13, 19), (3, 22, 5), (3, 22, 13), (3, 27, 2), (3, 27, 8), (3, 27, 24)]⟩, H 10, R 7 12 0, L 2 13 1, R 9 15 0, H 10, L 4 9 3, L 2 8 1, L 3 8 2, H 10, R 7 12 0, C 8 2, R 7 5 0]
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := N 8 [H 9, C 7 4, C 7 8, C 7 10, H 15, R 7 12 0, H 25, C 3 11, H 9, C 7 2, H 12, L 3 8 2, H 13, R 7 7 0, C 15 2, R 7 3 0]
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := N 7 [c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19]
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_20 = true := by
  unfold c_20
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_nil)))))))))))))))))

private def c_21 : BB4Cert := C 4 2
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 1), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := L 2 5 1
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 2), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := L 3 3 1
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 0 1 3), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, L 0 9 2, L 4 5 1, C 5 4, L 3 6 1, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, H 12, L 1 8 1, H 12, L 0 11 2]
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := L 4 5 1
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := L 2 6 1
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, L 0 9 2, L 4 5 1, C 5 4, L 3 6 1, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, H 13, L 1 8 1, H 10, L 3 8 1]
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 0 3), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := N 10 [H 14, L 11 10 1, R 18 11 0, L 1 14 1, G ⟨6, [0, 1, 2, 4, 5, 9, 10, 18, 20, 36, 41], [0, 1, 2, 3, 6, 12, 13, 26, 27, 44, 45, 54, 55], [(0, 0, 0), (0, 0, 6), (0, 0, 13), (0, 0, 26), (0, 0, 27), (0, 0, 45), (0, 0, 54), (0, 2, 1), (0, 2, 6), (0, 2, 13), (0, 2, 45), (0, 2, 54), (0, 4, 0), (0, 4, 6), (0, 4, 54), (0, 10, 1), (0, 10, 13), (0, 10, 45), (0, 18, 1), (0, 18, 13), (0, 18, 45), (0, 20, 0), (0, 20, 6), (0, 20, 54), (0, 36, 0), (0, 36, 6), (0, 36, 54), (1, 0, 6), (1, 0, 54), (1, 0, 55), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 13), (1, 1, 27), (1, 1, 45), (1, 1, 54), (1, 5, 3), (1, 5, 6), (1, 5, 27), (1, 5, 54), (1, 9, 0), (1, 9, 3), (1, 9, 6), (1, 9, 27), (1, 9, 54), (1, 41, 0), (1, 41, 3), (1, 41, 6), (1, 41, 27), (1, 41, 54), (2, 0, 1), (2, 0, 12), (2, 0, 13), (2, 0, 44), (2, 0, 45), (2, 2, 13), (2, 2, 45), (2, 4, 1), (2, 4, 13), (2, 4, 45), (2, 20, 1), (2, 20, 13), (2, 20, 45), (2, 36, 1), (2, 36, 13), (2, 36, 45), (3, 0, 2), (3, 0, 26), (3, 1, 26), (3, 2, 2), (3, 2, 26), (3, 10, 2), (3, 10, 26), (3, 18, 2), (3, 18, 26)]⟩, R 7 22 0, L 28 25 4, H 15, R 8 11 0, L 4 12 3, L 12 6 1, L 1 14 1, H 14, R 11 7 3, H 14, R 9 3 0]
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 0), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := L 0 11 2
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := L 4 7 1
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := L 5 6 2
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := L 3 8 1
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_32 = true := by decide

private def c_33 : BB4Cert := G ⟨4, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], [0, 1, 2, 3, 6, 7, 10, 11, 12, 13], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 10), (0, 0, 11), (0, 0, 13), (0, 1, 2), (0, 1, 3), (0, 1, 10), (0, 1, 11), (0, 2, 1), (0, 2, 10), (0, 2, 11), (0, 2, 13), (0, 4, 0), (0, 4, 2), (0, 4, 3), (0, 4, 6), (0, 4, 10), (0, 4, 11), (0, 4, 13), (0, 5, 2), (0, 5, 3), (0, 5, 10), (0, 5, 11), (0, 8, 1), (0, 8, 2), (0, 8, 3), (0, 8, 6), (0, 8, 10), (0, 8, 11), (0, 8, 13), (0, 9, 2), (0, 9, 3), (0, 9, 10), (0, 9, 11), (0, 10, 1), (0, 10, 10), (0, 10, 11), (0, 10, 13), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 6), (1, 0, 7), (1, 0, 11), (1, 0, 13), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 6), (1, 1, 11), (1, 1, 13), (1, 2, 0), (1, 2, 1), (1, 2, 6), (1, 2, 7), (1, 2, 13), (1, 3, 1), (1, 3, 13), (1, 4, 0), (1, 4, 3), (1, 4, 6), (1, 4, 7), (1, 4, 11), (1, 5, 6), (1, 5, 13), (1, 6, 0), (1, 6, 6), (1, 8, 1), (1, 8, 3), (1, 8, 6), (1, 8, 7), (1, 8, 11), (1, 8, 13), (1, 9, 0), (1, 9, 1), (1, 9, 3), (1, 9, 6), (1, 9, 11), (1, 9, 13), (1, 10, 6), (1, 10, 7), (1, 11, 1), (1, 11, 13), (2, 0, 0), (2, 0, 1), (2, 0, 12), (2, 0, 13), (2, 1, 0), (2, 1, 12), (2, 2, 0), (2, 2, 12), (2, 2, 13), (2, 3, 0), (2, 3, 12), (2, 4, 1), (2, 4, 12), (2, 4, 13), (2, 5, 12), (2, 8, 0), (2, 8, 1), (2, 8, 12), (2, 8, 13), (2, 9, 0), (2, 9, 12), (2, 10, 0), (2, 10, 12), (2, 10, 13), (2, 11, 0), (2, 11, 12), (3, 0, 2), (3, 0, 10), (3, 1, 10), (3, 2, 2), (3, 2, 10), (3, 4, 2), (3, 4, 10), (3, 5, 10), (3, 8, 2), (3, 8, 10), (3, 9, 10), (3, 10, 2), (3, 10, 10)]⟩
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := C 4 8
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := L 2 9 1
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := H 11
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := G ⟨4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 6, 7, 10, 11, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 0, 10), (0, 0, 11), (0, 0, 14), (0, 0, 15), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 1, 10), (0, 1, 11), (0, 1, 14), (0, 1, 15), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 2, 7), (0, 2, 10), (0, 2, 11), (0, 2, 14), (0, 2, 15), (0, 3, 2), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 3, 10), (0, 3, 11), (0, 3, 14), (0, 3, 15), (0, 4, 2), (0, 4, 3), (0, 4, 6), (0, 4, 7), (0, 4, 10), (0, 4, 11), (0, 4, 14), (0, 4, 15), (0, 5, 2), (0, 5, 3), (0, 5, 6), (0, 5, 7), (0, 5, 10), (0, 5, 11), (0, 5, 14), (0, 5, 15), (0, 6, 2), (0, 6, 3), (0, 6, 6), (0, 6, 7), (0, 6, 10), (0, 6, 11), (0, 6, 14), (0, 6, 15), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (0, 7, 10), (0, 7, 11), (0, 7, 14), (0, 7, 15), (0, 8, 2), (0, 8, 3), (0, 8, 6), (0, 8, 7), (0, 8, 10), (0, 8, 11), (0, 8, 14), (0, 8, 15), (0, 9, 2), (0, 9, 3), (0, 9, 6), (0, 9, 7), (0, 9, 10), (0, 9, 11), (0, 9, 14), (0, 9, 15), (0, 10, 2), (0, 10, 3), (0, 10, 6), (0, 10, 7), (0, 10, 10), (0, 10, 11), (0, 10, 14), (0, 10, 15), (0, 11, 2), (0, 11, 3), (0, 11, 6), (0, 11, 7), (0, 11, 10), (0, 11, 11), (0, 11, 14), (0, 11, 15), (0, 12, 2), (0, 12, 3), (0, 12, 6), (0, 12, 7), (0, 12, 10), (0, 12, 11), (0, 12, 14), (0, 12, 15), (0, 13, 2), (0, 13, 3), (0, 13, 6), (0, 13, 7), (0, 13, 10), (0, 13, 11), (0, 13, 14), (0, 13, 15), (0, 14, 2), (0, 14, 3), (0, 14, 6), (0, 14, 7), (0, 14, 10), (0, 14, 11), (0, 14, 14), (0, 14, 15), (0, 15, 2), (0, 15, 3), (0, 15, 6), (0, 15, 7), (0, 15, 10), (0, 15, 11), (0, 15, 14), (0, 15, 15), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 6), (1, 0, 7), (1, 0, 11), (1, 0, 13), (1, 0, 14), (1, 0, 15), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 7), (1, 1, 11), (1, 1, 13), (1, 1, 15), (1, 2, 0), (1, 2, 1), (1, 2, 3), (1, 2, 6), (1, 2, 7), (1, 2, 11), (1, 2, 13), (1, 2, 14), (1, 2, 15), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 3, 11), (1, 3, 13), (1, 3, 15), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 6), (1, 4, 7), (1, 4, 11), (1, 4, 13), (1, 4, 14), (1, 4, 15), (1, 5, 1), (1, 5, 3), (1, 5, 7), (1, 5, 11), (1, 5, 13), (1, 5, 15), (1, 6, 0), (1, 6, 1), (1, 6, 3), (1, 6, 6), (1, 6, 7), (1, 6, 11), (1, 6, 13), (1, 6, 14), (1, 6, 15), (1, 7, 1), (1, 7, 3), (1, 7, 7), (1, 7, 11), (1, 7, 13), (1, 7, 15), (1, 8, 0), (1, 8, 1), (1, 8, 3), (1, 8, 6), (1, 8, 7), (1, 8, 11), (1, 8, 13), (1, 8, 14), (1, 8, 15), (1, 9, 1), (1, 9, 3), (1, 9, 7), (1, 9, 11), (1, 9, 13), (1, 9, 15), (1, 10, 0), (1, 10, 1), (1, 10, 3), (1, 10, 6), (1, 10, 7), (1, 10, 11), (1, 10, 13), (1, 10, 14), (1, 10, 15), (1, 11, 1), (1, 11, 3), (1, 11, 7), (1, 11, 11), (1, 11, 13), (1, 11, 15), (1, 12, 0), (1, 12, 1), (1, 12, 3), (1, 12, 6), (1, 12, 7), (1, 12, 11), (1, 12, 13), (1, 12, 14), (1, 12, 15), (1, 13, 1), (1, 13, 3), (1, 13, 7), (1, 13, 11), (1, 13, 13), (1, 13, 15), (1, 14, 0), (1, 14, 1), (1, 14, 3), (1, 14, 6), (1, 14, 7), (1, 14, 11), (1, 14, 13), (1, 14, 14), (1, 14, 15), (1, 15, 1), (1, 15, 3), (1, 15, 7), (1, 15, 11), (1, 15, 13), (1, 15, 15), (2, 0, 0), (2, 0, 1), (2, 0, 12), (2, 1, 0), (2, 1, 12), (2, 2, 0), (2, 2, 12), (2, 3, 0), (2, 3, 12), (2, 4, 0), (2, 4, 12), (2, 5, 0), (2, 5, 12), (2, 6, 0), (2, 6, 12), (2, 7, 0), (2, 7, 12), (2, 8, 0), (2, 8, 1), (2, 8, 12), (2, 9, 0), (2, 9, 12), (2, 10, 0), (2, 10, 12), (2, 11, 0), (2, 11, 12), (2, 12, 0), (2, 12, 12), (2, 13, 0), (2, 13, 12), (2, 14, 0), (2, 14, 12), (2, 15, 0), (2, 15, 12), (3, 0, 2), (3, 4, 2), (3, 8, 2), (3, 12, 2)]⟩
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := L 4 7 1
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (8, 5), (0, 1)], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 2), (0, 2, 3), (0, 2, 6), (0, 2, 7), (0, 6, 2), (0, 6, 3), (0, 6, 6), (0, 6, 7), (0, 7, 2), (0, 7, 3), (0, 7, 6), (0, 7, 7), (1, 0, 4), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 1, 8), (1, 2, 0), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 6), (1, 2, 7), (1, 2, 8), (1, 4, 1), (1, 4, 5), (1, 5, 1), (1, 5, 5), (1, 6, 0), (1, 6, 2), (1, 6, 3), (1, 6, 4), (1, 6, 6), (1, 6, 7), (1, 6, 8), (1, 7, 0), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 7, 6), (1, 7, 7), (1, 7, 8), (2, 0, 0), (2, 0, 1), (2, 0, 4), (2, 0, 8), (2, 1, 0), (2, 1, 4), (2, 1, 8), (2, 4, 0), (2, 4, 4), (2, 4, 8), (2, 5, 0), (2, 5, 4), (2, 5, 8), (3, 0, 2)]⟩
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := L 3 8 1
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := H 26
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_41 = true := by decide

private def c_42 : BB4Cert := C 7 4
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_42 = true := by decide

private def c_43 : BB4Cert := H 12
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := H 11
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := N 10 [c_29, c_30, c_31, c_32, c_33, c_34, c_35, c_36, c_37, c_38, c_39, c_40, c_41, c_42, c_43, c_44]
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_45 = true := by
  unfold c_45
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_nil)))))))))))))))))

private def c_46 : BB4Cert := L 2 15 1
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := L 1 8 1
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_47 = true := by decide

private def c_48 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, C 0 15, C 6 4, L 2 7 1, H 9, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, H 18, C 7 2, H 10, H 9]
private theorem ok_48 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_48 = true := by decide

private def c_49 : BB4Cert := L 4 5 1
private theorem ok_49 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_49 = true := by decide

private def c_50 : BB4Cert := L 2 6 1
private theorem ok_50 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_50 = true := by decide

private def c_51 : BB4Cert := N 8 [L 0 9 2, L 4 5 1, L 5 4 1, L 3 6 1, H 9, L 3 7 1, L 2 7 1, L 3 7 1, L 6 3 2, L 4 5 1, L 5 4 1, L 3 6 1, H 9, C 7 2, C 8 2, R 14 5 0]
private theorem ok_51 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_51 = true := by decide

private def c_52 : BB4Cert := N 10 [C 0 15, H 15, H 12, H 11, H 24, H 18, H 17, H 14, L 12 5 1, C 9 2, H 12, H 11, H 14, H 13, H 14, R 9 3 0]
private theorem ok_52 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 0), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_52 = true := by decide

private def c_53 : BB4Cert := N 10 [L 0 11 2, L 4 7 1, L 5 6 2, L 3 8 1, H 11, L 1 11 1, L 2 9 1, L 3 9 1, H 17, L 4 7 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 1), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, L 3 8 1, H 11, C 7 4, C 9 2, R 15 7 0]
private theorem ok_53 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_53 = true := by decide

private def c_54 : BB4Cert := N 9 [L 0 11 2, L 4 9 1, L 2 8 1, H 10, R 0 13 4, H 12, H 14, H 10, H 14, H 12, L 2 8 1, H 10, H 16, H 12, H 11, H 10]
private theorem ok_54 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_54 = true := by decide

private def c_55 : BB4Cert := N 10 [H 11, C 7 4, L 5 8 2, L 3 10 1, H 11, H 15, C 8 4, H 25, H 11, C 9 2, L 9 6 2, L 3 10 1, H 11, R 11 7 0, C 10 2, R 12 3 0]
private theorem ok_55 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_55 = true := by decide

private def c_56 : BB4Cert := N 7 [c_24, c_25, c_26, c_27, c_28, c_45, c_46, c_47, c_48, c_49, c_50, c_51, c_52, c_53, c_54, c_55]
private theorem ok_56 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_56 = true := by
  unfold c_56
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_cons ok_48 (verifyBB4Children_cons ok_49 (verifyBB4Children_cons ok_50 (verifyBB4Children_cons ok_51 (verifyBB4Children_cons ok_52 (verifyBB4Children_cons ok_53 (verifyBB4Children_cons ok_54 (verifyBB4Children_cons ok_55 (verifyBB4Children_nil)))))))))))))))))

private def c_57 : BB4Cert := L 4 2 1
private theorem ok_57 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 1), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_57 = true := by decide

private def c_58 : BB4Cert := L 5 1 1
private theorem ok_58 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 2), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_58 = true := by decide

private def c_59 : BB4Cert := L 3 3 1
private theorem ok_59 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 0 3), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_59 = true := by decide

private def c_60 : BB4Cert := N 7 [N 8 [L 0 10 2, L 0 10 2, L 2 7 1, H 9, L 1 15 1, H 19, H 15, L 1 9 1, L 9 3 1, L 0 10 2, L 2 7 1, H 9, H 15, H 11, H 15, L 0 14 2], N 15 [L 0 16 2, L 10 6 2, L 5 11 3, L 3 13 1, H 16, L 9 7 1, L 2 14 1, L 3 14 1, L 8 9 1, L 4 12 2, H 17, L 3 13 1, H 16, L 8 8 1, C 14 2, L 8 10 1], N 9 [L 0 10 2, L 8 6 1, L 5 5 3, L 3 7 1, H 10, C 8 6, L 2 8 1, C 3 8, L 2 10 1, L 4 6 2, H 11, L 3 7 1, H 10, L 2 9 1, C 8 2, L 2 11 1], N 8 [H 9, L 3 7 1, L 2 7 1, L 3 7 1, L 1 15 1, L 24 15 3, H 10, L 1 9 1, H 9, L 3 7 1, L 2 7 1, L 3 7 1, H 16, L 1 13 1, H 10, L 3 11 1], N 8 [H 12, H 11, H 13, L 9 14 1, H 15, H 14, H 13, H 20, R 6 11 0, H 11, H 12, L 3 12 2, H 12, R 9 7 3, H 13, R 7 3 0], N 14 [H 19, L 15 6 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, L 55 13 1, H 15, R 8 7 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 2, 3), (2, 3, 0), (2, 3, 1), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, R 8 12 0, R 6 9 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, H 16, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 3, 0), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, H 15, R 8 7 0, C 13 2, R 7 10 0], L 2 12 1, N 8 [H 13, L 9 6 1, L 14 7 2, L 14 9 1, H 16, R 3 23 2, R 2 12 3, R 3 16 2, H 15, L 4 8 3, H 10, L 3 12 2, H 13, L 1 22 1, C 12 2, R 7 3 0], N 8 [L 0 10 2, H 18, L 2 7 1, H 9, R 0 11 3, C 6 4, L 2 13 1, H 9, L 9 3 1, L 4 9 2, L 2 7 1, H 9, H 14, C 7 2, H 10, H 9], L 4 6 2, N 9 [L 0 10 2, L 8 6 1, L 5 5 3, L 3 7 1, H 10, H 12, L 2 8 1, C 10 9, L 2 10 1, L 4 6 2, H 11, L 3 7 1, H 10, L 2 9 1, C 8 2, R 7 7 2], N 8 [H 9, L 3 7 1, L 2 7 1, L 3 7 1, H 9, L 3 9 1, L 3 9 1, R 9 7 0, H 9, L 3 7 1, L 2 7 1, L 3 7 1, H 9, C 7 2, C 8 2, R 7 5 1], N 8 [C 0 12, H 13, H 10, H 9, H 22, H 14, H 13, H 12, L 9 5 1, C 7 2, H 10, H 9, H 12, H 11, H 13, R 7 3 0], N 11 [H 12, L 13 6 1, L 2 18 2, L 12 9 1, H 12, C 7 10, C 7 8, R 8 9 1, H 12, C 7 6, H 15, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (1, 0, 2), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 1), (2, 1, 1), (2, 3, 1), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, H 12, C 8 4, C 10 2, R 7 7 0], N 9 [H 10, H 12, H 16, L 9 13 1, H 10, R 8 6 1, L 2 18 1, R 8 11 1, H 10, L 4 12 3, H 13, L 3 9 2, H 10, R 8 6 1, C 8 2, R 7 5 0], N 8 [H 9, C 7 4, L 2 9 1, C 7 11, H 15, R 7 10 0, C 18 4, R 3 11 2, H 9, C 7 2, L 2 9 1, L 3 9 2, H 13, R 7 7 0, C 12 2, R 7 3 0]]
private theorem ok_60 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 0), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_60 = true := by decide

private def c_61 : BB4Cert := L 1 5 1
private theorem ok_61 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_61 = true := by decide

private def c_62 : BB4Cert := N 8 [N 9 [L 0 10 2, H 18, L 2 14 1, L 3 7 1, H 11, C 4 6, L 0 13 2, L 3 7 1, H 11, L 4 6 2, L 0 13 2, L 3 7 1, H 11, L 1 9 1, C 6 4, H 11], N 9 [L 0 10 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 2 14 1, L 3 7 1, H 12, C 4 6, L 1 22 1, L 3 7 1, H 12, L 4 6 2, L 2 18 1, L 3 7 1, H 12, L 1 9 1, C 6 4, C 8 4], L 2 7 1, L 3 7 1, N 9 [L 0 15 2, L 1 9 1, R 15 1 0, H 11, R 0 11 3, H 10, L 1 11 1, R 0 11 3, H 11, L 1 9 1, C 6 4, H 11, R 10 5 0, H 10, R 13 1 0, H 15], N 9 [L 0 15 2, L 1 9 1, R 15 1 0, L 3 9 1, H 10, R 12 1 0, L 1 11 1, R 12 1 0, H 12, L 1 9 1, C 6 4, L 3 9 1, H 10, L 1 17 1, R 13 1 0, R 12 1 0], N 11 [L 0 12 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 5 7 3, L 3 9 1, H 12, R 16 1 0, L 2 10 1, L 2 11 1, H 14, L 4 8 2, L 2 13 1, L 3 9 1, H 12, C 12 8, L 2 12 1, C 8 4], R 9 7 0, N 9 [L 0 10 2, H 17, L 5 5 3, L 3 7 1, C 0 13, H 10, L 2 8 1, H 12, H 11, L 4 6 2, H 14, L 3 7 1, R 10 7 0, H 10, H 13, C 8 2], N 9 [L 0 10 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 5 5 3, L 3 7 1, H 10, R 14 1 0, L 2 8 1, L 4 7 2, H 12, L 4 6 2, L 4 9 2, L 3 7 1, H 10, C 10 6, L 4 8 2, C 8 2], L 2 7 1, L 3 7 1, N 9 [L 0 12 2, H 10, L 2 11 1, H 12, H 20, H 10, H 12, H 20, H 13, H 10, L 2 11 1, C 8 2, R 10 5 0, H 10, R 13 1 0, H 17], N 9 [H 10, R 27 1 0, L 2 11 1, L 1 15 1, H 10, R 12 1 0, L 2 14 1, L 1 24 1, H 10, L 4 8 2, L 2 11 1, C 8 2, H 10, C 10 4, R 13 1 0, R 9 7 0], C 7 2, N 12 [H 13, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 2 21 2, L 13 15 2, H 13, R 15 1 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 10 3 0, H 13, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 8 7 0, R 8 5 0, H 13, R 9 7 0, R 9 5 0, R 10 3 0]]
private theorem ok_62 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_62 = true := by decide

private def c_63 : BB4Cert := N 7 [L 0 8 2, L 4 4 1, L 5 3 2, L 3 5 1, N 8 [L 0 9 2, L 4 5 1, C 5 4, L 3 6 1, C 0 11, C 9 5, L 2 7 1, H 9, R 10 11 0, L 4 5 1, H 10, L 3 6 1, H 14, C 11 7, H 10, H 9], C 9 5, L 2 6 1, N 8 [L 0 9 2, L 4 5 1, C 5 4, L 3 6 1, H 9, C 9 5, L 2 7 1, C 9 7, H 21, L 4 5 1, L 2 9 1, L 3 6 1, H 9, L 1 17 1, C 8 2, R 10 3 0], N 10 [L 0 11 2, L 4 7 1, L 5 6 2, L 3 8 1, C 0 15, C 7 4, L 2 9 1, H 11, L 8 3 2, L 4 7 1, H 12, L 3 8 1, H 18, C 9 2, H 12, H 11], L 4 4 1, N 9 [H 10, L 7 3 1, L 2 8 1, L 3 8 1, H 10, R 9 15 0, L 6 5 1, R 10 9 0, H 10, L 7 3 1, L 2 8 1, L 3 8 1, H 10, L 2 12 1, C 9 2, R 9 7 0], L 3 5 1, N 8 [L 0 10 2, H 17, L 2 7 1, H 9, R 0 11 3, R 9 5 0, C 6 4, H 9, L 8 5 1, C 7 2, L 2 7 1, H 9, H 14, H 13, H 10, H 9], N 13 [H 14, L 14 8 2, L 2 22 2, L 14 11 1, H 14, C 8 10, C 8 8, R 8 11 0, H 14, C 8 6, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 14, C 10 4, C 12 2, R 9 7 0], N 9 [L 0 10 2, L 4 6 1, L 5 5 2, L 3 7 1, H 10, R 13 6 0, L 2 8 1, C 10 9, H 14, L 4 6 1, L 2 10 1, L 3 7 1, H 10, R 13 6 0, C 8 2, R 11 5 0], N 8 [H 9, C 6 4, L 2 7 1, L 3 7 1, H 9, R 9 5 0, C 6 4, R 9 7 0, H 9, C 7 2, L 2 7 1, L 3 7 1, H 9, R 9 7 0, C 8 2, R 10 3 0]]
private theorem ok_63 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, some (tr4 1 1 3), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_63 = true := by decide

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_3, c_20, c_21, c_22, c_23, c_56, c_57, c_58, c_59, c_60, c_61, c_62, c_63]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 0 2), none, none, some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_56 (verifyBB4Children_cons ok_57 (verifyBB4Children_cons ok_58 (verifyBB4Children_cons ok_59 (verifyBB4Children_cons ok_60 (verifyBB4Children_cons ok_61 (verifyBB4Children_cons ok_62 (verifyBB4Children_cons ok_63 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_2_11_9
