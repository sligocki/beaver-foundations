import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_8_3_2

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 5 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := L 4 2 1
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := L 4 1 1
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 2), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := L 3 2 1
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 0 3), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := L 0 5 2
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 0), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := L 0 8 2
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := L 5 3 1
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 1), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := C 4 4
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := L 3 5 1
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 0 3), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := F ⟨[(0, 1), (2, 3), (3, 4), (3, 3), (2, 3)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (9, 10), (6, 6), (11, 12), (6, 6), (4, 5), (6, 6), (7, 8), (9, 10)], [(0, 0, 0), (0, 0, 2), (0, 0, 7), (0, 0, 9), (0, 2, 0), (0, 2, 2), (0, 2, 7), (0, 2, 9), (1, 0, 4), (1, 0, 5), (1, 0, 11), (1, 0, 12), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 1, 11), (1, 1, 12), (1, 4, 0), (1, 4, 1), (1, 4, 4), (1, 4, 5), (1, 4, 11), (1, 4, 12), (2, 0, 3), (2, 0, 7), (2, 0, 8), (2, 0, 9), (2, 0, 10), (2, 2, 3), (2, 2, 8), (2, 2, 10), (3, 0, 4), (3, 0, 11), (3, 1, 4), (3, 1, 11), (3, 4, 4), (3, 4, 11)]⟩
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := C 11 3
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := C 8 4
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 2), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := N 13 [C 0 14, C 14 5, C 14 5, C 14 5, C 0 14, C 14 5, C 14 5, C 14 5, R 15 5 0, C 10 4, C 14 5, C 8 6, R 19 5 0, C 1 13, R 14 5 0, C 16 5]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 0 1 3), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := N 10 [L 0 11 2, L 5 6 1, L 4 7 2, L 3 8 1, C 0 16, C 7 4, L 2 9 1, H 11, L 8 3 2, L 5 6 1, L 6 5 2, L 3 8 1, H 19, C 9 2, H 12, H 11]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := L 5 3 1
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 1), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := C 6 2
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := L 3 5 1
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 0 3), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := N 13 [H 14, L 19 7 3, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (9, 10), (6, 6), (11, 12), (6, 6), (4, 5), (6, 6), (13, 8), (9, 10), (11, 12)], [(0, 0, 0), (0, 1, 2), (0, 1, 7), (0, 1, 9), (0, 1, 13), (0, 4, 0), (0, 4, 2), (0, 4, 7), (0, 4, 9), (0, 4, 13), (1, 0, 4), (1, 0, 5), (1, 0, 11), (1, 0, 12), (1, 1, 0), (1, 3, 1), (1, 3, 4), (1, 3, 5), (1, 3, 11), (1, 3, 12), (1, 5, 0), (1, 5, 1), (1, 5, 4), (1, 5, 5), (1, 5, 11), (1, 5, 12), (2, 0, 3), (2, 0, 7), (2, 0, 9), (2, 0, 13), (2, 1, 8), (2, 1, 10), (2, 4, 3), (2, 4, 8), (2, 4, 10), (3, 0, 4), (3, 0, 5), (3, 0, 12), (3, 3, 5), (3, 3, 12), (3, 5, 5), (3, 5, 12)]⟩, L 15 9 2, R 8 6 0, H 17, R 9 6 0, H 19, H 14, H 15, G ⟨5, [0, 1, 3, 7, 15, 31], [0, 1, 2, 3, 4, 5, 8, 10, 11, 20, 21], [(0, 0, 0), (0, 1, 2), (0, 1, 10), (0, 7, 0), (0, 7, 2), (0, 7, 10), (0, 31, 0), (0, 31, 2), (0, 31, 10), (1, 0, 4), (1, 0, 5), (1, 0, 20), (1, 0, 21), (1, 1, 0), (1, 3, 1), (1, 3, 5), (1, 3, 21), (1, 15, 0), (1, 15, 1), (1, 15, 5), (1, 15, 21), (1, 31, 0), (1, 31, 1), (1, 31, 5), (1, 31, 21), (2, 0, 3), (2, 0, 8), (2, 0, 10), (2, 0, 11), (2, 1, 11), (2, 3, 11), (2, 7, 3), (2, 7, 11), (2, 15, 3), (2, 15, 11), (2, 31, 3), (2, 31, 11), (3, 0, 4), (3, 0, 20), (3, 0, 21), (3, 1, 21), (3, 3, 5), (3, 3, 21), (3, 7, 5), (3, 7, 21), (3, 15, 5), (3, 15, 21), (3, 31, 5), (3, 31, 21)]⟩, H 21, R 8 6 0, H 29, R 9 6 0, L 18 11 1]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := L 1 7 1
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := R 8 4 0
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := L 2 7 1
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := N 7 [c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_21 = true := by
  unfold c_21
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_nil)))))))))))))))))

private def c_22 : BB4Cert := C 9 1
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 2), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := C 3 2
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 0 1 3), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := N 6 [N 7 [L 0 8 2, L 4 5 1, L 4 4 1, L 3 5 1, L 0 8 2, L 4 5 1, C 4 4, L 3 5 1, L 5 3 2, L 4 5 1, L 4 4 1, L 3 5 1, H 11, L 1 7 1, H 11, L 2 7 1], L 4 5 1, L 2 5 1, N 7 [L 0 8 2, L 4 5 1, L 4 4 1, L 3 5 1, L 0 8 2, L 4 5 1, C 4 4, L 3 5 1, L 5 3 2, L 4 5 1, L 4 4 1, L 3 5 1, R 21 7 0, L 1 7 1, H 9, L 2 7 1], L 2 9 1, N 9 [L 0 10 2, R 26 5 0, L 4 6 2, L 3 7 1, C 0 19, R 16 5 0, L 2 8 1, H 10, R 18 5 0, R 22 5 0, R 20 5 0, L 3 7 1, H 22, R 16 5 0, H 11, H 10], N 16 [H 17, R 17 3 0, R 19 3 1, R 19 3 1, L 13 31 1, H 19, R 17 3 1, H 19, H 17, R 20 3 1, C 2 15, L 17 11 1, R 21 3 0, L 1 19 1, H 18, R 23 3 1], N 9 [L 0 10 2, H 14, L 4 6 2, L 3 7 1, L 0 11 2, C 3 8, L 2 8 1, H 10, H 12, H 14, H 13, L 3 7 1, H 14, C 6 4, H 11, H 10], N 7 [L 0 8 2, L 4 5 1, L 4 4 1, L 3 5 1, L 0 9 2, C 5 4, L 2 6 1, H 8, L 5 3 2, L 4 5 1, L 4 4 1, L 3 5 1, H 12, C 6 2, H 9, H 8], L 4 5 1, L 2 5 1, N 7 [L 0 8 2, L 4 5 1, L 4 4 1, L 3 5 1, H 8, L 3 6 1, L 2 6 1, C 3 6, L 5 3 2, L 4 5 1, L 4 4 1, L 3 5 1, H 8, C 6 2, H 11, L 2 11 1], N 10 [H 11, H 20, L 2 9 1, L 3 9 2, H 13, H 13, H 14, H 13, H 11, H 12, L 2 9 1, H 18, H 13, L 1 13 1, H 12, L 2 13 1], N 9 [L 0 10 2, L 1 18 1, L 4 6 2, L 3 7 1, R 17 5 1, H 21, R 20 7 0, L 3 7 1, L 5 5 3, L 6 19 2, L 2 15 1, L 3 7 1, R 17 5 1, L 1 9 1, H 11, L 2 9 1], N 8 [L 0 10 2, H 17, L 2 7 1, H 9, H 35, H 14, L 2 9 1, H 9, H 13, H 11, L 2 7 1, H 9, H 18, H 14, H 10, H 9], N 9 [L 0 10 2, L 6 9 2, L 4 6 2, L 3 7 1, L 0 10 2, H 17, C 4 6, L 3 7 1, L 5 5 3, C 13 2, L 8 6 1, L 3 7 1, R 25 9 0, L 1 9 1, H 11, L 2 9 1]]
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 0), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := L 4 2 1
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := L 4 1 1
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 2), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := L 3 2 1
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 0 3), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := N 8 [L 0 9 2, N 11 [L 0 13 2, H 12, L 2 10 1, L 8 4 1, L 2 14 1, H 18, H 14, H 18, H 14, H 12, L 2 10 1, L 8 4 1, H 16, L 6 6 1, H 14, L 7 6 1], L 4 5 3, L 3 6 2, N 10 [H 11, H 14, L 2 9 1, C 0 15, H 11, H 14, R 15 7 0, R 0 12 2, H 11, H 14, L 2 9 1, H 12, H 11, R 11 5 1, R 27 7 0, R 0 35 2], N 11 [L 0 13 2, H 12, L 2 10 1, C 8 4, R 0 14 2, H 12, L 2 12 1, H 13, H 14, H 12, L 2 10 1, H 13, R 12 8 0, H 12, R 12 13 1, H 13], N 10 [L 0 12 2, H 11, L 2 9 1, C 11 8, R 0 12 2, H 11, R 15 7 0, R 12 8 0, H 13, H 11, L 2 9 1, C 2 10, R 11 6 0, H 11, R 13 7 0, R 11 10 0], N 12 [H 13, H 17, C 3 12, R 13 11 0, H 13, H 16, R 18 9 0, R 14 10 1, H 13, H 17, C 7 6, R 14 12 0, H 13, R 13 7 1, R 16 9 0, R 13 13 0], N 10 [H 11, H 14, L 2 9 1, L 8 3 1, H 13, H 13, H 12, H 24, H 11, H 14, L 2 9 1, L 8 3 1, H 13, L 6 5 1, H 12, L 7 5 1], N 11 [L 0 13 2, H 12, L 2 10 1, L 8 4 1, H 14, H 12, L 2 12 1, L 1 12 1, H 14, H 12, L 2 10 1, L 8 4 1, H 14, H 12, H 14, H 13], N 10 [L 0 12 2, H 11, L 2 9 1, L 8 3 1, H 12, H 14, R 19 9 1, H 14, H 13, H 11, L 2 9 1, L 8 3 1, H 12, L 6 5 1, L 2 15 2, L 7 5 1], N 12 [H 13, H 17, L 7 6 1, L 8 6 1, H 15, H 15, H 14, L 19 20 1, H 13, H 17, L 7 6 1, L 8 6 1, H 15, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 1, 0), (0, 1, 2), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 0), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 14, L 15 8 1], N 10 [H 11, H 15, C 5 8, R 11 7 0, H 11, H 14, R 15 7 1, R 12 8 1, H 11, H 15, C 7 4, H 12, H 11, R 11 5 1, R 13 7 1, R 11 9 0], L 1 8 1, N 10 [L 0 13 2, H 11, H 15, R 11 8 0, R 0 12 2, H 11, R 15 7 0, R 12 8 0, H 14, H 11, C 7 4, R 12 10 1, R 11 6 0, H 11, R 13 7 0, R 11 10 0], L 2 8 1]
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 0), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := L 1 4 1
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := N 8 [N 9 [C 0 11, H 10, R 12 1 0, C 0 11, L 0 31 2, C 0 19, R 10 1 0, R 11 1 0, H 12, H 10, C 2 8, L 0 11 2, L 0 19 2, L 0 13 2, R 10 1 0, C 0 13], N 9 [H 10, C 11 4, R 12 1 0, C 10 4, L 0 31 2, C 15 4, R 10 1 0, R 11 1 0, H 10, L 11 4 1, C 2 8, L 10 4 1, L 17 4 1, L 11 4 1, R 10 1 0, C 11 4], R 11 1 0, R 12 1 0, L 0 15 3, C 6 4, R 9 1 0, R 10 1 0, N 9 [L 0 11 2, H 10, H 22, H 12, R 0 11 2, H 10, R 14 1 0, H 12, H 12, H 10, L 2 8 2, H 12, H 18, H 10, H 16, C 8 2], N 9 [H 10, L 11 4 1, L 19 4 1, L 10 4 1, H 10, L 1 14 1, R 14 1 0, L 1 10 1, H 10, L 11 4 1, L 2 8 2, L 10 4 1, H 10, L 17 4 1, L 13 4 1, C 8 2], L 9 3 1, L 9 6 1, N 14 [H 15, C 16 12, C 7 8, R 8 7 0, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (6, 2), (2, 7), (8, 2), (2, 7)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (9, 10), (6, 6), (11, 12), (6, 6), (13, 14), (6, 6), (15, 8), (9, 10), (15, 8), (9, 10), (11, 12)], [(0, 0, 0), (0, 4, 0), (0, 4, 2), (0, 4, 7), (0, 4, 9), (0, 4, 15), (0, 6, 0), (0, 6, 2), (0, 6, 7), (0, 6, 9), (0, 6, 15), (0, 8, 0), (0, 8, 2), (0, 8, 7), (0, 8, 9), (0, 8, 15), (1, 1, 0), (1, 5, 0), (1, 5, 1), (1, 5, 4), (1, 5, 5), (1, 5, 11), (1, 5, 12), (1, 5, 13), (1, 5, 14), (1, 7, 0), (1, 7, 1), (1, 7, 4), (1, 7, 5), (1, 7, 11), (1, 7, 12), (1, 7, 13), (1, 7, 14), (2, 0, 3), (2, 0, 7), (2, 1, 4), (2, 3, 2), (2, 4, 1), (2, 4, 3), (2, 4, 8), (2, 4, 10), (2, 6, 3), (2, 6, 8), (2, 6, 10), (2, 8, 3), (2, 8, 8), (2, 8, 10), (3, 0, 4), (3, 3, 1), (3, 3, 5), (3, 3, 12), (3, 3, 14), (3, 5, 4), (3, 5, 11), (3, 5, 13), (3, 7, 4), (3, 7, 11), (3, 7, 13)]⟩, R 6 10 0, R 15 1 0, R 16 1 0, H 15, L 16 8 1, C 11 4, H 16, R 9 6 1, R 10 5 2, R 15 1 0, R 7 9 1], L 1 14 1, R 9 1 0, R 18 1 0]
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := L 2 4 1
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, some (tr4 1 1 3), some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false c_31 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_21, c_22, c_23, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_31]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 0 0 3), some (tr4 0 0 2), none⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_8_3_2
