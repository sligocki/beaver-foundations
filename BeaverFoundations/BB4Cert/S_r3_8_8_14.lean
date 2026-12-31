import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_8_8_14

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 8 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := N 8 [L 0 12 2, C 7 2, L 16 1 1, N 9 [L 0 10 2, H 12, H 11, H 10, R 0 14 1, H 12, H 11, H 10, H 17, H 12, H 11, H 10, R 3 18 0, L 1 9 1, C 8 2, H 10], C 1 9, R 8 4 0, R 12 1 0, N 9 [L 0 17 2, C 1 9, H 11, H 10, R 0 10 1, R 8 3 0, H 11, H 10, H 13, L 1 9 1, C 8 2, H 10, G ⟨5, [0, 1, 2, 3, 5, 11, 13, 22, 23, 27], [0, 1, 2, 3, 5, 6, 7, 12, 13, 21, 22, 23, 26, 27], [(0, 0, 0), (0, 0, 6), (0, 0, 22), (0, 1, 3), (0, 1, 27), (0, 2, 7), (0, 2, 23), (0, 5, 0), (0, 5, 6), (0, 5, 22), (0, 11, 3), (0, 11, 27), (0, 13, 0), (0, 13, 6), (0, 13, 22), (0, 22, 7), (0, 22, 23), (0, 27, 3), (0, 27, 27), (1, 0, 5), (1, 0, 21), (1, 1, 0), (1, 1, 3), (1, 1, 12), (1, 1, 27), (1, 5, 5), (1, 5, 21), (1, 11, 0), (1, 11, 3), (1, 11, 12), (1, 11, 27), (1, 13, 5), (1, 13, 21), (1, 27, 0), (1, 27, 3), (1, 27, 12), (1, 27, 27), (2, 0, 3), (2, 0, 27), (2, 1, 2), (2, 1, 26), (2, 3, 1), (2, 3, 13), (2, 5, 3), (2, 5, 27), (2, 11, 2), (2, 11, 26), (2, 13, 3), (2, 13, 27), (2, 23, 1), (2, 23, 13), (2, 27, 2), (2, 27, 26), (3, 2, 1), (3, 2, 13), (3, 22, 1), (3, 22, 13)]⟩, R 1 9 2, H 11, H 10], L 3 9 3, L 12 2 1, L 2 7 2, N 9 [L 0 10 2, H 12, H 11, H 10, H 13, H 15, C 2 8, H 12, L 3 7 3, H 12, H 11, H 10, C 6 4, C 4 6, H 14, H 12], R 6 12 1, R 4 12 1, C 5 4, N 9 [H 13, H 12, H 19, H 12, R 0 10 1, R 8 3 0, H 11, H 10, C 6 4, C 4 6, L 2 13 2, H 12, H 20, H 18, H 11, H 10]]
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 1), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := L 6 5 1
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := C 9 2
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 0 1), some (tr4 1 0 0), none, none⟩ 2 false c_3 = true := by decide

private def c_4 : BB4Cert := L 13 1 1
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 1 0 0), none, none⟩ 2 false c_4 = true := by decide

private def c_5 : BB4Cert := N 11 [H 14, H 17, L 7 5 2, H 13, R 8 40 1, H 17, H 13, H 12, H 14, H 16, L 2 10 2, H 13, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (0, 4), (2, 3), (2, 3)], [(0, 0, 0), (0, 0, 2), (0, 1, 3), (0, 3, 0), (0, 3, 2), (0, 4, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 4, 4), (2, 0, 3), (2, 0, 4), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 4), (3, 1, 1), (3, 1, 4), (3, 4, 1), (3, 4, 4)]⟩, H 16, C 10 2, H 12]
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 1 0 0), none, none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := L 5 15 2
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := R 10 4 0
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 1 0 0), none, none⟩ 2 false c_7 = true := by decide

private def c_8 : BB4Cert := R 14 1 0
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 0 0), none, none⟩ 2 false c_8 = true := by decide

private def c_9 : BB4Cert := N 11 [L 5 9 1, H 16, H 13, H 12, R 0 12 2, R 10 3 0, H 13, H 12, H 15, H 16, C 10 2, H 12, H 17, L 5 13 2, H 13, H 12]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 0), none, none⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := L 6 5 1
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_10 = true := by decide

private def c_11 : BB4Cert := L 4 7 2
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 0), none, none⟩ 2 false c_11 = true := by decide

private def c_12 : BB4Cert := L 13 1 1
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), none, none⟩ 2 false c_12 = true := by decide

private def c_13 : BB4Cert := N 11 [H 14, H 17, L 7 5 2, H 13, H 17, H 24, H 20, H 14, H 14, H 16, L 2 10 2, H 13, H 16, H 18, L 5 7 1, H 14]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 0), none, none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := C 5 7
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_14 = true := by decide

private def c_15 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), none, none⟩ 2 false c_15 = true := by decide

private def c_16 : BB4Cert := L 5 12 1
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none⟩ 2 false c_16 = true := by decide

private def c_17 : BB4Cert := N 11 [H 16, H 14, C 5 7, H 15, H 24, R 10 3 0, H 13, H 12, H 16, H 18, L 5 7 1, H 15, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 5)], [(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (8, 9), (4, 10), (4, 4), (4, 10), (4, 4), (11, 12), (4, 13), (4, 4), (8, 9)], [(0, 0, 0), (0, 0, 6), (0, 0, 8), (0, 1, 3), (0, 1, 12), (0, 4, 7), (0, 4, 9), (0, 5, 0), (0, 5, 6), (0, 5, 8), (0, 6, 3), (0, 6, 12), (0, 8, 7), (0, 8, 9), (1, 1, 0), (1, 1, 3), (1, 1, 5), (1, 1, 13), (1, 6, 0), (1, 6, 3), (1, 6, 5), (1, 6, 13), (2, 0, 3), (2, 0, 5), (2, 0, 13), (2, 3, 1), (2, 3, 2), (2, 3, 10), (2, 3, 11), (2, 5, 3), (2, 5, 5), (2, 5, 13), (2, 7, 1), (2, 7, 2), (2, 7, 10), (2, 7, 11), (3, 4, 1), (3, 4, 10), (3, 8, 1), (3, 8, 10)]⟩, H 18, H 13, H 12]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 0), none, none⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := N 10 [c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17]
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_18 = true := by
  unfold c_18
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_nil)))))))))))))))))

private def c_19 : BB4Cert := N 7 [L 0 8 2, N 9 [L 0 10 2, L 8 2 1, L 9 1 1, H 10, H 11, H 17, R 18 1 0, L 7 3 1, L 3 7 3, L 8 2 1, L 9 1 1, H 10, L 6 4 1, L 5 8 1, H 12, H 13], N 8 [L 0 9 2, L 8 2 1, L 8 1 1, H 9, L 0 9 2, R 12 4 0, R 14 1 0, H 9, L 6 6 1, L 8 2 1, L 8 1 1, H 9, H 13, L 1 8 1, H 24, H 9], N 8 [L 0 9 2, H 10, H 9, L 8 1 1, L 0 9 2, H 10, H 9, C 12 1, H 11, H 10, H 9, L 8 1 1, L 7 12 2, L 1 8 1, H 9, R 15 1 0], N 10 [C 0 13, C 9 2, H 13, R 0 12 1, R 0 11 1, R 9 4 0, R 10 1 0, H 11, C 6 5, C 4 7, H 13, H 13, R 3 13 0, C 3 12, R 10 1 0, H 11], N 9 [L 0 10 2, L 8 2 1, L 9 1 1, H 10, H 11, H 13, C 2 8, H 13, L 3 7 3, L 8 2 1, L 9 1 1, H 10, C 6 4, C 4 6, H 12, H 13], N 8 [L 0 9 2, L 8 2 1, L 8 1 1, H 9, H 10, R 8 4 0, R 12 1 0, H 11, C 3 6, L 8 2 1, L 8 1 1, H 9, H 16, C 4 12, H 11, H 11], N 8 [L 0 9 2, H 10, H 9, L 8 1 1, C 0 11, H 10, H 12, C 10 1, C 3 6, H 10, H 9, L 8 1 1, R 3 14 0, H 10, H 12, R 10 1 0], N 10 [L 6 5 1, C 9 2, H 13, H 13, H 12, R 10 4 0, R 14 1 0, H 15, L 6 5 1, L 4 7 2, H 13, H 13, C 6 7, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (0, 4), (2, 3), (5, 6), (0, 4), (2, 3)], [(0, 0, 0), (0, 0, 2), (0, 0, 5), (0, 1, 3), (0, 1, 6), (0, 4, 3), (0, 4, 6), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 5), (1, 4, 6), (2, 0, 3), (2, 0, 6), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (2, 5, 6), (3, 0, 4), (3, 3, 4), (3, 5, 4)]⟩, H 15, H 15], N 9 [L 0 10 2, L 8 2 1, L 9 1 1, H 10, H 11, H 13, L 2 8 2, L 7 3 1, L 3 7 3, L 8 2 1, L 9 1 1, H 10, L 6 4 1, L 4 6 2, H 12, H 14], N 8 [L 0 9 2, L 8 2 1, L 8 1 1, H 9, H 10, R 10 4 0, R 16 1 0, C 7 2, L 3 6 3, L 8 2 1, L 8 1 1, H 9, L 6 3 1, H 19, H 11, L 2 8 2], N 8 [L 0 9 2, H 10, H 9, L 8 1 1, L 0 11 2, H 10, H 12, C 7 2, L 3 6 3, H 10, H 9, L 8 1 1, L 6 3 1, H 10, H 12, L 7 3 1], N 10 [R 3 15 0, C 9 2, C 5 6, R 3 14 0, R 0 11 1, R 9 4 0, R 10 1 0, H 11, R 6 5 1, R 4 7 1, R 3 11 0, R 3 16 0, R 3 13 0, R 3 12 0, R 10 1 0, H 11], L 1 7 1, N 8 [H 10, C 8 2, H 15, C 7 2, H 10, R 8 4 0, R 12 1 0, H 11, H 10, H 12, L 2 7 2, H 12, R 6 12 1, R 4 12 1, C 5 4, H 11], N 8 [L 0 11 2, H 10, H 12, C 7 2, R 0 11 1, H 10, H 12, R 10 1 0, H 13, H 14, L 2 7 2, R 10 3 0, R 6 12 1, H 10, C 5 4, R 10 1 0]]
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := R 0 8 1
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 0), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_20 = true := by decide

private def c_21 : BB4Cert := N 8 [R 16 15 0, C 7 2, C 5 8, N 9 [C 0 20, C 1 9, H 13, H 10, R 0 10 1, H 12, H 11, H 10, C 6 8, H 27, H 13, H 10, R 4 10 0, R 1 9 2, C 8 2, H 10], R 0 9 1, R 7 4 0, R 8 1 0, N 9 [R 4 10 0, R 1 9 2, C 8 2, H 11, R 0 10 1, H 12, R 8 2 0, R 9 1 0, R 7 4 0, R 4 12 0, H 11, H 11, R 4 10 0, R 1 9 2, R 8 2 0, R 9 1 0], R 6 3 0, R 4 5 0, R 2 7 1, N 9 [R 14 13 0, L 1 9 2, H 13, H 10, H 13, R 7 3 0, R 7 5 0, H 11, R 3 7 0, H 27, H 13, H 10, R 6 8 0, R 7 3 0, R 5 5 1, H 11], R 4 9 0, R 4 8 0, R 8 1 0, N 9 [H 13, R 7 3 0, R 5 5 1, H 10, R 0 10 1, H 12, R 8 2 0, R 9 1 0, R 6 4 0, R 4 6 0, R 4 8 0, H 10, R 4 10 0, R 4 9 0, R 8 2 0, R 9 1 0]]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 1), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_21 = true := by decide

private def c_22 : BB4Cert := N 10 [R 2 15 1, C 9 2, C 5 6, N 11 [H 14, H 20, C 14 5, H 14, R 0 12 1, H 20, H 13, H 12, C 6 6, C 4 8, C 2 12, H 14, R 2 14 1, R 2 13 1, C 10 2, H 12], R 0 11 1, R 9 4 0, R 10 1 0, N 11 [R 2 14 1, R 2 13 1, C 10 2, H 13, R 0 12 1, H 14, R 10 2 0, R 11 1 0, R 8 4 0, R 2 18 1, H 13, H 13, R 2 14 1, R 1 11 2, R 10 2 0, R 11 1 0], R 6 5 0, R 4 7 0, R 2 11 1, N 11 [H 14, H 20, L 14 5 2, H 14, H 14, R 9 3 0, R 7 5 1, H 13, R 2 11 1, R 2 13 1, R 2 17 1, H 14, H 14, R 9 3 0, R 5 7 1, H 13], R 2 13 1, R 2 12 1, R 10 1 0, N 11 [R 10 3 0, R 9 3 0, R 5 7 1, H 12, R 0 12 1, H 14, R 10 2 0, R 11 1 0, R 6 6 0, R 4 8 0, R 2 12 1, H 12, R 2 14 1, R 2 13 1, R 10 2 0, R 11 1 0]]
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_22 = true := by decide

private def c_23 : BB4Cert := N 7 [L 0 13 2, C 1 7, N 8 [H 10, C 8 2, C 16 1, H 11, R 0 9 1, R 8 4 0, R 8 1 0, H 9, C 6 9, L 13 2 1, C 2 7, H 11, R 8 9 0, L 1 13 1, R 8 1 0, H 9], N 8 [C 0 11, H 10, H 12, C 10 1, R 0 9 1, H 10, H 9, R 8 1 0, H 14, H 15, C 2 7, L 10 1 1, H 17, L 1 13 1, H 9, R 8 1 0], R 0 8 1, N 9 [H 32, L 1 9 2, L 19 1 1, H 10, H 11, R 8 4 1, R 13 1 0, R 7 3 0, R 3 7 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, H 10, H 11, R 10 6 0, R 5 5 1, R 7 3 0], N 8 [R 0 9 1, C 10 2, C 18 1, H 9, R 0 9 1, R 8 4 0, R 8 1 0, H 9, R 6 6 0, C 2 13, R 2 15 2, H 9, R 8 9 0, R 1 8 2, R 8 1 0, H 9], N 8 [R 0 9 1, H 10, H 9, C 12 1, R 0 9 1, H 10, H 9, R 8 1 0, H 11, H 10, H 9, L 15 1 1, R 7 7 0, R 1 8 2, H 9, R 8 1 0], N 10 [H 12, C 9 2, C 5 6, C 6 6, R 0 11 1, R 9 4 0, R 10 1 0, H 11, R 6 5 0, R 4 7 0, R 3 11 0, R 3 11 0, R 3 13 0, R 3 12 0, R 10 1 0, H 11], L 1 7 1, N 8 [H 10, C 8 2, L 16 1 1, H 11, H 10, R 8 4 0, R 12 1 0, C 7 2, L 3 9 3, L 13 2 1, L 2 7 2, H 11, H 10, R 4 12 0, C 5 4, L 2 13 2], N 8 [L 0 11 2, H 10, H 12, L 10 1 1, R 0 11 1, H 10, H 12, C 7 2, L 3 9 3, H 15, L 2 7 2, L 10 1 1, R 6 11 0, H 10, C 5 4, L 10 3 1], N 14 [R 8 7 1, R 1 14 2, H 15, R 7 9 0, R 0 15 1, H 16, H 15, R 14 1 0, H 17, R 10 9 1, H 15, R 6 11 0, R 8 7 1, R 1 14 2, H 15, R 14 1 0], R 1 7 2, N 8 [H 10, C 8 2, C 5 8, C 7 2, R 0 9 1, R 8 4 0, R 8 1 0, H 9, R 6 3 0, R 4 5 0, R 2 7 1, R 5 5 1, R 5 9 1, R 5 8 1, R 8 1 0, H 9], N 8 [R 0 11 1, H 10, H 12, C 7 2, R 0 9 1, H 10, H 9, R 8 1 0, R 6 3 0, R 4 5 0, R 2 7 1, R 7 3 0, R 7 7 0, R 7 6 0, H 9, R 8 1 0]]
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 0 1 3), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := L 3 5 3
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_24 = true := by decide

private def c_25 : BB4Cert := N 11 [L 0 12 2, L 10 2 1, L 11 1 1, N 12 [L 0 13 2, L 10 3 1, L 11 2 1, L 12 1 1, L 3 10 3, L 10 3 1, C 11 2, H 14, H 16, L 10 3 1, L 11 2 1, L 12 1 1, L 4 13 2, L 1 12 1, H 14, H 14], L 9 3 1, L 7 5 2, L 2 10 2, N 12 [L 0 13 2, L 10 3 1, H 14, H 13, C 9 4, C 7 6, L 2 11 2, H 16, L 3 10 3, L 10 3 1, C 11 2, H 13, L 6 7 1, L 4 9 2, L 8 5 1, H 16], L 3 9 3, L 10 2 1, L 11 1 1, N 12 [L 0 13 2, L 10 3 1, L 11 2 1, L 12 1 1, L 9 4 1, L 7 6 2, L 2 11 2, H 13, L 3 10 3, L 10 3 1, L 11 2 1, L 12 1 1, L 6 7 1, L 4 9 2, L 8 5 1, H 13], L 6 6 1, L 4 8 2, L 8 4 1, N 12 [L 9 4 1, H 24, L 5 13 1, H 14, L 1 13 1, L 1 15 1, L 4 14 2, H 16, L 9 4 1, L 7 6 2, L 2 11 2, H 14, L 4 10 2, L 4 12 2, L 5 8 1, H 16]]
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 1), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_25 = true := by decide

private def c_26 : BB4Cert := L 2 5 2
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_26 = true := by decide

private def c_27 : BB4Cert := N 7 [L 0 8 2, N 9 [L 0 10 2, L 8 2 1, L 9 1 1, H 10, H 11, H 15, C 12 8, L 7 3 1, L 3 7 3, L 8 2 1, L 9 1 1, H 10, L 6 4 1, C 10 6, H 12, H 13], N 8 [L 0 9 2, L 8 2 1, L 8 1 1, H 9, C 3 6, H 14, C 2 8, H 9, L 6 6 1, L 8 2 1, L 8 1 1, H 9, H 22, L 1 8 1, L 5 5 1, H 9], N 8 [L 0 9 2, H 10, H 9, L 8 1 1, C 3 6, H 10, H 9, C 14 1, H 11, H 10, H 9, L 8 1 1, L 6 15 2, L 1 8 1, H 9, R 22 1 0], N 9 [L 0 10 2, H 11, H 10, L 9 1 1, C 8 2, C 8 4, C 2 8, C 0 14, L 3 7 3, H 11, H 10, L 9 1 1, C 6 4, C 4 6, L 8 3 1, R 0 14 1], N 11 [L 0 12 2, H 13, H 12, L 11 1 1, C 10 2, C 8 4, C 2 10, H 14, L 3 9 3, H 13, H 12, L 11 1 1, C 6 6, C 4 8, L 9 3 1, H 14], C 2 6, N 10 [C 0 11, H 12, H 11, C 10 1, C 0 11, H 12, H 11, C 10 1, H 13, H 12, H 11, L 10 1 1, C 7 11, C 1 10, H 11, R 10 1 0], L 3 5 3, N 9 [L 0 10 2, L 8 2 1, L 9 1 1, H 10, H 11, H 13, L 2 8 2, L 7 3 1, L 3 7 3, L 8 2 1, L 9 1 1, H 10, L 6 4 1, L 4 6 2, H 12, H 14], N 8 [L 0 9 2, L 8 2 1, L 8 1 1, H 9, H 10, H 12, L 2 7 2, C 7 2, L 3 6 3, L 8 2 1, L 8 1 1, H 9, L 6 3 1, L 4 5 2, H 11, L 2 8 2], N 8 [L 0 9 2, H 10, H 9, L 8 1 1, C 8 2, C 8 4, L 2 7 2, C 7 2, L 3 6 3, H 10, H 9, L 8 1 1, L 6 3 1, L 4 5 2, L 8 3 2, L 7 3 1], C 6 2, C 4 4, N 10 [L 0 11 2, H 12, H 11, L 10 1 1, C 9 2, C 8 4, L 2 9 2, C 7 4, L 3 8 3, H 12, H 11, L 10 1 1, L 6 5 1, L 4 7 2, L 8 3 1, L 5 7 1], N 10 [C 8 4, H 12, C 5 6, C 9 2, R 0 11 1, H 12, H 11, R 10 1 0, R 6 5 1, R 4 7 1, R 7 7 0, R 8 3 0, R 7 9 0, R 7 8 0, H 11, R 10 1 0]]
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := R 6 6 0
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_28 = true := by decide

private def c_29 : BB4Cert := N 8 [R 4 9 0, C 7 2, C 5 4, N 9 [C 4 10, H 18, C 12 5, H 12, R 0 10 1, H 18, H 11, H 10, C 6 4, C 4 6, C 4 8, H 12, R 4 10 0, R 4 9 0, C 8 2, H 10], R 0 9 1, R 7 4 0, R 8 1 0, N 9 [R 4 10 0, R 4 9 0, C 8 2, H 11, R 0 10 1, H 12, R 8 2 0, R 9 1 0, R 7 4 0, R 4 12 0, H 11, H 11, R 4 10 0, R 1 9 2, R 8 2 0, R 9 1 0], R 6 3 0, R 4 5 0, R 4 7 0, N 9 [R 4 13 1, H 18, L 12 5 2, H 12, R 1 10 2, R 7 3 0, R 7 5 0, H 11, R 4 7 0, R 4 9 0, R 4 11 1, H 12, R 4 10 0, R 7 3 0, R 5 5 1, H 11], R 4 9 0, R 4 8 0, R 8 1 0, N 9 [R 4 10 0, R 7 3 0, R 5 5 1, H 10, R 0 10 1, H 12, R 8 2 0, R 9 1 0, R 6 4 0, R 4 6 0, R 4 8 0, H 10, R 4 10 0, R 4 9 0, R 8 2 0, R 9 1 0]]
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_29 = true := by decide

private def c_30 : BB4Cert := C 5 2
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false c_30 = true := by decide

private def c_31 : BB4Cert := N 7 [N 9 [C 8 2, H 11, H 18, C 0 14, R 0 10 1, H 11, H 10, R 9 1 0, C 6 4, C 4 6, L 2 13 2, L 0 14 2, R 8 9 0, H 17, H 10, R 9 1 0], N 9 [H 11, C 8 2, C 8 9, H 16, R 0 10 1, R 8 4 0, R 9 1 0, H 10, C 6 4, C 4 6, L 2 13 2, H 16, H 18, R 8 8 0, R 9 1 0, H 10], N 14 [H 16, C 13 2, C 8 7, C 10 5, C 5 21, R 13 4 0, R 14 1 0, H 15, C 6 9, C 4 11, L 8 7 1, L 10 5 1, L 5 15 2, L 5 11 1, R 14 1 0, H 15], N 10 [C 0 11, H 12, H 11, C 10 1, C 0 11, H 12, H 11, C 10 1, H 13, H 12, H 11, L 10 1 1, L 8 7 1, C 1 10, H 11, R 10 1 0], R 0 8 1, N 9 [H 11, C 9 2, L 9 9 1, H 16, H 11, R 8 4 1, R 13 1 0, R 7 3 0, R 6 8 0, R 4 12 0, R 2 25 1, R 4 7 0, H 11, R 10 6 0, R 5 5 1, R 7 3 0], N 8 [H 19, C 15 2, C 9 9, H 9, R 0 9 1, R 8 4 0, R 8 1 0, H 9, R 6 6 0, R 2 11 1, R 2 11 1, H 9, R 8 9 0, R 1 8 2, R 8 1 0, H 9], N 8 [R 0 16 1, H 16, H 9, C 14 1, R 0 9 1, H 10, H 9, R 8 1 0, H 11, H 17, H 9, L 22 1 1, R 7 7 0, R 1 8 2, H 9, R 8 1 0], C 6 2, C 4 4, L 2 9 2, N 10 [L 0 11 2, H 12, H 11, L 10 1 1, C 8 4, C 8 6, L 2 9 2, C 9 2, L 3 8 3, H 12, H 11, L 10 1 1, L 6 5 2, L 4 7 2, L 8 5 1, L 8 3 1], N 14 [C 13 2, H 16, R 5 10 1, R 7 8 0, R 0 15 1, H 16, H 15, R 14 1 0, R 6 9 0, R 4 11 0, R 10 5 1, R 12 3 0, R 8 7 1, R 9 6 2, H 15, R 14 1 0], N 13 [H 15, C 12 2, R 5 9 1, R 7 7 1, R 0 14 1, R 12 4 0, R 13 1 0, H 14, R 6 8 0, R 4 10 0, R 9 5 1, R 11 3 0, R 8 7 2, R 8 6 2, R 13 1 0, H 14], N 8 [H 10, C 8 2, C 5 4, C 7 2, R 0 9 1, R 8 4 0, R 8 1 0, H 9, R 6 3 0, R 4 5 0, R 5 7 1, R 5 5 1, R 5 9 1, R 5 8 1, R 8 1 0, H 9], N 8 [C 8 2, H 10, C 5 4, C 7 2, R 0 9 1, H 10, H 9, R 8 1 0, R 6 3 0, R 4 5 0, R 7 5 1, R 7 3 0, R 7 7 0, R 7 6 0, H 9, R 8 1 0]]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 3 false c_31 = true := by decide

def cert : BB4Cert := N 6 [c_0, c_1, c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_31]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (0 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_8_8_14
