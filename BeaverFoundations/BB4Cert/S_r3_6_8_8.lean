import BeaverFoundations.BB4Verifier

set_option maxRecDepth 100000

namespace BeaverFoundations.BB4Cert.S_r3_6_8_8

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 2 4 1
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 0 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := L 4 4 2
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 0 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := N 6 [L 0 7 2, L 4 4 2, L 3 4 1, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, L 7 1 1, L 0 8 2, L 4 5 2, L 3 5 1, H 10, L 4 4 2, L 4 5 2, L 3 5 1, L 7 1 1, H 16, L 1 7 1, L 2 7 1, H 10], C 0 13, C 4 4, C 3 4, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, L 7 1 1, C 2 6, C 21 5, H 9, H 8, C 4 4, L 4 5 2, L 3 5 1, L 7 1 1, H 10, C 1 13, H 9, H 8], L 4 3 2, L 4 4 2, L 3 4 1, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, L 7 1 1, L 2 6 1, L 3 6 1, C 6 2, H 8, L 4 4 2, L 4 5 2, L 3 5 1, L 7 1 1, L 6 3 1, L 5 3 1, H 9, H 8], C 15 2, L 1 6 1, L 2 6 1, N 7 [L 2 6 1, L 3 6 1, C 6 2, H 8, L 2 8 1, L 2 8 1, H 9, H 8, L 2 6 1, L 3 6 1, H 9, H 8, H 10, H 17, H 9, H 8]]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 0 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := N 6 [L 0 7 2, L 4 4 2, L 3 4 1, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, L 7 1 1, L 0 8 2, L 4 5 2, L 3 5 1, C 14 1, L 4 4 2, L 4 5 2, L 3 5 1, L 7 1 1, H 11, L 1 7 1, L 2 7 1, R 25 1 0], C 0 13, C 4 4, C 3 4, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, L 7 1 1, C 2 6, C 16 5, H 8, C 10 1, C 4 4, L 4 5 2, L 3 5 1, L 7 1 1, H 9, C 1 13, H 8, R 10 1 0], L 4 3 2, L 4 4 2, L 3 4 1, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, L 7 1 1, L 2 6 1, L 4 7 2, H 8, C 6 2, L 4 4 2, L 4 5 2, L 3 5 1, L 7 1 1, H 9, L 5 3 1, H 8, L 6 3 1], N 16 [L 39 12 1, L 17 8 2, L 18 8 1, R 6 11 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 18, R 10 10 0, R 12 8 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, R 4 15 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 23, C 15 2, R 8 9 1, R 15 5 1, R 12 8 0], L 1 6 1, L 2 6 1, N 7 [L 2 6 1, L 4 7 2, H 8, C 6 2, L 2 8 1, R 16 5 0, H 8, R 10 1 0, L 2 6 1, L 4 7 2, H 8, R 10 3 0, H 9, H 16, H 8, R 10 1 0]]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 0 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := L 2 6 1
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_4 = true := by decide

private def c_5 : BB4Cert := R 7 3 0
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_5 = true := by decide

private def c_6 : BB4Cert := N 6 [L 0 11 2, L 1 6 1, L 2 6 1, N 7 [L 2 6 1, R 17 3 0, H 28, H 8, R 8 3 0, R 14 3 0, R 13 3 1, H 9, L 2 6 1, L 4 8 3, L 3 7 2, H 8, R 8 3 0, L 1 11 1, L 2 11 1, H 9], R 0 12 2, R 7 3 0, R 8 3 1, N 7 [L 2 10 2, R 9 3 0, R 8 3 1, H 8, R 0 8 2, R 9 3 0, R 8 3 1, H 8, R 8 3 0, H 12, H 12, H 8, R 6 8 0, R 1 7 3, R 2 7 2, H 8], R 10 3 0, L 1 6 1, L 2 6 1, N 7 [L 2 6 1, C 3 6, H 19, H 8, L 2 8 1, R 11 3 0, C 6 2, H 8, L 2 6 1, L 4 8 3, L 3 7 2, H 8, H 10, R 11 3 0, H 9, H 8], C 6 2, R 7 3 0, R 6 5 0, N 7 [L 2 8 2, R 8 3 0, H 9, H 9, L 10 10 1, R 9 3 0, R 8 3 1, H 8, L 2 8 2, H 10, C 6 2, H 9, R 6 8 0, R 12 3 0, H 13, H 8]]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := N 10 [L 0 11 2, H 14, H 14, H 11, L 2 9 1, L 0 13 2, H 17, L 0 12 2, L 4 7 3, L 4 8 3, L 3 8 2, H 11, C 9 2, C 5 6, R 11 5 0, L 2 10 1]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 0)⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := L 1 6 1
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 1)⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := L 2 6 1
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 7 [L 2 6 1, L 1 13 1, H 8, L 9 1 1, R 0 11 2, R 12 4 0, R 12 4 0, R 10 1 0, L 2 6 1, L 4 8 3, H 8, L 9 1 1, H 14, H 10, H 10, R 13 1 0]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 3)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := R 0 12 2
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 0)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := R 0 9 2
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 0 0), some (tr4 0 1 1)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (2, 3), (4, 5)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (0, 1), (7, 8), (0, 1), (9, 10), (0, 1), (11, 12), (0, 1), (11, 12)], [(0, 0, 0), (0, 0, 3), (0, 0, 7), (0, 0, 8), (0, 0, 10), (0, 0, 11), (0, 0, 12), (0, 2, 2), (0, 2, 3), (0, 2, 7), (0, 2, 8), (0, 2, 9), (0, 2, 11), (0, 2, 12), (0, 6, 2), (0, 6, 3), (0, 6, 7), (0, 6, 8), (0, 6, 9), (0, 6, 11), (0, 6, 12), (1, 1, 0), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 1, 9), (1, 1, 10), (1, 1, 11), (1, 1, 12), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 4, 8), (1, 4, 9), (1, 4, 10), (1, 4, 11), (1, 4, 12), (1, 5, 0), (1, 5, 1), (1, 5, 6), (1, 5, 8), (1, 5, 10), (1, 5, 12), (2, 0, 5), (2, 0, 9), (2, 0, 11), (2, 1, 5), (2, 1, 9), (2, 1, 11), (2, 4, 5), (2, 4, 9), (2, 4, 11), (2, 5, 5), (2, 5, 9), (2, 5, 11), (3, 2, 0), (3, 2, 3), (3, 2, 5), (3, 2, 6), (3, 2, 7), (3, 2, 8), (3, 2, 9), (3, 2, 10), (3, 2, 11), (3, 2, 12), (3, 6, 0), (3, 6, 1), (3, 6, 3), (3, 6, 5), (3, 6, 6), (3, 6, 7), (3, 6, 8), (3, 6, 9), (3, 6, 10), (3, 6, 11), (3, 6, 12)]⟩
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 0 1), some (tr4 0 1 1)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (2, 3), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (6, 7)], [(0, 0, 0), (0, 0, 3), (0, 0, 5), (0, 0, 6), (0, 0, 7), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 2, 6), (0, 2, 7), (0, 6, 2), (0, 6, 3), (0, 6, 4), (0, 6, 6), (0, 6, 7), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 5, 1), (1, 5, 3), (1, 5, 5), (1, 5, 7), (2, 0, 4), (2, 0, 6), (2, 1, 0), (2, 1, 4), (2, 1, 6), (2, 4, 0), (2, 4, 4), (2, 4, 6), (2, 5, 0), (2, 5, 4), (2, 5, 6), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 2, 4), (3, 2, 5), (3, 2, 6), (3, 2, 7), (3, 6, 0), (3, 6, 1), (3, 6, 2), (3, 6, 3), (3, 6, 4), (3, 6, 5), (3, 6, 6), (3, 6, 7)]⟩
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 0 2), some (tr4 0 1 1)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := C 10 6
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 0 3), some (tr4 0 1 1)⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := R 0 9 2
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 1 0), some (tr4 0 1 1)⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := R 7 4 0
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1), some (tr4 0 1 1)⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := R 7 4 0
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 1 2), some (tr4 0 1 1)⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := R 8 1 0
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 1 3), some (tr4 0 1 1)⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := R 7 3 0
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 0 0), some (tr4 0 1 1)⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := R 29 12 0
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 0 1), some (tr4 0 1 1)⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := R 29 12 0
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 0 2), some (tr4 0 1 1)⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := C 14 8
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 0 1 1)⟩ 3 false c_23 = true := by decide

private def c_24 : BB4Cert := H 12
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 1 0), some (tr4 0 1 1)⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := R 1 8 3
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1), some (tr4 0 1 1)⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := R 2 8 2
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 1 2), some (tr4 0 1 1)⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := R 8 1 0
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 1 3), some (tr4 0 1 1)⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := N 8 [c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22, c_23, c_24, c_25, c_26, c_27]
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 1)⟩ 3 false c_28 = true := by
  unfold c_28
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_nil)))))))))))))))))

private def c_29 : BB4Cert := N 7 [L 2 10 2, H 11, H 11, H 8, R 0 8 2, H 11, H 11, H 8, H 10, H 15, H 15, H 8, C 10 2, R 1 7 3, R 2 7 2, H 8]
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 2)⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := R 0 9 2
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 0 0), some (tr4 0 1 3)⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (8, 9), (10, 11), (12, 3), (13, 3), (6, 3), (7, 3), (8, 9), (10, 11)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (7, 8)], [(0, 0, 0), (0, 0, 3), (0, 0, 7), (0, 0, 8), (0, 2, 2), (0, 2, 3), (0, 2, 7), (0, 2, 8), (0, 6, 2), (0, 6, 3), (0, 6, 7), (0, 6, 8), (0, 7, 2), (0, 7, 3), (0, 7, 7), (0, 7, 8), (0, 12, 2), (0, 12, 3), (0, 12, 7), (0, 12, 8), (0, 13, 2), (0, 13, 3), (0, 13, 7), (0, 13, 8), (1, 1, 0), (1, 1, 6), (1, 1, 10), (1, 4, 0), (1, 5, 0), (1, 5, 1), (1, 5, 6), (1, 5, 10), (1, 8, 0), (1, 9, 0), (1, 9, 1), (1, 9, 6), (1, 9, 10), (1, 10, 0), (1, 11, 0), (1, 11, 1), (1, 11, 6), (1, 11, 10), (2, 0, 5), (2, 0, 9), (2, 1, 5), (2, 1, 9), (2, 4, 5), (2, 4, 9), (2, 5, 5), (2, 5, 9), (2, 8, 5), (2, 8, 9), (2, 9, 5), (2, 9, 9), (2, 10, 5), (2, 10, 9), (2, 11, 5), (2, 11, 9), (3, 2, 3), (3, 2, 8), (3, 4, 1), (3, 4, 6), (3, 4, 10), (3, 6, 0), (3, 6, 3), (3, 6, 8), (3, 7, 0), (3, 7, 3), (3, 7, 8), (3, 8, 1), (3, 8, 6), (3, 8, 10), (3, 10, 1), (3, 10, 6), (3, 10, 10), (3, 12, 0), (3, 12, 3), (3, 12, 8), (3, 13, 0), (3, 13, 3), (3, 13, 8)]⟩
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 0 1), some (tr4 0 1 3)⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (8, 9), (10, 11), (12, 3), (13, 3), (6, 3), (7, 3), (8, 9), (10, 11)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (7, 8)], [(0, 0, 0), (0, 0, 3), (0, 0, 7), (0, 0, 8), (0, 2, 2), (0, 2, 3), (0, 2, 7), (0, 2, 8), (0, 6, 2), (0, 6, 3), (0, 6, 7), (0, 6, 8), (0, 7, 2), (0, 7, 3), (0, 7, 7), (0, 7, 8), (0, 12, 2), (0, 12, 3), (0, 12, 7), (0, 12, 8), (0, 13, 2), (0, 13, 3), (0, 13, 7), (0, 13, 8), (1, 1, 0), (1, 1, 6), (1, 1, 10), (1, 5, 1), (1, 5, 6), (1, 5, 10), (1, 9, 1), (1, 9, 6), (1, 9, 10), (1, 11, 1), (1, 11, 6), (1, 11, 10), (2, 0, 5), (2, 0, 9), (2, 1, 5), (2, 1, 9), (2, 4, 0), (2, 4, 5), (2, 4, 9), (2, 5, 0), (2, 5, 5), (2, 5, 9), (2, 8, 0), (2, 8, 5), (2, 8, 9), (2, 9, 0), (2, 9, 5), (2, 9, 9), (2, 10, 0), (2, 10, 5), (2, 10, 9), (2, 11, 0), (2, 11, 5), (2, 11, 9), (3, 2, 3), (3, 2, 8), (3, 4, 1), (3, 4, 6), (3, 4, 10), (3, 6, 0), (3, 6, 3), (3, 6, 8), (3, 7, 0), (3, 7, 3), (3, 7, 8), (3, 8, 1), (3, 8, 6), (3, 8, 10), (3, 10, 1), (3, 10, 6), (3, 10, 10), (3, 12, 0), (3, 12, 3), (3, 12, 8), (3, 13, 0), (3, 13, 3), (3, 13, 8)]⟩
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 0 2), some (tr4 0 1 3)⟩ 3 false c_32 = true := by decide

private def c_33 : BB4Cert := C 13 1
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 0 3), some (tr4 0 1 3)⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := R 0 9 2
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 1 0), some (tr4 0 1 3)⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := R 8 4 0
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1), some (tr4 0 1 3)⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := R 8 4 0
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 1 2), some (tr4 0 1 3)⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := R 8 1 0
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 0 1 3), some (tr4 0 1 3)⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := R 8 3 1
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 0 0), some (tr4 0 1 3)⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := R 7 5 1
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 0 1), some (tr4 0 1 3)⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := R 7 5 1
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 0 2), some (tr4 0 1 3)⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := L 17 1 1
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 0 1 3)⟩ 3 false c_41 = true := by decide

private def c_42 : BB4Cert := H 12
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 1 0), some (tr4 0 1 3)⟩ 3 false c_42 = true := by decide

private def c_43 : BB4Cert := R 1 8 3
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1), some (tr4 0 1 3)⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := R 2 8 2
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 1 2), some (tr4 0 1 3)⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := R 8 1 0
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 1 3), some (tr4 0 1 3)⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := N 8 [c_30, c_31, c_32, c_33, c_34, c_35, c_36, c_37, c_38, c_39, c_40, c_41, c_42, c_43, c_44, c_45]
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 3)⟩ 3 false c_46 = true := by
  unfold c_46
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_31 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_nil)))))))))))))))))

private def c_47 : BB4Cert := N 12 [H 16, H 15, H 15, H 16, R 0 13 2, R 10 4 0, R 10 4 0, R 12 1 0, R 10 3 0, H 15, H 15, H 16, H 16, H 17, H 17, R 12 1 0]
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_47 = true := by decide

private def c_48 : BB4Cert := L 1 6 1
private theorem ok_48 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 1)⟩ 3 false c_48 = true := by decide

private def c_49 : BB4Cert := L 2 6 1
private theorem ok_49 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 2)⟩ 3 false c_49 = true := by decide

private def c_50 : BB4Cert := N 7 [L 2 6 1, L 1 13 1, H 8, L 9 1 1, L 2 8 1, R 11 4 0, H 8, C 6 2, L 2 6 1, L 4 8 3, H 8, L 9 1 1, H 9, H 17, H 8, L 9 3 1]
private theorem ok_50 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 3)⟩ 3 false c_50 = true := by decide

private def c_51 : BB4Cert := N 8 [L 0 13 2, L 1 8 1, L 2 8 2, H 9, R 2 16 2, H 10, H 13, R 6 8 0, R 4 12 0, L 1 8 1, L 2 8 2, H 9, C 7 2, H 10, R 8 5 0, R 6 8 0]
private theorem ok_51 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 0)⟩ 3 false c_51 = true := by decide

private def c_52 : BB4Cert := N 8 [H 12, G ⟨3, [0, 1, 2, 5], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 3), (0, 2, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 3), (1, 5, 7), (2, 0, 6), (2, 1, 6), (2, 5, 6), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 7)]⟩, G ⟨3, [0, 1, 2, 5], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 3), (0, 2, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 3), (1, 5, 7), (2, 0, 6), (2, 1, 0), (2, 1, 6), (2, 5, 0), (2, 5, 6), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 7)]⟩, G ⟨3, [0, 1, 2, 5], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 3), (0, 2, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 3), (1, 5, 7), (2, 0, 6), (2, 1, 6), (2, 5, 6), (3, 0, 1), (3, 1, 0), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 7), (3, 5, 0)]⟩, R 0 9 2, R 7 4 0, R 7 4 0, R 8 1 0, R 7 3 0, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 3), (0, 2, 7), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 7), (2, 0, 6), (2, 1, 6), (2, 5, 6), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 7)]⟩, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 3), (0, 2, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 3), (1, 5, 7), (2, 0, 6), (2, 1, 2), (2, 1, 6), (2, 5, 2), (2, 5, 6), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 7)]⟩, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 3), (0, 2, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 3), (1, 5, 7), (2, 0, 6), (2, 1, 6), (2, 5, 6), (3, 0, 7), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 7), (3, 5, 2)]⟩, H 12, G ⟨3, [0, 1, 2, 5], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 3), (0, 2, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 3), (1, 5, 7), (2, 0, 6), (2, 1, 6), (2, 5, 6), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 7)]⟩, G ⟨3, [0, 1, 2, 5], [0, 1, 3, 6, 7], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 3), (0, 2, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 3), (1, 5, 7), (2, 0, 6), (2, 1, 6), (2, 5, 0), (2, 5, 6), (3, 2, 0), (3, 2, 1), (3, 2, 3), (3, 2, 7)]⟩, R 8 1 0]
private theorem ok_52 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 1)⟩ 3 false c_52 = true := by decide

private def c_53 : BB4Cert := N 7 [L 2 8 2, H 9, C 2 8, L 2 10 2, L 10 10 1, H 11, H 11, H 8, L 2 8 2, R 2 9 2, L 2 8 2, C 6 2, C 10 2, H 28, R 7 5 1, H 8]
private theorem ok_53 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 2)⟩ 3 false c_53 = true := by decide

private def c_54 : BB4Cert := N 8 [H 10, H 27, H 9, C 7 2, H 14, R 8 4 0, R 8 4 0, R 8 1 0, H 10, R 7 3 0, H 9, R 6 3 0, H 12, H 11, H 11, R 8 1 0]
private theorem ok_54 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 3)⟩ 3 false c_54 = true := by decide

private def c_55 : BB4Cert := N 6 [c_7, c_8, c_9, c_10, c_11, c_28, c_29, c_46, c_47, c_48, c_49, c_50, c_51, c_52, c_53, c_54]
private theorem ok_55 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_55 = true := by
  unfold c_55
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_cons ok_48 (verifyBB4Children_cons ok_49 (verifyBB4Children_cons ok_50 (verifyBB4Children_cons ok_51 (verifyBB4Children_cons ok_52 (verifyBB4Children_cons ok_53 (verifyBB4Children_cons ok_54 (verifyBB4Children_nil)))))))))))))))))

private def c_56 : BB4Cert := L 2 4 1
private theorem ok_56 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 0 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_56 = true := by decide

private def c_57 : BB4Cert := L 4 4 2
private theorem ok_57 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 0 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_57 = true := by decide

private def c_58 : BB4Cert := N 6 [L 0 7 2, L 4 4 2, L 3 4 1, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, L 7 1 1, C 4 4, L 4 5 2, L 3 5 1, H 9, L 4 4 2, L 4 5 2, L 3 5 1, L 7 1 1, H 11, L 1 7 1, L 2 7 1, H 9], L 2 5 1, L 3 5 1, C 8 5, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, H 8, C 2 6, C 3 6, C 8 5, H 10, C 4 4, L 4 5 2, L 3 5 1, H 8, C 8 8, C 1 13, F ⟨[(0, 1), (2, 3), (3, 4), (3, 3), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 2), (8, 9), (2, 2), (6, 7)], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 2, 3), (0, 2, 7), (1, 1, 0), (1, 1, 5), (1, 1, 9), (2, 0, 4), (2, 0, 7), (2, 0, 8), (2, 1, 3), (2, 1, 4), (2, 1, 7), (2, 1, 8), (2, 4, 0), (2, 4, 3), (2, 4, 4), (2, 4, 7), (2, 4, 8), (3, 0, 5), (3, 0, 9), (3, 2, 1), (3, 2, 5), (3, 2, 9)]⟩, H 10], L 4 3 2, L 4 4 2, L 3 4 1, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, L 7 1 1, L 2 6 1, L 3 6 1, C 6 2, H 8, L 4 4 2, L 4 5 2, L 3 5 1, L 7 1 1, L 6 3 1, L 5 3 1, H 9, H 8], C 6 2, C 5 2, R 7 5 0, N 7 [L 2 6 1, L 3 6 1, H 9, H 9, L 2 8 1, L 2 8 1, R 8 5 0, H 10, L 2 6 1, L 3 6 1, C 6 2, H 9, R 8 8 1, R 9 7 0, H 15, H 10]]
private theorem ok_58 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 0 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_58 = true := by decide

private def c_59 : BB4Cert := N 6 [L 0 7 2, L 4 4 2, L 3 4 1, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, L 7 1 1, C 4 4, L 4 5 2, L 3 5 1, C 16 1, L 4 4 2, L 4 5 2, L 3 5 1, L 7 1 1, H 16, L 1 7 1, L 2 7 1, R 34 1 0], L 2 5 1, N 8 [L 0 9 2, L 4 6 2, L 3 6 1, L 8 1 1, L 2 7 1, C 7 2, H 9, C 12 7, L 4 5 2, L 4 6 2, L 3 6 1, L 8 1 1, H 10, C 5 4, H 9, R 12 7 0], N 7 [L 0 8 2, L 4 5 2, L 3 5 1, H 8, C 2 6, H 9, C 9 5, H 10, C 4 4, L 4 5 2, L 3 5 1, H 8, C 7 2, C 1 13, R 7 5 0, H 10], N 10 [C 0 11, C 8 6, C 8 6, C 10 1, C 0 11, C 8 6, C 8 6, C 10 1, C 8 5, C 7 7, C 7 7, L 10 1 1, H 14, C 1 10, C 2 10, R 10 1 0], L 4 3 2, L 4 4 2, L 3 4 1, N 7 [L 0 8 2, L 4 5 2, L 3 5 1, L 7 1 1, L 2 6 1, C 7 2, H 8, C 6 2, L 4 4 2, L 4 5 2, L 3 5 1, L 7 1 1, H 9, L 5 3 1, H 8, L 6 3 1], N 8 [L 0 9 2, L 4 6 2, L 3 6 1, H 9, L 2 7 1, H 10, C 10 7, C 10 8, L 4 5 2, L 4 6 2, L 3 6 1, H 9, C 7 2, C 5 4, R 9 5 0, R 10 8 1], C 5 2, N 7 [L 2 6 1, H 9, L 3 6 1, L 2 8 1, L 2 8 1, H 9, R 9 5 0, H 10, L 2 6 1, H 9, L 3 6 1, C 6 2, C 7 2, R 7 9 0, R 7 5 0, H 10], N 10 [H 12, C 8 4, H 11, C 9 2, H 16, R 8 6 0, R 8 6 0, R 10 1 0, H 12, R 7 5 0, H 11, R 8 3 0, H 14, H 13, H 13, R 10 1 0]]
private theorem ok_59 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 0 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_59 = true := by decide

private def c_60 : BB4Cert := N 7 [L 2 6 1, R 6 12 2, L 6 8 1, N 8 [L 0 9 2, L 6 8 1, L 6 8 1, H 9, C 6 12, C 4 6, C 3 6, H 9, H 18, L 4 6 3, L 3 6 2, H 9, R 6 12 2, L 1 8 1, L 2 8 1, H 9], L 2 8 1, R 6 8 1, R 6 9 1, N 8 [L 0 14 2, L 1 8 1, L 2 8 1, H 9, R 0 16 2, R 6 6 1, H 10, H 10, R 6 12 1, L 1 8 1, L 2 8 1, H 9, R 6 8 1, R 6 6 1, H 10, H 10], L 2 6 1, L 4 8 3, L 3 6 2, N 8 [L 0 9 2, C 11 6, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (2, 2), (4, 5), (0, 1), (6, 7), (8, 9), (4, 10), (0, 1), (6, 7), (11, 12), (8, 9), (11, 12)], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 7), (0, 0, 11), (0, 0, 12), (0, 3, 3), (0, 3, 6), (0, 3, 7), (0, 3, 10), (0, 3, 11), (0, 3, 12), (1, 1, 0), (1, 1, 4), (1, 1, 5), (1, 1, 8), (1, 1, 9), (1, 1, 10), (1, 1, 12), (1, 4, 5), (1, 4, 9), (1, 4, 10), (1, 4, 12), (2, 0, 4), (2, 0, 8), (2, 0, 11), (2, 1, 5), (2, 1, 9), (2, 1, 10), (2, 1, 12), (2, 4, 5), (2, 4, 9), (2, 4, 10), (2, 4, 12), (3, 0, 7), (3, 0, 12), (3, 3, 7), (3, 3, 12)]⟩, H 9, L 2 7 1, H 12, H 10, H 12, L 4 5 3, L 4 6 3, L 3 6 2, H 9, H 11, C 5 4, C 7 2, H 12], C 6 2, R 6 8 1, R 6 5 1, N 8 [L 2 10 1, R 6 8 1, H 10, H 11, L 2 14 2, R 6 6 1, H 10, H 10, L 2 10 1, C 5 4, C 7 2, H 11, R 6 8 1, R 6 6 1, H 10, H 10]]
private theorem ok_60 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_60 = true := by decide

private def c_61 : BB4Cert := L 25 8 1
private theorem ok_61 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 0), none, none⟩ 2 false c_61 = true := by decide

private def c_62 : BB4Cert := L 11 6 2
private theorem ok_62 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 1), none, none⟩ 2 false c_62 = true := by decide

private def c_63 : BB4Cert := L 12 6 1
private theorem ok_63 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 2), none, none⟩ 2 false c_63 = true := by decide

private def c_64 : BB4Cert := N 11 [L 0 21 3, L 1 12 2, H 13, H 13, R 6 7 1, R 4 9 0, R 3 9 1, H 12, L 2 10 3, H 17, H 13, H 13, R 6 7 1, H 15, H 15, H 12]
private theorem ok_64 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 3), none, none⟩ 3 false c_64 = true := by decide

private def c_65 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_65 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 0), none, none⟩ 2 false c_65 = true := by decide

private def c_66 : BB4Cert := R 6 5 0
private theorem ok_66 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 1), none, none⟩ 2 false c_66 = true := by decide

private def c_67 : BB4Cert := R 7 8 1
private theorem ok_67 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), none, none⟩ 2 false c_67 = true := by decide

private def c_68 : BB4Cert := N 11 [G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, L 12 7 1, L 13 7 1, H 12, R 6 9 0, R 1 12 3, H 13, H 13, R 6 7 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, H 12, R 8 8 2, R 7 5 1, H 13, H 13]
private theorem ok_68 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 3), none, none⟩ 3 false c_68 = true := by decide

private def c_69 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_69 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_69 = true := by decide

private def c_70 : BB4Cert := R 5 7 0
private theorem ok_70 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 1), none, none⟩ 2 false c_70 = true := by decide

private def c_71 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_71 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), none, none⟩ 2 false c_71 = true := by decide

private def c_72 : BB4Cert := L 71 17 1
private theorem ok_72 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 0 0)⟩ 3 false c_72 = true := by decide

private def c_73 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 8), (2, 9), (2, 2), (10, 11), (2, 2), (12, 7), (2, 8)], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 9), (0, 0, 12), (0, 4, 3), (0, 4, 9), (0, 7, 3), (0, 7, 9), (1, 0, 8), (1, 1, 0), (1, 1, 5), (1, 1, 6), (1, 1, 11), (1, 1, 12), (1, 3, 3), (1, 3, 9), (1, 4, 1), (1, 4, 7), (1, 4, 8), (1, 5, 0), (1, 5, 5), (1, 5, 6), (1, 5, 11), (1, 5, 12), (1, 6, 3), (1, 6, 9), (1, 7, 1), (1, 7, 7), (1, 7, 8), (1, 8, 0), (1, 8, 5), (1, 8, 6), (1, 8, 11), (1, 8, 12), (2, 0, 4), (2, 0, 10), (2, 3, 5), (2, 3, 11), (2, 6, 5), (2, 6, 11), (3, 1, 7), (3, 5, 7), (3, 8, 7)]⟩
private theorem ok_73 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 0 1)⟩ 3 false c_73 = true := by decide

private def c_74 : BB4Cert := H 13
private theorem ok_74 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 0 2)⟩ 3 false c_74 = true := by decide

private def c_75 : BB4Cert := H 13
private theorem ok_75 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 0 3)⟩ 3 false c_75 = true := by decide

private def c_76 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (4, 6), (7, 8), (4, 4), (4, 9), (4, 10), (11, 12), (4, 4), (4, 9)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 2), (2, 8), (9, 10), (2, 2), (11, 12), (2, 2), (2, 8)], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 8), (0, 0, 11), (0, 2, 5), (0, 2, 10), (0, 5, 3), (0, 5, 8), (0, 7, 5), (0, 7, 10), (0, 9, 3), (0, 9, 8), (0, 11, 5), (0, 11, 10), (1, 1, 0), (1, 1, 5), (1, 1, 10), (1, 3, 3), (1, 3, 8), (1, 5, 1), (1, 5, 7), (1, 5, 12), (1, 6, 0), (1, 6, 5), (1, 6, 10), (1, 8, 3), (1, 8, 8), (1, 9, 1), (1, 9, 7), (1, 9, 12), (1, 10, 0), (1, 10, 5), (1, 10, 10), (1, 12, 3), (1, 12, 8), (2, 0, 4), (2, 0, 9), (2, 1, 6), (2, 1, 11), (2, 3, 5), (2, 3, 10), (2, 6, 6), (2, 6, 11), (2, 8, 5), (2, 8, 10), (2, 10, 6), (2, 10, 11), (2, 12, 5), (2, 12, 10), (3, 1, 7), (3, 1, 12), (3, 6, 7), (3, 6, 12), (3, 10, 7), (3, 10, 12)]⟩
private theorem ok_76 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 1 0)⟩ 3 false c_76 = true := by decide

private def c_77 : BB4Cert := R 5 7 0
private theorem ok_77 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 1 1)⟩ 3 false c_77 = true := by decide

private def c_78 : BB4Cert := H 13
private theorem ok_78 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 1 2)⟩ 3 false c_78 = true := by decide

private def c_79 : BB4Cert := H 15
private theorem ok_79 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 1 3)⟩ 3 false c_79 = true := by decide

private def c_80 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 6)], [(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (6, 7), (2, 2), (2, 8), (9, 10), (2, 2), (6, 7)], [(0, 0, 0), (0, 0, 3), (0, 0, 6), (0, 0, 8), (0, 4, 3), (0, 4, 8), (0, 7, 3), (0, 7, 8), (1, 1, 0), (1, 1, 5), (1, 1, 10), (1, 3, 3), (1, 3, 8), (1, 4, 1), (1, 4, 7), (1, 5, 0), (1, 5, 5), (1, 5, 10), (1, 6, 3), (1, 6, 8), (1, 7, 1), (1, 7, 7), (1, 8, 0), (1, 8, 5), (1, 8, 10), (2, 0, 4), (2, 0, 9), (2, 3, 5), (2, 3, 10), (2, 6, 5), (2, 6, 10), (3, 1, 7), (3, 5, 7), (3, 8, 7)]⟩
private theorem ok_80 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_80 = true := by decide

private def c_81 : BB4Cert := R 5 9 1
private theorem ok_81 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 1)⟩ 3 false c_81 = true := by decide

private def c_82 : BB4Cert := H 13
private theorem ok_82 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 2)⟩ 3 false c_82 = true := by decide

private def c_83 : BB4Cert := H 13
private theorem ok_83 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 3)⟩ 3 false c_83 = true := by decide

private def c_84 : BB4Cert := H 17
private theorem ok_84 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 0)⟩ 3 false c_84 = true := by decide

private def c_85 : BB4Cert := R 5 7 0
private theorem ok_85 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 1)⟩ 3 false c_85 = true := by decide

private def c_86 : BB4Cert := C 10 2
private theorem ok_86 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 2)⟩ 3 false c_86 = true := by decide

private def c_87 : BB4Cert := H 15
private theorem ok_87 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 3)⟩ 3 false c_87 = true := by decide

private def c_88 : BB4Cert := N 11 [c_72, c_73, c_74, c_75, c_76, c_77, c_78, c_79, c_80, c_81, c_82, c_83, c_84, c_85, c_86, c_87]
private theorem ok_88 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, none⟩ 3 false c_88 = true := by
  unfold c_88
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_72 (verifyBB4Children_cons ok_73 (verifyBB4Children_cons ok_74 (verifyBB4Children_cons ok_75 (verifyBB4Children_cons ok_76 (verifyBB4Children_cons ok_77 (verifyBB4Children_cons ok_78 (verifyBB4Children_cons ok_79 (verifyBB4Children_cons ok_80 (verifyBB4Children_cons ok_81 (verifyBB4Children_cons ok_82 (verifyBB4Children_cons ok_83 (verifyBB4Children_cons ok_84 (verifyBB4Children_cons ok_85 (verifyBB4Children_cons ok_86 (verifyBB4Children_cons ok_87 (verifyBB4Children_nil)))))))))))))))))

private def c_89 : BB4Cert := C 9 2
private theorem ok_89 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 0), none, none⟩ 2 false c_89 = true := by decide

private def c_90 : BB4Cert := R 6 5 0
private theorem ok_90 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 1), none, none⟩ 2 false c_90 = true := by decide

private def c_91 : BB4Cert := R 9 5 1
private theorem ok_91 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_91 = true := by decide

private def c_92 : BB4Cert := N 11 [L 12 12 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 3), (0, 3, 3), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 13, H 15, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, R 5 14 0, H 13, H 13, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 2), (0, 0, 3), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, R 5 7 0, C 10 2, H 15, R 8 8 2, R 7 5 1, H 13, H 13]
private theorem ok_92 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 3), none, none⟩ 3 false c_92 = true := by decide

private def c_93 : BB4Cert := N 10 [c_61, c_62, c_63, c_64, c_65, c_66, c_67, c_68, c_69, c_70, c_71, c_88, c_89, c_90, c_91, c_92]
private theorem ok_93 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_93 = true := by
  unfold c_93
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_61 (verifyBB4Children_cons ok_62 (verifyBB4Children_cons ok_63 (verifyBB4Children_cons ok_64 (verifyBB4Children_cons ok_65 (verifyBB4Children_cons ok_66 (verifyBB4Children_cons ok_67 (verifyBB4Children_cons ok_68 (verifyBB4Children_cons ok_69 (verifyBB4Children_cons ok_70 (verifyBB4Children_cons ok_71 (verifyBB4Children_cons ok_88 (verifyBB4Children_cons ok_89 (verifyBB4Children_cons ok_90 (verifyBB4Children_cons ok_91 (verifyBB4Children_cons ok_92 (verifyBB4Children_nil)))))))))))))))))

private def c_94 : BB4Cert := N 6 [L 0 9 2, L 7 6 2, L 8 6 1, N 7 [L 2 6 1, L 2 8 1, H 9, H 9, H 13, R 4 17 0, R 3 17 1, H 8, L 2 6 1, L 4 8 3, H 9, H 9, R 11 9 2, H 11, H 11, H 8], L 2 9 2, R 14 8 0, R 6 8 0, N 7 [L 0 18 2, L 9 7 1, L 8 7 1, H 8, R 0 8 2, R 2 15 2, H 16, H 8, H 17, L 4 9 4, L 3 9 3, H 8, R 6 8 0, C 5 9, H 17, H 8], L 4 5 3, C 5 2, L 3 6 2, N 7 [L 2 6 1, L 2 8 1, H 9, H 9, L 2 8 1, R 2 11 2, H 9, H 10, L 2 6 1, L 4 8 3, H 9, H 9, H 13, R 5 11 0, C 6 2, H 10], C 6 2, R 9 5 1, R 6 5 0, N 7 [H 19, L 2 18 2, H 9, H 11, L 10 18 1, R 5 17 0, H 16, H 8, L 2 12 2, H 10, C 6 2, H 11, R 6 8 0, R 9 5 1, H 13, H 8]]
private theorem ok_94 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_94 = true := by decide

private def c_95 : BB4Cert := N 6 [N 8 [L 0 9 2, H 12, H 12, H 9, L 2 7 1, H 10, H 20, L 0 10 2, L 4 5 3, L 4 6 3, L 3 6 2, H 9, C 7 2, H 10, R 13 5 0, L 2 8 1], N 8 [H 10, C 7 2, H 9, L 7 8 2, H 12, R 9 4 0, H 9, H 12, H 10, C 5 4, H 9, L 7 8 2, H 10, H 13, H 9, R 11 1 0], N 7 [L 2 6 1, H 9, H 12, H 12, H 10, H 16, H 16, H 8, L 2 6 1, L 4 8 3, L 3 6 2, H 12, H 10, C 5 6, R 11 5 0, H 8], N 9 [L 0 10 2, C 12 2, H 14, L 9 1 1, L 0 10 2, R 22 4 0, R 22 4 0, C 14 1, H 14, L 4 7 3, L 3 7 2, L 9 1 1, H 13, L 1 9 1, L 2 9 1, R 18 1 0], N 10 [L 0 11 2, H 14, H 14, H 11, L 2 9 2, L 2 13 2, H 17, C 2 10, L 4 7 4, L 4 8 4, L 3 8 3, H 11, C 9 2, C 5 6, R 11 5 0, L 2 12 2], N 8 [H 12, C 7 2, H 9, R 7 5 0, H 16, R 7 4 0, R 7 4 0, R 8 1 0, H 12, R 7 6 0, H 9, R 6 3 0, H 12, H 11, H 11, R 8 1 0], N 7 [G ⟨6, [0, 1, 3, 6, 7, 15, 30, 31, 62, 63], [0, 1, 2, 3, 4, 6, 7, 13, 14, 15, 20, 21, 22, 23, 26, 27, 29, 30, 42, 43, 46, 47, 53, 54, 58, 59], [(0, 0, 0), (0, 0, 3), (0, 0, 13), (0, 0, 14), (0, 0, 20), (0, 0, 21), (0, 0, 22), (0, 0, 23), (0, 0, 29), (0, 0, 30), (0, 0, 53), (0, 0, 54), (0, 1, 21), (0, 1, 53), (0, 3, 0), (0, 3, 3), (0, 3, 4), (0, 3, 7), (0, 3, 13), (0, 3, 14), (0, 3, 20), (0, 3, 21), (0, 3, 22), (0, 3, 23), (0, 3, 29), (0, 3, 30), (0, 3, 53), (0, 3, 54), (0, 7, 13), (0, 7, 21), (0, 7, 29), (0, 7, 53), (0, 15, 0), (0, 15, 3), (0, 15, 4), (0, 15, 7), (0, 15, 13), (0, 15, 14), (0, 15, 20), (0, 15, 21), (0, 15, 22), (0, 15, 23), (0, 15, 29), (0, 15, 30), (0, 15, 53), (0, 15, 54), (0, 31, 0), (0, 31, 3), (0, 31, 4), (0, 31, 7), (0, 31, 13), (0, 31, 14), (0, 31, 20), (0, 31, 21), (0, 31, 22), (0, 31, 23), (0, 31, 29), (0, 31, 30), (0, 31, 53), (0, 31, 54), (0, 63, 0), (0, 63, 3), (0, 63, 4), (0, 63, 7), (0, 63, 13), (0, 63, 14), (0, 63, 20), (0, 63, 21), (0, 63, 22), (0, 63, 23), (0, 63, 29), (0, 63, 30), (0, 63, 53), (0, 63, 54), (1, 1, 0), (1, 1, 7), (1, 1, 15), (1, 1, 27), (1, 1, 42), (1, 1, 43), (1, 1, 47), (1, 1, 59), (1, 7, 0), (1, 7, 2), (1, 7, 7), (1, 7, 15), (1, 7, 27), (1, 7, 42), (1, 7, 43), (1, 7, 47), (1, 7, 59), (1, 31, 0), (1, 31, 2), (1, 31, 7), (1, 31, 15), (1, 31, 27), (1, 31, 42), (1, 31, 43), (1, 31, 47), (1, 31, 59), (1, 63, 0), (1, 63, 2), (1, 63, 7), (1, 63, 15), (1, 63, 27), (1, 63, 42), (1, 63, 43), (1, 63, 47), (1, 63, 59), (2, 0, 6), (2, 0, 26), (2, 0, 42), (2, 0, 43), (2, 0, 46), (2, 0, 58), (2, 1, 7), (2, 1, 15), (2, 1, 27), (2, 1, 43), (2, 1, 47), (2, 1, 59), (2, 3, 27), (2, 3, 43), (2, 3, 59), (2, 6, 1), (2, 6, 3), (2, 6, 6), (2, 6, 14), (2, 6, 26), (2, 6, 42), (2, 6, 43), (2, 6, 46), (2, 6, 58), (2, 7, 7), (2, 7, 15), (2, 7, 27), (2, 7, 43), (2, 7, 47), (2, 7, 59), (2, 15, 7), (2, 15, 15), (2, 15, 27), (2, 15, 43), (2, 15, 47), (2, 15, 59), (2, 30, 1), (2, 30, 3), (2, 30, 6), (2, 30, 14), (2, 30, 26), (2, 30, 42), (2, 30, 43), (2, 30, 46), (2, 30, 58), (2, 31, 7), (2, 31, 15), (2, 31, 27), (2, 31, 43), (2, 31, 47), (2, 31, 59), (2, 62, 1), (2, 62, 3), (2, 62, 6), (2, 62, 14), (2, 62, 26), (2, 62, 42), (2, 62, 43), (2, 62, 46), (2, 62, 58), (2, 63, 7), (2, 63, 15), (2, 63, 27), (2, 63, 43), (2, 63, 47), (2, 63, 59), (3, 3, 3), (3, 3, 7), (3, 3, 13), (3, 3, 21), (3, 3, 23), (3, 3, 29), (3, 3, 53), (3, 15, 3), (3, 15, 7), (3, 15, 13), (3, 15, 21), (3, 15, 23), (3, 15, 29), (3, 15, 53), (3, 63, 3), (3, 63, 7), (3, 63, 13), (3, 63, 21), (3, 63, 23), (3, 63, 29), (3, 63, 53)]⟩, H 14, H 14, H 8, R 0 8 2, H 11, H 11, H 8, H 10, L 4 8 4, L 3 8 3, H 8, C 10 2, H 17, R 14 5 0, H 8], N 8 [H 14, C 11 2, H 13, C 15 1, R 0 9 2, R 8 4 0, R 8 4 0, R 8 1 0, H 13, H 16, H 16, L 26 1 1, H 12, R 1 8 3, R 2 8 2, R 8 1 0], N 8 [L 0 9 2, H 12, H 12, H 9, L 2 7 1, L 2 9 1, H 15, C 4 6, L 4 5 3, L 4 6 3, L 3 6 2, H 9, C 7 2, C 5 4, R 9 5 0, L 2 8 1], C 5 2, N 7 [L 2 6 1, H 9, H 12, L 3 6 2, L 2 8 1, H 12, H 13, L 2 8 1, L 2 6 1, L 4 8 3, L 3 6 2, L 3 6 2, C 7 2, H 12, R 7 5 0, C 6 2], N 9 [L 0 10 2, C 12 2, H 14, L 9 1 1, L 2 8 1, C 7 4, H 10, C 8 2, L 4 6 3, L 4 7 3, L 3 7 2, L 9 1 1, H 11, L 5 5 2, H 10, L 7 3 1], N 8 [L 0 11 2, H 10, H 14, H 12, L 2 11 2, H 10, H 13, R 6 8 0, L 4 7 4, C 5 4, L 3 8 3, H 15, C 7 2, H 10, R 8 5 0, R 6 8 0], N 8 [H 10, C 7 2, H 9, H 12, H 14, R 7 4 0, R 7 4 0, R 8 1 0, H 10, H 13, H 9, R 6 3 0, H 12, H 11, H 11, R 8 1 0], N 7 [L 8 8 1, H 9, H 14, L 2 12 2, L 10 12 1, H 11, H 11, H 8, L 2 8 2, R 5 11 0, L 3 8 3, C 6 2, C 10 2, R 9 5 1, R 7 5 1, H 8], N 8 [H 10, C 8 2, H 9, C 7 2, H 14, R 8 4 0, R 8 4 0, R 8 1 0, H 10, R 7 3 0, H 9, R 6 3 0, H 12, H 11, H 11, R 8 1 0]]
private theorem ok_95 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_95 = true := by decide

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_55, c_56, c_57, c_58, c_59, c_60, c_93, c_94, c_95]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 1 0 0), none, some (tr4 1 0 0), none, none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_55 (verifyBB4Children_cons ok_56 (verifyBB4Children_cons ok_57 (verifyBB4Children_cons ok_58 (verifyBB4Children_cons ok_59 (verifyBB4Children_cons ok_60 (verifyBB4Children_cons ok_93 (verifyBB4Children_cons ok_94 (verifyBB4Children_cons ok_95 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_6_8_8
