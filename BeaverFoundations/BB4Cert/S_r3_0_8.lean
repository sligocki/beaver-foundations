import BeaverFoundations.BB4Verifier

set_option maxRecDepth 100000

namespace BeaverFoundations.BB4Cert.S_r3_0_8

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 4 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 0), none, none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := L 0 5 2
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 1), none, none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := L 3 1 1
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 2), none, none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := L 0 5 2
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 0 0 0), none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := L 0 6 2
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := L 3 2 1
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 0 0 2), none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := L 4 1 1
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 0 0 3), none⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := C 2 5
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := C 0 9
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := N 7 [C 0 8, C 0 9, C 0 10, C 0 9, C 0 8, C 0 9, C 0 10, C 0 9, C 5 3, L 0 9 2, C 3 5, C 2 7, C 10 2, C 1 7, H 9, H 13]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 7 [C 0 8, C 0 9, C 0 10, C 0 9, C 0 8, C 0 9, C 0 10, C 0 9, C 5 3, L 0 9 2, C 3 5, C 2 7, H 11, C 1 7, C 7 2, C 11 4]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := N 11 [L 0 12 3, L 0 13 3, L 0 14 3, G ⟨2, [0, 1, 2], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 2), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 2, 0), (3, 2, 1)]⟩, C 5 7, G ⟨2, [0, 1, 2], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 2), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 2, 0), (3, 2, 1)]⟩, C 3 9, C 2 11, R 5 9 1, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 4), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 4), (0, 2, 5), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 4), (1, 5, 5), (2, 0, 2), (2, 1, 2), (2, 5, 2), (3, 0, 4), (3, 0, 5), (3, 2, 5)]⟩, G ⟨2, [0, 1, 2], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 2), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 2, 0), (3, 2, 1)]⟩, G ⟨2, [0, 1, 2], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 2), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2)]⟩, R 5 7 0, G ⟨2, [0, 1, 2], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 2), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 2, 0), (3, 2, 1)]⟩, C 10 2, C 9 4]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := N 11 [L 0 12 2, L 0 13 2, L 0 14 2, C 4 8, C 2 10, C 0 14, C 0 15, H 12, H 20, L 0 13 2, H 22, H 24, C 10 2, C 6 6, H 14, H 12]
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := N 13 [L 0 14 3, L 0 15 3, L 0 16 3, G ⟨2, [0, 1, 2], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 0), (2, 2, 2), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 2, 0), (3, 2, 1)]⟩, C 5 9, G ⟨2, [0, 1, 2], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 0, 0), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 0), (2, 2, 2), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 2, 0), (3, 2, 1)]⟩, C 3 11, C 2 13, R 3 13 1, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 4), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 4), (0, 2, 5), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 4), (1, 5, 5), (2, 0, 2), (2, 1, 2), (2, 2, 0), (2, 2, 2), (2, 2, 4), (2, 5, 2), (3, 0, 4), (3, 0, 5), (3, 1, 0), (3, 1, 4), (3, 2, 5), (3, 5, 0), (3, 5, 4)]⟩, G ⟨2, [0, 1, 2], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 0), (2, 2, 2), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 2, 0), (3, 2, 1)]⟩, G ⟨2, [0, 1, 2], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 0), (2, 2, 2), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2)]⟩, R 5 9 0, G ⟨2, [0, 1, 2], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 0), (2, 2, 2), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 2, 0), (3, 2, 1)]⟩, C 12 2, C 11 4]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := R 0 8 2
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := L 2 5 1
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_15 = true := by decide

private def c_16 : BB4Cert := L 0 9 2
private theorem ok_16 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_16 = true := by decide

private def c_17 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, L 0 10 2, C 4 4, C 2 6, C 3 6, C 0 11, H 8, L 5 3 2, L 0 9 2, L 3 5 2, L 2 7 1, C 7 2, C 6 2, H 10, H 8]
private theorem ok_17 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_17 = true := by decide

private def c_18 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, L 0 10 2, C 4 4, C 2 6, C 2 8, H 8, C 0 10, L 5 3 2, L 0 9 2, L 3 5 2, L 2 7 1, H 9, C 6 2, H 8, C 12 4]
private theorem ok_18 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_18 = true := by decide

private def c_19 : BB4Cert := N 10 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 0)]⟩, R 5 7 0, L 0 14 3, H 11, H 13, R 6 5 0, R 0 14 2, H 11, L 9 7 1, L 9 21 1, L 9 7 1, H 11, C 9 2, R 6 5 0, H 13, H 11]
private theorem ok_19 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_19 = true := by decide

private def c_20 : BB4Cert := N 9 [L 0 10 2, L 0 11 2, L 0 12 2, C 4 6, C 2 8, C 1 10, C 0 13, H 10, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 0)]⟩, L 0 11 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 0)]⟩, H 20, C 8 2, C 6 4, H 12, H 10]
private theorem ok_20 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_20 = true := by decide

private def c_21 : BB4Cert := N 8 [C 2 7, C 0 13, H 9, C 0 11, C 5 9, H 13, C 3 13, R 0 10 2, H 14, H 10, H 9, H 16, H 12, H 11, C 7 2, C 12 4]
private theorem ok_21 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_21 = true := by decide

private def c_22 : BB4Cert := N 12 [G ⟨3, [0, 1, 3, 5, 6], [0, 1, 2, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 6, 0), (0, 6, 1), (0, 6, 2), (0, 6, 4), (0, 6, 5), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 4), (1, 5, 5), (2, 0, 2), (2, 3, 2), (3, 0, 4), (3, 1, 5), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 5, 5)]⟩, R 4 10 0, H 13, G ⟨2, [0, 1, 2, 3], [0, 1, 2], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 2), (2, 1, 2), (2, 2, 2), (2, 3, 2), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (3, 2, 0), (3, 2, 1), (3, 3, 0), (3, 3, 1), (3, 3, 2)]⟩, R 5 8 0, H 17, R 3 10 1, R 2 12 2, H 20, C 12 2, H 13, L 12 9 1, R 5 8 0, H 15, C 11 2, C 10 4]
private theorem ok_22 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_22 = true := by decide

private def c_23 : BB4Cert := N 6 [c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15, c_16, c_17, c_18, c_19, c_20, c_21, c_22]
private theorem ok_23 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_23 = true := by
  unfold c_23
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_cons ok_16 (verifyBB4Children_cons ok_17 (verifyBB4Children_cons ok_18 (verifyBB4Children_cons ok_19 (verifyBB4Children_cons ok_20 (verifyBB4Children_cons ok_21 (verifyBB4Children_cons ok_22 (verifyBB4Children_nil)))))))))))))))))

private def c_24 : BB4Cert := L 0 6 2
private theorem ok_24 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 0 1 1), none⟩ 3 false c_24 = true := by decide

private def c_25 : BB4Cert := C 3 2
private theorem ok_25 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 0 1 2), none⟩ 3 false c_25 = true := by decide

private def c_26 : BB4Cert := N 6 [C 0 7, C 0 8, C 8 1, C 7 1, C 0 7, C 0 8, C 8 1, C 7 1, N 8 [C 2 7, C 0 11, H 9, C 6 3, R 7 9 1, H 13, R 10 1 0, R 9 1 0, L 2 7 1, L 0 11 2, H 9, L 6 3 1, H 12, H 11, H 18, R 9 1 0], L 0 8 2, C 3 4, C 5 2, N 10 [H 19, L 0 12 3, C 4 9, C 4 7, C 2 9, H 11, C 13 1, C 6 5, H 12, H 20, C 9 6, C 9 4, C 9 2, H 11, R 6 7 0, R 6 5 0], C 1 6, C 6 2, R 7 1 0]
private theorem ok_26 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 0 1 3), none⟩ 3 false c_26 = true := by decide

private def c_27 : BB4Cert := N 6 [L 2 5 1, L 0 9 2, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 4 4 1, L 0 8 2, L 0 9 2, L 3 5 1, C 4 4, L 5 3 2, L 0 9 2, L 3 5 1, L 4 4 1, C 10 2, L 1 7 1, H 9, L 2 7 1], N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 4 4 1, L 0 8 2, L 0 9 2, L 3 5 1, C 4 4, L 5 3 2, L 0 9 2, L 3 5 1, L 4 4 1, H 11, L 1 7 1, C 7 2, L 2 7 1], N 13 [H 17, L 1 13 2, L 14 9 1, L 11 11 1, R 7 7 0, G ⟨4, [0, 1, 2, 4, 5, 10], [0, 1, 2, 4, 5, 10], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 0, 10), (0, 2, 1), (0, 2, 2), (0, 2, 4), (0, 2, 5), (0, 2, 10), (0, 10, 0), (0, 10, 1), (0, 10, 2), (0, 10, 4), (0, 10, 5), (0, 10, 10), (1, 0, 2), (1, 0, 10), (1, 1, 0), (1, 1, 2), (1, 1, 5), (1, 1, 10), (1, 4, 2), (1, 4, 10), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 5), (1, 5, 10), (2, 0, 2), (2, 0, 10), (2, 1, 2), (2, 1, 10), (2, 5, 2), (2, 5, 10), (3, 0, 4), (3, 0, 5), (3, 2, 5), (3, 10, 5)]⟩, R 3 11 2, C 11 6, R 5 9 0, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 4), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 4), (0, 2, 5), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 4), (1, 5, 5), (2, 0, 2), (2, 1, 2), (2, 5, 2), (3, 0, 4), (3, 0, 5), (3, 2, 5)]⟩, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 4), (0, 2, 5), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 4), (1, 5, 5), (2, 0, 2), (2, 1, 2), (2, 5, 2), (3, 0, 4), (3, 0, 5), (3, 2, 5)]⟩, L 11 11 1, R 7 7 0, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 4), (0, 2, 5), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 4), (1, 5, 5), (2, 0, 2), (2, 1, 2), (2, 5, 2), (3, 0, 4), (3, 0, 5), (3, 2, 5)]⟩, C 12 2, L 11 15 1], N 11 [L 0 12 2, L 0 13 2, L 3 9 1, L 4 8 2, L 2 10 1, L 0 14 2, C 3 10, H 12, H 20, L 0 13 2, L 3 9 1, L 2 21 1, C 10 2, C 6 6, H 14, H 12], L 2 7 1, N 10 [H 14, H 13, H 13, H 13, H 17, H 21, R 12 3 1, R 11 3 1, R 11 3 0, H 13, H 13, H 13, H 14, H 17, C 10 2, H 17], L 2 5 1, L 0 9 2, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 4 4 1, L 2 6 1, L 3 6 1, C 3 6, H 8, L 5 3 2, L 0 9 2, L 3 5 1, L 4 4 1, C 7 2, C 6 2, H 10, H 8], N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 4 4 1, L 2 6 1, L 4 5 1, H 8, C 13 5, L 5 3 2, L 0 9 2, L 3 5 1, L 4 4 1, H 9, C 6 2, H 8, H 11], N 12 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 0)]⟩, R 6 7 0, L 14 9 1, H 13, H 15, R 8 5 0, R 7 9 0, H 13, L 11 11 1, L 11 29 1, L 11 11 1, H 13, C 11 2, R 8 5 0, H 15, H 13], N 9 [L 0 10 2, L 0 11 2, L 3 7 1, L 4 6 2, L 2 8 1, L 1 10 1, C 3 8, H 10, L 2 14 1, L 0 11 2, L 3 7 1, H 18, C 8 2, C 6 4, H 12, H 10], N 8 [L 2 7 1, L 0 13 2, H 9, L 4 6 2, R 7 9 1, H 13, L 2 9 1, H 12, L 2 7 1, H 10, H 9, H 13, H 16, H 11, C 7 2, H 11], N 9 [L 0 10 2, L 0 11 2, L 3 7 1, L 4 6 2, L 2 8 1, H 11, C 10 9, H 10, H 12, L 0 11 2, L 3 7 1, H 13, C 8 2, H 11, H 14, H 10]]
private theorem ok_27 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 0 0), none⟩ 3 false c_27 = true := by decide

private def c_28 : BB4Cert := L 0 6 2
private theorem ok_28 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 0 1), none⟩ 3 false c_28 = true := by decide

private def c_29 : BB4Cert := L 3 2 1
private theorem ok_29 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 0 2), none⟩ 3 false c_29 = true := by decide

private def c_30 : BB4Cert := L 4 1 1
private theorem ok_30 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 0 3), none⟩ 3 false c_30 = true := by decide

private def c_31 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, L 7 6 1, C 4 5, C 2 7, C 0 10, C 7 7, H 9, L 2 9 1, L 0 10 2, L 3 6 2, L 7 3 1, C 7 2, C 2 8, H 11, H 9]
private theorem ok_31 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_31 = true := by decide

private def c_32 : BB4Cert := C 0 10
private theorem ok_32 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_32 = true := by decide

private def c_33 : BB4Cert := N 7 [C 2 6, L 0 16 2, L 8 6 1, H 8, H 12, C 9 7, R 7 7 0, H 13, L 2 6 1, L 0 16 2, L 3 6 2, H 8, C 10 2, C 1 12, H 9, H 13]
private theorem ok_33 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_33 = true := by decide

private def c_34 : BB4Cert := N 7 [C 2 6, H 13, H 8, H 13, C 0 16, H 12, H 13, H 12, L 2 6 1, C 4 5, H 8, H 11, H 11, H 10, C 7 2, H 12]
private theorem ok_34 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_34 = true := by decide

private def c_35 : BB4Cert := N 11 [L 2 10 3, H 29, H 12, H 17, R 5 7 0, H 16, R 3 9 1, H 14, L 9 8 1, H 27, H 12, H 15, R 5 7 0, H 14, C 10 2, H 14]
private theorem ok_35 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_35 = true := by decide

private def c_36 : BB4Cert := L 2 10 2
private theorem ok_36 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 0), some (tr4 1 1 0), none⟩ 3 false c_36 = true := by decide

private def c_37 : BB4Cert := L 0 14 2
private theorem ok_37 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 1), some (tr4 1 1 0), none⟩ 3 false c_37 = true := by decide

private def c_38 : BB4Cert := L 12 6 1
private theorem ok_38 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 2), some (tr4 1 1 0), none⟩ 3 false c_38 = true := by decide

private def c_39 : BB4Cert := H 12
private theorem ok_39 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 0 3), some (tr4 1 1 0), none⟩ 3 false c_39 = true := by decide

private def c_40 : BB4Cert := H 14
private theorem ok_40 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 1 0), some (tr4 1 1 0), none⟩ 3 false c_40 = true := by decide

private def c_41 : BB4Cert := H 18
private theorem ok_41 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 1 1), some (tr4 1 1 0), none⟩ 3 false c_41 = true := by decide

private def c_42 : BB4Cert := R 8 7 1
private theorem ok_42 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 1 2), some (tr4 1 1 0), none⟩ 3 false c_42 = true := by decide

private def c_43 : BB4Cert := H 12
private theorem ok_43 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 0 1 3), some (tr4 1 1 0), none⟩ 3 false c_43 = true := by decide

private def c_44 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (6, 2), (2, 7), (8, 9), (4, 5), (6, 2), (2, 7)], [(0, 1), (2, 3), (4, 1), (5, 6), (0, 1), (5, 5), (7, 8), (4, 1), (5, 6)], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 1, 2), (0, 1, 7), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 6), (0, 5, 2), (0, 5, 7), (0, 6, 0), (0, 6, 1), (0, 6, 4), (0, 6, 6), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 6), (0, 9, 2), (0, 9, 7), (1, 1, 0), (1, 1, 4), (1, 3, 1), (1, 3, 6), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 7), (1, 4, 8), (1, 5, 0), (1, 5, 2), (1, 5, 4), (1, 5, 7), (1, 6, 1), (1, 6, 6), (1, 7, 1), (1, 7, 6), (1, 8, 0), (1, 8, 2), (1, 8, 3), (1, 8, 4), (1, 8, 7), (1, 8, 8), (1, 9, 0), (1, 9, 2), (1, 9, 4), (1, 9, 7), (2, 0, 2), (2, 0, 7), (2, 1, 3), (2, 1, 8), (2, 4, 2), (2, 4, 7), (2, 5, 3), (2, 5, 8), (2, 8, 2), (2, 8, 7), (2, 9, 3), (2, 9, 8), (3, 0, 4), (3, 3, 4), (3, 6, 4), (3, 7, 4)]⟩
private theorem ok_44 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 0 0), some (tr4 1 1 0), none⟩ 3 false c_44 = true := by decide

private def c_45 : BB4Cert := C 0 16
private theorem ok_45 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 0 1), some (tr4 1 1 0), none⟩ 3 false c_45 = true := by decide

private def c_46 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (6, 2), (2, 7), (8, 9), (10, 11), (6, 2), (2, 7), (6, 2), (2, 7)], [(0, 1), (2, 3), (4, 1), (5, 6), (0, 1), (5, 5), (7, 8), (4, 1), (5, 6)], [(0, 0, 0), (0, 0, 1), (0, 1, 2), (0, 1, 7), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 5, 2), (0, 5, 7), (0, 6, 0), (0, 6, 1), (0, 6, 4), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 9, 2), (0, 9, 7), (0, 11, 2), (0, 11, 7), (1, 1, 0), (1, 1, 4), (1, 3, 1), (1, 3, 6), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 7), (1, 4, 8), (1, 5, 0), (1, 5, 2), (1, 5, 4), (1, 5, 7), (1, 6, 1), (1, 6, 6), (1, 7, 1), (1, 7, 6), (1, 8, 0), (1, 8, 2), (1, 8, 3), (1, 8, 4), (1, 8, 7), (1, 8, 8), (1, 9, 0), (1, 9, 2), (1, 9, 4), (1, 9, 7), (1, 10, 0), (1, 10, 2), (1, 10, 3), (1, 10, 4), (1, 10, 7), (1, 10, 8), (1, 11, 0), (1, 11, 2), (1, 11, 4), (1, 11, 7), (2, 0, 2), (2, 0, 6), (2, 0, 7), (2, 1, 3), (2, 1, 8), (2, 3, 6), (2, 4, 2), (2, 4, 7), (2, 5, 3), (2, 5, 8), (2, 6, 6), (2, 7, 6), (2, 8, 2), (2, 8, 7), (2, 9, 3), (2, 9, 8), (2, 10, 2), (2, 10, 7), (2, 11, 3), (2, 11, 8), (3, 0, 4), (3, 3, 4), (3, 6, 4), (3, 7, 4)]⟩
private theorem ok_46 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 0 2), some (tr4 1 1 0), none⟩ 3 false c_46 = true := by decide

private def c_47 : BB4Cert := H 12
private theorem ok_47 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 0 3), some (tr4 1 1 0), none⟩ 3 false c_47 = true := by decide

private def c_48 : BB4Cert := C 10 2
private theorem ok_48 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 0), some (tr4 1 1 0), none⟩ 3 false c_48 = true := by decide

private def c_49 : BB4Cert := C 6 6
private theorem ok_49 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 1), some (tr4 1 1 0), none⟩ 3 false c_49 = true := by decide

private def c_50 : BB4Cert := H 14
private theorem ok_50 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 1 0), none⟩ 3 false c_50 = true := by decide

private def c_51 : BB4Cert := H 12
private theorem ok_51 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), some (tr4 1 1 3), some (tr4 1 1 0), none⟩ 3 false c_51 = true := by decide

private def c_52 : BB4Cert := N 11 [c_36, c_37, c_38, c_39, c_40, c_41, c_42, c_43, c_44, c_45, c_46, c_47, c_48, c_49, c_50, c_51]
private theorem ok_52 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_52 = true := by
  unfold c_52
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_36 (verifyBB4Children_cons ok_37 (verifyBB4Children_cons ok_38 (verifyBB4Children_cons ok_39 (verifyBB4Children_cons ok_40 (verifyBB4Children_cons ok_41 (verifyBB4Children_cons ok_42 (verifyBB4Children_cons ok_43 (verifyBB4Children_cons ok_44 (verifyBB4Children_cons ok_45 (verifyBB4Children_cons ok_46 (verifyBB4Children_cons ok_47 (verifyBB4Children_cons ok_48 (verifyBB4Children_cons ok_49 (verifyBB4Children_cons ok_50 (verifyBB4Children_cons ok_51 (verifyBB4Children_nil)))))))))))))))))

private def c_53 : BB4Cert := N 12 [G ⟨3, [0, 1, 3, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 2), (0, 1, 5), (0, 3, 1), (0, 3, 5), (0, 7, 0), (0, 7, 1), (0, 7, 2), (0, 7, 4), (0, 7, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 3, 1), (1, 3, 5), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 4), (1, 7, 5), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (2, 6, 0), (2, 6, 2), (2, 6, 4), (2, 7, 3), (3, 0, 4), (3, 3, 0), (3, 3, 4), (3, 7, 0), (3, 7, 4)]⟩, R 3 11 1, L 14 6 1, H 13, H 15, R 6 7 0, R 7 7 1, H 13, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 6), (0, 1, 7), (0, 3, 1), (0, 3, 2), (0, 3, 5), (0, 3, 6), (0, 3, 7), (0, 7, 0), (0, 7, 1), (0, 7, 2), (0, 7, 4), (0, 7, 5), (0, 7, 6), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 4), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 5), (1, 3, 7), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 7, 5), (1, 7, 6), (1, 7, 7), (2, 0, 2), (2, 0, 6), (2, 0, 7), (2, 1, 3), (2, 1, 7), (2, 2, 1), (2, 2, 3), (2, 2, 5), (2, 2, 7), (2, 3, 3), (2, 3, 7), (2, 6, 0), (2, 6, 1), (2, 6, 2), (2, 6, 3), (2, 6, 4), (2, 6, 5), (2, 6, 6), (2, 6, 7), (2, 7, 3), (2, 7, 7), (3, 0, 4), (3, 3, 0), (3, 3, 4), (3, 7, 0), (3, 7, 4)]⟩, L 10 16 1, H 21, H 13, C 11 2, R 6 7 0, H 15, H 13]
private theorem ok_53 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_53 = true := by decide

private def c_54 : BB4Cert := N 11 [L 10 12 1, G ⟨3, [0, 1, 3, 5, 6], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 2), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 2), (0, 5, 4), (0, 5, 5), (1, 0, 4), (1, 1, 0), (1, 1, 4), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 4), (1, 3, 5), (2, 0, 2), (2, 0, 3), (2, 6, 3), (3, 0, 4), (3, 6, 0), (3, 6, 2), (3, 6, 4)]⟩, H 13, R 4 8 0, R 2 10 2, R 6 6 0, R 7 7 0, H 12, H 14, L 10 14 1, H 13, H 15, C 10 2, R 6 6 0, H 14, H 12]
private theorem ok_54 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_54 = true := by decide

private def c_55 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, L 7 6 1, L 4 5 3, L 2 7 1, L 2 10 1, C 9 7, H 9, L 2 9 1, L 0 10 2, L 3 6 2, L 7 3 1, C 7 2, L 2 8 1, H 12, H 9]
private theorem ok_55 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_55 = true := by decide

private def c_56 : BB4Cert := L 0 10 2
private theorem ok_56 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_56 = true := by decide

private def c_57 : BB4Cert := N 7 [L 2 6 1, L 3 6 2, L 8 6 1, H 8, H 10, H 10, R 7 7 0, H 8, L 2 6 1, L 3 6 2, L 3 6 2, H 8, C 7 2, C 6 2, H 10, H 8]
private theorem ok_57 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_57 = true := by decide

private def c_58 : BB4Cert := N 7 [L 2 6 1, H 11, H 8, H 13, C 2 12, H 11, H 8, H 13, L 2 6 1, H 11, H 8, H 11, H 9, C 6 2, H 8, H 13]
private theorem ok_58 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_58 = true := by decide

private def c_59 : BB4Cert := N 10 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 0)]⟩, R 5 7 0, L 12 6 1, H 11, H 13, R 6 5 0, R 7 7 1, H 11, L 9 13 1, L 9 24 1, L 9 8 1, H 11, C 9 2, R 6 5 0, H 13, H 11]
private theorem ok_59 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_59 = true := by decide

private def c_60 : BB4Cert := N 9 [L 2 8 2, L 1 10 1, L 10 6 1, H 10, H 12, H 14, R 7 7 2, H 10, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 0)]⟩, C 6 6, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 3, 1), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 0)]⟩, H 10, C 8 2, C 6 4, H 12, H 10]
private theorem ok_60 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_60 = true := by decide

private def c_61 : BB4Cert := N 8 [H 10, C 0 16, H 9, H 15, R 5 9 0, H 13, H 14, H 13, H 10, H 10, H 9, H 13, H 12, H 11, C 7 2, H 13]
private theorem ok_61 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_61 = true := by decide

private def c_62 : BB4Cert := N 11 [L 10 10 1, C 10 4, L 14 6 1, H 12, H 14, R 6 6 0, R 7 7 0, H 12, H 19, H 13, H 19, H 12, C 10 2, R 6 6 0, H 14, H 12]
private theorem ok_62 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_62 = true := by decide

private def c_63 : BB4Cert := N 6 [c_31, c_32, c_33, c_34, c_35, c_52, c_53, c_54, c_55, c_56, c_57, c_58, c_59, c_60, c_61, c_62]
private theorem ok_63 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_63 = true := by
  unfold c_63
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_31 (verifyBB4Children_cons ok_32 (verifyBB4Children_cons ok_33 (verifyBB4Children_cons ok_34 (verifyBB4Children_cons ok_35 (verifyBB4Children_cons ok_52 (verifyBB4Children_cons ok_53 (verifyBB4Children_cons ok_54 (verifyBB4Children_cons ok_55 (verifyBB4Children_cons ok_56 (verifyBB4Children_cons ok_57 (verifyBB4Children_cons ok_58 (verifyBB4Children_cons ok_59 (verifyBB4Children_cons ok_60 (verifyBB4Children_cons ok_61 (verifyBB4Children_cons ok_62 (verifyBB4Children_nil)))))))))))))))))

private def c_64 : BB4Cert := L 1 4 1
private theorem ok_64 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_64 = true := by decide

private def c_65 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 3 4 1, L 4 3 2, N 8 [C 2 7, C 0 11, H 9, C 0 10, C 5 7, H 13, C 5 11, R 0 12 2, L 2 7 1, L 0 11 2, H 9, C 2 8, H 12, H 11, C 5 9, R 5 10 1], L 0 8 2, C 3 4, N 8 [C 2 7, H 9, C 11 3, C 9 3, C 5 7, H 14, R 10 3 0, R 9 3 0, L 2 7 1, H 9, L 3 7 2, C 10 3, C 11 2, H 12, R 9 3 1, R 9 3 0], N 8 [L 2 7 1, L 0 11 2, H 9, L 6 3 1, R 5 9 2, H 13, L 2 11 1, H 10, L 2 7 1, L 0 11 2, H 9, L 6 3 1, H 14, H 11, L 2 9 1, H 10], L 0 8 2, L 3 4 1, N 8 [L 2 7 1, H 9, L 3 7 1, L 6 3 1, H 10, H 14, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 2, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 9 5 0, L 2 7 1, H 9, L 3 7 1, L 6 3 1, H 10, H 12, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, L 15 5 1], N 8 [H 10, C 0 12, H 9, H 13, R 5 7 1, H 13, H 16, H 15, H 10, L 0 12 2, H 9, H 11, H 12, H 11, H 14, H 15], L 1 6 1, C 5 2, N 8 [L 0 11 2, H 9, R 12 3 0, R 9 3 0, R 5 7 1, H 14, R 10 3 0, R 9 3 0, H 12, H 9, L 3 8 2, R 10 3 0, C 11 2, H 12, R 9 3 1, R 9 3 0]]
private theorem ok_65 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 2), none⟩ 3 false c_65 = true := by decide

private def c_66 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 1), (2, 3, 3), (3, 0, 0), (3, 1, 0), (3, 1, 2), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, C 4 5, C 2 7, H 9, R 11 1 0, C 0 10, H 10, L 0 10 2, L 3 6 2, L 2 9 1, C 7 2, H 9, C 2 10, C 2 8]
private theorem ok_66 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 0 0 0)⟩ 3 false c_66 = true := by decide

private def c_67 : BB4Cert := N 7 [C 2 6, C 0 10, H 8, C 0 10, L 0 14 2, H 12, R 9 1 0, R 8 1 0, L 2 6 1, L 0 10 2, H 8, L 0 10 2, H 11, H 10, C 0 14, R 8 1 0]
private theorem ok_67 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 0 0 1)⟩ 3 false c_67 = true := by decide

private def c_68 : BB4Cert := N 7 [C 2 6, H 8, R 10 1 0, R 10 1 0, L 6 18 2, H 13, R 9 1 0, R 8 1 0, L 2 6 1, H 8, L 3 6 2, L 15 3 1, C 10 2, H 11, R 14 1 0, R 8 1 0]
private theorem ok_68 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 0 0 2)⟩ 3 false c_68 = true := by decide

private def c_69 : BB4Cert := R 9 1 0
private theorem ok_69 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 0 0 3)⟩ 3 false c_69 = true := by decide

private def c_70 : BB4Cert := N 13 [C 2 17, C 1 14, H 14, R 0 15 2, R 7 7 2, H 18, R 15 1 0, R 14 1 0, L 9 15 1, H 26, H 14, R 2 13 2, H 17, H 16, R 6 9 1, R 14 1 0]
private theorem ok_70 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 0 1 0)⟩ 3 false c_70 = true := by decide

private def c_71 : BB4Cert := N 11 [L 2 10 2, H 12, G ⟨3, [0, 1, 3, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (1, 1, 0), (1, 1, 4), (1, 6, 0), (1, 6, 2), (1, 6, 4), (1, 7, 0), (1, 7, 2), (1, 7, 4), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 5), (2, 1, 1), (2, 1, 3), (2, 1, 5), (2, 3, 1), (2, 3, 3), (2, 3, 5), (2, 7, 1), (2, 7, 3), (2, 7, 5), (3, 0, 0), (3, 0, 4), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 4), (3, 3, 5), (3, 7, 0), (3, 7, 1), (3, 7, 2), (3, 7, 4), (3, 7, 5)]⟩, L 0 14 2, L 0 16 2, H 12, R 14 1 0, L 0 20 2, H 17, H 12, H 17, H 13, C 10 2, H 12, C 6 8, C 6 6]
private theorem ok_71 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 0 1 1)⟩ 3 false c_71 = true := by decide

private def c_72 : BB4Cert := R 8 1 0
private theorem ok_72 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 0 1 2)⟩ 3 false c_72 = true := by decide

private def c_73 : BB4Cert := R 7 1 0
private theorem ok_73 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 0 1 3)⟩ 3 false c_73 = true := by decide

private def c_74 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 1), (2, 3, 3), (3, 0, 0), (3, 1, 0), (3, 1, 2), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, L 4 5 3, L 2 7 1, H 9, R 12 1 0, H 11, H 10, L 0 10 2, L 3 6 2, L 2 9 1, C 7 2, H 9, C 6 6, L 2 8 1]
private theorem ok_74 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 1 0 0)⟩ 3 false c_74 = true := by decide

private def c_75 : BB4Cert := N 7 [L 2 6 1, L 0 10 2, H 8, L 0 10 2, L 0 12 2, L 0 16 2, H 8, L 1 8 1, L 2 6 1, L 0 10 2, H 8, L 0 10 2, H 9, H 11, H 8, C 6 2]
private theorem ok_75 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 1 0 1)⟩ 3 false c_75 = true := by decide

private def c_76 : BB4Cert := N 7 [L 2 6 1, H 8, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 1), (2, 1, 3), (2, 3, 1), (2, 3, 3), (3, 0, 0), (3, 1, 0), (3, 1, 2), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, L 3 6 2, L 3 8 2, H 8, R 10 1 0, L 3 8 2, L 2 6 1, H 8, L 3 6 2, L 3 6 2, C 7 2, H 8, C 6 4, C 6 2]
private theorem ok_76 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 1 0 2)⟩ 3 false c_76 = true := by decide

private def c_77 : BB4Cert := L 7 3 1
private theorem ok_77 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 1 0 3)⟩ 3 false c_77 = true := by decide

private def c_78 : BB4Cert := N 10 [H 21, H 11, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 5)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (6, 6), (6, 6), (9, 8), (6, 6), (9, 8)], [(0, 0, 0), (0, 0, 1), (0, 4, 0), (0, 4, 1), (0, 5, 0), (0, 5, 1), (1, 1, 0), (1, 5, 0), (2, 0, 2), (2, 0, 8), (2, 0, 9), (2, 1, 5), (2, 1, 8), (2, 3, 3), (2, 3, 5), (2, 3, 8), (2, 4, 3), (2, 4, 5), (2, 4, 8), (2, 5, 3), (2, 5, 5), (2, 5, 8), (3, 0, 4), (3, 0, 9), (3, 1, 2), (3, 1, 7), (3, 1, 9), (3, 3, 1), (3, 3, 4), (3, 3, 7), (3, 3, 9), (3, 4, 2), (3, 4, 4), (3, 4, 7), (3, 4, 9), (3, 5, 1), (3, 5, 2), (3, 5, 4), (3, 5, 7), (3, 5, 9)]⟩, H 13, H 15, H 11, R 13 1 0, R 6 5 0, H 14, H 11, L 9 8 1, L 11 7 2, C 9 2, H 11, R 6 7 0, R 6 5 0]
private theorem ok_78 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 1 1 0)⟩ 3 false c_78 = true := by decide

private def c_79 : BB4Cert := N 9 [L 2 8 2, H 10, G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 3, 1), (0, 3, 5), (0, 7, 1), (0, 7, 5), (1, 1, 0), (1, 1, 4), (1, 7, 0), (1, 7, 2), (1, 7, 4), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 5), (2, 1, 1), (2, 1, 3), (2, 1, 5), (2, 3, 1), (2, 3, 3), (2, 3, 5), (2, 7, 1), (2, 7, 3), (2, 7, 5), (3, 0, 0), (3, 0, 4), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 4), (3, 3, 5), (3, 7, 0), (3, 7, 1), (3, 7, 2), (3, 7, 4), (3, 7, 5)]⟩, L 1 10 1, L 1 12 1, H 10, R 12 1 0, L 1 14 1, H 15, H 10, H 15, H 11, C 8 2, H 10, C 6 6, C 6 4]
private theorem ok_79 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 1 1 1)⟩ 3 false c_79 = true := by decide

private def c_80 : BB4Cert := C 6 2
private theorem ok_80 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 1 1 2)⟩ 3 false c_80 = true := by decide

private def c_81 : BB4Cert := R 7 1 0
private theorem ok_81 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), some (tr4 1 1 3)⟩ 3 false c_81 = true := by decide

private def c_82 : BB4Cert := N 6 [c_66, c_67, c_68, c_69, c_70, c_71, c_72, c_73, c_74, c_75, c_76, c_77, c_78, c_79, c_80, c_81]
private theorem ok_82 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, some (tr4 1 1 3), none⟩ 3 false c_82 = true := by
  unfold c_82
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_66 (verifyBB4Children_cons ok_67 (verifyBB4Children_cons ok_68 (verifyBB4Children_cons ok_69 (verifyBB4Children_cons ok_70 (verifyBB4Children_cons ok_71 (verifyBB4Children_cons ok_72 (verifyBB4Children_cons ok_73 (verifyBB4Children_cons ok_74 (verifyBB4Children_cons ok_75 (verifyBB4Children_cons ok_76 (verifyBB4Children_cons ok_77 (verifyBB4Children_cons ok_78 (verifyBB4Children_cons ok_79 (verifyBB4Children_cons ok_80 (verifyBB4Children_cons ok_81 (verifyBB4Children_nil)))))))))))))))))

private def c_83 : BB4Cert := N 4 [c_3, c_4, c_5, c_6, c_23, c_24, c_25, c_26, c_27, c_28, c_29, c_30, c_63, c_64, c_65, c_82]
private theorem ok_83 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 0 3), none, none, none⟩ 3 false c_83 = true := by
  unfold c_83
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_23 (verifyBB4Children_cons ok_24 (verifyBB4Children_cons ok_25 (verifyBB4Children_cons ok_26 (verifyBB4Children_cons ok_27 (verifyBB4Children_cons ok_28 (verifyBB4Children_cons ok_29 (verifyBB4Children_cons ok_30 (verifyBB4Children_cons ok_63 (verifyBB4Children_cons ok_64 (verifyBB4Children_cons ok_65 (verifyBB4Children_cons ok_82 (verifyBB4Children_nil)))))))))))))))))

private def c_84 : BB4Cert := C 2 2
private theorem ok_84 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 0), none, none, none⟩ 2 false c_84 = true := by decide

private def c_85 : BB4Cert := C 0 5
private theorem ok_85 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 0 1 1), none, none, none⟩ 2 false c_85 = true := by decide

private def c_86 : BB4Cert := C 0 6
private theorem ok_86 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 0 1 1), none, none, none⟩ 2 false c_86 = true := by decide

private def c_87 : BB4Cert := C 0 7
private theorem ok_87 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 0 1 1), none, none, none⟩ 2 false c_87 = true := by decide

private def c_88 : BB4Cert := N 5 [C 0 6, C 0 7, C 0 8, C 5 1, C 0 6, C 0 7, C 0 8, C 5 1, N 8 [C 0 9, C 0 10, C 0 11, C 5 4, C 0 9, C 0 10, C 0 11, C 5 4, C 6 3, L 0 10 2, C 3 6, L 5 4 1, H 12, C 1 8, H 14, L 2 8 1], L 0 7 2, C 3 3, L 5 1 1, N 9 [L 0 10 2, L 0 11 2, L 0 12 2, H 13, C 2 8, C 4 6, C 0 13, H 10, H 12, L 0 11 2, H 15, L 8 3 1, C 8 2, H 11, R 6 7 1, H 10], C 1 5, N 11 [L 0 12 2, L 0 13 2, L 0 14 2, H 22, C 2 10, C 4 8, C 0 15, H 12, H 14, L 0 13 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 2), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 1, 0), (3, 2, 0), (3, 3, 0)]⟩, H 14, C 10 2, H 13, R 6 7 1, H 12], R 5 1 0]
private theorem ok_88 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 0 1 1), none, none, none⟩ 3 false c_88 = true := by decide

private def c_89 : BB4Cert := C 0 5
private theorem ok_89 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 0 1 1), none, none, none⟩ 2 false c_89 = true := by decide

private def c_90 : BB4Cert := C 0 6
private theorem ok_90 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 0 1 1), none, none, none⟩ 2 false c_90 = true := by decide

private def c_91 : BB4Cert := C 0 7
private theorem ok_91 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 0 1 1), none, none, none⟩ 2 false c_91 = true := by decide

private def c_92 : BB4Cert := N 5 [C 0 6, C 0 7, C 0 8, C 5 1, C 0 6, C 0 7, C 0 8, C 5 1, R 4 3 0, L 0 7 2, C 3 3, L 5 1 1, N 9 [C 8 8, G ⟨3, [0, 1, 3, 5, 6], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 4), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 2), (0, 5, 4), (0, 5, 5), (1, 0, 1), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 4), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 4), (1, 3, 5), (2, 0, 2), (2, 0, 3), (2, 6, 3), (3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 6, 0), (3, 6, 2), (3, 6, 4)]⟩, C 8 10, R 4 8 0, C 2 8, C 4 6, C 0 13, H 10, H 12, L 8 9 1, H 12, L 8 3 1, C 8 2, R 4 6 0, R 6 7 1, H 10], C 1 5, N 11 [C 2 17, G ⟨3, [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 2, 0), (0, 2, 1), (0, 4, 0), (0, 4, 1), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 0, 1), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 4), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 2), (1, 3, 4), (1, 4, 1), (1, 4, 4), (1, 4, 5), (1, 5, 0), (1, 5, 4), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 4), (2, 1, 5), (2, 2, 2), (2, 2, 3), (2, 4, 2), (2, 4, 3), (2, 5, 2), (3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 4, 0), (3, 4, 2), (3, 4, 4)]⟩, C 0 24, R 3 10 0, C 2 10, C 4 8, C 0 15, H 12, H 14, H 21, H 14, H 14, C 10 2, R 4 8 0, R 6 7 1, H 12], R 5 1 0]
private theorem ok_92 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 0 1 1), none, none, none⟩ 3 false c_92 = true := by decide

private def c_93 : BB4Cert := L 2 5 1
private theorem ok_93 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 0 1 1), none, none, none⟩ 2 false c_93 = true := by decide

private def c_94 : BB4Cert := L 0 6 2
private theorem ok_94 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 0 1 1), none, none, none⟩ 2 false c_94 = true := by decide

private def c_95 : BB4Cert := C 3 2
private theorem ok_95 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 0 1 1), none, none, none⟩ 2 false c_95 = true := by decide

private def c_96 : BB4Cert := N 5 [L 0 6 2, L 0 7 2, L 0 8 2, L 5 1 1, C 2 4, C 4 2, N 6 [C 0 7, C 0 8, C 0 9, C 0 10, C 0 7, C 0 8, C 0 9, C 0 10, H 9, L 0 8 2, C 3 4, C 5 2, C 9 2, C 1 6, R 6 7 0, R 0 10 1], N 6 [C 0 7, C 0 8, C 0 9, C 7 1, C 0 7, C 0 8, C 0 9, C 7 1, L 6 3 1, L 0 8 2, C 3 4, C 5 2, H 10, C 1 6, H 12, R 7 1 0], N 8 [L 0 9 2, L 0 10 2, L 0 11 2, L 5 4 1, L 2 7 1, L 4 5 1, H 9, C 9 5, L 6 3 2, L 0 10 2, L 3 6 2, L 5 4 1, H 10, C 7 2, H 9, H 13], L 0 7 2, L 3 3 2, L 5 1 1, N 7 [L 0 8 2, L 0 9 2, L 0 10 2, H 11, C 2 6, C 4 4, C 0 11, H 8, H 10, L 0 9 2, L 3 5 2, L 5 3 2, C 6 2, H 9, R 6 7 1, H 8], N 7 [L 0 8 2, L 0 9 2, L 0 10 2, L 1 8 1, C 2 6, C 4 4, H 8, C 1 9, L 6 3 1, L 0 9 2, L 3 5 2, L 5 3 2, H 9, C 6 2, H 8, H 12], N 6 [C 2 5, C 4 3, C 0 10, H 7, R 0 7 1, C 4 8, R 0 9 1, H 14, L 2 5 1, L 4 3 1, L 3 5 2, H 7, C 9 2, H 11, R 6 7 0, H 14], N 6 [C 2 5, C 4 3, H 7, R 8 1 0, R 0 7 1, H 11, R 0 9 1, R 7 1 0, L 2 5 1, L 4 3 1, H 7, L 5 3 2, H 10, H 9, H 12, R 7 1 0]]
private theorem ok_96 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 0 1 1), none, none, none⟩ 3 false c_96 = true := by decide

private def c_97 : BB4Cert := N 8 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, L 0 10 3, L 0 26 4, N 9 [L 0 10 3, L 0 11 3, L 0 12 3, L 9 1 1, H 16, H 22, C 3 7, H 11, H 18, H 24, H 18, L 9 1 1, H 16, H 20, R 3 7 0, H 11], C 2 7, C 4 5, C 0 12, N 9 [C 0 10, C 0 11, C 0 12, H 10, C 0 10, C 0 11, C 0 12, H 10, R 4 7 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, C 3 7, H 10, C 5 5, C 1 9, C 5 7, H 10], L 7 9 1, L 7 16 1, C 7 4, N 9 [H 19, L 0 11 3, H 21, L 9 1 1, C 7 6, C 7 4, C 8 2, H 10, H 14, H 20, L 7 5 1, L 9 1 1, L 7 3 1, H 13, H 11, H 10], C 7 2, R 4 5 0, R 5 7 1, N 9 [C 2 8, C 4 6, H 11, H 11, R 0 10 1, C 5 6, R 0 12 1, H 10, C 7 6, C 7 4, C 8 2, H 11, R 5 5 1, C 6 4, R 5 7 1, H 10]]
private theorem ok_97 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 0 1 1), none, none, none⟩ 2 false c_97 = true := by decide

private def c_98 : BB4Cert := C 1 4
private theorem ok_98 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 0 1 1), none, none, none⟩ 2 false c_98 = true := by decide

private def c_99 : BB4Cert := N 10 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, L 0 12 3, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, N 11 [L 0 12 3, L 0 13 3, L 0 14 3, L 11 1 1, H 20, G ⟨3, [0, 1, 2, 3, 5], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 0, 1), (1, 0, 2), (1, 0, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 2), (1, 3, 4), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 1, 4), (2, 2, 3), (2, 5, 0), (2, 5, 2), (2, 5, 4), (3, 0, 4), (3, 1, 4), (3, 5, 4)]⟩, C 3 9, H 13, H 31, H 31, G ⟨3, [0, 1, 2, 3, 5], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 0, 1), (1, 0, 5), (1, 1, 0), (1, 1, 4), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 2), (1, 3, 4), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 1, 4), (2, 2, 3), (2, 5, 0), (2, 5, 2), (2, 5, 4), (3, 0, 4), (3, 1, 4), (3, 5, 4)]⟩, L 11 1 1, H 20, G ⟨3, [0, 1, 2, 3, 5], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 0, 1), (1, 0, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 2), (1, 3, 4), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 1, 4), (2, 2, 3), (2, 5, 0), (2, 5, 2), (2, 5, 4), (3, 0, 4), (3, 1, 4), (3, 5, 4)]⟩, R 3 9 0, H 13], C 2 9, C 4 7, C 0 14, N 11 [C 0 12, C 0 13, C 0 14, H 12, C 0 12, C 0 13, C 0 14, H 12, R 4 9 0, G ⟨3, [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 2, 4), (0, 2, 5), (0, 4, 1), (0, 4, 4), (0, 4, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 0, 1), (1, 0, 2), (1, 0, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 2), (1, 3, 4), (1, 4, 1), (1, 4, 2), (1, 4, 5), (1, 5, 2), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 2), (2, 1, 4), (2, 2, 2), (2, 2, 3), (2, 4, 2), (2, 4, 3), (2, 5, 0), (2, 5, 2), (2, 5, 4), (3, 0, 1), (3, 0, 5), (3, 4, 1), (3, 4, 5)]⟩, C 3 9, H 12, C 7 5, C 1 11, C 5 7, H 12], L 9 5 1, C 18 2, C 10 4, N 11 [H 20, L 0 13 3, H 22, L 11 1 1, H 16, H 14, C 10 2, H 12, H 15, H 21, H 15, L 11 1 1, L 9 3 1, H 14, H 13, H 12], C 9 2, R 4 7 0, R 5 7 1, N 11 [C 2 10, C 4 8, H 13, H 13, R 0 12 1, C 6 6, R 0 14 1, H 12, H 16, H 14, C 10 2, H 13, R 7 5 1, C 8 4, R 5 7 1, H 12]]
private theorem ok_99 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 0 1 1), none, none, none⟩ 2 false c_99 = true := by decide

private def c_100 : BB4Cert := N 5 [C 2 4, C 4 2, N 6 [C 0 7, C 0 8, C 0 9, C 0 10, C 0 7, C 0 8, C 0 9, C 0 10, H 14, L 0 8 2, C 3 4, L 0 10 2, C 9 2, C 1 6, R 6 7 0, C 5 2], N 6 [C 0 7, C 0 8, C 0 9, C 7 1, C 0 7, C 0 8, C 0 9, C 7 1, C 10 4, L 0 8 2, C 3 4, L 7 1 1, H 10, C 1 6, H 12, C 5 2], R 0 6 1, N 10 [G ⟨3, [0, 1, 2, 3, 5], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 0, 1), (1, 0, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 2), (1, 3, 4), (2, 0, 2), (2, 0, 3), (2, 2, 3), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 5, 0), (3, 5, 2), (3, 5, 4)]⟩, L 0 12 3, G ⟨3, [0, 1, 2, 3, 5], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 0, 1), (1, 0, 2), (1, 0, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 2), (1, 3, 4), (2, 0, 2), (2, 0, 3), (2, 0, 4), (2, 1, 4), (2, 2, 3), (2, 5, 4), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 5, 0), (3, 5, 2), (3, 5, 4)]⟩, G ⟨3, [0, 1, 2, 3, 5], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 0, 1), (1, 0, 2), (1, 0, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 2), (1, 3, 4), (2, 0, 2), (2, 0, 3), (2, 2, 3), (3, 0, 4), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 5, 0), (3, 5, 2), (3, 5, 4)]⟩, C 2 9, C 4 7, C 0 14, H 11, H 13, H 19, H 13, H 13, C 9 2, R 4 7 0, R 6 7 2, H 11], R 0 8 1, R 5 1 0, N 9 [C 2 8, C 4 6, H 10, H 16, R 0 10 1, H 14, R 0 12 1, H 15, C 6 4, C 8 2, H 10, L 9 6 1, H 13, H 12, H 15, H 12], N 7 [C 2 6, C 4 4, H 8, L 0 11 2, R 0 8 1, H 12, R 0 10 1, H 22, C 6 4, C 6 2, H 8, L 0 11 2, H 11, H 10, H 13, R 5 3 1], N 6 [L 0 7 2, L 0 8 2, L 0 9 2, L 3 5 3, C 2 5, C 4 3, C 0 10, H 7, H 9, L 0 8 2, H 9, H 10, C 6 2, R 4 3 0, R 6 7 0, H 7], N 6 [L 0 7 2, L 0 8 2, L 0 9 2, L 7 1 1, C 2 5, C 4 3, H 7, L 8 1 1, H 11, L 0 8 2, H 10, L 7 1 1, H 8, R 4 3 0, H 7, R 5 3 1], N 9 [C 8 6, C 8 4, L 0 32 6, H 10, R 2 8 1, R 4 6 0, R 0 13 1, H 10, H 13, H 11, H 13, H 10, C 8 2, R 4 6 0, R 6 7 1, H 10], N 8 [G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 1), (0, 1, 5), (0, 3, 1), (0, 3, 5), (0, 7, 1), (0, 7, 5), (1, 0, 1), (1, 0, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 4), (1, 3, 5), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 4), (1, 7, 5), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (2, 7, 3), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 7, 0), (3, 7, 2), (3, 7, 4)]⟩, L 0 10 3, L 0 26 4, H 20, C 2 7, C 4 5, C 0 12, H 9, H 11, H 17, H 11, H 11, C 7 2, R 4 5 0, R 6 7 2, H 9], N 11 [C 12 9, R 4 11 0, G ⟨3, [0, 1, 3, 5, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (1, 0, 0), (1, 0, 1), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 4), (1, 6, 0), (1, 6, 1), (1, 6, 2), (1, 6, 4), (1, 6, 5), (1, 7, 0), (1, 7, 2), (1, 7, 4), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 5), (2, 1, 1), (2, 1, 3), (2, 1, 5), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 5, 1), (2, 5, 3), (2, 5, 5), (2, 6, 1), (2, 6, 5), (2, 7, 0), (2, 7, 1), (2, 7, 3), (2, 7, 5), (3, 1, 0), (3, 1, 2), (3, 1, 4), (3, 5, 0), (3, 5, 2), (3, 5, 4)]⟩, H 12, R 2 10 1, R 4 8 0, R 0 15 1, H 12, H 15, H 13, H 15, H 12, C 10 2, R 4 8 0, R 6 7 1, H 12], R 5 1 0]
private theorem ok_100 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 0 1 1), none, none, none⟩ 3 false c_100 = true := by decide

private def c_101 : BB4Cert := N 4 [c_85, c_86, c_87, c_88, c_89, c_90, c_91, c_92, c_93, c_94, c_95, c_96, c_97, c_98, c_99, c_100]
private theorem ok_101 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 1), none, none, none⟩ 2 false c_101 = true := by
  unfold c_101
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_85 (verifyBB4Children_cons ok_86 (verifyBB4Children_cons ok_87 (verifyBB4Children_cons ok_88 (verifyBB4Children_cons ok_89 (verifyBB4Children_cons ok_90 (verifyBB4Children_cons ok_91 (verifyBB4Children_cons ok_92 (verifyBB4Children_cons ok_93 (verifyBB4Children_cons ok_94 (verifyBB4Children_cons ok_95 (verifyBB4Children_cons ok_96 (verifyBB4Children_cons ok_97 (verifyBB4Children_cons ok_98 (verifyBB4Children_cons ok_99 (verifyBB4Children_cons ok_100 (verifyBB4Children_nil)))))))))))))))))

private def c_102 : BB4Cert := C 0 5
private theorem ok_102 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 0 0 0), none, none⟩ 2 false c_102 = true := by decide

private def c_103 : BB4Cert := C 0 6
private theorem ok_103 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 0 0 1), none, none⟩ 2 false c_103 = true := by decide

private def c_104 : BB4Cert := C 5 1
private theorem ok_104 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 0 0 2), none, none⟩ 2 false c_104 = true := by decide

private def c_105 : BB4Cert := N 5 [C 0 6, C 0 7, C 6 1, C 5 1, C 0 6, C 0 7, C 6 1, C 5 1, N 7 [C 2 6, C 0 10, C 4 4, H 8, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 0, 5), (2, 0, 6), (2, 1, 2), (2, 1, 6), (2, 2, 1), (2, 2, 3), (2, 2, 5), (2, 5, 2), (2, 5, 6), (3, 0, 0), (3, 0, 4), (3, 1, 0), (3, 1, 4), (3, 5, 0), (3, 5, 4)]⟩, L 4 8 1, R 8 1 0, R 5 3 1, L 2 6 1, L 0 10 2, L 4 4 1, H 8, H 12, L 4 6 1, R 8 1 0, L 4 6 1], L 0 7 2, C 3 3, L 5 1 1, N 12 [C 8 5, C 0 16, H 14, H 13, H 23, H 18, R 13 1 0, R 5 8 1, L 8 5 1, L 0 16 2, H 14, H 13, H 17, H 16, R 13 1 0, H 18], C 1 5, R 6 1 0, R 5 1 0]
private theorem ok_105 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 0 0 3), none, none⟩ 3 false c_105 = true := by decide

private def c_106 : BB4Cert := C 0 5
private theorem ok_106 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 0 1 0), none, none⟩ 2 false c_106 = true := by decide

private def c_107 : BB4Cert := C 0 6
private theorem ok_107 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 0 1 1), none, none⟩ 2 false c_107 = true := by decide

private def c_108 : BB4Cert := C 5 1
private theorem ok_108 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 0 1 2), none, none⟩ 2 false c_108 = true := by decide

private def c_109 : BB4Cert := N 5 [C 0 6, C 0 7, C 6 1, C 5 1, C 0 6, C 0 7, C 6 1, C 5 1, N 7 [C 2 6, C 0 10, C 4 4, H 8, R 0 8 1, H 13, R 8 1 0, R 5 3 1, H 11, L 0 10 2, H 9, H 8, H 12, H 11, R 8 1 0, H 11], L 0 7 2, C 3 3, L 5 1 1, N 10 [C 0 11, C 0 12, C 11 1, C 5 6, C 0 11, C 0 12, C 11 1, C 5 6, H 12, C 8 10, C 3 8, C 8 4, C 6 5, C 1 10, R 11 1 0, R 5 6 0], C 1 5, R 6 1 0, R 5 1 0]
private theorem ok_109 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 0 1 3), none, none⟩ 3 false c_109 = true := by decide

private def c_110 : BB4Cert := N 6 [C 2 5, C 0 9, C 4 3, N 7 [C 0 8, C 0 9, C 8 1, H 8, C 0 8, C 0 9, C 8 1, H 8, C 5 3, L 0 9 2, C 3 5, H 8, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, C 1 7, R 8 1 0, H 8], R 0 7 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, R 7 1 0, N 7 [H 14, C 1 7, R 8 1 0, H 9, R 0 8 1, R 0 9 1, R 8 1 0, R 7 1 0, R 5 3 0, L 1 7 1, R 3 5 0, H 9, H 14, R 1 7 2, R 8 1 0, R 7 1 0], L 2 5 1, L 0 9 2, L 4 3 1, N 7 [L 0 8 2, L 0 9 2, C 3 6, H 8, C 2 6, H 9, C 4 4, H 9, L 5 3 2, L 0 9 2, L 3 5 2, H 8, L 4 5 1, C 6 2, L 2 7 1, H 9], L 9 7 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, R 7 1 0, N 7 [H 12, C 6 2, H 14, H 8, R 0 8 1, H 18, R 8 1 0, R 7 1 0, H 12, H 9, H 14, H 8, H 16, H 16, R 8 1 0, R 7 1 0]]
private theorem ok_110 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 1 0 0), none, none⟩ 2 false c_110 = true := by decide

private def c_111 : BB4Cert := L 0 6 2
private theorem ok_111 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 1 0 1), none, none⟩ 2 false c_111 = true := by decide

private def c_112 : BB4Cert := C 3 2
private theorem ok_112 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 1 0 2), none, none⟩ 2 false c_112 = true := by decide

private def c_113 : BB4Cert := N 5 [L 0 6 2, L 0 7 2, C 3 4, L 5 1 1, C 2 4, N 6 [C 0 7, C 0 8, C 7 1, C 0 9, C 0 7, C 0 8, C 7 1, C 0 9, L 2 7 1, L 0 8 2, C 3 4, C 5 2, C 9 4, C 1 6, R 7 1 0, H 15], C 4 2, N 6 [C 0 7, C 0 8, C 7 1, C 7 1, C 0 7, C 0 8, C 7 1, C 7 1, H 8, L 0 8 2, C 3 4, C 5 2, C 9 4, C 1 6, R 7 1 0, R 7 1 0], N 7 [L 2 6 1, L 0 10 2, L 4 4 1, H 8, L 2 10 1, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 6, 0), (0, 6, 1), (0, 6, 4), (0, 6, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 2, 1), (1, 2, 5), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 6, 1), (1, 6, 5), (1, 7, 1), (1, 7, 5), (2, 0, 1), (2, 0, 2), (2, 0, 5), (2, 1, 2), (2, 2, 1), (2, 2, 5), (2, 4, 2), (2, 5, 2), (2, 6, 1), (2, 6, 5), (2, 7, 1), (2, 7, 5), (3, 0, 2), (3, 1, 2), (3, 4, 2), (3, 5, 2)]⟩, L 2 8 1, H 8, L 2 6 1, L 0 10 2, L 4 4 1, H 8, H 10, H 12, H 9, H 8], L 0 7 2, L 3 3 2, L 5 1 1, L 4 3 1, N 6 [C 2 5, C 0 9, C 4 3, H 7, R 0 7 1, H 28, R 7 1 0, R 1 7 2, L 2 5 1, L 0 9 2, L 4 3 1, H 7, H 11, H 16, R 7 1 0, H 11], N 7 [L 0 8 2, L 0 9 2, C 3 6, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 2, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, C 2 6, H 8, C 4 4, R 10 1 0, H 9, L 0 9 2, L 3 5 2, L 5 3 2, L 4 5 1, H 8, C 6 2, R 10 1 0], N 6 [C 2 5, H 7, C 4 3, R 8 1 0, R 0 7 1, H 14, R 7 1 0, R 7 1 0, L 2 5 1, H 7, L 4 3 1, L 5 3 2, L 9 7 1, H 12, R 7 1 0, R 7 1 0]]
private theorem ok_113 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 1 0 3), none, none⟩ 3 false c_113 = true := by decide

private def c_114 : BB4Cert := C 7 2
private theorem ok_114 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 1 1 0), none, none⟩ 2 false c_114 = true := by decide

private def c_115 : BB4Cert := C 1 4
private theorem ok_115 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 1 1 1), none, none⟩ 2 false c_115 = true := by decide

private def c_116 : BB4Cert := R 5 1 0
private theorem ok_116 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 1 1 2), none, none⟩ 2 false c_116 = true := by decide

private def c_117 : BB4Cert := N 5 [C 2 4, N 6 [C 0 7, C 0 8, C 7 1, C 0 9, C 0 7, C 0 8, C 7 1, C 0 9, H 12, L 0 8 2, C 3 4, L 0 9 2, H 11, C 1 6, R 7 1 0, C 5 2], C 4 2, N 6 [C 0 7, C 0 8, C 7 1, C 7 1, C 0 7, C 0 8, C 7 1, C 7 1, H 8, L 0 8 2, C 3 4, L 7 1 1, R 6 5 0, C 1 6, R 7 1 0, C 5 2], R 0 6 1, N 11 [C 2 10, H 12, C 4 8, C 0 15, R 0 12 1, C 6 6, R 12 1 0, R 0 14 1, C 10 4, H 12, C 10 2, H 14, R 7 5 1, C 8 4, R 12 1 0, R 5 7 1], R 6 1 0, R 5 1 0, N 9 [C 2 8, H 10, C 4 6, H 13, R 0 10 1, C 8 6, R 10 1 0, H 12, C 6 4, H 10, C 8 2, H 13, R 8 5 0, C 8 4, R 10 1 0, R 9 5 1], N 6 [L 0 7 2, L 0 8 2, C 3 5, L 0 9 2, C 2 5, C 0 9, C 4 3, H 7, H 12, L 0 8 2, H 9, L 0 9 2, H 9, H 11, R 4 3 0, H 7], N 7 [C 2 6, H 8, C 4 4, C 3 7, R 0 8 1, C 6 6, R 8 1 0, R 3 6 0, C 6 4, H 8, C 6 2, L 6 5 2, R 6 5 0, C 6 4, R 8 1 0, R 5 3 1], N 6 [L 0 7 2, L 0 8 2, C 3 5, L 7 1 1, C 2 5, H 7, C 4 3, L 8 1 1, H 8, L 0 8 2, C 8 2, L 7 1 1, R 7 5 1, H 7, R 4 3 0, R 5 3 1], N 10 [C 2 12, H 11, R 4 7 0, C 11 7, R 0 11 1, C 6 6, R 11 1 0, R 5 6 0, C 12 4, H 11, C 9 2, L 11 5 1, R 6 5 1, C 7 4, R 11 1 0, R 5 6 0], N 9 [C 2 8, H 10, C 4 6, C 1 11, R 0 10 1, C 6 6, R 10 1 0, R 1 10 2, C 8 4, H 10, C 8 2, H 12, R 6 5 2, C 6 4, R 10 1 0, R 5 5 1], R 6 1 0, R 5 1 0]
private theorem ok_117 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), some (tr4 1 1 3), none, none⟩ 3 false c_117 = true := by decide

private def c_118 : BB4Cert := N 4 [c_102, c_103, c_104, c_105, c_106, c_107, c_108, c_109, c_110, c_111, c_112, c_113, c_114, c_115, c_116, c_117]
private theorem ok_118 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 2), none, none, none⟩ 2 false c_118 = true := by
  unfold c_118
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_102 (verifyBB4Children_cons ok_103 (verifyBB4Children_cons ok_104 (verifyBB4Children_cons ok_105 (verifyBB4Children_cons ok_106 (verifyBB4Children_cons ok_107 (verifyBB4Children_cons ok_108 (verifyBB4Children_cons ok_109 (verifyBB4Children_cons ok_110 (verifyBB4Children_cons ok_111 (verifyBB4Children_cons ok_112 (verifyBB4Children_cons ok_113 (verifyBB4Children_cons ok_114 (verifyBB4Children_cons ok_115 (verifyBB4Children_cons ok_116 (verifyBB4Children_cons ok_117 (verifyBB4Children_nil)))))))))))))))))

private def c_119 : BB4Cert := C 0 5
private theorem ok_119 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 0 0 0)⟩ 3 false c_119 = true := by decide

private def c_120 : BB4Cert := C 0 6
private theorem ok_120 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 0 0 1)⟩ 3 false c_120 = true := by decide

private def c_121 : BB4Cert := N 6 [C 0 7, C 0 8, C 5 2, C 6 1, C 0 7, C 0 8, C 5 2, C 6 1, N 8 [C 2 7, C 0 11, H 9, C 4 5, R 0 9 1, H 13, R 5 4 0, R 6 3 1, L 2 7 1, L 0 11 2, H 9, L 4 5 1, H 12, H 11, R 5 4 0, H 11], L 0 8 2, C 3 4, L 6 1 1, N 10 [H 19, L 0 12 3, C 9 4, H 13, C 2 9, H 11, C 5 7, C 4 7, H 12, H 20, C 9 6, L 9 3 1, C 9 2, H 11, R 5 7 0, R 6 7 0], C 1 6, R 5 2 0, R 6 1 0]
private theorem ok_121 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 0 0 2)⟩ 3 false c_121 = true := by decide

private def c_122 : BB4Cert := N 5 [C 0 6, C 0 7, C 5 2, C 5 1, C 0 6, C 0 7, C 5 2, C 5 1, N 7 [C 2 6, C 0 10, H 8, C 4 4, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (2, 0, 2), (2, 0, 6), (2, 1, 2), (2, 1, 6), (2, 5, 2), (2, 5, 6), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 0, 4), (3, 0, 5), (3, 1, 0), (3, 1, 4), (3, 2, 1), (3, 2, 3), (3, 2, 5), (3, 5, 0), (3, 5, 4)]⟩, H 12, R 5 4 1, R 5 3 1, L 2 6 1, L 0 10 2, H 8, L 4 4 1, H 11, H 10, R 5 4 1, H 10], L 0 7 2, C 3 3, L 5 1 1, N 9 [L 0 10 2, L 0 11 2, C 8 4, H 12, C 2 8, H 10, C 5 7, C 4 6, H 11, L 0 11 2, H 14, L 8 3 1, C 8 2, H 10, R 5 7 0, C 4 7], C 1 5, R 5 2 0, R 5 1 0]
private theorem ok_122 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 0 0 3)⟩ 3 false c_122 = true := by decide

private def c_123 : BB4Cert := C 0 5
private theorem ok_123 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 0 1 0)⟩ 3 false c_123 = true := by decide

private def c_124 : BB4Cert := C 0 6
private theorem ok_124 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 0 1 1)⟩ 3 false c_124 = true := by decide

private def c_125 : BB4Cert := N 6 [C 0 7, C 0 8, C 5 2, C 6 1, C 0 7, C 0 8, C 5 2, C 6 1, N 8 [C 2 7, C 0 11, H 9, C 4 5, R 0 9 1, H 13, R 5 4 0, R 6 3 1, H 12, H 18, H 9, H 10, H 12, H 11, R 5 4 0, H 11], C 3 10, C 3 4, L 6 1 1, N 10 [C 3 13, C 9 10, C 9 4, H 13, C 2 9, H 11, C 5 7, C 4 7, H 12, C 3 23, C 3 11, L 9 3 1, C 9 2, H 11, R 5 7 0, R 4 7 0], C 1 6, R 5 2 0, R 6 1 0]
private theorem ok_125 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 0 1 2)⟩ 3 false c_125 = true := by decide

private def c_126 : BB4Cert := N 5 [C 0 6, C 0 7, C 5 2, C 5 1, C 0 6, C 0 7, C 5 2, C 5 1, N 7 [C 2 6, C 0 10, H 8, C 4 4, R 0 8 1, H 12, R 5 4 1, R 5 3 1, C 4 7, L 0 10 2, H 8, C 4 5, H 11, H 10, R 5 4 1, H 10], L 0 7 2, C 3 3, L 5 1 1, N 9 [C 8 8, H 18, C 8 4, H 12, C 2 8, H 10, C 5 7, C 4 6, H 11, L 8 9 1, C 4 8, L 8 3 1, C 8 2, H 10, R 5 7 0, R 4 6 0], C 1 5, R 5 2 0, R 5 1 0]
private theorem ok_126 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 0 1 3)⟩ 3 false c_126 = true := by decide

private def c_127 : BB4Cert := N 6 [C 2 5, C 0 9, N 7 [C 0 8, C 0 9, H 9, H 8, C 0 8, C 0 9, H 9, H 8, C 5 3, L 0 9 2, C 3 5, H 8, C 10 2, C 1 7, H 9, H 8], C 4 3, R 0 7 1, N 11 [L 0 12 2, L 0 13 2, H 13, H 12, C 2 10, C 0 14, H 14, C 4 8, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, L 0 13 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 3, 0), (0, 3, 1), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, H 12, C 10 2, C 6 6, H 14, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 2, 1), (3, 2, 3), (3, 3, 1), (3, 3, 3)]⟩], N 8 [R 0 9 1, H 13, C 7 2, C 4 7, R 0 9 1, R 0 10 1, R 7 2 0, R 8 1 0, R 5 4 0, H 13, R 3 6 0, H 14, H 12, R 1 8 2, R 7 2 0, R 8 1 0], N 7 [H 11, C 1 7, C 7 2, C 4 5, R 0 8 1, R 0 9 1, R 7 2 0, R 7 1 0, R 5 3 0, L 1 7 1, R 3 5 0, H 22, H 11, R 1 7 2, R 7 2 0, R 7 1 0], L 2 5 1, L 0 9 2, N 7 [L 0 8 2, L 0 9 2, H 9, H 8, C 2 6, C 3 6, H 10, C 4 4, L 5 3 2, L 0 9 2, L 3 5 2, H 8, C 7 2, C 6 2, H 10, L 2 7 1], L 4 3 1, N 10 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 3)]⟩, R 5 7 0, H 13, H 23, R 2 9 1, R 6 5 0, H 13, R 4 7 1, L 9 7 1, L 9 21 1, L 9 7 1, L 9 5 1, C 9 2, R 6 5 0, H 13, L 9 11 1], N 9 [L 0 10 2, L 0 11 2, H 11, H 10, C 2 8, C 1 10, H 12, C 4 6, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 3)]⟩, L 0 11 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 3)]⟩, H 10, C 8 2, C 6 4, H 12, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩], N 8 [H 12, H 11, C 7 2, H 16, R 0 9 1, R 0 10 1, R 7 2 0, R 8 1 0, R 5 4 0, H 11, R 3 6 0, H 16, H 12, R 1 8 2, R 7 2 0, R 8 1 0], N 7 [H 9, C 6 2, H 8, H 16, R 0 8 1, H 12, R 7 2 0, R 7 1 0, H 9, H 11, H 8, H 16, H 11, H 10, R 7 2 0, R 7 1 0]]
private theorem ok_127 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 1 0 0)⟩ 3 false c_127 = true := by decide

private def c_128 : BB4Cert := L 0 6 2
private theorem ok_128 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 1 0 1)⟩ 3 false c_128 = true := by decide

private def c_129 : BB4Cert := C 3 2
private theorem ok_129 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 1 0 2)⟩ 3 false c_129 = true := by decide

private def c_130 : BB4Cert := N 5 [L 0 6 2, L 0 7 2, C 5 2, L 5 1 1, C 2 4, N 6 [C 0 7, C 0 8, C 0 10, C 0 9, C 0 7, C 0 8, C 0 10, C 0 9, L 2 7 1, L 0 8 2, C 3 4, C 5 2, H 10, C 1 6, R 0 10 1, H 12], N 6 [C 0 7, C 0 8, C 7 2, C 7 2, C 0 7, C 0 8, C 7 2, C 7 2, H 8, L 0 8 2, C 3 4, C 5 2, C 9 2, C 1 6, R 7 2 0, R 7 2 0], C 4 2, N 7 [L 2 6 1, L 0 10 2, H 8, L 4 4 1, L 2 10 1, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 6, 0), (0, 6, 1), (0, 6, 4), (0, 6, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 2, 1), (1, 2, 5), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 6, 1), (1, 6, 5), (1, 7, 1), (1, 7, 5), (2, 0, 2), (2, 1, 2), (2, 4, 2), (2, 5, 2), (3, 0, 1), (3, 0, 2), (3, 0, 5), (3, 1, 2), (3, 2, 1), (3, 2, 5), (3, 4, 2), (3, 5, 2), (3, 6, 1), (3, 6, 5), (3, 7, 1), (3, 7, 5)]⟩, H 8, L 2 8 1, L 2 6 1, L 0 10 2, H 8, L 4 4 1, H 9, H 11, H 8, L 4 6 1], L 0 7 2, L 3 3 2, L 5 1 1, N 7 [L 0 8 2, L 0 9 2, C 5 4, H 10, C 2 6, H 8, C 6 7, C 4 4, H 9, L 0 9 2, L 3 5 2, L 5 3 2, C 6 2, H 8, R 6 7 1, L 4 5 1], N 6 [C 2 5, C 0 9, H 7, C 4 3, R 0 7 1, H 11, R 1 8 2, R 1 7 2, L 2 5 1, L 0 9 2, H 7, L 4 3 1, H 10, H 9, R 1 8 2, H 10], N 6 [C 2 5, H 7, R 8 2 0, C 4 3, R 0 7 1, H 12, R 7 2 0, R 7 2 0, L 2 5 1, H 7, L 3 5 2, L 4 3 1, C 9 2, H 10, R 7 2 0, R 7 2 0], L 4 3 1]
private theorem ok_130 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 1 0 3)⟩ 3 false c_130 = true := by decide

private def c_131 : BB4Cert := N 15 [C 7 9, C 0 19, C 2 15, C 11 10, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, C 11 10, H 17, H 16, L 7 9 1, L 9 10 3, C 11 6, C 11 8, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 3)]⟩, C 11 8, H 17, H 16]
private theorem ok_131 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 0 0 0), none, some (tr4 1 1 0)⟩ 3 false c_131 = true := by decide

private def c_132 : BB4Cert := L 0 10 3
private theorem ok_132 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 0 0 1), none, some (tr4 1 1 0)⟩ 3 false c_132 = true := by decide

private def c_133 : BB4Cert := N 10 [H 17, L 0 12 3, C 9 2, L 10 1 1, C 2 9, H 11, C 12 2, C 4 7, H 12, H 18, C 7 6, L 10 1 1, C 7 4, H 11, R 13 2 0, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 4)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (6, 6), (6, 6), (7, 8), (6, 6)], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 3, 0), (0, 3, 1), (0, 4, 0), (0, 4, 1), (1, 1, 0), (1, 3, 0), (1, 4, 0), (2, 0, 2), (2, 0, 3), (2, 0, 4), (2, 0, 5), (2, 0, 7), (2, 0, 8), (2, 1, 3), (2, 1, 5), (2, 1, 8), (2, 3, 3), (2, 3, 5), (2, 3, 8), (2, 4, 3), (2, 4, 5), (2, 4, 8), (3, 0, 1), (3, 0, 2), (3, 0, 4), (3, 0, 7), (3, 1, 1), (3, 1, 2), (3, 1, 4), (3, 1, 7), (3, 3, 1), (3, 3, 2), (3, 3, 4), (3, 3, 7), (3, 4, 1), (3, 4, 2), (3, 4, 4), (3, 4, 7)]⟩]
private theorem ok_133 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 0 0 2), none, some (tr4 1 1 0)⟩ 3 false c_133 = true := by decide

private def c_134 : BB4Cert := N 9 [L 0 10 3, L 0 11 3, C 9 2, L 9 1 1, H 11, H 17, C 3 7, C 4 7, H 11, H 17, H 13, L 9 1 1, H 11, H 15, R 3 7 0, H 18]
private theorem ok_134 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 0 0 3), none, some (tr4 1 1 0)⟩ 3 false c_134 = true := by decide

private def c_135 : BB4Cert := C 2 7
private theorem ok_135 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 0 1 0), none, some (tr4 1 1 0)⟩ 3 false c_135 = true := by decide

private def c_136 : BB4Cert := N 9 [C 0 10, C 0 11, H 11, H 10, C 0 10, C 0 11, H 11, H 10, C 7 8, L 9 10 1, C 3 7, H 10, C 5 5, C 1 9, H 11, H 10]
private theorem ok_136 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 0 1 1), none, some (tr4 1 1 0)⟩ 3 false c_136 = true := by decide

private def c_137 : BB4Cert := N 11 [C 0 12, C 0 13, C 10 2, C 11 1, C 0 12, C 0 13, C 10 2, C 11 1, H 13, H 19, C 3 9, L 11 1 1, C 5 7, C 1 11, R 10 2 0, R 11 1 0]
private theorem ok_137 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 0 1 2), none, some (tr4 1 1 0)⟩ 3 false c_137 = true := by decide

private def c_138 : BB4Cert := C 4 5
private theorem ok_138 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 0 1 3), none, some (tr4 1 1 0)⟩ 3 false c_138 = true := by decide

private def c_139 : BB4Cert := N 10 [C 7 9, L 0 13 3, L 8 3 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 1, 1), (3, 3, 1)]⟩, R 2 9 1, R 0 13 1, H 15, R 4 7 1, L 7 7 1, L 10 10 1, L 8 3 1, L 7 5 1, L 7 9 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 3)]⟩, L 7 5 1, L 14 7 1]
private theorem ok_139 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_139 = true := by decide

private def c_140 : BB4Cert := N 16 [L 7 10 1, L 0 20 3, H 20, C 14 12, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, L 6 12 1, G ⟨4, [0, 1, 3, 6, 11, 13], [0, 1, 2, 3, 6, 10, 11, 12, 13], [(0, 0, 0), (0, 0, 1), (0, 0, 12), (0, 0, 13), (0, 1, 0), (0, 1, 1), (0, 1, 6), (0, 1, 13), (0, 13, 0), (0, 13, 1), (0, 13, 6), (0, 13, 13), (1, 0, 6), (1, 1, 0), (1, 1, 6), (1, 3, 0), (1, 3, 3), (1, 3, 6), (1, 3, 11), (1, 11, 0), (1, 11, 3), (1, 11, 6), (1, 11, 11), (2, 0, 2), (2, 0, 3), (2, 0, 10), (2, 0, 11), (2, 6, 3), (2, 6, 11), (3, 0, 1), (3, 0, 13), (3, 6, 1), (3, 6, 13)]⟩, L 7 10 1, L 9 10 2, L 7 14 1, H 21, L 7 16 1, C 16 6, C 16 2, C 20 4]
private theorem ok_140 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 1 0 1), none, some (tr4 1 1 0)⟩ 3 false c_140 = true := by decide

private def c_141 : BB4Cert := C 7 4
private theorem ok_141 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 1 0 2), none, some (tr4 1 1 0)⟩ 3 false c_141 = true := by decide

private def c_142 : BB4Cert := N 9 [H 16, L 0 11 3, C 9 2, L 9 1 1, C 7 6, H 10, C 8 2, C 7 4, H 11, H 17, L 7 5 1, L 9 1 1, L 7 3 1, H 10, L 7 5 1, L 7 7 1]
private theorem ok_142 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 1 0 3), none, some (tr4 1 1 0)⟩ 3 false c_142 = true := by decide

private def c_143 : BB4Cert := C 7 2
private theorem ok_143 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 1 1 0), none, some (tr4 1 1 0)⟩ 3 false c_143 = true := by decide

private def c_144 : BB4Cert := N 9 [C 2 8, C 0 12, C 1 10, C 4 6, R 0 10 1, C 5 6, H 11, H 10, C 7 6, L 9 10 1, C 8 2, C 7 4, R 5 5 1, C 6 4, H 11, H 10]
private theorem ok_144 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 1 1 1), none, some (tr4 1 1 0)⟩ 3 false c_144 = true := by decide

private def c_145 : BB4Cert := N 11 [R 5 7 1, C 6 6, C 10 2, R 4 9 0, R 0 12 1, R 0 13 1, R 10 2 0, R 11 1 0, H 13, R 3 13 0, R 3 9 0, R 8 8 0, R 5 7 1, R 1 11 2, R 10 2 0, R 11 1 0]
private theorem ok_145 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 1 1 2), none, some (tr4 1 1 0)⟩ 3 false c_145 = true := by decide

private def c_146 : BB4Cert := R 4 5 0
private theorem ok_146 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), some (tr4 1 1 3), none, some (tr4 1 1 0)⟩ 3 false c_146 = true := by decide

private def c_147 : BB4Cert := N 8 [c_131, c_132, c_133, c_134, c_135, c_136, c_137, c_138, c_139, c_140, c_141, c_142, c_143, c_144, c_145, c_146]
private theorem ok_147 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 1 1 0)⟩ 3 false c_147 = true := by
  unfold c_147
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_131 (verifyBB4Children_cons ok_132 (verifyBB4Children_cons ok_133 (verifyBB4Children_cons ok_134 (verifyBB4Children_cons ok_135 (verifyBB4Children_cons ok_136 (verifyBB4Children_cons ok_137 (verifyBB4Children_cons ok_138 (verifyBB4Children_cons ok_139 (verifyBB4Children_cons ok_140 (verifyBB4Children_cons ok_141 (verifyBB4Children_cons ok_142 (verifyBB4Children_cons ok_143 (verifyBB4Children_cons ok_144 (verifyBB4Children_cons ok_145 (verifyBB4Children_cons ok_146 (verifyBB4Children_nil)))))))))))))))))

private def c_148 : BB4Cert := C 1 4
private theorem ok_148 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 1 1 1)⟩ 3 false c_148 = true := by decide

private def c_149 : BB4Cert := N 6 [N 10 [G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 2), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, L 0 12 3, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, L 0 12 3, C 2 9, H 11, C 0 14, C 4 7, H 12, H 20, C 10 4, C 18 2, C 9 2, H 11, R 5 7 1, R 4 7 0], C 1 6, C 5 2, C 4 4, R 0 7 1, R 0 8 1, R 5 2 0, R 6 1 0, N 8 [H 10, C 0 12, H 9, R 4 5 0, R 0 9 1, H 13, R 5 4 0, R 6 3 1, H 10, H 19, H 9, H 10, H 12, H 11, R 5 4 0, H 11], R 3 8 0, R 3 4 0, N 9 [R 3 10 0, H 10, L 12 1 1, R 3 8 0, R 2 8 1, H 10, G ⟨2, [0, 1, 2], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 2, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3)]⟩, R 4 6 0, C 8 4, H 10, C 8 4, C 8 2, C 9 2, H 10, R 5 6 1, R 4 6 0], N 10 [G ⟨4, [0, 1, 2, 3, 5, 10, 11], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 4), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 3, 2), (1, 3, 10), (1, 11, 0), (1, 11, 2), (1, 11, 10), (2, 0, 2), (2, 0, 10), (2, 0, 11), (2, 1, 0), (2, 1, 2), (2, 1, 10), (2, 2, 3), (2, 2, 11), (2, 5, 0), (2, 5, 2), (2, 5, 10), (2, 10, 3), (2, 10, 11), (3, 0, 1), (3, 0, 5), (3, 2, 0), (3, 2, 1), (3, 2, 5), (3, 10, 0), (3, 10, 1), (3, 10, 5)]⟩, C 9 8, C 9 4, H 13, R 2 9 1, H 11, R 5 7 0, R 4 7 0, H 12, H 18, C 10 4, C 13 2, C 9 2, H 11, R 5 7 0, R 4 7 0], R 1 6 2, R 5 2 0, R 6 1 0]
private theorem ok_149 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 1 1 2)⟩ 3 false c_149 = true := by decide

private def c_150 : BB4Cert := C 2 4
private theorem ok_150 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 0 0 0), some (tr4 1 1 3)⟩ 3 false c_150 = true := by decide

private def c_151 : BB4Cert := N 6 [C 0 7, C 0 8, C 0 10, C 0 9, C 0 7, C 0 8, C 0 10, C 0 9, C 8 6, L 0 8 2, C 3 4, L 0 9 2, H 10, C 1 6, C 1 8, C 5 2]
private theorem ok_151 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 0 0 1), some (tr4 1 1 3)⟩ 3 false c_151 = true := by decide

private def c_152 : BB4Cert := N 6 [C 0 7, C 0 8, C 7 2, C 7 2, C 0 7, C 0 8, C 7 2, C 7 2, H 8, L 0 8 2, C 3 4, C 7 2, C 9 2, C 1 6, C 7 2, C 5 2]
private theorem ok_152 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 0 0 2), some (tr4 1 1 3)⟩ 3 false c_152 = true := by decide

private def c_153 : BB4Cert := C 4 2
private theorem ok_153 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 0 0 3), some (tr4 1 1 3)⟩ 3 false c_153 = true := by decide

private def c_154 : BB4Cert := R 0 6 1
private theorem ok_154 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 0 1 0), some (tr4 1 1 3)⟩ 3 false c_154 = true := by decide

private def c_155 : BB4Cert := N 10 [H 17, L 0 12 3, H 13, H 19, C 2 9, H 11, C 0 15, C 4 7, H 12, H 18, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 3, 0), (0, 3, 1), (0, 7, 0), (0, 7, 1), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 6, 0), (1, 7, 0), (2, 0, 2), (2, 0, 3), (2, 0, 6), (2, 0, 7), (2, 1, 3), (2, 1, 7), (2, 3, 3), (2, 3, 7), (2, 7, 3), (2, 7, 7), (3, 0, 1), (3, 0, 3), (3, 0, 7), (3, 1, 0), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 0), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, H 12, C 9 2, H 11, R 0 15 1, R 4 7 0]
private theorem ok_155 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 0 1 1), some (tr4 1 1 3)⟩ 3 false c_155 = true := by decide

private def c_156 : BB4Cert := R 5 2 0
private theorem ok_156 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 0 1 2), some (tr4 1 1 3)⟩ 3 false c_156 = true := by decide

private def c_157 : BB4Cert := R 5 1 0
private theorem ok_157 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 0 1 3), some (tr4 1 1 3)⟩ 3 false c_157 = true := by decide

private def c_158 : BB4Cert := N 12 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, L 0 14 3, H 16, H 15, C 6 7, H 13, H 18, C 8 5, H 14, H 30, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 15, C 11 2, H 13, H 18, R 8 5 0]
private theorem ok_158 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 1 0 0), some (tr4 1 1 3)⟩ 3 false c_158 = true := by decide

private def c_159 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 0 10 2, L 0 9 2, C 2 5, C 0 9, H 7, C 4 3, H 17, L 0 8 2, H 12, L 0 9 2, H 8, H 10, H 7, R 4 3 0]
private theorem ok_159 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 1 0 1), some (tr4 1 1 3)⟩ 3 false c_159 = true := by decide

private def c_160 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 1), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, L 3 5 3, C 2 5, H 7, C 3 7, C 4 3, H 8, L 0 8 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 9 5 0, C 6 2, H 7, R 3 7 0, R 4 3 0]
private theorem ok_160 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 1 0 2), some (tr4 1 1 3)⟩ 3 false c_160 = true := by decide

private def c_161 : BB4Cert := R 4 3 0
private theorem ok_161 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 1 0 3), some (tr4 1 1 3)⟩ 3 false c_161 = true := by decide

private def c_162 : BB4Cert := N 9 [C 8 6, H 10, H 14, C 8 4, R 2 8 1, H 10, R 5 7 0, R 4 6 0, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 8), (9, 10), (4, 4), (4, 8)], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 0, 8), (0, 3, 0), (0, 3, 1), (0, 3, 5), (0, 3, 8), (0, 5, 0), (0, 5, 1), (0, 5, 5), (0, 5, 8), (1, 1, 0), (1, 4, 0), (2, 0, 2), (2, 0, 6), (2, 0, 9), (2, 1, 3), (2, 1, 7), (2, 1, 10), (2, 4, 3), (2, 4, 7), (2, 4, 10), (3, 0, 1), (3, 0, 5), (3, 0, 8), (3, 1, 0), (3, 1, 3), (3, 1, 7), (3, 1, 10), (3, 3, 1), (3, 3, 5), (3, 3, 8), (3, 4, 0), (3, 4, 3), (3, 4, 7), (3, 4, 10), (3, 5, 1), (3, 5, 5), (3, 5, 8)]⟩, H 10, G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 3, 0), (0, 3, 1), (0, 7, 0), (0, 7, 1), (1, 1, 0), (1, 7, 0), (2, 0, 2), (2, 0, 6), (2, 0, 7), (2, 1, 3), (2, 1, 7), (2, 3, 3), (2, 3, 7), (2, 7, 3), (2, 7, 7), (3, 0, 1), (3, 0, 3), (3, 0, 7), (3, 1, 0), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 0), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, R 4 8 0, C 8 2, H 10, R 5 7 0, R 4 6 0]
private theorem ok_162 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 1 1 0), some (tr4 1 1 3)⟩ 3 false c_162 = true := by decide

private def c_163 : BB4Cert := N 8 [H 15, L 0 10 3, H 11, H 15, C 2 7, H 9, C 1 11, C 4 5, H 10, H 16, G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (0, 7, 1), (1, 1, 0), (1, 3, 0), (1, 7, 0), (2, 0, 2), (2, 0, 3), (2, 0, 6), (2, 0, 7), (2, 1, 3), (2, 1, 7), (2, 3, 3), (2, 3, 7), (2, 7, 3), (2, 7, 7), (3, 0, 1), (3, 0, 3), (3, 0, 7), (3, 1, 0), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 0), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, H 10, C 7 2, H 9, R 1 11 2, R 4 5 0]
private theorem ok_163 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 1 1 1), some (tr4 1 1 3)⟩ 3 false c_163 = true := by decide

private def c_164 : BB4Cert := R 5 2 0
private theorem ok_164 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 1 1 2), some (tr4 1 1 3)⟩ 3 false c_164 = true := by decide

private def c_165 : BB4Cert := R 5 1 0
private theorem ok_165 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, some (tr4 1 1 3), some (tr4 1 1 3)⟩ 3 false c_165 = true := by decide

private def c_166 : BB4Cert := N 5 [c_150, c_151, c_152, c_153, c_154, c_155, c_156, c_157, c_158, c_159, c_160, c_161, c_162, c_163, c_164, c_165]
private theorem ok_166 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, some (tr4 1 1 3)⟩ 3 false c_166 = true := by
  unfold c_166
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_150 (verifyBB4Children_cons ok_151 (verifyBB4Children_cons ok_152 (verifyBB4Children_cons ok_153 (verifyBB4Children_cons ok_154 (verifyBB4Children_cons ok_155 (verifyBB4Children_cons ok_156 (verifyBB4Children_cons ok_157 (verifyBB4Children_cons ok_158 (verifyBB4Children_cons ok_159 (verifyBB4Children_cons ok_160 (verifyBB4Children_cons ok_161 (verifyBB4Children_cons ok_162 (verifyBB4Children_cons ok_163 (verifyBB4Children_cons ok_164 (verifyBB4Children_cons ok_165 (verifyBB4Children_nil)))))))))))))))))

private def c_167 : BB4Cert := N 4 [c_119, c_120, c_121, c_122, c_123, c_124, c_125, c_126, c_127, c_128, c_129, c_130, c_147, c_148, c_149, c_166]
private theorem ok_167 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 0 1 3), none, none, none⟩ 3 false c_167 = true := by
  unfold c_167
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_119 (verifyBB4Children_cons ok_120 (verifyBB4Children_cons ok_121 (verifyBB4Children_cons ok_122 (verifyBB4Children_cons ok_123 (verifyBB4Children_cons ok_124 (verifyBB4Children_cons ok_125 (verifyBB4Children_cons ok_126 (verifyBB4Children_cons ok_127 (verifyBB4Children_cons ok_128 (verifyBB4Children_cons ok_129 (verifyBB4Children_cons ok_130 (verifyBB4Children_cons ok_147 (verifyBB4Children_cons ok_148 (verifyBB4Children_cons ok_149 (verifyBB4Children_cons ok_166 (verifyBB4Children_nil)))))))))))))))))

private def c_168 : BB4Cert := L 2 4 1
private theorem ok_168 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_168 = true := by decide

private def c_169 : BB4Cert := L 0 8 2
private theorem ok_169 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_169 = true := by decide

private def c_170 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 3 4 1, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 7 1 1, L 0 8 2, L 0 9 2, L 3 5 1, H 10, L 4 4 2, L 0 9 2, L 3 5 1, L 7 1 1, H 16, L 1 7 1, L 2 7 1, H 10], C 0 10, L 0 8 2, C 3 4, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 7 1 1, C 2 6, C 0 15, C 8 5, H 8, C 4 4, L 0 9 2, L 3 5 1, L 7 1 1, H 10, C 1 10, H 20, H 8], L 4 3 2, L 0 8 2, L 3 4 1, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 7 1 1, L 2 6 1, L 3 6 1, C 6 2, H 8, L 4 4 2, L 0 9 2, L 3 5 1, L 7 1 1, L 6 3 1, L 5 3 1, H 9, H 8], C 12 2, L 1 6 1, L 2 6 1, N 7 [L 2 6 1, L 3 6 1, C 6 2, H 8, L 2 8 1, L 2 8 1, R 8 5 0, H 8, L 2 6 1, L 3 6 1, H 9, H 8, H 10, H 14, H 13, H 8]]
private theorem ok_170 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_170 = true := by decide

private def c_171 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 3 4 1, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 7 1 1, L 0 8 2, L 0 9 2, L 3 5 1, C 11 1, L 4 4 2, L 0 9 2, L 3 5 1, L 7 1 1, H 11, L 1 7 1, L 2 7 1, R 14 1 0], C 0 10, L 0 8 2, C 3 4, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 7 1 1, C 2 6, C 0 11, H 8, C 9 1, C 4 4, L 0 9 2, L 3 5 1, L 7 1 1, H 9, C 1 10, H 8, R 9 1 0], L 4 3 2, L 0 8 2, L 3 4 1, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 7 1 1, L 2 6 1, L 0 11 2, H 8, C 6 2, L 4 4 2, L 0 9 2, L 3 5 1, L 7 1 1, H 9, L 5 3 1, H 8, L 6 3 1], N 13 [L 2 12 2, H 15, L 14 8 1, C 6 8, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 15, R 7 9 0, R 9 5 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 15, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 17, C 12 2, C 8 6, R 13 5 0, R 9 5 0], L 1 6 1, L 2 6 1, N 7 [L 2 6 1, L 0 11 2, H 8, C 6 2, L 2 8 1, H 14, H 8, R 9 1 0, L 2 6 1, L 0 11 2, H 8, R 9 3 0, H 9, H 13, H 8, R 9 1 0]]
private theorem ok_171 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_171 = true := by decide

private def c_172 : BB4Cert := L 2 6 1
private theorem ok_172 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_172 = true := by decide

private def c_173 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 6, 0), (0, 6, 1), (0, 6, 4), (0, 6, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 2, 1), (1, 2, 5), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 6, 1), (1, 6, 5), (1, 7, 1), (1, 7, 5), (2, 0, 2), (2, 1, 2), (2, 4, 2), (2, 5, 2)]⟩
private theorem ok_173 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_173 = true := by decide

private def c_174 : BB4Cert := N 6 [L 0 11 2, C 1 6, L 2 6 1, N 7 [C 2 6, R 8 3 0, R 10 3 1, H 8, G ⟨4, [0, 1, 2, 5, 6, 7, 10, 11, 14, 15], [0, 1, 2, 3, 4, 6, 7, 12, 14, 15], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 0, 7), (0, 0, 14), (0, 0, 15), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 6), (0, 2, 7), (0, 2, 14), (0, 2, 15), (0, 5, 2), (0, 7, 2), (0, 10, 0), (0, 10, 1), (0, 10, 2), (0, 10, 6), (0, 10, 7), (0, 10, 14), (0, 10, 15), (0, 11, 2), (0, 15, 2), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 1, 15), (1, 5, 0), (1, 5, 1), (1, 5, 3), (1, 5, 7), (1, 5, 15), (1, 7, 1), (1, 11, 1), (1, 15, 1), (2, 0, 2), (2, 0, 14), (2, 1, 2), (2, 1, 14), (2, 2, 1), (2, 2, 3), (2, 2, 7), (2, 2, 15), (2, 5, 2), (2, 5, 14), (2, 6, 0), (2, 10, 0), (2, 10, 1), (2, 10, 3), (2, 10, 7), (2, 10, 15), (2, 14, 0), (3, 1, 0), (3, 1, 4), (3, 1, 12), (3, 5, 0), (3, 5, 4), (3, 5, 12)]⟩, L 0 15 2, R 8 3 1, R 7 1 0, L 2 6 1, L 0 12 2, L 3 7 2, H 8, H 12, L 1 11 1, L 2 11 1, R 7 1 0], R 0 7 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, R 7 3 1, N 7 [H 17, H 13, R 8 3 1, H 10, R 0 8 2, R 0 9 2, R 8 3 1, R 7 1 0, R 8 3 0, H 13, R 3 5 1, H 10, H 12, R 1 7 3, H 14, R 7 1 0], R 7 3 0, L 1 6 1, L 2 6 1, N 7 [L 2 6 1, C 3 6, H 19, H 8, L 2 8 1, R 8 3 0, C 6 2, H 8, L 2 6 1, L 0 12 2, L 3 7 2, H 8, H 10, R 8 3 0, H 9, H 8], C 9 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, R 15 5 0, N 7 [H 15, R 8 3 0, C 6 2, H 8, H 19, H 13, R 8 3 1, R 7 1 0, H 15, R 5 3 0, H 9, H 8, H 12, H 11, H 11, R 7 1 0]]
private theorem ok_174 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_174 = true := by decide

private def c_175 : BB4Cert := N 10 [L 0 11 2, L 0 12 2, H 14, H 11, C 2 9, H 12, H 15, C 0 12, C 4 7, L 0 12 2, L 3 8 2, H 11, C 9 2, H 12, R 10 5 0, C 2 10]
private theorem ok_175 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 0)⟩ 3 false c_175 = true := by decide

private def c_176 : BB4Cert := C 1 6
private theorem ok_176 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 1)⟩ 3 false c_176 = true := by decide

private def c_177 : BB4Cert := L 2 6 1
private theorem ok_177 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_177 = true := by decide

private def c_178 : BB4Cert := N 7 [C 2 6, C 0 11, H 8, C 9 1, F ⟨[(0, 1), (2, 3), (3, 4), (3, 3), (2, 3)], [(0, 1), (2, 3), (4, 1), (5, 6), (0, 1), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 0, 6), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 2, 6), (1, 1, 0), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 5), (2, 0, 2), (2, 1, 2), (2, 4, 2), (3, 1, 0), (3, 2, 1), (3, 2, 6), (3, 4, 0)]⟩, H 12, R 7 4 0, R 7 1 0, L 2 6 1, L 0 12 2, H 8, L 9 1 1, H 11, H 10, H 10, R 7 1 0]
private theorem ok_178 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 3)⟩ 3 false c_178 = true := by decide

private def c_179 : BB4Cert := R 0 7 2
private theorem ok_179 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 0)⟩ 3 false c_179 = true := by decide

private def c_180 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (2, 3), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 6, 0), (0, 6, 1), (0, 6, 4), (0, 6, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (2, 0, 2), (2, 1, 2), (2, 4, 2), (2, 5, 2), (3, 2, 1), (3, 2, 5), (3, 6, 1), (3, 6, 5)]⟩
private theorem ok_180 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 1)⟩ 3 false c_180 = true := by decide

private def c_181 : BB4Cert := N 10 [H 14, H 19, H 19, C 6 6, R 0 11 2, H 23, R 7 4 1, R 10 1 0, R 8 3 0, H 19, H 19, H 13, H 14, H 21, H 21, R 10 1 0]
private theorem ok_181 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 2)⟩ 3 false c_181 = true := by decide

private def c_182 : BB4Cert := N 7 [F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (8, 9), (4, 5), (6, 3), (7, 3)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 6, 0), (0, 6, 1), (0, 6, 4), (0, 6, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 9, 0), (1, 9, 2), (1, 9, 3), (1, 9, 4), (2, 0, 2), (2, 1, 2), (2, 4, 2), (2, 5, 2), (2, 8, 2), (2, 9, 2), (3, 2, 1), (3, 2, 5), (3, 4, 0), (3, 4, 2), (3, 4, 3), (3, 4, 4), (3, 6, 1), (3, 6, 5), (3, 7, 1), (3, 7, 5), (3, 8, 0), (3, 8, 2), (3, 8, 3), (3, 8, 4)]⟩, H 12, H 14, C 11 1, R 0 8 2, R 0 9 2, R 7 4 0, R 7 1 0, R 7 3 1, H 12, R 3 5 1, L 14 1 1, H 11, R 1 7 3, R 6 8 1, R 7 1 0]
private theorem ok_182 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 3)⟩ 3 false c_182 = true := by decide

private def c_183 : BB4Cert := N 9 [H 13, H 12, H 12, H 26, R 0 10 2, H 16, R 7 4 0, R 9 1 0, R 7 3 0, H 12, H 12, H 32, H 13, H 14, H 14, R 9 1 0]
private theorem ok_183 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_183 = true := by decide

private def c_184 : BB4Cert := L 1 6 1
private theorem ok_184 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 1)⟩ 3 false c_184 = true := by decide

private def c_185 : BB4Cert := L 2 6 1
private theorem ok_185 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 2)⟩ 3 false c_185 = true := by decide

private def c_186 : BB4Cert := N 7 [L 2 6 1, L 0 11 2, H 8, L 9 1 1, L 2 8 1, R 0 11 2, H 8, C 6 2, L 2 6 1, L 0 12 2, H 8, L 9 1 1, H 9, H 14, H 8, L 9 3 1]
private theorem ok_186 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 3)⟩ 3 false c_186 = true := by decide

private def c_187 : BB4Cert := N 10 [H 24, L 1 10 2, L 9 8 1, H 11, R 2 9 2, H 12, H 15, R 6 5 0, R 4 7 0, G ⟨4, [0, 1, 2, 5, 6, 11, 13], [0, 1, 2, 3, 6, 10, 11, 13], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 0, 13), (0, 5, 0), (0, 5, 1), (0, 5, 6), (0, 5, 13), (0, 13, 0), (0, 13, 1), (0, 13, 6), (0, 13, 13), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 11), (1, 11, 0), (1, 11, 3), (1, 11, 6), (1, 11, 11), (2, 0, 2), (2, 0, 10), (2, 2, 3), (2, 2, 11), (2, 6, 3), (2, 6, 11), (3, 2, 1), (3, 2, 13), (3, 6, 1), (3, 6, 13)]⟩, L 9 8 1, H 11, C 9 2, H 12, R 10 5 0, R 6 5 0]
private theorem ok_187 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 0)⟩ 3 false c_187 = true := by decide

private def c_188 : BB4Cert := F ⟨[(0, 1), (2, 3), (3, 4), (3, 3), (5, 3), (3, 4)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 1), (0, 2, 5), (0, 5, 1), (0, 5, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (2, 0, 2), (2, 1, 2), (2, 4, 2), (3, 2, 1), (3, 2, 5), (3, 5, 1), (3, 5, 5)]⟩
private theorem ok_188 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 1)⟩ 3 false c_188 = true := by decide

private def c_189 : BB4Cert := N 15 [L 8 8 1, H 17, L 9 8 1, L 6 10 2, L 7 10 1, H 31, H 21, H 18, L 8 8 1, R 19 9 0, L 9 8 1, C 14 2, C 15 2, H 27, R 15 5 0, H 18]
private theorem ok_189 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 2)⟩ 3 false c_189 = true := by decide

private def c_190 : BB4Cert := N 7 [H 19, H 14, H 8, C 6 2, H 29, H 12, R 7 4 0, R 7 1 0, H 20, R 5 3 0, H 8, R 6 3 0, H 11, H 10, H 10, R 7 1 0]
private theorem ok_190 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 3)⟩ 3 false c_190 = true := by decide

private def c_191 : BB4Cert := N 6 [c_175, c_176, c_177, c_178, c_179, c_180, c_181, c_182, c_183, c_184, c_185, c_186, c_187, c_188, c_189, c_190]
private theorem ok_191 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_191 = true := by
  unfold c_191
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_175 (verifyBB4Children_cons ok_176 (verifyBB4Children_cons ok_177 (verifyBB4Children_cons ok_178 (verifyBB4Children_cons ok_179 (verifyBB4Children_cons ok_180 (verifyBB4Children_cons ok_181 (verifyBB4Children_cons ok_182 (verifyBB4Children_cons ok_183 (verifyBB4Children_cons ok_184 (verifyBB4Children_cons ok_185 (verifyBB4Children_cons ok_186 (verifyBB4Children_cons ok_187 (verifyBB4Children_cons ok_188 (verifyBB4Children_cons ok_189 (verifyBB4Children_cons ok_190 (verifyBB4Children_nil)))))))))))))))))

private def c_192 : BB4Cert := L 2 4 1
private theorem ok_192 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_192 = true := by decide

private def c_193 : BB4Cert := L 0 8 2
private theorem ok_193 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_193 = true := by decide

private def c_194 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 3 4 1, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 7 1 1, C 4 4, L 0 9 2, L 3 5 1, H 9, L 4 4 2, L 0 9 2, L 3 5 1, L 7 1 1, H 11, L 1 7 1, L 2 7 1, H 9], L 2 5 1, L 3 5 1, C 7 5, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, H 8, C 2 6, C 3 6, H 9, H 9, C 4 4, L 0 9 2, L 3 5 1, H 8, C 8 5, C 1 10, H 9, H 9], L 4 3 2, L 0 8 2, L 3 4 1, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 7 1 1, L 2 6 1, L 3 6 1, C 6 2, H 8, L 4 4 2, L 0 9 2, L 3 5 1, L 7 1 1, L 6 3 1, L 5 3 1, H 9, H 8], C 6 2, C 5 2, R 6 5 0, N 7 [L 2 6 1, L 3 6 1, H 9, H 9, L 2 8 1, L 2 8 1, H 9, H 9, L 2 6 1, L 3 6 1, C 6 2, H 9, R 8 5 1, C 9 4, H 9, H 9]]
private theorem ok_194 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_194 = true := by decide

private def c_195 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 3 4 1, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 7 1 1, C 4 4, L 0 9 2, L 3 5 1, C 13 1, L 4 4 2, L 0 9 2, L 3 5 1, L 7 1 1, H 16, L 1 7 1, L 2 7 1, R 21 1 0], L 2 5 1, N 8 [L 0 9 2, L 0 10 2, L 3 6 1, L 8 1 1, L 2 7 1, C 7 2, H 9, C 0 14, L 4 5 2, L 0 10 2, L 3 6 1, L 8 1 1, H 10, C 5 4, H 9, H 17], N 7 [L 0 8 2, L 0 9 2, L 3 5 1, H 8, C 2 6, H 9, C 8 5, H 14, C 4 4, L 0 9 2, L 3 5 1, H 8, C 7 2, C 1 10, R 7 5 0, H 14], N 9 [C 0 10, C 0 11, C 7 6, C 9 1, C 0 10, C 0 11, C 7 6, C 9 1, C 7 5, L 0 11 2, C 3 7, L 9 1 1, H 13, C 1 9, C 6 10, R 9 1 0], L 4 3 2, L 0 8 2, L 3 4 1, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 7 1 1, L 2 6 1, C 7 2, H 8, C 6 2, L 4 4 2, L 0 9 2, L 3 5 1, L 7 1 1, H 9, L 5 3 1, H 8, L 6 3 1], N 8 [L 0 9 2, L 0 10 2, L 3 6 1, H 9, L 2 7 1, H 10, C 9 7, C 10 5, L 4 5 2, L 0 10 2, L 3 6 1, H 9, C 7 2, C 5 4, R 7 5 1, R 10 5 1], C 5 2, N 7 [L 2 6 1, H 9, L 3 6 1, L 2 8 1, L 2 8 1, H 9, R 8 5 0, H 22, L 2 6 1, H 9, L 3 6 1, C 6 2, C 7 2, C 7 6, R 7 5 0, H 14], N 9 [H 11, C 7 4, H 10, C 8 2, H 15, H 14, R 7 6 0, R 9 1 0, H 11, R 5 5 1, H 10, R 7 3 0, H 13, H 12, H 12, R 9 1 0]]
private theorem ok_195 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_195 = true := by decide

private def c_196 : BB4Cert := N 7 [L 2 6 1, R 6 7 2, L 6 8 1, N 8 [L 0 9 2, L 0 10 2, L 6 8 1, H 9, C 6 7, L 0 10 2, C 3 6, H 9, H 20, L 0 10 2, L 3 6 2, H 9, R 6 7 2, L 1 8 1, L 2 8 1, H 9], L 2 8 1, R 6 5 1, R 6 8 1, N 8 [C 0 14, C 1 8, L 2 8 1, H 9, R 0 9 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, R 6 8 1, H 9, R 6 7 1, L 1 8 1, L 2 8 1, H 9, R 6 5 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, H 22, H 9], L 2 6 1, L 0 12 2, L 3 6 2, N 8 [L 0 9 2, L 0 10 2, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (0, 1), (4, 5), (6, 7), (8, 8), (0, 1), (9, 10), (8, 8), (6, 7), (4, 5)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 9), (0, 3, 1), (0, 3, 4), (0, 3, 7), (0, 3, 9), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 6), (1, 1, 7), (1, 1, 10), (1, 4, 3), (1, 4, 7), (1, 4, 10), (2, 0, 2), (2, 0, 6), (2, 1, 3), (2, 1, 7), (2, 1, 10), (2, 4, 3), (2, 4, 7), (2, 4, 10), (3, 0, 5), (3, 0, 10), (3, 3, 5), (3, 3, 10)]⟩, H 9, L 2 7 1, H 12, H 10, H 11, L 4 5 3, L 0 10 2, L 3 6 2, H 9, H 11, C 5 4, C 7 2, H 11], C 6 2, R 6 5 1, R 7 5 0, N 8 [C 2 10, C 6 6, H 10, H 11, L 11 14 1, C 6 6, R 6 8 1, H 9, L 2 10 1, C 5 4, C 7 2, H 11, R 6 5 1, C 6 4, H 14, H 9]]
private theorem ok_196 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_196 = true := by decide

private def c_197 : BB4Cert := L 2 8 2
private theorem ok_197 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 0), none, none⟩ 2 false c_197 = true := by decide

private def c_198 : BB4Cert := L 1 10 1
private theorem ok_198 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 1), none, none⟩ 2 false c_198 = true := by decide

private def c_199 : BB4Cert := L 10 6 1
private theorem ok_199 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 2), none, none⟩ 2 false c_199 = true := by decide

private def c_200 : BB4Cert := N 10 [L 0 11 2, L 0 12 2, H 17, H 11, H 16, L 0 12 2, C 3 8, H 11, H 16, L 0 12 2, L 3 8 3, H 11, C 6 6, L 1 10 1, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (0, 4), (5, 6), (2, 3), (0, 1), (7, 8), (0, 4), (5, 6)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 0, 6), (0, 3, 1), (0, 3, 4), (0, 3, 6), (0, 5, 1), (0, 5, 4), (0, 5, 6), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 5), (1, 1, 7), (1, 1, 8), (1, 3, 1), (1, 3, 4), (1, 3, 6), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 5), (1, 4, 7), (1, 4, 8), (1, 5, 1), (1, 5, 4), (1, 5, 6), (2, 0, 2), (2, 0, 7), (2, 1, 2), (2, 1, 3), (2, 1, 7), (2, 1, 8), (2, 4, 2), (2, 4, 3), (2, 4, 7), (2, 4, 8), (3, 0, 4), (3, 3, 4), (3, 5, 4)]⟩, H 11]
private theorem ok_200 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 0 3), none, none⟩ 3 false c_200 = true := by decide

private def c_201 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_201 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 0), none, none⟩ 2 false c_201 = true := by decide

private def c_202 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_202 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 1), none, none⟩ 2 false c_202 = true := by decide

private def c_203 : BB4Cert := R 6 7 1
private theorem ok_203 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 2), none, none⟩ 2 false c_203 = true := by decide

private def c_204 : BB4Cert := N 10 [C 0 16, C 1 10, L 23 7 1, H 11, R 0 11 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, R 6 7 1, H 11, C 6 6, L 1 10 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, H 11, R 7 5 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, H 35, H 11]
private theorem ok_204 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 0 1 3), none, none⟩ 3 false c_204 = true := by decide

private def c_205 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_205 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 0), none, none⟩ 2 false c_205 = true := by decide

private def c_206 : BB4Cert := C 5 6
private theorem ok_206 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 1), none, none⟩ 2 false c_206 = true := by decide

private def c_207 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_207 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 2), none, none⟩ 2 false c_207 = true := by decide

private def c_208 : BB4Cert := L 0 11 2
private theorem ok_208 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 0 0)⟩ 3 false c_208 = true := by decide

private def c_209 : BB4Cert := L 0 12 2
private theorem ok_209 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 0 1)⟩ 3 false c_209 = true := by decide

private def c_210 : BB4Cert := H 17
private theorem ok_210 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 0 2)⟩ 3 false c_210 = true := by decide

private def c_211 : BB4Cert := H 11
private theorem ok_211 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 0 3)⟩ 3 false c_211 = true := by decide

private def c_212 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (8, 9), (4, 4), (4, 10), (8, 11), (8, 12), (4, 10)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (11, 12), (4, 4), (7, 8)], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 0, 5), (0, 0, 7), (0, 0, 8), (0, 0, 10), (0, 0, 11), (0, 2, 3), (0, 2, 10), (0, 3, 1), (0, 3, 8), (0, 5, 1), (0, 5, 8), (0, 6, 3), (0, 6, 10), (0, 8, 3), (0, 8, 10), (0, 9, 1), (0, 9, 8), (0, 10, 1), (0, 10, 8), (0, 12, 1), (0, 12, 8), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 10), (1, 1, 12), (1, 3, 1), (1, 3, 3), (1, 3, 8), (1, 3, 10), (1, 5, 0), (1, 5, 1), (1, 5, 6), (1, 5, 8), (1, 5, 12), (1, 7, 0), (1, 7, 3), (1, 7, 6), (1, 7, 10), (1, 7, 12), (1, 9, 1), (1, 9, 3), (1, 9, 8), (1, 9, 10), (1, 10, 0), (1, 10, 1), (1, 10, 6), (1, 10, 8), (1, 10, 12), (1, 11, 0), (1, 11, 3), (1, 11, 6), (1, 11, 10), (1, 11, 12), (1, 12, 1), (1, 12, 3), (1, 12, 8), (1, 12, 10), (2, 0, 2), (2, 0, 5), (2, 0, 9), (2, 0, 11), (2, 1, 3), (2, 1, 5), (2, 1, 10), (2, 1, 11), (2, 3, 3), (2, 3, 10), (2, 5, 5), (2, 5, 11), (2, 7, 3), (2, 7, 5), (2, 7, 10), (2, 7, 11), (2, 9, 3), (2, 9, 10), (2, 10, 5), (2, 10, 11), (2, 11, 3), (2, 11, 5), (2, 11, 10), (2, 11, 11), (2, 12, 3), (2, 12, 10), (3, 0, 6), (3, 0, 12), (3, 1, 6), (3, 1, 12), (3, 5, 6), (3, 5, 12), (3, 7, 6), (3, 7, 12), (3, 10, 6), (3, 10, 12), (3, 11, 6), (3, 11, 12)]⟩
private theorem ok_212 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 1 0)⟩ 3 false c_212 = true := by decide

private def c_213 : BB4Cert := H 16
private theorem ok_213 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 1 1)⟩ 3 false c_213 = true := by decide

private def c_214 : BB4Cert := H 12
private theorem ok_214 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 1 2)⟩ 3 false c_214 = true := by decide

private def c_215 : BB4Cert := H 13
private theorem ok_215 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 1 3)⟩ 3 false c_215 = true := by decide

private def c_216 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 6), (0, 0, 7), (0, 3, 1), (0, 3, 7), (0, 4, 1), (0, 4, 7), (0, 6, 1), (0, 6, 7), (0, 7, 1), (0, 7, 7), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 4), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (1, 6, 1), (1, 6, 3), (1, 6, 7), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 4), (1, 7, 5), (1, 7, 6), (1, 7, 7), (2, 0, 2), (2, 1, 3), (2, 3, 3), (2, 5, 3), (2, 6, 3), (3, 0, 5), (3, 1, 5), (3, 4, 5), (3, 5, 5), (3, 7, 5)]⟩
private theorem ok_216 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_216 = true := by decide

private def c_217 : BB4Cert := L 0 12 2
private theorem ok_217 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 1)⟩ 3 false c_217 = true := by decide

private def c_218 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (4, 5)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 3, 1), (0, 5, 1), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 6), (1, 1, 7), (1, 3, 1), (1, 3, 5), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 6), (1, 4, 7), (1, 5, 1), (1, 5, 5), (1, 6, 0), (1, 6, 2), (1, 6, 3), (1, 6, 4), (1, 6, 6), (1, 6, 7), (2, 0, 2), (2, 0, 6), (2, 1, 3), (2, 1, 7), (2, 4, 3), (2, 4, 7), (2, 6, 3), (2, 6, 7), (3, 0, 5), (3, 3, 5), (3, 5, 5)]⟩
private theorem ok_218 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 2)⟩ 3 false c_218 = true := by decide

private def c_219 : BB4Cert := H 11
private theorem ok_219 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 0 3)⟩ 3 false c_219 = true := by decide

private def c_220 : BB4Cert := H 13
private theorem ok_220 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 0)⟩ 3 false c_220 = true := by decide

private def c_221 : BB4Cert := C 5 6
private theorem ok_221 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 1)⟩ 3 false c_221 = true := by decide

private def c_222 : BB4Cert := C 9 2
private theorem ok_222 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 2)⟩ 3 false c_222 = true := by decide

private def c_223 : BB4Cert := H 13
private theorem ok_223 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 3)⟩ 3 false c_223 = true := by decide

private def c_224 : BB4Cert := N 10 [c_208, c_209, c_210, c_211, c_212, c_213, c_214, c_215, c_216, c_217, c_218, c_219, c_220, c_221, c_222, c_223]
private theorem ok_224 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 0 3), none, none⟩ 3 false c_224 = true := by
  unfold c_224
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_208 (verifyBB4Children_cons ok_209 (verifyBB4Children_cons ok_210 (verifyBB4Children_cons ok_211 (verifyBB4Children_cons ok_212 (verifyBB4Children_cons ok_213 (verifyBB4Children_cons ok_214 (verifyBB4Children_cons ok_215 (verifyBB4Children_cons ok_216 (verifyBB4Children_cons ok_217 (verifyBB4Children_cons ok_218 (verifyBB4Children_cons ok_219 (verifyBB4Children_cons ok_220 (verifyBB4Children_cons ok_221 (verifyBB4Children_cons ok_222 (verifyBB4Children_cons ok_223 (verifyBB4Children_nil)))))))))))))))))

private def c_225 : BB4Cert := C 8 2
private theorem ok_225 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 0), none, none⟩ 2 false c_225 = true := by decide

private def c_226 : BB4Cert := C 6 4
private theorem ok_226 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 1), none, none⟩ 2 false c_226 = true := by decide

private def c_227 : BB4Cert := R 9 5 0
private theorem ok_227 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 2), none, none⟩ 2 false c_227 = true := by decide

private def c_228 : BB4Cert := N 10 [C 2 12, C 1 16, H 12, H 13, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, C 7 6, R 6 7 1, H 11, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, C 5 6, C 9 2, H 13, R 7 5 2, C 7 4, H 16, H 11]
private theorem ok_228 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), some (tr4 1 1 3), none, none⟩ 3 false c_228 = true := by decide

private def c_229 : BB4Cert := N 9 [c_197, c_198, c_199, c_200, c_201, c_202, c_203, c_204, c_205, c_206, c_207, c_224, c_225, c_226, c_227, c_228]
private theorem ok_229 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_229 = true := by
  unfold c_229
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_197 (verifyBB4Children_cons ok_198 (verifyBB4Children_cons ok_199 (verifyBB4Children_cons ok_200 (verifyBB4Children_cons ok_201 (verifyBB4Children_cons ok_202 (verifyBB4Children_cons ok_203 (verifyBB4Children_cons ok_204 (verifyBB4Children_cons ok_205 (verifyBB4Children_cons ok_206 (verifyBB4Children_cons ok_207 (verifyBB4Children_cons ok_224 (verifyBB4Children_cons ok_225 (verifyBB4Children_cons ok_226 (verifyBB4Children_cons ok_227 (verifyBB4Children_cons ok_228 (verifyBB4Children_nil)))))))))))))))))

private def c_230 : BB4Cert := N 6 [L 0 9 2, L 0 12 2, L 8 6 1, N 7 [C 2 6, L 2 8 1, H 9, H 9, F ⟨[(0, 1), (2, 3), (4, 5), (4, 4), (4, 4), (2, 3)], [(0, 1), (2, 3), (0, 4), (5, 6), (2, 3), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 0, 6), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 2, 6), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 5), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 5), (2, 0, 2), (2, 1, 2), (2, 3, 1), (2, 3, 4), (2, 3, 6), (2, 5, 2), (3, 1, 1), (3, 5, 1)]⟩, H 13, R 3 17 1, H 8, L 2 6 1, L 0 12 2, H 9, H 9, R 4 15 0, H 11, H 11, H 8], L 9 9 1, R 32 22 0, R 6 8 0, N 7 [H 12, H 11, H 11, H 9, R 0 8 2, H 15, H 14, R 7 1 0, H 13, H 11, H 11, H 9, H 12, H 13, H 13, R 7 1 0], L 4 5 3, C 5 2, L 3 6 2, N 7 [L 2 6 1, L 2 8 1, H 9, H 9, L 2 8 1, R 21 11 0, H 9, H 9, L 2 6 1, L 0 12 2, H 9, H 9, H 13, R 5 11 1, C 6 2, H 9], C 9 2, R 5 9 0, R 6 5 1, N 7 [H 10, H 12, C 6 2, H 8, H 14, H 13, H 14, R 7 1 0, H 10, R 5 3 0, H 9, H 8, H 12, H 11, H 11, R 7 1 0]]
private theorem ok_230 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_230 = true := by decide

private def c_231 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, H 12, H 9, C 2 7, H 10, H 13, C 0 10, C 4 5, L 0 10 2, L 3 6 2, H 9, C 7 2, H 10, R 8 5 0, C 2 8]
private theorem ok_231 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 0)⟩ 3 false c_231 = true := by decide

private def c_232 : BB4Cert := N 8 [H 10, C 7 2, H 9, C 0 14, H 14, H 13, R 7 4 0, R 8 1 0, H 10, C 5 4, H 9, L 0 14 2, H 12, H 11, H 11, R 8 1 0]
private theorem ok_232 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 1)⟩ 3 false c_232 = true := by decide

private def c_233 : BB4Cert := N 7 [C 2 6, H 9, H 12, H 12, F ⟨[(0, 1), (2, 3), (4, 5), (4, 4), (4, 4), (2, 3)], [(0, 1), (2, 3), (0, 4), (5, 6), (2, 3), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 0, 6), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 2, 6), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 5), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 5), (2, 0, 2), (2, 1, 1), (2, 1, 2), (2, 5, 1), (2, 5, 2), (3, 3, 1), (3, 3, 4), (3, 3, 6)]⟩, H 14, H 11, H 8, L 2 6 1, L 0 12 2, L 3 6 2, H 12, C 10 2, H 12, R 7 5 1, H 8]
private theorem ok_233 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 2)⟩ 3 false c_233 = true := by decide

private def c_234 : BB4Cert := N 9 [C 0 10, C 0 11, H 14, C 9 1, C 0 10, C 0 11, R 9 4 0, C 9 1, H 14, L 0 11 2, C 3 7, L 9 1 1, H 13, C 1 9, L 2 9 1, R 9 1 0]
private theorem ok_234 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 0 0 3)⟩ 3 false c_234 = true := by decide

private def c_235 : BB4Cert := N 12 [H 38, L 0 14 3, H 16, H 13, L 9 9 1, L 9 13 1, H 19, C 9 10, L 9 7 1, G ⟨4, [0, 1, 3, 6, 11, 13], [0, 1, 2, 3, 6, 7, 10, 11, 12, 13, 14, 15], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 0, 12), (0, 0, 13), (0, 1, 7), (0, 1, 13), (0, 1, 15), (0, 6, 0), (0, 6, 1), (0, 6, 3), (0, 6, 6), (0, 6, 7), (0, 6, 11), (0, 6, 13), (0, 6, 14), (0, 6, 15), (0, 13, 7), (0, 13, 13), (0, 13, 15), (1, 0, 6), (1, 0, 14), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 11), (1, 1, 14), (1, 3, 6), (1, 3, 14), (1, 11, 6), (1, 11, 14), (1, 13, 0), (1, 13, 3), (1, 13, 7), (1, 13, 11), (1, 13, 15), (2, 0, 2), (2, 0, 10), (2, 0, 11), (2, 0, 15), (2, 3, 2), (2, 3, 6), (2, 3, 10), (2, 3, 14), (2, 6, 11), (2, 6, 15), (2, 11, 2), (2, 11, 6), (2, 11, 10), (2, 11, 14), (3, 3, 1), (3, 3, 13), (3, 11, 1), (3, 11, 3), (3, 11, 7), (3, 11, 11), (3, 11, 13), (3, 11, 15)]⟩, L 9 8 1, H 13, C 11 2, C 9 6, R 13 5 0, L 9 12 1]
private theorem ok_235 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 0)⟩ 3 false c_235 = true := by decide

private def c_236 : BB4Cert := L 2 10 2
private theorem ok_236 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 0 0), none, some (tr4 0 1 1)⟩ 3 false c_236 = true := by decide

private def c_237 : BB4Cert := H 13
private theorem ok_237 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 0 1), none, some (tr4 0 1 1)⟩ 3 false c_237 = true := by decide

private def c_238 : BB4Cert := H 16
private theorem ok_238 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 0 2), none, some (tr4 0 1 1)⟩ 3 false c_238 = true := by decide

private def c_239 : BB4Cert := L 0 14 2
private theorem ok_239 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 0 3), none, some (tr4 0 1 1)⟩ 3 false c_239 = true := by decide

private def c_240 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (7, 8), (2, 3), (4, 4), (5, 6)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 1), (0, 2, 5), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 7, 1), (0, 7, 5), (0, 8, 0), (0, 8, 1), (0, 8, 4), (0, 8, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 6, 0), (1, 6, 2), (1, 6, 3), (1, 6, 4), (2, 0, 2), (2, 1, 2), (2, 1, 3), (2, 5, 2), (2, 5, 3), (2, 6, 2), (2, 6, 3), (3, 3, 1), (3, 3, 5), (3, 8, 1), (3, 8, 5)]⟩
private theorem ok_240 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 0), none, some (tr4 0 1 1)⟩ 3 false c_240 = true := by decide

private def c_241 : BB4Cert := H 13
private theorem ok_241 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 1), none, some (tr4 0 1 1)⟩ 3 false c_241 = true := by decide

private def c_242 : BB4Cert := H 16
private theorem ok_242 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 2), none, some (tr4 0 1 1)⟩ 3 false c_242 = true := by decide

private def c_243 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (2, 3), (8, 9), (2, 3), (4, 5), (6, 7)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 8, 0), (0, 8, 1), (0, 8, 4), (0, 8, 5), (0, 9, 0), (0, 9, 1), (0, 9, 4), (0, 9, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 6, 0), (1, 6, 2), (1, 6, 3), (1, 6, 4), (1, 7, 0), (1, 7, 2), (1, 7, 3), (1, 7, 4), (2, 0, 2), (2, 1, 2), (2, 1, 3), (2, 4, 2), (2, 4, 3), (2, 5, 2), (2, 5, 3), (2, 6, 2), (2, 6, 3), (2, 7, 2), (2, 7, 3), (3, 2, 1), (3, 2, 5), (3, 3, 1), (3, 3, 5), (3, 8, 1), (3, 8, 5), (3, 9, 1), (3, 9, 5)]⟩
private theorem ok_243 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 3), none, some (tr4 0 1 1)⟩ 3 false c_243 = true := by decide

private def c_244 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 6), (2, 3), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 6, 0), (0, 6, 1), (0, 6, 4), (0, 6, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (2, 0, 2), (2, 1, 3), (2, 4, 3), (2, 5, 3), (3, 3, 1), (3, 3, 5), (3, 6, 1), (3, 6, 5)]⟩
private theorem ok_244 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_244 = true := by decide

private def c_245 : BB4Cert := H 15
private theorem ok_245 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 0 1), none, some (tr4 0 1 1)⟩ 3 false c_245 = true := by decide

private def c_246 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 6), (2, 2), (7, 8), (2, 9), (2, 2), (7, 8)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (8, 9), (0, 1), (6, 7)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 8), (0, 1, 7), (0, 3, 0), (0, 3, 1), (0, 4, 7), (0, 6, 0), (0, 6, 1), (0, 7, 7), (0, 9, 0), (0, 9, 1), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 6), (1, 1, 7), (1, 1, 8), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 6), (1, 4, 7), (1, 4, 8), (1, 5, 0), (1, 5, 2), (1, 5, 4), (1, 5, 6), (1, 5, 8), (1, 7, 0), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 7, 6), (1, 7, 7), (1, 7, 8), (1, 8, 0), (1, 8, 2), (1, 8, 4), (1, 8, 6), (1, 8, 8), (2, 0, 2), (2, 0, 5), (2, 0, 6), (2, 0, 9), (2, 1, 3), (2, 3, 4), (2, 3, 8), (2, 4, 3), (2, 6, 4), (2, 6, 8), (2, 7, 3), (2, 9, 4), (2, 9, 8), (3, 3, 1), (3, 3, 5), (3, 3, 9), (3, 6, 1), (3, 6, 5), (3, 6, 9), (3, 9, 1), (3, 9, 5), (3, 9, 9)]⟩
private theorem ok_246 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 0 2), none, some (tr4 0 1 1)⟩ 3 false c_246 = true := by decide

private def c_247 : BB4Cert := H 20
private theorem ok_247 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 1 1)⟩ 3 false c_247 = true := by decide

private def c_248 : BB4Cert := C 10 2
private theorem ok_248 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 1 0), none, some (tr4 0 1 1)⟩ 3 false c_248 = true := by decide

private def c_249 : BB4Cert := H 13
private theorem ok_249 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 1 1), none, some (tr4 0 1 1)⟩ 3 false c_249 = true := by decide

private def c_250 : BB4Cert := R 11 5 0
private theorem ok_250 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 1 2), none, some (tr4 0 1 1)⟩ 3 false c_250 = true := by decide

private def c_251 : BB4Cert := C 6 6
private theorem ok_251 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 0 1 1)⟩ 3 false c_251 = true := by decide

private def c_252 : BB4Cert := N 11 [c_236, c_237, c_238, c_239, c_240, c_241, c_242, c_243, c_244, c_245, c_246, c_247, c_248, c_249, c_250, c_251]
private theorem ok_252 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 1)⟩ 3 false c_252 = true := by
  unfold c_252
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_236 (verifyBB4Children_cons ok_237 (verifyBB4Children_cons ok_238 (verifyBB4Children_cons ok_239 (verifyBB4Children_cons ok_240 (verifyBB4Children_cons ok_241 (verifyBB4Children_cons ok_242 (verifyBB4Children_cons ok_243 (verifyBB4Children_cons ok_244 (verifyBB4Children_cons ok_245 (verifyBB4Children_cons ok_246 (verifyBB4Children_cons ok_247 (verifyBB4Children_cons ok_248 (verifyBB4Children_cons ok_249 (verifyBB4Children_cons ok_250 (verifyBB4Children_cons ok_251 (verifyBB4Children_nil)))))))))))))))))

private def c_253 : BB4Cert := N 10 [H 12, C 9 2, H 11, R 6 5 0, H 16, H 15, R 7 4 1, R 10 1 0, H 12, R 5 6 0, H 11, H 12, H 14, H 13, H 13, R 10 1 0]
private theorem ok_253 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 2)⟩ 3 false c_253 = true := by decide

private def c_254 : BB4Cert := N 7 [H 11, H 10, H 10, C 13 1, R 0 8 2, H 14, R 7 4 0, R 7 1 0, H 12, H 10, H 10, L 21 1 1, H 11, H 12, H 12, R 7 1 0]
private theorem ok_254 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 0 1 3)⟩ 3 false c_254 = true := by decide

private def c_255 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, H 12, H 9, L 2 7 1, L 2 9 1, H 14, C 4 6, L 4 5 3, L 0 10 2, L 3 6 2, H 9, C 7 2, C 5 4, R 7 5 1, L 2 8 1]
private theorem ok_255 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 0)⟩ 3 false c_255 = true := by decide

private def c_256 : BB4Cert := C 5 2
private theorem ok_256 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 1)⟩ 3 false c_256 = true := by decide

private def c_257 : BB4Cert := N 7 [L 2 6 1, H 9, H 12, L 3 6 2, L 2 8 1, H 9, H 12, L 2 8 1, L 2 6 1, L 0 12 2, L 3 6 2, L 3 6 2, C 7 2, H 9, R 7 5 0, C 6 2]
private theorem ok_257 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 2)⟩ 3 false c_257 = true := by decide

private def c_258 : BB4Cert := N 9 [L 0 10 2, L 0 11 2, H 14, L 9 1 1, L 2 8 1, C 7 4, H 10, C 8 2, L 4 6 3, L 0 11 2, L 3 7 2, L 9 1 1, H 11, L 5 5 2, H 10, L 7 3 1]
private theorem ok_258 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 1 0 3)⟩ 3 false c_258 = true := by decide

private def c_259 : BB4Cert := N 10 [H 22, H 12, H 16, H 14, L 9 11 1, H 12, H 15, R 6 5 0, L 9 7 1, C 9 4, L 9 8 1, H 17, C 9 2, H 12, R 10 5 0, R 6 5 0]
private theorem ok_259 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 0)⟩ 3 false c_259 = true := by decide

private def c_260 : BB4Cert := L 2 8 2
private theorem ok_260 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 0 0), none, some (tr4 1 1 1)⟩ 3 false c_260 = true := by decide

private def c_261 : BB4Cert := H 11
private theorem ok_261 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 0 1), none, some (tr4 1 1 1)⟩ 3 false c_261 = true := by decide

private def c_262 : BB4Cert := H 14
private theorem ok_262 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 0 2), none, some (tr4 1 1 1)⟩ 3 false c_262 = true := by decide

private def c_263 : BB4Cert := L 1 10 1
private theorem ok_263 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 0 3), none, some (tr4 1 1 1)⟩ 3 false c_263 = true := by decide

private def c_264 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 1), (0, 2, 5), (0, 3, 1), (0, 3, 5), (0, 6, 1), (0, 6, 5), (0, 7, 1), (0, 7, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (2, 0, 2), (2, 1, 2), (2, 1, 3), (2, 5, 2), (2, 5, 3), (3, 3, 1), (3, 3, 5), (3, 7, 1), (3, 7, 5)]⟩
private theorem ok_264 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 0), none, some (tr4 1 1 1)⟩ 3 false c_264 = true := by decide

private def c_265 : BB4Cert := H 11
private theorem ok_265 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 1), none, some (tr4 1 1 1)⟩ 3 false c_265 = true := by decide

private def c_266 : BB4Cert := H 14
private theorem ok_266 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 2), none, some (tr4 1 1 1)⟩ 3 false c_266 = true := by decide

private def c_267 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (4, 6), (4, 4), (7, 8), (7, 8), (4, 5), (4, 6)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 1), (0, 2, 5), (0, 3, 1), (0, 3, 5), (0, 7, 1), (0, 7, 5), (0, 8, 1), (0, 8, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 6, 0), (1, 6, 2), (1, 6, 3), (1, 6, 4), (2, 0, 2), (2, 1, 2), (2, 1, 3), (2, 5, 2), (2, 5, 3), (2, 6, 2), (2, 6, 3), (3, 2, 1), (3, 2, 5), (3, 3, 1), (3, 3, 5), (3, 7, 1), (3, 7, 5), (3, 8, 1), (3, 8, 5)]⟩
private theorem ok_267 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 1 3), none, some (tr4 1 1 1)⟩ 3 false c_267 = true := by decide

private def c_268 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 3, 1), (0, 3, 5), (0, 5, 1), (0, 5, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (2, 0, 2), (2, 1, 3), (2, 4, 3), (3, 3, 1), (3, 3, 5), (3, 5, 1), (3, 5, 5)]⟩
private theorem ok_268 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_268 = true := by decide

private def c_269 : BB4Cert := H 13
private theorem ok_269 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 0 1), none, some (tr4 1 1 1)⟩ 3 false c_269 = true := by decide

private def c_270 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (4, 5)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 3, 1), (0, 5, 1), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 6), (1, 1, 7), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 6), (1, 4, 7), (1, 6, 0), (1, 6, 2), (1, 6, 3), (1, 6, 4), (1, 6, 6), (1, 6, 7), (2, 0, 2), (2, 0, 5), (2, 0, 6), (2, 1, 3), (2, 1, 7), (2, 3, 5), (2, 4, 3), (2, 4, 7), (2, 5, 5), (2, 6, 3), (2, 6, 7), (3, 3, 1), (3, 3, 5), (3, 5, 1), (3, 5, 5)]⟩
private theorem ok_270 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 0 2), none, some (tr4 1 1 1)⟩ 3 false c_270 = true := by decide

private def c_271 : BB4Cert := C 5 6
private theorem ok_271 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 1)⟩ 3 false c_271 = true := by decide

private def c_272 : BB4Cert := C 8 2
private theorem ok_272 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 1 0), none, some (tr4 1 1 1)⟩ 3 false c_272 = true := by decide

private def c_273 : BB4Cert := H 11
private theorem ok_273 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 1 1), none, some (tr4 1 1 1)⟩ 3 false c_273 = true := by decide

private def c_274 : BB4Cert := R 9 5 0
private theorem ok_274 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 1 2), none, some (tr4 1 1 1)⟩ 3 false c_274 = true := by decide

private def c_275 : BB4Cert := C 6 4
private theorem ok_275 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 1 1 3), none, some (tr4 1 1 1)⟩ 3 false c_275 = true := by decide

private def c_276 : BB4Cert := N 9 [c_260, c_261, c_262, c_263, c_264, c_265, c_266, c_267, c_268, c_269, c_270, c_271, c_272, c_273, c_274, c_275]
private theorem ok_276 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 1)⟩ 3 false c_276 = true := by
  unfold c_276
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_260 (verifyBB4Children_cons ok_261 (verifyBB4Children_cons ok_262 (verifyBB4Children_cons ok_263 (verifyBB4Children_cons ok_264 (verifyBB4Children_cons ok_265 (verifyBB4Children_cons ok_266 (verifyBB4Children_cons ok_267 (verifyBB4Children_cons ok_268 (verifyBB4Children_cons ok_269 (verifyBB4Children_cons ok_270 (verifyBB4Children_cons ok_271 (verifyBB4Children_cons ok_272 (verifyBB4Children_cons ok_273 (verifyBB4Children_cons ok_274 (verifyBB4Children_cons ok_275 (verifyBB4Children_nil)))))))))))))))))

private def c_277 : BB4Cert := N 9 [L 2 8 2, H 11, H 14, L 6 12 2, L 7 12 1, R 5 5 0, H 15, H 12, L 8 8 1, R 5 11 1, L 9 8 1, C 9 2, C 8 2, R 5 5 0, R 7 5 2, H 12]
private theorem ok_277 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 2)⟩ 3 false c_277 = true := by decide

private def c_278 : BB4Cert := N 7 [H 9, C 7 2, H 8, C 6 2, H 13, H 12, R 7 4 0, R 7 1 0, H 9, R 5 3 0, H 8, R 6 3 0, H 11, H 10, H 10, R 7 1 0]
private theorem ok_278 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, some (tr4 1 1 3)⟩ 3 false c_278 = true := by decide

private def c_279 : BB4Cert := N 6 [c_231, c_232, c_233, c_234, c_235, c_252, c_253, c_254, c_255, c_256, c_257, c_258, c_259, c_276, c_277, c_278]
private theorem ok_279 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_279 = true := by
  unfold c_279
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_231 (verifyBB4Children_cons ok_232 (verifyBB4Children_cons ok_233 (verifyBB4Children_cons ok_234 (verifyBB4Children_cons ok_235 (verifyBB4Children_cons ok_252 (verifyBB4Children_cons ok_253 (verifyBB4Children_cons ok_254 (verifyBB4Children_cons ok_255 (verifyBB4Children_cons ok_256 (verifyBB4Children_cons ok_257 (verifyBB4Children_cons ok_258 (verifyBB4Children_cons ok_259 (verifyBB4Children_cons ok_276 (verifyBB4Children_cons ok_277 (verifyBB4Children_cons ok_278 (verifyBB4Children_nil)))))))))))))))))

private def c_280 : BB4Cert := N 5 [c_168, c_169, c_170, c_171, c_172, c_173, c_174, c_191, c_192, c_193, c_194, c_195, c_196, c_229, c_230, c_279]
private theorem ok_280 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 0), none, none, none⟩ 2 false c_280 = true := by
  unfold c_280
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_168 (verifyBB4Children_cons ok_169 (verifyBB4Children_cons ok_170 (verifyBB4Children_cons ok_171 (verifyBB4Children_cons ok_172 (verifyBB4Children_cons ok_173 (verifyBB4Children_cons ok_174 (verifyBB4Children_cons ok_191 (verifyBB4Children_cons ok_192 (verifyBB4Children_cons ok_193 (verifyBB4Children_cons ok_194 (verifyBB4Children_cons ok_195 (verifyBB4Children_cons ok_196 (verifyBB4Children_cons ok_229 (verifyBB4Children_cons ok_230 (verifyBB4Children_cons ok_279 (verifyBB4Children_nil)))))))))))))))))

private def c_281 : BB4Cert := L 0 5 2
private theorem ok_281 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 1), none, none, none⟩ 2 false c_281 = true := by decide

private def c_282 : BB4Cert := L 3 1 1
private theorem ok_282 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 2), none, none, none⟩ 2 false c_282 = true := by decide

private def c_283 : BB4Cert := L 0 5 2
private theorem ok_283 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 0 0), none⟩ 3 false c_283 = true := by decide

private def c_284 : BB4Cert := L 0 6 2
private theorem ok_284 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_284 = true := by decide

private def c_285 : BB4Cert := L 3 2 1
private theorem ok_285 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 0 2), none⟩ 3 false c_285 = true := by decide

private def c_286 : BB4Cert := L 4 1 1
private theorem ok_286 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 0 3), none⟩ 3 false c_286 = true := by decide

private def c_287 : BB4Cert := L 2 3 1
private theorem ok_287 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 0), none⟩ 3 false c_287 = true := by decide

private def c_288 : BB4Cert := N 5 [L 0 6 2, L 0 7 2, L 3 3 1, L 0 8 2, C 2 4, C 0 8, N 6 [C 0 7, C 0 8, C 7 3, C 0 9, C 0 7, C 0 8, C 7 3, C 0 9, R 8 3 0, L 0 8 2, C 3 4, C 7 3, C 9 2, C 1 6, H 8, H 13], N 6 [C 0 7, C 0 8, C 0 12, C 0 9, C 0 7, C 0 8, C 0 12, C 0 9, H 32, L 0 8 2, C 3 4, C 0 11, H 10, C 1 6, H 9, H 12], L 2 6 1, L 0 7 2, L 3 3 1, C 4 2, N 7 [L 0 8 2, L 0 9 2, L 6 18 3, L 0 10 2, C 2 6, C 6 5, C 6 8, H 8, L 2 10 1, L 0 9 2, L 3 5 2, C 4 4, C 6 2, R 6 5 1, H 10, H 8], N 9 [L 0 10 2, L 0 11 2, L 1 12 1, L 0 12 2, C 2 8, C 1 10, C 1 13, H 10, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2)]⟩, L 0 11 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 0, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2)]⟩, C 4 6, C 8 2, C 6 4, H 12, H 10], N 6 [C 2 5, H 9, H 12, H 7, H 11, H 14, H 11, H 13, L 2 5 1, C 5 2, L 3 5 2, H 7, C 9 2, H 12, H 8, H 13], N 6 [C 2 5, H 13, H 7, C 0 10, C 9 8, H 11, H 15, C 0 18, L 2 5 1, C 5 2, H 7, C 4 4, H 10, H 9, H 9, H 12]]
private theorem ok_288 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 1), none⟩ 3 false c_288 = true := by decide

private def c_289 : BB4Cert := N 5 [L 0 6 2, L 0 7 2, L 3 3 1, C 3 4, C 2 4, N 6 [C 0 7, C 0 8, C 0 11, C 0 12, C 0 7, C 0 8, C 0 11, C 0 12, L 2 7 1, L 0 8 2, C 3 4, C 0 10, C 5 5, C 1 6, H 8, H 16], C 6 3, N 6 [C 0 7, C 0 8, C 7 4, C 7 4, C 0 7, C 0 8, C 7 4, C 7 4, H 8, L 0 8 2, C 3 4, C 7 4, C 5 5, C 1 6, R 9 4 0, R 7 4 0], N 7 [L 2 6 1, L 0 10 2, L 5 3 1, H 8, H 10, H 14, R 8 5 1, H 8, L 2 6 1, L 0 10 2, L 5 3 1, H 8, L 2 8 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2)]⟩, L 5 5 2, H 8], L 0 7 2, L 3 3 1, C 4 2, C 5 2, N 6 [C 2 5, C 0 9, C 1 7, H 7, H 11, C 5 6, H 13, R 1 10 3, L 2 5 1, L 0 9 2, C 5 2, H 7, R 5 5 0, C 5 4, H 8, H 14], N 8 [L 2 7 2, H 9, L 9 5 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 2, 1), (0, 2, 3), (1, 1, 0), (1, 1, 2), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, H 9, R 6 3 0, R 6 7 0, R 12 7 0, H 9, R 5 5 0, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, R 5 5 0, H 9, R 6 3 0, R 6 7 0], N 6 [C 2 5, H 7, R 7 4 0, R 8 4 0, C 9 8, C 5 6, R 7 4 1, R 7 4 0, L 2 5 1, H 7, C 5 2, C 4 4, R 5 5 0, C 5 4, R 9 4 0, R 7 4 0]]
private theorem ok_289 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 2), none⟩ 3 false c_289 = true := by decide

private def c_290 : BB4Cert := L 0 6 2
private theorem ok_290 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 0 0 0)⟩ 3 false c_290 = true := by decide

private def c_291 : BB4Cert := L 0 7 2
private theorem ok_291 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 0 0 1)⟩ 3 false c_291 = true := by decide

private def c_292 : BB4Cert := L 3 3 1
private theorem ok_292 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 0 0 2)⟩ 3 false c_292 = true := by decide

private def c_293 : BB4Cert := C 9 1
private theorem ok_293 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 0 0 3)⟩ 3 false c_293 = true := by decide

private def c_294 : BB4Cert := C 2 4
private theorem ok_294 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 0 1 0)⟩ 3 false c_294 = true := by decide

private def c_295 : BB4Cert := N 6 [C 0 7, C 0 8, C 0 11, C 7 1, C 0 7, C 0 8, C 0 11, C 7 1, L 2 7 1, L 0 8 2, C 3 4, C 0 10, H 10, C 1 6, C 5 3, R 7 1 0]
private theorem ok_295 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 0 1 1)⟩ 3 false c_295 = true := by decide

private def c_296 : BB4Cert := N 6 [C 0 7, C 0 8, C 7 3, C 7 1, C 0 7, C 0 8, C 7 3, C 7 1, H 8, L 0 8 2, C 3 4, C 7 3, C 9 2, C 1 6, C 5 3, R 7 1 0]
private theorem ok_296 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 0 1 2)⟩ 3 false c_296 = true := by decide

private def c_297 : BB4Cert := C 7 1
private theorem ok_297 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 0 1 3)⟩ 3 false c_297 = true := by decide

private def c_298 : BB4Cert := L 2 6 1
private theorem ok_298 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_298 = true := by decide

private def c_299 : BB4Cert := L 0 10 2
private theorem ok_299 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_299 = true := by decide

private def c_300 : BB4Cert := H 8
private theorem ok_300 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_300 = true := by decide

private def c_301 : BB4Cert := L 5 3 1
private theorem ok_301 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_301 = true := by decide

private def c_302 : BB4Cert := L 5 5 2
private theorem ok_302 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_302 = true := by decide

private def c_303 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 5), (7, 7), (13, 14), (15, 16), (17, 7), (18, 7), (19, 20), (21, 22), (23, 7), (24, 5), (18, 7), (25, 22), (12, 5), (26, 7), (23, 7), (27, 28), (29, 16), (12, 5), (8, 9), (30, 14), (25, 22), (13, 14), (15, 16), (17, 7), (26, 7)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (5, 6)], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 0, 7), (0, 0, 8), (0, 1, 5), (0, 2, 0), (0, 2, 1), (0, 2, 7), (0, 2, 8), (0, 4, 0), (0, 4, 1), (0, 4, 5), (0, 4, 7), (0, 4, 8), (0, 5, 5), (0, 6, 0), (0, 6, 1), (0, 6, 7), (0, 6, 8), (0, 8, 5), (0, 9, 5), (0, 12, 5), (0, 13, 0), (0, 13, 1), (0, 13, 7), (0, 13, 8), (0, 15, 0), (0, 15, 1), (0, 15, 7), (0, 15, 8), (0, 17, 0), (0, 17, 1), (0, 17, 7), (0, 17, 8), (0, 18, 0), (0, 18, 1), (0, 18, 7), (0, 18, 8), (0, 21, 0), (0, 21, 1), (0, 21, 5), (0, 21, 7), (0, 21, 8), (0, 22, 5), (0, 23, 0), (0, 23, 1), (0, 23, 7), (0, 23, 8), (0, 24, 0), (0, 24, 1), (0, 24, 5), (0, 24, 7), (0, 24, 8), (0, 25, 5), (0, 26, 0), (0, 26, 1), (0, 26, 7), (0, 26, 8), (0, 27, 5), (0, 28, 5), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 10), (1, 2, 1), (1, 2, 3), (1, 2, 8), (1, 2, 10), (1, 3, 3), (1, 3, 10), (1, 4, 0), (1, 4, 1), (1, 4, 6), (1, 4, 8), (1, 5, 0), (1, 5, 6), (1, 6, 1), (1, 6, 8), (1, 8, 0), (1, 8, 3), (1, 8, 6), (1, 8, 10), (1, 9, 0), (1, 9, 3), (1, 9, 6), (1, 9, 10), (1, 10, 3), (1, 10, 10), (1, 11, 3), (1, 11, 10), (1, 12, 0), (1, 12, 6), (1, 13, 1), (1, 13, 3), (1, 13, 8), (1, 13, 10), (1, 14, 3), (1, 14, 10), (1, 15, 1), (1, 15, 3), (1, 15, 8), (1, 15, 10), (1, 16, 3), (1, 16, 10), (1, 17, 1), (1, 17, 8), (1, 18, 1), (1, 18, 8), (1, 19, 3), (1, 19, 10), (1, 20, 3), (1, 20, 10), (1, 21, 0), (1, 21, 1), (1, 21, 6), (1, 21, 8), (1, 22, 0), (1, 22, 6), (1, 23, 1), (1, 23, 8), (1, 24, 0), (1, 24, 1), (1, 24, 6), (1, 24, 8), (1, 25, 0), (1, 25, 6), (1, 26, 1), (1, 26, 8), (1, 27, 0), (1, 27, 3), (1, 27, 6), (1, 27, 10), (1, 28, 0), (1, 28, 3), (1, 28, 6), (1, 28, 10), (1, 29, 3), (1, 29, 10), (1, 30, 3), (1, 30, 10), (2, 0, 2), (2, 0, 9), (2, 1, 2), (2, 1, 9), (2, 2, 2), (2, 2, 9), (2, 3, 2), (2, 3, 9), (2, 8, 2), (2, 8, 9), (2, 9, 2), (2, 9, 9), (2, 10, 2), (2, 10, 9), (2, 11, 2), (2, 11, 9), (2, 13, 2), (2, 13, 9), (2, 14, 2), (2, 14, 9), (2, 15, 2), (2, 15, 9), (2, 16, 2), (2, 16, 9), (2, 19, 2), (2, 19, 9), (2, 20, 2), (2, 20, 9), (2, 27, 2), (2, 27, 9), (2, 28, 2), (2, 28, 9), (2, 29, 2), (2, 29, 9), (2, 30, 2), (2, 30, 9), (3, 0, 3), (3, 0, 5), (3, 0, 6), (3, 0, 10), (3, 1, 5), (3, 1, 6), (3, 2, 3), (3, 2, 10), (3, 4, 5), (3, 4, 6), (3, 5, 5), (3, 5, 6), (3, 8, 3), (3, 8, 5), (3, 8, 6), (3, 8, 10), (3, 9, 5), (3, 9, 6), (3, 10, 3), (3, 10, 10), (3, 12, 5), (3, 12, 6), (3, 13, 3), (3, 13, 10), (3, 15, 3), (3, 15, 10), (3, 19, 3), (3, 19, 10), (3, 21, 5), (3, 21, 6), (3, 22, 5), (3, 22, 6), (3, 24, 5), (3, 24, 6), (3, 25, 5), (3, 25, 6), (3, 27, 3), (3, 27, 5), (3, 27, 6), (3, 27, 10), (3, 28, 5), (3, 28, 6), (3, 29, 3), (3, 29, 10), (3, 30, 3), (3, 30, 10)]⟩
private theorem ok_303 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_303 = true := by decide

private def c_304 : BB4Cert := H 8
private theorem ok_304 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_304 = true := by decide

private def c_305 : BB4Cert := R 11 1 0
private theorem ok_305 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_305 = true := by decide

private def c_306 : BB4Cert := L 2 6 1
private theorem ok_306 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_306 = true := by decide

private def c_307 : BB4Cert := L 0 10 2
private theorem ok_307 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_307 = true := by decide

private def c_308 : BB4Cert := H 8
private theorem ok_308 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_308 = true := by decide

private def c_309 : BB4Cert := L 5 3 1
private theorem ok_309 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_309 = true := by decide

private def c_310 : BB4Cert := H 9
private theorem ok_310 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_310 = true := by decide

private def c_311 : BB4Cert := H 11
private theorem ok_311 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_311 = true := by decide

private def c_312 : BB4Cert := H 8
private theorem ok_312 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_312 = true := by decide

private def c_313 : BB4Cert := H 10
private theorem ok_313 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_313 = true := by decide

private def c_314 : BB4Cert := N 7 [c_298, c_299, c_300, c_301, c_302, c_303, c_304, c_305, c_306, c_307, c_308, c_309, c_310, c_311, c_312, c_313]
private theorem ok_314 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 0)⟩ 3 false c_314 = true := by
  unfold c_314
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_298 (verifyBB4Children_cons ok_299 (verifyBB4Children_cons ok_300 (verifyBB4Children_cons ok_301 (verifyBB4Children_cons ok_302 (verifyBB4Children_cons ok_303 (verifyBB4Children_cons ok_304 (verifyBB4Children_cons ok_305 (verifyBB4Children_cons ok_306 (verifyBB4Children_cons ok_307 (verifyBB4Children_cons ok_308 (verifyBB4Children_cons ok_309 (verifyBB4Children_cons ok_310 (verifyBB4Children_cons ok_311 (verifyBB4Children_cons ok_312 (verifyBB4Children_cons ok_313 (verifyBB4Children_nil)))))))))))))))))

private def c_315 : BB4Cert := L 0 7 2
private theorem ok_315 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 1)⟩ 3 false c_315 = true := by decide

private def c_316 : BB4Cert := L 3 3 1
private theorem ok_316 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 2)⟩ 3 false c_316 = true := by decide

private def c_317 : BB4Cert := C 4 2
private theorem ok_317 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 0 3)⟩ 3 false c_317 = true := by decide

private def c_318 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, H 12, C 6 7, C 2 6, H 8, C 6 8, C 6 5, H 9, L 0 9 2, L 3 5 2, C 4 4, C 6 2, H 8, R 5 5 0, R 6 5 1]
private theorem ok_318 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 1 0)⟩ 3 false c_318 = true := by decide

private def c_319 : BB4Cert := N 6 [C 2 5, C 0 9, H 7, C 1 7, C 9 4, H 11, H 15, R 7 1 0, L 2 5 1, L 0 9 2, H 7, C 5 2, H 10, H 9, R 5 3 0, R 7 1 0]
private theorem ok_319 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 1 1)⟩ 3 false c_319 = true := by decide

private def c_320 : BB4Cert := N 6 [C 2 5, H 7, C 5 7, C 5 4, C 9 4, H 12, R 5 6 0, R 7 1 0, L 2 5 1, H 7, L 3 5 2, C 5 2, C 9 2, H 10, R 5 3 0, R 7 1 0]
private theorem ok_320 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 1 2)⟩ 3 false c_320 = true := by decide

private def c_321 : BB4Cert := R 7 1 0
private theorem ok_321 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), some (tr4 1 1 3)⟩ 3 false c_321 = true := by decide

private def c_322 : BB4Cert := N 5 [c_290, c_291, c_292, c_293, c_294, c_295, c_296, c_297, c_314, c_315, c_316, c_317, c_318, c_319, c_320, c_321]
private theorem ok_322 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 0 1 3), none⟩ 3 false c_322 = true := by
  unfold c_322
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_290 (verifyBB4Children_cons ok_291 (verifyBB4Children_cons ok_292 (verifyBB4Children_cons ok_293 (verifyBB4Children_cons ok_294 (verifyBB4Children_cons ok_295 (verifyBB4Children_cons ok_296 (verifyBB4Children_cons ok_297 (verifyBB4Children_cons ok_314 (verifyBB4Children_cons ok_315 (verifyBB4Children_cons ok_316 (verifyBB4Children_cons ok_317 (verifyBB4Children_cons ok_318 (verifyBB4Children_cons ok_319 (verifyBB4Children_cons ok_320 (verifyBB4Children_cons ok_321 (verifyBB4Children_nil)))))))))))))))))

private def c_323 : BB4Cert := N 6 [L 2 5 1, L 0 9 2, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 4 4 1, C 0 14, L 0 9 2, L 3 5 1, C 4 4, L 5 3 2, L 0 9 2, L 3 5 1, L 4 4 1, C 16 2, L 1 7 1, H 9, L 2 7 1], N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 4 4 1, C 0 14, L 0 9 2, L 3 5 1, C 4 4, L 5 3 2, L 0 9 2, L 3 5 1, L 4 4 1, H 17, L 1 7 1, H 10, L 2 7 1], N 9 [L 0 10 2, L 0 11 2, L 3 7 1, L 2 17 1, L 2 8 1, L 2 9 1, H 10, C 10 10, L 5 5 3, L 0 11 2, L 3 7 1, L 4 6 2, H 11, C 6 4, H 10, H 15], F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (5, 6), (7, 3), (8, 3), (4, 3), (4, 3)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 0, 7), (0, 4, 0), (0, 4, 1), (0, 4, 6), (0, 4, 7), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 2, 3), (1, 4, 1), (1, 4, 7), (1, 5, 0), (1, 5, 2), (1, 5, 4), (1, 5, 5), (1, 5, 6), (1, 6, 0), (1, 6, 2), (1, 6, 4), (1, 6, 5), (1, 6, 6), (1, 7, 3), (1, 8, 3), (2, 0, 2), (2, 2, 2), (2, 7, 2), (2, 8, 2), (3, 0, 4), (3, 1, 4), (3, 5, 4), (3, 6, 4)]⟩, N 7 [L 0 12 2, L 1 7 1, H 9, L 2 7 1, L 2 9 1, H 19, R 8 5 1, H 8, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 6), (0, 1, 7), (0, 3, 2), (0, 3, 6), (0, 3, 7), (0, 7, 2), (0, 7, 6), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 2), (2, 0, 6), (2, 0, 7), (2, 1, 7), (2, 2, 1), (2, 2, 3), (2, 2, 7), (2, 3, 7), (2, 6, 0), (2, 6, 1), (2, 6, 3), (2, 6, 7), (2, 7, 7), (3, 0, 6), (3, 3, 2), (3, 7, 2)]⟩, L 1 7 1, H 9, L 2 7 1, C 7 2, H 13, H 10, H 8], N 7 [H 11, L 1 7 1, L 3 7 1, L 2 7 1, L 2 9 1, R 8 3 0, H 8, R 9 3 1, R 11 3 0, L 1 7 1, L 3 7 1, L 2 7 1, H 9, R 8 3 0, H 8, H 11], L 2 5 1, L 0 9 2, N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 4 4 1, L 2 6 1, L 3 6 1, C 8 7, H 8, L 5 3 2, L 0 9 2, L 3 5 1, L 4 4 1, C 7 2, C 6 2, H 12, H 8], N 7 [L 0 8 2, L 0 9 2, L 3 5 1, L 4 4 1, L 2 6 1, L 4 5 1, H 8, C 9 5, L 5 3 2, L 0 9 2, L 3 5 1, L 4 4 1, H 9, C 6 2, H 8, H 13], N 8 [L 2 7 1, R 12 7 2, L 3 7 1, H 9, H 11, R 10 5 1, R 9 7 0, H 9, L 2 7 1, L 0 13 2, L 3 7 1, H 9, C 7 2, R 10 5 1, H 12, H 9], N 11 [L 0 14 2, L 0 17 2, L 12 9 1, H 12, H 14, H 16, R 7 9 0, H 12, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2)]⟩, C 6 6, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2)]⟩, H 12, C 10 2, C 8 4, H 14, H 12], N 7 [L 0 10 2, H 10, L 3 7 1, H 8, H 10, H 10, R 7 12 0, H 8, L 5 5 3, C 6 2, L 3 7 1, H 8, C 7 2, H 10, H 10, H 8], N 7 [H 9, H 11, H 8, H 15, L 2 12 1, R 6 7 0, H 8, H 14, H 9, C 6 2, H 8, L 4 6 2, H 9, H 11, H 8, H 11]]
private theorem ok_323 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 1 0 0), none⟩ 3 false c_323 = true := by decide

private def c_324 : BB4Cert := L 0 6 2
private theorem ok_324 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 1 0 1), none⟩ 3 false c_324 = true := by decide

private def c_325 : BB4Cert := L 3 2 1
private theorem ok_325 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 1 0 2), none⟩ 3 false c_325 = true := by decide

private def c_326 : BB4Cert := L 4 1 1
private theorem ok_326 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 1 0 3), none⟩ 3 false c_326 = true := by decide

private def c_327 : BB4Cert := L 0 7 2
private theorem ok_327 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 0 0 0), some (tr4 1 1 0), none⟩ 3 false c_327 = true := by decide

private def c_328 : BB4Cert := L 0 8 2
private theorem ok_328 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 0 0 1), some (tr4 1 1 0), none⟩ 3 false c_328 = true := by decide

private def c_329 : BB4Cert := L 3 4 1
private theorem ok_329 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 0 0 2), some (tr4 1 1 0), none⟩ 3 false c_329 = true := by decide

private def c_330 : BB4Cert := N 9 [L 5 5 1, L 0 13 2, H 11, H 10, H 12, H 16, H 16, H 10, L 5 5 1, L 0 13 2, H 11, H 10, H 12, H 14, H 11, H 10]
private theorem ok_330 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 0 0 3), some (tr4 1 1 0), none⟩ 3 false c_330 = true := by decide

private def c_331 : BB4Cert := L 2 5 1
private theorem ok_331 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 0 1 0), some (tr4 1 1 0), none⟩ 3 false c_331 = true := by decide

private def c_332 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, L 3 5 1, H 11, C 2 6, C 0 10, C 0 10, H 8, L 2 8 1, L 0 9 2, L 3 5 1, C 4 4, C 8 5, C 1 12, H 16, H 8]
private theorem ok_332 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 0 1 1), some (tr4 1 1 0), none⟩ 3 false c_332 = true := by decide

private def c_333 : BB4Cert := C 7 5
private theorem ok_333 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 1 1 0), none⟩ 3 false c_333 = true := by decide

private def c_334 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, L 3 5 1, H 10, C 2 6, H 8, C 12 5, C 8 6, H 9, L 0 9 2, L 3 5 1, C 4 4, C 8 5, H 8, R 7 9 0, R 8 6 0]
private theorem ok_334 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 0 1 3), some (tr4 1 1 0), none⟩ 3 false c_334 = true := by decide

private def c_335 : BB4Cert := N 8 [L 2 7 1, L 0 11 2, L 6 3 1, H 9, H 11, F ⟨[(0, 1), (2, 3), (4, 5), (5, 5), (6, 7), (5, 5), (8, 9), (10, 11), (12, 5), (5, 5), (13, 5), (5, 5), (6, 7), (6, 7)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (5, 6)], [(0, 0, 0), (0, 0, 1), (0, 0, 7), (0, 0, 8), (0, 1, 3), (0, 1, 10), (0, 3, 3), (0, 3, 10), (0, 4, 0), (0, 4, 1), (0, 4, 7), (0, 4, 8), (0, 9, 3), (0, 9, 10), (0, 11, 3), (0, 11, 10), (0, 12, 0), (0, 12, 1), (0, 12, 7), (0, 12, 8), (0, 13, 0), (0, 13, 1), (0, 13, 7), (0, 13, 8), (1, 1, 0), (1, 1, 6), (1, 2, 3), (1, 2, 10), (1, 4, 1), (1, 4, 8), (1, 6, 0), (1, 6, 6), (1, 7, 0), (1, 7, 6), (1, 8, 3), (1, 8, 10), (1, 10, 3), (1, 10, 10), (1, 12, 1), (1, 12, 8), (1, 13, 1), (1, 13, 8), (2, 0, 2), (2, 0, 6), (2, 0, 9), (2, 1, 6), (2, 2, 2), (2, 2, 9), (2, 6, 6), (2, 7, 6), (2, 8, 2), (2, 8, 9), (2, 10, 2), (2, 10, 9), (3, 0, 5), (3, 1, 5), (3, 6, 5), (3, 7, 5)]⟩, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 0, 7), (0, 1, 2), (0, 1, 3), (0, 1, 6), (0, 1, 7), (0, 3, 2), (0, 3, 6), (0, 3, 7), (0, 7, 1), (0, 7, 2), (0, 7, 6), (0, 7, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 3, 1), (1, 3, 3), (1, 3, 7), (1, 7, 1), (1, 7, 3), (1, 7, 7), (2, 0, 2), (2, 0, 6), (2, 0, 7), (2, 1, 7), (2, 2, 1), (2, 2, 3), (2, 2, 7), (2, 3, 3), (2, 3, 7), (2, 6, 0), (2, 6, 1), (2, 6, 3), (2, 6, 7), (2, 7, 3), (2, 7, 7), (3, 0, 6), (3, 3, 2), (3, 7, 2)]⟩, H 9, L 2 7 1, L 0 11 2, L 6 3 1, H 9, L 2 9 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2)]⟩, L 5 5 1, H 9]
private theorem ok_335 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 1 1 0), none⟩ 3 false c_335 = true := by decide

private def c_336 : BB4Cert := L 0 8 2
private theorem ok_336 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 1 0 1), some (tr4 1 1 0), none⟩ 3 false c_336 = true := by decide

private def c_337 : BB4Cert := L 3 4 1
private theorem ok_337 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 1 1 0), none⟩ 3 false c_337 = true := by decide

private def c_338 : BB4Cert := L 4 3 2
private theorem ok_338 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 1 0 3), some (tr4 1 1 0), none⟩ 3 false c_338 = true := by decide

private def c_339 : BB4Cert := C 5 2
private theorem ok_339 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 1 1 0), some (tr4 1 1 0), none⟩ 3 false c_339 = true := by decide

private def c_340 : BB4Cert := N 7 [L 2 6 1, L 0 10 2, L 1 8 1, H 8, H 10, H 14, H 12, H 8, L 2 6 1, L 0 10 2, C 6 2, H 8, R 8 5 1, C 8 4, H 14, H 8]
private theorem ok_340 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 1 1 1), some (tr4 1 1 0), none⟩ 3 false c_340 = true := by decide

private def c_341 : BB4Cert := N 10 [L 2 14 2, H 11, L 11 10 2, L 11 9 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 2, 1), (0, 2, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, H 11, R 8 3 0, R 7 9 0, R 6 7 0, H 11, R 6 5 0, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 3), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, R 7 5 0, H 11, R 8 3 0, R 7 9 0]
private theorem ok_341 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 1 1 2), some (tr4 1 1 0), none⟩ 3 false c_341 = true := by decide

private def c_342 : BB4Cert := N 7 [L 2 6 1, H 8, R 10 7 1, L 5 7 1, L 2 9 1, H 8, R 12 5 1, R 8 6 0, L 2 6 1, H 8, C 6 2, L 4 5 2, R 8 5 1, H 8, R 7 9 0, R 8 6 0]
private theorem ok_342 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), some (tr4 1 1 3), some (tr4 1 1 0), none⟩ 3 false c_342 = true := by decide

private def c_343 : BB4Cert := N 6 [c_327, c_328, c_329, c_330, c_331, c_332, c_333, c_334, c_335, c_336, c_337, c_338, c_339, c_340, c_341, c_342]
private theorem ok_343 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 1 1 0), none⟩ 3 false c_343 = true := by
  unfold c_343
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_327 (verifyBB4Children_cons ok_328 (verifyBB4Children_cons ok_329 (verifyBB4Children_cons ok_330 (verifyBB4Children_cons ok_331 (verifyBB4Children_cons ok_332 (verifyBB4Children_cons ok_333 (verifyBB4Children_cons ok_334 (verifyBB4Children_cons ok_335 (verifyBB4Children_cons ok_336 (verifyBB4Children_cons ok_337 (verifyBB4Children_cons ok_338 (verifyBB4Children_cons ok_339 (verifyBB4Children_cons ok_340 (verifyBB4Children_cons ok_341 (verifyBB4Children_cons ok_342 (verifyBB4Children_nil)))))))))))))))))

private def c_344 : BB4Cert := L 2 4 1
private theorem ok_344 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_344 = true := by decide

private def c_345 : BB4Cert := L 0 8 2
private theorem ok_345 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_345 = true := by decide

private def c_346 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 3 4 1, L 1 7 1, C 0 10, L 0 8 2, C 3 4, C 1 10, L 5 3 1, L 0 8 2, L 3 4 1, L 4 3 2, C 12 2, L 1 6 1, H 8, H 14]
private theorem ok_346 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_346 = true := by decide

private def c_347 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 3 4 1, L 1 7 1, C 0 10, L 0 8 2, C 3 4, C 1 10, L 5 3 1, L 0 8 2, L 3 4 1, L 4 3 2, H 13, L 1 6 1, H 9, H 13]
private theorem ok_347 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_347 = true := by decide

private def c_348 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 2, 7), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (1, 5, 7), (2, 0, 2), (2, 0, 4), (2, 1, 2), (2, 1, 4), (2, 1, 6), (2, 5, 2), (2, 5, 4), (2, 5, 6), (3, 0, 2), (3, 0, 3), (3, 0, 6), (3, 0, 7), (3, 2, 3), (3, 2, 7)]⟩, L 1 9 1, L 2 7 1, C 2 8, H 9, C 1 11, L 5 5 2, L 0 10 2, L 3 6 2, L 4 5 3, H 10, C 5 4, H 9, H 14]
private theorem ok_348 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_348 = true := by decide

private def c_349 : BB4Cert := L 0 13 2
private theorem ok_349 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 0 0 0)⟩ 3 false c_349 = true := by decide

private def c_350 : BB4Cert := L 0 14 2
private theorem ok_350 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 0 0 1)⟩ 3 false c_350 = true := by decide

private def c_351 : BB4Cert := H 20
private theorem ok_351 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 0 0 2)⟩ 3 false c_351 = true := by decide

private def c_352 : BB4Cert := L 1 13 1
private theorem ok_352 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 0 0 3)⟩ 3 false c_352 = true := by decide

private def c_353 : BB4Cert := G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 0, 7), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 2, 7), (0, 4, 0), (0, 4, 1), (0, 4, 3), (0, 4, 7), (0, 6, 0), (0, 6, 1), (0, 6, 3), (0, 6, 7), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 3, 3), (1, 3, 7), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 7), (1, 5, 0), (1, 5, 3), (1, 5, 7), (1, 6, 1), (1, 6, 3), (1, 6, 7), (1, 7, 3), (1, 7, 7), (2, 0, 2), (2, 0, 6), (2, 1, 2), (2, 1, 6), (2, 2, 2), (2, 2, 6), (2, 3, 2), (2, 3, 6), (2, 4, 2), (2, 4, 6), (2, 5, 2), (2, 5, 6), (2, 6, 2), (2, 6, 6), (2, 7, 2), (2, 7, 6), (3, 0, 6), (3, 0, 7), (3, 1, 6), (3, 1, 7), (3, 2, 6), (3, 2, 7), (3, 3, 6), (3, 3, 7), (3, 4, 6), (3, 4, 7), (3, 5, 6), (3, 5, 7), (3, 6, 6), (3, 6, 7), (3, 7, 6), (3, 7, 7)]⟩
private theorem ok_353 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 0 1 0)⟩ 3 false c_353 = true := by decide

private def c_354 : BB4Cert := C 0 16
private theorem ok_354 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 0 1 1)⟩ 3 false c_354 = true := by decide

private def c_355 : BB4Cert := H 13
private theorem ok_355 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 0 1 2)⟩ 3 false c_355 = true := by decide

private def c_356 : BB4Cert := C 1 15
private theorem ok_356 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 0 1 3)⟩ 3 false c_356 = true := by decide

private def c_357 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 5), (7, 7), (13, 14), (15, 11), (16, 7), (6, 7), (17, 14), (4, 5), (6, 7), (4, 5), (12, 5), (16, 7)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 0, 7), (0, 2, 0), (0, 2, 1), (0, 2, 6), (0, 2, 7), (0, 4, 0), (0, 4, 1), (0, 4, 6), (0, 4, 7), (0, 6, 0), (0, 6, 1), (0, 6, 6), (0, 6, 7), (0, 13, 0), (0, 13, 1), (0, 13, 6), (0, 13, 7), (0, 15, 0), (0, 15, 1), (0, 15, 6), (0, 15, 7), (0, 16, 0), (0, 16, 1), (0, 16, 6), (0, 16, 7), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 3, 3), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 4), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 5, 0), (1, 5, 2), (1, 5, 4), (1, 5, 5), (1, 5, 6), (1, 6, 1), (1, 6, 7), (1, 8, 0), (1, 8, 2), (1, 8, 3), (1, 8, 4), (1, 8, 5), (1, 8, 6), (1, 9, 0), (1, 9, 2), (1, 9, 3), (1, 9, 4), (1, 9, 5), (1, 9, 6), (1, 10, 3), (1, 11, 3), (1, 12, 0), (1, 12, 2), (1, 12, 4), (1, 12, 5), (1, 12, 6), (1, 13, 1), (1, 13, 3), (1, 13, 7), (1, 14, 3), (1, 15, 1), (1, 15, 3), (1, 15, 7), (1, 16, 1), (1, 16, 7), (1, 17, 3), (2, 0, 2), (2, 1, 2), (2, 2, 2), (2, 3, 2), (2, 8, 2), (2, 9, 2), (2, 10, 2), (2, 11, 2), (2, 13, 2), (2, 14, 2), (2, 15, 2), (2, 17, 2), (3, 0, 4), (3, 0, 5), (3, 1, 4), (3, 1, 5), (3, 4, 4), (3, 4, 5), (3, 5, 4), (3, 5, 5), (3, 8, 4), (3, 8, 5), (3, 9, 4), (3, 9, 5), (3, 12, 4), (3, 12, 5)]⟩
private theorem ok_357 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 1 0 0)⟩ 3 false c_357 = true := by decide

private def c_358 : BB4Cert := L 0 14 2
private theorem ok_358 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 1 0 1)⟩ 3 false c_358 = true := by decide

private def c_359 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 3), (7, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (4, 5)], [(0, 0, 0), (0, 0, 1), (0, 2, 0), (0, 2, 1), (0, 6, 0), (0, 6, 1), (0, 7, 0), (0, 7, 1), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 6), (1, 1, 7), (1, 2, 1), (1, 2, 5), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 6), (1, 4, 7), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 6), (1, 5, 7), (1, 6, 1), (1, 6, 5), (1, 7, 1), (1, 7, 5), (2, 0, 2), (2, 0, 6), (2, 1, 2), (2, 1, 6), (2, 4, 2), (2, 4, 6), (2, 5, 2), (2, 5, 6), (3, 0, 4), (3, 0, 5), (3, 2, 4), (3, 2, 5), (3, 6, 4), (3, 6, 5), (3, 7, 4), (3, 7, 5)]⟩
private theorem ok_359 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 1 0 2)⟩ 3 false c_359 = true := by decide

private def c_360 : BB4Cert := G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 2, 0), (0, 2, 1), (0, 4, 0), (0, 4, 1), (0, 6, 0), (0, 6, 1), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 3, 3), (1, 3, 7), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 7), (1, 5, 0), (1, 5, 3), (1, 5, 7), (1, 6, 1), (1, 6, 3), (1, 6, 7), (1, 7, 3), (1, 7, 7), (2, 0, 2), (2, 1, 2), (2, 2, 2), (2, 3, 2), (2, 4, 2), (2, 5, 2), (2, 6, 2), (2, 7, 2), (3, 0, 6), (3, 0, 7), (3, 1, 6), (3, 1, 7), (3, 2, 6), (3, 2, 7), (3, 3, 6), (3, 3, 7), (3, 4, 6), (3, 4, 7), (3, 5, 6), (3, 5, 7), (3, 6, 6), (3, 6, 7), (3, 7, 6), (3, 7, 7)]⟩
private theorem ok_360 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 1 0 3)⟩ 3 false c_360 = true := by decide

private def c_361 : BB4Cert := H 14
private theorem ok_361 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 1 1 0)⟩ 3 false c_361 = true := by decide

private def c_362 : BB4Cert := C 5 8
private theorem ok_362 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 1 1 1)⟩ 3 false c_362 = true := by decide

private def c_363 : BB4Cert := H 13
private theorem ok_363 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 1 1 2)⟩ 3 false c_363 = true := by decide

private def c_364 : BB4Cert := H 18
private theorem ok_364 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), some (tr4 1 1 3)⟩ 3 false c_364 = true := by decide

private def c_365 : BB4Cert := N 12 [c_349, c_350, c_351, c_352, c_353, c_354, c_355, c_356, c_357, c_358, c_359, c_360, c_361, c_362, c_363, c_364]
private theorem ok_365 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_365 = true := by
  unfold c_365
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_349 (verifyBB4Children_cons ok_350 (verifyBB4Children_cons ok_351 (verifyBB4Children_cons ok_352 (verifyBB4Children_cons ok_353 (verifyBB4Children_cons ok_354 (verifyBB4Children_cons ok_355 (verifyBB4Children_cons ok_356 (verifyBB4Children_cons ok_357 (verifyBB4Children_cons ok_358 (verifyBB4Children_cons ok_359 (verifyBB4Children_cons ok_360 (verifyBB4Children_cons ok_361 (verifyBB4Children_cons ok_362 (verifyBB4Children_cons ok_363 (verifyBB4Children_cons ok_364 (verifyBB4Children_nil)))))))))))))))))

private def c_366 : BB4Cert := N 6 [L 0 11 2, C 1 6, H 8, L 1 11 1, R 0 7 2, H 12, R 7 3 1, R 1 7 3, R 8 3 0, L 1 6 1, H 8, R 7 3 0, C 9 2, H 10, H 8, H 11]
private theorem ok_366 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_366 = true := by decide

private def c_367 : BB4Cert := N 6 [H 10, C 1 6, G ⟨3, [0, 1, 2, 5], [0, 1, 2, 3, 4, 5, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 2, 1), (0, 2, 5), (1, 1, 0), (1, 1, 1), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 7), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (1, 5, 7), (2, 0, 2), (2, 0, 4), (2, 1, 0), (2, 1, 2), (2, 1, 4), (2, 5, 0), (2, 5, 2), (2, 5, 4), (3, 0, 2), (3, 0, 3), (3, 0, 6), (3, 0, 7), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 2, 4), (3, 2, 5), (3, 2, 6), (3, 2, 7)]⟩, H 10, R 0 7 2, C 0 16, H 15, R 1 7 3, H 36, L 1 6 1, L 3 6 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 2, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 2), (2, 1, 2), (2, 2, 2), (2, 3, 2), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, H 10, C 5 6, H 9, H 10]
private theorem ok_367 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_367 = true := by decide

private def c_368 : BB4Cert := L 2 4 1
private theorem ok_368 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_368 = true := by decide

private def c_369 : BB4Cert := L 0 8 2
private theorem ok_369 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_369 = true := by decide

private def c_370 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 3 4 1, L 1 7 1, L 2 5 1, L 3 5 1, C 7 5, H 7, L 5 3 1, L 0 8 2, L 3 4 1, L 4 3 2, C 6 2, C 5 2, H 10, H 7]
private theorem ok_370 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_370 = true := by decide

private def c_371 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 3 4 1, L 1 7 1, L 2 5 1, C 4 4, H 7, C 1 9, L 5 3 1, L 0 8 2, L 3 4 1, L 4 3 2, H 8, C 5 2, H 7, H 12]
private theorem ok_371 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_371 = true := by decide

private def c_372 : BB4Cert := N 7 [L 2 6 1, R 6 7 2, L 6 8 1, H 8, H 10, R 6 5 1, R 6 8 1, H 8, L 2 6 1, L 0 12 2, L 3 6 2, H 8, C 6 2, R 6 5 1, H 10, H 8]
private theorem ok_372 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_372 = true := by decide

private def c_373 : BB4Cert := N 9 [L 2 8 2, L 1 10 1, L 10 6 1, H 10, H 12, H 14, R 6 7 1, H 10, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2)]⟩, C 5 6, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 0, 2)]⟩, H 10, C 8 2, C 6 4, H 12, H 10]
private theorem ok_373 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_373 = true := by decide

private def c_374 : BB4Cert := N 6 [L 0 9 2, H 9, H 13, H 7, H 11, H 14, H 11, H 11, L 5 5 2, C 5 2, L 3 6 2, H 7, C 9 2, H 12, H 8, H 11]
private theorem ok_374 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_374 = true := by decide

private def c_375 : BB4Cert := N 6 [H 8, H 11, H 7, C 1 9, L 9 11 1, H 11, H 13, R 1 14 3, H 8, C 5 2, H 7, L 4 5 3, H 10, H 9, H 9, H 10]
private theorem ok_375 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_375 = true := by decide

private def c_376 : BB4Cert := N 5 [c_344, c_345, c_346, c_347, c_348, c_365, c_366, c_367, c_368, c_369, c_370, c_371, c_372, c_373, c_374, c_375]
private theorem ok_376 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 1 1 1), none⟩ 3 false c_376 = true := by
  unfold c_376
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_344 (verifyBB4Children_cons ok_345 (verifyBB4Children_cons ok_346 (verifyBB4Children_cons ok_347 (verifyBB4Children_cons ok_348 (verifyBB4Children_cons ok_365 (verifyBB4Children_cons ok_366 (verifyBB4Children_cons ok_367 (verifyBB4Children_cons ok_368 (verifyBB4Children_cons ok_369 (verifyBB4Children_cons ok_370 (verifyBB4Children_cons ok_371 (verifyBB4Children_cons ok_372 (verifyBB4Children_cons ok_373 (verifyBB4Children_cons ok_374 (verifyBB4Children_cons ok_375 (verifyBB4Children_nil)))))))))))))))))

private def c_377 : BB4Cert := N 5 [L 2 4 1, N 6 [L 0 7 2, L 0 8 2, L 3 4 1, H 9, H 13, L 0 8 2, C 3 4, H 12, L 2 7 1, L 0 8 2, L 3 4 1, L 4 3 2, R 5 7 1, L 1 6 1, H 8, H 12], L 3 4 1, N 6 [L 0 7 2, L 0 8 2, L 3 4 1, L 6 3 1, H 8, L 0 8 2, C 3 4, C 9 4, H 8, L 0 8 2, L 3 4 1, L 4 3 2, H 8, L 1 6 1, C 5 4, R 9 4 0], N 8 [L 0 9 2, L 0 10 2, H 13, L 7 3 1, L 2 7 1, H 9, C 2 8, C 9 4, H 10, L 0 10 2, L 3 6 2, L 4 5 3, L 2 9 1, H 9, C 5 4, R 9 4 0], N 6 [C 0 12, C 1 6, H 8, H 9, R 0 7 2, H 12, R 5 9 0, H 9, L 2 12 1, L 1 6 1, H 8, C 5 8, R 5 5 0, H 10, H 8, H 9], R 6 3 0, N 6 [C 0 12, C 1 6, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 2, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, L 10 3 1, R 0 7 2, H 13, R 9 4 0, R 6 4 0, H 8, L 1 6 1, L 3 6 2, R 4 8 0, R 5 5 0, H 11, R 7 4 1, R 6 4 0], L 2 4 1, N 6 [L 0 7 2, L 0 8 2, L 3 4 1, H 9, L 2 5 1, C 0 10, L 0 9 2, H 7, L 2 7 1, L 0 8 2, L 3 4 1, L 4 3 2, L 0 10 2, C 5 6, C 5 2, H 7], L 3 4 1, N 6 [L 0 7 2, L 0 8 2, L 3 4 1, L 6 3 1, L 2 5 1, H 7, C 4 4, C 7 4, H 8, L 0 8 2, L 3 4 1, L 4 3 2, L 4 5 2, H 7, C 5 2, R 7 4 0], C 5 2, N 6 [C 2 8, C 0 10, C 1 12, H 7, H 11, C 5 6, R 5 7 0, H 9, L 2 8 1, L 0 10 2, C 5 2, H 7, R 5 5 0, C 5 4, H 8, H 9], N 8 [L 2 12 2, H 9, L 9 8 2, L 10 3 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 2, 1), (0, 2, 3), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, H 9, R 6 3 0, R 7 4 1, R 5 7 1, H 9, R 5 5 0, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 1, 1), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 3), (3, 3, 3)]⟩, R 5 5 0, H 9, R 6 3 0, R 7 4 1], N 6 [C 2 8, H 7, R 7 6 0, L 8 3 1, L 9 11 1, C 5 6, R 9 4 0, R 6 4 0, L 2 8 1, H 7, C 5 2, L 4 5 3, R 5 5 0, C 5 4, R 7 4 1, R 6 4 0]]
private theorem ok_377 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 1 1 2), none⟩ 3 false c_377 = true := by decide

private def c_378 : BB4Cert := N 5 [L 2 4 1, N 6 [L 0 7 2, L 0 8 2, L 3 4 1, R 14 1 0, L 0 15 3, L 0 8 2, C 3 4, R 10 1 0, L 2 7 1, L 0 8 2, L 3 4 1, L 4 3 2, H 12, L 1 6 1, L 0 10 2, R 10 1 0], N 6 [L 0 7 2, L 0 8 2, L 3 4 1, R 14 1 0, H 8, L 0 8 2, C 3 4, R 10 1 0, H 8, L 0 8 2, L 3 4 1, L 4 3 2, H 8, L 1 6 1, L 3 6 1, R 10 1 0], R 14 1 0, L 2 7 1, N 6 [H 10, C 1 6, H 17, R 7 1 0, R 0 7 2, C 0 16, H 14, R 7 1 0, H 10, L 1 6 1, L 3 7 2, H 13, H 10, H 15, R 5 3 0, R 7 1 0], N 6 [L 0 11 2, C 1 6, R 10 3 1, R 7 1 0, R 0 7 2, H 14, R 7 3 1, R 7 1 0, H 8, L 1 6 1, L 3 7 2, R 7 3 0, C 9 2, H 12, R 5 3 0, R 7 1 0], R 7 1 0, L 2 4 1, N 6 [L 0 7 2, L 0 8 2, L 3 4 1, L 0 13 2, L 2 5 1, C 0 10, H 7, L 0 9 2, L 2 7 1, L 0 8 2, L 3 4 1, L 4 3 2, H 8, H 11, H 7, C 5 2], N 6 [L 0 7 2, L 0 8 2, L 3 4 1, L 3 9 1, L 2 5 1, H 7, C 7 5, L 3 5 1, H 8, L 0 8 2, L 3 4 1, L 4 3 2, C 6 2, H 7, R 5 5 1, C 5 2], L 4 3 2, N 7 [L 2 6 1, H 8, L 6 8 1, H 10, L 2 11 1, H 8, R 6 8 1, R 6 5 1, L 2 6 1, H 8, L 3 6 2, L 4 7 3, C 6 2, H 8, R 5 5 0, R 6 5 1], N 6 [H 8, C 0 10, H 7, H 10, C 9 4, H 11, H 12, R 7 1 0, H 8, L 0 10 2, H 7, C 5 2, H 10, H 9, R 5 3 0, R 7 1 0], N 6 [L 0 9 2, H 7, C 5 8, C 5 4, C 9 4, H 12, R 5 6 0, R 7 1 0, H 10, H 7, L 3 6 2, C 5 2, C 9 2, H 10, R 5 3 0, R 7 1 0], R 7 1 0]
private theorem ok_378 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, some (tr4 1 1 3), none⟩ 3 false c_378 = true := by decide

private def c_379 : BB4Cert := N 4 [c_283, c_284, c_285, c_286, c_287, c_288, c_289, c_322, c_323, c_324, c_325, c_326, c_343, c_376, c_377, c_378]
private theorem ok_379 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 0 3), none, none, none⟩ 3 false c_379 = true := by
  unfold c_379
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_283 (verifyBB4Children_cons ok_284 (verifyBB4Children_cons ok_285 (verifyBB4Children_cons ok_286 (verifyBB4Children_cons ok_287 (verifyBB4Children_cons ok_288 (verifyBB4Children_cons ok_289 (verifyBB4Children_cons ok_322 (verifyBB4Children_cons ok_323 (verifyBB4Children_cons ok_324 (verifyBB4Children_cons ok_325 (verifyBB4Children_cons ok_326 (verifyBB4Children_cons ok_343 (verifyBB4Children_cons ok_376 (verifyBB4Children_cons ok_377 (verifyBB4Children_cons ok_378 (verifyBB4Children_nil)))))))))))))))))

private def c_380 : BB4Cert := L 0 6 2
private theorem ok_380 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 0 0 0), none, none⟩ 2 false c_380 = true := by decide

private def c_381 : BB4Cert := L 0 7 2
private theorem ok_381 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 0 0 1), none, none⟩ 2 false c_381 = true := by decide

private def c_382 : BB4Cert := N 8 [C 4 5, C 0 12, C 4 10, N 9 [C 2 8, H 11, C 4 10, H 11, L 4 16 2, C 4 9, R 4 9 2, H 10, L 2 8 1, H 11, C 5 5, H 11, L 4 14 2, C 4 7, L 4 16 3, H 10], L 4 16 3, L 4 14 2, R 4 8 2, N 9 [L 4 14 2, C 4 7, L 4 16 3, H 11, R 0 10 2, L 4 18 3, R 4 9 2, R 9 1 0, R 7 3 0, L 4 7 2, L 4 14 2, H 11, R 4 8 2, L 4 16 3, L 13 20 1, R 9 1 0], L 4 5 1, L 0 12 2, L 4 10 1, N 9 [L 2 8 1, H 11, L 4 10 1, H 11, L 4 14 1, H 11, L 4 16 2, H 11, L 2 8 1, H 11, L 5 5 2, H 11, L 4 12 1, C 8 2, C 4 12, H 11], L 4 14 3, L 4 12 2, L 4 16 4, N 9 [L 4 12 2, C 8 2, C 4 12, H 10, L 4 18 4, L 4 16 3, R 4 9 2, R 9 1 0, L 4 12 2, H 11, L 4 12 2, H 10, L 4 16 4, L 4 14 3, L 4 18 5, R 9 1 0]]
private theorem ok_382 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 0 0 2), none, none⟩ 2 false c_382 = true := by decide

private def c_383 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 4 6 1, L 6 1 1, N 8 [C 2 7, C 0 11, C 0 11, H 9, H 15, C 4 8, R 4 8 2, R 0 10 2, L 2 7 1, L 0 11 2, C 5 4, H 9, H 13, C 4 6, H 14, H 16], L 0 8 2, C 3 4, N 8 [C 0 9, C 0 10, C 4 8, C 9 1, C 0 9, C 0 10, C 4 8, C 9 1, H 10, L 0 10 2, C 3 6, C 7 2, C 4 7, C 1 8, C 12 4, R 9 1 0], N 8 [L 2 7 1, L 0 11 2, L 5 4 1, H 9, H 17, L 4 8 1, L 2 11 1, H 12, L 2 7 1, L 0 11 2, L 5 4 1, H 9, H 15, L 4 6 1, H 12, L 4 6 1], L 0 8 2, L 3 4 2, L 6 1 1, N 8 [C 4 5, C 0 12, H 10, H 9, H 15, H 14, R 4 8 2, R 4 8 2, L 4 5 1, L 0 12 2, H 10, H 9, H 13, H 12, H 14, H 14], L 1 6 1, N 10 [L 0 11 2, L 0 12 2, L 4 10 1, H 14, H 12, L 0 12 2, C 3 8, C 8 10, H 12, L 0 12 2, L 3 8 2, L 9 3 1, H 12, L 1 10 1, C 7 4, R 8 10 2], N 8 [C 4 5, H 9, C 4 10, R 11 1 0, H 17, L 0 16 2, R 4 8 2, R 9 1 0, L 4 5 1, H 9, L 3 8 2, L 9 3 1, H 15, L 1 12 1, C 12 4, R 9 1 0]]
private theorem ok_383 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 0 0 3), none, none⟩ 3 false c_383 = true := by decide

private def c_384 : BB4Cert := C 2 4
private theorem ok_384 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 0 1 0), none, none⟩ 2 false c_384 = true := by decide

private def c_385 : BB4Cert := N 6 [C 0 7, C 0 8, C 4 6, N 7 [C 0 8, C 0 9, C 4 7, C 7 1, C 0 8, C 0 9, C 4 7, C 7 1, H 10, L 0 9 2, C 3 5, L 7 1 1, C 4 6, C 1 7, R 4 7 1, R 7 1 0], C 0 7, C 0 8, C 4 6, N 7 [C 0 8, C 0 9, C 4 7, C 7 1, C 0 8, C 0 9, C 4 7, C 7 1, R 6 3 0, L 0 9 2, C 3 5, L 7 1 1, C 4 6, C 1 7, R 4 7 1, R 7 1 0], L 2 7 1, L 0 8 2, C 3 4, N 7 [L 0 8 2, L 0 9 2, H 11, L 7 1 1, C 2 6, C 6 2, C 0 10, H 8, H 10, L 0 9 2, L 3 5 2, L 7 1 1, C 4 4, H 9, C 4 8, H 8], C 4 5, C 1 6, R 4 6 1, N 7 [C 2 6, C 6 2, C 0 10, H 8, R 0 8 1, C 4 7, R 4 7 1, R 7 1 0, H 13, H 9, C 5 3, H 8, R 4 6 1, C 4 5, R 4 7 1, R 7 1 0]]
private theorem ok_385 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 0 1 1), none, none⟩ 2 false c_385 = true := by decide

private def c_386 : BB4Cert := C 4 6
private theorem ok_386 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 0 1 2), none, none⟩ 2 false c_386 = true := by decide

private def c_387 : BB4Cert := N 6 [C 0 7, C 0 8, C 4 6, N 7 [C 0 8, C 0 9, C 4 7, C 7 1, C 0 8, C 0 9, C 4 7, C 7 1, H 9, L 0 9 2, C 3 5, L 7 1 1, C 4 6, C 1 7, R 4 7 1, R 7 1 0], C 0 7, C 0 8, C 4 6, N 7 [C 0 8, C 0 9, C 4 7, C 7 1, C 0 8, C 0 9, C 4 7, C 7 1, H 9, L 0 9 2, C 3 5, L 7 1 1, C 4 6, C 1 7, R 4 7 1, R 7 1 0], N 8 [C 2 7, C 0 11, H 10, C 6 3, R 0 9 1, C 4 8, R 4 8 1, H 9, L 2 7 1, L 0 11 2, C 5 4, L 6 3 1, R 4 7 1, C 4 6, R 4 8 1, H 9], L 0 8 2, C 3 4, N 7 [L 0 8 2, L 0 9 2, H 10, L 7 1 1, C 2 6, H 8, C 4 9, C 6 2, H 9, L 0 9 2, L 3 5 2, L 7 1 1, C 4 4, H 8, R 4 9 1, L 6 3 1], C 4 5, C 1 6, R 4 6 1, N 7 [C 2 6, H 8, C 4 9, C 6 2, R 0 8 1, C 4 7, R 4 7 1, R 7 1 0, C 10 5, H 8, C 5 3, R 6 3 0, R 4 6 1, C 4 5, R 4 7 1, R 7 1 0]]
private theorem ok_387 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 0 1 3), none, none⟩ 3 false c_387 = true := by decide

private def c_388 : BB4Cert := L 2 6 1
private theorem ok_388 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_388 = true := by decide

private def c_389 : BB4Cert := L 0 10 2
private theorem ok_389 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_389 = true := by decide

private def c_390 : BB4Cert := L 5 3 1
private theorem ok_390 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_390 = true := by decide

private def c_391 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, L 4 8 1, H 9, C 0 12, L 0 10 2, C 3 6, H 9, L 6 3 2, L 0 10 2, L 3 6 2, H 9, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, L 1 8 1, L 2 10 1, H 9]
private theorem ok_391 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 3 false c_391 = true := by decide

private def c_392 : BB4Cert := L 2 10 1
private theorem ok_392 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_392 = true := by decide

private def c_393 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_393 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_393 = true := by decide

private def c_394 : BB4Cert := R 4 10 2
private theorem ok_394 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_394 = true := by decide

private def c_395 : BB4Cert := C 4 7
private theorem ok_395 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 0 0)⟩ 3 false c_395 = true := by decide

private def c_396 : BB4Cert := C 1 8
private theorem ok_396 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 0 1)⟩ 3 false c_396 = true := by decide

private def c_397 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 4), (2, 3), (4, 4)], [(0, 1), (2, 3), (4, 1), (5, 6), (0, 1), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 0, 6), (0, 1, 1), (0, 1, 6), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 3, 6), (1, 1, 0), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 3, 0), (1, 3, 2), (1, 3, 3), (1, 3, 4), (1, 3, 5), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 3), (2, 3, 0), (2, 3, 3), (3, 2, 1), (3, 2, 6)]⟩
private theorem ok_397 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 0 2)⟩ 3 false c_397 = true := by decide

private def c_398 : BB4Cert := H 9
private theorem ok_398 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 0 3)⟩ 3 false c_398 = true := by decide

private def c_399 : BB4Cert := R 0 9 2
private theorem ok_399 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 1 0)⟩ 3 false c_399 = true := by decide

private def c_400 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (2, 3), (6, 6), (4, 5), (6, 6)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 1), (0, 1, 5), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 3, 1), (0, 3, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (0, 8, 1), (0, 8, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 4, 2), (2, 4, 3), (2, 5, 2), (2, 5, 3), (3, 2, 1), (3, 2, 5), (3, 7, 1), (3, 7, 5)]⟩
private theorem ok_400 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_400 = true := by decide

private def c_401 : BB4Cert := R 4 8 2
private theorem ok_401 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 1 2)⟩ 3 false c_401 = true := by decide

private def c_402 : BB4Cert := H 9
private theorem ok_402 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 1 3)⟩ 3 false c_402 = true := by decide

private def c_403 : BB4Cert := H 11
private theorem ok_403 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 0 0)⟩ 3 false c_403 = true := by decide

private def c_404 : BB4Cert := L 1 8 1
private theorem ok_404 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 0 1)⟩ 3 false c_404 = true := by decide

private def c_405 : BB4Cert := L 2 10 1
private theorem ok_405 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 0 2)⟩ 3 false c_405 = true := by decide

private def c_406 : BB4Cert := H 9
private theorem ok_406 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 0 3)⟩ 3 false c_406 = true := by decide

private def c_407 : BB4Cert := R 4 7 2
private theorem ok_407 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_407 = true := by decide

private def c_408 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (4, 4), (4, 4), (6, 7), (4, 5), (4, 4)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 1), (0, 1, 5), (0, 2, 1), (0, 2, 5), (0, 3, 1), (0, 3, 5), (0, 6, 1), (0, 6, 5), (0, 7, 1), (0, 7, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 5, 2), (2, 5, 3), (3, 2, 1), (3, 2, 5), (3, 6, 1), (3, 6, 5)]⟩
private theorem ok_408 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_408 = true := by decide

private def c_409 : BB4Cert := L 13 12 1
private theorem ok_409 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 1 2)⟩ 3 false c_409 = true := by decide

private def c_410 : BB4Cert := H 9
private theorem ok_410 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 1 3)⟩ 3 false c_410 = true := by decide

private def c_411 : BB4Cert := N 8 [c_395, c_396, c_397, c_398, c_399, c_400, c_401, c_402, c_403, c_404, c_405, c_406, c_407, c_408, c_409, c_410]
private theorem ok_411 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 3 false c_411 = true := by
  unfold c_411
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_395 (verifyBB4Children_cons ok_396 (verifyBB4Children_cons ok_397 (verifyBB4Children_cons ok_398 (verifyBB4Children_cons ok_399 (verifyBB4Children_cons ok_400 (verifyBB4Children_cons ok_401 (verifyBB4Children_cons ok_402 (verifyBB4Children_cons ok_403 (verifyBB4Children_cons ok_404 (verifyBB4Children_cons ok_405 (verifyBB4Children_cons ok_406 (verifyBB4Children_cons ok_407 (verifyBB4Children_cons ok_408 (verifyBB4Children_cons ok_409 (verifyBB4Children_cons ok_410 (verifyBB4Children_nil)))))))))))))))))

private def c_412 : BB4Cert := L 2 6 1
private theorem ok_412 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_412 = true := by decide

private def c_413 : BB4Cert := L 0 10 2
private theorem ok_413 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_413 = true := by decide

private def c_414 : BB4Cert := L 5 3 1
private theorem ok_414 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_414 = true := by decide

private def c_415 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, L 5 8 1, H 9, L 2 7 1, H 10, C 5 4, H 11, L 6 3 2, L 0 10 2, L 3 6 2, H 9, L 4 5 1, C 7 2, L 2 8 1, H 11]
private theorem ok_415 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 3 false c_415 = true := by decide

private def c_416 : BB4Cert := L 2 8 1
private theorem ok_416 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_416 = true := by decide

private def c_417 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_417 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_417 = true := by decide

private def c_418 : BB4Cert := L 4 5 1
private theorem ok_418 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_418 = true := by decide

private def c_419 : BB4Cert := C 4 5
private theorem ok_419 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 0 0)⟩ 3 false c_419 = true := by decide

private def c_420 : BB4Cert := H 10
private theorem ok_420 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 0 1)⟩ 3 false c_420 = true := by decide

private def c_421 : BB4Cert := L 2 8 1
private theorem ok_421 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 0 2)⟩ 3 false c_421 = true := by decide

private def c_422 : BB4Cert := H 11
private theorem ok_422 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 0 3)⟩ 3 false c_422 = true := by decide

private def c_423 : BB4Cert := L 11 9 1
private theorem ok_423 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 1 0)⟩ 3 false c_423 = true := by decide

private def c_424 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 6), (2, 3), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 1), (0, 1, 5), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 6, 0), (0, 6, 1), (0, 6, 4), (0, 6, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 4, 3), (2, 5, 3), (3, 3, 1), (3, 3, 5), (3, 6, 1), (3, 6, 5)]⟩
private theorem ok_424 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_424 = true := by decide

private def c_425 : BB4Cert := R 4 8 2
private theorem ok_425 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 1 2)⟩ 3 false c_425 = true := by decide

private def c_426 : BB4Cert := H 9
private theorem ok_426 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 0 1 3)⟩ 3 false c_426 = true := by decide

private def c_427 : BB4Cert := L 4 5 1
private theorem ok_427 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 0 0)⟩ 3 false c_427 = true := by decide

private def c_428 : BB4Cert := C 7 2
private theorem ok_428 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 0 1)⟩ 3 false c_428 = true := by decide

private def c_429 : BB4Cert := L 2 8 1
private theorem ok_429 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 0 2)⟩ 3 false c_429 = true := by decide

private def c_430 : BB4Cert := H 11
private theorem ok_430 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 0 3)⟩ 3 false c_430 = true := by decide

private def c_431 : BB4Cert := L 11 7 1
private theorem ok_431 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_431 = true := by decide

private def c_432 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 1), (0, 1, 5), (0, 3, 1), (0, 3, 5), (0, 5, 1), (0, 5, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 4, 3), (3, 3, 1), (3, 3, 5), (3, 5, 1), (3, 5, 5)]⟩
private theorem ok_432 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_432 = true := by decide

private def c_433 : BB4Cert := L 13 10 1
private theorem ok_433 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 1 2)⟩ 3 false c_433 = true := by decide

private def c_434 : BB4Cert := H 9
private theorem ok_434 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, some (tr4 1 1 3)⟩ 3 false c_434 = true := by decide

private def c_435 : BB4Cert := N 8 [c_419, c_420, c_421, c_422, c_423, c_424, c_425, c_426, c_427, c_428, c_429, c_430, c_431, c_432, c_433, c_434]
private theorem ok_435 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 3 false c_435 = true := by
  unfold c_435
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_419 (verifyBB4Children_cons ok_420 (verifyBB4Children_cons ok_421 (verifyBB4Children_cons ok_422 (verifyBB4Children_cons ok_423 (verifyBB4Children_cons ok_424 (verifyBB4Children_cons ok_425 (verifyBB4Children_cons ok_426 (verifyBB4Children_cons ok_427 (verifyBB4Children_cons ok_428 (verifyBB4Children_cons ok_429 (verifyBB4Children_cons ok_430 (verifyBB4Children_cons ok_431 (verifyBB4Children_cons ok_432 (verifyBB4Children_cons ok_433 (verifyBB4Children_cons ok_434 (verifyBB4Children_nil)))))))))))))))))

private def c_436 : BB4Cert := N 7 [c_388, c_389, c_390, c_391, c_392, c_393, c_394, c_411, c_412, c_413, c_414, c_415, c_416, c_417, c_418, c_435]
private theorem ok_436 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 0), none, none⟩ 2 false c_436 = true := by
  unfold c_436
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_388 (verifyBB4Children_cons ok_389 (verifyBB4Children_cons ok_390 (verifyBB4Children_cons ok_391 (verifyBB4Children_cons ok_392 (verifyBB4Children_cons ok_393 (verifyBB4Children_cons ok_394 (verifyBB4Children_cons ok_411 (verifyBB4Children_cons ok_412 (verifyBB4Children_cons ok_413 (verifyBB4Children_cons ok_414 (verifyBB4Children_cons ok_415 (verifyBB4Children_cons ok_416 (verifyBB4Children_cons ok_417 (verifyBB4Children_cons ok_418 (verifyBB4Children_cons ok_435 (verifyBB4Children_nil)))))))))))))))))

private def c_437 : BB4Cert := L 0 7 2
private theorem ok_437 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 1), none, none⟩ 2 false c_437 = true := by decide

private def c_438 : BB4Cert := L 3 3 2
private theorem ok_438 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 2), none, none⟩ 2 false c_438 = true := by decide

private def c_439 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, N 9 [L 4 6 1, L 0 13 2, H 11, H 10, H 14, H 18, H 13, H 10, L 4 6 1, L 0 13 2, H 11, H 10, H 12, H 14, H 11, H 10], L 6 1 1, L 2 5 1, N 7 [L 0 8 2, L 0 9 2, H 12, L 0 10 2, C 2 6, C 0 10, C 4 10, H 8, L 2 8 1, L 0 9 2, L 3 5 2, C 6 2, C 4 4, C 4 6, H 9, H 8], C 5 2, N 7 [L 0 8 2, L 0 9 2, H 10, C 11 1, C 2 6, H 8, C 4 10, C 9 1, H 9, L 0 9 2, L 3 5 2, C 6 2, C 4 4, H 8, C 7 2, R 9 1 0], N 8 [L 2 7 1, L 0 11 2, L 5 4 1, H 9, H 13, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 7), (3, 3), (8, 3), (9, 3), (4, 5), (4, 5)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 0, 7), (0, 1, 1), (0, 1, 7), (0, 4, 0), (0, 4, 1), (0, 4, 6), (0, 4, 7), (0, 5, 1), (0, 5, 7), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 2, 3), (1, 4, 1), (1, 4, 7), (1, 6, 0), (1, 6, 2), (1, 6, 4), (1, 6, 5), (1, 6, 6), (1, 7, 0), (1, 7, 2), (1, 7, 4), (1, 7, 5), (1, 7, 6), (1, 8, 3), (1, 9, 3), (2, 0, 2), (2, 0, 3), (2, 2, 2), (2, 2, 3), (2, 8, 2), (2, 8, 3), (2, 9, 2), (2, 9, 3), (3, 0, 4), (3, 1, 4), (3, 6, 4), (3, 7, 4)]⟩, L 2 9 1, H 9, L 2 7 1, L 0 11 2, L 5 4 1, H 9, H 11, H 14, H 10, H 9], L 0 8 2, L 3 4 2, L 6 1 1, L 4 3 1, N 7 [L 2 6 1, L 0 10 2, L 5 3 1, H 8, H 12, H 16, R 4 10 2, H 8, L 2 6 1, L 0 10 2, L 5 3 1, H 8, H 10, H 12, H 9, H 8], N 8 [L 0 9 2, L 0 10 2, H 11, L 7 5 1, L 2 7 1, H 9, C 5 4, C 7 9, H 10, L 0 10 2, L 3 6 2, L 6 3 2, L 4 5 1, H 9, C 7 2, R 7 9 1], N 7 [L 2 6 1, H 8, L 5 3 1, R 16 1 0, L 2 11 1, H 8, R 4 10 2, R 9 1 0, L 2 6 1, H 8, L 5 3 1, L 6 3 2, L 4 7 1, H 8, C 7 2, R 9 1 0]]
private theorem ok_439 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 0 3), none, none⟩ 3 false c_439 = true := by decide

private def c_440 : BB4Cert := C 4 2
private theorem ok_440 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 1 0), none, none⟩ 2 false c_440 = true := by decide

private def c_441 : BB4Cert := N 6 [C 2 5, C 0 9, C 1 7, N 7 [C 0 8, C 0 9, C 4 7, H 8, C 0 8, C 0 9, C 4 7, H 8, C 6 3, L 0 9 2, C 3 5, H 8, C 4 6, C 1 7, R 4 7 1, H 8], R 0 7 1, C 4 6, R 4 6 1, N 7 [C 4 6, C 1 7, R 4 7 1, H 9, R 0 8 1, R 0 9 1, R 4 7 1, R 7 1 0, R 6 3 0, L 1 7 1, R 3 5 0, H 9, R 4 6 1, R 1 7 2, R 4 7 1, R 7 1 0], L 2 5 1, L 0 9 2, C 5 2, N 7 [L 0 8 2, L 0 9 2, L 1 12 1, H 8, C 2 6, H 9, C 1 8, H 9, L 6 3 1, L 0 9 2, L 3 5 2, H 8, C 4 4, C 6 2, C 4 6, H 9], R 4 5 1, C 4 4, R 4 6 1, N 7 [C 4 4, C 6 2, C 4 6, H 8, R 0 8 1, R 4 7 1, R 4 7 1, R 7 1 0, H 11, H 9, R 5 3 0, H 8, R 4 6 1, R 4 5 1, R 4 7 1, R 7 1 0]]
private theorem ok_441 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 1 1), none, none⟩ 2 false c_441 = true := by decide

private def c_442 : BB4Cert := R 4 6 1
private theorem ok_442 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 1 2), none, none⟩ 2 false c_442 = true := by decide

private def c_443 : BB4Cert := N 6 [C 2 5, N 7 [C 0 8, C 0 9, C 4 7, H 8, C 0 8, C 0 9, C 4 7, H 8, L 2 8 1, L 0 9 2, C 3 5, H 8, C 4 6, C 1 7, R 4 7 1, H 8], N 8 [C 2 7, H 9, C 7 2, C 4 9, R 0 9 1, C 4 8, R 4 8 1, R 8 1 0, L 2 7 1, H 9, C 5 4, H 12, R 4 7 1, C 4 6, R 4 8 1, R 8 1 0], N 8 [C 0 9, C 0 10, C 4 8, C 8 1, C 0 9, C 0 10, C 4 8, C 8 1, H 10, L 0 10 2, C 3 6, L 8 1 1, C 4 7, C 1 8, C 6 9, R 8 1 0], R 0 7 1, C 4 6, R 4 6 1, N 7 [C 4 6, C 1 7, R 4 7 1, C 10 1, R 0 8 1, R 0 9 1, R 4 7 1, R 7 1 0, H 9, L 1 7 1, R 3 5 0, L 12 1 1, R 4 6 1, R 1 7 2, R 4 7 1, R 7 1 0], L 2 5 1, N 7 [L 0 8 2, L 0 9 2, H 12, H 8, C 2 6, C 0 10, H 9, L 0 10 2, L 2 8 1, L 0 9 2, L 3 5 2, H 8, C 4 4, C 4 6, H 9, C 6 2], C 5 2, N 8 [L 0 9 2, L 0 10 2, H 11, L 8 1 1, L 2 7 1, H 9, C 5 4, C 7 2, H 10, L 0 10 2, L 3 6 2, L 8 1 1, L 4 5 1, H 9, L 6 5 1, L 6 3 1], R 4 5 1, C 4 4, R 4 6 1, N 7 [C 4 4, H 8, C 7 2, C 6 2, R 0 8 1, R 4 7 1, R 4 7 1, R 7 1 0, R 6 5 1, H 8, R 5 3 0, R 6 3 0, R 4 6 1, R 4 5 1, R 4 7 1, R 7 1 0]]
private theorem ok_443 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), some (tr4 1 1 3), none, none⟩ 3 false c_443 = true := by decide

private def c_444 : BB4Cert := N 5 [c_380, c_381, c_382, c_383, c_384, c_385, c_386, c_387, c_436, c_437, c_438, c_439, c_440, c_441, c_442, c_443]
private theorem ok_444 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 0), none, none, none⟩ 2 false c_444 = true := by
  unfold c_444
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_380 (verifyBB4Children_cons ok_381 (verifyBB4Children_cons ok_382 (verifyBB4Children_cons ok_383 (verifyBB4Children_cons ok_384 (verifyBB4Children_cons ok_385 (verifyBB4Children_cons ok_386 (verifyBB4Children_cons ok_387 (verifyBB4Children_cons ok_436 (verifyBB4Children_cons ok_437 (verifyBB4Children_cons ok_438 (verifyBB4Children_cons ok_439 (verifyBB4Children_cons ok_440 (verifyBB4Children_cons ok_441 (verifyBB4Children_cons ok_442 (verifyBB4Children_cons ok_443 (verifyBB4Children_nil)))))))))))))))))

private def c_445 : BB4Cert := C 2 3
private theorem ok_445 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 1 1 1), none, none, none⟩ 2 false c_445 = true := by decide

private def c_446 : BB4Cert := C 0 7
private theorem ok_446 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 1 1 1), none, none, none⟩ 2 false c_446 = true := by decide

private def c_447 : BB4Cert := N 5 [C 0 6, C 0 7, C 1 6, N 6 [C 0 7, C 0 8, C 1 7, C 6 1, C 0 7, C 0 8, C 1 7, C 6 1, C 4 4, L 0 8 2, C 3 4, L 6 1 1, H 15, C 1 6, H 15, R 6 1 0], C 0 6, C 0 7, C 1 6, N 6 [C 0 7, C 0 8, C 1 7, C 6 1, C 0 7, C 0 8, C 1 7, C 6 1, C 4 4, L 0 8 2, C 3 4, L 6 1 1, H 11, C 1 6, H 11, R 6 1 0], C 4 3, L 0 7 2, C 3 3, N 6 [L 0 7 2, L 0 8 2, L 1 7 1, L 6 1 1, C 2 5, C 1 8, C 5 2, H 7, L 4 4 1, L 0 8 2, L 3 4 2, L 6 1 1, L 5 3 1, C 4 3, H 8, H 7], C 8 2, C 1 5, R 5 5 0, N 6 [C 2 5, C 1 8, C 5 2, H 7, R 0 7 1, H 12, R 1 7 2, R 6 1 0, L 2 5 1, L 1 8 1, H 8, H 7, H 11, H 10, H 11, R 6 1 0]]
private theorem ok_447 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 1 1 1), none, none, none⟩ 2 false c_447 = true := by decide

private def c_448 : BB4Cert := N 5 [C 0 6, C 0 7, C 1 6, N 6 [C 0 7, C 0 8, C 1 7, C 6 1, C 0 7, C 0 8, C 1 7, C 6 1, C 4 4, L 0 8 2, C 3 4, L 6 1 1, H 10, C 1 6, H 10, R 6 1 0], C 0 6, C 0 7, C 1 6, N 6 [C 0 7, C 0 8, C 1 7, C 6 1, C 0 7, C 0 8, C 1 7, C 6 1, C 4 4, L 0 8 2, C 3 4, L 6 1 1, H 10, C 1 6, H 10, R 6 1 0], C 4 3, L 0 7 2, C 3 3, N 6 [L 0 7 2, L 0 8 2, L 1 7 1, L 6 1 1, C 2 5, C 0 10, H 7, C 5 2, L 4 4 1, L 0 8 2, L 3 4 2, L 6 1 1, H 8, C 4 3, H 7, L 5 3 1], N 9 [L 0 10 2, L 0 11 2, L 1 10 1, H 10, C 2 8, H 11, C 1 11, C 5 5, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, L 0 11 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 10, C 8 2, C 4 6, R 7 5 2, R 5 5 0], C 1 5, N 9 [L 0 10 2, L 0 11 2, L 1 10 1, H 10, C 2 8, H 11, C 1 11, C 5 5, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, L 0 11 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, H 10, C 8 2, C 4 6, R 6 5 1, R 5 5 0], N 6 [C 2 5, C 0 10, H 7, C 5 2, R 0 7 1, H 11, R 1 7 2, R 6 1 0, L 2 5 1, L 0 10 2, H 7, R 5 3 0, H 10, H 9, H 10, R 6 1 0]]
private theorem ok_448 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 1 1 1), none, none, none⟩ 3 false c_448 = true := by decide

private def c_449 : BB4Cert := R 0 5 1
private theorem ok_449 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 1 1 1), none, none, none⟩ 2 false c_449 = true := by decide

private def c_450 : BB4Cert := L 0 10 2
private theorem ok_450 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 0 0 0), none, none⟩ 2 false c_450 = true := by decide

private def c_451 : BB4Cert := L 0 11 2
private theorem ok_451 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 0 0 1), none, none⟩ 2 false c_451 = true := by decide

private def c_452 : BB4Cert := L 1 10 1
private theorem ok_452 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 0 0 2), none, none⟩ 2 false c_452 = true := by decide

private def c_453 : BB4Cert := N 10 [L 0 11 2, L 0 12 2, L 1 11 1, L 10 1 1, C 4 8, L 0 12 2, C 3 8, H 12, L 4 8 2, L 0 12 2, L 3 8 3, L 10 1 1, H 18, L 1 10 1, H 18, H 12]
private theorem ok_453 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 0 0 3), none, none⟩ 3 false c_453 = true := by decide

private def c_454 : BB4Cert := C 2 8
private theorem ok_454 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 0 1 0), none, none⟩ 2 false c_454 = true := by decide

private def c_455 : BB4Cert := C 0 12
private theorem ok_455 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 0 1 1), none, none⟩ 2 false c_455 = true := by decide

private def c_456 : BB4Cert := C 1 11
private theorem ok_456 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 0 1 2), none, none⟩ 2 false c_456 = true := by decide

private def c_457 : BB4Cert := N 10 [C 0 11, C 0 12, C 1 11, H 11, C 0 11, C 0 12, C 1 11, H 11, C 4 8, L 0 12 2, C 3 8, H 11, C 6 5, C 1 10, C 7 5, H 11]
private theorem ok_457 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 0 1 3), none, none⟩ 3 false c_457 = true := by decide

private def c_458 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_458 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 0), none, none⟩ 2 false c_458 = true := by decide

private def c_459 : BB4Cert := L 0 11 2
private theorem ok_459 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 1), none, none⟩ 2 false c_459 = true := by decide

private def c_460 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_460 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 2), none, none⟩ 2 false c_460 = true := by decide

private def c_461 : BB4Cert := L 0 11 2
private theorem ok_461 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 0), none⟩ 3 false c_461 = true := by decide

private def c_462 : BB4Cert := L 0 12 2
private theorem ok_462 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 1), none⟩ 3 false c_462 = true := by decide

private def c_463 : BB4Cert := L 1 11 1
private theorem ok_463 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 2), none⟩ 3 false c_463 = true := by decide

private def c_464 : BB4Cert := L 10 1 1
private theorem ok_464 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 0 3), none⟩ 3 false c_464 = true := by decide

private def c_465 : BB4Cert := H 26
private theorem ok_465 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 0), none⟩ 3 false c_465 = true := by decide

private def c_466 : BB4Cert := C 0 14
private theorem ok_466 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 1), none⟩ 3 false c_466 = true := by decide

private def c_467 : BB4Cert := C 9 2
private theorem ok_467 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 2), none⟩ 3 false c_467 = true := by decide

private def c_468 : BB4Cert := H 11
private theorem ok_468 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 0 1 3), none⟩ 3 false c_468 = true := by decide

private def c_469 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 5), (7, 7), (13, 14), (15, 11), (16, 7), (6, 7), (17, 14), (4, 5), (6, 7), (4, 5), (12, 5), (16, 7)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 6), (0, 0, 7), (0, 1, 0), (0, 1, 1), (0, 1, 6), (0, 1, 7), (0, 4, 0), (0, 4, 1), (0, 4, 6), (0, 4, 7), (0, 5, 0), (0, 5, 1), (0, 5, 6), (0, 5, 7), (0, 8, 0), (0, 8, 1), (0, 8, 6), (0, 8, 7), (0, 9, 0), (0, 9, 1), (0, 9, 6), (0, 9, 7), (0, 12, 0), (0, 12, 1), (0, 12, 6), (0, 12, 7), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 2, 0), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 3, 0), (1, 3, 2), (1, 3, 4), (1, 3, 5), (1, 3, 6), (1, 4, 1), (1, 4, 3), (1, 4, 7), (1, 5, 1), (1, 5, 7), (1, 6, 3), (1, 8, 0), (1, 8, 1), (1, 8, 2), (1, 8, 4), (1, 8, 5), (1, 8, 6), (1, 8, 7), (1, 9, 0), (1, 9, 1), (1, 9, 2), (1, 9, 4), (1, 9, 5), (1, 9, 6), (1, 9, 7), (1, 10, 0), (1, 10, 2), (1, 10, 4), (1, 10, 5), (1, 10, 6), (1, 11, 0), (1, 11, 2), (1, 11, 4), (1, 11, 5), (1, 11, 6), (1, 12, 1), (1, 12, 7), (1, 13, 0), (1, 13, 2), (1, 13, 3), (1, 13, 4), (1, 13, 5), (1, 13, 6), (1, 14, 0), (1, 14, 2), (1, 14, 4), (1, 14, 5), (1, 14, 6), (1, 15, 0), (1, 15, 2), (1, 15, 3), (1, 15, 4), (1, 15, 5), (1, 15, 6), (1, 16, 3), (1, 17, 0), (1, 17, 2), (1, 17, 4), (1, 17, 5), (1, 17, 6), (2, 0, 2), (2, 0, 3), (2, 2, 2), (2, 2, 3), (2, 4, 2), (2, 4, 3), (2, 6, 2), (2, 6, 3), (2, 13, 2), (2, 13, 3), (2, 15, 2), (2, 15, 3), (2, 16, 2), (2, 16, 3), (3, 0, 4), (3, 1, 4), (3, 2, 4), (3, 3, 4), (3, 8, 4), (3, 9, 4), (3, 10, 4), (3, 11, 4), (3, 13, 4), (3, 14, 4), (3, 15, 4), (3, 17, 4)]⟩
private theorem ok_469 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 0), none⟩ 3 false c_469 = true := by decide

private def c_470 : BB4Cert := L 0 12 2
private theorem ok_470 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 1), none⟩ 3 false c_470 = true := by decide

private def c_471 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (9, 10), (6, 6), (4, 5), (6, 6), (4, 5), (6, 6)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (6, 7), (0, 1), (4, 5)], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 4, 0), (0, 4, 1), (0, 5, 0), (0, 5, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 2, 0), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 6), (1, 2, 7), (1, 3, 0), (1, 3, 2), (1, 3, 4), (1, 3, 6), (1, 4, 1), (1, 4, 5), (1, 5, 1), (1, 5, 5), (1, 7, 0), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 7, 6), (1, 7, 7), (1, 8, 0), (1, 8, 2), (1, 8, 4), (1, 8, 6), (1, 9, 0), (1, 9, 2), (1, 9, 3), (1, 9, 4), (1, 9, 6), (1, 9, 7), (1, 10, 0), (1, 10, 2), (1, 10, 4), (1, 10, 6), (2, 0, 2), (2, 0, 3), (2, 0, 6), (2, 0, 7), (2, 2, 2), (2, 2, 3), (2, 2, 6), (2, 2, 7), (2, 7, 2), (2, 7, 3), (2, 7, 6), (2, 7, 7), (2, 9, 2), (2, 9, 3), (2, 9, 6), (2, 9, 7), (3, 0, 4), (3, 1, 4), (3, 4, 4), (3, 5, 4)]⟩
private theorem ok_471 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 2), none⟩ 3 false c_471 = true := by decide

private def c_472 : BB4Cert := L 10 1 1
private theorem ok_472 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 0 3), none⟩ 3 false c_472 = true := by decide

private def c_473 : BB4Cert := L 8 3 1
private theorem ok_473 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 0), none⟩ 3 false c_473 = true := by decide

private def c_474 : BB4Cert := H 24
private theorem ok_474 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 1), none⟩ 3 false c_474 = true := by decide

private def c_475 : BB4Cert := H 12
private theorem ok_475 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 2), none⟩ 3 false c_475 = true := by decide

private def c_476 : BB4Cert := H 11
private theorem ok_476 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), some (tr4 1 1 3), none⟩ 3 false c_476 = true := by decide

private def c_477 : BB4Cert := N 10 [c_461, c_462, c_463, c_464, c_465, c_466, c_467, c_468, c_469, c_470, c_471, c_472, c_473, c_474, c_475, c_476]
private theorem ok_477 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 0 3), none, none⟩ 3 false c_477 = true := by
  unfold c_477
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_461 (verifyBB4Children_cons ok_462 (verifyBB4Children_cons ok_463 (verifyBB4Children_cons ok_464 (verifyBB4Children_cons ok_465 (verifyBB4Children_cons ok_466 (verifyBB4Children_cons ok_467 (verifyBB4Children_cons ok_468 (verifyBB4Children_cons ok_469 (verifyBB4Children_cons ok_470 (verifyBB4Children_cons ok_471 (verifyBB4Children_cons ok_472 (verifyBB4Children_cons ok_473 (verifyBB4Children_cons ok_474 (verifyBB4Children_cons ok_475 (verifyBB4Children_cons ok_476 (verifyBB4Children_nil)))))))))))))))))

private def c_478 : BB4Cert := C 8 2
private theorem ok_478 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 1 0), none, none⟩ 2 false c_478 = true := by decide

private def c_479 : BB4Cert := C 4 6
private theorem ok_479 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 1 1), none, none⟩ 2 false c_479 = true := by decide

private def c_480 : BB4Cert := R 7 5 2
private theorem ok_480 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 1 2), none, none⟩ 2 false c_480 = true := by decide

private def c_481 : BB4Cert := N 10 [C 2 9, C 0 13, H 12, H 12, R 0 11 1, C 5 6, R 1 11 2, H 11, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, C 0 14, C 9 2, H 12, R 6 5 1, C 7 4, R 7 5 2, H 11]
private theorem ok_481 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), some (tr4 1 1 3), none, none⟩ 3 false c_481 = true := by decide

private def c_482 : BB4Cert := N 9 [c_450, c_451, c_452, c_453, c_454, c_455, c_456, c_457, c_458, c_459, c_460, c_477, c_478, c_479, c_480, c_481]
private theorem ok_482 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 1), none, none, none⟩ 2 false c_482 = true := by
  unfold c_482
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_450 (verifyBB4Children_cons ok_451 (verifyBB4Children_cons ok_452 (verifyBB4Children_cons ok_453 (verifyBB4Children_cons ok_454 (verifyBB4Children_cons ok_455 (verifyBB4Children_cons ok_456 (verifyBB4Children_cons ok_457 (verifyBB4Children_cons ok_458 (verifyBB4Children_cons ok_459 (verifyBB4Children_cons ok_460 (verifyBB4Children_cons ok_477 (verifyBB4Children_cons ok_478 (verifyBB4Children_cons ok_479 (verifyBB4Children_cons ok_480 (verifyBB4Children_cons ok_481 (verifyBB4Children_nil)))))))))))))))))

private def c_483 : BB4Cert := R 1 5 2
private theorem ok_483 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 1 1 1), none, none, none⟩ 2 false c_483 = true := by decide

private def c_484 : BB4Cert := N 5 [N 9 [L 0 10 2, L 0 11 2, L 1 10 1, L 0 11 2, C 2 8, C 0 12, C 1 11, H 10, H 12, L 0 11 2, H 12, L 0 11 2, C 8 2, C 4 6, R 7 5 2, H 10], C 1 5, N 9 [L 0 10 2, L 0 11 2, L 1 10 1, L 1 11 1, C 2 8, C 1 12, C 1 11, H 10, H 12, L 0 11 2, H 12, L 1 11 1, C 8 2, C 4 6, R 6 5 1, H 10], N 7 [C 0 8, C 0 9, C 1 8, C 8 1, C 0 8, C 0 9, C 1 8, C 8 1, C 4 5, L 0 9 2, C 3 5, L 8 1 1, H 11, C 1 7, H 11, C 6 2], R 0 6 1, R 0 7 1, R 1 6 2, R 5 1 0, R 4 3 0, L 1 5 1, R 3 3 0, N 7 [L 0 8 2, L 0 9 2, L 1 8 1, L 8 1 1, R 0 12 1, C 0 11, H 8, L 10 1 1, H 20, L 0 9 2, H 19, L 8 1 1, H 9, R 1 9 2, H 8, R 8 3 0], N 9 [L 8 12 1, G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 5), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (0, 4, 0), (0, 4, 1), (0, 5, 0), (0, 5, 1), (0, 5, 2), (0, 5, 4), (0, 5, 5), (0, 6, 0), (0, 6, 1), (0, 7, 0), (0, 7, 1), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 4), (1, 3, 5), (1, 4, 4), (1, 4, 5), (1, 5, 0), (1, 5, 1), (1, 5, 4), (1, 5, 5), (1, 6, 4), (1, 6, 5), (1, 7, 0), (1, 7, 1), (1, 7, 4), (1, 7, 5), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (2, 4, 2), (2, 4, 3), (2, 5, 2), (2, 5, 3), (2, 6, 2), (2, 6, 3), (2, 7, 2), (2, 7, 3), (3, 0, 2), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 4, 2), (3, 6, 0), (3, 6, 2), (3, 6, 4)]⟩, L 8 12 1, R 4 8 0, R 2 8 1, R 4 6 0, R 1 11 2, H 10, H 12, L 8 7 1, H 12, H 13, C 8 2, R 4 6 0, R 7 5 2, H 10], R 1 5 2, N 9 [R 16 20 1, G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 5), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (0, 4, 0), (0, 4, 1), (0, 5, 0), (0, 5, 1), (0, 5, 5), (0, 6, 0), (0, 6, 1), (0, 7, 0), (0, 7, 1), (1, 0, 1), (1, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 2, 1), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 4), (1, 3, 5), (1, 4, 1), (1, 4, 4), (1, 4, 5), (1, 5, 0), (1, 5, 1), (1, 5, 4), (1, 5, 5), (1, 6, 1), (1, 6, 4), (1, 6, 5), (1, 7, 0), (1, 7, 1), (1, 7, 4), (1, 7, 5), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4), (2, 1, 5), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (2, 4, 2), (2, 4, 3), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (2, 6, 2), (2, 6, 3), (2, 7, 2), (2, 7, 3), (3, 0, 0), (3, 0, 2), (3, 0, 4), (3, 2, 0), (3, 2, 2), (3, 2, 4), (3, 4, 0), (3, 4, 2), (3, 4, 4), (3, 6, 0), (3, 6, 2), (3, 6, 4)]⟩, L 9 12 1, R 3 8 0, R 2 8 1, R 4 6 0, R 1 11 2, H 10, H 12, H 17, H 12, H 12, C 8 2, R 4 6 0, R 6 5 1, H 10], R 5 1 0]
private theorem ok_484 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 1), none, none, none⟩ 3 false c_484 = true := by decide

private def c_485 : BB4Cert := L 2 3 1
private theorem ok_485 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 1 1 1), none, none, none⟩ 2 false c_485 = true := by decide

private def c_486 : BB4Cert := L 0 7 2
private theorem ok_486 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 1 1 1), none, none, none⟩ 2 false c_486 = true := by decide

private def c_487 : BB4Cert := N 5 [L 0 6 2, L 0 7 2, L 1 6 1, N 6 [L 0 7 2, L 0 8 2, L 1 7 1, L 6 1 1, C 4 4, L 0 8 2, C 3 4, H 8, L 4 4 1, L 0 8 2, L 3 4 2, L 6 1 1, H 10, L 1 6 1, H 10, H 8], C 2 4, C 3 4, C 1 7, N 6 [C 0 7, C 0 8, C 1 7, H 7, C 0 7, C 0 8, C 1 7, H 7, C 4 4, L 0 8 2, C 3 4, H 7, C 5 5, C 1 6, C 5 5, H 7], L 4 3 1, L 0 7 2, L 3 3 2, N 6 [L 0 7 2, L 0 8 2, L 1 7 1, L 6 1 1, L 2 5 1, L 3 5 2, C 5 2, H 7, L 4 4 1, L 0 8 2, L 3 4 2, L 6 1 1, L 5 3 1, L 4 3 1, H 8, H 7], C 5 2, C 4 2, R 5 5 0, N 6 [C 2 5, C 3 5, H 8, H 8, R 0 7 1, C 5 6, R 1 7 2, H 7, L 2 5 1, L 3 5 2, C 5 2, H 8, R 5 5 0, C 5 4, R 5 5 0, H 7]]
private theorem ok_487 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 1 1), none, none, none⟩ 2 false c_487 = true := by decide

private def c_488 : BB4Cert := N 5 [L 0 6 2, L 0 7 2, L 1 6 1, N 6 [L 0 7 2, L 0 8 2, L 1 7 1, L 6 1 1, C 4 4, L 0 8 2, C 3 4, C 9 1, L 4 4 1, L 0 8 2, L 3 4 2, L 6 1 1, H 15, L 1 6 1, H 15, R 11 1 0], C 2 4, N 7 [L 0 8 2, L 0 9 2, L 1 8 1, L 7 1 1, C 2 6, C 6 2, H 8, C 0 10, L 4 5 1, L 0 9 2, L 3 5 2, L 7 1 1, H 9, C 4 4, H 8, H 13], N 6 [C 0 7, C 0 8, C 1 7, H 7, C 0 7, C 0 8, C 1 7, H 7, C 4 4, L 0 8 2, C 3 4, H 7, C 9 2, C 1 6, R 6 5 0, H 7], N 7 [C 0 8, C 0 9, C 1 8, C 7 1, C 0 8, C 0 9, C 1 8, C 7 1, C 4 5, L 0 9 2, C 3 5, L 7 1 1, H 11, C 1 7, H 11, R 7 1 0], L 4 3 1, L 0 7 2, L 3 3 2, N 6 [L 0 7 2, L 0 8 2, L 1 7 1, L 6 1 1, L 2 5 1, C 6 2, H 7, C 5 2, L 4 4 1, L 0 8 2, L 3 4 2, L 6 1 1, H 8, L 4 3 1, H 7, L 5 3 1], N 7 [L 0 8 2, L 0 9 2, L 1 8 1, H 8, C 2 6, H 9, C 1 9, C 6 5, L 4 5 1, L 0 9 2, L 3 5 2, H 8, C 6 2, C 4 4, R 6 5 1, R 6 5 1], C 4 2, N 6 [C 2 5, H 8, C 1 8, H 12, R 0 7 1, H 13, R 1 7 2, H 7, L 2 5 1, H 8, L 3 5 2, C 5 2, C 9 2, C 4 6, R 6 5 0, H 7], N 7 [H 9, C 4 4, H 8, C 6 2, R 0 8 1, H 12, R 1 8 2, R 7 1 0, H 9, R 5 5 0, H 8, R 5 3 0, H 11, H 10, H 11, R 7 1 0]]
private theorem ok_488 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 1), none, none, none⟩ 3 false c_488 = true := by decide

private def c_489 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_489 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 0), none, none⟩ 2 false c_489 = true := by decide

private def c_490 : BB4Cert := R 4 7 1
private theorem ok_490 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 1), none, none⟩ 2 false c_490 = true := by decide

private def c_491 : BB4Cert := L 1 10 2
private theorem ok_491 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 2), none, none⟩ 2 false c_491 = true := by decide

private def c_492 : BB4Cert := L 0 10 3
private theorem ok_492 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 0 0)⟩ 3 false c_492 = true := by decide

private def c_493 : BB4Cert := L 0 11 3
private theorem ok_493 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 0 1)⟩ 3 false c_493 = true := by decide

private def c_494 : BB4Cert := L 1 10 2
private theorem ok_494 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 0 2)⟩ 3 false c_494 = true := by decide

private def c_495 : BB4Cert := H 10
private theorem ok_495 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 0 3)⟩ 3 false c_495 = true := by decide

private def c_496 : BB4Cert := C 4 7
private theorem ok_496 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 1 0)⟩ 3 false c_496 = true := by decide

private def c_497 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (4, 5)], [(0, 1), (2, 3), (0, 4), (5, 5), (2, 3), (5, 5)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 4), (0, 6, 0), (0, 6, 1), (0, 6, 2), (0, 6, 4), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 4, 2), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 4), (2, 0, 2), (2, 1, 3), (2, 5, 3), (3, 0, 4), (3, 3, 4), (3, 6, 4)]⟩
private theorem ok_497 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 1 1)⟩ 3 false c_497 = true := by decide

private def c_498 : BB4Cert := C 3 7
private theorem ok_498 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 1 2)⟩ 3 false c_498 = true := by decide

private def c_499 : BB4Cert := H 10
private theorem ok_499 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 1 3)⟩ 3 false c_499 = true := by decide

private def c_500 : BB4Cert := H 21
private theorem ok_500 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 0 0)⟩ 3 false c_500 = true := by decide

private def c_501 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (0, 4), (5, 5), (6, 7), (5, 5), (0, 4), (5, 5)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 4), (0, 3, 6), (0, 5, 0), (0, 5, 1), (0, 5, 2), (0, 5, 4), (0, 5, 6), (1, 0, 6), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 6), (1, 1, 7), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 4), (1, 4, 6), (1, 4, 7), (2, 0, 2), (2, 0, 6), (2, 1, 3), (2, 1, 7), (2, 4, 3), (2, 4, 7), (3, 0, 4), (3, 3, 4), (3, 5, 4)]⟩
private theorem ok_501 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 0 1)⟩ 3 false c_501 = true := by decide

private def c_502 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (0, 4), (5, 5), (6, 7), (5, 5), (0, 4), (5, 5)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 4), (0, 3, 6), (0, 5, 0), (0, 5, 1), (0, 5, 2), (0, 5, 4), (0, 5, 6), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 6), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 4), (1, 4, 6), (2, 0, 2), (2, 0, 6), (2, 1, 3), (2, 1, 7), (2, 4, 3), (2, 4, 7), (3, 0, 4), (3, 3, 4), (3, 5, 4)]⟩
private theorem ok_502 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 0 2)⟩ 3 false c_502 = true := by decide

private def c_503 : BB4Cert := H 10
private theorem ok_503 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 0 3)⟩ 3 false c_503 = true := by decide

private def c_504 : BB4Cert := R 4 7 1
private theorem ok_504 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 1 0)⟩ 3 false c_504 = true := by decide

private def c_505 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (0, 4), (5, 5), (2, 3), (5, 5)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 4), (0, 5, 0), (0, 5, 1), (0, 5, 2), (0, 5, 4), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 4), (2, 0, 2), (2, 1, 3), (2, 4, 3), (3, 0, 4), (3, 3, 4), (3, 5, 4)]⟩
private theorem ok_505 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 1 1)⟩ 3 false c_505 = true := by decide

private def c_506 : BB4Cert := R 3 7 0
private theorem ok_506 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 1 2)⟩ 3 false c_506 = true := by decide

private def c_507 : BB4Cert := H 10
private theorem ok_507 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 1 3)⟩ 3 false c_507 = true := by decide

private def c_508 : BB4Cert := N 9 [c_492, c_493, c_494, c_495, c_496, c_497, c_498, c_499, c_500, c_501, c_502, c_503, c_504, c_505, c_506, c_507]
private theorem ok_508 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 0 3), none, none⟩ 3 false c_508 = true := by
  unfold c_508
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_492 (verifyBB4Children_cons ok_493 (verifyBB4Children_cons ok_494 (verifyBB4Children_cons ok_495 (verifyBB4Children_cons ok_496 (verifyBB4Children_cons ok_497 (verifyBB4Children_cons ok_498 (verifyBB4Children_cons ok_499 (verifyBB4Children_cons ok_500 (verifyBB4Children_cons ok_501 (verifyBB4Children_cons ok_502 (verifyBB4Children_cons ok_503 (verifyBB4Children_cons ok_504 (verifyBB4Children_cons ok_505 (verifyBB4Children_cons ok_506 (verifyBB4Children_cons ok_507 (verifyBB4Children_nil)))))))))))))))))

private def c_509 : BB4Cert := R 2 7 1
private theorem ok_509 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 1 0), none, none⟩ 2 false c_509 = true := by decide

private def c_510 : BB4Cert := R 4 5 0
private theorem ok_510 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 1 1), none, none⟩ 2 false c_510 = true := by decide

private def c_511 : BB4Cert := R 1 10 2
private theorem ok_511 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 1 2), none, none⟩ 2 false c_511 = true := by decide

private def c_512 : BB4Cert := N 9 [C 0 15, C 1 9, C 1 15, H 10, R 0 10 1, R 0 11 1, R 1 10 2, H 10, R 4 7 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 1), (3, 0, 3), (3, 2, 1), (3, 2, 3)]⟩, R 3 7 0, H 10, R 5 5 1, R 1 9 2, R 6 5 2, H 10]
private theorem ok_512 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 0 1 3), none, none⟩ 3 false c_512 = true := by decide

private def c_513 : BB4Cert := L 7 5 1
private theorem ok_513 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 1 0 0), none, none⟩ 2 false c_513 = true := by decide

private def c_514 : BB4Cert := L 7 19 1
private theorem ok_514 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 1 0 1), none, none⟩ 2 false c_514 = true := by decide

private def c_515 : BB4Cert := L 7 5 1
private theorem ok_515 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 1 0 2), none, none⟩ 2 false c_515 = true := by decide

private def c_516 : BB4Cert := N 9 [H 22, L 0 11 3, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (0, 1), (4, 5), (6, 7), (8, 8), (0, 1), (9, 10), (8, 8), (11, 7), (4, 5), (0, 1)], [(0, 0, 0), (0, 0, 1), (0, 0, 7), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 4), (0, 3, 6), (0, 3, 7), (0, 3, 9), (0, 3, 11), (0, 5, 0), (0, 5, 1), (0, 5, 2), (0, 5, 4), (0, 5, 6), (0, 5, 7), (0, 5, 9), (0, 5, 11), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 6), (1, 1, 7), (1, 1, 9), (1, 1, 11), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 4, 6), (1, 4, 7), (1, 4, 9), (1, 4, 10), (1, 4, 11), (2, 0, 2), (2, 0, 6), (2, 0, 9), (2, 0, 11), (2, 1, 3), (2, 1, 7), (2, 1, 10), (2, 4, 3), (2, 4, 7), (2, 4, 10), (3, 0, 5), (3, 0, 10), (3, 3, 5), (3, 3, 10), (3, 5, 5), (3, 5, 10)]⟩, H 10, C 7 6, H 13, H 11, H 12, L 7 5 1, L 7 15 1, L 7 5 1, H 10, H 12, C 7 4, C 8 2, H 12]
private theorem ok_516 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 1 0 3), none, none⟩ 3 false c_516 = true := by decide

private def c_517 : BB4Cert := C 7 2
private theorem ok_517 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 1 1 0), none, none⟩ 2 false c_517 = true := by decide

private def c_518 : BB4Cert := R 4 5 0
private theorem ok_518 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 1 1 1), none, none⟩ 2 false c_518 = true := by decide

private def c_519 : BB4Cert := R 6 5 2
private theorem ok_519 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 1 1 2), none, none⟩ 2 false c_519 = true := by decide

private def c_520 : BB4Cert := N 9 [C 2 11, C 4 6, H 11, H 12, R 0 10 1, C 5 6, R 1 10 2, H 10, L 7 9 1, C 7 4, C 8 2, H 12, R 5 5 1, C 6 4, R 6 5 2, H 10]
private theorem ok_520 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), some (tr4 1 1 3), none, none⟩ 3 false c_520 = true := by decide

private def c_521 : BB4Cert := N 8 [c_489, c_490, c_491, c_508, c_509, c_510, c_511, c_512, c_513, c_514, c_515, c_516, c_517, c_518, c_519, c_520]
private theorem ok_521 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 1), none, none, none⟩ 2 false c_521 = true := by
  unfold c_521
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_489 (verifyBB4Children_cons ok_490 (verifyBB4Children_cons ok_491 (verifyBB4Children_cons ok_508 (verifyBB4Children_cons ok_509 (verifyBB4Children_cons ok_510 (verifyBB4Children_cons ok_511 (verifyBB4Children_cons ok_512 (verifyBB4Children_cons ok_513 (verifyBB4Children_cons ok_514 (verifyBB4Children_cons ok_515 (verifyBB4Children_cons ok_516 (verifyBB4Children_cons ok_517 (verifyBB4Children_cons ok_518 (verifyBB4Children_cons ok_519 (verifyBB4Children_cons ok_520 (verifyBB4Children_nil)))))))))))))))))

private def c_522 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, L 1 8 1, N 8 [L 0 9 2, L 0 10 2, L 1 9 1, L 8 1 1, C 4 6, L 0 10 2, C 3 6, H 10, L 4 6 2, L 0 10 2, L 3 6 3, L 8 1 1, H 14, L 1 8 1, H 14, H 10], C 2 6, C 1 8, C 1 9, N 8 [C 0 9, C 0 10, C 1 9, H 9, C 0 9, C 0 10, C 1 9, H 9, C 4 6, L 0 10 2, C 3 6, H 9, C 5 5, C 1 8, C 5 5, H 9], G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, L 0 9 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩, N 8 [L 0 9 2, L 0 10 2, L 1 9 1, L 8 1 1, H 16, C 4 6, C 7 2, H 9, H 16, L 0 10 2, H 16, L 8 1 1, L 6 3 1, H 14, H 10, H 9], C 6 2, C 4 4, R 5 5 2, N 8 [C 2 7, C 1 9, H 10, H 10, R 0 9 1, C 5 6, R 1 9 2, H 9, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, C 4 6, C 7 2, H 10, R 5 5 2, C 5 4, R 5 5 2, H 9]]
private theorem ok_522 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 1 1), none, none, none⟩ 2 false c_522 = true := by decide

private def c_523 : BB4Cert := G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1)]⟩
private theorem ok_523 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 0), none, none⟩ 2 false c_523 = true := by decide

private def c_524 : BB4Cert := R 3 7 0
private theorem ok_524 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 1), none, none⟩ 2 false c_524 = true := by decide

private def c_525 : BB4Cert := L 1 10 2
private theorem ok_525 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 2), none, none⟩ 2 false c_525 = true := by decide

private def c_526 : BB4Cert := L 0 10 3
private theorem ok_526 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 0 0)⟩ 3 false c_526 = true := by decide

private def c_527 : BB4Cert := L 0 11 3
private theorem ok_527 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 0 1)⟩ 3 false c_527 = true := by decide

private def c_528 : BB4Cert := L 1 10 2
private theorem ok_528 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 0 2)⟩ 3 false c_528 = true := by decide

private def c_529 : BB4Cert := H 10
private theorem ok_529 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 0 3)⟩ 3 false c_529 = true := by decide

private def c_530 : BB4Cert := C 4 7
private theorem ok_530 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 1 0)⟩ 3 false c_530 = true := by decide

private def c_531 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 3)], [(0, 1), (2, 3), (0, 4), (5, 5), (2, 3), (5, 5)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 3, 0), (0, 3, 1), (0, 3, 4), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 4, 2), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 4), (2, 0, 2), (2, 1, 3), (2, 3, 0), (2, 3, 2), (2, 5, 3), (3, 0, 4), (3, 3, 4)]⟩
private theorem ok_531 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 1 1)⟩ 3 false c_531 = true := by decide

private def c_532 : BB4Cert := C 3 7
private theorem ok_532 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 1 2)⟩ 3 false c_532 = true := by decide

private def c_533 : BB4Cert := H 10
private theorem ok_533 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 0 1 3)⟩ 3 false c_533 = true := by decide

private def c_534 : BB4Cert := H 21
private theorem ok_534 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 0 0)⟩ 3 false c_534 = true := by decide

private def c_535 : BB4Cert := L 29 19 1
private theorem ok_535 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 0 1)⟩ 3 false c_535 = true := by decide

private def c_536 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (0, 4), (5, 5), (6, 7), (5, 5), (0, 4), (5, 5)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 3, 1), (0, 3, 4), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 6), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 4), (1, 4, 6), (2, 0, 2), (2, 0, 6), (2, 1, 3), (2, 1, 7), (2, 3, 0), (2, 3, 2), (2, 3, 6), (2, 4, 3), (2, 4, 7), (3, 0, 4), (3, 3, 4)]⟩
private theorem ok_536 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 0 2)⟩ 3 false c_536 = true := by decide

private def c_537 : BB4Cert := H 10
private theorem ok_537 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 0 3)⟩ 3 false c_537 = true := by decide

private def c_538 : BB4Cert := R 4 7 1
private theorem ok_538 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 1 0)⟩ 3 false c_538 = true := by decide

private def c_539 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 3)], [(0, 1), (2, 3), (0, 4), (5, 5), (2, 3), (5, 5)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 3, 1), (0, 3, 4), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 4, 0), (1, 4, 1), (1, 4, 2), (1, 4, 4), (2, 0, 2), (2, 1, 3), (2, 3, 0), (2, 3, 2), (2, 4, 3), (3, 0, 4), (3, 3, 4)]⟩
private theorem ok_539 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 1 1)⟩ 3 false c_539 = true := by decide

private def c_540 : BB4Cert := R 3 7 0
private theorem ok_540 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 1 2)⟩ 3 false c_540 = true := by decide

private def c_541 : BB4Cert := H 10
private theorem ok_541 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, some (tr4 1 1 3)⟩ 3 false c_541 = true := by decide

private def c_542 : BB4Cert := N 9 [c_526, c_527, c_528, c_529, c_530, c_531, c_532, c_533, c_534, c_535, c_536, c_537, c_538, c_539, c_540, c_541]
private theorem ok_542 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 0 3), none, none⟩ 3 false c_542 = true := by
  unfold c_542
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_526 (verifyBB4Children_cons ok_527 (verifyBB4Children_cons ok_528 (verifyBB4Children_cons ok_529 (verifyBB4Children_cons ok_530 (verifyBB4Children_cons ok_531 (verifyBB4Children_cons ok_532 (verifyBB4Children_cons ok_533 (verifyBB4Children_cons ok_534 (verifyBB4Children_cons ok_535 (verifyBB4Children_cons ok_536 (verifyBB4Children_cons ok_537 (verifyBB4Children_cons ok_538 (verifyBB4Children_cons ok_539 (verifyBB4Children_cons ok_540 (verifyBB4Children_cons ok_541 (verifyBB4Children_nil)))))))))))))))))

private def c_543 : BB4Cert := R 2 7 1
private theorem ok_543 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 1 0), none, none⟩ 2 false c_543 = true := by decide

private def c_544 : BB4Cert := R 4 5 0
private theorem ok_544 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 1 1), none, none⟩ 2 false c_544 = true := by decide

private def c_545 : BB4Cert := R 1 10 2
private theorem ok_545 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 1 2), none, none⟩ 2 false c_545 = true := by decide

private def c_546 : BB4Cert := N 9 [C 0 15, C 1 9, C 1 15, H 10, R 0 10 1, R 0 11 1, R 1 10 2, H 10, R 4 7 0, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 5), (0, 3, 1), (0, 3, 5), (0, 7, 1), (0, 7, 5), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 3, 2), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 4), (1, 7, 5), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 0), (2, 3, 2), (2, 3, 3), (2, 3, 4), (2, 7, 0), (2, 7, 2), (2, 7, 3), (2, 7, 4), (3, 0, 1), (3, 0, 5), (3, 2, 1), (3, 2, 5), (3, 6, 1), (3, 6, 5)]⟩, R 3 7 0, H 10, R 6 5 2, R 1 9 2, R 5 5 1, H 10]
private theorem ok_546 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 0 1 3), none, none⟩ 3 false c_546 = true := by decide

private def c_547 : BB4Cert := L 11 5 2
private theorem ok_547 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), none, none⟩ 2 false c_547 = true := by decide

private def c_548 : BB4Cert := C 8 2
private theorem ok_548 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 1), none, none⟩ 2 false c_548 = true := by decide

private def c_549 : BB4Cert := L 8 5 1
private theorem ok_549 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 2), none, none⟩ 2 false c_549 = true := by decide

private def c_550 : BB4Cert := N 9 [L 7 12 1, L 0 11 3, H 22, H 10, R 2 13 1, H 18, H 11, H 12, L 11 5 2, L 8 19 1, H 15, H 10, H 12, R 4 9 1, C 8 2, H 12]
private theorem ok_550 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, none⟩ 3 false c_550 = true := by decide

private def c_551 : BB4Cert := C 7 2
private theorem ok_551 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 1 0), none, none⟩ 2 false c_551 = true := by decide

private def c_552 : BB4Cert := R 4 5 0
private theorem ok_552 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 1 1), none, none⟩ 2 false c_552 = true := by decide

private def c_553 : BB4Cert := R 5 5 1
private theorem ok_553 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 1 2), none, none⟩ 2 false c_553 = true := by decide

private def c_554 : BB4Cert := N 9 [C 2 11, C 4 6, H 11, H 12, R 0 10 1, C 6 6, R 1 10 2, H 10, L 7 11 1, H 12, C 8 2, H 12, R 6 5 2, C 6 4, R 5 5 1, H 10]
private theorem ok_554 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 1 3), none, none⟩ 3 false c_554 = true := by decide

private def c_555 : BB4Cert := N 8 [c_523, c_524, c_525, c_542, c_543, c_544, c_545, c_546, c_547, c_548, c_549, c_550, c_551, c_552, c_553, c_554]
private theorem ok_555 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 1), none, none, none⟩ 2 false c_555 = true := by
  unfold c_555
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_523 (verifyBB4Children_cons ok_524 (verifyBB4Children_cons ok_525 (verifyBB4Children_cons ok_542 (verifyBB4Children_cons ok_543 (verifyBB4Children_cons ok_544 (verifyBB4Children_cons ok_545 (verifyBB4Children_cons ok_546 (verifyBB4Children_cons ok_547 (verifyBB4Children_cons ok_548 (verifyBB4Children_cons ok_549 (verifyBB4Children_cons ok_550 (verifyBB4Children_cons ok_551 (verifyBB4Children_cons ok_552 (verifyBB4Children_cons ok_553 (verifyBB4Children_cons ok_554 (verifyBB4Children_nil)))))))))))))))))

private def c_556 : BB4Cert := N 5 [N 7 [L 0 8 2, L 0 9 2, L 1 8 1, L 0 9 2, C 2 6, C 2 8, C 1 9, H 8, H 10, L 0 9 2, H 10, L 0 9 2, C 6 2, C 4 4, R 6 5 1, H 8], C 4 2, N 6 [C 2 5, C 0 11, C 1 8, H 7, R 0 7 1, C 0 16, R 1 7 2, H 12, H 10, H 8, H 10, H 7, C 9 2, C 4 6, R 6 5 0, C 5 2], N 6 [C 2 5, C 0 11, H 7, C 8 1, R 0 7 1, H 11, R 1 7 2, C 10 1, H 12, C 6 2, H 7, L 8 1 1, H 10, H 9, H 10, C 5 2], R 0 6 1, N 10 [G ⟨3, [0, 1, 2, 3, 5, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 2, 5), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (0, 6, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 4), (1, 2, 5), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 4), (1, 3, 5), (1, 6, 0), (1, 6, 1), (1, 6, 2), (1, 6, 4), (1, 6, 5), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 4), (1, 7, 5), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 3), (2, 3, 2), (2, 3, 3), (2, 5, 2), (2, 5, 3), (2, 6, 3), (2, 7, 2), (2, 7, 3), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 5, 0), (3, 5, 2), (3, 5, 4), (3, 7, 0), (3, 7, 2), (3, 7, 4)]⟩, R 11 21 1, L 1 12 2, H 11, R 2 9 1, R 4 7 0, R 1 12 2, H 11, H 14, H 12, H 14, H 11, C 9 2, R 4 7 0, R 8 5 2, H 11], R 1 6 2, R 5 1 0, N 7 [L 0 8 2, L 0 9 2, L 1 8 1, L 4 6 2, H 11, H 9, C 1 10, H 8, H 10, L 0 9 2, H 10, H 11, C 6 2, H 9, R 8 5 0, H 8], N 7 [H 9, C 4 4, H 8, L 0 12 2, R 0 8 1, H 12, R 1 8 2, H 11, H 9, C 6 2, H 8, L 0 12 2, H 11, H 10, H 11, R 5 3 1], N 6 [L 2 5 2, L 0 11 2, L 1 8 1, H 7, R 2 5 1, R 4 3 0, R 1 8 2, H 7, H 10, H 8, H 10, H 7, C 6 2, R 4 3 0, R 6 5 0, H 7], N 6 [L 2 5 2, L 0 11 2, H 7, L 8 1 1, R 2 5 1, R 4 3 0, H 7, L 15 1 1, H 12, C 6 2, H 7, L 8 1 1, H 8, R 4 3 0, H 7, R 5 3 1], N 9 [L 8 10 1, C 8 4, L 1 12 3, H 10, R 2 8 1, R 4 6 0, R 1 11 2, H 10, H 14, H 11, H 14, H 10, C 8 2, R 4 6 0, R 7 5 2, H 10], N 8 [G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 5), (0, 3, 1), (0, 3, 5), (0, 7, 1), (0, 7, 5), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 4), (1, 1, 5), (1, 7, 0), (1, 7, 1), (1, 7, 2), (1, 7, 4), (1, 7, 5), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (2, 7, 3), (3, 3, 0), (3, 3, 2), (3, 3, 4), (3, 7, 0), (3, 7, 2), (3, 7, 4)]⟩, R 4 7 1, L 1 10 2, H 9, R 2 7 1, R 4 5 0, R 1 10 2, H 9, H 12, H 10, H 12, H 9, C 7 2, R 4 5 0, R 6 5 2, H 9], N 9 [L 14 7 3, R 4 9 0, L 1 12 3, H 10, R 2 8 1, R 4 6 0, R 1 11 2, H 10, H 14, H 11, H 14, H 10, C 8 2, R 4 6 0, R 6 5 1, H 10], R 5 1 0]
private theorem ok_556 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 1), none, none, none⟩ 3 false c_556 = true := by decide

private def c_557 : BB4Cert := N 4 [c_445, c_446, c_447, c_448, c_449, c_482, c_483, c_484, c_485, c_486, c_487, c_488, c_521, c_522, c_555, c_556]
private theorem ok_557 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 1), none, none, none⟩ 2 false c_557 = true := by
  unfold c_557
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_445 (verifyBB4Children_cons ok_446 (verifyBB4Children_cons ok_447 (verifyBB4Children_cons ok_448 (verifyBB4Children_cons ok_449 (verifyBB4Children_cons ok_482 (verifyBB4Children_cons ok_483 (verifyBB4Children_cons ok_484 (verifyBB4Children_cons ok_485 (verifyBB4Children_cons ok_486 (verifyBB4Children_cons ok_487 (verifyBB4Children_cons ok_488 (verifyBB4Children_cons ok_521 (verifyBB4Children_cons ok_522 (verifyBB4Children_cons ok_555 (verifyBB4Children_cons ok_556 (verifyBB4Children_nil)))))))))))))))))

private def c_558 : BB4Cert := C 2 3
private theorem ok_558 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 0 0 0), none, none⟩ 2 false c_558 = true := by decide

private def c_559 : BB4Cert := N 5 [C 0 6, C 0 7, R 6 1 0, N 6 [C 0 7, C 0 8, R 7 1 0, C 6 1, C 0 7, C 0 8, R 7 1 0, C 6 1, H 9, L 0 8 2, C 3 4, L 6 1 1, L 0 12 2, C 1 6, R 7 1 0, R 6 1 0], C 0 6, C 0 7, R 6 1 0, N 6 [C 0 7, C 0 8, R 7 1 0, C 6 1, C 0 7, C 0 8, R 7 1 0, C 6 1, R 5 3 0, L 0 8 2, C 3 4, L 6 1 1, L 0 12 3, C 1 6, R 7 1 0, R 6 1 0], L 2 6 1, L 0 7 2, C 3 3, N 6 [L 0 7 2, L 0 8 2, H 11, L 6 1 1, C 2 5, C 5 2, C 0 9, H 7, H 9, L 0 8 2, L 3 4 2, L 6 1 1, L 0 10 2, H 8, C 4 3, H 7], L 0 11 2, C 1 5, R 6 1 0, N 6 [C 2 5, C 5 2, C 0 9, H 7, R 0 7 1, L 0 13 2, R 7 1 0, R 6 1 0, L 2 5 1, H 8, L 0 9 2, H 7, C 9 4, L 0 11 2, R 7 1 0, R 6 1 0]]
private theorem ok_559 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 0 0 1), none, none⟩ 2 false c_559 = true := by decide

private def c_560 : BB4Cert := R 6 1 0
private theorem ok_560 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 0 0 2), none, none⟩ 2 false c_560 = true := by decide

private def c_561 : BB4Cert := N 5 [C 0 6, C 0 7, R 6 1 0, N 6 [C 0 7, C 0 8, R 7 1 0, C 6 1, C 0 7, C 0 8, R 7 1 0, C 6 1, H 8, L 0 8 2, C 3 4, L 6 1 1, H 13, C 1 6, R 7 1 0, R 6 1 0], C 0 6, C 0 7, R 6 1 0, N 6 [C 0 7, C 0 8, R 7 1 0, C 6 1, C 0 7, C 0 8, R 7 1 0, C 6 1, H 8, L 0 8 2, C 3 4, L 6 1 1, H 13, C 1 6, R 7 1 0, R 6 1 0], N 7 [C 2 6, C 0 10, H 9, C 5 3, G ⟨3, [0, 1, 2, 3, 5], [0, 1, 2, 3, 4, 5, 6], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (1, 1, 0), (1, 1, 1), (1, 1, 4), (1, 1, 5), (1, 5, 0), (1, 5, 1), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 5, 5), (1, 5, 6), (2, 0, 2), (2, 0, 6), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 5), (2, 1, 6), (2, 3, 1), (2, 3, 3), (2, 3, 5), (2, 5, 2), (2, 5, 6), (3, 0, 1), (3, 0, 5), (3, 1, 1), (3, 1, 5), (3, 5, 1), (3, 5, 5)]⟩, H 13, R 8 1 0, H 8, L 2 6 1, L 0 10 2, H 9, L 5 3 1, H 24, H 11, R 8 1 0, H 8], L 0 7 2, C 3 3, N 6 [L 0 7 2, L 0 8 2, L 5 6 1, L 6 1 1, C 2 5, H 7, R 9 1 0, C 5 2, H 8, L 0 8 2, L 3 4 2, L 6 1 1, H 11, H 7, C 4 3, L 5 3 1], N 10 [L 0 11 2, L 0 12 2, H 22, L 10 1 1, H 12, L 0 12 2, C 3 8, C 5 7, H 12, L 0 12 2, L 3 8 3, L 10 1 1, H 12, L 1 10 1, H 20, H 19], C 1 5, R 6 1 0, N 6 [C 2 5, H 7, R 9 1 0, C 5 2, R 0 7 1, L 0 14 2, R 7 1 0, R 6 1 0, L 2 5 1, H 7, L 3 6 2, R 5 3 0, C 9 4, L 1 10 1, R 7 1 0, R 6 1 0]]
private theorem ok_561 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 0 0 3), none, none⟩ 3 false c_561 = true := by decide

private def c_562 : BB4Cert := R 0 5 1
private theorem ok_562 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 0 1 0), none, none⟩ 2 false c_562 = true := by decide

private def c_563 : BB4Cert := N 10 [C 0 11, C 0 12, R 11 1 0, N 11 [C 0 12, C 0 13, R 12 1 0, C 11 1, C 0 12, C 0 13, R 12 1 0, C 11 1, H 14, L 0 13 2, C 3 9, L 11 1 1, C 6 6, C 1 11, R 12 1 0, R 11 1 0], C 0 11, C 0 12, R 11 1 0, N 11 [C 0 12, C 0 13, R 12 1 0, C 11 1, C 0 12, C 0 13, R 12 1 0, C 11 1, R 10 3 0, L 0 13 2, C 3 9, L 11 1 1, C 6 6, C 1 11, R 12 1 0, R 11 1 0], L 8 11 1, L 0 12 2, C 3 8, N 11 [L 0 12 2, L 0 13 2, L 0 24 2, L 11 1 1, C 2 10, C 10 2, C 0 14, H 12, H 14, L 0 13 2, L 9 7 2, L 11 1 1, C 8 4, H 13, C 4 8, H 12], C 6 5, C 1 10, R 11 1 0, N 11 [C 2 10, C 10 2, C 0 14, H 12, R 0 12 1, C 5 7, R 12 1 0, R 11 1 0, R 9 5 0, H 13, C 9 3, H 12, R 6 6 1, C 7 5, R 12 1 0, R 11 1 0]]
private theorem ok_563 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 0 1 1), none, none⟩ 2 false c_563 = true := by decide

private def c_564 : BB4Cert := R 5 1 0
private theorem ok_564 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 0 1 2), none, none⟩ 2 false c_564 = true := by decide

private def c_565 : BB4Cert := N 5 [N 10 [C 0 11, C 0 12, R 11 1 0, C 0 12, C 0 11, C 0 12, R 11 1 0, C 0 12, H 12, L 0 12 2, C 3 8, L 0 12 2, C 6 5, C 1 10, R 11 1 0, C 2 10], C 1 5, R 6 1 0, N 7 [C 0 8, C 0 9, R 8 1 0, C 8 1, C 0 8, C 0 9, R 8 1 0, C 8 1, H 9, L 0 9 2, C 3 5, L 8 1 1, C 7 5, C 1 7, R 8 1 0, C 6 2], R 0 6 1, R 0 7 1, R 6 1 0, R 5 1 0, N 7 [H 10, C 0 11, C 4 4, H 8, R 0 8 1, H 13, R 8 1 0, R 5 3 1, H 10, L 0 11 2, H 9, H 8, H 12, H 11, R 8 1 0, H 11], L 1 5 1, R 3 3 0, N 7 [L 0 8 2, L 0 9 2, R 12 1 0, L 8 1 1, R 0 12 1, H 8, R 10 1 0, L 10 1 1, H 9, L 0 9 2, R 7 13 1, L 8 1 1, C 11 5, H 8, R 10 1 0, R 8 3 0], N 10 [R 0 11 1, C 0 18, R 11 1 0, C 5 6, R 0 11 1, R 0 12 1, R 11 1 0, R 5 6 0, H 12, L 8 16 1, R 3 8 0, C 8 4, R 6 5 1, R 1 10 2, R 11 1 0, R 5 6 0], R 1 5 2, R 6 1 0, R 5 1 0]
private theorem ok_565 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 0 1 3), none, none⟩ 3 false c_565 = true := by decide

private def c_566 : BB4Cert := L 2 3 1
private theorem ok_566 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 0), none, none⟩ 2 false c_566 = true := by decide

private def c_567 : BB4Cert := N 5 [L 0 6 2, L 0 7 2, L 0 12 2, N 6 [L 0 7 2, L 0 8 2, H 12, L 6 1 1, H 9, L 0 8 2, C 3 4, H 8, H 9, L 0 8 2, L 3 4 2, L 6 1 1, H 9, L 1 6 1, H 10, H 8], C 2 4, C 0 8, L 0 8 2, N 6 [C 0 7, C 0 8, R 7 1 0, H 7, C 0 7, C 0 8, R 7 1 0, H 7, H 9, L 0 8 2, C 3 4, H 7, G ⟨4, [0, 1, 3, 6, 11, 13], [0, 1, 2, 3, 6, 10, 11, 12, 13], [(0, 0, 0), (0, 0, 1), (0, 0, 12), (0, 0, 13), (0, 1, 0), (0, 1, 1), (0, 1, 6), (0, 1, 13), (0, 13, 0), (0, 13, 1), (0, 13, 6), (0, 13, 13), (1, 0, 3), (1, 0, 6), (1, 0, 11), (1, 1, 0), (1, 1, 6), (1, 3, 0), (1, 3, 3), (1, 3, 6), (1, 3, 11), (1, 11, 0), (1, 11, 3), (1, 11, 6), (1, 11, 11), (2, 0, 2), (2, 0, 3), (2, 0, 10), (2, 0, 11), (2, 1, 1), (2, 1, 13), (2, 6, 3), (2, 6, 11), (3, 0, 1), (3, 0, 13), (3, 6, 1), (3, 6, 13)]⟩, C 1 6, R 7 1 0, H 7], L 2 6 1, L 0 7 2, L 3 3 2, N 6 [L 0 7 2, L 0 8 2, H 11, L 6 1 1, L 2 5 1, C 5 2, L 0 9 2, H 7, H 9, L 0 8 2, L 3 4 2, L 6 1 1, L 0 10 2, H 8, L 4 3 1, H 7], L 0 9 2, L 0 11 2, C 4 2, N 6 [C 2 5, H 8, L 0 9 2, H 8, R 0 7 1, L 0 13 2, R 7 1 0, H 7, L 2 5 1, C 5 2, L 0 9 2, H 8, C 9 4, L 0 11 2, R 7 1 0, H 7]]
private theorem ok_567 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 1), none, none⟩ 2 false c_567 = true := by decide

private def c_568 : BB4Cert := L 3 3 2
private theorem ok_568 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 2), none, none⟩ 2 false c_568 = true := by decide

private def c_569 : BB4Cert := L 0 6 2
private theorem ok_569 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 0 0 0)⟩ 3 false c_569 = true := by decide

private def c_570 : BB4Cert := L 0 7 2
private theorem ok_570 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 0 0 1)⟩ 3 false c_570 = true := by decide

private def c_571 : BB4Cert := N 11 [L 0 12 2, L 0 13 2, L 6 6 3, L 11 1 1, L 2 10 1, H 12, C 10 2, L 4 14 1, H 13, L 0 13 2, L 3 9 2, L 11 1 1, L 10 3 1, H 12, L 4 8 1, L 9 3 1]
private theorem ok_571 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 0 0 2)⟩ 3 false c_571 = true := by decide

private def c_572 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, L 6 1 1, H 8, L 0 8 2, C 3 4, C 9 1, H 8, L 0 8 2, L 3 4 2, L 6 1 1, H 8, L 1 6 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, R 11 1 0]
private theorem ok_572 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 0 0 3)⟩ 3 false c_572 = true := by decide

private def c_573 : BB4Cert := C 2 4
private theorem ok_573 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 0 1 0)⟩ 3 false c_573 = true := by decide

private def c_574 : BB4Cert := N 6 [C 0 7, C 0 8, R 7 1 0, H 7, C 0 7, C 0 8, R 7 1 0, H 7, L 2 7 1, L 0 8 2, C 3 4, H 7, H 11, C 1 6, R 7 1 0, H 7]
private theorem ok_574 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 0 1 1)⟩ 3 false c_574 = true := by decide

private def c_575 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, L 6 8 1, L 7 1 1, C 2 6, H 8, C 6 2, R 9 1 0, H 9, L 0 9 2, L 3 5 2, L 7 1 1, L 6 3 1, H 8, C 4 4, R 9 1 0]
private theorem ok_575 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 0 1 2)⟩ 3 false c_575 = true := by decide

private def c_576 : BB4Cert := N 7 [C 0 8, C 0 9, R 8 1 0, C 7 1, C 0 8, C 0 9, R 8 1 0, C 7 1, H 9, L 0 9 2, C 3 5, L 7 1 1, L 10 3 1, C 1 7, R 8 1 0, R 7 1 0]
private theorem ok_576 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 0 1 3)⟩ 3 false c_576 = true := by decide

private def c_577 : BB4Cert := L 2 6 1
private theorem ok_577 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_577 = true := by decide

private def c_578 : BB4Cert := L 0 10 2
private theorem ok_578 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_578 = true := by decide

private def c_579 : BB4Cert := H 9
private theorem ok_579 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_579 = true := by decide

private def c_580 : BB4Cert := L 5 3 1
private theorem ok_580 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_580 = true := by decide

private def c_581 : BB4Cert := L 2 10 1
private theorem ok_581 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_581 = true := by decide

private def c_582 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (9, 10), (6, 6), (4, 5), (6, 6), (4, 5), (6, 6)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (0, 9, 0), (0, 9, 1), (0, 9, 4), (0, 9, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 2, 1), (1, 2, 5), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 7, 1), (1, 7, 5), (1, 9, 1), (1, 9, 5), (2, 0, 2), (2, 1, 1), (2, 1, 2), (2, 1, 5), (2, 3, 1), (2, 3, 5), (2, 4, 2), (2, 5, 2), (2, 8, 1), (2, 8, 5), (2, 10, 1), (2, 10, 5), (3, 0, 3), (3, 1, 3), (3, 4, 3), (3, 5, 3)]⟩
private theorem ok_582 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_582 = true := by decide

private def c_583 : BB4Cert := H 9
private theorem ok_583 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_583 = true := by decide

private def c_584 : BB4Cert := H 11
private theorem ok_584 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_584 = true := by decide

private def c_585 : BB4Cert := L 2 6 1
private theorem ok_585 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_585 = true := by decide

private def c_586 : BB4Cert := L 0 10 2
private theorem ok_586 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_586 = true := by decide

private def c_587 : BB4Cert := H 9
private theorem ok_587 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_587 = true := by decide

private def c_588 : BB4Cert := L 5 3 1
private theorem ok_588 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_588 = true := by decide

private def c_589 : BB4Cert := L 4 5 1
private theorem ok_589 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_589 = true := by decide

private def c_590 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 8)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (11, 12), (4, 4), (7, 8)], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 0, 7), (0, 0, 8), (0, 0, 11), (0, 3, 1), (0, 3, 8), (0, 4, 1), (0, 4, 8), (0, 6, 1), (0, 6, 8), (0, 7, 1), (0, 7, 8), (0, 9, 1), (0, 9, 8), (0, 10, 1), (0, 10, 8), (1, 1, 0), (1, 1, 3), (1, 1, 6), (1, 1, 10), (1, 1, 12), (1, 3, 1), (1, 3, 3), (1, 3, 8), (1, 3, 10), (1, 4, 0), (1, 4, 1), (1, 4, 6), (1, 4, 8), (1, 4, 12), (1, 5, 0), (1, 5, 3), (1, 5, 6), (1, 5, 10), (1, 5, 12), (1, 6, 1), (1, 6, 3), (1, 6, 8), (1, 6, 10), (1, 7, 0), (1, 7, 1), (1, 7, 6), (1, 7, 8), (1, 7, 12), (1, 8, 0), (1, 8, 3), (1, 8, 6), (1, 8, 10), (1, 8, 12), (1, 9, 1), (1, 9, 3), (1, 9, 8), (1, 9, 10), (1, 10, 0), (1, 10, 1), (1, 10, 6), (1, 10, 8), (1, 10, 12), (2, 0, 2), (2, 0, 9), (2, 1, 1), (2, 1, 3), (2, 1, 8), (2, 1, 10), (2, 3, 3), (2, 3, 10), (2, 5, 3), (2, 5, 10), (2, 6, 3), (2, 6, 10), (2, 8, 3), (2, 8, 10), (2, 9, 3), (2, 9, 10), (3, 0, 3), (3, 0, 6), (3, 0, 10), (3, 0, 12), (3, 1, 6), (3, 1, 12), (3, 4, 6), (3, 4, 12), (3, 5, 6), (3, 5, 12), (3, 7, 6), (3, 7, 12), (3, 8, 6), (3, 8, 12), (3, 10, 6), (3, 10, 12)]⟩
private theorem ok_590 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_590 = true := by decide

private def c_591 : BB4Cert := L 2 8 1
private theorem ok_591 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_591 = true := by decide

private def c_592 : BB4Cert := H 11
private theorem ok_592 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_592 = true := by decide

private def c_593 : BB4Cert := N 7 [c_577, c_578, c_579, c_580, c_581, c_582, c_583, c_584, c_585, c_586, c_587, c_588, c_589, c_590, c_591, c_592]
private theorem ok_593 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 0)⟩ 3 false c_593 = true := by
  unfold c_593
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_577 (verifyBB4Children_cons ok_578 (verifyBB4Children_cons ok_579 (verifyBB4Children_cons ok_580 (verifyBB4Children_cons ok_581 (verifyBB4Children_cons ok_582 (verifyBB4Children_cons ok_583 (verifyBB4Children_cons ok_584 (verifyBB4Children_cons ok_585 (verifyBB4Children_cons ok_586 (verifyBB4Children_cons ok_587 (verifyBB4Children_cons ok_588 (verifyBB4Children_cons ok_589 (verifyBB4Children_cons ok_590 (verifyBB4Children_cons ok_591 (verifyBB4Children_cons ok_592 (verifyBB4Children_nil)))))))))))))))))

private def c_594 : BB4Cert := L 0 7 2
private theorem ok_594 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 1)⟩ 3 false c_594 = true := by decide

private def c_595 : BB4Cert := L 3 3 2
private theorem ok_595 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 2)⟩ 3 false c_595 = true := by decide

private def c_596 : BB4Cert := N 6 [L 0 7 2, L 0 8 2, L 5 6 1, L 6 1 1, L 2 5 1, H 7, C 6 2, C 5 2, H 8, L 0 8 2, L 3 4 2, L 6 1 1, L 6 3 2, H 7, L 4 3 1, L 5 3 1]
private theorem ok_596 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 0 3)⟩ 3 false c_596 = true := by decide

private def c_597 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, L 4 10 1, L 8 1 1, L 2 7 1, H 9, C 7 2, C 5 4, H 10, L 0 10 2, L 3 6 2, L 8 1 1, L 6 3 1, H 9, L 4 5 1, L 4 7 1]
private theorem ok_597 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 1 0)⟩ 3 false c_597 = true := by decide

private def c_598 : BB4Cert := N 6 [C 2 5, C 0 9, H 8, C 1 7, R 0 7 1, H 12, R 7 1 0, H 7, L 2 5 1, L 0 9 2, H 8, C 5 2, C 9 4, H 10, R 7 1 0, H 7]
private theorem ok_598 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 1 1)⟩ 3 false c_598 = true := by decide

private def c_599 : BB4Cert := C 4 2
private theorem ok_599 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 1 2)⟩ 3 false c_599 = true := by decide

private def c_600 : BB4Cert := N 7 [L 0 11 2, H 8, C 4 4, C 6 2, R 0 8 1, R 5 9 0, R 8 1 0, R 7 1 0, H 12, H 8, R 5 5 0, R 5 3 0, R 5 8 0, R 5 7 0, R 8 1 0, R 7 1 0]
private theorem ok_600 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 1 1 3)⟩ 3 false c_600 = true := by decide

private def c_601 : BB4Cert := N 5 [c_569, c_570, c_571, c_572, c_573, c_574, c_575, c_576, c_593, c_594, c_595, c_596, c_597, c_598, c_599, c_600]
private theorem ok_601 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 0 3), none, none⟩ 3 false c_601 = true := by
  unfold c_601
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_569 (verifyBB4Children_cons ok_570 (verifyBB4Children_cons ok_571 (verifyBB4Children_cons ok_572 (verifyBB4Children_cons ok_573 (verifyBB4Children_cons ok_574 (verifyBB4Children_cons ok_575 (verifyBB4Children_cons ok_576 (verifyBB4Children_cons ok_593 (verifyBB4Children_cons ok_594 (verifyBB4Children_cons ok_595 (verifyBB4Children_cons ok_596 (verifyBB4Children_cons ok_597 (verifyBB4Children_cons ok_598 (verifyBB4Children_cons ok_599 (verifyBB4Children_cons ok_600 (verifyBB4Children_nil)))))))))))))))))

private def c_602 : BB4Cert := C 7 2
private theorem ok_602 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 1 0), none, none⟩ 2 false c_602 = true := by decide

private def c_603 : BB4Cert := N 8 [C 2 7, C 0 11, C 1 9, N 9 [C 0 10, C 0 11, R 10 1 0, H 10, C 0 10, C 0 11, R 10 1 0, H 10, C 8 3, L 0 11 2, C 3 7, H 10, C 5 6, C 1 9, R 10 1 0, H 10], R 0 9 1, C 5 6, R 9 1 0, N 9 [C 5 6, C 1 9, R 10 1 0, H 11, R 0 10 1, R 0 11 1, R 10 1 0, R 9 1 0, R 8 3 0, L 1 9 1, R 3 7 0, H 11, R 5 6 2, R 1 9 2, R 10 1 0, R 9 1 0], L 6 7 1, L 0 11 2, C 7 2, N 9 [L 0 10 2, L 0 11 2, L 1 18 1, H 10, C 2 8, H 11, C 1 10, H 11, L 8 3 1, L 0 11 2, L 7 7 2, H 10, C 6 4, C 8 2, C 4 6, H 11], R 5 5 2, C 5 4, R 9 1 0, N 9 [C 6 4, C 8 2, C 4 6, H 10, R 0 10 1, R 5 7 2, R 10 1 0, R 9 1 0, H 13, H 11, R 7 3 0, H 10, R 5 6 2, R 5 5 2, R 10 1 0, R 9 1 0]]
private theorem ok_603 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 1 1), none, none⟩ 2 false c_603 = true := by decide

private def c_604 : BB4Cert := R 5 1 0
private theorem ok_604 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 1 2), none, none⟩ 2 false c_604 = true := by decide

private def c_605 : BB4Cert := N 5 [N 8 [C 2 7, H 9, C 2 9, C 0 11, R 0 9 1, C 6 6, R 9 1 0, C 6 6, L 6 7 1, H 9, C 7 2, L 0 11 2, R 6 5 1, C 6 4, R 9 1 0, C 5 4], N 6 [C 2 5, C 0 9, R 10 1 0, H 7, R 0 7 1, H 12, R 7 1 0, C 1 7, H 10, L 0 9 2, H 8, H 7, H 11, H 10, R 7 1 0, C 5 2], C 4 2, N 6 [C 2 5, H 7, R 10 1 0, C 8 1, R 0 7 1, C 6 6, R 7 1 0, C 10 1, L 6 7 1, H 7, C 6 2, L 8 1 1, R 6 5 0, C 6 4, R 7 1 0, C 5 2], R 0 6 1, N 11 [C 2 13, H 12, C 4 8, C 0 16, R 0 12 1, C 6 6, R 12 1 0, R 0 14 1, L 10 7 2, H 12, C 10 2, H 15, R 7 5 1, C 8 4, R 12 1 0, R 5 7 1], R 6 1 0, R 5 1 0, N 8 [L 2 7 2, H 9, L 4 11 2, H 12, R 2 7 1, H 9, R 15 1 0, H 12, L 6 7 1, H 9, C 7 2, H 12, R 9 5 1, H 9, R 4 5 1, R 5 5 2], N 6 [L 2 5 2, L 0 9 2, H 13, H 7, R 2 5 1, R 0 9 1, R 4 3 0, H 7, H 10, L 0 9 2, H 8, H 7, H 9, H 11, R 4 3 0, H 7], N 7 [C 2 9, H 8, C 4 4, C 3 8, R 0 8 1, C 6 6, R 8 1 0, R 3 6 0, L 6 7 2, H 8, C 6 2, L 6 6 2, R 6 5 0, C 6 4, R 8 1 0, R 5 3 1], N 6 [L 2 5 2, H 7, L 4 13 2, L 8 1 1, R 2 5 1, H 7, R 4 3 0, L 15 1 1, L 6 7 1, H 7, C 6 2, L 8 1 1, R 7 5 1, H 7, R 4 3 0, R 5 3 1], N 10 [C 2 15, H 11, R 4 7 0, C 12 7, R 0 11 1, C 6 6, R 11 1 0, R 5 6 0, L 12 7 2, H 11, C 9 2, L 12 5 1, R 6 5 1, C 7 4, R 11 1 0, R 5 6 0], N 9 [C 2 11, H 10, C 4 6, C 1 12, R 0 10 1, C 6 6, R 10 1 0, R 1 10 2, L 8 7 2, H 10, C 8 2, H 13, R 6 5 2, C 6 4, R 10 1 0, R 5 5 1], R 6 1 0, R 5 1 0]
private theorem ok_605 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), some (tr4 1 1 3), none, none⟩ 3 false c_605 = true := by decide

private def c_606 : BB4Cert := N 4 [c_558, c_559, c_560, c_561, c_562, c_563, c_564, c_565, c_566, c_567, c_568, c_601, c_602, c_603, c_604, c_605]
private theorem ok_606 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 2), none, none, none⟩ 2 false c_606 = true := by
  unfold c_606
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_558 (verifyBB4Children_cons ok_559 (verifyBB4Children_cons ok_560 (verifyBB4Children_cons ok_561 (verifyBB4Children_cons ok_562 (verifyBB4Children_cons ok_563 (verifyBB4Children_cons ok_564 (verifyBB4Children_cons ok_565 (verifyBB4Children_cons ok_566 (verifyBB4Children_cons ok_567 (verifyBB4Children_cons ok_568 (verifyBB4Children_cons ok_601 (verifyBB4Children_cons ok_602 (verifyBB4Children_cons ok_603 (verifyBB4Children_cons ok_604 (verifyBB4Children_cons ok_605 (verifyBB4Children_nil)))))))))))))))))

private def c_607 : BB4Cert := C 2 3
private theorem ok_607 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 0 0 0)⟩ 3 false c_607 = true := by decide

private def c_608 : BB4Cert := N 5 [C 0 6, C 0 7, N 7 [C 2 6, C 5 3, H 8, C 0 10, H 14, H 12, R 6 2 0, R 7 1 0, L 2 6 1, L 5 3 1, H 8, L 0 10 2, H 11, H 10, R 6 2 0, R 7 1 0], N 6 [C 0 7, C 0 8, H 9, C 6 1, C 0 7, C 0 8, R 6 2 0, C 6 1, C 0 11, L 0 8 2, C 3 4, L 6 1 1, H 10, C 1 6, R 6 2 0, R 6 1 0], C 0 6, C 0 7, N 7 [C 2 6, C 5 3, H 8, C 0 10, R 0 8 1, H 12, R 6 2 0, R 7 1 0, C 3 9, H 9, H 8, L 0 10 2, H 11, H 10, R 6 2 0, R 7 1 0], N 6 [C 0 7, C 0 8, H 9, C 6 1, C 0 7, C 0 8, R 6 2 0, C 6 1, R 5 3 0, L 0 8 2, C 3 4, L 6 1 1, H 10, C 1 6, R 6 2 0, R 6 1 0], L 2 6 1, L 0 7 2, C 3 3, N 6 [L 0 7 2, L 0 8 2, H 9, L 6 1 1, C 2 5, C 5 2, H 7, C 0 9, L 0 11 2, L 0 8 2, L 3 4 2, L 6 1 1, H 8, L 0 10 2, H 7, C 4 3], N 9 [L 0 10 2, L 0 11 2, H 11, H 10, C 2 8, C 5 5, H 12, C 0 12, L 8 14 1, L 0 11 2, L 17 9 1, H 10, C 8 2, R 5 5 0, H 12, C 4 6], C 1 5, N 7 [H 9, R 5 3 0, H 8, C 4 4, R 0 8 1, H 12, R 6 2 0, R 7 1 0, H 9, H 9, H 8, R 3 7 0, H 11, H 10, R 6 2 0, R 7 1 0], N 6 [C 2 5, C 5 2, H 7, C 0 9, R 0 7 1, H 11, R 6 2 0, R 6 1 0, L 2 5 1, C 4 4, H 7, L 0 9 2, H 10, H 9, R 6 2 0, R 6 1 0]]
private theorem ok_608 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 0 0 1)⟩ 3 false c_608 = true := by decide

private def c_609 : BB4Cert := N 5 [C 0 6, C 0 7, N 7 [C 2 6, H 8, C 5 3, C 6 3, C 5 9, H 15, R 6 2 0, R 7 1 0, L 2 6 1, H 8, L 5 3 1, L 6 3 2, H 16, H 13, R 6 2 0, R 7 1 0], N 6 [C 0 7, C 0 8, C 5 4, C 6 1, C 0 7, C 0 8, R 6 2 0, C 6 1, H 8, L 0 8 2, C 3 4, L 6 1 1, H 13, C 1 6, R 6 2 0, R 6 1 0], C 0 6, C 0 7, N 7 [C 2 6, H 8, C 5 3, C 6 3, R 0 8 1, C 5 8, R 6 2 0, R 7 1 0, C 3 9, H 8, C 5 4, L 6 3 2, R 5 7 0, C 5 6, R 6 2 0, R 7 1 0], N 6 [C 0 7, C 0 8, C 5 4, C 6 1, C 0 7, C 0 8, R 6 2 0, C 6 1, H 8, L 0 8 2, C 3 4, L 6 1 1, R 6 7 0, C 1 6, R 6 2 0, R 6 1 0], N 7 [C 2 6, C 0 10, C 5 3, H 10, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, L 2 21 1, H 9, H 8, L 2 6 1, L 0 10 2, L 5 3 1, H 10, L 10 12 1, L 2 15 1, H 9, H 8], L 0 7 2, C 3 3, N 6 [L 0 7 2, L 0 8 2, L 5 4 1, L 6 1 1, C 2 5, H 7, C 5 2, R 9 1 0, H 8, L 0 8 2, L 3 4 2, L 6 1 1, L 5 3 1, H 7, L 4 8 1, C 4 3], C 8 2, C 1 5, N 7 [R 5 5 0, H 8, R 5 3 0, C 4 4, R 0 8 1, R 5 8 0, R 6 2 0, R 7 1 0, R 5 6 0, H 8, R 5 4 0, R 3 7 0, R 5 7 0, R 5 6 0, R 6 2 0, R 7 1 0], N 6 [C 2 5, H 7, C 5 2, C 6 3, R 0 7 1, C 4 8, R 6 2 0, R 6 1 0, L 2 5 1, H 7, C 4 4, L 6 3 1, R 4 7 1, C 4 6, R 6 2 0, R 6 1 0]]
private theorem ok_609 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 0 0 2)⟩ 3 false c_609 = true := by decide

private def c_610 : BB4Cert := N 6 [C 0 7, C 0 8, N 9 [C 0 10, C 0 11, C 7 3, C 6 4, C 0 10, C 0 11, C 7 3, C 6 4, H 11, L 0 11 2, C 3 7, L 6 4 1, C 12 2, C 1 9, R 7 3 0, C 8 2], C 6 1, C 0 7, C 0 8, R 6 2 0, C 6 1, N 8 [C 2 7, C 0 11, H 9, C 5 4, C 4 10, H 13, L 4 10 1, R 6 3 1, L 2 7 1, L 0 11 2, H 9, L 5 4 1, H 12, H 11, H 12, H 11], L 0 8 2, C 3 4, L 6 1 1, N 10 [L 0 11 2, L 0 12 2, H 19, H 13, C 2 9, H 11, R 6 7 0, C 5 6, H 12, L 0 12 2, L 3 8 2, L 9 3 1, C 9 2, H 11, R 6 7 0, C 4 7], C 1 6, R 6 2 0, R 6 1 0]
private theorem ok_610 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 0 0 3)⟩ 3 false c_610 = true := by decide

private def c_611 : BB4Cert := R 0 5 1
private theorem ok_611 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 0 1 0)⟩ 3 false c_611 = true := by decide

private def c_612 : BB4Cert := L 0 10 2
private theorem ok_612 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 0), none, some (tr4 0 1 1)⟩ 3 false c_612 = true := by decide

private def c_613 : BB4Cert := L 0 11 2
private theorem ok_613 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 1), none, some (tr4 0 1 1)⟩ 3 false c_613 = true := by decide

private def c_614 : BB4Cert := N 11 [L 2 10 2, H 12, L 9 3 1, L 0 14 2, H 24, H 12, R 13 2 0, G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 4, 0), (0, 4, 1), (0, 4, 4), (0, 4, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (0, 6, 0), (0, 6, 1), (0, 6, 4), (0, 6, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (1, 0, 0), (1, 0, 2), (1, 0, 4), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 2, 0), (1, 2, 2), (1, 2, 4), (1, 3, 0), (1, 3, 2), (1, 3, 4), (1, 4, 0), (1, 4, 2), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 4), (1, 6, 0), (1, 6, 2), (1, 6, 4), (1, 7, 0), (1, 7, 2), (1, 7, 4), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 0, 4), (2, 0, 5), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4), (2, 1, 5), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 2, 5), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 0), (2, 4, 1), (2, 4, 2), (2, 4, 3), (2, 4, 4), (2, 4, 5), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (2, 6, 0), (2, 6, 1), (2, 6, 2), (2, 6, 3), (2, 6, 4), (2, 6, 5), (2, 7, 0), (2, 7, 1), (2, 7, 2), (2, 7, 3), (2, 7, 4), (2, 7, 5), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 4), (3, 0, 5), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 4), (3, 1, 5), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 4), (3, 2, 5), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 4), (3, 3, 5), (3, 4, 0), (3, 4, 1), (3, 4, 2), (3, 4, 4), (3, 4, 5), (3, 5, 0), (3, 5, 1), (3, 5, 2), (3, 5, 4), (3, 5, 5), (3, 6, 0), (3, 6, 1), (3, 6, 2), (3, 6, 4), (3, 6, 5), (3, 7, 0), (3, 7, 1), (3, 7, 2), (3, 7, 4), (3, 7, 5)]⟩, H 15, H 12, L 9 3 1, H 13, H 18, H 12, R 15 2 0, G ⟨3, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (1, 1, 0), (1, 1, 4), (1, 2, 0), (1, 2, 2), (1, 2, 4), (1, 3, 0), (1, 3, 2), (1, 3, 4), (1, 6, 0), (1, 6, 2), (1, 6, 4), (1, 7, 0), (1, 7, 2), (1, 7, 4), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 0, 4), (2, 0, 5), (2, 1, 1), (2, 1, 3), (2, 1, 5), (2, 3, 1), (2, 3, 3), (2, 3, 5), (2, 7, 1), (2, 7, 3), (2, 7, 5), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 4), (3, 1, 5), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 4), (3, 3, 5), (3, 7, 0), (3, 7, 1), (3, 7, 2), (3, 7, 4), (3, 7, 5)]⟩]
private theorem ok_614 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), none, some (tr4 0 1 1)⟩ 3 false c_614 = true := by decide

private def c_615 : BB4Cert := N 10 [L 0 11 2, L 0 12 2, L 9 4 1, L 10 1 1, H 12, L 0 12 2, C 3 8, C 0 14, H 12, L 0 12 2, L 3 8 3, L 10 1 1, H 12, L 1 10 1, L 0 20 2, L 0 20 2]
private theorem ok_615 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 3), none, some (tr4 0 1 1)⟩ 3 false c_615 = true := by decide

private def c_616 : BB4Cert := C 2 8
private theorem ok_616 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 0), none, some (tr4 0 1 1)⟩ 3 false c_616 = true := by decide

private def c_617 : BB4Cert := N 10 [C 0 11, C 0 12, H 12, H 11, C 0 11, C 0 12, H 12, H 11, L 8 11 1, L 0 12 2, C 3 8, H 11, C 6 5, C 1 10, H 12, H 11]
private theorem ok_617 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 1), none, some (tr4 0 1 1)⟩ 3 false c_617 = true := by decide

private def c_618 : BB4Cert := N 12 [C 2 11, H 13, C 10 3, C 0 15, R 0 13 1, C 5 8, R 11 2 0, R 12 1 0, H 16, H 13, C 9 4, H 14, R 6 7 1, C 7 6, R 11 2 0, R 12 1 0]
private theorem ok_618 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 2), none, some (tr4 0 1 1)⟩ 3 false c_618 = true := by decide

private def c_619 : BB4Cert := C 0 12
private theorem ok_619 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 3), none, some (tr4 0 1 1)⟩ 3 false c_619 = true := by decide

private def c_620 : BB4Cert := L 2 10 2
private theorem ok_620 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_620 = true := by decide

private def c_621 : BB4Cert := L 0 14 2
private theorem ok_621 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_621 = true := by decide

private def c_622 : BB4Cert := L 9 3 1
private theorem ok_622 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_622 = true := by decide

private def c_623 : BB4Cert := L 0 14 2
private theorem ok_623 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_623 = true := by decide

private def c_624 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩
private theorem ok_624 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_624 = true := by decide

private def c_625 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩
private theorem ok_625 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_625 = true := by decide

private def c_626 : BB4Cert := H 16
private theorem ok_626 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_626 = true := by decide

private def c_627 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (2, 3), (4, 5), (2, 3)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 2, 0), (0, 2, 1), (0, 2, 4), (0, 2, 5), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 4, 0), (0, 4, 1), (0, 4, 4), (0, 4, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 2, 0), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 3, 0), (1, 3, 2), (1, 3, 3), (1, 3, 4), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (2, 4, 2), (2, 4, 3), (2, 5, 2), (2, 5, 3), (3, 1, 1), (3, 1, 5), (3, 2, 1), (3, 2, 5), (3, 3, 1), (3, 3, 5), (3, 4, 1), (3, 4, 5), (3, 5, 1), (3, 5, 5)]⟩
private theorem ok_627 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_627 = true := by decide

private def c_628 : BB4Cert := L 8 10 1
private theorem ok_628 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_628 = true := by decide

private def c_629 : BB4Cert := L 0 14 2
private theorem ok_629 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_629 = true := by decide

private def c_630 : BB4Cert := L 9 3 1
private theorem ok_630 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_630 = true := by decide

private def c_631 : BB4Cert := H 14
private theorem ok_631 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_631 = true := by decide

private def c_632 : BB4Cert := L 8 16 1
private theorem ok_632 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_632 = true := by decide

private def c_633 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩
private theorem ok_633 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_633 = true := by decide

private def c_634 : BB4Cert := L 8 5 1
private theorem ok_634 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_634 = true := by decide

private def c_635 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (6, 8), (4, 5), (6, 7), (4, 9), (6, 8)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 0), (0, 1, 1), (0, 1, 4), (0, 1, 5), (0, 3, 0), (0, 3, 1), (0, 3, 4), (0, 3, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (0, 7, 0), (0, 7, 1), (0, 7, 4), (0, 7, 5), (0, 9, 0), (0, 9, 1), (0, 9, 4), (0, 9, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 2, 0), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 3, 0), (1, 3, 2), (1, 3, 3), (1, 3, 4), (1, 6, 0), (1, 6, 2), (1, 6, 3), (1, 6, 4), (1, 7, 0), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 8, 0), (1, 8, 2), (1, 8, 3), (1, 8, 4), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 2, 3), (2, 3, 3), (2, 6, 3), (2, 7, 3), (2, 8, 3), (3, 1, 1), (3, 1, 5), (3, 3, 1), (3, 3, 5), (3, 5, 1), (3, 5, 5), (3, 7, 1), (3, 7, 5), (3, 9, 1), (3, 9, 5)]⟩
private theorem ok_635 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_635 = true := by decide

private def c_636 : BB4Cert := N 11 [c_620, c_621, c_622, c_623, c_624, c_625, c_626, c_627, c_628, c_629, c_630, c_631, c_632, c_633, c_634, c_635]
private theorem ok_636 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 0 1 1)⟩ 3 false c_636 = true := by
  unfold c_636
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_620 (verifyBB4Children_cons ok_621 (verifyBB4Children_cons ok_622 (verifyBB4Children_cons ok_623 (verifyBB4Children_cons ok_624 (verifyBB4Children_cons ok_625 (verifyBB4Children_cons ok_626 (verifyBB4Children_cons ok_627 (verifyBB4Children_cons ok_628 (verifyBB4Children_cons ok_629 (verifyBB4Children_cons ok_630 (verifyBB4Children_cons ok_631 (verifyBB4Children_cons ok_632 (verifyBB4Children_cons ok_633 (verifyBB4Children_cons ok_634 (verifyBB4Children_cons ok_635 (verifyBB4Children_nil)))))))))))))))))

private def c_637 : BB4Cert := L 0 11 2
private theorem ok_637 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 1), none, some (tr4 0 1 1)⟩ 3 false c_637 = true := by decide

private def c_638 : BB4Cert := N 12 [C 6 7, C 1 12, H 14, H 13, R 0 13 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 14, H 13, L 8 7 1, L 1 12 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 1, 0), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 13, R 6 7 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 14, H 13]
private theorem ok_638 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 2), none, some (tr4 0 1 1)⟩ 3 false c_638 = true := by decide

private def c_639 : BB4Cert := N 10 [L 0 11 2, L 0 12 2, L 9 4 1, L 10 1 1, H 14, H 11, C 9 2, H 12, H 12, L 0 12 2, H 13, L 10 1 1, L 8 3 1, H 11, H 13, H 12]
private theorem ok_639 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 3), none, some (tr4 0 1 1)⟩ 3 false c_639 = true := by decide

private def c_640 : BB4Cert := C 8 2
private theorem ok_640 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 0), none, some (tr4 0 1 1)⟩ 3 false c_640 = true := by decide

private def c_641 : BB4Cert := N 10 [C 2 9, C 0 13, C 1 11, C 0 13, R 0 11 1, C 5 6, H 12, H 11, L 8 9 1, L 0 13 2, C 9 2, H 13, R 6 5 1, C 7 4, H 12, H 11]
private theorem ok_641 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 1), none, some (tr4 0 1 1)⟩ 3 false c_641 = true := by decide

private def c_642 : BB4Cert := N 12 [R 8 5 1, H 13, R 10 3 0, R 4 9 1, R 0 13 1, R 5 8 2, R 11 2 0, R 12 1 0, R 9 6 0, H 13, R 9 4 0, H 14, R 6 7 1, R 7 6 2, R 11 2 0, R 12 1 0]
private theorem ok_642 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 2), none, some (tr4 0 1 1)⟩ 3 false c_642 = true := by decide

private def c_643 : BB4Cert := C 4 6
private theorem ok_643 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 3), none, some (tr4 0 1 1)⟩ 3 false c_643 = true := by decide

private def c_644 : BB4Cert := N 9 [c_612, c_613, c_614, c_615, c_616, c_617, c_618, c_619, c_636, c_637, c_638, c_639, c_640, c_641, c_642, c_643]
private theorem ok_644 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 0 1 1)⟩ 3 false c_644 = true := by
  unfold c_644
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_612 (verifyBB4Children_cons ok_613 (verifyBB4Children_cons ok_614 (verifyBB4Children_cons ok_615 (verifyBB4Children_cons ok_616 (verifyBB4Children_cons ok_617 (verifyBB4Children_cons ok_618 (verifyBB4Children_cons ok_619 (verifyBB4Children_cons ok_636 (verifyBB4Children_cons ok_637 (verifyBB4Children_cons ok_638 (verifyBB4Children_cons ok_639 (verifyBB4Children_cons ok_640 (verifyBB4Children_cons ok_641 (verifyBB4Children_cons ok_642 (verifyBB4Children_cons ok_643 (verifyBB4Children_nil)))))))))))))))))

private def c_645 : BB4Cert := N 6 [R 2 5 1, N 7 [H 11, C 1 7, H 11, C 0 12, R 0 8 1, R 0 9 1, R 5 3 0, H 13, H 11, R 3 9 1, R 3 5 0, L 0 12 3, H 11, R 1 7 2, R 5 3 0, C 6 2], N 7 [G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 2), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, C 1 7, C 11 3, C 8 4, R 0 8 1, R 0 9 1, R 5 3 0, C 5 4, H 9, R 3 9 1, R 3 5 0, L 8 4 1, C 10 2, R 1 7 2, R 5 3 0, C 6 2], R 4 3 0, R 0 7 1, N 11 [G ⟨4, [0, 1, 2, 3, 5, 10, 11], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 4), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 3, 2), (1, 3, 10), (1, 10, 0), (1, 11, 0), (1, 11, 2), (1, 11, 10), (2, 0, 2), (2, 0, 10), (2, 0, 11), (2, 2, 0), (2, 2, 2), (2, 2, 3), (2, 2, 10), (2, 2, 11), (2, 10, 0), (2, 10, 2), (2, 10, 3), (2, 10, 10), (2, 10, 11), (3, 1, 1), (3, 1, 5), (3, 5, 0), (3, 5, 1), (3, 5, 5)]⟩, H 18, H 14, G ⟨4, [0, 1, 2, 3, 5, 10, 11], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 4), (0, 1, 5), (0, 5, 0), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 0, 2), (1, 0, 10), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 2, 2), (1, 2, 10), (1, 3, 2), (1, 3, 10), (1, 10, 0), (1, 10, 2), (1, 10, 10), (1, 11, 0), (1, 11, 2), (1, 11, 10), (2, 0, 2), (2, 0, 10), (2, 0, 11), (2, 2, 0), (2, 2, 2), (2, 2, 3), (2, 2, 10), (2, 2, 11), (2, 10, 0), (2, 10, 2), (2, 10, 3), (2, 10, 10), (2, 10, 11), (3, 0, 4), (3, 1, 1), (3, 1, 4), (3, 1, 5), (3, 5, 0), (3, 5, 1), (3, 5, 4), (3, 5, 5)]⟩, R 2 10 1, H 12, R 5 8 0, R 4 8 0, H 13, R 3 20 1, R 3 12 0, H 13, C 10 2, H 12, R 5 8 0, R 4 8 0], R 5 2 0, R 6 1 0, N 10 [R 3 15 1, L 0 15 3, L 15 10 1, H 16, R 0 11 1, R 0 12 1, R 5 6 1, H 13, H 12, R 16 24 2, R 3 8 0, H 16, C 13 2, R 1 10 2, R 10 6 0, R 6 5 2], N 7 [H 11, L 1 7 2, H 11, G ⟨4, [0, 1, 2, 5, 10], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (1, 0, 10), (1, 0, 11), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 2, 3), (1, 2, 11), (1, 10, 3), (1, 10, 11), (2, 0, 2), (2, 0, 10), (2, 2, 0), (2, 2, 2), (2, 2, 10), (2, 10, 0), (2, 10, 2), (2, 10, 10), (3, 0, 4), (3, 1, 1), (3, 1, 4), (3, 1, 5), (3, 5, 0), (3, 5, 1), (3, 5, 4), (3, 5, 5)]⟩, R 2 6 1, R 0 10 1, H 8, R 4 4 0, H 11, H 14, H 10, H 19, H 9, H 11, H 8, R 4 4 0], N 7 [G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, L 1 7 2, L 11 3 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 2, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 3, 0), (3, 3, 1), (3, 3, 3)]⟩, R 2 6 1, H 8, R 5 4 0, R 4 4 0, H 9, R 3 16 1, R 3 8 0, L 7 6 1, C 7 2, H 8, R 5 4 0, R 4 4 0], N 8 [R 0 9 1, L 0 15 3, C 5 4, L 13 1 1, R 0 9 1, R 0 10 1, R 5 4 0, L 22 1 1, H 10, R 16 24 2, R 3 6 0, L 13 1 1, C 11 2, R 1 8 2, R 5 4 0, R 6 3 1], N 10 [R 3 11 0, H 11, H 15, R 3 9 0, R 2 9 1, H 11, R 5 7 0, R 4 7 0, H 16, H 11, R 3 15 0, L 20 3 1, C 9 2, H 11, R 5 7 0, R 4 7 0], N 9 [G ⟨4, [0, 1, 2, 3, 5, 10, 11], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 4), (0, 1, 5), (0, 5, 1), (0, 5, 4), (0, 5, 5), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 3, 2), (1, 3, 10), (1, 11, 0), (1, 11, 2), (1, 11, 10), (2, 0, 2), (2, 0, 10), (2, 0, 11), (2, 2, 0), (2, 2, 2), (2, 2, 3), (2, 2, 10), (2, 2, 11), (2, 10, 0), (2, 10, 2), (2, 10, 3), (2, 10, 10), (2, 10, 11), (3, 1, 1), (3, 1, 5), (3, 5, 0), (3, 5, 1), (3, 5, 5)]⟩, H 16, H 12, G ⟨4, [0, 1, 2, 3, 5, 10, 11], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 1, 5), (0, 5, 1), (0, 5, 5), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 3, 2), (1, 3, 10), (1, 11, 0), (1, 11, 2), (1, 11, 10), (2, 0, 2), (2, 0, 10), (2, 0, 11), (2, 2, 0), (2, 2, 2), (2, 2, 3), (2, 2, 10), (2, 2, 11), (2, 10, 0), (2, 10, 2), (2, 10, 3), (2, 10, 10), (2, 10, 11), (3, 0, 4), (3, 1, 1), (3, 1, 4), (3, 1, 5), (3, 5, 0), (3, 5, 1), (3, 5, 4), (3, 5, 5)]⟩, R 2 8 1, H 10, R 5 6 0, R 4 6 0, H 11, R 3 18 1, R 3 10 0, H 11, C 8 2, H 10, R 5 6 0, R 4 6 0], R 5 2 0, R 6 1 0]
private theorem ok_645 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 0 1 2)⟩ 3 false c_645 = true := by decide

private def c_646 : BB4Cert := N 5 [N 9 [L 0 10 2, L 0 11 2, L 2 10 2, L 0 11 2, C 2 8, H 10, C 2 11, C 0 12, H 11, L 0 11 2, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 2), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 1), (3, 3, 3)]⟩, L 0 11 2, C 8 2, H 10, R 8 5 1, C 4 6], C 1 5, N 8 [C 2 7, H 9, C 9 3, C 10 4, R 0 9 1, H 14, R 6 3 0, C 5 4, H 18, H 9, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 2, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, L 11 4 1, C 11 2, H 12, R 6 3 0, C 7 2], C 8 1, R 0 6 1, R 0 7 1, R 5 2 0, R 5 1 0, N 7 [H 9, C 0 11, H 8, C 4 4, R 0 8 1, H 12, R 4 9 0, R 5 3 1, H 9, L 0 11 2, H 8, R 4 5 0, H 11, H 10, H 11, H 10], L 1 5 1, R 3 3 0, L 10 1 1, N 9 [L 8 12 1, H 16, H 26, H 12, R 2 8 1, H 10, R 5 7 0, R 4 6 0, H 11, L 8 7 1, R 4 8 0, L 20 3 1, C 8 2, H 10, R 5 7 0, R 4 6 0], R 1 5 2, R 5 2 0, R 5 1 0]
private theorem ok_646 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 0 1 3)⟩ 3 false c_646 = true := by decide

private def c_647 : BB4Cert := L 2 3 1
private theorem ok_647 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 1 0 0)⟩ 3 false c_647 = true := by decide

private def c_648 : BB4Cert := N 5 [L 0 6 2, L 0 7 2, N 7 [L 2 6 1, L 5 3 1, H 8, L 0 10 2, H 12, H 15, H 8, L 1 8 1, L 2 6 1, L 5 3 1, H 8, L 0 10 2, H 9, H 9, H 8, H 10], N 6 [L 0 7 2, L 0 8 2, H 9, L 6 1 1, L 0 11 2, L 0 8 2, C 3 4, L 0 10 2, L 0 11 2, L 0 8 2, L 3 4 2, L 6 1 1, C 4 5, L 1 6 1, L 0 12 2, L 0 12 2], C 2 4, C 0 8, N 6 [C 0 7, C 0 8, H 8, H 7, C 0 7, C 0 8, H 8, H 7, H 10, L 0 8 2, C 3 4, H 7, C 9 2, C 1 6, H 8, H 7], L 0 8 2, L 2 6 1, L 0 7 2, L 3 3 2, N 6 [L 0 7 2, L 0 8 2, H 9, L 6 1 1, L 2 5 1, C 5 2, H 7, L 0 9 2, L 0 11 2, L 0 8 2, L 3 4 2, L 6 1 1, H 8, L 0 10 2, H 7, L 4 3 1], N 7 [L 0 8 2, L 0 9 2, H 9, H 8, C 2 6, C 6 5, H 10, L 0 10 2, L 2 10 1, L 0 9 2, L 3 5 2, H 8, C 6 2, R 6 5 1, H 10, C 4 4], N 9 [L 0 10 2, L 0 11 2, H 11, H 10, C 2 8, C 1 10, H 12, L 0 12 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3)]⟩, L 0 11 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3)]⟩, H 10, C 8 2, C 6 4, H 12, C 4 6], N 6 [C 2 5, H 9, H 9, L 0 9 2, R 0 7 1, H 14, H 8, H 7, L 2 5 1, C 5 2, L 3 5 2, L 0 9 2, C 9 2, H 12, H 8, H 7], C 4 2]
private theorem ok_648 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 1 0 1)⟩ 3 false c_648 = true := by decide

private def c_649 : BB4Cert := N 5 [L 0 6 2, L 0 7 2, N 7 [L 2 6 1, H 8, L 5 3 1, L 3 6 2, H 16, H 8, R 9 2 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 2, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, L 2 6 1, H 8, L 5 3 1, L 3 6 2, H 14, H 8, R 11 2 0, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 1), (2, 3, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩], N 6 [L 0 7 2, L 0 8 2, L 5 4 1, L 6 1 1, H 8, L 0 8 2, C 3 4, C 3 6, H 8, L 0 8 2, L 3 4 2, L 6 1 1, H 8, L 1 6 1, L 3 8 2, L 3 8 2], C 2 4, N 6 [C 0 7, C 0 8, H 8, H 7, C 0 7, C 0 8, H 8, H 7, L 2 7 1, L 0 8 2, C 3 4, H 7, C 5 5, C 1 6, H 8, H 7], N 8 [C 2 7, H 9, C 6 3, C 3 7, R 0 9 1, C 5 8, R 7 2 0, R 8 1 0, C 5 8, H 9, C 5 4, C 5 8, R 5 7 0, C 5 6, R 7 2 0, R 8 1 0], C 3 4, N 7 [L 2 6 1, L 0 10 2, L 5 3 1, L 3 6 2, L 2 10 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 12, L 2 10 1, L 2 6 1, L 0 10 2, L 5 3 1, L 3 6 2, L 2 8 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3)]⟩, L 5 5 2, L 2 8 1], L 0 7 2, L 3 3 2, N 6 [L 0 7 2, L 0 8 2, L 5 4 1, L 6 1 1, L 2 5 1, H 7, C 5 2, L 3 5 2, H 8, L 0 8 2, L 3 4 2, L 6 1 1, L 5 3 1, H 7, L 3 6 2, L 4 3 1], C 5 2, N 6 [C 2 5, C 0 9, C 1 7, C 3 5, R 0 7 1, C 5 6, H 8, H 7, L 2 5 1, L 0 9 2, C 5 2, L 3 5 2, R 5 5 0, C 5 4, H 8, H 7], N 8 [R 5 5 0, H 9, R 6 3 0, R 4 5 1, R 0 9 1, R 5 8 0, R 7 2 0, R 8 1 0, R 5 6 0, H 9, R 5 4 0, R 5 6 0, R 5 7 0, R 5 6 0, R 7 2 0, R 8 1 0], C 4 2]
private theorem ok_649 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 1 0 2)⟩ 3 false c_649 = true := by decide

private def c_650 : BB4Cert := L 0 7 2
private theorem ok_650 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 0 0), some (tr4 1 0 3)⟩ 3 false c_650 = true := by decide

private def c_651 : BB4Cert := L 0 8 2
private theorem ok_651 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 0 1), some (tr4 1 0 3)⟩ 3 false c_651 = true := by decide

private def c_652 : BB4Cert := N 9 [L 0 10 2, L 0 11 2, L 7 3 2, L 6 4 1, H 11, L 0 11 2, L 3 7 2, C 6 4, H 11, L 0 11 2, L 3 7 2, L 6 4 1, H 11, L 1 9 1, L 4 8 1, C 8 2]
private theorem ok_652 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 0 2), some (tr4 1 0 3)⟩ 3 false c_652 = true := by decide

private def c_653 : BB4Cert := L 6 1 1
private theorem ok_653 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 0 3), some (tr4 1 0 3)⟩ 3 false c_653 = true := by decide

private def c_654 : BB4Cert := L 2 5 1
private theorem ok_654 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 1 0), some (tr4 1 0 3)⟩ 3 false c_654 = true := by decide

private def c_655 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, H 17, L 0 10 2, C 2 6, C 0 10, H 8, C 0 13, L 2 8 1, L 0 9 2, L 3 5 2, C 6 2, H 9, H 11, H 8, C 4 4]
private theorem ok_655 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 1 1), some (tr4 1 0 3)⟩ 3 false c_655 = true := by decide

private def c_656 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, R 11 2 0, C 3 6, C 2 6, H 8, R 9 2 0, R 11 2 0, H 9, L 0 9 2, L 3 5 2, C 6 2, C 7 2, H 8, R 9 2 0, C 4 4]
private theorem ok_656 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 1 2), some (tr4 1 0 3)⟩ 3 false c_656 = true := by decide

private def c_657 : BB4Cert := C 5 2
private theorem ok_657 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 1 3), some (tr4 1 0 3)⟩ 3 false c_657 = true := by decide

private def c_658 : BB4Cert := N 8 [L 2 7 1, L 0 11 2, H 9, L 5 4 1, L 4 8 1, F ⟨[(0, 1), (2, 3), (4, 5), (3, 3), (6, 7), (3, 3), (8, 3), (9, 3), (10, 11), (12, 13), (6, 7), (3, 3), (6, 7), (3, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (4, 4), (7, 8), (4, 4), (9, 10), (4, 4), (5, 6)], [(0, 0, 0), (0, 0, 1), (0, 0, 7), (0, 0, 8), (0, 4, 0), (0, 4, 1), (0, 4, 7), (0, 4, 8), (0, 10, 0), (0, 10, 1), (0, 10, 7), (0, 10, 8), (0, 12, 0), (0, 12, 1), (0, 12, 7), (0, 12, 8), (1, 1, 0), (1, 1, 6), (1, 2, 3), (1, 2, 10), (1, 4, 1), (1, 4, 8), (1, 6, 0), (1, 6, 6), (1, 7, 0), (1, 7, 6), (1, 8, 3), (1, 8, 10), (1, 9, 3), (1, 9, 10), (1, 10, 1), (1, 10, 8), (1, 12, 1), (1, 12, 8), (2, 0, 2), (2, 0, 9), (2, 2, 2), (2, 2, 9), (2, 8, 2), (2, 8, 9), (2, 9, 2), (2, 9, 9), (3, 0, 3), (3, 0, 5), (3, 0, 10), (3, 1, 1), (3, 1, 5), (3, 1, 8), (3, 2, 3), (3, 2, 10), (3, 5, 1), (3, 5, 8), (3, 6, 5), (3, 7, 5), (3, 8, 3), (3, 8, 10), (3, 9, 3), (3, 9, 10), (3, 11, 1), (3, 11, 8), (3, 13, 1), (3, 13, 8)]⟩, H 9, L 2 9 1, L 2 7 1, L 0 11 2, H 9, L 5 4 1, H 10, H 13, H 9, L 4 6 1]
private theorem ok_658 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 0 0), some (tr4 1 0 3)⟩ 3 false c_658 = true := by decide

private def c_659 : BB4Cert := L 0 8 2
private theorem ok_659 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 0 1), some (tr4 1 0 3)⟩ 3 false c_659 = true := by decide

private def c_660 : BB4Cert := L 3 4 2
private theorem ok_660 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 0 2), some (tr4 1 0 3)⟩ 3 false c_660 = true := by decide

private def c_661 : BB4Cert := L 6 1 1
private theorem ok_661 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 0 3), some (tr4 1 0 3)⟩ 3 false c_661 = true := by decide

private def c_662 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, H 17, H 11, L 2 7 1, H 9, R 9 7 0, C 5 4, H 10, L 0 10 2, L 3 6 2, L 6 3 2, C 7 2, H 9, R 9 7 0, L 4 5 1]
private theorem ok_662 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 1 0), some (tr4 1 0 3)⟩ 3 false c_662 = true := by decide

private def c_663 : BB4Cert := N 7 [L 2 6 1, L 0 10 2, H 8, L 5 3 1, L 4 7 1, G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 2, 0), (0, 2, 1), (0, 4, 0), (0, 4, 1), (0, 6, 0), (0, 6, 1), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 7), (1, 1, 0), (1, 1, 3), (1, 1, 7), (1, 2, 1), (1, 2, 3), (1, 2, 7), (1, 3, 3), (1, 3, 7), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 7), (1, 5, 0), (1, 5, 3), (1, 5, 7), (1, 6, 1), (1, 6, 3), (1, 6, 7), (1, 7, 3), (1, 7, 7), (2, 0, 2), (2, 1, 2), (2, 2, 2), (2, 3, 2), (2, 4, 2), (2, 5, 2), (2, 6, 2), (2, 7, 2), (3, 0, 3), (3, 0, 6), (3, 0, 7), (3, 1, 1), (3, 1, 3), (3, 1, 6), (3, 1, 7), (3, 2, 3), (3, 2, 6), (3, 2, 7), (3, 3, 1), (3, 3, 3), (3, 3, 6), (3, 3, 7), (3, 4, 3), (3, 4, 6), (3, 4, 7), (3, 5, 1), (3, 5, 3), (3, 5, 6), (3, 5, 7), (3, 6, 3), (3, 6, 6), (3, 6, 7), (3, 7, 1), (3, 7, 3), (3, 7, 6), (3, 7, 7)]⟩, H 8, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 2, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 1), (1, 3, 3), (2, 0, 2), (2, 1, 2), (2, 2, 2), (2, 3, 2), (3, 0, 2), (3, 0, 3), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, L 2 6 1, L 0 10 2, H 8, L 5 3 1, H 9, H 11, H 8, L 4 5 1]
private theorem ok_663 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 1 1), some (tr4 1 0 3)⟩ 3 false c_663 = true := by decide

private def c_664 : BB4Cert := N 7 [L 2 6 1, H 8, L 4 10 1, L 5 3 1, L 4 7 1, H 8, R 9 2 0, R 11 2 0, L 2 6 1, H 8, L 3 6 2, L 5 3 1, C 7 2, H 8, R 9 2 0, L 4 5 1]
private theorem ok_664 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 1 2), some (tr4 1 0 3)⟩ 3 false c_664 = true := by decide

private def c_665 : BB4Cert := L 4 3 1
private theorem ok_665 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 1 3), some (tr4 1 0 3)⟩ 3 false c_665 = true := by decide

private def c_666 : BB4Cert := N 6 [c_650, c_651, c_652, c_653, c_654, c_655, c_656, c_657, c_658, c_659, c_660, c_661, c_662, c_663, c_664, c_665]
private theorem ok_666 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 1 0 3)⟩ 3 false c_666 = true := by
  unfold c_666
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_650 (verifyBB4Children_cons ok_651 (verifyBB4Children_cons ok_652 (verifyBB4Children_cons ok_653 (verifyBB4Children_cons ok_654 (verifyBB4Children_cons ok_655 (verifyBB4Children_cons ok_656 (verifyBB4Children_cons ok_657 (verifyBB4Children_cons ok_658 (verifyBB4Children_cons ok_659 (verifyBB4Children_cons ok_660 (verifyBB4Children_cons ok_661 (verifyBB4Children_cons ok_662 (verifyBB4Children_cons ok_663 (verifyBB4Children_cons ok_664 (verifyBB4Children_cons ok_665 (verifyBB4Children_nil)))))))))))))))))

private def c_667 : BB4Cert := N 13 [C 7 7, C 0 18, C 9 10, L 9 14 4, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, L 9 14 4, H 15, H 14, L 7 7 1, L 9 11 3, L 9 10 3, L 9 12 3, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3)]⟩, L 9 12 4, H 15, H 14]
private theorem ok_667 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 0), none, some (tr4 1 1 0)⟩ 3 false c_667 = true := by decide

private def c_668 : BB4Cert := N 9 [L 0 10 3, L 0 11 3, H 11, H 10, R 0 12 1, L 0 30 3, C 3 7, H 10, L 7 8 1, L 9 11 1, L 0 18 3, H 10, R 5 7 2, L 0 24 3, R 3 7 0, H 10]
private theorem ok_668 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 1), none, some (tr4 1 1 0)⟩ 3 false c_668 = true := by decide

private def c_669 : BB4Cert := L 2 10 3
private theorem ok_669 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 0 0), some (tr4 1 1 0)⟩ 3 false c_669 = true := by decide

private def c_670 : BB4Cert := H 12
private theorem ok_670 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 0 1), some (tr4 1 1 0)⟩ 3 false c_670 = true := by decide

private def c_671 : BB4Cert := L 9 3 1
private theorem ok_671 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 0 2), some (tr4 1 1 0)⟩ 3 false c_671 = true := by decide

private def c_672 : BB4Cert := H 21
private theorem ok_672 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 0 3), some (tr4 1 1 0)⟩ 3 false c_672 = true := by decide

private def c_673 : BB4Cert := H 13
private theorem ok_673 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 1 0), some (tr4 1 1 0)⟩ 3 false c_673 = true := by decide

private def c_674 : BB4Cert := H 19
private theorem ok_674 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 1 1), some (tr4 1 1 0)⟩ 3 false c_674 = true := by decide

private def c_675 : BB4Cert := R 3 9 1
private theorem ok_675 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 1 2), some (tr4 1 1 0)⟩ 3 false c_675 = true := by decide

private def c_676 : BB4Cert := R 12 7 0
private theorem ok_676 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 1 3), some (tr4 1 1 0)⟩ 3 false c_676 = true := by decide

private def c_677 : BB4Cert := L 7 8 1
private theorem ok_677 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 1 0 0), some (tr4 1 1 0)⟩ 3 false c_677 = true := by decide

private def c_678 : BB4Cert := H 12
private theorem ok_678 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 1 0 1), some (tr4 1 1 0)⟩ 3 false c_678 = true := by decide

private def c_679 : BB4Cert := L 9 3 1
private theorem ok_679 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 1 0 2), some (tr4 1 1 0)⟩ 3 false c_679 = true := by decide

private def c_680 : BB4Cert := L 9 5 1
private theorem ok_680 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 1 0 3), some (tr4 1 1 0)⟩ 3 false c_680 = true := by decide

private def c_681 : BB4Cert := H 13
private theorem ok_681 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 1 1 0), some (tr4 1 1 0)⟩ 3 false c_681 = true := by decide

private def c_682 : BB4Cert := H 17
private theorem ok_682 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 1 1 1), some (tr4 1 1 0)⟩ 3 false c_682 = true := by decide

private def c_683 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 4)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (6, 6), (6, 6), (7, 8), (6, 6)], [(0, 0, 0), (0, 0, 1), (0, 3, 0), (0, 3, 1), (0, 5, 0), (0, 5, 1), (1, 1, 0), (1, 4, 0), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 5), (2, 0, 7), (2, 0, 8), (2, 1, 1), (2, 1, 3), (2, 1, 8), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 4), (2, 3, 5), (2, 3, 7), (2, 3, 8), (2, 4, 1), (2, 4, 3), (2, 4, 8), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 4), (2, 5, 5), (2, 5, 7), (2, 5, 8), (3, 1, 0), (3, 1, 1), (3, 1, 4), (3, 1, 7), (3, 4, 0), (3, 4, 1), (3, 4, 2), (3, 4, 4), (3, 4, 7)]⟩
private theorem ok_683 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 1 1 2), some (tr4 1 1 0)⟩ 3 false c_683 = true := by decide

private def c_684 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 6)], [(0, 1), (2, 3), (4, 5), (6, 6), (7, 8), (6, 6), (6, 6), (7, 8), (6, 6)], [(0, 0, 0), (0, 0, 1), (0, 3, 0), (0, 3, 1), (0, 5, 0), (0, 5, 1), (0, 6, 0), (0, 6, 1), (1, 1, 0), (1, 4, 0), (1, 6, 0), (2, 0, 2), (2, 0, 5), (2, 0, 7), (2, 0, 8), (2, 1, 3), (2, 1, 8), (2, 3, 5), (2, 3, 8), (2, 4, 3), (2, 4, 5), (2, 4, 8), (2, 5, 3), (2, 5, 5), (2, 5, 8), (2, 6, 3), (2, 6, 5), (2, 6, 8), (3, 1, 1), (3, 1, 4), (3, 1, 7), (3, 3, 2), (3, 3, 4), (3, 3, 7), (3, 4, 1), (3, 4, 2), (3, 4, 4), (3, 4, 7), (3, 5, 1), (3, 5, 2), (3, 5, 4), (3, 5, 7), (3, 6, 1), (3, 6, 2), (3, 6, 4), (3, 6, 7)]⟩
private theorem ok_684 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 1 0)⟩ 3 false c_684 = true := by decide

private def c_685 : BB4Cert := N 11 [c_669, c_670, c_671, c_672, c_673, c_674, c_675, c_676, c_677, c_678, c_679, c_680, c_681, c_682, c_683, c_684]
private theorem ok_685 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), none, some (tr4 1 1 0)⟩ 3 false c_685 = true := by
  unfold c_685
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_669 (verifyBB4Children_cons ok_670 (verifyBB4Children_cons ok_671 (verifyBB4Children_cons ok_672 (verifyBB4Children_cons ok_673 (verifyBB4Children_cons ok_674 (verifyBB4Children_cons ok_675 (verifyBB4Children_cons ok_676 (verifyBB4Children_cons ok_677 (verifyBB4Children_cons ok_678 (verifyBB4Children_cons ok_679 (verifyBB4Children_cons ok_680 (verifyBB4Children_cons ok_681 (verifyBB4Children_cons ok_682 (verifyBB4Children_cons ok_683 (verifyBB4Children_cons ok_684 (verifyBB4Children_nil)))))))))))))))))

private def c_686 : BB4Cert := N 11 [H 14, C 0 15, H 18, C 4 8, R 0 12 1, C 5 8, H 13, H 12, H 14, L 11 11 1, C 8 4, C 7 6, R 5 7 2, C 6 6, H 13, H 12]
private theorem ok_686 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 3), none, some (tr4 1 1 0)⟩ 3 false c_686 = true := by decide

private def c_687 : BB4Cert := R 2 7 1
private theorem ok_687 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 0), none, some (tr4 1 1 0)⟩ 3 false c_687 = true := by decide

private def c_688 : BB4Cert := N 9 [C 0 15, C 1 9, H 11, H 10, R 0 10 1, R 0 11 1, H 11, H 10, L 7 13 1, L 10 11 2, R 3 7 0, H 10, R 5 5 1, R 1 9 2, H 11, H 10]
private theorem ok_688 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 1), none, some (tr4 1 1 0)⟩ 3 false c_688 = true := by decide

private def c_689 : BB4Cert := N 11 [R 2 10 1, H 12, R 9 3 0, R 4 8 0, R 0 12 1, R 5 8 1, R 10 2 0, R 11 1 0, R 7 8 1, H 12, R 8 4 0, R 7 6 1, R 5 7 1, R 6 6 2, R 10 2 0, R 11 1 0]
private theorem ok_689 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 2), none, some (tr4 1 1 0)⟩ 3 false c_689 = true := by decide

private def c_690 : BB4Cert := R 4 5 0
private theorem ok_690 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 3), none, some (tr4 1 1 0)⟩ 3 false c_690 = true := by decide

private def c_691 : BB4Cert := L 7 5 1
private theorem ok_691 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 0)⟩ 3 false c_691 = true := by decide

private def c_692 : BB4Cert := N 9 [L 7 10 1, L 0 11 3, H 11, H 10, C 7 6, C 0 13, L 6 14 1, G ⟨4, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 6, 7, 10, 11, 12, 13], [(0, 0, 0), (0, 0, 1), (0, 0, 12), (0, 0, 13), (0, 1, 1), (0, 1, 12), (0, 1, 13), (0, 2, 12), (0, 2, 13), (0, 3, 0), (0, 3, 1), (0, 3, 6), (0, 3, 12), (0, 3, 13), (0, 4, 12), (0, 4, 13), (0, 5, 1), (0, 5, 12), (0, 5, 13), (0, 6, 12), (0, 6, 13), (0, 7, 6), (0, 7, 12), (0, 7, 13), (0, 8, 1), (0, 8, 12), (0, 8, 13), (0, 9, 1), (0, 9, 12), (0, 9, 13), (0, 10, 12), (0, 10, 13), (0, 11, 1), (0, 11, 6), (0, 11, 12), (0, 11, 13), (0, 12, 12), (0, 12, 13), (0, 13, 0), (0, 13, 1), (0, 13, 6), (0, 13, 12), (0, 13, 13), (0, 14, 12), (0, 14, 13), (0, 15, 6), (0, 15, 12), (0, 15, 13), (1, 0, 6), (1, 0, 7), (1, 1, 0), (1, 1, 6), (1, 1, 7), (1, 2, 6), (1, 2, 7), (1, 3, 6), (1, 3, 7), (1, 4, 6), (1, 4, 7), (1, 5, 6), (1, 5, 7), (1, 6, 6), (1, 6, 7), (1, 7, 0), (1, 7, 3), (1, 7, 6), (1, 7, 7), (1, 7, 11), (1, 8, 6), (1, 8, 7), (1, 9, 6), (1, 9, 7), (1, 10, 6), (1, 10, 7), (1, 11, 0), (1, 11, 3), (1, 11, 6), (1, 11, 7), (1, 11, 11), (1, 12, 6), (1, 12, 7), (1, 13, 6), (1, 13, 7), (1, 14, 6), (1, 14, 7), (1, 15, 3), (1, 15, 6), (1, 15, 7), (1, 15, 11), (2, 0, 2), (2, 0, 3), (2, 0, 10), (2, 0, 11), (2, 1, 3), (2, 1, 10), (2, 1, 11), (2, 2, 3), (2, 2, 10), (2, 2, 11), (2, 3, 10), (2, 3, 11), (2, 4, 2), (2, 4, 3), (2, 4, 10), (2, 4, 11), (2, 5, 3), (2, 5, 10), (2, 5, 11), (2, 6, 3), (2, 6, 10), (2, 6, 11), (2, 7, 10), (2, 7, 11), (2, 8, 2), (2, 8, 3), (2, 8, 10), (2, 8, 11), (2, 9, 3), (2, 9, 10), (2, 9, 11), (2, 10, 3), (2, 10, 10), (2, 10, 11), (2, 11, 10), (2, 11, 11), (2, 12, 2), (2, 12, 3), (2, 12, 10), (2, 12, 11), (2, 13, 3), (2, 13, 10), (2, 13, 11), (2, 14, 3), (2, 14, 10), (2, 14, 11), (2, 15, 10), (2, 15, 11), (3, 0, 3), (3, 0, 11), (3, 1, 1), (3, 1, 13), (3, 2, 3), (3, 2, 11), (3, 3, 13), (3, 4, 3), (3, 4, 11), (3, 5, 13), (3, 6, 1), (3, 6, 3), (3, 6, 11), (3, 6, 13), (3, 7, 13), (3, 8, 3), (3, 8, 11), (3, 9, 1), (3, 9, 13), (3, 10, 3), (3, 10, 11), (3, 11, 13), (3, 12, 3), (3, 12, 11), (3, 13, 13), (3, 14, 1), (3, 14, 3), (3, 14, 11), (3, 14, 13), (3, 15, 13)]⟩, L 7 8 1, L 9 11 1, L 7 5 1, H 10, L 7 19 1, C 6 6, C 8 2, C 7 4]
private theorem ok_692 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 1), none, some (tr4 1 1 0)⟩ 3 false c_692 = true := by decide

private def c_693 : BB4Cert := L 7 5 1
private theorem ok_693 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 2), none, some (tr4 1 1 0)⟩ 3 false c_693 = true := by decide

private def c_694 : BB4Cert := N 12 [H 19, L 0 14 3, L 11 4 1, L 12 1 1, L 7 9 1, H 13, C 11 2, C 9 4, H 14, H 20, L 7 8 1, L 12 1 1, L 10 3 1, H 13, L 8 5 1, L 7 7 1]
private theorem ok_694 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 3), none, some (tr4 1 1 0)⟩ 3 false c_694 = true := by decide

private def c_695 : BB4Cert := C 7 2
private theorem ok_695 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 0), none, some (tr4 1 1 0)⟩ 3 false c_695 = true := by decide

private def c_696 : BB4Cert := N 9 [C 2 11, C 0 13, C 1 15, C 4 6, R 0 10 1, C 5 6, H 11, H 10, L 7 9 1, L 9 11 1, C 8 2, C 7 4, R 5 5 1, C 6 4, H 11, H 10]
private theorem ok_696 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 1), none, some (tr4 1 1 0)⟩ 3 false c_696 = true := by decide

private def c_697 : BB4Cert := N 11 [R 7 5 1, H 12, R 9 3 0, R 4 8 0, R 0 12 1, R 5 8 1, R 10 2 0, R 11 1 0, R 8 6 0, H 12, R 8 4 0, R 7 6 1, R 5 7 1, R 6 6 2, R 10 2 0, R 11 1 0]
private theorem ok_697 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 2), none, some (tr4 1 1 0)⟩ 3 false c_697 = true := by decide

private def c_698 : BB4Cert := R 4 5 0
private theorem ok_698 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 3), none, some (tr4 1 1 0)⟩ 3 false c_698 = true := by decide

private def c_699 : BB4Cert := N 8 [c_667, c_668, c_685, c_686, c_687, c_688, c_689, c_690, c_691, c_692, c_693, c_694, c_695, c_696, c_697, c_698]
private theorem ok_699 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 1 1 0)⟩ 3 false c_699 = true := by
  unfold c_699
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_667 (verifyBB4Children_cons ok_668 (verifyBB4Children_cons ok_685 (verifyBB4Children_cons ok_686 (verifyBB4Children_cons ok_687 (verifyBB4Children_cons ok_688 (verifyBB4Children_cons ok_689 (verifyBB4Children_cons ok_690 (verifyBB4Children_cons ok_691 (verifyBB4Children_cons ok_692 (verifyBB4Children_cons ok_693 (verifyBB4Children_cons ok_694 (verifyBB4Children_cons ok_695 (verifyBB4Children_cons ok_696 (verifyBB4Children_cons ok_697 (verifyBB4Children_cons ok_698 (verifyBB4Children_nil)))))))))))))))))

private def c_700 : BB4Cert := L 0 8 2
private theorem ok_700 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 0), none, some (tr4 1 1 1)⟩ 3 false c_700 = true := by decide

private def c_701 : BB4Cert := L 0 9 2
private theorem ok_701 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 1), none, some (tr4 1 1 1)⟩ 3 false c_701 = true := by decide

private def c_702 : BB4Cert := N 9 [L 2 8 2, H 10, L 7 3 1, L 1 10 1, H 20, H 10, R 11 2 0, G ⟨3, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 1, 1), (0, 1, 5), (0, 2, 1), (0, 2, 5), (0, 3, 1), (0, 3, 5), (0, 4, 1), (0, 4, 5), (0, 5, 1), (0, 5, 5), (0, 6, 1), (0, 6, 5), (0, 7, 1), (0, 7, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 3, 0), (1, 3, 2), (1, 3, 4), (1, 5, 0), (1, 5, 2), (1, 5, 4), (1, 7, 0), (1, 7, 2), (1, 7, 4), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 0, 4), (2, 0, 5), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4), (2, 1, 5), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 2, 5), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 0), (2, 4, 1), (2, 4, 2), (2, 4, 3), (2, 4, 4), (2, 4, 5), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (2, 6, 0), (2, 6, 1), (2, 6, 2), (2, 6, 3), (2, 6, 4), (2, 6, 5), (2, 7, 0), (2, 7, 1), (2, 7, 2), (2, 7, 3), (2, 7, 4), (2, 7, 5), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 4), (3, 0, 5), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 4), (3, 1, 5), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 4), (3, 2, 5), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 4), (3, 3, 5), (3, 4, 0), (3, 4, 1), (3, 4, 2), (3, 4, 4), (3, 4, 5), (3, 5, 0), (3, 5, 1), (3, 5, 2), (3, 5, 4), (3, 5, 5), (3, 6, 0), (3, 6, 1), (3, 6, 2), (3, 6, 4), (3, 6, 5), (3, 7, 0), (3, 7, 1), (3, 7, 2), (3, 7, 4), (3, 7, 5)]⟩, H 13, H 10, L 7 3 1, H 11, H 16, H 10, R 13 2 0, G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 4, 5], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 5), (0, 3, 1), (0, 3, 5), (0, 7, 1), (0, 7, 5), (1, 1, 0), (1, 1, 4), (1, 3, 0), (1, 3, 2), (1, 3, 4), (1, 7, 0), (1, 7, 2), (1, 7, 4), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 0, 4), (2, 0, 5), (2, 1, 1), (2, 1, 3), (2, 1, 5), (2, 3, 1), (2, 3, 3), (2, 3, 5), (2, 7, 1), (2, 7, 3), (2, 7, 5), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 4), (3, 1, 5), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 4), (3, 3, 5), (3, 7, 0), (3, 7, 1), (3, 7, 2), (3, 7, 4), (3, 7, 5)]⟩]
private theorem ok_702 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 2), none, some (tr4 1 1 1)⟩ 3 false c_702 = true := by decide

private def c_703 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, L 7 4 1, L 8 1 1, H 10, L 0 10 2, C 3 6, C 1 10, H 10, L 0 10 2, L 3 6 3, L 8 1 1, H 10, L 1 8 1, L 1 14 1, L 1 14 1]
private theorem ok_703 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 0 3), none, some (tr4 1 1 1)⟩ 3 false c_703 = true := by decide

private def c_704 : BB4Cert := C 2 6
private theorem ok_704 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 0), none, some (tr4 1 1 1)⟩ 3 false c_704 = true := by decide

private def c_705 : BB4Cert := N 8 [C 0 9, C 0 10, H 10, H 9, C 0 9, C 0 10, H 10, H 9, L 6 9 1, L 0 10 2, C 3 6, H 9, C 5 5, C 1 8, H 10, H 9]
private theorem ok_705 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 1), none, some (tr4 1 1 1)⟩ 3 false c_705 = true := by decide

private def c_706 : BB4Cert := N 10 [C 2 9, H 11, C 8 3, C 1 11, R 0 11 1, C 5 8, R 9 2 0, R 10 1 0, H 14, H 11, C 7 4, H 12, R 5 7 2, C 5 6, R 9 2 0, R 10 1 0]
private theorem ok_706 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 2), none, some (tr4 1 1 1)⟩ 3 false c_706 = true := by decide

private def c_707 : BB4Cert := C 1 8
private theorem ok_707 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 0 1 3), none, some (tr4 1 1 1)⟩ 3 false c_707 = true := by decide

private def c_708 : BB4Cert := L 2 8 2
private theorem ok_708 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_708 = true := by decide

private def c_709 : BB4Cert := L 0 12 2
private theorem ok_709 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_709 = true := by decide

private def c_710 : BB4Cert := L 7 3 1
private theorem ok_710 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 2), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_710 = true := by decide

private def c_711 : BB4Cert := L 1 10 1
private theorem ok_711 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 0 3), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_711 = true := by decide

private def c_712 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩
private theorem ok_712 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 0), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_712 = true := by decide

private def c_713 : BB4Cert := G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (0, 3, 3), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩
private theorem ok_713 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_713 = true := by decide

private def c_714 : BB4Cert := H 14
private theorem ok_714 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 2), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_714 = true := by decide

private def c_715 : BB4Cert := F ⟨[(0, 1), (2, 3), (4, 5), (6, 7), (4, 4), (6, 8), (4, 5), (6, 7), (4, 9), (6, 8)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 1), (0, 1, 5), (0, 2, 1), (0, 2, 5), (0, 3, 1), (0, 3, 5), (0, 6, 1), (0, 6, 5), (0, 7, 1), (0, 7, 5), (0, 8, 1), (0, 8, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 3, 0), (1, 3, 2), (1, 3, 3), (1, 3, 4), (1, 5, 0), (1, 5, 2), (1, 5, 3), (1, 5, 4), (1, 7, 0), (1, 7, 2), (1, 7, 3), (1, 7, 4), (1, 9, 0), (1, 9, 2), (1, 9, 3), (1, 9, 4), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 3, 2), (2, 3, 3), (2, 5, 2), (2, 5, 3), (2, 7, 2), (2, 7, 3), (2, 9, 2), (2, 9, 3), (3, 1, 1), (3, 1, 5), (3, 2, 1), (3, 2, 5), (3, 3, 1), (3, 3, 5), (3, 6, 1), (3, 6, 5), (3, 7, 1), (3, 7, 5), (3, 8, 1), (3, 8, 5)]⟩
private theorem ok_715 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 0 1 3), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_715 = true := by decide

private def c_716 : BB4Cert := L 6 8 1
private theorem ok_716 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 0), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_716 = true := by decide

private def c_717 : BB4Cert := L 0 12 2
private theorem ok_717 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_717 = true := by decide

private def c_718 : BB4Cert := L 7 3 1
private theorem ok_718 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 2), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_718 = true := by decide

private def c_719 : BB4Cert := C 9 2
private theorem ok_719 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 0 3), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_719 = true := by decide

private def c_720 : BB4Cert := L 6 12 1
private theorem ok_720 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 0), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_720 = true := by decide

private def c_721 : BB4Cert := G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3)]⟩
private theorem ok_721 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 1), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_721 = true := by decide

private def c_722 : BB4Cert := L 6 5 1
private theorem ok_722 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_722 = true := by decide

private def c_723 : BB4Cert := F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 4)], [(0, 1), (2, 3), (0, 1), (4, 5), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 1), (0, 1, 5), (0, 3, 1), (0, 3, 5), (0, 4, 1), (0, 4, 5), (1, 1, 0), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 3, 0), (1, 3, 2), (1, 3, 3), (1, 3, 4), (1, 4, 0), (1, 4, 2), (1, 4, 3), (1, 4, 4), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (2, 4, 3), (3, 1, 1), (3, 1, 5), (3, 3, 1), (3, 3, 5), (3, 4, 1), (3, 4, 5)]⟩
private theorem ok_723 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), some (tr4 1 1 3), some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_723 = true := by decide

private def c_724 : BB4Cert := N 9 [c_708, c_709, c_710, c_711, c_712, c_713, c_714, c_715, c_716, c_717, c_718, c_719, c_720, c_721, c_722, c_723]
private theorem ok_724 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 0), none, some (tr4 1 1 1)⟩ 3 false c_724 = true := by
  unfold c_724
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_708 (verifyBB4Children_cons ok_709 (verifyBB4Children_cons ok_710 (verifyBB4Children_cons ok_711 (verifyBB4Children_cons ok_712 (verifyBB4Children_cons ok_713 (verifyBB4Children_cons ok_714 (verifyBB4Children_cons ok_715 (verifyBB4Children_cons ok_716 (verifyBB4Children_cons ok_717 (verifyBB4Children_cons ok_718 (verifyBB4Children_cons ok_719 (verifyBB4Children_cons ok_720 (verifyBB4Children_cons ok_721 (verifyBB4Children_cons ok_722 (verifyBB4Children_cons ok_723 (verifyBB4Children_nil)))))))))))))))))

private def c_725 : BB4Cert := L 0 9 2
private theorem ok_725 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 1), none, some (tr4 1 1 1)⟩ 3 false c_725 = true := by decide

private def c_726 : BB4Cert := N 10 [C 6 5, C 0 14, C 7 5, C 4 7, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 2, 2), (0, 2, 3), (0, 3, 1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 3, 1), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 2), (2, 1, 3), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 1), (3, 3, 3)]⟩, H 12, H 11, L 6 5 1, L 0 14 2, L 7 5 2, C 9 2, L 13 7 1, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 2), (1, 3, 0), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3)]⟩, H 12, H 11]
private theorem ok_726 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 2), none, some (tr4 1 1 1)⟩ 3 false c_726 = true := by decide

private def c_727 : BB4Cert := N 8 [L 0 9 2, L 0 10 2, L 7 4 1, L 8 1 1, H 12, H 9, C 7 2, H 10, H 10, L 0 10 2, H 11, L 8 1 1, L 6 3 1, H 9, H 11, H 10]
private theorem ok_727 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 0 3), none, some (tr4 1 1 1)⟩ 3 false c_727 = true := by decide

private def c_728 : BB4Cert := C 6 2
private theorem ok_728 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 0), none, some (tr4 1 1 1)⟩ 3 false c_728 = true := by decide

private def c_729 : BB4Cert := N 8 [C 2 7, C 0 11, C 1 9, C 1 9, R 0 9 1, C 5 6, H 10, H 9, L 6 7 1, L 0 11 2, C 7 2, C 8 2, R 5 5 2, C 5 4, H 10, H 9]
private theorem ok_729 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 1), none, some (tr4 1 1 1)⟩ 3 false c_729 = true := by decide

private def c_730 : BB4Cert := N 10 [R 6 5 1, H 11, R 8 3 0, R 4 7 1, R 0 11 1, R 5 8 2, R 9 2 0, R 10 1 0, R 7 6 0, H 11, R 7 4 0, H 12, R 5 7 2, R 5 6 2, R 9 2 0, R 10 1 0]
private theorem ok_730 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 2), none, some (tr4 1 1 1)⟩ 3 false c_730 = true := by decide

private def c_731 : BB4Cert := C 4 4
private theorem ok_731 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), some (tr4 1 1 3), none, some (tr4 1 1 1)⟩ 3 false c_731 = true := by decide

private def c_732 : BB4Cert := N 7 [c_700, c_701, c_702, c_703, c_704, c_705, c_706, c_707, c_724, c_725, c_726, c_727, c_728, c_729, c_730, c_731]
private theorem ok_732 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 1 1 1)⟩ 3 false c_732 = true := by
  unfold c_732
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_700 (verifyBB4Children_cons ok_701 (verifyBB4Children_cons ok_702 (verifyBB4Children_cons ok_703 (verifyBB4Children_cons ok_704 (verifyBB4Children_cons ok_705 (verifyBB4Children_cons ok_706 (verifyBB4Children_cons ok_707 (verifyBB4Children_cons ok_724 (verifyBB4Children_cons ok_725 (verifyBB4Children_cons ok_726 (verifyBB4Children_cons ok_727 (verifyBB4Children_cons ok_728 (verifyBB4Children_cons ok_729 (verifyBB4Children_cons ok_730 (verifyBB4Children_cons ok_731 (verifyBB4Children_nil)))))))))))))))))

private def c_733 : BB4Cert := N 6 [N 8 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 9, L 2 10 3, R 3 7 0, R 2 7 1, H 9, R 2 10 1, R 4 5 0, H 16, H 9, L 8 5 1, C 8 2, C 7 2, H 9, R 5 5 1, R 4 5 0], N 7 [H 9, C 0 11, H 8, C 4 4, R 0 8 1, H 12, R 5 3 0, H 11, H 9, H 18, H 8, H 9, H 11, H 10, R 5 3 0, C 6 2], N 7 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 8, C 9 3, C 4 4, R 0 8 1, H 13, R 5 3 0, C 5 4, H 11, H 8, L 7 5 1, C 7 2, C 10 2, H 11, R 5 3 0, C 6 2], R 4 3 0, R 0 7 1, N 11 [G ⟨4, [0, 1, 3, 7, 14, 15], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 5), (0, 3, 5), (0, 7, 0), (0, 7, 1), (0, 7, 5), (0, 15, 0), (0, 15, 1), (0, 15, 5), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 14, 0), (1, 15, 0), (2, 0, 2), (2, 0, 10), (2, 0, 11), (2, 1, 11), (2, 3, 0), (2, 3, 2), (2, 3, 3), (2, 3, 10), (2, 3, 11), (2, 7, 3), (2, 7, 11), (2, 15, 0), (2, 15, 2), (2, 15, 3), (2, 15, 10), (2, 15, 11), (3, 1, 1), (3, 1, 5), (3, 7, 0), (3, 7, 1), (3, 7, 5), (3, 15, 0), (3, 15, 1), (3, 15, 5)]⟩, H 12, H 23, R 3 10 0, R 2 10 1, H 12, R 5 8 0, R 4 8 0, H 15, H 12, L 11 5 1, C 11 2, C 10 2, H 12, R 5 8 0, R 4 8 0], R 5 2 0, R 6 1 0, N 8 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 1, 3), (0, 3, 1), (0, 3, 3), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 9, L 8 8 1, R 4 9 1, R 0 13 1, H 9, R 10 6 0, H 13, H 16, H 9, L 8 5 1, C 8 2, C 7 2, H 9, R 5 6 1, R 6 5 2], N 7 [H 9, L 0 11 3, H 8, R 3 6 0, R 2 6 1, R 0 10 1, H 8, R 4 4 0, H 9, H 18, H 8, H 9, H 9, H 11, H 8, R 4 4 0], N 7 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 8, L 9 3 1, R 3 6 0, R 2 6 1, H 8, R 5 4 0, R 4 4 0, H 11, H 8, L 7 5 1, C 7 2, C 7 2, H 8, R 5 4 0, R 4 4 0], N 8 [G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 9, C 10 5, R 4 5 0, R 0 9 1, H 14, R 5 4 0, R 4 9 0, H 18, H 9, L 9 5 1, C 7 2, C 11 2, H 12, R 5 4 0, R 6 3 1], N 10 [G ⟨4, [0, 1, 3, 7, 15], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 5), (0, 3, 5), (0, 7, 1), (0, 7, 5), (0, 15, 0), (0, 15, 1), (0, 15, 5), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 15, 0), (2, 0, 2), (2, 0, 10), (2, 0, 11), (2, 1, 11), (2, 3, 0), (2, 3, 2), (2, 3, 3), (2, 3, 10), (2, 3, 11), (2, 7, 3), (2, 7, 11), (2, 15, 0), (2, 15, 2), (2, 15, 3), (2, 15, 10), (2, 15, 11), (3, 1, 1), (3, 1, 5), (3, 7, 0), (3, 7, 1), (3, 7, 5), (3, 15, 0), (3, 15, 1), (3, 15, 5)]⟩, H 11, H 24, R 3 9 0, R 2 9 1, H 11, R 5 7 0, R 4 7 0, H 20, H 11, L 11 5 1, C 10 2, C 9 2, H 11, R 5 7 0, R 4 7 0], N 9 [G ⟨4, [0, 1, 3, 7, 15], [0, 1, 2, 3, 4, 5, 10, 11], [(0, 0, 0), (0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 5), (0, 3, 5), (0, 7, 1), (0, 7, 5), (0, 15, 1), (0, 15, 5), (1, 1, 0), (1, 1, 2), (1, 1, 10), (1, 15, 0), (2, 0, 2), (2, 0, 10), (2, 0, 11), (2, 1, 11), (2, 3, 0), (2, 3, 2), (2, 3, 3), (2, 3, 10), (2, 3, 11), (2, 7, 3), (2, 7, 11), (2, 15, 0), (2, 15, 2), (2, 15, 3), (2, 15, 10), (2, 15, 11), (3, 1, 1), (3, 1, 5), (3, 7, 0), (3, 7, 1), (3, 7, 5), (3, 15, 0), (3, 15, 1), (3, 15, 5)]⟩, H 10, H 19, R 3 8 0, R 2 8 1, H 10, R 5 6 0, R 4 6 0, H 13, H 10, L 9 5 1, C 9 2, C 8 2, H 10, R 5 6 0, R 4 6 0], R 5 2 0, R 6 1 0]
private theorem ok_733 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 1 1 2)⟩ 3 false c_733 = true := by decide

private def c_734 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, L 2 8 2, L 0 9 2, C 2 6, H 8, C 2 9, C 2 8, H 9, L 0 9 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 3, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, L 0 9 2, C 6 2, H 8, R 5 5 2, C 4 4]
private theorem ok_734 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 0 0), some (tr4 1 1 3)⟩ 3 false c_734 = true := by decide

private def c_735 : BB4Cert := N 6 [C 2 5, C 0 9, H 7, C 0 12, R 0 7 1, H 11, R 5 3 1, C 1 7, H 14, L 0 9 2, H 7, C 4 4, H 10, H 9, R 5 3 1, C 5 2]
private theorem ok_735 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 0 1), some (tr4 1 1 3)⟩ 3 false c_735 = true := by decide

private def c_736 : BB4Cert := N 6 [C 2 5, H 7, C 7 3, C 8 4, R 0 7 1, H 12, R 5 3 1, C 5 4, H 16, H 7, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 1), (2, 1, 3), (2, 3, 1), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, C 4 4, C 9 2, H 10, R 5 3 1, C 5 2]
private theorem ok_736 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 0 2), some (tr4 1 1 3)⟩ 3 false c_736 = true := by decide

private def c_737 : BB4Cert := C 4 2
private theorem ok_737 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 0 3), some (tr4 1 1 3)⟩ 3 false c_737 = true := by decide

private def c_738 : BB4Cert := R 0 6 1
private theorem ok_738 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 1 0), some (tr4 1 1 3)⟩ 3 false c_738 = true := by decide

private def c_739 : BB4Cert := N 10 [H 15, H 11, H 21, H 13, R 2 9 1, H 11, R 5 8 1, R 4 7 0, F ⟨[(0, 1), (2, 3), (2, 2), (4, 5), (2, 2), (2, 6), (7, 8), (2, 2), (2, 6)], [(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 8), (6, 7)], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 0, 8), (0, 3, 0), (0, 3, 1), (0, 3, 5), (0, 3, 8), (0, 6, 0), (0, 6, 1), (0, 6, 5), (0, 6, 8), (1, 1, 0), (1, 4, 0), (1, 5, 0), (1, 7, 0), (1, 8, 0), (2, 0, 2), (2, 0, 6), (2, 1, 3), (2, 1, 7), (2, 5, 3), (2, 5, 7), (2, 8, 3), (2, 8, 7), (3, 1, 1), (3, 1, 5), (3, 1, 8), (3, 3, 0), (3, 3, 3), (3, 3, 7), (3, 5, 1), (3, 5, 5), (3, 5, 8), (3, 6, 0), (3, 6, 3), (3, 6, 7), (3, 8, 1), (3, 8, 5), (3, 8, 8)]⟩, H 11, G ⟨3, [0, 1, 3, 6, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 3, 0), (0, 3, 1), (0, 7, 0), (0, 7, 1), (1, 1, 0), (1, 6, 0), (1, 7, 0), (2, 0, 2), (2, 0, 6), (2, 0, 7), (2, 1, 3), (2, 1, 7), (2, 3, 3), (2, 3, 7), (2, 7, 3), (2, 7, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 0), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, R 4 9 1, C 9 2, H 11, R 5 8 1, R 4 7 0]
private theorem ok_739 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 1 1), some (tr4 1 1 3)⟩ 3 false c_739 = true := by decide

private def c_740 : BB4Cert := R 5 2 0
private theorem ok_740 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 1 2), some (tr4 1 1 3)⟩ 3 false c_740 = true := by decide

private def c_741 : BB4Cert := R 5 1 0
private theorem ok_741 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 0 1 3), some (tr4 1 1 3)⟩ 3 false c_741 = true := by decide

private def c_742 : BB4Cert := N 7 [L 0 8 2, L 0 9 2, L 20 10 1, H 10, R 4 7 1, H 8, R 4 11 1, C 4 5, H 9, L 0 9 2, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 1, 3), (0, 3, 3), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, H 10, C 6 2, H 8, R 5 6 2, R 4 5 1]
private theorem ok_742 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 0 0), some (tr4 1 1 3)⟩ 3 false c_742 = true := by decide

private def c_743 : BB4Cert := N 6 [L 2 5 2, L 0 9 2, H 7, L 0 12 2, R 2 5 1, R 0 9 1, H 7, R 4 3 0, H 15, L 0 9 2, H 7, R 4 5 1, H 8, H 10, H 7, R 4 3 0]
private theorem ok_743 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 0 1), some (tr4 1 1 3)⟩ 3 false c_743 = true := by decide

private def c_744 : BB4Cert := N 6 [L 2 5 2, H 7, L 7 3 1, L 3 8 3, R 2 5 1, H 7, R 5 4 1, R 4 3 0, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 8), (6, 7)], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 0, 8), (0, 3, 5), (0, 3, 8), (0, 5, 5), (0, 5, 8), (1, 1, 0), (2, 0, 2), (2, 0, 6), (2, 1, 3), (2, 1, 7), (2, 4, 3), (2, 4, 7), (2, 6, 3), (2, 6, 7), (3, 1, 1), (3, 1, 5), (3, 1, 8), (3, 3, 0), (3, 3, 3), (3, 3, 7), (3, 4, 1), (3, 4, 5), (3, 4, 8), (3, 5, 0), (3, 5, 3), (3, 5, 7), (3, 6, 1), (3, 6, 5), (3, 6, 8)]⟩, H 7, G ⟨2, [0, 1, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 2), (2, 0, 2), (2, 0, 3), (2, 1, 3), (2, 3, 3), (3, 1, 1), (3, 1, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, R 4 5 1, C 6 2, H 7, R 5 4 1, R 4 3 0]
private theorem ok_744 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 0 2), some (tr4 1 1 3)⟩ 3 false c_744 = true := by decide

private def c_745 : BB4Cert := R 4 3 0
private theorem ok_745 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 0 3), some (tr4 1 1 3)⟩ 3 false c_745 = true := by decide

private def c_746 : BB4Cert := N 9 [L 8 10 1, H 10, H 22, C 8 4, R 2 8 1, H 10, R 5 7 0, R 4 6 0, H 13, H 10, G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 3, 1), (0, 7, 0), (0, 7, 1), (1, 1, 0), (1, 7, 0), (2, 0, 2), (2, 0, 6), (2, 0, 7), (2, 1, 3), (2, 1, 7), (2, 3, 3), (2, 3, 7), (2, 7, 3), (2, 7, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 0), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, R 4 8 0, C 8 2, H 10, R 5 7 0, R 4 6 0]
private theorem ok_746 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 1 0), some (tr4 1 1 3)⟩ 3 false c_746 = true := by decide

private def c_747 : BB4Cert := N 8 [H 13, H 9, H 17, H 11, R 2 7 1, H 9, R 5 6 1, R 4 5 0, F ⟨[(0, 1), (2, 3), (2, 2), (2, 4), (2, 5), (2, 6), (2, 5)], [(0, 1), (2, 3), (4, 4), (4, 5), (4, 4), (6, 7), (4, 4), (4, 8), (6, 7)], [(0, 0, 0), (0, 0, 1), (0, 0, 5), (0, 0, 8), (0, 3, 1), (0, 3, 5), (0, 3, 8), (0, 5, 1), (0, 5, 5), (0, 5, 8), (1, 1, 0), (1, 4, 0), (1, 6, 0), (2, 0, 2), (2, 0, 6), (2, 1, 3), (2, 1, 7), (2, 4, 3), (2, 4, 7), (2, 6, 3), (2, 6, 7), (3, 1, 1), (3, 1, 5), (3, 1, 8), (3, 3, 0), (3, 3, 3), (3, 3, 7), (3, 4, 1), (3, 4, 5), (3, 4, 8), (3, 5, 0), (3, 5, 3), (3, 5, 7), (3, 6, 1), (3, 6, 5), (3, 6, 8)]⟩, H 9, G ⟨3, [0, 1, 3, 7], [0, 1, 2, 3, 6, 7], [(0, 0, 0), (0, 0, 1), (0, 3, 1), (0, 7, 1), (1, 1, 0), (1, 7, 0), (2, 0, 2), (2, 0, 6), (2, 0, 7), (2, 1, 3), (2, 1, 7), (2, 3, 3), (2, 3, 7), (2, 7, 3), (2, 7, 7), (3, 1, 1), (3, 1, 3), (3, 1, 7), (3, 3, 0), (3, 3, 1), (3, 3, 3), (3, 3, 7), (3, 7, 0), (3, 7, 1), (3, 7, 3), (3, 7, 7)]⟩, R 4 7 1, C 7 2, H 9, R 5 6 1, R 4 5 0]
private theorem ok_747 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 1 1), some (tr4 1 1 3)⟩ 3 false c_747 = true := by decide

private def c_748 : BB4Cert := R 5 2 0
private theorem ok_748 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 1 2), some (tr4 1 1 3)⟩ 3 false c_748 = true := by decide

private def c_749 : BB4Cert := R 5 1 0
private theorem ok_749 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, some (tr4 1 1 3), some (tr4 1 1 3)⟩ 3 false c_749 = true := by decide

private def c_750 : BB4Cert := N 5 [c_734, c_735, c_736, c_737, c_738, c_739, c_740, c_741, c_742, c_743, c_744, c_745, c_746, c_747, c_748, c_749]
private theorem ok_750 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, some (tr4 1 1 3)⟩ 3 false c_750 = true := by
  unfold c_750
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_734 (verifyBB4Children_cons ok_735 (verifyBB4Children_cons ok_736 (verifyBB4Children_cons ok_737 (verifyBB4Children_cons ok_738 (verifyBB4Children_cons ok_739 (verifyBB4Children_cons ok_740 (verifyBB4Children_cons ok_741 (verifyBB4Children_cons ok_742 (verifyBB4Children_cons ok_743 (verifyBB4Children_cons ok_744 (verifyBB4Children_cons ok_745 (verifyBB4Children_cons ok_746 (verifyBB4Children_cons ok_747 (verifyBB4Children_cons ok_748 (verifyBB4Children_cons ok_749 (verifyBB4Children_nil)))))))))))))))))

private def c_751 : BB4Cert := N 4 [c_607, c_608, c_609, c_610, c_611, c_644, c_645, c_646, c_647, c_648, c_649, c_666, c_699, c_732, c_733, c_750]
private theorem ok_751 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, some (tr4 1 1 3), none, none, none⟩ 3 false c_751 = true := by
  unfold c_751
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_607 (verifyBB4Children_cons ok_608 (verifyBB4Children_cons ok_609 (verifyBB4Children_cons ok_610 (verifyBB4Children_cons ok_611 (verifyBB4Children_cons ok_644 (verifyBB4Children_cons ok_645 (verifyBB4Children_cons ok_646 (verifyBB4Children_cons ok_647 (verifyBB4Children_cons ok_648 (verifyBB4Children_cons ok_649 (verifyBB4Children_cons ok_666 (verifyBB4Children_cons ok_699 (verifyBB4Children_cons ok_732 (verifyBB4Children_cons ok_733 (verifyBB4Children_cons ok_750 (verifyBB4Children_nil)))))))))))))))))

def cert : BB4Cert := N 3 [c_0, c_1, c_2, c_83, c_84, c_101, c_118, c_167, c_280, c_281, c_282, c_379, c_444, c_557, c_606, c_751]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 0 2), some (tr4 0 0 0), none, none, none, none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_83 (verifyBB4Children_cons ok_84 (verifyBB4Children_cons ok_101 (verifyBB4Children_cons ok_118 (verifyBB4Children_cons ok_167 (verifyBB4Children_cons ok_280 (verifyBB4Children_cons ok_281 (verifyBB4Children_cons ok_282 (verifyBB4Children_cons ok_379 (verifyBB4Children_cons ok_444 (verifyBB4Children_cons ok_557 (verifyBB4Children_cons ok_606 (verifyBB4Children_cons ok_751 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_0_8
