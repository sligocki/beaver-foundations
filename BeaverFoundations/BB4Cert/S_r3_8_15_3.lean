import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_8_15_3

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := C 0 6
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 0 0), some (tr4 0 0 3)⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := N 7 [L 0 8 2, L 6 2 1, L 7 1 1, L 5 3 1, N 8 [C 0 9, C 6 3, C 0 10, C 5 4, C 0 9, C 6 3, C 0 10, C 5 4, H 10, L 6 3 1, C 7 2, L 5 4 1, C 3 10, C 1 8, H 16, H 10], N 8 [C 0 9, C 6 3, C 6 4, C 5 4, C 0 9, C 6 3, C 6 4, C 5 4, H 11, L 6 3 1, C 7 2, L 5 4 1, C 3 10, C 1 8, R 6 4 1, C 8 2], N 10 [C 0 11, C 6 5, C 11 1, C 5 6, C 0 11, C 6 5, C 11 1, C 5 6, H 13, C 2 11, C 7 4, L 5 6 1, C 3 12, C 1 10, R 11 1 0, C 9 2], C 4 4, N 9 [H 10, L 6 5 1, L 7 6 1, L 4 6 1, H 10, R 6 5 2, R 12 3 0, C 5 8, H 10, L 6 5 1, L 2 8 2, L 4 6 1, H 10, C 3 12, H 14, C 3 8], L 6 2 1, L 7 1 1, L 5 3 1, N 8 [C 0 10, H 9, H 11, C 4 5, H 15, R 6 3 1, H 17, C 1 9, H 11, H 9, C 2 7, L 4 5 1, C 3 11, C 3 9, C 3 13, H 10], N 8 [H 9, C 6 4, C 1 12, C 4 5, C 0 16, R 6 3 1, C 1 16, C 1 9, H 9, L 6 4 1, C 2 7, L 4 5 1, C 3 11, C 3 9, C 3 11, C 8 2], N 10 [H 11, C 6 6, R 14 1 0, C 4 7, C 0 18, R 6 5 1, R 11 1 0, C 1 11, H 11, L 3 13 1, C 2 9, L 4 7 1, C 3 13, C 3 11, R 11 1 0, C 9 2], C 3 5]
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 0 1), some (tr4 0 0 3)⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := N 6 [C 0 7, L 6 2 1, C 6 1, C 5 2, C 0 7, N 9 [C 0 10, C 7 3, C 6 4, C 5 5, C 0 10, C 7 3, C 6 4, C 5 5, H 12, L 7 3 1, C 8 2, L 5 5 1, C 3 11, C 1 9, R 6 4 0, C 10 2], C 6 1, C 5 2, N 8 [H 9, L 6 5 1, C 9 2, C 4 5, C 14 2, H 11, R 6 3 1, H 11, H 9, L 6 5 1, C 2 7, L 4 5 1, C 3 11, C 3 9, H 10, C 9 2], L 6 2 1, L 6 1 1, L 5 2 1, C 3 8, C 1 6, R 6 1 0, C 7 2]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 0 2), some (tr4 0 0 3)⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := C 5 1
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 0 3), some (tr4 0 0 3)⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := C 0 6
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 1 0), some (tr4 0 0 3)⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := N 7 [L 0 8 2, L 6 2 1, L 7 1 1, L 5 3 2, N 8 [C 0 9, C 6 3, C 0 10, C 5 4, C 0 9, C 6 3, C 0 10, C 5 4, H 10, L 6 3 1, C 7 2, H 10, C 3 10, C 1 8, R 0 10 1, R 5 4 0], N 8 [C 0 9, C 6 3, C 6 4, C 5 4, C 0 9, C 6 3, C 6 4, C 5 4, H 11, L 6 3 1, C 7 2, C 8 2, C 3 10, C 1 8, R 6 4 1, R 5 4 0], R 5 4 0, C 4 4, N 9 [H 10, L 6 5 1, H 14, L 4 6 1, H 10, R 6 5 2, H 14, H 14, H 10, L 6 5 1, L 2 8 2, L 4 6 1, H 10, C 3 12, H 14, C 3 8], L 6 2 1, L 7 1 1, N 9 [L 0 10 2, L 6 4 1, L 7 3 1, L 5 5 2, H 10, C 6 5, R 29 3 0, C 4 6, H 12, L 6 4 1, L 7 3 1, C 8 2, H 10, C 3 11, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 3 7], N 8 [C 0 10, H 9, R 5 5 0, C 4 5, R 0 9 1, R 6 3 1, R 3 11 2, R 5 4 0, H 11, H 9, C 2 7, L 4 5 1, C 3 11, C 3 9, C 3 13, R 5 4 0], N 8 [H 9, C 6 4, R 5 5 0, C 4 5, R 0 9 1, R 6 3 1, R 1 9 2, R 5 4 0, H 9, L 6 4 1, C 2 7, L 4 5 1, C 3 11, C 3 9, C 3 11, R 5 4 0], R 5 4 0, C 3 5]
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 1 1), some (tr4 0 0 3)⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := N 6 [C 0 7, L 6 2 1, C 6 1, C 5 2, C 0 7, N 9 [C 0 10, C 7 3, C 6 4, C 5 5, C 0 10, C 7 3, C 6 4, C 5 5, H 12, L 7 3 1, C 8 2, R 5 7 0, C 3 11, C 1 9, R 6 4 0, R 5 5 0], C 6 1, C 5 2, N 8 [H 9, L 6 5 1, R 5 5 0, C 4 5, R 0 9 1, H 11, R 6 3 1, R 5 4 0, H 9, L 6 5 1, C 2 7, L 4 5 1, C 3 11, C 3 9, H 10, R 5 4 0], L 6 2 1, L 6 1 1, R 5 4 0, C 3 8, C 1 6, R 6 1 0, R 5 2 0]
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 1 2), some (tr4 0 0 3)⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := C 5 1
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 0 1 3), some (tr4 0 0 3)⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 7 [N 8 [C 0 9, H 10, H 9, C 5 4, C 0 9, H 10, H 9, C 5 4, C 6 3, H 10, H 9, L 5 4 1, C 3 10, C 1 8, H 9, C 3 8], N 10 [L 0 11 2, L 9 2 1, L 10 1 1, L 5 6 1, H 11, C 8 3, H 13, C 4 7, L 6 5 2, L 9 2 1, L 10 1 1, L 5 6 1, H 11, C 7 4, H 13, C 3 8], N 10 [L 0 11 2, H 12, H 11, L 5 6 1, C 0 12, H 12, C 8 3, C 4 7, L 6 5 2, H 12, H 11, L 5 6 1, C 3 14, C 7 4, R 8 3 0, C 3 8], C 4 4, N 14 [L 0 15 2, H 16, H 15, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 0 16, C 0 16, C 13 3, C 4 11, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 0, 1), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 16, H 15, L 13 6 1, C 3 18, C 7 8, R 13 3 1, C 3 12], N 9 [H 10, L 11 2 1, H 12, L 4 6 1, H 10, R 7 3 0, H 12, H 12, H 10, L 13 2 1, L 2 8 2, L 4 6 1, H 10, R 7 3 0, H 12, C 3 8], N 8 [C 3 10, C 1 8, H 12, H 10, R 0 9 2, R 7 4 0, R 8 1 0, R 5 4 1, R 6 3 0, L 1 8 1, L 2 8 2, H 10, H 16, H 14, R 8 1 0, H 10], R 5 3 1, N 8 [L 0 9 2, H 10, H 9, L 5 4 1, C 0 10, C 6 4, C 8 3, C 4 5, L 6 3 2, H 10, H 9, L 5 4 1, C 3 12, C 7 2, R 8 3 0, C 3 6], N 10 [L 0 11 2, L 9 2 1, L 10 1 1, L 5 6 1, H 11, L 8 3 1, L 2 9 2, L 4 7 1, L 6 5 2, L 9 2 1, L 10 1 1, L 5 6 1, H 11, L 7 4 1, L 3 10 1, L 3 8 1], C 2 6, L 4 4 1, C 3 10, C 3 8, N 8 [H 9, C 7 2, H 11, C 3 6, H 15, R 7 4 0, R 8 1 0, R 5 4 1, H 9, H 12, C 3 8, L 3 6 1, C 3 12, C 3 10, R 8 1 0, H 10], N 9 [L 0 11 2, H 14, H 13, L 4 6 1, R 0 11 2, R 7 3 0, R 8 3 1, C 4 9, L 3 11 1, L 3 8 1, L 2 8 2, L 4 6 1, C 3 14, R 7 3 0, R 8 3 1, C 3 8]]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 0 0), some (tr4 0 0 3)⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := N 7 [L 0 8 2, L 6 2 1, L 7 1 1, L 5 3 1, N 8 [L 0 9 2, L 6 3 1, H 11, L 5 4 1, C 0 10, H 9, H 11, C 4 5, H 10, L 6 3 1, C 7 2, L 5 4 1, C 3 12, H 9, H 11, C 3 6], N 8 [L 0 9 2, L 6 3 1, C 6 4, L 5 4 1, H 9, C 9 3, C 8 3, C 4 5, H 11, L 6 3 1, C 7 2, L 5 4 1, H 9, C 3 10, R 8 3 0, C 3 6], C 2 6, L 4 4 1, N 9 [H 10, L 6 5 1, L 7 6 1, L 4 6 1, H 10, R 10 5 0, C 13 3, L 4 9 1, H 10, L 6 5 1, L 2 8 2, L 4 6 1, H 10, C 3 14, C 3 10, L 3 8 1], L 6 2 1, L 7 1 1, L 5 3 1, N 8 [L 0 10 2, H 9, H 11, L 4 5 1, L 1 15 1, H 9, H 11, H 11, H 11, H 9, L 2 7 2, L 4 5 1, C 3 13, H 9, H 11, C 3 7], N 8 [H 9, L 6 4 1, L 1 12 1, L 4 5 1, H 9, R 9 3 0, R 8 3 0, C 4 8, H 9, L 6 4 1, L 2 7 2, L 4 5 1, H 9, C 3 11, R 8 3 0, C 3 7], C 3 7, L 3 5 1]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 0 1), some (tr4 0 0 3)⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 6 [L 0 7 2, L 6 2 1, L 6 1 1, L 5 2 1, N 7 [C 0 8, C 6 3, C 0 9, C 5 3, C 0 8, C 6 3, C 0 9, C 5 3, H 9, L 6 3 2, C 6 2, L 5 3 1, C 3 9, C 1 7, C 2 13, C 2 7], N 7 [C 0 8, C 6 3, C 6 4, C 5 3, C 0 8, C 6 3, C 6 4, C 5 3, H 10, L 6 3 2, C 6 2, L 5 3 1, C 3 9, C 1 7, R 6 4 0, C 2 7], C 2 7, C 4 3, N 8 [H 9, L 6 5 1, L 2 9 2, L 4 5 1, H 9, R 6 5 1, C 2 13, C 2 9, H 9, L 6 5 1, L 2 7 2, L 4 5 1, H 9, C 3 11, C 3 11, C 3 7], L 6 2 1, L 6 1 1, L 5 2 1, N 7 [C 0 9, H 8, C 2 8, C 4 4, C 2 12, R 6 3 0, C 2 14, R 5 3 1, H 10, H 8, C 2 6, L 4 4 1, C 3 10, C 3 8, C 3 12, C 3 8], N 7 [H 8, C 6 4, C 2 8, C 4 4, C 2 12, R 6 3 0, C 2 12, R 5 3 1, H 8, L 6 4 2, C 2 6, L 4 4 1, C 3 10, C 3 8, C 3 10, C 3 8], C 3 8, C 3 4]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 0 2), some (tr4 0 0 3)⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := L 5 1 1
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 0 3), some (tr4 0 0 3)⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := C 3 7
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 1 0), some (tr4 0 0 3)⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := C 1 5
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 1 1), some (tr4 0 0 3)⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 6 [N 7 [C 0 8, L 0 10 2, C 0 9, C 5 3, C 0 8, L 0 10 2, C 0 9, C 5 3, H 9, L 0 10 2, L 0 9 2, L 3 10 1, C 3 9, C 1 7, C 6 2, R 5 3 0], N 7 [C 0 8, L 8 2 1, L 8 2 1, C 5 3, C 0 8, L 8 2 1, L 8 2 1, C 5 3, H 10, L 8 2 1, L 8 2 1, L 3 10 1, C 3 9, C 1 7, C 6 2, R 5 3 0], R 5 3 0, C 4 3, R 0 7 1, N 9 [C 3 11, C 1 9, C 6 4, R 5 5 0, R 0 10 1, R 7 3 1, R 6 4 0, R 5 5 0, H 12, L 1 9 1, C 8 2, R 5 7 0, R 3 11 2, R 1 9 2, R 6 4 0, R 5 5 0], R 6 1 0, R 5 2 0, N 7 [L 0 8 2, H 11, H 10, L 5 3 2, C 0 9, H 8, R 5 4 0, C 4 4, H 9, H 11, H 10, C 3 8, C 3 11, H 8, R 5 4 0, C 3 5], N 7 [L 0 8 2, L 8 2 1, L 8 2 1, L 5 3 2, H 8, L 9 2 1, R 5 4 0, C 4 4, H 10, L 8 2 1, L 8 2 1, C 3 8, H 8, C 3 9, R 5 4 0, C 3 5], C 2 5, L 4 3 1, C 3 9, C 3 7, R 6 1 0, R 5 2 0]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 1 2), some (tr4 0 0 3)⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := R 5 1 0
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), some (tr4 1 1 3), some (tr4 0 0 3)⟩ 3 false c_15 = true := by decide

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 1 0 2), none, none, some (tr4 1 1 3), none, some (tr4 0 0 3)⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (3 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_8_15_3
