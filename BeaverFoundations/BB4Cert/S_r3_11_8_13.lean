import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_11_8_13

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := R 1 5 0
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 0 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := C 5 5
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 0 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := N 5 [C 1 6, C 9 5, C 6 4, N 6 [C 0 7, H 12, H 11, H 7, C 0 7, H 12, H 11, H 7, H 10, C 5 3, H 11, H 7, R 0 7 0, C 1 6, H 11, H 7], R 0 6 0, R 1 5 0, C 4 4, N 6 [R 0 7 0, C 1 6, C 9 5, H 8, R 0 7 0, R 1 6 0, R 4 5 1, R 6 1 0, C 4 4, R 5 3 0, L 9 5 1, H 8, R 0 7 0, R 1 6 0, R 2 5 1, R 6 1 0], C 7 3, L 5 7 1, L 6 4 1, N 6 [C 8 4, H 12, H 11, H 7, C 1 7, H 12, H 8, H 8, H 10, L 5 3 1, H 11, H 7, R 1 7 1, H 9, C 5 2, H 8], R 0 6 0, R 1 5 0, C 2 4, N 6 [R 1 7 0, C 7 6, C 5 2, H 7, R 0 7 0, R 1 6 0, R 4 5 1, R 6 1 0, C 3 4, L 7 6 1, H 8, H 7, R 0 7 0, R 1 6 0, R 2 5 1, R 6 1 0]]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 0 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := N 5 [C 1 6, N 7 [C 0 8, C 8 5, C 10 5, C 7 1, C 0 8, C 8 5, C 10 5, C 7 1, C 9 5, H 9, L 10 5 1, L 7 1 1, C 14 5, C 1 7, C 8 5, R 7 1 0], N 6 [C 0 7, C 10 4, C 7 4, H 7, C 0 7, C 10 4, C 7 4, H 7, C 7 4, H 10, L 7 4 1, H 7, R 0 7 0, C 1 6, C 9 4, H 7], N 7 [C 0 8, C 6 6, C 6 5, C 7 1, C 0 8, C 6 6, C 6 5, C 7 1, C 6 4, H 9, L 6 5 1, L 7 1 1, C 5 9, C 1 7, C 6 5, R 7 1 0], R 0 6 0, R 1 5 0, C 4 4, N 6 [R 0 7 0, C 1 6, C 9 5, C 9 1, R 0 7 0, R 1 6 0, R 4 5 1, R 6 1 0, C 4 4, H 8, L 9 5 1, L 11 1 1, R 0 7 0, R 1 6 0, R 2 5 1, R 6 1 0], C 7 3, N 7 [L 0 8 3, H 14, H 13, L 7 1 1, H 12, H 9, H 13, H 11, H 12, H 9, H 13, L 7 1 1, C 4 5, H 9, H 13, H 13], N 6 [C 8 10, L 10 4 1, L 7 4 1, H 7, C 1 7, H 8, L 8 4 1, L 7 4 1, L 7 4 2, H 10, L 7 4 1, H 7, R 1 7 1, L 7 4 1, C 2 6, C 5 2], N 7 [H 10, L 6 6 1, L 6 5 1, L 7 1 1, C 1 12, H 11, H 8, C 6 2, L 6 4 1, H 9, L 6 5 1, L 7 1 1, C 3 5, L 6 3 1, H 8, L 5 3 1], R 0 6 0, R 1 5 0, C 2 4, N 6 [R 1 7 0, C 7 8, H 7, C 5 2, R 0 7 0, R 1 6 0, R 4 5 1, R 6 1 0, C 3 4, H 13, H 7, R 5 3 0, R 0 7 0, R 1 6 0, R 2 5 1, R 6 1 0]]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 0 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 5 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 1 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_4 = true := by decide

private def c_5 : BB4Cert := R 1 4 0
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 1 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_5 = true := by decide

private def c_6 : BB4Cert := R 4 3 0
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := N 5 [R 0 6 0, R 1 5 0, C 2 4, N 7 [C 1 8, C 9 1, H 8, C 9 1, R 0 8 0, R 1 7 0, C 4 6, C 11 1, C 9 5, H 11, H 8, L 9 1 1, R 0 8 0, R 1 7 0, C 2 6, C 6 2], R 0 6 0, R 1 5 0, R 4 4 0, R 5 1 0, R 4 3 0, N 7 [R 1 8 0, C 4 4, C 8 8, H 8, R 0 8 0, R 1 7 0, R 4 6 0, R 5 3 1, R 3 5 0, H 9, H 14, H 8, R 0 8 0, R 1 7 0, R 2 6 1, H 10], N 9 [R 0 10 0, R 1 9 0, C 2 8, H 11, R 0 10 0, R 1 9 0, R 4 8 1, R 8 5 0, R 4 7 1, H 11, C 6 4, H 11, R 0 10 0, R 1 9 0, R 2 8 1, H 11], N 7 [H 10, L 9 1 1, H 8, L 9 1 1, R 3 5 0, R 1 9 0, H 8, L 19 1 1, R 4 11 2, H 11, H 8, L 9 1 1, R 3 5 0, R 1 9 0, H 8, R 8 3 0], R 0 6 0, R 1 5 0, R 2 4 1, R 5 1 0]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 0 1 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := C 3 2
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_8 = true := by decide

private def c_9 : BB4Cert := N 8 [G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1)]⟩, L 6 3 1, L 5 7 1, N 9 [L 0 10 3, L 5 8 1, L 5 7 1, H 10, C 5 6, C 10 11, L 5 7 1, H 10, L 5 6 1, L 7 3 2, L 5 7 1, H 10, L 4 7 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, L 5 7 1, H 10], R 1 14 2, R 9 10 1, R 9 7 0, N 9 [H 13, L 1 9 2, L 5 7 1, H 10, R 1 10 2, H 13, H 11, H 11, L 4 7 1, H 15, L 5 7 1, H 10, R 3 18 2, R 1 14 2, H 11, H 11], L 5 5 1, L 6 3 1, L 5 7 1, N 9 [C 11 4, L 5 8 1, L 5 7 1, H 10, C 5 6, C 6 4, H 11, H 13, L 5 6 1, L 7 3 2, L 5 7 1, H 10, L 3 7 2, L 5 5 1, C 8 2, H 13], L 4 7 1, L 4 5 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1)]⟩, N 9 [H 13, L 5 5 1, H 11, H 12, R 1 10 2, H 13, H 11, H 11, L 3 7 2, L 5 5 1, C 8 2, H 12, L 15 9 1, L 4 7 1, H 11, H 11]]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_9 = true := by decide

private def c_10 : BB4Cert := N 5 [R 1 9 1, L 9 5 1, L 6 4 1, N 6 [L 0 7 3, H 12, H 11, H 7, H 10, H 15, H 11, H 7, H 10, L 5 3 1, H 11, H 7, C 4 4, R 1 9 1, H 11, H 7], R 1 6 0, L 9 5 1, R 4 5 1, N 6 [R 0 7 0, C 1 6, C 9 5, H 7, R 0 7 0, R 1 6 0, R 4 5 1, H 7, C 4 4, H 9, L 9 5 1, H 7, R 0 7 0, R 1 6 0, R 2 5 1, H 7], L 7 3 1, L 5 7 1, L 6 4 1, N 6 [C 8 4, H 12, H 11, H 7, H 10, H 12, H 8, H 9, H 10, L 5 3 1, H 11, H 7, C 3 4, H 9, C 5 2, H 9], R 1 6 0, C 4 2, R 2 5 1, N 6 [R 1 7 0, L 7 6 1, H 8, H 9, R 0 7 0, R 1 6 0, R 4 5 1, H 7, C 3 4, L 7 6 1, C 5 2, H 9, R 0 7 0, R 1 6 0, R 2 5 1, H 7]]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_10 = true := by decide

private def c_11 : BB4Cert := N 5 [N 8 [R 1 9 1, C 7 5, C 7 9, C 1 10, R 0 9 0, R 7 8 0, R 4 7 2, H 9, C 3 6, L 7 5 2, L 7 9 2, C 5 4, R 0 9 0, R 1 8 1, R 2 7 2, H 9], N 7 [H 10, L 8 5 2, L 10 5 1, L 7 1 1, H 10, C 6 2, H 8, L 8 5 1, L 9 5 1, H 9, L 10 5 1, L 7 1 1, H 10, L 8 5 1, H 8, L 5 3 1], N 6 [L 0 7 3, L 10 4 1, L 7 4 1, H 7, L 7 4 2, L 16 4 1, L 7 4 1, H 7, L 7 4 2, H 10, L 7 4 1, H 7, C 4 4, R 1 8 1, L 9 4 1, H 7], N 7 [L 0 8 3, L 6 6 1, L 6 5 1, L 7 1 1, H 10, H 15, L 6 5 1, C 11 1, L 6 4 1, H 9, L 6 5 1, L 7 1 1, H 10, L 1 7 2, L 6 5 1, R 14 1 0], R 1 6 0, N 7 [H 10, L 8 7 1, H 8, H 10, R 1 8 0, C 6 2, H 8, R 1 8 0, L 9 5 1, H 11, H 8, L 10 1 1, R 1 8 0, C 4 4, H 8, R 1 8 0], N 6 [R 0 7 0, C 1 6, C 9 5, H 7, R 0 7 0, R 1 6 0, R 4 5 1, H 7, C 4 4, H 15, L 9 5 1, H 7, R 0 7 0, R 1 6 0, R 2 5 1, H 7], N 7 [R 0 8 0, R 1 7 0, C 4 6, C 11 1, R 0 8 0, R 1 7 0, R 4 6 1, R 7 1 0, R 4 5 1, H 9, R 5 7 0, L 14 1 1, R 0 8 0, R 1 7 0, R 2 6 1, R 7 1 0], L 7 3 1, N 7 [H 10, H 14, H 13, L 7 1 1, H 12, C 6 2, H 8, H 10, H 12, H 9, H 13, L 7 1 1, L 3 5 2, H 11, H 8, L 5 3 1], N 6 [R 8 13 0, L 10 4 1, L 7 4 1, H 7, L 8 4 1, H 8, L 9 4 1, L 7 4 1, L 7 4 2, H 10, L 7 4 1, H 7, C 3 4, L 7 4 1, R 2 7 2, C 5 2], N 7 [H 10, L 6 6 1, L 6 5 1, L 7 1 1, C 6 4, C 7 2, H 8, C 6 2, L 6 4 1, H 9, L 6 5 1, L 7 1 1, L 3 5 2, L 6 3 1, H 8, L 5 3 1], R 1 6 0, C 4 2, N 6 [R 1 7 0, H 11, C 7 6, C 2 6, R 0 7 0, R 1 6 0, R 4 5 1, H 7, C 3 4, H 11, L 7 6 1, C 5 2, R 0 7 0, R 1 6 0, R 2 5 1, H 7], N 7 [R 1 8 0, C 4 4, H 8, C 6 2, R 0 8 0, R 1 7 0, R 4 6 1, R 7 1 0, R 3 5 0, R 5 5 0, H 8, R 5 3 0, R 0 8 0, R 1 7 0, R 2 6 1, R 7 1 0]]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := R 0 5 0
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 1 0), some (tr4 1 0 0), none, none, none⟩ 2 false c_12 = true := by decide

private def c_13 : BB4Cert := R 1 4 0
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 1 1), some (tr4 1 0 0), none, none, none⟩ 2 false c_13 = true := by decide

private def c_14 : BB4Cert := R 2 3 1
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 1 2), some (tr4 1 0 0), none, none, none⟩ 2 false c_14 = true := by decide

private def c_15 : BB4Cert := N 5 [R 1 6 0, C 4 2, N 6 [R 1 7 0, C 7 9, C 7 6, H 7, R 0 7 0, R 1 6 0, R 4 5 0, C 2 6, C 3 4, H 8, H 12, H 7, R 0 7 0, R 1 6 0, R 2 5 1, C 5 2], N 6 [R 1 7 0, C 7 9, H 7, C 9 1, R 0 7 0, R 1 6 0, R 4 5 0, C 13 1, C 3 4, C 6 2, H 7, L 9 1 1, R 0 7 0, R 1 6 0, R 2 5 1, C 5 2], R 0 6 0, R 1 5 0, R 4 4 0, R 5 1 0, R 3 3 0, N 7 [R 1 8 0, C 4 4, H 8, H 13, R 0 8 0, R 1 7 0, R 4 6 0, H 10, R 3 5 0, C 6 2, H 8, H 13, R 0 8 0, R 1 7 0, R 2 6 1, R 5 3 1], N 6 [R 1 10 0, H 17, L 7 6 1, H 7, R 1 7 0, R 4 3 0, R 4 6 0, H 7, H 9, H 8, H 12, H 7, R 1 7 0, R 4 3 0, R 2 6 1, H 7], N 6 [H 9, L 6 11 1, H 7, L 9 1 1, R 1 7 0, R 4 3 0, H 7, L 26 1 1, R 3 7 0, C 6 2, H 7, L 9 1 1, R 1 7 0, R 4 3 0, H 7, R 5 3 1], R 0 6 0, R 1 5 0, R 2 4 1, R 5 1 0]
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 1 3), some (tr4 1 0 0), none, none, none⟩ 3 false c_15 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 1), some (tr4 1 1 2), none, some (tr4 1 0 0), none, none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_11_8_13
