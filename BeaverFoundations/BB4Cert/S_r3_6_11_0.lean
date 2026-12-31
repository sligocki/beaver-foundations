import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_6_11_0

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := C 4 2
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 0 0 0), some (tr4 0 0 0), none, none⟩ 2 false c_0 = true := by decide

private def c_1 : BB4Cert := N 6 [C 0 7, C 6 4, C 0 12, N 7 [C 0 8, H 11, H 12, C 7 1, C 0 8, H 11, H 12, C 7 1, H 10, H 11, H 12, L 7 1 1, H 15, C 1 7, C 5 3, R 7 1 0], C 0 7, R 6 3 0, C 1 11, N 7 [C 0 8, C 1 11, C 5 8, C 7 1, C 0 8, R 6 4 0, R 6 5 0, C 7 1, R 6 3 0, H 11, L 5 8 1, L 7 1 1, R 0 8 0, C 1 7, C 5 3, R 7 1 0], C 2 7, L 6 4 1, L 0 12 2, N 7 [L 0 8 2, H 11, H 12, L 7 1 1, C 4 4, C 6 2, C 0 9, H 8, H 10, H 11, H 12, L 7 1 1, H 11, H 9, C 3 5, H 8], R 0 7 0, C 1 6, C 5 2, N 7 [C 4 4, C 6 2, C 0 9, H 8, R 0 8 0, R 6 4 0, C 1 8, R 7 1 0, C 2 6, H 9, L 0 9 2, H 8, R 0 8 0, R 1 7 1, R 5 3 1, R 7 1 0]]
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 0 0 1), some (tr4 0 0 0), none, none⟩ 2 false c_1 = true := by decide

private def c_2 : BB4Cert := C 0 7
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 0 0 2), some (tr4 0 0 0), none, none⟩ 2 false c_2 = true := by decide

private def c_3 : BB4Cert := N 6 [C 0 7, N 9 [C 4 6, C 7 4, C 0 11, C 6 4, C 1 16, R 7 3 1, H 11, H 10, C 2 8, L 7 4 1, L 0 11 2, L 6 4 1, C 9 8, C 1 16, C 5 8, H 10], N 8 [C 0 9, H 11, C 7 2, C 8 1, C 0 9, H 11, C 7 2, C 8 1, H 10, H 11, L 7 2 1, L 8 1 1, C 0 17, C 1 8, C 5 4, R 8 1 0], N 7 [C 0 8, H 10, C 7 2, C 7 1, C 0 8, H 10, C 7 2, C 7 1, H 9, H 10, L 7 2 1, L 7 1 1, C 6 9, C 1 7, C 5 3, R 7 1 0], C 0 7, N 9 [C 4 6, C 7 4, C 0 11, C 6 4, R 0 10 0, R 7 3 1, H 11, H 10, C 2 8, L 7 4 1, L 0 11 2, H 12, R 0 10 0, R 1 9 1, R 5 5 1, H 10], N 8 [C 0 9, H 11, C 7 2, C 8 1, C 0 9, H 11, C 7 2, C 8 1, H 10, H 11, L 7 2 1, L 8 1 1, R 0 9 0, C 1 8, C 5 4, R 8 1 0], N 7 [C 0 8, H 10, C 7 2, C 7 1, C 0 8, H 10, C 7 2, C 7 1, H 9, H 10, L 7 2 1, L 7 1 1, R 0 8 0, C 1 7, C 5 3, R 7 1 0], N 8 [C 4 5, C 7 4, C 0 10, C 6 3, R 0 9 1, R 7 3 0, H 10, H 9, C 2 7, L 7 4 2, L 0 10 2, L 6 3 1, C 2 19, C 2 13, C 2 9, H 9], N 9 [L 4 6 2, L 7 4 1, L 0 11 2, L 6 4 1, L 1 12 1, R 10 3 0, C 0 20, L 1 10 1, L 2 8 2, L 7 4 1, L 0 11 2, L 6 4 1, C 9 4, C 9 8, C 3 12, C 9 2], N 8 [L 0 9 2, H 11, L 7 2 1, L 8 1 1, H 10, H 11, C 7 2, C 6 4, H 10, H 11, L 7 2 1, L 8 1 1, H 10, L 1 8 1, L 5 4 1, L 3 8 1], N 7 [L 0 8 2, H 10, L 7 2 1, L 7 1 1, C 4 4, H 8, C 0 9, C 6 2, H 9, H 10, L 7 2 1, L 7 1 1, C 8 7, H 8, C 3 5, L 6 3 1], R 0 7 0, C 1 6, C 5 2, N 7 [C 4 4, H 8, C 0 9, C 6 2, R 0 8 0, H 10, C 7 2, R 7 1 0, C 2 6, H 8, L 0 9 2, R 6 3 0, R 0 8 0, R 1 7 1, R 5 3 1, R 7 1 0]]
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 0 0 3), some (tr4 0 0 0), none, none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 6 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 0 1 0), some (tr4 0 0 0), none, none⟩ 2 false c_4 = true := by decide

private def c_5 : BB4Cert := N 8 [R 4 5 0, C 9 4, C 3 6, N 9 [C 4 6, H 11, C 0 11, H 11, R 0 10 0, C 6 4, R 5 5 0, H 10, C 2 8, H 11, H 18, H 11, R 0 10 0, R 1 9 1, R 5 5 0, H 10], R 0 9 0, R 6 3 1, R 5 4 0, N 9 [R 0 10 0, R 1 9 1, R 5 5 0, H 11, R 0 10 0, R 6 4 1, R 5 5 0, R 9 1 0, R 7 3 0, H 20, R 8 3 0, H 11, R 0 10 0, R 1 9 1, R 5 5 0, R 9 1 0], R 2 7 0, L 9 4 1, C 11 2, N 9 [H 13, H 11, L 0 11 3, H 11, R 4 6 0, H 11, R 0 11 0, H 11, H 15, H 11, H 18, H 11, R 4 6 0, C 8 2, R 3 7 1, H 11], R 0 9 0, R 1 8 1, R 5 4 0, N 9 [R 4 6 0, C 8 2, R 3 7 1, H 10, R 0 10 0, R 6 4 1, R 5 5 0, R 9 1 0, R 2 8 0, H 11, R 10 9 1, H 10, R 0 10 0, R 1 9 1, R 5 5 0, R 9 1 0]]
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 0 1 1), some (tr4 0 0 0), none, none⟩ 2 false c_5 = true := by decide

private def c_6 : BB4Cert := R 5 1 0
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 0 1 2), some (tr4 0 0 0), none, none⟩ 2 false c_6 = true := by decide

private def c_7 : BB4Cert := N 6 [R 0 7 0, C 1 6, C 5 2, N 8 [C 0 9, H 11, C 10 1, C 9 1, C 0 9, H 11, C 10 1, C 9 1, H 10, H 11, C 8 2, L 9 1 1, R 0 9 0, C 1 8, C 5 4, C 7 2], R 0 7 0, N 9 [R 4 6 0, C 1 10, R 0 11 0, H 10, R 0 10 0, R 7 3 1, R 5 5 0, R 6 4 0, R 2 8 0, H 16, H 17, H 10, R 0 10 0, R 1 9 1, R 5 5 0, R 6 4 0], R 5 2 0, R 6 1 0, N 8 [R 4 5 0, C 9 4, C 3 6, H 9, R 0 9 0, R 7 3 0, R 5 4 0, R 6 3 1, R 2 7 0, L 9 4 1, H 12, H 9, R 0 9 0, R 1 8 1, R 5 4 0, R 2 8 0], N 12 [R 0 13 0, C 1 12, C 5 8, H 14, R 0 13 0, H 15, H 17, H 16, H 14, C 7 6, C 11 2, H 14, R 0 13 0, R 1 12 1, R 5 8 1, H 14], N 8 [R 0 9 0, C 1 8, C 5 4, C 7 9, R 0 9 0, H 11, R 5 4 0, R 6 3 1, H 10, C 7 6, C 7 2, L 7 9 2, R 0 9 0, R 1 8 1, R 5 4 0, R 7 9 0], N 8 [R 13 19 0, H 11, L 10 1 1, L 9 1 1, C 2 7, H 9, R 8 22 0, L 11 1 1, H 10, H 11, C 8 2, L 9 1 1, R 2 7 0, H 9, R 5 8 1, R 9 3 0], R 0 7 0, R 1 6 1, R 5 2 0, R 6 1 0]
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 0 1 3), some (tr4 0 0 0), none, none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := C 2 4
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 1 0 0), some (tr4 0 0 0), none, none⟩ 2 false c_8 = true := by decide

private def c_9 : BB4Cert := N 6 [L 0 7 2, L 6 4 1, L 0 12 2, N 7 [L 0 8 2, H 11, H 12, L 7 1 1, H 10, H 11, H 12, H 9, H 10, H 11, H 12, L 7 1 1, H 10, L 1 7 1, L 5 3 1, H 9], C 4 3, R 7 3 0, C 0 8, N 7 [C 0 8, H 11, C 5 8, H 8, C 0 8, H 11, R 6 5 0, H 8, H 10, L 1 11 1, L 5 8 1, H 8, R 0 8 0, C 1 7, C 5 3, H 8], L 2 7 2, L 6 4 1, L 0 12 2, N 7 [L 0 8 2, H 11, H 12, L 7 1 1, C 2 6, C 6 2, L 0 9 2, H 8, H 10, H 11, H 12, L 7 1 1, H 13, H 9, L 3 5 1, H 8], R 4 3 0, R 1 7 1, C 3 4, N 7 [C 4 4, H 9, C 0 9, H 9, R 0 8 0, H 11, R 0 17 0, H 8, C 2 6, C 6 2, L 0 9 2, H 9, R 0 8 0, R 1 7 1, R 5 3 1, H 8]]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 1 0 1), some (tr4 0 0 0), none, none⟩ 2 false c_9 = true := by decide

private def c_10 : BB4Cert := L 0 7 2
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 1 0 2), some (tr4 0 0 0), none, none⟩ 2 false c_10 = true := by decide

private def c_11 : BB4Cert := N 6 [L 0 7 2, N 9 [L 4 6 2, L 7 4 1, L 0 11 2, L 6 4 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, R 13 3 0, H 11, H 10, L 2 8 2, L 7 4 1, L 0 11 2, L 6 4 1, R 9 10 0, L 1 16 1, L 5 8 1, H 10], N 8 [L 0 9 2, H 11, L 7 2 1, L 8 1 1, L 4 5 2, H 9, L 0 10 2, L 6 3 1, H 10, H 11, L 7 2 1, L 8 1 1, L 0 13 2, H 9, L 3 6 1, L 0 11 2], N 7 [L 0 8 2, H 10, L 7 2 1, L 7 1 1, H 9, H 10, L 0 11 2, C 10 1, H 9, H 10, L 7 2 1, L 7 1 1, H 9, L 1 7 1, L 5 3 1, R 12 1 0], C 4 3, N 7 [C 0 8, C 7 4, H 9, H 8, C 0 8, R 7 3 0, H 9, H 8, C 2 8, L 7 4 1, H 9, H 8, R 0 8 0, C 1 7, C 5 3, H 8], C 0 8, N 8 [C 0 9, H 11, L 8 2 1, C 8 1, C 0 9, H 11, C 0 12, C 8 1, H 10, H 11, L 8 2 1, L 8 1 1, R 0 9 0, C 1 8, C 5 4, R 8 1 0], N 8 [L 4 5 2, L 7 4 2, L 0 10 2, L 6 3 1, R 4 5 1, R 9 3 0, L 2 15 2, H 12, L 2 7 2, L 7 4 2, L 0 10 2, L 6 3 1, L 9 17 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 1, 1), (3, 0, 1), (3, 1, 1)]⟩, L 2 11 2, L 2 13 2], N 9 [L 4 6 2, L 7 4 1, L 0 11 2, L 6 4 1, L 1 14 1, R 11 3 0, L 0 20 2, L 1 10 1, L 2 8 2, L 7 4 1, L 0 11 2, L 6 4 1, C 9 6, R 9 9 0, L 3 12 1, C 9 2], N 8 [L 0 9 2, H 11, L 7 2 1, L 8 1 1, L 2 7 2, H 9, L 0 10 2, L 6 3 1, H 10, H 11, L 7 2 1, L 8 1 1, L 0 15 2, H 9, L 3 6 1, L 0 11 2], N 7 [L 0 8 2, H 10, L 7 2 1, L 7 1 1, C 2 6, H 8, L 0 9 2, C 6 2, H 9, H 10, L 7 2 1, L 7 1 1, L 6 7 2, H 8, L 3 5 1, L 6 3 1], R 4 3 0, N 7 [C 4 4, C 7 4, C 0 9, C 1 8, R 0 8 0, R 7 3 0, H 9, H 8, C 2 6, L 7 4 1, L 0 9 2, C 6 2, R 0 8 0, R 1 7 1, R 5 3 1, H 8], C 3 4, N 8 [R 4 5 0, H 9, C 3 6, C 7 2, R 0 9 0, H 11, R 0 12 0, R 8 1 0, R 2 7 0, H 9, R 6 7 0, R 6 3 0, R 0 9 0, R 1 8 1, R 5 4 1, R 8 1 0]]
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 1 0 3), some (tr4 0 0 0), none, none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := R 0 6 0
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 1 1 0), some (tr4 0 0 0), none, none⟩ 2 false c_12 = true := by decide

private def c_13 : BB4Cert := R 1 5 1
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 1 1 1), some (tr4 0 0 0), none, none⟩ 2 false c_13 = true := by decide

private def c_14 : BB4Cert := R 5 1 0
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 1 1 2), some (tr4 0 0 0), none, none⟩ 2 false c_14 = true := by decide

private def c_15 : BB4Cert := N 6 [R 4 3 0, N 7 [C 4 4, C 7 4, C 0 9, H 8, R 0 8 0, R 7 3 0, R 5 3 0, C 1 8, C 2 6, L 7 4 1, H 15, H 8, R 0 8 0, R 1 7 1, R 5 3 0, C 6 2], C 3 4, N 7 [C 4 4, H 8, C 0 9, C 9 1, R 0 8 0, H 10, R 5 3 0, C 11 1, C 2 6, H 8, C 12 4, L 9 1 1, R 0 8 0, R 1 7 1, R 5 3 0, C 6 2], R 0 7 0, N 9 [R 4 6 0, C 11 4, R 3 7 1, H 10, R 0 10 0, R 7 3 1, R 5 5 0, R 6 4 0, R 2 8 0, L 11 4 1, H 13, H 10, R 0 10 0, R 1 9 1, R 5 5 0, R 6 4 0], R 5 2 0, R 6 1 0, R 2 5 0, N 7 [H 10, L 7 4 1, L 0 9 3, H 8, R 4 4 0, R 8 3 0, R 0 9 0, H 8, H 12, L 7 4 1, H 15, H 8, R 4 4 0, R 1 8 1, R 3 5 1, H 8], N 10 [R 4 7 0, H 11, C 3 8, C 11 4, R 0 11 0, H 13, R 7 10 1, R 9 3 0, R 2 9 0, H 11, C 7 4, L 11 4 1, R 0 11 0, R 1 10 1, R 5 6 1, R 6 5 2], N 7 [R 4 7 0, H 8, L 0 9 3, L 9 1 1, R 4 4 0, H 8, R 0 9 0, L 16 1 1, R 2 11 0, H 8, C 12 4, L 9 1 1, R 4 4 0, H 8, R 3 5 1, R 6 3 1], R 0 7 0, R 1 6 1, R 5 2 0, R 6 1 0]
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, some (tr4 1 1 3), some (tr4 0 0 0), none, none⟩ 3 false c_15 = true := by decide

def cert : BB4Cert := N 5 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), some (tr4 1 1 2), some (tr4 1 0 0), none, none, some (tr4 0 0 0), none, none⟩ 2 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (0 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_6_11_0
