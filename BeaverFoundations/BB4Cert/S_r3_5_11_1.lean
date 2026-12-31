import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_5_11_1

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := L 0 5 3
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 0), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := L 5 3 2
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 1), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := L 5 3 1
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 2), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := L 5 3 1
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 0 3), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 7 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 1 0), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := N 6 [C 0 7, L 7 3 2, L 7 3 1, L 7 3 1, C 0 7, L 7 3 2, L 7 3 1, L 7 3 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0)]⟩, C 5 2, L 7 3 1, L 7 3 1, R 0 7 0, C 1 6, N 8 [R 5 5 0, L 9 3 2, L 9 3 1, L 9 3 1, H 9, L 10 3 2, C 6 3, L 10 3 1, H 28, L 17 3 2, L 9 3 1, L 9 3 1, H 9, R 6 13 0, R 6 3 0, R 6 15 0], L 9 3 2]
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 1 1), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := L 5 3 1
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 1 2), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := L 5 3 1
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 0 1 3), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 7 [N 10 [L 6 9 2, L 1 10 2, H 12, L 3 8 1, R 0 17 2, R 109 30 0, L 1 12 2, L 1 14 2, L 0 15 3, C 9 2, H 12, L 3 8 1, L 6 13 3, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0)]⟩, H 12, L 0 17 3], L 8 3 2, L 8 3 1, L 8 3 1, C 0 13, C 4 4, N 8 [L 0 9 3, L 9 3 2, L 9 3 1, L 9 3 1, C 0 13, L 11 3 2, L 9 3 1, L 9 3 1, C 5 4, C 8 2, L 9 3 1, L 9 3 1, R 6 11 1, R 1 10 2, H 10, C 3 6], N 8 [L 0 9 3, L 9 3 2, L 9 3 1, L 9 3 1, C 0 13, H 10, L 9 3 1, L 9 3 1, C 5 4, H 10, L 9 3 1, L 9 3 1, R 6 11 1, H 10, H 11, C 3 6], L 5 3 2, N 9 [L 6 11 2, L 10 3 2, L 10 3 1, L 10 3 1, C 0 21, C 4 6, L 11 3 1, H 10, L 5 5 2, C 8 2, L 10 3 1, L 10 3 1, L 4 7 1, C 6 4, H 12, H 10], L 8 3 1, L 8 3 1, R 6 11 1, C 6 2, N 8 [H 11, L 4 5 1, L 10 3 1, H 9, R 0 13 1, R 51 18 1, L 2 7 1, L 1 9 2, C 7 2, L 4 5 1, L 10 3 1, H 9, R 6 11 1, R 1 10 2, H 10, C 6 4], N 8 [L 3 7 1, L 4 5 1, H 9, L 10 3 1, R 0 13 1, H 10, L 2 7 1, L 1 9 2, C 7 2, L 4 5 1, H 9, L 10 3 1, R 6 11 1, H 10, H 11, C 6 4]]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 0), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := N 6 [L 0 7 3, L 7 3 2, L 7 3 1, L 7 3 1, N 12 [C 0 13, L 13 3 2, L 13 3 1, L 13 3 1, C 0 13, L 13 3 2, L 13 3 1, L 13 3 1, C 7 6, C 0 15, L 13 3 1, L 13 3 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0)]⟩, C 1 12, H 14, C 0 17], L 9 3 2, L 7 3 1, L 7 3 1, L 4 5 1, C 5 2, L 7 3 1, L 7 3 1, N 13 [L 0 15 3, C 4 10, C 6 8, H 14, R 0 15 1, R 15 11 0, R 2 36 3, H 14, L 9 7 1, C 10 4, C 12 2, H 14, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0)]⟩, C 8 6, H 29, H 14], R 1 8 2, N 8 [H 15, L 9 3 2, L 9 3 1, L 9 3 1, H 9, R 12 5 0, R 10 3 0, L 11 3 1, H 19, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 9 3 1, L 9 3 1, H 9, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 10 3 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩], C 3 4]
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 1), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := L 5 3 1
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 2), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := L 5 3 1
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 0 3), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := R 0 7 0
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 1 0), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := N 6 [R 0 7 0, C 1 6, N 8 [C 5 5, L 9 3 2, L 9 3 1, L 9 3 1, H 9, C 1 9, L 10 3 1, L 10 3 1, H 20, L 11 3 1, L 9 3 1, L 9 3 1, H 9, R 1 9 1, L 11 3 1, R 1 11 1], C 1 8, R 0 7 0, R 1 20 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 1, 0)]⟩, N 17 [R 0 18 0, C 8 10, C 2 16, C 1 18, R 0 18 0, R 1 35 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0)]⟩, R 1 19 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0)]⟩, C 12 6, C 10 8, R 0 18 0, R 1 17 1, R 1 21 1, R 1 19 1], R 1 8 1, C 5 2, N 8 [L 5 5 2, L 9 3 2, L 9 3 1, L 9 3 1, H 9, R 1 10 1, L 10 3 1, L 11 3 1, H 21, L 11 3 1, L 9 3 1, L 9 3 1, H 9, R 1 10 1, L 11 3 1, R 1 12 1], C 3 4, R 0 7 0, R 1 6 1, N 8 [R 5 5 0, R 4 14 0, L 11 3 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 9, R 1 9 1, R 6 3 0, R 23 14 0, R 1 11 1, R 1 16 1, L 11 3 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 9, R 1 9 1, R 6 3 0, R 1 11 1], R 1 8 1]
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 1 1), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 6 [N 9 [H 20, L 1 9 2, L 5 5 1, L 3 7 1, H 10, H 51, F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (5, 3), (5, 3)], [(0, 1), (2, 3), (4, 5), (2, 3), (0, 1), (2, 3)], [(0, 0, 0), (0, 0, 4), (1, 0, 5), (1, 1, 0), (1, 1, 2), (1, 1, 4), (1, 2, 4), (1, 4, 4), (1, 5, 4), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 2, 5), (2, 4, 0), (2, 4, 1), (2, 4, 2), (2, 4, 3), (2, 4, 4), (2, 4, 5), (2, 5, 0), (2, 5, 1), (2, 5, 2), (2, 5, 3), (2, 5, 4), (2, 5, 5), (3, 0, 3), (3, 1, 2), (3, 2, 2), (3, 4, 2), (3, 5, 2)]⟩, R 0 11 1, H 13, C 8 2, L 5 5 1, L 3 7 1, H 10, H 13, H 13, H 11], L 7 3 2, L 7 3 1, L 7 3 1, N 7 [H 10, L 8 3 2, L 8 3 1, L 8 3 1, C 0 9, L 12 3 2, H 8, C 0 9, H 10, H 9, L 8 3 1, L 8 3 1, R 0 9 0, R 1 11 1, H 8, R 0 9 0], N 8 [H 9, C 9 3, L 10 3 1, L 10 3 2, R 0 9 0, R 20 3 0, C 2 7, C 1 9, H 9, C 7 2, L 10 3 1, C 9 3, R 0 9 0, R 1 8 1, R 9 3 1, R 10 3 0], N 7 [R 0 11 0, L 8 3 2, L 8 3 1, L 8 3 1, H 8, L 12 3 2, L 9 3 1, L 9 3 1, H 11, C 7 2, L 8 3 1, L 8 3 1, H 8, R 1 11 1, R 8 3 0, C 2 7], L 9 3 1, N 9 [H 10, H 13, L 12 3 1, H 11, H 10, H 25, H 19, H 15, H 10, C 8 2, L 12 3 1, H 11, H 10, H 13, H 13, H 11], N 8 [H 24, L 9 3 2, L 9 3 1, L 9 3 1, H 9, R 23 5 0, L 11 3 1, L 15 3 1, H 12, C 7 2, L 9 3 1, L 9 3 1, H 9, R 8 10 0, R 9 5 0, R 9 9 1], L 7 3 1, L 7 3 1, N 7 [L 0 9 3, C 4 4, H 8, R 0 15 0, R 0 9 0, H 23, H 8, R 0 9 0, H 11, H 9, H 8, C 6 2, R 0 9 0, R 1 11 1, H 8, R 0 9 0], N 8 [H 9, R 9 3 0, L 11 3 1, R 1 9 1, R 0 9 0, R 20 3 0, R 2 7 2, R 1 9 1, H 9, C 7 2, L 11 3 1, R 9 3 0, R 0 9 0, R 1 8 1, R 9 3 1, R 10 3 0], N 7 [H 8, C 4 4, L 9 3 1, C 5 4, H 8, R 11 12 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 1 12 1, H 8, C 7 2, L 9 3 1, C 6 2, H 8, R 1 11 1, R 8 3 0, R 9 5 1], R 7 5 0]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 1 2), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := C 3 2
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), some (tr4 1 1 3), some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false c_15 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), none, some (tr4 0 0 1), none⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (1 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_5_11_1
