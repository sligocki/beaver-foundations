import BeaverFoundations.BB4Verifier

namespace BeaverFoundations.BB4Cert.S_r3_5_11_6

private abbrev H := BB4Cert.haltLeaf
private abbrev C (t0 p : ℕ) : BB4Cert := .loop (.cycler t0 p)
private abbrev R (t0 p w0 : ℕ) : BB4Cert := .loop (.transR t0 p w0)
private abbrev L (t0 p w0 : ℕ) : BB4Cert := .loop (.transL t0 p w0)
private abbrev G := BB4Cert.ngram
private abbrev F := BB4Cert.far
private abbrev N := BB4Cert.branch

private def c_0 : BB4Cert := R 0 5 0
private theorem ok_0 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 0 0 0), some (tr4 0 1 2), none⟩ 3 false c_0 = true := by decide

private def c_1 : BB4Cert := C 1 4
private theorem ok_1 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 0 0 1), some (tr4 0 1 2), none⟩ 3 false c_1 = true := by decide

private def c_2 : BB4Cert := N 6 [C 4 5, L 8 3 1, L 7 3 1, L 8 3 1, N 7 [C 0 8, C 9 3, C 8 3, C 9 3, C 0 8, C 9 3, C 8 3, C 9 3, H 9, C 9 3, L 8 3 1, C 8 3, R 0 8 0, C 1 7, C 5 3, C 2 7], N 7 [C 0 8, C 9 3, C 8 3, C 9 3, C 0 8, C 9 3, C 8 3, C 9 3, H 10, C 9 3, L 8 3 1, C 8 3, R 0 8 0, C 1 7, C 5 3, C 2 7], C 7 3, C 9 3, N 8 [H 9, L 11 3 1, L 9 3 1, L 6 3 1, H 9, C 2 15, C 4 5, H 21, H 9, L 11 3 1, L 9 3 1, L 6 3 1, H 9, H 16, C 11 3, H 10], L 8 3 1, L 7 3 1, L 7 3 2, N 7 [C 0 9, H 8, C 8 3, R 0 9 0, R 0 8 0, C 2 10, C 2 6, C 2 10, H 10, H 8, L 8 3 1, C 6 2, R 0 8 0, R 1 7 1, R 5 3 1, R 2 7 2], N 7 [H 8, C 10 3, C 8 3, C 1 8, R 0 8 0, C 2 10, C 2 6, C 2 10, H 8, L 10 3 1, L 8 3 1, C 6 2, R 0 8 0, R 1 7 1, R 5 3 1, R 2 7 2], C 8 3, R 2 7 2]
private theorem ok_2 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 0 0 2), some (tr4 0 1 2), none⟩ 3 false c_2 = true := by decide

private def c_3 : BB4Cert := C 2 4
private theorem ok_3 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 0 0 3), some (tr4 0 1 2), none⟩ 3 false c_3 = true := by decide

private def c_4 : BB4Cert := R 0 5 0
private theorem ok_4 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 0 1 0), some (tr4 0 1 2), none⟩ 3 false c_4 = true := by decide

private def c_5 : BB4Cert := R 1 4 0
private theorem ok_5 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 0 1 1), some (tr4 0 1 2), none⟩ 3 false c_5 = true := by decide

private def c_6 : BB4Cert := R 2 3 1
private theorem ok_6 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 0 1 2), some (tr4 0 1 2), none⟩ 3 false c_6 = true := by decide

private def c_7 : BB4Cert := R 2 4 1
private theorem ok_7 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 0 1 3), some (tr4 0 1 2), none⟩ 3 false c_7 = true := by decide

private def c_8 : BB4Cert := N 6 [N 7 [C 0 9, C 0 9, C 8 6, H 8, R 0 8 0, R 1 7 0, C 2 6, R 2 7 1, L 8 3 1, C 4 7, L 8 6 1, H 8, R 0 8 0, R 1 7 0, H 9, R 2 7 1], C 7 7, N 8 [C 4 7, L 12 3 1, L 11 3 1, L 12 3 1, C 0 10, C 12 3, C 9 3, H 9, L 9 3 2, L 10 3 1, L 11 3 1, L 10 3 1, R 0 10 0, C 9 3, C 7 2, H 9], N 7 [H 8, C 10 7, C 8 6, C 8 7, R 0 8 0, R 1 7 0, C 2 6, R 2 7 1, H 8, L 12 5 1, L 8 6 1, L 8 5 1, R 0 8 0, R 1 7 0, H 11, R 2 7 1], R 0 7 0, R 1 6 0, R 2 5 1, R 2 6 1, N 7 [L 0 9 3, L 9 7 2, L 8 6 1, H 8, R 0 9 0, C 5 4, C 4 4, H 8, L 8 3 1, L 9 5 2, L 8 6 1, H 8, R 0 9 0, C 6 2, C 7 2, H 8], L 7 5 1, N 8 [L 4 7 1, L 12 3 1, L 11 3 1, L 12 3 1, C 0 11, L 12 3 1, L 9 3 1, H 9, L 9 3 2, L 10 3 1, L 11 3 1, L 10 3 1, R 0 11 0, L 9 3 1, C 7 2, H 9], N 7 [H 8, L 9 7 2, L 8 6 1, L 8 7 1, H 8, C 3 6, C 4 4, R 2 8 1, H 8, L 10 5 1, L 8 6 1, L 8 5 1, H 8, C 6 2, H 9, R 2 8 1], R 0 7 0, R 1 6 0, N 8 [H 9, H 22, H 10, L 9 9 1, H 9, R 6 3 0, R 4 5 1, R 2 9 1, H 9, H 11, H 10, H 16, H 9, R 6 3 0, H 10, R 2 9 1], R 2 6 1]
private theorem ok_8 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 0), some (tr4 0 1 2), none⟩ 3 false c_8 = true := by decide

private def c_9 : BB4Cert := C 4 2
private theorem ok_9 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 1), some (tr4 0 1 2), none⟩ 3 false c_9 = true := by decide

private def c_10 : BB4Cert := N 6 [L 4 5 1, L 8 3 1, L 7 3 1, L 8 3 1, N 7 [C 4 6, L 9 3 1, L 8 3 1, L 9 3 1, C 0 9, H 8, L 8 3 1, C 0 9, H 9, L 9 3 1, L 8 3 1, L 8 3 2, R 0 9 0, H 8, L 9 3 1, R 0 9 0], N 7 [C 4 6, L 9 3 1, L 8 3 1, L 9 3 1, H 8, L 10 3 1, L 8 3 1, L 10 3 1, H 10, L 9 3 1, L 8 3 1, L 8 3 2, H 8, R 1 8 1, L 9 3 1, R 2 20 2], L 7 3 1, L 10 3 1, N 8 [H 9, L 11 3 1, L 9 3 1, L 6 3 1, H 9, F ⟨[(0, 1), (2, 3), (4, 3), (3, 3), (4, 3)], [(0, 1), (2, 3), (4, 4), (5, 6), (4, 4), (0, 1), (5, 6)], [(0, 0, 0), (0, 0, 5), (1, 1, 0), (1, 1, 3), (1, 1, 5), (1, 1, 6), (1, 2, 1), (1, 2, 3), (1, 2, 6), (1, 4, 0), (1, 4, 1), (1, 4, 3), (1, 4, 5), (1, 4, 6), (2, 1, 2), (2, 1, 5), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 2, 5), (2, 2, 6), (2, 4, 0), (2, 4, 1), (2, 4, 2), (2, 4, 3), (2, 4, 5), (2, 4, 6), (3, 0, 6), (3, 1, 2), (3, 1, 5), (3, 2, 2), (3, 2, 5), (3, 4, 2), (3, 4, 5)]⟩, L 4 5 1, H 24, H 9, L 11 3 1, L 9 3 1, L 6 3 1, H 9, H 17, L 11 3 1, H 10], L 8 3 1, L 7 3 1, L 7 3 2, N 7 [L 0 9 3, H 8, L 8 3 1, H 10, R 0 9 0, H 8, C 4 4, R 0 9 0, H 10, H 8, L 8 3 1, C 6 2, R 0 9 0, H 8, L 10 3 1, R 0 9 0], N 7 [H 8, L 10 3 1, L 8 3 1, C 4 6, H 8, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, C 4 4, R 1 8 1, H 8, L 10 3 1, L 8 3 1, C 6 2, H 8, R 1 8 1, L 10 3 1, R 1 8 1], L 8 3 1, R 2 8 2]
private theorem ok_10 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 2), some (tr4 0 1 2), none⟩ 3 false c_10 = true := by decide

private def c_11 : BB4Cert := C 3 2
private theorem ok_11 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 0 3), some (tr4 0 1 2), none⟩ 3 false c_11 = true := by decide

private def c_12 : BB4Cert := R 0 5 0
private theorem ok_12 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 1 0), some (tr4 0 1 2), none⟩ 3 false c_12 = true := by decide

private def c_13 : BB4Cert := R 1 4 0
private theorem ok_13 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 1 1), some (tr4 0 1 2), none⟩ 3 false c_13 = true := by decide

private def c_14 : BB4Cert := N 6 [R 4 5 1, N 14 [R 7 9 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 15 13 2, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 0 17 0, R 4 12 1, R 8 7 1, R 3 12 0, H 17, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, L 26 7 3, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 0 17 0, R 4 12 1, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 3 12 0], L 7 5 1, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (1, 1, 0), (1, 1, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 0), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3)]⟩, N 7 [R 0 8 0, R 1 7 0, C 2 6, R 2 7 1, R 0 8 0, R 1 7 0, R 2 6 1, R 2 7 1, H 9, R 4 5 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 2, 1), (0, 2, 3), (1, 1, 0), (1, 1, 2), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, R 3 5 0, R 0 8 0, R 1 7 0, R 5 3 1, R 2 7 1], N 7 [R 0 8 0, R 1 7 0, C 2 6, R 2 7 1, R 0 8 0, R 1 7 0, R 2 6 1, R 2 7 1, H 10, R 4 5 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 3 5 0, R 0 8 0, R 1 7 0, R 5 3 1, R 2 7 1], R 4 3 0, R 2 7 1, N 8 [H 9, L 9 9 1, H 12, H 10, H 9, R 1 9 0, R 4 5 1, R 2 11 1, H 9, H 18, H 14, H 10, H 9, R 1 9 0, H 12, H 10], N 12 [R 7 7 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 13, R 1 14 0, R 8 5 0, R 6 7 1, H 15, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 17 7 0, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, H 13, R 1 14 0, R 8 5 0, C 11 2], R 13 5 0, G ⟨2, [0, 1, 2, 3], [0, 1, 2, 3], [(0, 0, 0), (1, 1, 0), (1, 1, 2), (2, 0, 1), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (3, 0, 2), (3, 0, 3), (3, 1, 2), (3, 1, 3), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]⟩, N 7 [R 0 9 0, H 8, C 4 4, R 0 9 0, R 0 8 0, R 1 7 0, R 2 6 1, R 2 7 1, H 10, H 8, R 4 5 0, C 6 2, R 0 8 0, R 1 7 0, R 5 3 1, R 2 7 1], N 7 [H 8, C 1 8, C 4 4, R 1 8 0, R 0 8 0, R 1 7 0, R 2 6 1, R 2 7 1, H 8, G ⟨1, [0, 1], [0, 1], [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (3, 0, 0), (3, 0, 1), (3, 1, 0), (3, 1, 1)]⟩, R 4 5 0, C 6 2, R 0 8 0, R 1 7 0, R 5 3 1, R 2 7 1], R 4 3 0, R 2 7 1]
private theorem ok_14 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 1 2), some (tr4 0 1 2), none⟩ 3 false c_14 = true := by decide

private def c_15 : BB4Cert := R 2 4 1
private theorem ok_15 : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), some (tr4 1 1 3), some (tr4 0 1 2), none⟩ 3 false c_15 = true := by decide

def cert : BB4Cert := N 4 [c_0, c_1, c_2, c_3, c_4, c_5, c_6, c_7, c_8, c_9, c_10, c_11, c_12, c_13, c_14, c_15]
theorem ok : verifyBB4Node ⟨some (tr4 1 1 1), none, some (tr4 0 1 2), none, some (tr4 1 0 3), none, some (tr4 0 1 2), none⟩ 3 false cert = true := by
  unfold cert
  exact verifyBB4Node_branch _ _ _ _ _ (2 : Fin 4) (1 : Fin 2) _ (by decide) (by decide) rfl (verifyBB4Children_cons ok_0 (verifyBB4Children_cons ok_1 (verifyBB4Children_cons ok_2 (verifyBB4Children_cons ok_3 (verifyBB4Children_cons ok_4 (verifyBB4Children_cons ok_5 (verifyBB4Children_cons ok_6 (verifyBB4Children_cons ok_7 (verifyBB4Children_cons ok_8 (verifyBB4Children_cons ok_9 (verifyBB4Children_cons ok_10 (verifyBB4Children_cons ok_11 (verifyBB4Children_cons ok_12 (verifyBB4Children_cons ok_13 (verifyBB4Children_cons ok_14 (verifyBB4Children_cons ok_15 (verifyBB4Children_nil)))))))))))))))))

end BeaverFoundations.BB4Cert.S_r3_5_11_6
