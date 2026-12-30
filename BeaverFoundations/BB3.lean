import BeaverFoundations.BB3Cert

/-!
# Proof of `𝗜𝚺₀ ⊢ BBStatement 3 2 21`

This file proves that bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(3, 2) = 21`
(and hence `DeterminesBB 𝗜𝚺₀ 3 2`):
- **Lower bound:** The 3-state, 2-symbol champion `1RB1RH_1LB0RC_1LC1LA` halts in 21 steps,
  witnessed by concrete β-encodings `(mc, md)` and `(wc, wd)`.
- **Upper bound:** Verified automatically in `𝗜𝚺₀` by `verifyTNF_sound` on the 5,417-node
  Tree Normal Form certificate `BB3Cert.bb3Cert` (with mirror symmetry, state-permutation
  symmetry, last-undefined-transition pruning, Loops, and Closed Tape Languages).
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The `BB(3, 2) = 21` champion `1RB1RH_1LB0RC_1LC1LA`. -/
private def bb3Champion : PartialTM 3 2
  | ⟨0, _⟩, ⟨0, _⟩ => some ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ -- A0 -> 1RB
  | ⟨0, _⟩, ⟨1, _⟩ => some ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩⟩ -- A1 -> 1RH
  | ⟨1, _⟩, ⟨0, _⟩ => some ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩ -- B0 -> 1LB
  | ⟨1, _⟩, ⟨1, _⟩ => some ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩⟩ -- B1 -> 0RC
  | ⟨2, _⟩, ⟨0, _⟩ => some ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩⟩ -- C0 -> 1LC
  | ⟨2, _⟩, ⟨1, _⟩ => some ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩ -- C1 -> 1LA

private def bb3MC : ℕ := 31766414284398
private def bb3MD : ℕ := 60
private def bb3WC : ℕ :=
  4932013114278264476327487458576366523543899137482193199600245183105607143930815314803774457565183650165088617367583
private def bb3WD : ℕ := 18480

private lemma bb3_lower_check :
    checkLowerBound 3 2 21 bb3MC bb3MD bb3WC bb3WD bb3Champion = true := by
  decide

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma models_BB3 : V↓[ℒₒᵣ] ⊧ BBStatement 3 2 21 := by
  simp only [BBStatement]
  simp
  constructor
  · exact ⟨(bb3MC : V), (bb3MD : V), lowerBound_sound (by omega) bb3Champion bb3_lower_check⟩
  · exact verifyTNF_sound 3 21 (by omega) BB3Cert.bb3Cert BB3Cert.bb3_upper_check

end Model

/-- Bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(3, 2) = 21`. -/
theorem ISigma0_proves_BB3 : 𝗜𝚺₀ ⊢ BBStatement 3 2 21 :=
  Arithmetic.complete.{0} 𝗜𝚺₀ _ fun M _ _ ↦ models_BB3 (V := M)

/-- Bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) determines `BB(3, 2)`. -/
theorem ISigma0_determines_BB3 : DeterminesBB 𝗜𝚺₀ 3 2 :=
  ⟨21, ISigma0_proves_BB3⟩

end BeaverFoundations
