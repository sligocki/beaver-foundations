import BeaverFoundations.TNF

/-!
# Proof of `𝗜𝚺₀ ⊢ BBStatement 2 2 6`

This file proves that bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(2, 2) = 6`
(and hence `DeterminesBB 𝗜𝚺₀ 2 2`):
- **Lower bound:** The 2-state, 2-symbol champion `1RB1LB_1LA1RZ` halts in 6 steps,
  witnessed by concrete β-encodings `(mc, md)` and `(wc, wd)`.
- **Upper bound:** Verified automatically in `𝗜𝚺₀` by `decideTNF_sound` using Tree Normal
  Form with mirror symmetry, state-permutation symmetry, last-undefined-transition pruning,
  and Loops (Cycler + Right/Left Translated Cycler).
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The `BB(2, 2) = 6` champion `1RB1LB_1LA1RZ`. -/
private def bb2Champion : PartialTM 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => some ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ -- A0 -> 1RB
  | ⟨0, _⟩, ⟨1, _⟩ => some ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩ -- A1 -> 1LB
  | ⟨1, _⟩, ⟨0, _⟩ => some ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩ -- B0 -> 1LA
  | ⟨1, _⟩, ⟨1, _⟩ => some ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩⟩ -- B1 -> 1RZ

private lemma bb2_lower_check :
    checkLowerBound 2 2 6 287682 10 2473642729696361781048285255757 7686 bb2Champion = true := by
  decide

private lemma bb2_upper_check :
    decideTNF 2 2 6 20 6 (by omega) = true := by
  decide

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma models_BB2 : V↓[ℒₒᵣ] ⊧ BBStatement 2 2 6 := by
  simp only [BBStatement]
  simp
  constructor
  · exact ⟨(287682 : V), (10 : V), lowerBound_sound (by omega) bb2Champion bb2_lower_check⟩
  · exact decideTNF_sound 2 2 6 20 6 (by omega) (by omega) bb2_upper_check

end Model

/-- Bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(2, 2) = 6`. -/
theorem ISigma0_proves_BB2 : 𝗜𝚺₀ ⊢ BBStatement 2 2 6 :=
  Arithmetic.complete.{0} 𝗜𝚺₀ _ fun M _ _ ↦ models_BB2 (V := M)

/-- Bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) determines `BB(2, 2)`. -/
theorem ISigma0_determines_BB2 : DeterminesBB 𝗜𝚺₀ 2 2 :=
  ⟨6, ISigma0_proves_BB2⟩

end BeaverFoundations
