import BeaverFoundations.BB2x3Cert

/-!
# Proof of `𝗜𝚺₀ ⊢ BBStatement 2 3 38`

This file proves that bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(2, 3) = 38`
(and hence `DeterminesBB 𝗜𝚺₀ 2 3`):
- **Lower bound:** The 2-state, 3-symbol champion `1RB2LB1RH_2LA2RB1LB` halts in 38 steps,
  witnessed by concrete β-encodings `(mc, md)` and `(wc, wd)` (from `scripts/gen_lower_bound.py bb2x3`).
- **Upper bound:** Verified automatically in `𝗜𝚺₀` by `verifyTNF3_sound` on the 6,019-node
  Tree Normal Form certificate `BB2x3Cert.bb2x3Cert` (with mirror symmetry, state-permutation
  symmetry, last-undefined-transition pruning, Loops, base-3 `NGramCPS`, and base-3 CTL).
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The `BB(2, 3) = 38` champion `1RB2LB1RH_2LA2RB1LB`. -/
private def bb2x3Champion : PartialTM 2 3
  | ⟨0, _⟩, ⟨0, _⟩ => some ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ -- A0 -> 1RB
  | ⟨0, _⟩, ⟨1, _⟩ => some ⟨⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩ -- A1 -> 2LB
  | ⟨0, _⟩, ⟨2, _⟩ => some ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩⟩ -- A2 -> 1RH
  | ⟨1, _⟩, ⟨0, _⟩ => some ⟨⟨2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩ -- B0 -> 2LA
  | ⟨1, _⟩, ⟨1, _⟩ => some ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ -- B1 -> 2RB
  | ⟨1, _⟩, ⟨2, _⟩ => some ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩⟩ -- B2 -> 1LB

private def bb2x3MC : ℕ := 27975282
private def bb2x3MD : ℕ := 12
private def bb2x3WC : ℕ :=
  9580885739897021709907028392998188105810394609934020692330009549210749063543629082496085613033224494093467387490964040208736372023636891073032081096486682230764475471043719754276507357951713647417645257999470338327526483519564380761340013613525450855958664033196090111603740298769173835053718769340554331709782662165176857730252110669808371304389121973354989958419202708143790836399574992004863502415323490871937348027117628298656262843804506945091266608698310164337682528094392039474852198773991252245153840204273222652037251106432165333721843927784945081930657961737555403428470
private def bb2x3WD : ℕ := 50066385489120

private lemma bb2x3_lower_check :
    checkLowerBound 2 3 38 bb2x3MC bb2x3MD bb2x3WC bb2x3WD bb2x3Champion = true := by
  decide

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma models_BB2x3 : V↓[ℒₒᵣ] ⊧ BBStatement 2 3 38 := by
  simp only [BBStatement]
  simp
  constructor
  · exact ⟨(bb2x3MC : V), (bb2x3MD : V), lowerBound_sound (by omega) bb2x3Champion bb2x3_lower_check⟩
  · exact verifyTNF3_sound 2 38 (by omega) BB2x3Cert.bb2x3Cert BB2x3Cert.bb2x3Cert_ok

end Model

/-- Bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(2, 3) = 38`. -/
theorem ISigma0_proves_BB2x3 : 𝗜𝚺₀ ⊢ BBStatement 2 3 38 :=
  Arithmetic.complete.{0} 𝗜𝚺₀ _ fun M _ _ ↦ models_BB2x3 (V := M)

/-- Bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) determines `BB(2, 3)`. -/
theorem ISigma0_determines_BB2x3 : DeterminesBB 𝗜𝚺₀ 2 3 :=
  ⟨38, ISigma0_proves_BB2x3⟩

end BeaverFoundations
