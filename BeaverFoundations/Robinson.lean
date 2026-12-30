import BeaverFoundations.Statement
import Foundation.FirstOrder.Arithmetic.Q.Basic

/-!
# Robinson Arithmetic `𝗤` Does Not Determine `BB(n, m)`

This file proves that for every `n ≥ 1`, `m ≥ 1`, and `k : ℕ`, Robinson arithmetic `𝗤`
does not prove `BBStatement n m k` (and hence `¬ DeterminesBB 𝗤 n m`).

The proof uses `Foundation`'s built-in nonstandard model `Countermodel.OmegaAddOne`
(`ℕ ∪ {⊤}`) with the all-zero Turing machine `(mc, md) = (0, 0)` (every transition is
`0 = ⟪0, 0, 0⟫`: write `0`, move Left, stay in state `0`).

With trace `(wc, wd) = (⊤, ⊤)`, `remDef` allows `β(⊤, ⊤, i)` to evaluate to `0` at every
step `i < ⊤` (keeping the configuration at `⟪0, 0, 0⟫`) and to `⊤ = ⟪n, 0, ⊤⟫` at step
`⊤`, which is in the Halt state `n` at `t = ⊤ ≰ k`.
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Countermodel (OmegaAddOne)

private lemma omega_succ_mul_top (i : OmegaAddOne) : (i + 1) * (⊤ : OmegaAddOne) = ⊤ := by
  cases i with
  | none => rfl
  | some n => rfl

private lemma omega_le_iff (a b : OmegaAddOne) :
    Semiformula.Operator.val (L := ℒₒᵣ) (M := OmegaAddOne) ![a, b] op(≤) ↔ a < b ∨ a = b := by
  simp [Semiformula.Operator.val, Semiformula.Operator.LE.sentence_eq,
    Semiformula.Operator.Eq.sentence_eq, Semiformula.Operator.LT.sentence_eq,
    -OmegaAddOne.lt_def, or_comm]

private lemma omega_numeral (n : ℕ) : (ORingStructure.numeral n : OmegaAddOne) = .some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      change (ORingStructure.numeral (k + 1) : OmegaAddOne) + 1 = .some (k + 2)
      rw [ih]; rfl

private lemma omega_some_lt_some {a b : ℕ} (h : a < b) :
    (Option.some a : OmegaAddOne) < Option.some b := h

private lemma omega_betaDef_zero (i : OmegaAddOne) :
    betaDef.val.Evalb ![0, 0, 0, i] := by
  simp only [betaDef, remDef, divDef, subDef]
  simp [Semiformula.bexsLTSucc, omega_le_iff, -OmegaAddOne.lt_def]

private lemma omega_betaDef_top_zero (i : OmegaAddOne) :
    betaDef.val.Evalb ![0, ⊤, ⊤, i] := by
  simp only [betaDef, remDef, divDef, subDef]
  simp [Semiformula.bexsLTSucc, omega_le_iff, -OmegaAddOne.lt_def]
  refine ⟨1, trivial, ?_⟩
  rw [omega_succ_mul_top]
  exact ⟨⟨fun _ ↦ ⟨Or.inr rfl, trivial⟩, fun h ↦ by cases h⟩, fun _ ↦ rfl⟩

private lemma omega_betaDef_top_top (i : OmegaAddOne) :
    betaDef.val.Evalb ![⊤, ⊤, ⊤, i] := by
  simp only [betaDef, remDef, divDef, subDef]
  simp [Semiformula.bexsLTSucc, omega_le_iff, -OmegaAddOne.lt_def]
  refine ⟨0, trivial, ?_⟩
  rw [omega_succ_mul_top]
  exact ⟨⟨fun _ ↦ ⟨Or.inl trivial, trivial⟩, fun h ↦ by cases h⟩, fun h ↦ by cases h⟩

private lemma omega_pair₃Def_zero :
    pair₃Def.val.Evalb ![(0 : OmegaAddOne), 0, 0, 0] := by
  simp only [pair₃Def, pairDef]
  simp [Semiformula.bexsLTSucc, omega_le_iff, -OmegaAddOne.lt_def]

private lemma omega_pair₃Def_n_top (n : ℕ) :
    pair₃Def.val.Evalb ![(⊤ : OmegaAddOne), Option.some n, 0, ⊤] := by
  simp only [pair₃Def, pairDef]
  simp [Semiformula.bexsLTSucc, omega_le_iff, -OmegaAddOne.lt_def]
  exact ⟨trivial, Or.inl ⟨trivial, rfl⟩, trivial⟩

private lemma omega_tapeStepDef_left_zero {m : ℕ} (hm : 1 ≤ m) :
    (tapeStepDef m).val.Evalb ![(0 : OmegaAddOne), 0, 0, 0, 0, 0] := by
  simp only [tapeStepDef]
  simp [Semiformula.bexsLTSucc, omega_numeral, -OmegaAddOne.lt_def]
  exact Or.inl ⟨0, omega_some_lt_some hm, rfl, 0, omega_some_lt_some hm, rfl, rfl⟩

private lemma omega_stepDef_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (stepDef n m).val.Evalb ![(0 : OmegaAddOne), 0, 0, 0] := by
  simp only [stepDef]
  simp [Semiformula.bexsLTSucc, omega_numeral, -OmegaAddOne.lt_def]
  refine ⟨0, omega_some_lt_some hn, omega_pair₃Def_zero,
    0, omega_some_lt_some (show 0 < n + 1 by omega), omega_pair₃Def_zero,
    0, omega_some_lt_some hm, rfl, 0, omega_some_lt_some hm, 0, by decide,
    omega_betaDef_zero 0, omega_pair₃Def_zero, omega_tapeStepDef_left_zero hm⟩

private lemma omega_isHaltedDef_top (n : ℕ) :
    (isHaltedDef n).val.Evalb ![(⊤ : OmegaAddOne)] := by
  simp only [isHaltedDef]
  simp [Semiformula.bexsLTSucc, omega_numeral, -OmegaAddOne.lt_def]
  exact ⟨0, trivial, ⊤, trivial, omega_pair₃Def_n_top n⟩

private lemma omega_isTMDef_zero {n m : ℕ} (hm : 1 ≤ m) :
    (isTMDef n m).val.Evalb ![(0 : OmegaAddOne), 0] := by
  simp only [isTMDef]
  simp [Semiformula.bexsLTSucc, omega_numeral, -OmegaAddOne.lt_def]
  intro idx _
  exact ⟨omega_betaDef_zero idx, 0, omega_some_lt_some hm, 0, by decide,
    0, omega_some_lt_some (show 0 < n + 1 by omega), omega_pair₃Def_zero⟩

private lemma omega_haltsAtDef_zero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (haltsAtDef n m).val.Evalb ![(0 : OmegaAddOne), 0, ⊤] := by
  simp only [haltsAtDef, isValidTraceDef]
  simp [Semiformula.bexsLTSucc, -OmegaAddOne.lt_def]
  refine ⟨⊤, ⊤,
    ⟨⟨0, trivial, omega_betaDef_top_zero 0, omega_pair₃Def_zero⟩,
     fun i _ ↦ ⟨0, trivial, 0, trivial, omega_betaDef_top_zero i, omega_betaDef_top_zero (i + 1),
       omega_stepDef_zero hn hm⟩⟩,
    ⊤, trivial, omega_betaDef_top_top ⊤, omega_isHaltedDef_top n⟩

/-- For every `n ≥ 1`, `m ≥ 1`, and `k : ℕ`, Robinson arithmetic `𝗤` does not prove `"BB(n, m) = k"`. -/
theorem RobinsonQ_not_proves_BB {n m k : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    𝗤 ⊬ BBStatement n m k := by
  refine unprovable_of_countermodel (M := OmegaAddOne) 𝗤 ?_
  rw [notModels_iff]
  intro h
  simp only [BBStatement] at h
  simp [omega_numeral, -OmegaAddOne.lt_def] at h
  rcases h.2 0 0 (omega_isTMDef_zero hm) ⊤ (omega_haltsAtDef_zero hn hm) with heq | hlt
  · cases heq
  · exact hlt

/-- For every `n ≥ 1` and `m ≥ 1`, Robinson arithmetic `𝗤` does not determine the value of `BB(n, m)`. -/
theorem RobinsonQ_not_determines_BB {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ¬ DeterminesBB 𝗤 n m := by
  rintro ⟨k, hk⟩
  exact RobinsonQ_not_proves_BB hn hm hk

end BeaverFoundations
