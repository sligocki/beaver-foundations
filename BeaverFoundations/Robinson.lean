import BeaverFoundations.Statement
import Foundation.FirstOrder.Arithmetic.Q.Basic

/-!
# Robinson Arithmetic `𝗤` Does Not Determine `BB(n)`

This file proves that for every `n ≥ 1` and every `k : ℕ`, Robinson arithmetic `𝗤`
does not prove `BBStatement n k` (and hence `¬ DeterminesBB 𝗤 n`).

The proof uses `Foundation`'s built-in nonstandard model `Countermodel.OmegaAddOne`
(`ℕ ∪ {⊤}`), in which `pairDef` collapses at `⊤` (`⟪⊤, ⊤⟫ = ⊤` and `⟪3, ⊤⟫ = ⊤`),
allowing `m = ⊤` to simultaneously take `0RA` steps forever with trace `w = 0` and
halt at `t = ⊤ ≰ k`.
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

private lemma omega_zero_lt_some {n : ℕ} (hn : 1 ≤ n) : (0 : OmegaAddOne) < .some n := by
  change 0 < n
  omega

private lemma omega_betaDef_zero (i : OmegaAddOne) :
    betaDef.val.Evalb ![0, 0, i] := by
  simp only [betaDef, pairDef, remDef, divDef, subDef]
  simp [Semiformula.bexsLTSucc, omega_le_iff, -OmegaAddOne.lt_def]

private lemma omega_betaDef_top_zero (i : OmegaAddOne) :
    betaDef.val.Evalb ![0, ⊤, i] := by
  simp only [betaDef, pairDef, remDef, divDef, subDef]
  simp [Semiformula.bexsLTSucc, omega_le_iff, -OmegaAddOne.lt_def]
  refine ⟨⊤, trivial, ⊤, trivial, Or.inl ⟨trivial, rfl⟩, 1, trivial, ?_⟩
  rw [omega_succ_mul_top]
  exact ⟨⟨fun _ ↦ ⟨Or.inr rfl, trivial⟩, fun h ↦ by cases h⟩, fun _ ↦ rfl⟩

private lemma omega_betaDef_top_three (i : OmegaAddOne) :
    betaDef.val.Evalb ![3, ⊤, i] := by
  simp only [betaDef, pairDef, remDef, divDef, subDef]
  simp [Semiformula.bexsLTSucc, omega_le_iff, -OmegaAddOne.lt_def]
  refine ⟨3, trivial, ⊤, trivial, Or.inl ⟨trivial, rfl⟩, 0, by decide, ?_⟩
  rw [omega_succ_mul_top]
  exact ⟨⟨fun _ ↦ ⟨Or.inl (by decide), trivial⟩, fun h ↦ by cases h⟩,
    ⟨fun _ ↦ rfl, fun h ↦ by cases h⟩⟩

private lemma omega_pair₃Def_zero :
    pair₃Def.val.Evalb ![(0 : OmegaAddOne), 0, 0, 0] := by
  simp only [pair₃Def, pairDef]
  simp [Semiformula.bexsLTSucc, omega_le_iff, -OmegaAddOne.lt_def]

private lemma omega_tapeStepDef_right :
    tapeStepDef.val.Evalb ![(1 : OmegaAddOne), 0, 0, 0, 0, 0] := by
  simp only [tapeStepDef]
  simp [Semiformula.bexsLTSucc, omega_numeral, -OmegaAddOne.lt_def]
  exact ⟨rfl, 0, by decide, rfl⟩

private lemma omega_stepDef_top {n : ℕ} (hn : 1 ≤ n) :
    (stepDef n).val.Evalb ![(⊤ : OmegaAddOne), 0, 0] := by
  simp only [stepDef]
  simp [Semiformula.bexsLTSucc, omega_numeral, -OmegaAddOne.lt_def]
  refine ⟨0, omega_zero_lt_some hn, omega_pair₃Def_zero,
    0, omega_zero_lt_some hn, omega_pair₃Def_zero,
    0, by decide, rfl, 1, by decide, 0, by decide, ?_, omega_tapeStepDef_right⟩
  exact omega_betaDef_top_three 0

private lemma omega_isHaltingDef_top {n : ℕ} (hn : 1 ≤ n) :
    (isHaltingDef n).val.Evalb ![(⊤ : OmegaAddOne), 0] := by
  simp only [isHaltingDef]
  simp [Semiformula.bexsLTSucc, omega_numeral, -OmegaAddOne.lt_def]
  exact ⟨0, omega_zero_lt_some hn, omega_pair₃Def_zero,
    0, by decide, rfl, omega_betaDef_top_zero 0⟩

private lemma omega_isTMDef_top (n : ℕ) :
    (isTMDef n).val.Evalb ![(⊤ : OmegaAddOne)] := by
  simp only [isTMDef]
  simp [omega_numeral, -OmegaAddOne.lt_def]
  intro idx _
  exact ⟨0, omega_zero_lt_some (by omega), omega_betaDef_top_zero idx⟩

private lemma omega_haltsAtDef_top {n : ℕ} (hn : 1 ≤ n) :
    (haltsAtDef n).val.Evalb ![(⊤ : OmegaAddOne), ⊤] := by
  simp only [haltsAtDef, isValidTraceDef]
  simp [Semiformula.bexsLTSucc, -OmegaAddOne.lt_def]
  refine ⟨⊤, trivial, rfl, 0,
    ⟨⟨0, by decide, omega_betaDef_zero 0, omega_pair₃Def_zero⟩,
     fun i _ ↦ ⟨0, by decide, 0, by decide, omega_betaDef_zero i, omega_betaDef_zero (i + 1),
       omega_stepDef_top hn⟩⟩,
    0, by decide, omega_betaDef_zero ⊤, omega_isHaltingDef_top hn⟩

/-- For every `n ≥ 1` and every `k : ℕ`, Robinson arithmetic `𝗤` does not prove `"BB(n) = k"`. -/
theorem RobinsonQ_not_proves_BB {n k : ℕ} (hn : 1 ≤ n) : 𝗤 ⊬ BBStatement n k := by
  refine unprovable_of_countermodel (M := OmegaAddOne) 𝗤 ?_
  rw [notModels_iff]
  intro h
  simp only [BBStatement] at h
  simp [omega_numeral, -OmegaAddOne.lt_def] at h
  rcases h.2 ⊤ (omega_isTMDef_top n) ⊤ (omega_haltsAtDef_top hn) with heq | hlt
  · cases heq
  · exact hlt

/-- For every `n ≥ 1`, Robinson arithmetic `𝗤` does not determine the value of `BB(n)`. -/
theorem RobinsonQ_not_determines_BB {n : ℕ} (hn : 1 ≤ n) : ¬ DeterminesBB 𝗤 n := by
  rintro ⟨k, hk⟩
  exact RobinsonQ_not_proves_BB hn hk

end BeaverFoundations
