import BeaverFoundations.Statement
import Foundation.FirstOrder.Arithmetic.Basic.Model

/-!
# Proof of `𝗜𝚺₀ ⊢ BBStatement 1 2 1`

This file proves that bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(1, 2) = 1`,
using the general multi-symbol problem statement in `BeaverFoundations/Statement.lean`.
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private noncomputable def beta (c d i : V) : V :=
  c % (1 + (i + 1) * d)

private instance beta_defined : 𝚺ᴬ₀-Function₃[V] beta via betaDef :=
  .mk fun v ↦ by simp [betaDef, beta]

private instance beta_definable : 𝚺ᴬ₀-Function₃[V] beta :=
  beta_defined.to_definable₀

private instance beta_bounded : Bounded₃ (beta : V → V → V → V) :=
  ⟨#0, fun v ↦ by
    simp only [beta, Semiterm.val_bvar]
    have hdm := div_add_mod (v 0) (1 + (v 2 + 1) * v 1)
    conv_rhs => rw [← hdm]
    simp⟩

private instance pair₃_defined : 𝚺ᴬ₀-Function₃[V] (fun a b c : V ↦ ⟪a, b, c⟫) via pair₃Def :=
  .mk fun v ↦ by
    simp [pair₃Def]
    intro h
    rw [h]
    exact le_pair_right _ _

private def IsTM12 (mc md : V) : Prop :=
  ∀ idx < (2 : V), beta mc md idx ≤ mc ∧
    ∃ out < (2 : V), ∃ dir < (2 : V), ∃ s' < (2 : V), beta mc md idx = ⟪out, dir, s'⟫

private instance isTM12_defined : 𝚺ᴬ₀-Relation[V] IsTM12 via (isTMDef 1 2) :=
  .mk fun v ↦ by simp [isTMDef, IsTM12]

private def TapeStep2 (dir out L R L' R' : V) : Prop :=
  (dir = 0 ∧
    (∃ l < 2, L = 2 * L' + l ∧
      ∃ r < 2, ∃ rhi ≤ R, R = 2 * rhi + r ∧ R' = l + 2 * out + 4 * rhi)) ∨
  (dir = 1 ∧ L' = 2 * L + out ∧ ∃ r < 2, R = 2 * R' + r)

private instance tapeStep2_defined :
    Bounding.HierarchySymbol.Defined (fun v : Fin 6 → V ↦
      TapeStep2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (tapeStepDef 2) :=
  .mk fun v ↦ by simp [tapeStepDef, TapeStep2]

private def Step12 (mc md c c' : V) : Prop :=
  ∃ s < (1 : V), ∃ L ≤ c, ∃ R ≤ c, c = ⟪s, L, R⟫ ∧
  ∃ s' < (2 : V), ∃ L' ≤ c', ∃ R' ≤ c', c' = ⟪s', L', R'⟫ ∧
  ∃ r < 2, ∃ rhi ≤ R, R = 2 * rhi + r ∧
  ∃ out < 2, ∃ dir < 2,
    beta mc md (2 * s + r) ≤ mc ∧ beta mc md (2 * s + r) = ⟪out, dir, s'⟫ ∧
    TapeStep2 dir out L R L' R'

private instance step12_defined : 𝚺ᴬ₀-Relation₄[V] Step12 via (stepDef 1 2) :=
  .mk fun v ↦ by simp [stepDef, Step12, tapeStep2_defined.iff]

private def IsHalted1 (c : V) : Prop :=
  ∃ L ≤ c, ∃ R ≤ c, c = ⟪1, L, R⟫

private instance isHalted1_defined : 𝚺ᴬ₀-Predicate[V] IsHalted1 via (isHaltedDef 1) :=
  .mk fun v ↦ by simp [isHaltedDef, IsHalted1]

private def IsValidTrace12 (mc md t wc wd : V) : Prop :=
  (beta wc wd 0 ≤ wc ∧ beta wc wd 0 = ⟪0, 0, 0⟫) ∧
  (∀ i < t, beta wc wd i ≤ wc ∧ beta wc wd (i + 1) ≤ wc ∧
    Step12 mc md (beta wc wd i) (beta wc wd (i + 1)))

private instance isValidTrace12_defined :
    Bounding.HierarchySymbol.Defined (fun v : Fin 5 → V ↦
      IsValidTrace12 (v 0) (v 1) (v 2) (v 3) (v 4)) (isValidTraceDef 1 2) :=
  .mk fun v ↦ by
    simp [isValidTraceDef, IsValidTrace12]
    intro _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [← h2], h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [← h2], h2.symm⟩

private def HaltsAt12 (mc md t : V) : Prop :=
  ∃ wc, ∃ wd, IsValidTrace12 mc md t wc wd ∧
    beta wc wd t ≤ wc ∧ IsHalted1 (beta wc wd t)

private instance haltsAt12_defined : 𝚺ᴬ₁-Relation₃[V] HaltsAt12 via (haltsAtDef 1 2) :=
  .mk fun v ↦ by simp [haltsAtDef, HaltsAt12, isValidTrace12_defined.iff]

private lemma nat_lt {a b : ℕ} (h : a < b) : (a : V) < (b : V) := by
  exact_mod_cast h

private lemma nat_le {a b : ℕ} (h : a ≤ b) : (a : V) ≤ (b : V) := by
  exact_mod_cast h

private lemma pair_zero_zero : (⟪0, 0⟫ : V) = 0 := by
  simp [pair]

private lemma pair_zero_one : (⟪0, 1⟫ : V) = 1 := by
  simp [pair]

private lemma pair_one_zero : (⟪1, 0⟫ : V) = 2 := by
  simp [pair]
  norm_num

private lemma eq_zero_of_two_mul_add_eq_zero {a r : V} (h : 2 * a + r = 0) :
    a = 0 ∧ r = 0 := by
  have h1 : 2 * a = 0 := (add_eq_zero.mp h).1
  have h2 : r = 0 := (add_eq_zero.mp h).2
  have ha : a = 0 := by
    rcases mul_eq_zero.mp h1 with h20 | ha
    · exfalso; exact absurd h20 (by simp)
    · exact ha
  exact ⟨ha, h2⟩

private lemma rem_eq_of_eq {a b q r : V} (hr : r < b) (h : a = b * q + r) :
    a % b = r := by
  rw [h]
  have hdiv : (b * q + r) / b = q := div_mul_add' q b hr
  have hdm := div_add_mod (b * q + r) b
  rw [hdiv] at hdm
  exact add_left_cancel hdm

private lemma lt_two_cases {x : V} (hx : x < 2) : x = 0 ∨ x = 1 := by
  rcases zero_or_succ x with rfl | ⟨y, rfl⟩
  · exact Or.inl rfl
  · have hy : y < 1 := by
      have h2 : (2 : V) = 1 + 1 := one_add_one_eq_two.symm
      rw [h2] at hx
      exact lt_of_add_lt_add_right hx
    exact Or.inr (by simp [lt_one_iff_eq_zero.mp hy])

private lemma step12_right_invariant {mc md c c' L out0 : V}
    (htr : beta mc md 0 = ⟪out0, 1, 0⟫)
    (hc : c = ⟪0, L, 0⟫)
    (hstep : Step12 mc md c c') :
    ∃ L', c' = ⟪0, L', 0⟫ := by
  rcases hstep with ⟨s, hs, L1, _, R1, _, hc1, s', _, L', _, R', _, hc', r, _, rhi, _, hR1,
    out, _, dir, _, _, hbeta, htape⟩
  have hs0 : s = 0 := lt_one_iff_eq_zero.mp hs
  rw [hc] at hc1
  have hR10 : R1 = 0 := (pair_ext_iff.mp (pair_ext_iff.mp hc1).2).2.symm
  have hr0 : r = 0 := (eq_zero_of_two_mul_add_eq_zero (by rw [← hR1, hR10])).2
  rw [hs0, hr0, mul_zero, add_zero, htr] at hbeta
  have hdir1 : dir = 1 := (pair_ext_iff.mp (pair_ext_iff.mp hbeta).2).1.symm
  have hs'0 : s' = 0 := (pair_ext_iff.mp (pair_ext_iff.mp hbeta).2).2.symm
  rcases htape with ⟨hdir0, _⟩ | ⟨_, _, r2, _, hR'⟩
  · exfalso; rw [hdir1] at hdir0; norm_num at hdir0
  · have hR'0 : R' = 0 := (eq_zero_of_two_mul_add_eq_zero (by rw [← hR', hR10])).1
    exact ⟨L', by rw [hc', hs'0, hR'0]⟩

private lemma step12_left_invariant {mc md c c' R out0 : V}
    (htr : beta mc md 0 = ⟪out0, 0, 0⟫)
    (hc : c = ⟪0, 0, R⟫)
    (hReven : R % 2 = 0)
    (hstep : Step12 mc md c c') :
    ∃ R', c' = ⟪0, 0, R'⟫ ∧ R' % 2 = 0 := by
  rcases hstep with ⟨s, hs, L1, _, R1, _, hc1, s', _, L', _, R', _, hc', r, hr, rhi, _, hR1,
    out, _, dir, _, _, hbeta, htape⟩
  have hs0 : s = 0 := lt_one_iff_eq_zero.mp hs
  rw [hc] at hc1
  have hL10 : L1 = 0 := (pair_ext_iff.mp (pair_ext_iff.mp hc1).2).1.symm
  have hR1R : R1 = R := (pair_ext_iff.mp (pair_ext_iff.mp hc1).2).2.symm
  have hr0 : r = 0 := by
    have hrem : R1 % 2 = r := rem_eq_of_eq hr hR1
    rw [hR1R, hReven] at hrem
    exact hrem.symm
  rw [hs0, hr0, mul_zero, add_zero, htr] at hbeta
  have hdir0 : dir = 0 := (pair_ext_iff.mp (pair_ext_iff.mp hbeta).2).1.symm
  have hs'0 : s' = 0 := (pair_ext_iff.mp (pair_ext_iff.mp hbeta).2).2.symm
  rcases htape with ⟨_, l, _, hL1, r2, _, rhi2, _, _, hR'⟩ | ⟨hdir1, _⟩
  · have hL'l := eq_zero_of_two_mul_add_eq_zero (by rw [← hL1, hL10])
    have hR'even : R' % 2 = 0 := by
      rw [hR', hL'l.2, zero_add]
      have hfac : 2 * out + 4 * rhi2 = 2 * (out + 2 * rhi2) + 0 := by
        have h4 : (4 : V) = 2 * 2 := by norm_num
        rw [h4, mul_assoc, ← mul_add, add_zero]
      exact rem_eq_of_eq (by simp) hfac
    exact ⟨R', by rw [hc', hs'0, hL'l.1], hR'even⟩
  · exfalso; rw [hdir0] at hdir1; norm_num at hdir1

private lemma step12_halt_transition {mc md c c' out0 dir0 : V}
    (htr : beta mc md 0 = ⟪out0, dir0, 1⟫)
    (hc : c = ⟪0, 0, 0⟫)
    (hstep : Step12 mc md c c') :
    π³₁ c' = 1 := by
  rcases hstep with ⟨s, hs, L1, _, R1, _, hc1, s', _, L', _, R', _, hc', r, _, rhi, _, hR1,
    out, _, dir, _, _, hbeta, _⟩
  have hs0 : s = 0 := lt_one_iff_eq_zero.mp hs
  rw [hc] at hc1
  have hR10 : R1 = 0 := (pair_ext_iff.mp (pair_ext_iff.mp hc1).2).2.symm
  have hr0 : r = 0 := (eq_zero_of_two_mul_add_eq_zero (by rw [← hR1, hR10])).2
  rw [hs0, hr0, mul_zero, add_zero, htr] at hbeta
  have hs'1 : s' = 1 := (pair_ext_iff.mp (pair_ext_iff.mp hbeta).2).2.symm
  rw [hc', hs'1]
  simp

private lemma not_step12_of_state_one {mc md c c' : V}
    (hs : π³₁ c = 1) (hstep : Step12 mc md c c') : False := by
  rcases hstep with ⟨s, hs_lt, L1, _, R1, _, hc1, _⟩
  have hs0 : s = 0 := lt_one_iff_eq_zero.mp hs_lt
  rw [hc1, hs0] at hs
  simp at hs

private lemma not_isHalted1_of_state_zero {c : V}
    (hs : π³₁ c = 0) (hhalt : IsHalted1 c) : False := by
  rcases hhalt with ⟨L, _, R, _, hc⟩
  rw [hc] at hs
  simp at hs

private lemma models_BB1 : V↓[ℒₒᵣ] ⊧ BBStatement 1 2 1 := by
  simp only [BBStatement]
  simp
  constructor
  · -- Lower bound: (mc, md) = (1, 1) (`0LZ0LZ`, since `⟪0, 0, 1⟫ = 1`) halts at step 1
    -- with trace `(wc, wd) = (12, 2)` (`12 % 3 = 0 = ⟪0, 0, 0⟫`, `12 % 5 = 2 = ⟪1, 0, 0⟫`)
    have h1_mod_2 : (1 : V) % (1 + (0 + 1) * 1) = 1 :=
      rem_eq_of_eq (q := 0) (by simp) (by norm_num)
    have h1_mod_3 : (1 : V) % (1 + (1 + 1) * 1) = 1 :=
      rem_eq_of_eq (q := 0) (by simp) (by norm_num)
    have h12_mod_3 : (12 : V) % (1 + (0 + 1) * 2) = 0 :=
      rem_eq_of_eq (q := 4) (by simp) (by norm_num)
    have h12_mod_5 : (12 : V) % (1 + (1 + 1) * 2) = 2 :=
      rem_eq_of_eq (q := 2) (by simpa [show (1 : V) + (1 + 1) * 2 = 5 by norm_num] using nat_lt (a := 2) (b := 5) (by omega)) (by norm_num)
    have h2le12 : (2 : V) ≤ 12 := nat_le (a := 2) (b := 12) (by omega)
    have htr01 : (⟪0, 0, 1⟫ : V) = 1 := by simp [pair_zero_one]
    refine ⟨1, 1, ?_, 12, 2, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro idx hidx
      rcases lt_two_cases hidx with rfl | rfl
      · exact ⟨by rw [beta, h1_mod_2], 0, by simp, 0, by simp, 1, by simp,
          by rw [beta, h1_mod_2, htr01]⟩
      · exact ⟨by rw [beta, h1_mod_3], 0, by simp, 0, by simp, 1, by simp,
          by rw [beta, h1_mod_3, htr01]⟩
    · rw [beta, h12_mod_3]; exact Arithmetic.zero_le 12
    · rw [beta, h12_mod_3, pair_zero_zero, pair_zero_zero]
    · intro i hi
      have hi0 : i = 0 := lt_one_iff_eq_zero.mp hi
      subst hi0
      refine ⟨by rw [beta, h12_mod_3]; exact Arithmetic.zero_le 12,
              by rw [beta, zero_add, h12_mod_5]; exact h2le12, ?_⟩
      rw [beta, h12_mod_3, beta, zero_add, h12_mod_5]
      exact ⟨0, by simp, 0, by simp, 0, by simp, by simp [pair_zero_zero],
             1, by simp, 0, Arithmetic.zero_le 2, 0, Arithmetic.zero_le 2,
               by simp [pair_zero_zero, pair_one_zero],
             0, by simp, 0, by simp, by simp,
             0, by simp, 0, by simp,
               by simp [beta], by simp [beta, htr01],
             Or.inl ⟨rfl, 0, by simp, by simp, 0, by simp, 0, by simp, by simp, by simp⟩⟩
    · rw [beta, h12_mod_5]; exact h2le12
    · rw [beta, h12_mod_5]
      exact ⟨0, Arithmetic.zero_le 2, 0, Arithmetic.zero_le 2, by simp [pair_zero_zero, pair_one_zero]⟩
  · -- Upper bound: every 1-state, 2-symbol TM halting at step t satisfies t ≤ 1
    intro mc md hm t ht
    rcases ht with ⟨wc, wd, ⟨⟨_, hc0⟩, htrace⟩, _, hct_halt⟩
    obtain ⟨_, out0, _, dir0, hdir0, s0', hs0', htr0⟩ := hm 0 (by simp)
    rcases lt_two_cases hs0' with rfl | rfl
    · -- Non-halting transition on A0 (s' = 0): split on direction Left (0) vs Right (1)
      rcases lt_two_cases hdir0 with rfl | rfl
      · -- Left (`0LA` / `1LA`): L = 0 and R % 2 = 0 by Σ₀-induction
        exfalso
        have hinv : ∀ i : V, i ≤ t →
            π³₁ (beta wc wd i) = 0 ∧ π³₂ (beta wc wd i) = 0 ∧ π³₃ (beta wc wd i) % 2 = 0 := by
          intro i
          induction i using ISigma0.succ_induction with
          | hP => definability
          | zero => intro _; simp [hc0]
          | succ i ih =>
            intro hi1
            have hi_lt : i < t := lt_of_lt_of_le (by simp) hi1
            have ⟨hs_i, hL_i, hR_i⟩ := ih (le_of_lt hi_lt)
            have hstep := (htrace i hi_lt).2.2
            have hci_eq : beta wc wd i = ⟪0, 0, π³₃ (beta wc wd i)⟫ := by
              conv_lhs => rw [← pair_unpair₃ (beta wc wd i), hs_i, hL_i]
            obtain ⟨R', hci1_eq, hR'_even⟩ :=
              step12_left_invariant htr0 hci_eq hR_i hstep
            simp [hci1_eq, hR'_even]
        exact not_isHalted1_of_state_zero (hinv t (le_refl t)).1 hct_halt
      · -- Right (`0RA` / `1RA`): s = 0 and R = 0 by Σ₀-induction
        exfalso
        have hinv : ∀ i : V, i ≤ t → π³₁ (beta wc wd i) = 0 ∧ π³₃ (beta wc wd i) = 0 := by
          intro i
          induction i using ISigma0.succ_induction with
          | hP => definability
          | zero => intro _; simp [hc0]
          | succ i ih =>
            intro hi1
            have hi_lt : i < t := lt_of_lt_of_le (by simp) hi1
            have ⟨hs_i, hR_i⟩ := ih (le_of_lt hi_lt)
            have hstep := (htrace i hi_lt).2.2
            have hci_eq : beta wc wd i = ⟪0, π³₂ (beta wc wd i), 0⟫ := by
              conv_lhs => rw [← pair_unpair₃ (beta wc wd i), hs_i, hR_i]
            obtain ⟨L', hci1_eq⟩ := step12_right_invariant htr0 hci_eq hstep
            simp [hci1_eq]
        exact not_isHalted1_of_state_zero (hinv t (le_refl t)).1 hct_halt
    · -- Halting transition on A0 (s' = 1): step 0 enters state 1, so t ≤ 1
      rcases zero_or_succ t with rfl | ⟨t', rfl⟩
      · exact Arithmetic.zero_le 1
      rcases zero_or_succ t' with rfl | ⟨t'', rfl⟩
      · simp
      exfalso
      have h0_lt : (0 : V) < t'' + 1 + 1 := by simp
      have h1_lt : (1 : V) < t'' + 1 + 1 := by simp [add_comm]
      have hstep0 := (htrace 0 h0_lt).2.2
      have hstep1 := (htrace 1 h1_lt).2.2
      have hs1 : π³₁ (beta wc wd 1) = 1 := by
        simpa using step12_halt_transition htr0 hc0 hstep0
      exact not_step12_of_state_one hs1 hstep1

end Model

/-- Bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(1, 2) = 1`. -/
theorem ISigma0_proves_BB1 : 𝗜𝚺₀ ⊢ BBStatement 1 2 1 :=
  Arithmetic.complete.{0} 𝗜𝚺₀ _ fun M _ _ ↦ models_BB1 (V := M)

/-- Bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) determines `BB(1, 2)`. -/
theorem ISigma0_determines_BB1 : DeterminesBB 𝗜𝚺₀ 1 2 :=
  ⟨1, ISigma0_proves_BB1⟩

end BeaverFoundations
