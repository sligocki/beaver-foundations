import BeaverFoundations.Statement
import Foundation.FirstOrder.Arithmetic.Basic.Model

/-!
# Proof of `𝗜𝚺₀ ⊢ BBStatement 1 1`

This file proves that bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(1) = 1`,
using the general problem statement in `BeaverFoundations/Statement.lean`.
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private noncomputable def beta (w i : V) : V :=
  π₁ w % (1 + (i + 1) * π₂ w)

private lemma beta_iff (y w i : V) :
    (∃ c ≤ w, ∃ d ≤ w, w = ⟪c, d⟫ ∧ y = c % (1 + (i + 1) * d)) ↔ y = beta w i := by
  constructor
  · rintro ⟨c, _, d, _, hw, hy⟩
    rcases pair_ext_iff.mp (by rw [← hw, pair_unpair] : ⟪π₁ w, π₂ w⟫ = ⟪c, d⟫) with ⟨hc, hd⟩
    rw [hy, ← hc, ← hd]; rfl
  · rintro rfl
    exact ⟨π₁ w, pi₁_le_self w, π₂ w, pi₂_le_self w, (pair_unpair w).symm, rfl⟩

private instance beta_defined : 𝚺ᴬ₀-Function₂[V] beta via betaDef :=
  .mk fun v ↦ by simp [betaDef, beta_iff]

private instance beta_definable : 𝚺ᴬ₀-Function₂[V] beta :=
  beta_defined.to_definable₀

private instance beta_bounded : Bounded₂ (beta : V → V → V) :=
  ⟨#0, fun v ↦ by
    unfold beta
    have hdm := div_add_mod (π₁ (v 0)) (1 + (v 1 + 1) * π₂ (v 0))
    have hle : π₁ (v 0) % (1 + (v 1 + 1) * π₂ (v 0)) ≤ π₁ (v 0) := by
      conv_rhs => rw [← hdm]
      simp
    exact le_trans hle (pi₁_le_self _)⟩

private instance pair₃_defined : 𝚺ᴬ₀-Function₃[V] (fun a b c : V ↦ ⟪a, b, c⟫) via pair₃Def :=
  .mk fun v ↦ by
    simp [pair₃Def]
    intro h
    rw [h]
    exact le_pair_right _ _

private def IsTM1 (m : V) : Prop :=
  ∀ idx < (2 : V), beta m idx < 5

private instance isTM1_defined : 𝚺ᴬ₀-Predicate[V] IsTM1 via (isTMDef 1) :=
  .mk fun v ↦ by simp [isTMDef, IsTM1]

private def TapeStep (dir out L R L' R' : V) : Prop :=
  (dir = 0 ∧
    (∃ l < 2, L = 2 * L' + l ∧
      ∃ r < 2, ∃ rhi ≤ R, R = 2 * rhi + r ∧ R' = l + 2 * out + 4 * rhi)) ∨
  (dir = 1 ∧ L' = 2 * L + out ∧ ∃ r < 2, R = 2 * R' + r)

private instance tapeStep_defined :
    Bounding.HierarchySymbol.Defined (fun v : Fin 6 → V ↦
      TapeStep (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) tapeStepDef :=
  .mk fun v ↦ by simp [tapeStepDef, TapeStep]

private def Step1 (m c c' : V) : Prop :=
  ∃ s < (1 : V), ∃ L ≤ c, ∃ R ≤ c, c = ⟪s, L, R⟫ ∧
  ∃ s' < (1 : V), ∃ L' ≤ c', ∃ R' ≤ c', c' = ⟪s', L', R'⟫ ∧
  ∃ r < 2, ∃ rhi ≤ R, R = 2 * rhi + r ∧
  ∃ dir < 2, ∃ out < 2,
    1 + 4 * s' + 2 * dir + out = beta m (2 * s + r) ∧
    TapeStep dir out L R L' R'

private instance step1_defined : 𝚺ᴬ₀-Relation₃[V] Step1 via (stepDef 1) :=
  .mk fun v ↦ by simp [stepDef, Step1, tapeStep_defined.iff]

private def IsHalting1 (m c : V) : Prop :=
  ∃ s < (1 : V), ∃ L ≤ c, ∃ R ≤ c, c = ⟪s, L, R⟫ ∧
  ∃ r < 2, ∃ rhi ≤ R, R = 2 * rhi + r ∧
  0 = beta m (2 * s + r)

private instance isHalting1_defined : 𝚺ᴬ₀-Relation[V] IsHalting1 via (isHaltingDef 1) :=
  .mk fun v ↦ by simp [isHaltingDef, IsHalting1]

private def IsValidTrace1 (m steps w : V) : Prop :=
  (beta w 0 ≤ w ∧ beta w 0 = ⟪0, 0, 0⟫) ∧
  (∀ i < steps, beta w i ≤ w ∧ beta w (i + 1) ≤ w ∧ Step1 m (beta w i) (beta w (i + 1)))

private instance isValidTrace1_defined :
    𝚺ᴬ₀-Relation₃[V] IsValidTrace1 via (isValidTraceDef 1) :=
  .mk fun v ↦ by
    simp [isValidTraceDef, IsValidTrace1]
    intro _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [← h2], h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [← h2], h2.symm⟩

private def HaltsAt1 (m t : V) : Prop :=
  ∃ steps < t, t = steps + 1 ∧
  ∃ w, IsValidTrace1 m steps w ∧ beta w steps ≤ w ∧ IsHalting1 m (beta w steps)

private instance haltsAt1_defined : 𝚺ᴬ₁-Relation[V] HaltsAt1 via (haltsAtDef 1) :=
  .mk fun v ↦ by simp [haltsAtDef, HaltsAt1]

private lemma pair_zero_zero : (⟪0, 0⟫ : V) = 0 := by
  simp [pair]

private lemma beta_zero (i : V) : beta (0 : V) i = 0 := by
  have h1 : π₁ (0 : V) = 0 := by simpa [pair_zero_zero] using (pi₁_pair (0 : V) 0)
  have h2 : π₂ (0 : V) = 0 := by simpa [pair_zero_zero] using (pi₂_pair (0 : V) 0)
  simp [beta, h1, h2]

private lemma eq_zero_of_two_mul_add_eq_zero {a r : V} (h : 2 * a + r = 0) :
    a = 0 ∧ r = 0 := by
  have h1 : 2 * a = 0 := (add_eq_zero.mp h).1
  have h2 : r = 0 := (add_eq_zero.mp h).2
  have ha : a = 0 := by
    rcases mul_eq_zero.mp h1 with h20 | ha
    · exfalso; exact absurd h20 (by simp)
    · exact ha
  exact ⟨ha, h2⟩

private lemma rem_two_eq_of_eq {R rhi r : V} (hr : r < 2) (h : R = 2 * rhi + r) :
    R % 2 = r := by
  rw [h]
  have hdiv : (2 * rhi + r) / 2 = rhi := div_mul_add' rhi 2 hr
  have hdm := div_add_mod (2 * rhi + r) 2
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

private lemma lt_five_cases {x : V} (hx : x < 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  have h2 : (2 : V) = 1 + 1 := by norm_num
  have h3 : (3 : V) = 2 + 1 := by norm_num
  have h4 : (4 : V) = 3 + 1 := by norm_num
  have h5 : (5 : V) = 4 + 1 := by norm_num
  rcases zero_or_succ x with rfl | ⟨a, rfl⟩
  · exact Or.inl rfl
  rcases zero_or_succ a with rfl | ⟨b, rfl⟩
  · exact Or.inr (Or.inl (by simp))
  rcases zero_or_succ b with rfl | ⟨c, rfl⟩
  · exact Or.inr (Or.inr (Or.inl (by simp [h2])))
  rcases zero_or_succ c with rfl | ⟨d, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [h3, h2]))))
  rcases zero_or_succ d with rfl | ⟨e, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [h4, h3, h2]))))
  exfalso
  have hge : (5 : V) ≤ e + 1 + 1 + 1 + 1 + 1 := by
    rw [h5, h4, h3, h2]
    have : (0 : V) ≤ e := Arithmetic.zero_le e
    gcongr
    simp
  exact not_lt_of_ge hge hx

private lemma step1_right_invariant {m c c' L : V}
    (htr : beta m 0 = 3 ∨ beta m 0 = 4)
    (hc : c = ⟪0, L, 0⟫)
    (hstep : Step1 m c c') :
    ∃ L', c' = ⟪0, L', 0⟫ := by
  rcases hstep with ⟨s, hs, L1, _, R1, _, hc1, s', hs', L', _, R', _, hc', r, hr, rhi, _, hR1,
    dir, hdir, out, hout, hbeta, htape⟩
  have hs0 : s = 0 := lt_one_iff_eq_zero.mp hs
  have hs'0 : s' = 0 := lt_one_iff_eq_zero.mp hs'
  rw [hc] at hc1
  have hR10 : R1 = 0 := (pair_ext_iff.mp (pair_ext_iff.mp hc1).2).2.symm
  have hr0 : r = 0 := (eq_zero_of_two_mul_add_eq_zero (by rw [← hR1, hR10])).2
  rw [hs0, hs'0, hr0] at hbeta
  simp only [mul_zero, add_zero] at hbeta
  have hdir1 : dir = 1 := by
    rcases lt_two_cases hdir with rfl | rfl
    · exfalso
      rcases lt_two_cases hout with rfl | rfl <;>
        rcases htr with h3 | h4 <;>
        (first | rw [h3] at hbeta | rw [h4] at hbeta) <;>
        norm_num at hbeta
    · rfl
  rcases htape with ⟨hdir0, _⟩ | ⟨_, _, r2, _, hR'⟩
  · exfalso; rw [hdir1] at hdir0; norm_num at hdir0
  · have hR'0 : R' = 0 := (eq_zero_of_two_mul_add_eq_zero (by rw [← hR', hR10])).1
    exact ⟨L', by rw [hc', hs'0, hR'0]⟩

private lemma step1_left_invariant {m c c' R : V}
    (htr : beta m 0 = 1 ∨ beta m 0 = 2)
    (hc : c = ⟪0, 0, R⟫)
    (hReven : R % 2 = 0)
    (hstep : Step1 m c c') :
    ∃ R', c' = ⟪0, 0, R'⟫ ∧ R' % 2 = 0 := by
  rcases hstep with ⟨s, hs, L1, _, R1, _, hc1, s', hs', L', _, R', _, hc', r, hr, rhi, _, hR1,
    dir, hdir, out, hout, hbeta, htape⟩
  have hs0 : s = 0 := lt_one_iff_eq_zero.mp hs
  have hs'0 : s' = 0 := lt_one_iff_eq_zero.mp hs'
  rw [hc] at hc1
  have hL10 : L1 = 0 := (pair_ext_iff.mp (pair_ext_iff.mp hc1).2).1.symm
  have hR1R : R1 = R := (pair_ext_iff.mp (pair_ext_iff.mp hc1).2).2.symm
  have hr0 : r = 0 := by
    have hrem : R1 % 2 = r := rem_two_eq_of_eq hr hR1
    rw [hR1R, hReven] at hrem
    exact hrem.symm
  rw [hs0, hs'0, hr0] at hbeta
  simp only [mul_zero, add_zero] at hbeta
  have hdir0 : dir = 0 := by
    rcases lt_two_cases hdir with rfl | rfl
    · rfl
    · exfalso
      rcases lt_two_cases hout with rfl | rfl <;>
        rcases htr with h1 | h2 <;>
        (first | rw [h1] at hbeta | rw [h2] at hbeta) <;>
        norm_num at hbeta
  rcases htape with ⟨_, l, _, hL1, r2, _, rhi2, _, _, hR'⟩ | ⟨hdir1, _⟩
  · have hL'l := eq_zero_of_two_mul_add_eq_zero (by rw [← hL1, hL10])
    have hR'even : R' % 2 = 0 := by
      rw [hR', hL'l.2, zero_add]
      have hfac : 2 * out + 4 * rhi2 = 2 * (out + 2 * rhi2) + 0 := by
        have h4 : (4 : V) = 2 * 2 := by norm_num
        rw [h4, mul_assoc, ← mul_add, add_zero]
      exact rem_two_eq_of_eq (by simp) hfac
    exact ⟨R', by rw [hc', hs'0, hL'l.1], hR'even⟩
  · exfalso; rw [hdir0] at hdir1; norm_num at hdir1

private lemma isHalting1_forces_beta0 {m c L R : V}
    (hc : c = ⟪0, L, R⟫) (hReven : R % 2 = 0)
    (hhalt : IsHalting1 m c) :
    beta m 0 = 0 := by
  rcases hhalt with ⟨s, hs, L1, _, R1, _, hc1, r, hr, rhi, _, hR1, hbeta⟩
  have hs0 : s = 0 := lt_one_iff_eq_zero.mp hs
  rw [hc] at hc1
  have hR1R : R1 = R := (pair_ext_iff.mp (pair_ext_iff.mp hc1).2).2.symm
  have hr0 : r = 0 := by
    have hrem : R1 % 2 = r := rem_two_eq_of_eq hr hR1
    rw [hR1R, hReven] at hrem
    exact hrem.symm
  rw [hs0, hr0] at hbeta
  simpa using hbeta.symm

private lemma models_BB1 : V↓[ℒₒᵣ] ⊧ BBStatement 1 1 := by
  simp only [BBStatement]
  simp
  constructor
  · -- Lower bound: m = 0 (all-halting 1-state TM) halts at step 1
    refine ⟨0, ?_, ?_⟩
    · intro idx _
      rw [beta_zero]
      have h5 : (5 : V) = 4 + 1 := by norm_num
      rw [h5]
      simp
    · refine ⟨0, by simp, by simp, 0, ⟨⟨by simp [beta_zero], by simp [beta_zero, pair_zero_zero]⟩,
        fun i hi ↦ by simp at hi⟩, by simp [beta_zero],
        ⟨0, by simp, 0, by simp, 0, by simp, by simp [beta_zero, pair_zero_zero],
         0, by simp, 0, by simp, by simp, by simp [beta_zero]⟩⟩
  · -- Upper bound: every 1-state TM halting at step t satisfies t ≤ 1
    intro m hm t ht
    rcases ht with ⟨steps, _, ht_eq, w, ⟨⟨_, hc0⟩, htrace⟩, _, hct_halt⟩
    have htr0_lt : beta m 0 < 5 := hm 0 (by simp)
    rcases lt_five_cases htr0_lt with h0 | h1 | h2 | h3 | h4
    · -- Case tr0 = 0 (Halt): cannot take any step, so steps = 0 and t = 1 ≤ 1
      rcases zero_or_succ steps with rfl | ⟨steps', rfl⟩
      · simpa using ht_eq.le
      · exfalso
        have hstep := (htrace 0 (by simp)).2.2
        rw [hc0] at hstep
        rcases hstep with ⟨s, hs, L1, _, R1, _, hc1, s', _, _, _, _, _, _, r, _, rhi, _, hR1,
          dir, _, out, _, hbeta, _⟩
        have hs0 : s = 0 := lt_one_iff_eq_zero.mp hs
        have hR10 : R1 = 0 := (pair_ext_iff.mp (pair_ext_iff.mp hc1).2).2.symm
        have hr0 : r = 0 := (eq_zero_of_two_mul_add_eq_zero (by rw [← hR1, hR10])).2
        rw [hs0, hr0] at hbeta
        simp [h0] at hbeta
    · -- Case tr0 = 1 (0LA): L = 0 and R % 2 = 0 by Σ₀-induction
      exfalso
      have hinv : ∀ i : V, i ≤ steps → π³₁ (beta w i) = 0 ∧ π³₂ (beta w i) = 0 ∧ π³₃ (beta w i) % 2 = 0 := by
        intro i
        induction i using ISigma0.succ_induction with
        | hP => definability
        | zero =>
          intro _
          simp [hc0]
        | succ i ih =>
          intro hi1
          have hi_lt : i < steps := lt_of_lt_of_le (by simp) hi1
          have ⟨hs_i, hL_i, hR_i⟩ := ih (le_of_lt hi_lt)
          have hstep := (htrace i hi_lt).2.2
          have hci_eq : beta w i = ⟪0, 0, π³₃ (beta w i)⟫ := by
            conv_lhs => rw [← pair_unpair₃ (beta w i), hs_i, hL_i]
          obtain ⟨R', hci1_eq, hR'_even⟩ :=
            step1_left_invariant (Or.inl h1) hci_eq hR_i hstep
          simp [hci1_eq, hR'_even]
      have ⟨hs_s, hL_s, hR_s⟩ := hinv steps (le_refl steps)
      have hct_eq : beta w steps = ⟪0, 0, π³₃ (beta w steps)⟫ := by
        conv_lhs => rw [← pair_unpair₃ (beta w steps), hs_s, hL_s]
      have h0 := isHalting1_forces_beta0 hct_eq hR_s hct_halt
      rw [h1] at h0
      norm_num at h0
    · -- Case tr0 = 2 (1LA): L = 0 and R % 2 = 0 by Σ₀-induction
      exfalso
      have hinv : ∀ i : V, i ≤ steps → π³₁ (beta w i) = 0 ∧ π³₂ (beta w i) = 0 ∧ π³₃ (beta w i) % 2 = 0 := by
        intro i
        induction i using ISigma0.succ_induction with
        | hP => definability
        | zero =>
          intro _
          simp [hc0]
        | succ i ih =>
          intro hi1
          have hi_lt : i < steps := lt_of_lt_of_le (by simp) hi1
          have ⟨hs_i, hL_i, hR_i⟩ := ih (le_of_lt hi_lt)
          have hstep := (htrace i hi_lt).2.2
          have hci_eq : beta w i = ⟪0, 0, π³₃ (beta w i)⟫ := by
            conv_lhs => rw [← pair_unpair₃ (beta w i), hs_i, hL_i]
          obtain ⟨R', hci1_eq, hR'_even⟩ :=
            step1_left_invariant (Or.inr h2) hci_eq hR_i hstep
          simp [hci1_eq, hR'_even]
      have ⟨hs_s, hL_s, hR_s⟩ := hinv steps (le_refl steps)
      have hct_eq : beta w steps = ⟪0, 0, π³₃ (beta w steps)⟫ := by
        conv_lhs => rw [← pair_unpair₃ (beta w steps), hs_s, hL_s]
      have h0 := isHalting1_forces_beta0 hct_eq hR_s hct_halt
      rw [h2] at h0
      norm_num at h0
    · -- Case tr0 = 3 (0RA): s = 0 and R = 0 by Σ₀-induction
      exfalso
      have hinv : ∀ i : V, i ≤ steps → π³₁ (beta w i) = 0 ∧ π³₃ (beta w i) = 0 := by
        intro i
        induction i using ISigma0.succ_induction with
        | hP => definability
        | zero =>
          intro _
          simp [hc0]
        | succ i ih =>
          intro hi1
          have hi_lt : i < steps := lt_of_lt_of_le (by simp) hi1
          have ⟨hs_i, hR_i⟩ := ih (le_of_lt hi_lt)
          have hstep := (htrace i hi_lt).2.2
          have hci_eq : beta w i = ⟪0, π³₂ (beta w i), 0⟫ := by
            conv_lhs => rw [← pair_unpair₃ (beta w i), hs_i, hR_i]
          obtain ⟨L', hci1_eq⟩ := step1_right_invariant (Or.inl h3) hci_eq hstep
          simp [hci1_eq]
      have ⟨hs_s, hR_s⟩ := hinv steps (le_refl steps)
      have hct_eq : beta w steps = ⟪0, π³₂ (beta w steps), 0⟫ := by
        conv_lhs => rw [← pair_unpair₃ (beta w steps), hs_s, hR_s]
      have h0 := isHalting1_forces_beta0 hct_eq (by simp) hct_halt
      rw [h3] at h0
      norm_num at h0
    · -- Case tr0 = 4 (1RA): s = 0 and R = 0 by Σ₀-induction
      exfalso
      have hinv : ∀ i : V, i ≤ steps → π³₁ (beta w i) = 0 ∧ π³₃ (beta w i) = 0 := by
        intro i
        induction i using ISigma0.succ_induction with
        | hP => definability
        | zero =>
          intro _
          simp [hc0]
        | succ i ih =>
          intro hi1
          have hi_lt : i < steps := lt_of_lt_of_le (by simp) hi1
          have ⟨hs_i, hR_i⟩ := ih (le_of_lt hi_lt)
          have hstep := (htrace i hi_lt).2.2
          have hci_eq : beta w i = ⟪0, π³₂ (beta w i), 0⟫ := by
            conv_lhs => rw [← pair_unpair₃ (beta w i), hs_i, hR_i]
          obtain ⟨L', hci1_eq⟩ := step1_right_invariant (Or.inr h4) hci_eq hstep
          simp [hci1_eq]
      have ⟨hs_s, hR_s⟩ := hinv steps (le_refl steps)
      have hct_eq : beta w steps = ⟪0, π³₂ (beta w steps), 0⟫ := by
        conv_lhs => rw [← pair_unpair₃ (beta w steps), hs_s, hR_s]
      have h0 := isHalting1_forces_beta0 hct_eq (by simp) hct_halt
      rw [h4] at h0
      norm_num at h0

end Model

/-- Bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(1) = 1`. -/
theorem ISigma0_proves_BB1 : 𝗜𝚺₀ ⊢ BBStatement 1 1 :=
  Arithmetic.complete.{0} 𝗜𝚺₀ _ fun M _ _ ↦ models_BB1 (V := M)

/-- Bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) determines `BB(1)`. -/
theorem ISigma0_determines_BB1 : DeterminesBB 𝗜𝚺₀ 1 :=
  ⟨1, ISigma0_proves_BB1⟩

end BeaverFoundations
