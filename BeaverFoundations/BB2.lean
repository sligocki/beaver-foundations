import BeaverFoundations.TNF

/-!
# Proof of `𝗜𝚺₀ ⊢ BBStatement 2 2 6`

This file proves that bounded induction (`𝗜𝚺₀`, i.e., `IΔ₀`) proves `BB(2, 2) = 6`
(and hence `DeterminesBB 𝗜𝚺₀ 2 2`):
- **Lower bound:** The 2-state, 2-symbol champion `1RB1LB_1LA1RZ` halts in 6 steps,
  witnessed by concrete β-encodings `(mc, md)` and `(wc, wd)`.
- **Upper bound:** Verified automatically in `𝗜𝚺₀` by `decideTNF_sound` using Tree Normal
  Form with last-undefined-transition pruning and Loops (Cycler + Right/Left Translated Cycler).
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Generic concrete lower-bound witness verification -/

private def pairNat (a b : ℕ) : ℕ :=
  if a < b then b * b + a else a * a + a + b

private def pair3Nat (a b c : ℕ) : ℕ :=
  pairNat a (pairNat b c)

private def betaNat (c d i : ℕ) : ℕ :=
  c % (1 + (i + 1) * d)

private def checkLowerBound (n m k mc md wc wd : ℕ) (ptm : PartialTM n m) : Bool :=
  (List.finRange n).all (fun s ↦
    (List.finRange m).all fun r ↦
      match ptm s r with
      | none => false
      | some tr =>
        betaNat mc md (m * s.val + r.val) == pair3Nat tr.out.val tr.dir.val tr.nxt.val) &&
  (betaNat wc wd 0 == pair3Nat 0 0 0) &&
  ((List.range k).all fun i ↦
    match runPartial ptm ⟨0, 0, 0⟩ i, runPartial ptm ⟨0, 0, 0⟩ (i + 1) with
    | some ci, some ci1 =>
      betaNat wc wd i == pair3Nat ci.s ci.L ci.R &&
      betaNat wc wd (i + 1) == pair3Nat ci1.s ci1.L ci1.R
    | _, _ => false) &&
  (match runPartial ptm ⟨0, 0, 0⟩ k with
   | some ck => ck.s == n && betaNat wc wd k == pair3Nat ck.s ck.L ck.R
   | none => false)

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma pair_nat_cast (a b : ℕ) :
    (⟪(a : V), (b : V)⟫ : V) = ((pairNat a b : ℕ) : V) := by
  unfold pair pairNat
  by_cases h : a < b
  · have hV : (a : V) < (b : V) := nat_lt h
    simp only [h, hV, ↓reduceIte]
    push_cast; rfl
  · have hV : ¬ (a : V) < (b : V) := fun hlt ↦ h (by exact_mod_cast hlt)
    simp only [h, hV, ↓reduceIte]
    push_cast; rfl

private lemma pair3_nat_cast (a b c : ℕ) :
    (⟪(a : V), (b : V), (c : V)⟫ : V) = ((pair3Nat a b c : ℕ) : V) := by
  unfold pair3Nat
  rw [pair_nat_cast b c, pair_nat_cast a (pairNat b c)]

private lemma beta_nat_cast (c d i : ℕ) :
    beta (c : V) (d : V) (i : V) = ((betaNat c d i : ℕ) : V) := by
  unfold beta betaNat
  have hmod_pos : 0 < 1 + (i + 1) * d := by omega
  have hdm : (c : V) = (1 + ((i : V) + 1) * (d : V)) * ((c / (1 + (i + 1) * d) : ℕ) : V) +
      ((c % (1 + (i + 1) * d) : ℕ) : V) := by
    exact_mod_cast (Nat.div_add_mod c (1 + (i + 1) * d)).symm
  have hlt : ((c % (1 + (i + 1) * d) : ℕ) : V) < 1 + ((i : V) + 1) * (d : V) := by
    exact_mod_cast Nat.mod_lt c hmod_pos
  exact rem_eq_of_eq hlt hdm

private lemma step_of_stepPartial_direct {n m : ℕ} {mc md : V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) {c c' : Cfg}
    (hstep_nat : stepPartial ptm c = some c') :
    Step n m mc md (encodeCfg c) (encodeCfg c') := by
  unfold stepPartial at hstep_nat
  by_cases hs : c.s < n
  swap; · simp [hs] at hstep_nat
  by_cases hm : 0 < m
  swap; · simp [hs, hm] at hstep_nat
  simp only [hs, hm, ↓reduceDIte] at hstep_nat
  cases htr_eq : ptm ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ with
  | none => simp [htr_eq] at hstep_nat
  | some tr =>
    simp only [htr_eq, Option.some.injEq] at hstep_nat
    have hbeta := hmatch ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ tr htr_eq
    have hR_eq : (c.R : V) = (m : V) * ((c.R / m : ℕ) : V) + ((c.R % m : ℕ) : V) := by
      exact_mod_cast (Nat.div_add_mod c.R m).symm
    have hL_eq : (c.L : V) = (m : V) * ((c.L / m : ℕ) : V) + ((c.L % m : ℕ) : V) := by
      exact_mod_cast (Nat.div_add_mod c.L m).symm
    have hidx : ((m : V) * (c.s : V) + ((c.R % m : ℕ) : V)) =
        ((m * c.s + c.R % m : ℕ) : V) := by push_cast; rfl
    have hble : beta mc md ((m : V) * (c.s : V) + ((c.R % m : ℕ) : V)) ≤ mc := by
      unfold beta
      have hdm := div_add_mod mc (1 + ((m : V) * (c.s : V) + ((c.R % m : ℕ) : V) + 1) * md)
      conv_rhs => rw [← hdm]
      simp
    refine ⟨(c.s : V), nat_lt hs,
      (c.L : V), le_trans (le_pair_left _ _) (le_pair_right _ _),
      (c.R : V), le_trans (le_pair_right _ _) (le_pair_right _ _), rfl,
      (tr.nxt.val : V), nat_lt tr.nxt.isLt,
      (c'.L : V), le_trans (le_pair_left _ _) (le_pair_right _ _),
      (c'.R : V), le_trans (le_pair_right _ _) (le_pair_right _ _),
      by rw [← hstep_nat]; rfl,
      ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm),
      ((c.R / m : ℕ) : V), nat_le (Nat.div_le_self _ _), hR_eq,
      (tr.out.val : V), nat_lt tr.out.isLt,
      (tr.dir.val : V), nat_lt tr.dir.isLt,
      hble, by rw [hidx, hbeta], ?_⟩
    rw [← hstep_nat]
    unfold tapeStepNat
    rcases show tr.dir.val = 0 ∨ tr.dir.val = 1 by omega with hdir0 | hdir1
    · simp only [hdir0, ↓reduceIte]
      left
      refine ⟨by simp, ((c.L % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm), hL_eq,
        ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm),
        ((c.R / m : ℕ) : V), nat_le (Nat.div_le_self _ _), hR_eq, by push_cast; rfl⟩
    · simp only [hdir1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      right
      exact ⟨by simp, by push_cast; rfl, ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm), hR_eq⟩

private lemma lowerBound_sound {n m k mc md wc wd : ℕ} (hm : 0 < m) (ptm : PartialTM n m)
    (hcheck : checkLowerBound n m k mc md wc wd ptm = true) :
    IsTM n m (mc : V) (md : V) ∧ HaltsAt n m (mc : V) (md : V) (k : V) := by
  unfold checkLowerBound at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
    List.mem_range, true_implies] at hcheck
  rcases hcheck with ⟨⟨⟨htm_ok, hc0_ok⟩, hsteps_ok⟩, hhalt_ok⟩
  have hmatch : Matches (mc : V) (md : V) ptm := by
    intro s r tr htr
    have h := htm_ok s r
    simp only [htr, beq_iff_eq] at h
    rw [beta_nat_cast, h, ← pair3_nat_cast]
  constructor
  · intro idx hidx
    obtain ⟨j, rfl⟩ := lt_nat_exists hidx
    have hj_lt : j.val < m * n := lt_of_lt_of_eq j.isLt (Nat.mul_comm n m)
    have hs_lt : j.val / m < n := Nat.div_lt_of_lt_mul hj_lt
    have hr_lt : j.val % m < m := Nat.mod_lt _ hm
    have h := htm_ok ⟨j.val / m, hs_lt⟩ ⟨j.val % m, hr_lt⟩
    cases htr : ptm ⟨j.val / m, hs_lt⟩ ⟨j.val % m, hr_lt⟩ with
    | none => simp [htr] at h
    | some tr =>
      simp only [htr, beq_iff_eq] at h
      have hj_eq : m * (j.val / m) + j.val % m = j.val := Nat.div_add_mod j.val m
      rw [hj_eq] at h
      refine ⟨by rw [beta_nat_cast]; exact nat_le (Nat.mod_le _ _),
        (tr.out.val : V), nat_lt tr.out.isLt,
        (tr.dir.val : V), nat_lt tr.dir.isLt,
        (tr.nxt.val : V), nat_lt tr.nxt.isLt,
        by rw [beta_nat_cast, h, ← pair3_nat_cast]⟩
  · refine ⟨(wc : V), (wd : V), ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [show (0 : V) = ((0 : ℕ) : V) by rfl, beta_nat_cast]
      exact nat_le (Nat.mod_le _ _)
    · rw [show (0 : V) = ((0 : ℕ) : V) by rfl, beta_nat_cast, hc0_ok, ← pair3_nat_cast]
    · intro i hi
      obtain ⟨j, rfl⟩ := lt_nat_exists hi
      have hj := hsteps_ok j.val j.isLt
      cases hrun_j : runPartial ptm ⟨0, 0, 0⟩ j.val with
      | none => simp [hrun_j] at hj
      | some cj =>
        cases hrun_j1 : runPartial ptm ⟨0, 0, 0⟩ (j.val + 1) with
        | none => simp [hrun_j, hrun_j1] at hj
        | some cj1 =>
          simp only [hrun_j, hrun_j1, Bool.and_eq_true, beq_iff_eq] at hj
          rcases hj with ⟨hbj, hbj1⟩
          have hstep_nat : stepPartial ptm cj = some cj1 := by
            rw [runPartial_add, hrun_j] at hrun_j1
            simp only [Option.bind_some, runPartial] at hrun_j1
            cases hst : stepPartial ptm cj with
            | none => simp [hst] at hrun_j1
            | some c2 =>
              simp only [hst, Option.some.injEq] at hrun_j1
              rw [hrun_j1]
          have hstep_V := step_of_stepPartial_direct hmatch hstep_nat
          refine ⟨by rw [beta_nat_cast]; exact nat_le (Nat.mod_le _ _),
            by rw [show ((j.val : V) + 1) = ((j.val + 1 : ℕ) : V) by push_cast; rfl, beta_nat_cast]
               exact nat_le (Nat.mod_le _ _),
            ?_⟩
          rw [beta_nat_cast, hbj, ← pair3_nat_cast]
          rw [show ((j.val : V) + 1) = ((j.val + 1 : ℕ) : V) by push_cast; rfl,
            beta_nat_cast, hbj1, ← pair3_nat_cast]
          exact hstep_V
    · rw [beta_nat_cast]; exact nat_le (Nat.mod_le _ _)
    · cases hrun_k : runPartial ptm ⟨0, 0, 0⟩ k with
      | none => simp [hrun_k] at hhalt_ok
      | some ck =>
        simp only [hrun_k, Bool.and_eq_true, beq_iff_eq] at hhalt_ok
        rcases hhalt_ok with ⟨hcks, hbk⟩
        rw [beta_nat_cast, hbk, ← pair3_nat_cast, hcks]
        exact ⟨(ck.L : V), le_trans (le_pair_left _ _) (le_pair_right _ _),
               (ck.R : V), le_trans (le_pair_right _ _) (le_pair_right _ _), rfl⟩

/-! ### `BB(2, 2) = 6` in `𝗜𝚺₀` -/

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
