import BeaverFoundations.Statement
import Foundation.FirstOrder.Arithmetic.Basic.Model

/-!
# Generic Turing Machine Semantics in Models of `𝗜𝚺₀`

This file provides reusable semantic wrappers and foundational lemmas for `n`-state,
`m`-symbol Turing machines inside any model `V` of `𝗜𝚺₀` (`IΔ₀`):

- `beta`, `IsTM`, `TapeStep`, `Step`, `IsHalted`, `IsValidTrace`, `HaltsAt` matching
  `BeaverFoundations/Statement.lean`.
- `TraceRun`: a `t`-step halting execution represented by any `𝚺ᴬ₀`-definable,
  polynomially bounded function `cfg : V → V` (allowing mirror and state-permutation
  symmetries in pure `𝗜𝚺₀` without constructing new β-encoded traces).
- Determinism of `Step`, `NoHaltTransition`, `mirror` symmetry, and `statePerm` symmetry.
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Computable Lean representations (used by deciders and TNF) -/

/-- A concrete transition `(out, dir, nextState)` for an `n`-state, `m`-symbol TM.
    `dir = 0` is Left, `dir = 1` is Right; `nextState = n` is Halt. -/
structure Trans (n m : ℕ) where
  out : Fin m
  dir : Fin 2
  nxt : Fin (n + 1)
  deriving DecidableEq, Repr

/-- A partial `n`-state, `m`-symbol Turing machine (`none` = undefined transition). -/
abbrev PartialTM (n m : ℕ) := Fin n → Fin m → Option (Trans n m)

/-- A concrete tape configuration `(state, L, R)` in `ℕ`. -/
structure Cfg where
  s : ℕ
  L : ℕ
  R : ℕ
  deriving DecidableEq, Repr

/-- Single base-`m` tape update on concrete `ℕ` half-tapes. -/
def tapeStepNat (m : ℕ) (dir out L R : ℕ) : ℕ × ℕ :=
  if dir = 0 then
    (L / m, L % m + m * out + m * m * (R / m))
  else
    (m * L + out, R / m)

/-- Single step of a partial TM on a concrete `Cfg`.
    Returns `none` if already halted (`s ≥ n`) or if the transition is undefined. -/
def stepPartial {n m : ℕ} (ptm : PartialTM n m) (c : Cfg) : Option Cfg :=
  if hs : c.s < n then
    if hm : 0 < m then
      let r : Fin m := ⟨c.R % m, Nat.mod_lt _ hm⟩
      match ptm ⟨c.s, hs⟩ r with
      | none => none
      | some tr =>
        let (L', R') := tapeStepNat m tr.dir.val tr.out.val c.L c.R
        some ⟨tr.nxt.val, L', R'⟩
    else none
  else none

/-- Mirror a transition (flip Left ↔ Right). -/
def Trans.mirror {n m : ℕ} (tr : Trans n m) : Trans n m :=
  ⟨tr.out, ⟨1 - tr.dir.val, by omega⟩, tr.nxt⟩

/-- Mirror a partial TM (flip all move directions). -/
def PartialTM.mirror {n m : ℕ} (ptm : PartialTM n m) : PartialTM n m :=
  fun s r ↦ (ptm s r).map Trans.mirror

/-- Relabel active states of a transition by a permutation `σ` (keeping Halt state `n` fixed). -/
def Trans.permState {n m : ℕ} (σ : Equiv.Perm (Fin n)) (tr : Trans n m) : Trans n m :=
  ⟨tr.out, tr.dir,
    if h : tr.nxt.val < n then ⟨(σ ⟨tr.nxt.val, h⟩).val, by omega⟩ else ⟨n, by omega⟩⟩

/-- Relabel active states of a partial TM by a permutation `σ`. -/
def PartialTM.permState {n m : ℕ} (σ : Equiv.Perm (Fin n)) (ptm : PartialTM n m) : PartialTM n m :=
  fun s r ↦ (ptm (σ.symm s) r).map (Trans.permState σ)

/-! ### Semantic interpretation inside any model `V ⊧* 𝗜𝚺₀` -/

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

noncomputable def beta (c d i : V) : V :=
  c % (1 + (i + 1) * d)

instance beta_defined : 𝚺ᴬ₀-Function₃[V] beta via betaDef :=
  .mk fun v ↦ by simp [betaDef, beta]

instance beta_definable : 𝚺ᴬ₀-Function₃[V] beta :=
  beta_defined.to_definable₀

instance beta_bounded : Bounded₃ (beta : V → V → V → V) :=
  ⟨#0, fun v ↦ by
    simp only [beta, Semiterm.val_bvar]
    have hdm := div_add_mod (v 0) (1 + (v 2 + 1) * v 1)
    conv_rhs => rw [← hdm]
    simp⟩

instance pair₃_defined : 𝚺ᴬ₀-Function₃[V] (fun a b c : V ↦ ⟪a, b, c⟫) via pair₃Def :=
  .mk fun v ↦ by
    simp [pair₃Def]
    intro h
    rw [h]
    exact le_pair_right _ _

lemma nat_lt {a b : ℕ} (h : a < b) : (a : V) < (b : V) := by
  exact_mod_cast h

lemma nat_le {a b : ℕ} (h : a ≤ b) : (a : V) ≤ (b : V) := by
  exact_mod_cast h

lemma nat_cast_ne {a b : ℕ} (h : a ≠ b) : (a : V) ≠ (b : V) := by
  exact_mod_cast h

lemma pair_zero_zero : (⟪0, 0⟫ : V) = 0 := by
  simp [pair]

lemma rem_eq_of_eq {a b q r : V} (hr : r < b) (h : a = b * q + r) :
    a % b = r := by
  rw [h]
  have hdiv : (b * q + r) / b = q := div_mul_add' q b hr
  have hdm := div_add_mod (b * q + r) b
  rw [hdiv] at hdm
  exact add_left_cancel hdm

lemma div_eq_of_eq {a b q r : V} (hr : r < b) (h : a = b * q + r) :
    a / b = q := by
  rw [h]
  exact div_mul_add' q b hr

lemma lt_two_cases {x : V} (hx : x < 2) : x = 0 ∨ x = 1 := by
  rcases zero_or_succ x with rfl | ⟨y, rfl⟩
  · exact Or.inl rfl
  · have hy : y < 1 := by
      have h2 : (2 : V) = 1 + 1 := one_add_one_eq_two.symm
      rw [h2] at hx
      exact lt_of_add_lt_add_right hx
    exact Or.inr (by simp [lt_one_iff_eq_zero.mp hy])

lemma lt_nat_exists {k : ℕ} {x : V} (hx : x < (k : V)) : ∃ j : Fin k, x = (j.val : V) := by
  induction k generalizing x with
  | zero =>
    simp at hx
  | succ k ih =>
    rcases zero_or_succ x with rfl | ⟨y, rfl⟩
    · exact ⟨⟨0, Nat.zero_lt_succ k⟩, by simp⟩
    · have hy : y < (k : V) := by
        have hk : ((k + 1 : ℕ) : V) = (k : V) + 1 := by push_cast; rfl
        rw [hk] at hx
        exact lt_of_add_lt_add_right hx
      obtain ⟨j, hj⟩ := ih hy
      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, by push_cast; rw [hj]⟩

def IsTM (n m : ℕ) (mc md : V) : Prop :=
  ∀ idx < ((n * m : ℕ) : V), beta mc md idx ≤ mc ∧
    ∃ out < (m : V), ∃ dir < (2 : V), ∃ s' < ((n + 1 : ℕ) : V),
      beta mc md idx = ⟪out, dir, s'⟫

instance isTM_defined (n m : ℕ) : 𝚺ᴬ₀-Relation[V] (IsTM n m) via (isTMDef n m) :=
  .mk fun v ↦ by
    simp [isTMDef, IsTM]

def TapeStep (m : ℕ) (dir out L R L' R' : V) : Prop :=
  (dir = 0 ∧
    (∃ l < (m : V), L = (m : V) * L' + l ∧
      ∃ r < (m : V), ∃ rhi ≤ R, R = (m : V) * rhi + r ∧
      R' = l + (m : V) * out + ((m * m : ℕ) : V) * rhi)) ∨
  (dir = 1 ∧ L' = (m : V) * L + out ∧ ∃ r < (m : V), R = (m : V) * R' + r)

instance tapeStep_defined (m : ℕ) :
    Bounding.HierarchySymbol.Defined (fun v : Fin 6 → V ↦
      TapeStep m (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (tapeStepDef m) :=
  .mk fun v ↦ by
    simp [tapeStepDef, TapeStep]

def Step (n m : ℕ) (mc md c c' : V) : Prop :=
  ∃ s < (n : V), ∃ L ≤ c, ∃ R ≤ c, c = ⟪s, L, R⟫ ∧
  ∃ s' < ((n + 1 : ℕ) : V), ∃ L' ≤ c', ∃ R' ≤ c', c' = ⟪s', L', R'⟫ ∧
  ∃ r < (m : V), ∃ rhi ≤ R, R = (m : V) * rhi + r ∧
  ∃ out < (m : V), ∃ dir < (2 : V),
    beta mc md ((m : V) * s + r) ≤ mc ∧ beta mc md ((m : V) * s + r) = ⟪out, dir, s'⟫ ∧
    TapeStep m dir out L R L' R'

instance step_defined (n m : ℕ) : 𝚺ᴬ₀-Relation₄[V] (Step n m) via (stepDef n m) :=
  .mk fun v ↦ by
    simp [stepDef, Step, (tapeStep_defined m).iff]

def IsHalted (n : ℕ) (c : V) : Prop :=
  ∃ L ≤ c, ∃ R ≤ c, c = ⟪(n : V), L, R⟫

instance isHalted_defined (n : ℕ) : 𝚺ᴬ₀-Predicate[V] (IsHalted n) via (isHaltedDef n) :=
  .mk fun v ↦ by
    simp [isHaltedDef, IsHalted]

def IsValidTrace (n m : ℕ) (mc md t wc wd : V) : Prop :=
  (beta wc wd 0 ≤ wc ∧ beta wc wd 0 = ⟪0, 0, 0⟫) ∧
  (∀ i < t, beta wc wd i ≤ wc ∧ beta wc wd (i + 1) ≤ wc ∧
    Step n m mc md (beta wc wd i) (beta wc wd (i + 1)))

instance isValidTrace_defined (n m : ℕ) :
    Bounding.HierarchySymbol.Defined (fun v : Fin 5 → V ↦
      IsValidTrace n m (v 0) (v 1) (v 2) (v 3) (v 4)) (isValidTraceDef n m) :=
  .mk fun v ↦ by
    simp [isValidTraceDef, IsValidTrace]
    intro _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [← h2], h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [← h2], h2.symm⟩

def HaltsAt (n m : ℕ) (mc md t : V) : Prop :=
  ∃ wc, ∃ wd, IsValidTrace n m mc md t wc wd ∧
    beta wc wd t ≤ wc ∧ IsHalted n (beta wc wd t)

instance haltsAt_defined (n m : ℕ) : 𝚺ᴬ₁-Relation₃[V] (HaltsAt n m) via (haltsAtDef n m) :=
  .mk fun v ↦ by
    simp [haltsAtDef, HaltsAt, (isValidTrace_defined n m).iff]

/-! ### Determinism & concrete execution -/

lemma tapeStep_eq {m : ℕ} {dir out L R L' R' : V}
    (h : TapeStep m dir out L R L' R') :
    (dir = 0 ∧ L' = L / (m : V) ∧
      R' = L % (m : V) + (m : V) * out + ((m * m : ℕ) : V) * (R / (m : V))) ∨
    (dir = 1 ∧ L' = (m : V) * L + out ∧ R' = R / (m : V)) := by
  rcases h with ⟨rfl, l, hl, hL, r, hr, rhi, _, hR, hR'⟩ | ⟨rfl, hL', r, hr, hR⟩
  · left
    refine ⟨rfl, (div_eq_of_eq hl hL).symm, ?_⟩
    rw [hR', rem_eq_of_eq hl hL, div_eq_of_eq hr hR]
  · right
    exact ⟨rfl, hL', (div_eq_of_eq hr hR).symm⟩

lemma step_unique {n m : ℕ} {mc md c c₁ c₂ : V}
    (h₁ : Step n m mc md c c₁) (h₂ : Step n m mc md c c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨s₁, _, L₁, _, R₁, _, hc₁, s₁', _, L₁', _, R₁', _, hc₁',
    r₁, hr₁, rhi₁, _, hR₁, out₁, _, dir₁, _, _, htr₁, htape₁⟩
  rcases h₂ with ⟨s₂, _, L₂, _, R₂, _, hc₂, s₂', _, L₂', _, R₂', _, hc₂',
    r₂, hr₂, rhi₂, _, hR₂, out₂, _, dir₂, _, _, htr₂, htape₂⟩
  rw [hc₁] at hc₂
  have hs : s₁ = s₂ := (pair_ext_iff.mp hc₂).1
  have hL : L₁ = L₂ := (pair_ext_iff.mp (pair_ext_iff.mp hc₂).2).1
  have hR : R₁ = R₂ := (pair_ext_iff.mp (pair_ext_iff.mp hc₂).2).2
  subst hs; subst hL; subst hR
  have hr : r₁ = r₂ := by
    rw [← rem_eq_of_eq hr₁ hR₁, rem_eq_of_eq hr₂ hR₂]
  subst hr
  rw [htr₁] at htr₂
  have hout : out₁ = out₂ := (pair_ext_iff.mp htr₂).1
  have hdir : dir₁ = dir₂ := (pair_ext_iff.mp (pair_ext_iff.mp htr₂).2).1
  have hs' : s₁' = s₂' := (pair_ext_iff.mp (pair_ext_iff.mp htr₂).2).2
  subst hout; subst hdir; subst hs'
  rcases tapeStep_eq htape₁ with ⟨rfl, hL₁', hR₁'⟩ | ⟨rfl, hL₁', hR₁'⟩
  · rcases tapeStep_eq htape₂ with ⟨_, hL₂', hR₂'⟩ | ⟨h01, _⟩
    · rw [hc₁', hc₂', hL₁', hL₂', hR₁', hR₂']
    · exfalso; norm_num at h01
  · rcases tapeStep_eq htape₂ with ⟨h10, _⟩ | ⟨_, hL₂', hR₂'⟩
    · exfalso; norm_num at h10
    · rw [hc₁', hc₂', hL₁', hL₂', hR₁', hR₂']

/-- Encode a concrete `Cfg` into the model `V`. -/
noncomputable def encodeCfg (c : Cfg) : V :=
  ⟪(c.s : V), (c.L : V), (c.R : V)⟫

/-- A model TM `(mc, md)` matches a concrete partial TM `ptm` if every defined entry of
    `ptm` agrees with `beta mc md`. -/
def Matches {n m : ℕ} (mc md : V) (ptm : PartialTM n m) : Prop :=
  ∀ (s : Fin n) (r : Fin m) (tr : Trans n m),
    ptm s r = some tr →
      beta mc md (((m * s.val + r.val : ℕ) : V)) =
        ⟪(tr.out.val : V), (tr.dir.val : V), (tr.nxt.val : V)⟫

lemma step_of_stepPartial {n m : ℕ} {mc md : V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) {c c' : Cfg}
    (hstep_nat : stepPartial ptm c = some c')
    {c_next : V} (hstep_V : Step n m mc md (encodeCfg c) c_next) :
    c_next = encodeCfg c' := by
  unfold stepPartial at hstep_nat
  split_ifs at hstep_nat with hs hm
  · cases htr_eq : ptm ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ with
    | none => simp [htr_eq] at hstep_nat
    | some tr =>
      simp only [htr_eq, Option.some.injEq] at hstep_nat
      have hbeta := hmatch ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ tr htr_eq
      have hstep_exact : Step n m mc md (encodeCfg c) (encodeCfg c') := by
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
        refine ⟨(c.s : V), nat_lt hs, (c.L : V), ?_, (c.R : V), ?_, rfl,
          (tr.nxt.val : V), nat_lt tr.nxt.isLt, (c'.L : V), ?_, (c'.R : V), ?_, ?_,
          ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm),
          ((c.R / m : ℕ) : V), nat_le (Nat.div_le_self _ _), hR_eq,
          (tr.out.val : V), nat_lt tr.out.isLt,
          (tr.dir.val : V), nat_lt tr.dir.isLt,
          hble, by rw [hidx, hbeta], ?_⟩
        · exact le_trans (le_pair_left _ _) (le_pair_right _ _)
        · exact le_trans (le_pair_right _ _) (le_pair_right _ _)
        · exact le_trans (le_pair_left _ _) (le_pair_right _ _)
        · exact le_trans (le_pair_right _ _) (le_pair_right _ _)
        · rw [← hstep_nat]; rfl
        · rw [← hstep_nat]
          unfold tapeStepNat
          rcases show tr.dir.val = 0 ∨ tr.dir.val = 1 by omega with hdir0 | hdir1
          · simp only [hdir0, ↓reduceIte]
            left
            refine ⟨by simp, ((c.L % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm), hL_eq,
              ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm),
              ((c.R / m : ℕ) : V), nat_le (Nat.div_le_self _ _), hR_eq, ?_⟩
            push_cast; rfl
          · simp only [hdir1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
            right
            refine ⟨by simp, by push_cast; rfl,
              ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm), hR_eq⟩
      exact step_unique hstep_V hstep_exact

lemma not_step_of_halted {n m : ℕ} {mc md c c' : V}
    (hh : IsHalted n c) (hstep : Step n m mc md c c') : False := by
  rcases hh with ⟨L, _, R, _, hc⟩
  rcases hstep with ⟨s, hs, L', _, R', _, hc', _⟩
  rw [hc] at hc'
  have : (n : V) = s := (pair_ext_iff.mp hc').1
  rw [← this] at hs
  exact _root_.lt_irrefl _ hs

/-! ### Abstract `TraceRun` for symmetry-preserving deciders in `𝗜𝚺₀` -/

/-- A `t`-step halting execution of a TM `M` represented by a `𝚺ᴬ₀`-definable,
    polynomially bounded function `cfg : V → V`. -/
structure TraceRun (n m : ℕ) (mc md t : V) (cfg : V → V) : Prop where
  def_cfg : 𝚺ᴬ₀-Function₁[V] cfg
  bdd_cfg : Bounded₁ cfg
  init : cfg 0 = ⟪0, 0, 0⟫
  steps : ∀ i < t, Step n m mc md (cfg i) (cfg (i + 1))
  halted : IsHalted n (cfg t)

lemma traceRun_of_haltsAt {n m : ℕ} {mc md t : V} (h : HaltsAt n m mc md t) :
    ∃ cfg : V → V, TraceRun n m mc md t cfg := by
  rcases h with ⟨wc, wd, ⟨⟨_, hc0⟩, htrace⟩, _, hhalt⟩
  refine ⟨fun i ↦ beta wc wd i, ?_, ?_, hc0, fun i hi ↦ (htrace i hi).2.2, hhalt⟩
  · definability
  · exact ⟨Semiterm.fvar wc, fun v ↦ by
      simp only [beta, Semiterm.val_fvar, id_eq]
      have hdm := div_add_mod wc (1 + (v 0 + 1) * wd)
      conv_rhs => rw [← hdm]
      simp⟩

/-- If `n ≥ 1` and every transition of `(mc, md)` has `s' < n`, then `(mc, md)` cannot halt. -/
lemma no_halt_of_all_nonhalting {n m : ℕ} (hn : 0 < n) {mc md t : V} {cfg : V → V}
    (hrun : TraceRun n m mc md t cfg)
    (hnonhalt : ∀ (s : Fin n) (r : Fin m),
      ∃ out < (m : V), ∃ dir < (2 : V), ∃ s' < (n : V),
        beta mc md (((m * s.val + r.val : ℕ) : V)) = ⟪out, dir, s'⟫) :
    False := by
  have : 𝚺ᴬ₀-Function₁[V] cfg := hrun.def_cfg
  have : Bounded₁ cfg := hrun.bdd_cfg
  have hinv : ∀ i : V, i ≤ t → π³₁ (cfg i) < (n : V) := by
    intro i
    induction i using ISigma0.succ_induction with
    | hP => definability
    | zero =>
      intro _
      rw [hrun.init]
      simp only [pi₁_pair]
      exact nat_lt hn
    | succ i ih =>
      intro hi1
      have hi_lt : i < t := lt_of_lt_of_le (by simp) hi1
      rcases hrun.steps i hi_lt with ⟨s, hs, L, _, R, _, hc, s', _, L', _, R', _, hc',
        r, hr, _, _, _, out, _, dir, _, _, hbeta, _⟩
      obtain ⟨si, rfl⟩ := lt_nat_exists hs
      obtain ⟨ri, rfl⟩ := lt_nat_exists hr
      obtain ⟨out', _, dir', _, s'', hs'', hbeta'⟩ := hnonhalt si ri
      have hidx : ((m : V) * (si.val : V) + (ri.val : V)) =
          ((m * si.val + ri.val : ℕ) : V) := by push_cast; rfl
      rw [hidx, hbeta'] at hbeta
      have hs'eq : s'' = s' := (pair_ext_iff.mp (pair_ext_iff.mp hbeta).2).2
      rw [hc', pi₁_pair, ← hs'eq]
      exact hs''
  rcases hrun.halted with ⟨L, _, R, _, hc⟩
  have hlt := hinv t (le_refl t)
  rw [hc, pi₁_pair] at hlt
  exact _root_.lt_irrefl _ hlt

end Model

end BeaverFoundations
