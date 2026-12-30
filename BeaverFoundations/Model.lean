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

/-- A total `n`-state, `m`-symbol Turing machine. -/
abbrev FullTM (n m : ℕ) := Fin n → Fin m → Trans n m

/-- Swap two state indices `a, b : Fin n` (involution). -/
def swapFin {n : ℕ} (a b s : Fin n) : Fin n :=
  if s = a then b else if s = b then a else s

/-- Swap two active states `a, b : Fin n` in a transition (keeping Halt state `n` fixed). -/
def Trans.swapState {n m : ℕ} (a b : Fin n) (tr : Trans n m) : Trans n m :=
  ⟨tr.out, tr.dir,
    if h : tr.nxt.val < n then ⟨(swapFin a b ⟨tr.nxt.val, h⟩).val, by omega⟩ else ⟨n, by omega⟩⟩

/-- Mirror a total TM (flip all move directions). -/
def FullTM.mirror {n m : ℕ} (M : FullTM n m) : FullTM n m :=
  fun s r ↦ (M s r).mirror

/-- Swap active states `a` and `b` in a total TM. -/
def FullTM.swapState {n m : ℕ} (a b : Fin n) (M : FullTM n m) : FullTM n m :=
  fun s r ↦ (M (swapFin a b s) r).swapState a b

/-- A total TM `M` matches a partial TM `ptm` if every defined entry of `ptm` agrees with `M`. -/
def MatchesM {n m : ℕ} (M : FullTM n m) (ptm : PartialTM n m) : Prop :=
  ∀ (s : Fin n) (r : Fin m) (tr : Trans n m), ptm s r = some tr → M s r = tr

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

/-! ### Standard-TM `TraceRunM` with Mirror and State-Swap Symmetries in `𝗜𝚺₀` -/

/-- One step of a concrete total TM `M : FullTM n m` inside a model `V ⊧* 𝗜𝚺₀`. -/
def StepM {n m : ℕ} (M : FullTM n m) (c c' : V) : Prop :=
  ∃ s : Fin n, ∃ L ≤ c, ∃ R ≤ c, c = ⟪(s.val : V), L, R⟫ ∧
  ∃ r : Fin m, ∃ rhi ≤ R, R = (m : V) * rhi + (r.val : V) ∧
  let tr := M s r
  ∃ L' ≤ c', ∃ R' ≤ c', c' = ⟪(tr.nxt.val : V), L', R'⟫ ∧
  TapeStep m (tr.dir.val : V) (tr.out.val : V) L R L' R'

/-- A `t`-step halting execution of a concrete total TM `M : FullTM n m` in `V ⊧* 𝗜𝚺₀`. -/
structure TraceRunM {n m : ℕ} (M : FullTM n m) (t : V) (cfg : V → V) : Prop where
  def_cfg : 𝚺ᴬ₀-Function₁[V] cfg
  bdd_cfg : Bounded₁ cfg
  init : cfg 0 = ⟪0, 0, 0⟫
  steps : ∀ i < t, StepM M (cfg i) (cfg (i + 1))
  halted : IsHalted n (cfg t)

lemma stepM_unique {n m : ℕ} {M : FullTM n m} {c c₁ c₂ : V}
    (h₁ : StepM M c c₁) (h₂ : StepM M c c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨s₁, L₁, _, R₁, _, hc₁, r₁, rhi₁, _, hR₁, L₁', _, R₁', _, hc₁', htape₁⟩
  rcases h₂ with ⟨s₂, L₂, _, R₂, _, hc₂, r₂, rhi₂, _, hR₂, L₂', _, R₂', _, hc₂', htape₂⟩
  rw [hc₁] at hc₂
  have hsV : (s₁.val : V) = (s₂.val : V) := (pair_ext_iff.mp hc₂).1
  have hs : s₁ = s₂ := Fin.ext (by exact_mod_cast hsV)
  have hL : L₁ = L₂ := (pair_ext_iff.mp (pair_ext_iff.mp hc₂).2).1
  have hR : R₁ = R₂ := (pair_ext_iff.mp (pair_ext_iff.mp hc₂).2).2
  subst hs; subst hL; subst hR
  have hrV : (r₁.val : V) = (r₂.val : V) := by
    rw [← rem_eq_of_eq (nat_lt r₁.isLt) hR₁, rem_eq_of_eq (nat_lt r₂.isLt) hR₂]
  have hr : r₁ = r₂ := Fin.ext (by exact_mod_cast hrV)
  subst hr
  rcases tapeStep_eq htape₁ with ⟨hdir1, hL₁', hR₁'⟩ | ⟨hdir1, hL₁', hR₁'⟩
  · rcases tapeStep_eq htape₂ with ⟨_, hL₂', hR₂'⟩ | ⟨hdir2, _⟩
    · rw [hc₁', hc₂', hL₁', hL₂', hR₁', hR₂']
    · exfalso; rw [hdir1] at hdir2; norm_num at hdir2
  · rcases tapeStep_eq htape₂ with ⟨hdir2, _⟩ | ⟨_, hL₂', hR₂'⟩
    · exfalso; rw [hdir1] at hdir2; norm_num at hdir2
    · rw [hc₁', hc₂', hL₁', hL₂', hR₁', hR₂']

lemma stepM_of_stepPartial {n m : ℕ} {M : FullTM n m} {ptm : PartialTM n m}
    (hmatch : MatchesM M ptm) {c c' : Cfg}
    (hstep_nat : stepPartial ptm c = some c')
    {c_next : V} (hstep_V : StepM M (encodeCfg c) c_next) :
    c_next = encodeCfg c' := by
  unfold stepPartial at hstep_nat
  split_ifs at hstep_nat with hs hm
  · cases htr_eq : ptm ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ with
    | none => simp [htr_eq] at hstep_nat
    | some tr =>
      simp only [htr_eq, Option.some.injEq] at hstep_nat
      have hM : M ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ = tr :=
        hmatch ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ tr htr_eq
      have hR_eq : (c.R : V) = (m : V) * ((c.R / m : ℕ) : V) + ((c.R % m : ℕ) : V) := by
        exact_mod_cast (Nat.div_add_mod c.R m).symm
      have hL_eq : (c.L : V) = (m : V) * ((c.L / m : ℕ) : V) + ((c.L % m : ℕ) : V) := by
        exact_mod_cast (Nat.div_add_mod c.L m).symm
      have hstep_exact : StepM M (encodeCfg (V := V) c) (encodeCfg (V := V) c') := by
        refine ⟨⟨c.s, hs⟩, (c.L : V), le_trans (le_pair_left _ _) (le_pair_right _ _),
          (c.R : V), le_trans (le_pair_right _ _) (le_pair_right _ _), rfl,
          ⟨c.R % m, Nat.mod_lt _ hm⟩, ((c.R / m : ℕ) : V), nat_le (Nat.div_le_self _ _), hR_eq,
          (c'.L : V), le_trans (le_pair_left _ _) (le_pair_right _ _),
          (c'.R : V), le_trans (le_pair_right _ _) (le_pair_right _ _), ?_, ?_⟩
        · rw [hM, ← hstep_nat]; rfl
        · rw [hM, ← hstep_nat]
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
      exact stepM_unique hstep_V hstep_exact

lemma not_stepM_of_halted {n m : ℕ} {M : FullTM n m} {c c' : V}
    (hh : IsHalted n c) (hstep : StepM M c c') : False := by
  rcases hh with ⟨L, _, R, _, hc⟩
  rcases hstep with ⟨s, L', _, R', _, hc', _⟩
  rw [hc] at hc'
  have hsn : (n : V) = (s.val : V) := (pair_ext_iff.mp hc').1
  have hlt : (s.val : V) < (n : V) := nat_lt s.isLt
  rw [← hsn] at hlt
  exact _root_.lt_irrefl _ hlt

/-- Extract a concrete `FullTM n m` and `TraceRunM` from `IsTM` and `HaltsAt`. -/
lemma traceRunM_of_haltsAt {n m : ℕ} {mc md t : V}
    (htm : IsTM n m mc md) (h : HaltsAt n m mc md t) :
    ∃ M : FullTM n m, ∃ cfg : V → V, TraceRunM M t cfg := by
  have hex : ∀ (s : Fin n) (r : Fin m), ∃ tr : Trans n m,
      beta mc md (((m * s.val + r.val : ℕ) : V)) =
        ⟪(tr.out.val : V), (tr.dir.val : V), (tr.nxt.val : V)⟫ := by
    intro s r
    have hidx_lt : ((m * s.val + r.val : ℕ) : V) < ((n * m : ℕ) : V) := by
      apply nat_lt
      have h1 : m * s.val + r.val < m * (s.val + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left r.isLt _
      have h2 : m * (s.val + 1) ≤ m * n := Nat.mul_le_mul_left m s.isLt
      rw [Nat.mul_comm n m]
      exact lt_of_lt_of_le h1 h2
    obtain ⟨_, outV, houtV, dirV, hdirV, s'V, hs'V, hbeta⟩ := htm _ hidx_lt
    obtain ⟨out, rfl⟩ := lt_nat_exists houtV
    obtain ⟨dir, rfl⟩ := lt_nat_exists hdirV
    obtain ⟨s', rfl⟩ := lt_nat_exists hs'V
    exact ⟨⟨out, dir, s'⟩, hbeta⟩
  choose M hM using hex
  obtain ⟨cfg, hrun⟩ := traceRun_of_haltsAt h
  refine ⟨M, cfg, hrun.def_cfg, hrun.bdd_cfg, hrun.init, ?_, hrun.halted⟩
  intro i hi
  rcases hrun.steps i hi with ⟨sV, hsV, L, hL, R, hR, hc, s'V, hs'V, L', hL', R', hR', hc',
    rV, hrV, rhi, hrhi, hR_eq, outV, houtV, dirV, hdirV, _, hbeta, htape⟩
  obtain ⟨s, rfl⟩ := lt_nat_exists hsV
  obtain ⟨r, rfl⟩ := lt_nat_exists hrV
  have hidx : ((m : V) * (s.val : V) + (r.val : V)) = ((m * s.val + r.val : ℕ) : V) := by
    push_cast; rfl
  rw [hidx, hM s r] at hbeta
  have hout : (M s r).out.val = outV := (pair_ext_iff.mp hbeta).1
  have hdir : (M s r).dir.val = dirV := (pair_ext_iff.mp (pair_ext_iff.mp hbeta).2).1
  have hs' : (M s r).nxt.val = s'V := (pair_ext_iff.mp (pair_ext_iff.mp hbeta).2).2
  refine ⟨s, L, hL, R, hR, hc, r, rhi, hrhi, hR_eq, L', hL', R', hR', ?_, ?_⟩
  · rw [hc', hs']
  · rw [hout, hdir]; exact htape

/-- If `n ≥ 1` and every transition of `M` is non-halting, then `M` cannot halt. -/
lemma no_halt_of_all_nonhaltingM {n m : ℕ} (hn : 0 < n) {M : FullTM n m} {t : V} {cfg : V → V}
    (hrun : TraceRunM M t cfg) (hnonhalt : ∀ (s : Fin n) (r : Fin m), (M s r).nxt.val < n) :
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
      rcases hrun.steps i hi_lt with ⟨s, L, _, R, _, _, r, _, _, _, L', _, R', _, hc', _⟩
      rw [hc', pi₁_pair]
      exact nat_lt (hnonhalt s r)
  rcases hrun.halted with ⟨L, _, R, _, hc⟩
  have hlt := hinv t (le_refl t)
  rw [hc, pi₁_pair] at hlt
  exact _root_.lt_irrefl _ hlt

/-! ### Mirror symmetry of `TraceRunM` in `𝗜𝚺₀` -/

/-- Mirror a tape configuration `(s, L, R) ↦ (s, R / m, R % m + m * L)`. -/
noncomputable def mirrorCfg (m : ℕ) (c : V) : V :=
  ⟪π³₁ c, π³₃ c / (m : V), π³₃ c % (m : V) + (m : V) * π³₂ c⟫

private lemma mirrorCfg_definable (m : ℕ) : 𝚺ᴬ₀-Function₁[V] (mirrorCfg m) := by
  unfold mirrorCfg
  definability

private lemma pair_le_bound {a b x y : V} (ha : a ≤ x) (hb : b ≤ y) :
    ⟪a, b⟫ ≤ (x + y + 1) * (x + y + 1) := by
  set z : V := x + y
  have haz : a ≤ z := le_trans ha le_self_add
  have hbz : b ≤ z := le_trans hb le_add_self
  have hz_sq : z * z + z + z ≤ (z + 1) * (z + 1) := by
    have h1 : (z + 1) * (z + 1) = z * z + z + z + 1 := by
      rw [add_mul, mul_add, mul_one, one_mul]; simp only [add_assoc]
    rw [h1]
    exact le_self_add
  unfold pair
  split_ifs with h
  · exact le_trans (add_le_add (mul_le_mul' hbz hbz) haz)
      (le_trans le_self_add hz_sq)
  · exact le_trans (add_le_add (add_le_add (mul_le_mul' haz haz) haz) hbz) hz_sq

private lemma mirrorCfg_bounded (m : ℕ) : Bounded₁ (mirrorCfg m : V → V) := by
  refine ⟨‘x. (x + (↑(m + 1) * x + x + 1) * (↑(m + 1) * x + x + 1) + 1) *
              (x + (↑(m + 1) * x + x + 1) * (↑(m + 1) * x + x + 1) + 1)’,
    fun v ↦ ?_⟩
  simp only [mirrorCfg]
  set c : V := v 0
  have h1 : π³₁ c ≤ c := pi₁_le_self c
  have h2 : π³₂ c ≤ c := le_trans (pi₁_le_self _) (pi₂_le_self _)
  have h3 : π³₃ c ≤ c := le_trans (pi₂_le_self _) (pi₂_le_self _)
  have hdiv : π³₃ c / (m : V) ≤ c := le_trans (div_le _ _) h3
  have hrem : π³₃ c % (m : V) ≤ c := by
    have hdm := div_add_mod (π³₃ c) (m : V)
    have : π³₃ c % (m : V) ≤ π³₃ c := by
      have : π³₃ c % (m : V) ≤ (m : V) * (π³₃ c / (m : V)) + π³₃ c % (m : V) := le_add_self
      rwa [hdm] at this
    exact le_trans this h3
  have hR' : π³₃ c % (m : V) + (m : V) * π³₂ c ≤ ((m + 1 : ℕ) : V) * c := by
    have hcast : ((m + 1 : ℕ) : V) * c = (m : V) * c + c := by
      push_cast; rw [add_mul, one_mul]
    rw [hcast, add_comm]
    exact add_le_add (mul_le_mul_right h2 _) hrem
  have hinner : ⟪π³₃ c / (m : V), π³₃ c % (m : V) + (m : V) * π³₂ c⟫ ≤
      (((m + 1 : ℕ) : V) * c + c + 1) * (((m + 1 : ℕ) : V) * c + c + 1) := by
    have hp := pair_le_bound hdiv hR'
    rwa [add_comm c (((m + 1 : ℕ) : V) * c)] at hp
  simpa [c] using pair_le_bound h1 hinner

lemma traceRunM_mirror {n m : ℕ} (hm : 0 < m) {M : FullTM n m} {t : V} {cfg : V → V}
    (hrun : TraceRunM M t cfg) :
    TraceRunM M.mirror t (fun i ↦ mirrorCfg m (cfg i)) := by
  have hmV : (0 : V) < (m : V) := nat_lt hm
  have : 𝚺ᴬ₀-Function₁[V] cfg := hrun.def_cfg
  have : Bounded₁ cfg := hrun.bdd_cfg
  have : 𝚺ᴬ₀-Function₁[V] (mirrorCfg m : V → V) := mirrorCfg_definable m
  have : Bounded₁ (mirrorCfg m : V → V) := mirrorCfg_bounded m
  refine ⟨by definability, Bounded₁.comp (mirrorCfg_bounded m) hrun.bdd_cfg, ?_, ?_, ?_⟩
  · rw [hrun.init]
    unfold mirrorCfg
    simp [Arithmetic.zero_div, Arithmetic.zero_mod]
  · intro i hi
    rcases hrun.steps i hi with ⟨s, L, _, R, _, hc, r, rhi, _, hR, L', _, R', _, hc', htape⟩
    have hmc : mirrorCfg m (cfg i) = ⟪(s.val : V), rhi, (r.val : V) + (m : V) * L⟫ := by
      rw [hc]
      unfold mirrorCfg
      simp only [pi₁_pair, pi₂_pair, div_eq_of_eq (nat_lt r.isLt) hR,
        rem_eq_of_eq (nat_lt r.isLt) hR]
    have hRm_eq : (r.val : V) + (m : V) * L = (m : V) * L + (r.val : V) := add_comm _ _
    have hmc' : mirrorCfg m (cfg (i + 1)) =
        ⟪((M.mirror s r).nxt.val : V), R' / (m : V), R' % (m : V) + (m : V) * L'⟫ := by
      rw [hc']
      unfold mirrorCfg FullTM.mirror Trans.mirror
      simp
    have hL_le_mL : L ≤ (m : V) * L := by
      have h1m : (1 : V) ≤ (m : V) := pos_iff_one_le.mp hmV
      simpa [one_mul] using mul_le_mul_of_nonneg_right h1m (Arithmetic.zero_le L)
    refine ⟨s, rhi, ?_, (r.val : V) + (m : V) * L, ?_, hmc, r, L, ?_, hRm_eq,
      R' / (m : V), ?_, R' % (m : V) + (m : V) * L', ?_, hmc', ?_⟩
    · rw [hmc]; exact le_trans (le_pair_left _ _) (le_pair_right _ _)
    · rw [hmc]; exact le_trans (le_pair_right _ _) (le_pair_right _ _)
    · exact le_trans hL_le_mL le_add_self
    · rw [hmc']; exact le_trans (le_pair_left _ _) (le_pair_right _ _)
    · rw [hmc']; exact le_trans (le_pair_right _ _) (le_pair_right _ _)
    · unfold FullTM.mirror Trans.mirror
      rcases tapeStep_eq htape with ⟨hdir0, hL'eq, hR'eq⟩ | ⟨hdir1, hL'eq, hR'eq⟩
      · have hd0 : (M s r).dir.val = 0 := by exact_mod_cast hdir0
        have hd1 : 1 - (M s r).dir.val = 1 := by omega
        simp only [hd1, Nat.cast_one]
        right
        have hR'div : R' / (m : V) = (m : V) * rhi + ((M s r).out.val : V) := by
          have h1 : R' = (m : V) * ((m : V) * rhi + ((M s r).out.val : V)) + L % (m : V) := by
            rw [hR'eq, div_eq_of_eq (nat_lt r.isLt) hR, mul_add]
            have hmm : ((m * m : ℕ) : V) = (m : V) * (m : V) := by push_cast; rfl
            rw [hmm, mul_assoc]
            simp only [add_left_comm, add_comm]
          exact div_eq_of_eq (mod_lt L hmV) h1
        have hR'rem : R' % (m : V) = L % (m : V) := by
          have h1 : R' = (m : V) * ((m : V) * rhi + ((M s r).out.val : V)) + L % (m : V) := by
            rw [hR'eq, div_eq_of_eq (nat_lt r.isLt) hR, mul_add]
            have hmm : ((m * m : ℕ) : V) = (m : V) * (m : V) := by push_cast; rfl
            rw [hmm, mul_assoc]
            simp only [add_left_comm, add_comm]
          exact rem_eq_of_eq (mod_lt L hmV) h1
        refine ⟨rfl, hR'div, (r.val : V), nat_lt r.isLt, ?_⟩
        rw [hRm_eq, hR'rem, hL'eq]
        have hLdm := (div_add_mod L (m : V)).symm
        rw [add_comm (L % (m : V)) ((m : V) * (L / (m : V))), ← hLdm]
      · have hd1 : (M s r).dir.val = 1 := by exact_mod_cast hdir1
        have hd0 : 1 - (M s r).dir.val = 0 := by omega
        simp only [hd0, Nat.cast_zero]
        left
        have hR'eq' : R' = rhi := by rw [hR'eq, div_eq_of_eq (nat_lt r.isLt) hR]
        refine ⟨rfl, rhi % (m : V), mod_lt rhi hmV, by rw [hR'eq']; exact (div_add_mod rhi (m : V)).symm,
          (r.val : V), nat_lt r.isLt, L, le_trans hL_le_mL le_add_self, hRm_eq, ?_⟩
        rw [hR'eq', hL'eq, mul_add]
        have hmm : ((m * m : ℕ) : V) = (m : V) * (m : V) := by push_cast; rfl
        rw [hmm, mul_assoc]
        simp only [add_left_comm, add_comm]
  · rcases hrun.halted with ⟨L, _, R, _, hc⟩
    refine ⟨R / (m : V), ?_, R % (m : V) + (m : V) * L, ?_, ?_⟩
    · rw [hc]; unfold mirrorCfg; simp; exact le_trans (le_pair_left _ _) (le_pair_right _ _)
    · rw [hc]; unfold mirrorCfg; simp; exact le_trans (le_pair_right _ _) (le_pair_right _ _)
    · rw [hc]; unfold mirrorCfg; simp

/-! ### State-swap symmetry of `TraceRunM` in `𝗜𝚺₀` -/

/-- Swap two concrete state numbers `a` and `b` in a model `V`. -/
noncomputable def swapVal (a b : ℕ) (x : V) : V :=
  if x = (a : V) then (b : V) else if x = (b : V) then (a : V) else x

private def swapValDef (a b : ℕ) : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “y x. (x = ↑a ∧ y = ↑b) ∨ (x ≠ ↑a ∧ x = ↑b ∧ y = ↑a) ∨ (x ≠ ↑a ∧ x ≠ ↑b ∧ y = x)”

private lemma swapVal_defined (a b : ℕ) : 𝚺ᴬ₀-Function₁[V] (swapVal a b) via (swapValDef a b) :=
  .mk fun v ↦ by
    simp [swapValDef, swapVal]
    split_ifs with h1 h2
    · simp [h1]
    · have hba : b ≠ a := fun h ↦ h1 (by rw [h2, h])
      simp [h2, hba]
    · simp [h1, h2]

private lemma swapVal_definable (a b : ℕ) : 𝚺ᴬ₀-Function₁[V] (swapVal a b) :=
  (swapVal_defined a b).to_definable₀

private lemma swapVal_bounded (a b : ℕ) : Bounded₁ (swapVal a b : V → V) := by
  refine ⟨‘x. ↑a + ↑b + x’, fun v ↦ ?_⟩
  simp only [swapVal]
  set x : V := v 0
  have hval : Semiterm.val v id (‘x. ↑a + ↑b + x’ : Semiterm ℒₒᵣ V 1) = (a : V) + (b : V) + x := by
    simp [x]
  rw [hval]
  split_ifs
  · exact le_trans le_add_self le_self_add
  · exact le_trans le_self_add le_self_add
  · exact le_add_self

/-- Swap state indices `a` and `b` in a configuration `(s, L, R)`. -/
noncomputable def swapCfg (a b : ℕ) (c : V) : V :=
  ⟪swapVal a b (π³₁ c), π³₂ c, π³₃ c⟫

private lemma swapCfg_definable (a b : ℕ) : 𝚺ᴬ₀-Function₁[V] (swapCfg a b) := by
  have : 𝚺ᴬ₀-Function₁[V] (swapVal a b : V → V) := swapVal_definable a b
  have : Bounded₁ (swapVal a b : V → V) := swapVal_bounded a b
  unfold swapCfg
  definability

private lemma swapCfg_bounded (a b : ℕ) : Bounded₁ (swapCfg a b : V → V) := by
  refine ⟨‘x. ((↑a + ↑b + x) + x + 1) * ((↑a + ↑b + x) + x + 1)’, fun v ↦ ?_⟩
  simp only [swapCfg]
  set c : V := v 0
  have h1 : swapVal a b (π³₁ c) ≤ (a : V) + (b : V) + c := by
    unfold swapVal
    split_ifs
    · exact le_trans le_add_self le_self_add
    · exact le_trans le_self_add le_self_add
    · exact le_trans (pi₁_le_self c) le_add_self
  have h2 : ⟪π³₂ c, π³₃ c⟫ ≤ c := by
    have hp : ⟪π₁ (π₂ c), π₂ (π₂ c)⟫ = π₂ c := by simp
    rw [hp]
    exact pi₂_le_self c
  simpa [c] using pair_le_bound h1 h2

lemma swapFin_invol {n : ℕ} (a b s : Fin n) : swapFin a b (swapFin a b s) = s := by
  unfold swapFin
  by_cases h1 : s = a
  · rw [h1]; by_cases h2 : b = a <;> simp [h2]
  · by_cases h2 : s = b
    · rw [h2]; simp
    · simp [h1, h2]

private lemma swapVal_fin {n : ℕ} (a b s : Fin n) :
    swapVal a.val b.val (s.val : V) = ((swapFin a b s).val : V) := by
  unfold swapVal swapFin
  by_cases h1 : s = a
  · subst h1; simp
  · have h1V : (s.val : V) ≠ (a.val : V) := nat_cast_ne (fun h ↦ h1 (Fin.ext h))
    by_cases h2 : s = b
    · subst h2; simp [h1, h1V]
    · have h2V : (s.val : V) ≠ (b.val : V) := nat_cast_ne (fun h ↦ h2 (Fin.ext h))
      simp [h1, h2, h1V, h2V]

lemma traceRunM_swapState {n m : ℕ} {M : FullTM n m} {t : V} {cfg : V → V}
    (a b : Fin n) (ha0 : a.val ≠ 0) (hb0 : b.val ≠ 0)
    (hrun : TraceRunM M t cfg) :
    TraceRunM (M.swapState a b) t (fun i ↦ swapCfg a.val b.val (cfg i)) := by
  have : 𝚺ᴬ₀-Function₁[V] cfg := hrun.def_cfg
  have : Bounded₁ cfg := hrun.bdd_cfg
  have : 𝚺ᴬ₀-Function₁[V] (swapCfg a.val b.val : V → V) := swapCfg_definable a.val b.val
  have : Bounded₁ (swapCfg a.val b.val : V → V) := swapCfg_bounded a.val b.val
  refine ⟨by definability, Bounded₁.comp (swapCfg_bounded a.val b.val) hrun.bdd_cfg, ?_, ?_, ?_⟩
  · rw [hrun.init]
    unfold swapCfg swapVal
    have h0a : (0 : V) ≠ (a.val : V) := nat_cast_ne ha0.symm
    have h0b : (0 : V) ≠ (b.val : V) := nat_cast_ne hb0.symm
    simp [h0a, h0b]
  · intro i hi
    rcases hrun.steps i hi with ⟨s, L, _, R, _, hc, r, rhi, hrhi, hR, L', _, R', _, hc', htape⟩
    let s' : Fin n := swapFin a b s
    have hs'_swap : swapFin a b s' = s := swapFin_invol a b s
    have hsc : swapCfg a.val b.val (cfg i) = ⟪(s'.val : V), L, R⟫ := by
      rw [hc]
      unfold swapCfg
      simp only [pi₁_pair, pi₂_pair, swapVal_fin a b s]
      rfl
    have hsc' : swapCfg a.val b.val (cfg (i + 1)) =
        ⟪((M.swapState a b s' r).nxt.val : V), L', R'⟫ := by
      rw [hc']
      unfold swapCfg FullTM.swapState Trans.swapState
      simp only [pi₁_pair, pi₂_pair, hs'_swap]
      by_cases hlt : (M s r).nxt.val < n
      · simp only [hlt, ↓reduceDIte]
        rw [swapVal_fin a b ⟨(M s r).nxt.val, hlt⟩]
      · simp only [hlt, ↓reduceDIte]
        have hne : (M s r).nxt.val = n := by omega
        have hna : (n : V) ≠ (a.val : V) := nat_cast_ne (by omega)
        have hnb : (n : V) ≠ (b.val : V) := nat_cast_ne (by omega)
        rw [hne]
        unfold swapVal
        simp [hna, hnb]
    refine ⟨s', L, ?_, R, ?_, hsc, r, rhi, hrhi, hR, L', ?_, R', ?_, hsc', ?_⟩
    · rw [hsc]; exact le_trans (le_pair_left _ _) (le_pair_right _ _)
    · rw [hsc]; exact le_trans (le_pair_right _ _) (le_pair_right _ _)
    · rw [hsc']; exact le_trans (le_pair_left _ _) (le_pair_right _ _)
    · rw [hsc']; exact le_trans (le_pair_right _ _) (le_pair_right _ _)
    · unfold FullTM.swapState Trans.swapState
      simp only [hs'_swap]
      exact htape
  · rcases hrun.halted with ⟨L, _, R, _, hc⟩
    have hna : (n : V) ≠ (a.val : V) := nat_cast_ne (by omega)
    have hnb : (n : V) ≠ (b.val : V) := nat_cast_ne (by omega)
    have hsc : swapCfg a.val b.val (cfg t) = ⟪(n : V), L, R⟫ := by
      rw [hc]; unfold swapCfg swapVal; simp [hna, hnb]
    refine ⟨L, ?_, R, ?_, hsc⟩
    · rw [hsc]; exact le_trans (le_pair_left _ _) (le_pair_right _ _)
    · rw [hsc]; exact le_trans (le_pair_right _ _) (le_pair_right _ _)

end Model

end BeaverFoundations
