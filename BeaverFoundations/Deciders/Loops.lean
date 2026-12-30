import BeaverFoundations.Model

/-!
# Loops Deciders (Halt, Cycler, Right/Left Translated Cycler) in `𝗜𝚺₀`

This file provides computable checkers and generic `𝗜𝚺₀` soundness theorems for:
1. **Concrete halting run** (`runPartial`): if `ptm` halts in `k` steps, then every
   matching machine in `V ⊧* 𝗜𝚺₀` halts at `t = k`.
2. **Cycler** (`checkCycler`): exact configuration repeat `c_{t0 + p} = c_{t0}` implies
   non-halting in `V ⊧* 𝗜𝚺₀`.
3. **Right Translated Cycler** (`checkTransCyclerR`): repeat of `(s, L % m^w0, R)` with
   head never reading beyond `w0` cells left of `L` implies non-halting in `V ⊧* 𝗜𝚺₀`.
4. **Left Translated Cycler** (`checkTransCyclerL`): repeat of `(s, L, R % m^w0)` with
   head never reading beyond `w0` cells right of `R` implies non-halting in `V ⊧* 𝗜𝚺₀`.
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Computable simulation & certificates -/

/-- Run a partial TM for `k` steps from configuration `c`. -/
def runPartial {n m : ℕ} (ptm : PartialTM n m) : Cfg → ℕ → Option Cfg
  | c, 0 => some c
  | c, k + 1 =>
    match stepPartial ptm c with
    | none => none
    | some c' => runPartial ptm c' k

/-- Windowed state `(s, L, R, w)` for right-edge translated cyclers:
    represents any configuration `(s, L + m^w * X, R)` with `L < m^w`. -/
structure WinCfg where
  s : ℕ
  L : ℕ
  R : ℕ
  w : ℕ
  deriving DecidableEq, Repr

/-- Single right-edge windowed step: fails (`none`) if `dir = 0` when `w = 0`
    (head would read into the unknown `X` tail) or if `s ≥ n` or transition is undefined. -/
def stepWinR {n m : ℕ} (ptm : PartialTM n m) (c : WinCfg) : Option WinCfg :=
  if hs : c.s < n then
    if hm : 0 < m then
      let r : Fin m := ⟨c.R % m, Nat.mod_lt _ hm⟩
      match ptm ⟨c.s, hs⟩ r with
      | none => none
      | some tr =>
        if tr.dir.val = 0 then
          if c.w = 0 then none
          else
            let (L', R') := tapeStepNat m 0 tr.out.val c.L c.R
            some ⟨tr.nxt.val, L', R', c.w - 1⟩
        else
          let (L', R') := tapeStepNat m 1 tr.out.val c.L c.R
          some ⟨tr.nxt.val, L', R', c.w + 1⟩
    else none
  else none

/-- Iterate `stepWinR` for `k` steps. -/
def runWinR {n m : ℕ} (ptm : PartialTM n m) : WinCfg → ℕ → Option WinCfg
  | c, 0 => some c
  | c, k + 1 =>
    match stepWinR ptm c with
    | none => none
    | some c' => runWinR ptm c' k

/-- Single left-edge windowed step: represents `(s, L, R + m^w * X)` with `w ≥ 1` and `R < m^w`.
    Fails if `dir = 1` when `w ≤ 1` (would expose the unknown `X` tail at the head). -/
def stepWinL {n m : ℕ} (ptm : PartialTM n m) (c : WinCfg) : Option WinCfg :=
  if hs : c.s < n then
    if hm : 0 < m then
      if c.w = 0 then none
      else
        let r : Fin m := ⟨c.R % m, Nat.mod_lt _ hm⟩
        match ptm ⟨c.s, hs⟩ r with
        | none => none
        | some tr =>
          if tr.dir.val = 0 then
            let (L', R') := tapeStepNat m 0 tr.out.val c.L c.R
            some ⟨tr.nxt.val, L', R', c.w + 1⟩
          else
            if c.w ≤ 1 then none
            else
              let (L', R') := tapeStepNat m 1 tr.out.val c.L c.R
              some ⟨tr.nxt.val, L', R', c.w - 1⟩
    else none
  else none

/-- Iterate `stepWinL` for `k` steps. -/
def runWinL {n m : ℕ} (ptm : PartialTM n m) : WinCfg → ℕ → Option WinCfg
  | c, 0 => some c
  | c, k + 1 =>
    match stepWinL ptm c with
    | none => none
    | some c' => runWinL ptm c' k

/-- Check if `ptm` is a Cycler with transient `t0` and period `p > 0`. -/
def checkCycler {n m : ℕ} (ptm : PartialTM n m) (t0 p : ℕ) : Bool :=
  if p = 0 then false
  else
    match runPartial ptm ⟨0, 0, 0⟩ t0 with
    | none => false
    | some c0 =>
      match runPartial ptm c0 p with
      | none => false
      | some c1 => c1 == c0 && decide (c0.s < n)

/-- Check if `ptm` is a Right Translated Cycler starting at `t0` with period `p > 0`
    and left window width `w0`. -/
def checkTransCyclerR {n m : ℕ} (ptm : PartialTM n m) (t0 p w0 : ℕ) : Bool :=
  if p = 0 then false
  else
    match runPartial ptm ⟨0, 0, 0⟩ t0 with
    | none => false
    | some c0 =>
      if m ^ w0 = 0 then false
      else
        let start : WinCfg := ⟨c0.s, c0.L % m ^ w0, c0.R, w0⟩
        match runWinR ptm start p with
        | none => false
        | some fin =>
          fin.s == start.s && fin.R == start.R && decide (w0 ≤ fin.w) &&
          fin.L % m ^ w0 == start.L && decide (start.s < n)

/-- Check if `ptm` is a Left Translated Cycler starting at `t0` with period `p > 0`
    and right window width `w0 ≥ 1`. -/
def checkTransCyclerL {n m : ℕ} (ptm : PartialTM n m) (t0 p w0 : ℕ) : Bool :=
  if p = 0 || w0 = 0 then false
  else
    match runPartial ptm ⟨0, 0, 0⟩ t0 with
    | none => false
    | some c0 =>
      if m ^ w0 = 0 then false
      else
        let start : WinCfg := ⟨c0.s, c0.L, c0.R % m ^ w0, w0⟩
        match runWinL ptm start p with
        | none => false
        | some fin =>
          fin.s == start.s && fin.L == start.L && decide (w0 ≤ fin.w) &&
          fin.R % m ^ w0 == start.R && decide (start.s < n)

/-! ### Soundness proofs in any model `V ⊧* 𝗜𝚺₀` -/

section Soundness

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

lemma runPartial_add {n m : ℕ} (ptm : PartialTM n m) (c : Cfg) (a b : ℕ) :
    runPartial ptm c (a + b) = (runPartial ptm c a).bind (fun c' ↦ runPartial ptm c' b) := by
  induction a generalizing c with
  | zero => simp [runPartial]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [runPartial]
    cases stepPartial ptm c with
    | none => rfl
    | some c' => exact ih c'

lemma runPartial_step_lt_n {n m : ℕ} {ptm : PartialTM n m} {c c' : Cfg}
    (h : stepPartial ptm c = some c') : c.s < n := by
  unfold stepPartial at h
  by_cases hs : c.s < n
  · exact hs
  · simp [hs] at h

lemma runPartial_eq_cfg {n m : ℕ} {mc md t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) (hrun : TraceRun n m mc md t cfg)
    {base : V} {c0 c : Cfg} {k : ℕ}
    (hbase : cfg base = encodeCfg c0)
    (hsim : runPartial ptm c0 k = some c)
    (hle : base + (k : V) ≤ t) :
    cfg (base + (k : V)) = encodeCfg c := by
  induction k generalizing base c0 with
  | zero =>
    simp only [runPartial, Option.some.injEq] at hsim
    subst hsim
    simpa using hbase
  | succ k ih =>
    simp only [runPartial] at hsim
    cases hst : stepPartial ptm c0 with
    | none => simp [hst] at hsim
    | some c1 =>
      simp only [hst] at hsim
      have hbase_lt : base < t := by
        have hpos : (0 : V) < ((k + 1 : ℕ) : V) := nat_lt (Nat.zero_lt_succ k)
        calc base = base + 0 := by simp
          _ < base + ((k + 1 : ℕ) : V) := add_lt_add_right hpos base
          _ ≤ t := hle
      have hstep := hrun.steps base hbase_lt
      rw [hbase] at hstep
      have hc1 : cfg (base + 1) = encodeCfg c1 := step_of_stepPartial hmatch hst hstep
      have hle' : (base + 1) + (k : V) ≤ t := by
        have : (base + 1) + (k : V) = base + ((k + 1 : ℕ) : V) := by
          push_cast; ac_rfl
        rwa [this]
      have := ih hc1 hsim hle'
      have hidx : (base + 1) + (k : V) = base + ((k + 1 : ℕ) : V) := by
        push_cast; ac_rfl
      rwa [hidx] at this

lemma runPartial_no_halt_before {n m : ℕ} {mc md t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) (hrun : TraceRun n m mc md t cfg)
    {c0 c : Cfg} {k : ℕ} (hinit : c0 = ⟨0, 0, 0⟩)
    (hsim : runPartial ptm c0 k = some c) :
    (k : V) ≤ t := by
  by_contra hlt
  have ht_lt : t < (k : V) := not_le.mp hlt
  obtain ⟨j, hj⟩ := lt_nat_exists ht_lt
  have hk_eq : k = j.val + (k - j.val) := by omega
  rw [hk_eq, runPartial_add] at hsim
  cases hsim_j : runPartial ptm c0 j.val with
  | none => simp [hsim_j] at hsim
  | some cj =>
    simp only [hsim_j, Option.bind_some] at hsim
    have hrem_pos : 1 ≤ k - j.val := by omega
    obtain ⟨r, hr⟩ : ∃ r, k - j.val = r + 1 := ⟨k - j.val - 1, by omega⟩
    rw [hr] at hsim
    simp only [runPartial] at hsim
    cases hst : stepPartial ptm cj with
    | none => simp [hst] at hsim
    | some _ =>
      have hcj_lt : cj.s < n := runPartial_step_lt_n hst
      have hcfg_j : cfg (j.val : V) = encodeCfg cj := by
        have h0 : cfg 0 = encodeCfg c0 := by rw [hinit]; exact hrun.init
        have := runPartial_eq_cfg hmatch hrun (base := 0) (c0 := c0) h0 hsim_j (by rw [zero_add, ← hj])
        simpa using this
      rw [← hj] at hcfg_j
      rcases hrun.halted with ⟨L, _, R, _, hhalt⟩
      rw [hcfg_j] at hhalt
      have hsn : (cj.s : V) = (n : V) := (pair_ext_iff.mp hhalt).1
      exact nat_cast_ne (by omega : cj.s ≠ n) hsn

/-- If `ptm` halts in `k` steps from `⟨0, 0, 0⟩`, then any matching `TraceRun` has `t = k`. -/
lemma halt_time_eq_of_runPartial {n m : ℕ} {mc md t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) (hrun : TraceRun n m mc md t cfg)
    {k : ℕ} {ck : Cfg}
    (hsim : runPartial ptm ⟨0, 0, 0⟩ k = some ck) (hck : ck.s = n) :
    t = (k : V) := by
  have hle : (k : V) ≤ t := runPartial_no_halt_before hmatch hrun rfl hsim
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq.symm
  · exfalso
    have hcfg_k : cfg (k : V) = encodeCfg ck := by
      have h0 : cfg 0 = encodeCfg ⟨0, 0, 0⟩ := hrun.init
      simpa using runPartial_eq_cfg hmatch hrun (base := 0) h0 hsim (by simpa using hle)
    have hhalted_k : IsHalted n (cfg (k : V)) := by
      rw [hcfg_k, encodeCfg, hck]
      exact ⟨(ck.L : V), le_trans (le_pair_left _ _) (le_pair_right _ _),
             (ck.R : V), le_trans (le_pair_right _ _) (le_pair_right _ _), rfl⟩
    exact not_step_of_halted hhalted_k (hrun.steps (k : V) hlt)

/-- Soundness of `checkCycler` in any model `V ⊧* 𝗜𝚺₀`. -/
lemma cycler_sound {n m : ℕ} {mc md t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) (hrun : TraceRun n m mc md t cfg)
    {t0 p : ℕ} (hcheck : checkCycler ptm t0 p = true) : False := by
  unfold checkCycler at hcheck
  by_cases hp0 : p = 0
  · simp [hp0] at hcheck
  simp only [hp0, ↓reduceIte] at hcheck
  cases hsim0 : runPartial ptm ⟨0, 0, 0⟩ t0 with
  | none => simp [hsim0] at hcheck
  | some c0 =>
    simp only [hsim0] at hcheck
    cases hsimp : runPartial ptm c0 p with
    | none => simp [hsimp] at hcheck
    | some c1 =>
      simp only [hsimp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨hc10, hc0_lt⟩
      rw [hc10] at hsimp
      have hp_pos : (0 : V) < (p : V) := nat_lt (show 0 < p by omega)
      have ht0_le : (t0 : V) ≤ t := runPartial_no_halt_before hmatch hrun rfl hsim0
      have hsim_all : runPartial ptm ⟨0, 0, 0⟩ (t0 + p) = some c0 := by
        rw [runPartial_add, hsim0]; exact hsimp
      have ht0p_le : ((t0 + p : ℕ) : V) ≤ t := runPartial_no_halt_before hmatch hrun rfl hsim_all
      have h0 : cfg 0 = encodeCfg ⟨0, 0, 0⟩ := hrun.init
      have hcfg_t0 : cfg (t0 : V) = encodeCfg c0 := by
        simpa using runPartial_eq_cfg hmatch hrun (base := 0) h0 hsim0 (by simpa using ht0_le)
      have hcfg_t0p : cfg ((t0 : V) + (p : V)) = encodeCfg c0 := by
        have h1 : (t0 : V) + (p : V) = ((t0 + p : ℕ) : V) := by push_cast; rfl
        rw [h1]
        simpa using runPartial_eq_cfg hmatch hrun (base := 0) h0 hsim_all (by simpa using ht0p_le)
      have : 𝚺ᴬ₀-Function₁[V] cfg := hrun.def_cfg
      have : Bounded₁ cfg := hrun.bdd_cfg
      have hper : ∀ i : V, (t0 : V) + i ≤ t →
          cfg ((t0 : V) + i) = cfg ((t0 : V) + i % (p : V)) := by
        intro i
        induction i using ISigma0.succ_induction with
        | hP => definability
        | zero => intro _; simp
        | succ i ih =>
          intro hi1
          have hi_lt : (t0 : V) + i < t := by
            calc (t0 : V) + i < (t0 : V) + i + 1 := by simp
              _ = (t0 : V) + (i + 1) := by ac_rfl
              _ ≤ t := hi1
          have hih := ih (le_of_lt hi_lt)
          have hrem_lt : i % (p : V) < (p : V) := mod_lt i hp_pos
          have hstep_lhs : Step n m mc md (cfg ((t0 : V) + i)) (cfg ((t0 : V) + (i + 1))) := by
            simpa [add_assoc] using hrun.steps ((t0 : V) + i) hi_lt
          have hrem_lt_t : (t0 : V) + i % (p : V) < t := by
            calc (t0 : V) + i % (p : V) < (t0 : V) + (p : V) := add_lt_add_right hrem_lt _
              _ = ((t0 + p : ℕ) : V) := by push_cast; rfl
              _ ≤ t := ht0p_le
          have hstep_rhs : Step n m mc md (cfg ((t0 : V) + i % (p : V)))
              (cfg ((t0 : V) + (i % (p : V) + 1))) := by
            simpa [add_assoc] using hrun.steps ((t0 : V) + i % (p : V)) hrem_lt_t
          rw [hih] at hstep_lhs
          have hnext := step_unique hstep_lhs hstep_rhs
          have hdm := div_add_mod i (p : V)
          rcases lt_or_eq_of_le (lt_iff_succ_le.mp hrem_lt) with hlt | heq
          · have hmod : (i + 1) % (p : V) = i % (p : V) + 1 :=
              rem_eq_of_eq hlt (by rw [← add_assoc, hdm])
            rw [hmod]
            exact hnext
          · have hmod : (i + 1) % (p : V) = 0 :=
              rem_eq_of_eq hp_pos (by
                have h1 : (p : V) * (i / (p : V) + 1) + 0 = (p : V) * (i / (p : V)) + (p : V) := by
                  simp [mul_add]
                rw [h1]
                calc i + 1 = ((p : V) * (i / (p : V)) + i % (p : V)) + 1 := by rw [hdm]
                  _ = (p : V) * (i / (p : V)) + (i % (p : V) + 1) := by rw [add_assoc]
                  _ = (p : V) * (i / (p : V)) + (p : V) := by rw [heq])
            rw [hmod, hnext, heq, hcfg_t0p, ← hcfg_t0]
            simp
      have hsub : (t0 : V) + (t - (t0 : V)) = t := add_tsub_self_of_le ht0_le
      have hcfg_t := hper (t - (t0 : V)) (by rw [hsub])
      rw [hsub] at hcfg_t
      have hr_lt : (t - (t0 : V)) % (p : V) < (p : V) := mod_lt _ hp_pos
      obtain ⟨r, hr⟩ := lt_nat_exists hr_lt
      rw [hr] at hcfg_t
      have hp_split : p = r.val + (p - r.val) := by omega
      rw [hp_split, runPartial_add] at hsimp
      cases hsim_r : runPartial ptm c0 r.val with
      | none => simp [hsim_r] at hsimp
      | some cr =>
        simp only [hsim_r, Option.bind_some] at hsimp
        obtain ⟨q, hq⟩ : ∃ q, p - r.val = q + 1 := ⟨p - r.val - 1, by omega⟩
        rw [hq] at hsimp
        simp only [runPartial] at hsimp
        cases hst : stepPartial ptm cr with
        | none => simp [hst] at hsimp
        | some _ =>
          have hcr_lt : cr.s < n := runPartial_step_lt_n hst
          have hle_r : (t0 : V) + (r.val : V) ≤ t := by
            calc (t0 : V) + (r.val : V) ≤ (t0 : V) + (p : V) :=
                  add_le_add_right (nat_le (le_of_lt r.isLt)) _
              _ = ((t0 + p : ℕ) : V) := by push_cast; rfl
              _ ≤ t := ht0p_le
          have hcfg_r := runPartial_eq_cfg hmatch hrun hcfg_t0 hsim_r hle_r
          rw [hcfg_r] at hcfg_t
          rcases hrun.halted with ⟨L, _, R, _, hhalt⟩
          rw [hcfg_t] at hhalt
          have hsn : (cr.s : V) = (n : V) := (pair_ext_iff.mp hhalt).1
          exact nat_cast_ne (by omega : cr.s ≠ n) hsn

/-- Encode a right-edge windowed config with untouched left tail `X : V`. -/
noncomputable def encodeWinR (m : ℕ) (c : WinCfg) (X : V) : V :=
  ⟪(c.s : V), (c.L : V) + ((m ^ c.w : ℕ) : V) * X, (c.R : V)⟫

lemma step_of_stepWinR {n m : ℕ} {mc md : V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) {c c' : WinCfg} (X : V)
    (hstep_nat : stepWinR ptm c = some c')
    {c_next : V} (hstep_V : Step n m mc md (encodeWinR m c X) c_next) :
    c_next = encodeWinR m c' X := by
  unfold stepWinR at hstep_nat
  by_cases hs : c.s < n
  swap; · simp [hs] at hstep_nat
  by_cases hm : 0 < m
  swap; · simp [hs, hm] at hstep_nat
  simp only [hs, hm, ↓reduceDIte] at hstep_nat
  cases htr_eq : ptm ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ with
  | none => simp [htr_eq] at hstep_nat
  | some tr =>
    simp only [htr_eq] at hstep_nat
    have hbeta := hmatch ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ tr htr_eq
    have hR_eq : (c.R : V) = (m : V) * ((c.R / m : ℕ) : V) + ((c.R % m : ℕ) : V) := by
      exact_mod_cast (Nat.div_add_mod c.R m).symm
    have hidx : ((m : V) * (c.s : V) + ((c.R % m : ℕ) : V)) =
        ((m * c.s + c.R % m : ℕ) : V) := by push_cast; rfl
    have hble : beta mc md ((m : V) * (c.s : V) + ((c.R % m : ℕ) : V)) ≤ mc := by
      unfold beta
      have hdm := div_add_mod mc (1 + ((m : V) * (c.s : V) + ((c.R % m : ℕ) : V) + 1) * md)
      conv_rhs => rw [← hdm]
      simp
    have hstep_exact : Step n m mc md (encodeWinR m c X) (encodeWinR m c' X) := by
      by_cases hdir0 : tr.dir.val = 0
      · simp only [hdir0, ↓reduceIte] at hstep_nat
        by_cases hw0 : c.w = 0
        · simp [hw0] at hstep_nat
        simp only [hw0, ↓reduceIte, Option.some.injEq] at hstep_nat
        have hw_pos : 1 ≤ c.w := by omega
        have hpow : m ^ c.w = m * m ^ (c.w - 1) := by
          conv_lhs => rw [show c.w = (c.w - 1) + 1 by omega, pow_succ, mul_comm]
        have hL_eq : (c.L : V) + ((m ^ c.w : ℕ) : V) * X =
            (m : V) * (((c.L / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X) + ((c.L % m : ℕ) : V) := by
          have hL0 : (c.L : V) = (m : V) * ((c.L / m : ℕ) : V) + ((c.L % m : ℕ) : V) := by
            exact_mod_cast (Nat.div_add_mod c.L m).symm
          have hpowV : ((m ^ c.w : ℕ) : V) = (m : V) * ((m ^ (c.w - 1) : ℕ) : V) := by
            exact_mod_cast hpow
          rw [hL0, hpowV, mul_add, mul_assoc]
          simp only [add_assoc, add_left_comm, add_comm]
        refine ⟨(c.s : V), nat_lt hs,
          (c.L : V) + ((m ^ c.w : ℕ) : V) * X, le_trans (le_pair_left _ _) (le_pair_right _ _),
          (c.R : V), le_trans (le_pair_right _ _) (le_pair_right _ _), rfl,
          (tr.nxt.val : V), nat_lt tr.nxt.isLt,
          (c'.L : V) + ((m ^ c'.w : ℕ) : V) * X, le_trans (le_pair_left _ _) (le_pair_right _ _),
          (c'.R : V), le_trans (le_pair_right _ _) (le_pair_right _ _),
          by rw [← hstep_nat]; rfl,
          ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm),
          ((c.R / m : ℕ) : V), nat_le (Nat.div_le_self _ _), hR_eq,
          (tr.out.val : V), nat_lt tr.out.isLt,
          (tr.dir.val : V), nat_lt tr.dir.isLt,
          hble, by rw [hidx, hbeta], ?_⟩
        rw [← hstep_nat]
        simp only [tapeStepNat, ↓reduceIte]
        left
        refine ⟨by simp [hdir0], ((c.L % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm), hL_eq,
          ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm),
          ((c.R / m : ℕ) : V), nat_le (Nat.div_le_self _ _), hR_eq, by push_cast; rfl⟩
      · simp only [hdir0, ↓reduceIte, Option.some.injEq] at hstep_nat
        have hdir1 : tr.dir.val = 1 := by omega
        have hpow : m ^ (c.w + 1) = m * m ^ c.w := by rw [pow_succ, mul_comm]
        have hL'_eq : ((m * c.L + tr.out.val : ℕ) : V) + ((m ^ (c.w + 1) : ℕ) : V) * X =
            (m : V) * ((c.L : V) + ((m ^ c.w : ℕ) : V) * X) + (tr.out.val : V) := by
          have hpowV : ((m ^ (c.w + 1) : ℕ) : V) = (m : V) * ((m ^ c.w : ℕ) : V) := by
            exact_mod_cast hpow
          rw [hpowV]; push_cast; rw [mul_add, mul_assoc]
          simp only [add_left_comm, add_comm]
        refine ⟨(c.s : V), nat_lt hs,
          (c.L : V) + ((m ^ c.w : ℕ) : V) * X, le_trans (le_pair_left _ _) (le_pair_right _ _),
          (c.R : V), le_trans (le_pair_right _ _) (le_pair_right _ _), rfl,
          (tr.nxt.val : V), nat_lt tr.nxt.isLt,
          (c'.L : V) + ((m ^ c'.w : ℕ) : V) * X, le_trans (le_pair_left _ _) (le_pair_right _ _),
          (c'.R : V), le_trans (le_pair_right _ _) (le_pair_right _ _),
          by rw [← hstep_nat]; rfl,
          ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm),
          ((c.R / m : ℕ) : V), nat_le (Nat.div_le_self _ _), hR_eq,
          (tr.out.val : V), nat_lt tr.out.isLt,
          (tr.dir.val : V), nat_lt tr.dir.isLt,
          hble, by rw [hidx, hbeta], ?_⟩
        rw [← hstep_nat]
        simp only [tapeStepNat, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        right
        exact ⟨by simp [hdir1], hL'_eq, ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm), hR_eq⟩
    exact step_unique hstep_V hstep_exact

lemma runWinR_add {n m : ℕ} (ptm : PartialTM n m) (c : WinCfg) (a b : ℕ) :
    runWinR ptm c (a + b) = (runWinR ptm c a).bind (fun c' ↦ runWinR ptm c' b) := by
  induction a generalizing c with
  | zero => simp [runWinR]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [runWinR]
    cases stepWinR ptm c with
    | none => rfl
    | some c' => exact ih c'

lemma stepWinR_lt_n {n m : ℕ} {ptm : PartialTM n m} {c c' : WinCfg}
    (h : stepWinR ptm c = some c') : c.s < n := by
  unfold stepWinR at h
  by_cases hs : c.s < n
  · exact hs
  · simp [hs] at h

lemma runWinR_eq_cfg {n m : ℕ} {mc md t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) (hrun : TraceRun n m mc md t cfg)
    {base X : V} {c0 c : WinCfg} {k : ℕ}
    (hbase : cfg base = encodeWinR m c0 X)
    (hsim : runWinR ptm c0 k = some c)
    (hle : base + (k : V) ≤ t) :
    cfg (base + (k : V)) = encodeWinR m c X := by
  induction k generalizing base c0 with
  | zero =>
    simp only [runWinR, Option.some.injEq] at hsim
    subst hsim
    simpa using hbase
  | succ k ih =>
    simp only [runWinR] at hsim
    cases hst : stepWinR ptm c0 with
    | none => simp [hst] at hsim
    | some c1 =>
      simp only [hst] at hsim
      have hbase_lt : base < t := by
        have hpos : (0 : V) < ((k + 1 : ℕ) : V) := nat_lt (Nat.zero_lt_succ k)
        calc base = base + 0 := by simp
          _ < base + ((k + 1 : ℕ) : V) := add_lt_add_right hpos base
          _ ≤ t := hle
      have hstep := hrun.steps base hbase_lt
      rw [hbase] at hstep
      have hc1 : cfg (base + 1) = encodeWinR m c1 X := step_of_stepWinR hmatch X hst hstep
      have hle' : (base + 1) + (k : V) ≤ t := by
        have : (base + 1) + (k : V) = base + ((k + 1 : ℕ) : V) := by push_cast; ac_rfl
        rwa [this]
      have := ih hc1 hsim hle'
      have hidx : (base + 1) + (k : V) = base + ((k + 1 : ℕ) : V) := by push_cast; ac_rfl
      rwa [hidx] at this

/-- Soundness of `checkTransCyclerR` in any model `V ⊧* 𝗜𝚺₀`. -/
lemma transCyclerR_sound {n m : ℕ} {mc md t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) (hrun : TraceRun n m mc md t cfg)
    {t0 p w0 : ℕ} (hcheck : checkTransCyclerR ptm t0 p w0 = true) : False := by
  unfold checkTransCyclerR at hcheck
  by_cases hp0 : p = 0
  · simp [hp0] at hcheck
  simp only [hp0, ↓reduceIte] at hcheck
  cases hsim0 : runPartial ptm ⟨0, 0, 0⟩ t0 with
  | none => simp [hsim0] at hcheck
  | some c0 =>
    simp only [hsim0] at hcheck
    split at hcheck
    · cases hcheck
    rename_i hmod0
    set start : WinCfg := ⟨c0.s, c0.L % m ^ w0, c0.R, w0⟩
    change (match runWinR ptm start p with
      | none => false
      | some fin =>
        fin.s == start.s && fin.R == start.R && decide (w0 ≤ fin.w) &&
        fin.L % m ^ w0 == start.L && decide (start.s < n)) = true at hcheck
    cases hsimp : runWinR ptm start p with
    | none => simp [hsimp] at hcheck
    | some fin =>
      simp only [hsimp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨⟨⟨⟨hfs, hfR⟩, hfw⟩, hfL⟩, hs_lt⟩
      have hp_pos : (0 : V) < (p : V) := nat_lt (show 0 < p by omega)
      have hmod_pos : 0 < m ^ w0 := by omega
      have ht0_le : (t0 : V) ≤ t := runPartial_no_halt_before hmatch hrun rfl hsim0
      have h0 : cfg 0 = encodeCfg ⟨0, 0, 0⟩ := hrun.init
      have hcfg_t0 : cfg (t0 : V) = encodeCfg c0 := by
        simpa using runPartial_eq_cfg hmatch hrun (base := 0) h0 hsim0 (by simpa using ht0_le)
      have : 𝚺ᴬ₀-Function₁[V] cfg := hrun.def_cfg
      have : Bounded₁ cfg := hrun.bdd_cfg
      have hinv : ∀ q : V, (t0 : V) + (p : V) * q ≤ t →
          π³₁ (cfg ((t0 : V) + (p : V) * q)) = (start.s : V) ∧
          π³₂ (cfg ((t0 : V) + (p : V) * q)) % ((m ^ w0 : ℕ) : V) = (start.L : V) ∧
          π³₃ (cfg ((t0 : V) + (p : V) * q)) = (start.R : V) := by
        intro q
        induction q using ISigma0.succ_induction with
        | hP => definability
        | zero =>
          intro _
          simp only [mul_zero, add_zero, hcfg_t0, encodeCfg, pi₁_pair, pi₂_pair]
          refine ⟨rfl, ?_, rfl⟩
          have hdm : (c0.L : V) = ((m ^ w0 : ℕ) : V) * ((c0.L / m ^ w0 : ℕ) : V) +
              ((c0.L % m ^ w0 : ℕ) : V) := by exact_mod_cast (Nat.div_add_mod c0.L (m ^ w0)).symm
          exact rem_eq_of_eq (nat_lt (Nat.mod_lt _ hmod_pos)) hdm
        | succ q ih =>
          intro hq1
          have hq_le : (t0 : V) + (p : V) * q ≤ t := by
            calc (t0 : V) + (p : V) * q ≤ (t0 : V) + (p : V) * (q + 1) := by
                  simp [mul_add]
              _ ≤ t := hq1
          obtain ⟨hs_q, hL_q, hR_q⟩ := ih hq_le
          set base := (t0 : V) + (p : V) * q
          set X := π³₂ (cfg base) / ((m ^ w0 : ℕ) : V)
          have hbase_eq : cfg base = encodeWinR m start X := by
            have hdm := div_add_mod (π³₂ (cfg base)) ((m ^ w0 : ℕ) : V)
            rw [hL_q] at hdm
            conv_lhs => rw [← pair_unpair₃ (cfg base), hs_q, hR_q, ← hdm]
            simp [encodeWinR, X, start, add_comm]
          have hle_p : base + (p : V) ≤ t := by
            have : base + (p : V) = (t0 : V) + (p : V) * (q + 1) := by
              simp [base, mul_add, add_assoc]
            rwa [this]
          have hfin := runWinR_eq_cfg hmatch hrun hbase_eq hsimp hle_p
          have hidx : base + (p : V) = (t0 : V) + (p : V) * (q + 1) := by
            simp [base, mul_add, add_assoc]
          rw [hidx] at hfin
          rw [hfin, encodeWinR, hfs, hfR]
          simp only [pi₁_pair, pi₂_pair, true_and, and_true]
          have hpow : m ^ fin.w = m ^ w0 * m ^ (fin.w - w0) := by
            rw [← pow_add, Nat.add_sub_of_le hfw]
          have hfinL : (fin.L : V) + ((m ^ fin.w : ℕ) : V) * X =
              ((m ^ w0 : ℕ) : V) * (((fin.L / m ^ w0 : ℕ) : V) + ((m ^ (fin.w - w0) : ℕ) : V) * X) +
              (start.L : V) := by
            have hdm0 : (fin.L : V) = ((m ^ w0 : ℕ) : V) * ((fin.L / m ^ w0 : ℕ) : V) +
                ((fin.L % m ^ w0 : ℕ) : V) := by exact_mod_cast (Nat.div_add_mod fin.L (m ^ w0)).symm
            have hpowV : ((m ^ fin.w : ℕ) : V) = ((m ^ w0 : ℕ) : V) * ((m ^ (fin.w - w0) : ℕ) : V) := by
              exact_mod_cast hpow
            rw [hdm0, hfL, hpowV, mul_add, mul_assoc]
            simp only [add_assoc, add_left_comm, add_comm]
          exact rem_eq_of_eq (nat_lt (Nat.mod_lt _ hmod_pos)) hfinL
      set q := (t - (t0 : V)) / (p : V)
      set rV := (t - (t0 : V)) % (p : V)
      have hdm_t := div_add_mod (t - (t0 : V)) (p : V)
      have ht_eq : (t0 : V) + (p : V) * q + rV = t := by
        rw [add_assoc, hdm_t, add_tsub_self_of_le ht0_le]
      have hq_le : (t0 : V) + (p : V) * q ≤ t := by
        rw [← ht_eq]; simp
      obtain ⟨hs_q, hL_q, hR_q⟩ := hinv q hq_le
      set base := (t0 : V) + (p : V) * q
      set X := π³₂ (cfg base) / ((m ^ w0 : ℕ) : V)
      have hbase_eq : cfg base = encodeWinR m start X := by
        have hdm := div_add_mod (π³₂ (cfg base)) ((m ^ w0 : ℕ) : V)
        rw [hL_q] at hdm
        conv_lhs => rw [← pair_unpair₃ (cfg base), hs_q, hR_q, ← hdm]
        simp [encodeWinR, X, start, add_comm]
      obtain ⟨r, hr⟩ := lt_nat_exists (mod_lt (t - (t0 : V)) hp_pos)
      have hp_split : p = r.val + (p - r.val) := by omega
      rw [hp_split, runWinR_add] at hsimp
      cases hsim_r : runWinR ptm start r.val with
      | none => simp [hsim_r] at hsimp
      | some cr =>
        simp only [hsim_r, Option.bind_some] at hsimp
        obtain ⟨k, hk⟩ : ∃ k, p - r.val = k + 1 := ⟨p - r.val - 1, by omega⟩
        rw [hk] at hsimp
        simp only [runWinR] at hsimp
        cases hst : stepWinR ptm cr with
        | none => simp [hst] at hsimp
        | some _ =>
          have hcr_lt : cr.s < n := stepWinR_lt_n hst
          have hcfg_t := runWinR_eq_cfg hmatch hrun hbase_eq hsim_r (by rw [← hr, ht_eq])
          rw [← hr, ht_eq] at hcfg_t
          rcases hrun.halted with ⟨L, _, R, _, hhalt⟩
          rw [hcfg_t, encodeWinR] at hhalt
          have hsn : (cr.s : V) = (n : V) := (pair_ext_iff.mp hhalt).1
          exact nat_cast_ne (by omega : cr.s ≠ n) hsn

/-- Encode a left-edge windowed config with untouched right tail `X : V`. -/
noncomputable def encodeWinL (m : ℕ) (c : WinCfg) (X : V) : V :=
  ⟪(c.s : V), (c.L : V), (c.R : V) + ((m ^ c.w : ℕ) : V) * X⟫

lemma step_of_stepWinL {n m : ℕ} {mc md : V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) {c c' : WinCfg} (X : V)
    (hstep_nat : stepWinL ptm c = some c')
    {c_next : V} (hstep_V : Step n m mc md (encodeWinL m c X) c_next) :
    c_next = encodeWinL m c' X := by
  unfold stepWinL at hstep_nat
  by_cases hs : c.s < n
  swap; · simp [hs] at hstep_nat
  by_cases hm : 0 < m
  swap; · simp [hs, hm] at hstep_nat
  by_cases hw0 : c.w = 0
  · simp [hs, hm, hw0] at hstep_nat
  simp only [hs, hm, hw0, ↓reduceDIte, ↓reduceIte] at hstep_nat
  cases htr_eq : ptm ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ with
  | none => simp [htr_eq] at hstep_nat
  | some tr =>
    simp only [htr_eq] at hstep_nat
    have hbeta := hmatch ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ tr htr_eq
    have hw_pos : 1 ≤ c.w := by omega
    have hpow1 : m ^ c.w = m * m ^ (c.w - 1) := by
      conv_lhs => rw [show c.w = (c.w - 1) + 1 by omega, pow_succ, mul_comm]
    have hR_eq : (c.R : V) + ((m ^ c.w : ℕ) : V) * X =
        (m : V) * (((c.R / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X) + ((c.R % m : ℕ) : V) := by
      have hR0 : (c.R : V) = (m : V) * ((c.R / m : ℕ) : V) + ((c.R % m : ℕ) : V) := by
        exact_mod_cast (Nat.div_add_mod c.R m).symm
      have hpowV : ((m ^ c.w : ℕ) : V) = (m : V) * ((m ^ (c.w - 1) : ℕ) : V) := by
        exact_mod_cast hpow1
      rw [hR0, hpowV, mul_add, mul_assoc]
      simp only [add_assoc, add_left_comm, add_comm]
    have hrhi_le : ((c.R / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X ≤
        (c.R : V) + ((m ^ c.w : ℕ) : V) * X := by
      rw [hR_eq]
      have hm1 : (1 : V) ≤ (m : V) := by simpa using nat_le (V := V) hm
      have := mul_le_mul_of_nonneg_right hm1 (Arithmetic.zero_le (((c.R / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X))
      calc ((c.R / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X
          = 1 * (((c.R / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X) := by simp
        _ ≤ (m : V) * (((c.R / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X) := this
        _ ≤ _ := by simp
    have hidx : ((m : V) * (c.s : V) + ((c.R % m : ℕ) : V)) =
        ((m * c.s + c.R % m : ℕ) : V) := by push_cast; rfl
    have hble : beta mc md ((m : V) * (c.s : V) + ((c.R % m : ℕ) : V)) ≤ mc := by
      unfold beta
      have hdm := div_add_mod mc (1 + ((m : V) * (c.s : V) + ((c.R % m : ℕ) : V) + 1) * md)
      conv_rhs => rw [← hdm]
      simp
    have hstep_exact : Step n m mc md (encodeWinL m c X) (encodeWinL m c' X) := by
      by_cases hdir0 : tr.dir.val = 0
      · simp only [hdir0, ↓reduceIte, Option.some.injEq] at hstep_nat
        have hL_eq : (c.L : V) = (m : V) * ((c.L / m : ℕ) : V) + ((c.L % m : ℕ) : V) := by
          exact_mod_cast (Nat.div_add_mod c.L m).symm
        have hpow2 : m ^ (c.w + 1) = (m * m) * m ^ (c.w - 1) := by
          calc m ^ (c.w + 1) = m ^ ((c.w - 1) + 2) := by congr 1; omega
            _ = m ^ (c.w - 1) * m ^ 2 := pow_add _ _ _
            _ = (m * m) * m ^ (c.w - 1) := by rw [pow_two, mul_comm]
        have hR'_eq : ((c.L % m + m * tr.out.val + m * m * (c.R / m) : ℕ) : V) +
            ((m ^ (c.w + 1) : ℕ) : V) * X =
            ((c.L % m : ℕ) : V) + (m : V) * (tr.out.val : V) +
            ((m * m : ℕ) : V) * (((c.R / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X) := by
          have hpowV : ((m ^ (c.w + 1) : ℕ) : V) = ((m * m : ℕ) : V) * ((m ^ (c.w - 1) : ℕ) : V) := by
            exact_mod_cast hpow2
          rw [hpowV]; push_cast; rw [mul_add, mul_assoc]
          simp only [mul_assoc, add_assoc, add_left_comm, add_comm]
        refine ⟨(c.s : V), nat_lt hs,
          (c.L : V), le_trans (le_pair_left _ _) (le_pair_right _ _),
          (c.R : V) + ((m ^ c.w : ℕ) : V) * X, le_trans (le_pair_right _ _) (le_pair_right _ _), rfl,
          (tr.nxt.val : V), nat_lt tr.nxt.isLt,
          (c'.L : V), le_trans (le_pair_left _ _) (le_pair_right _ _),
          (c'.R : V) + ((m ^ c'.w : ℕ) : V) * X, le_trans (le_pair_right _ _) (le_pair_right _ _),
          by rw [← hstep_nat]; rfl,
          ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm),
          ((c.R / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X, hrhi_le, hR_eq,
          (tr.out.val : V), nat_lt tr.out.isLt,
          (tr.dir.val : V), nat_lt tr.dir.isLt,
          hble, by rw [hidx, hbeta], ?_⟩
        rw [← hstep_nat]
        simp only [tapeStepNat, ↓reduceIte]
        left
        exact ⟨by simp [hdir0], ((c.L % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm), hL_eq,
          ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm),
          ((c.R / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X, hrhi_le, hR_eq, hR'_eq⟩
      · simp only [hdir0, ↓reduceIte] at hstep_nat
        by_cases hw1 : c.w ≤ 1
        · simp [hw1] at hstep_nat
        simp only [hw1, ↓reduceIte, Option.some.injEq] at hstep_nat
        have hdir1 : tr.dir.val = 1 := by omega
        refine ⟨(c.s : V), nat_lt hs,
          (c.L : V), le_trans (le_pair_left _ _) (le_pair_right _ _),
          (c.R : V) + ((m ^ c.w : ℕ) : V) * X, le_trans (le_pair_right _ _) (le_pair_right _ _), rfl,
          (tr.nxt.val : V), nat_lt tr.nxt.isLt,
          (c'.L : V), le_trans (le_pair_left _ _) (le_pair_right _ _),
          (c'.R : V) + ((m ^ c'.w : ℕ) : V) * X, le_trans (le_pair_right _ _) (le_pair_right _ _),
          by rw [← hstep_nat]; rfl,
          ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm),
          ((c.R / m : ℕ) : V) + ((m ^ (c.w - 1) : ℕ) : V) * X, hrhi_le, hR_eq,
          (tr.out.val : V), nat_lt tr.out.isLt,
          (tr.dir.val : V), nat_lt tr.dir.isLt,
          hble, by rw [hidx, hbeta], ?_⟩
        rw [← hstep_nat]
        simp only [tapeStepNat, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        right
        exact ⟨by simp [hdir1], by push_cast; rfl, ((c.R % m : ℕ) : V), nat_lt (Nat.mod_lt _ hm), hR_eq⟩
    exact step_unique hstep_V hstep_exact

lemma runWinL_add {n m : ℕ} (ptm : PartialTM n m) (c : WinCfg) (a b : ℕ) :
    runWinL ptm c (a + b) = (runWinL ptm c a).bind (fun c' ↦ runWinL ptm c' b) := by
  induction a generalizing c with
  | zero => simp [runWinL]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [runWinL]
    cases stepWinL ptm c with
    | none => rfl
    | some c' => exact ih c'

lemma stepWinL_lt_n {n m : ℕ} {ptm : PartialTM n m} {c c' : WinCfg}
    (h : stepWinL ptm c = some c') : c.s < n := by
  unfold stepWinL at h
  by_cases hs : c.s < n
  · exact hs
  · simp [hs] at h

lemma runWinL_eq_cfg {n m : ℕ} {mc md t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) (hrun : TraceRun n m mc md t cfg)
    {base X : V} {c0 c : WinCfg} {k : ℕ}
    (hbase : cfg base = encodeWinL m c0 X)
    (hsim : runWinL ptm c0 k = some c)
    (hle : base + (k : V) ≤ t) :
    cfg (base + (k : V)) = encodeWinL m c X := by
  induction k generalizing base c0 with
  | zero =>
    simp only [runWinL, Option.some.injEq] at hsim
    subst hsim
    simpa using hbase
  | succ k ih =>
    simp only [runWinL] at hsim
    cases hst : stepWinL ptm c0 with
    | none => simp [hst] at hsim
    | some c1 =>
      simp only [hst] at hsim
      have hbase_lt : base < t := by
        have hpos : (0 : V) < ((k + 1 : ℕ) : V) := nat_lt (Nat.zero_lt_succ k)
        calc base = base + 0 := by simp
          _ < base + ((k + 1 : ℕ) : V) := add_lt_add_right hpos base
          _ ≤ t := hle
      have hstep := hrun.steps base hbase_lt
      rw [hbase] at hstep
      have hc1 : cfg (base + 1) = encodeWinL m c1 X := step_of_stepWinL hmatch X hst hstep
      have hle' : (base + 1) + (k : V) ≤ t := by
        have : (base + 1) + (k : V) = base + ((k + 1 : ℕ) : V) := by push_cast; ac_rfl
        rwa [this]
      have := ih hc1 hsim hle'
      have hidx : (base + 1) + (k : V) = base + ((k + 1 : ℕ) : V) := by push_cast; ac_rfl
      rwa [hidx] at this

/-- Soundness of `checkTransCyclerL` in any model `V ⊧* 𝗜𝚺₀`. -/
lemma transCyclerL_sound {n m : ℕ} {mc md t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) (hrun : TraceRun n m mc md t cfg)
    {t0 p w0 : ℕ} (hcheck : checkTransCyclerL ptm t0 p w0 = true) : False := by
  unfold checkTransCyclerL at hcheck
  by_cases hp0 : p = 0 ∨ w0 = 0
  · rcases hp0 with rfl | rfl <;> simp at hcheck
  have hcond : (p = 0 || w0 = 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcheck
  cases hsim0 : runPartial ptm ⟨0, 0, 0⟩ t0 with
  | none => simp [hsim0] at hcheck
  | some c0 =>
    simp only [hsim0] at hcheck
    split at hcheck
    · cases hcheck
    rename_i hmod0
    set start : WinCfg := ⟨c0.s, c0.L, c0.R % m ^ w0, w0⟩
    change (match runWinL ptm start p with
      | none => false
      | some fin =>
        fin.s == start.s && fin.L == start.L && decide (w0 ≤ fin.w) &&
        fin.R % m ^ w0 == start.R && decide (start.s < n)) = true at hcheck
    cases hsimp : runWinL ptm start p with
    | none => simp [hsimp] at hcheck
    | some fin =>
      simp only [hsimp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨⟨⟨⟨hfs, hfL⟩, hfw⟩, hfR⟩, hs_lt⟩
      have hp_pos : (0 : V) < (p : V) := nat_lt (show 0 < p by omega)
      have hmod_pos : 0 < m ^ w0 := by omega
      have ht0_le : (t0 : V) ≤ t := runPartial_no_halt_before hmatch hrun rfl hsim0
      have h0 : cfg 0 = encodeCfg ⟨0, 0, 0⟩ := hrun.init
      have hcfg_t0 : cfg (t0 : V) = encodeCfg c0 := by
        simpa using runPartial_eq_cfg hmatch hrun (base := 0) h0 hsim0 (by simpa using ht0_le)
      have : 𝚺ᴬ₀-Function₁[V] cfg := hrun.def_cfg
      have : Bounded₁ cfg := hrun.bdd_cfg
      have hinv : ∀ q : V, (t0 : V) + (p : V) * q ≤ t →
          π³₁ (cfg ((t0 : V) + (p : V) * q)) = (start.s : V) ∧
          π³₂ (cfg ((t0 : V) + (p : V) * q)) = (start.L : V) ∧
          π³₃ (cfg ((t0 : V) + (p : V) * q)) % ((m ^ w0 : ℕ) : V) = (start.R : V) := by
        intro q
        induction q using ISigma0.succ_induction with
        | hP => definability
        | zero =>
          intro _
          simp only [mul_zero, add_zero, hcfg_t0, encodeCfg, pi₁_pair, pi₂_pair]
          refine ⟨rfl, rfl, ?_⟩
          have hdm : (c0.R : V) = ((m ^ w0 : ℕ) : V) * ((c0.R / m ^ w0 : ℕ) : V) +
              ((c0.R % m ^ w0 : ℕ) : V) := by exact_mod_cast (Nat.div_add_mod c0.R (m ^ w0)).symm
          exact rem_eq_of_eq (nat_lt (Nat.mod_lt _ hmod_pos)) hdm
        | succ q ih =>
          intro hq1
          have hq_le : (t0 : V) + (p : V) * q ≤ t := by
            calc (t0 : V) + (p : V) * q ≤ (t0 : V) + (p : V) * (q + 1) := by simp [mul_add]
              _ ≤ t := hq1
          obtain ⟨hs_q, hL_q, hR_q⟩ := ih hq_le
          set base := (t0 : V) + (p : V) * q
          set X := π³₃ (cfg base) / ((m ^ w0 : ℕ) : V)
          have hbase_eq : cfg base = encodeWinL m start X := by
            have hdm := div_add_mod (π³₃ (cfg base)) ((m ^ w0 : ℕ) : V)
            rw [hR_q] at hdm
            conv_lhs => rw [← pair_unpair₃ (cfg base), hs_q, hL_q, ← hdm]
            simp [encodeWinL, X, start, add_comm]
          have hle_p : base + (p : V) ≤ t := by
            have : base + (p : V) = (t0 : V) + (p : V) * (q + 1) := by
              simp [base, mul_add, add_assoc]
            rwa [this]
          have hfin := runWinL_eq_cfg hmatch hrun hbase_eq hsimp hle_p
          have hidx : base + (p : V) = (t0 : V) + (p : V) * (q + 1) := by
            simp [base, mul_add, add_assoc]
          rw [hidx] at hfin
          rw [hfin, encodeWinL, hfs, hfL]
          simp only [pi₁_pair, pi₂_pair, true_and]
          have hpow : m ^ fin.w = m ^ w0 * m ^ (fin.w - w0) := by
            rw [← pow_add, Nat.add_sub_of_le hfw]
          have hfinR : (fin.R : V) + ((m ^ fin.w : ℕ) : V) * X =
              ((m ^ w0 : ℕ) : V) * (((fin.R / m ^ w0 : ℕ) : V) + ((m ^ (fin.w - w0) : ℕ) : V) * X) +
              (start.R : V) := by
            have hdm0 : (fin.R : V) = ((m ^ w0 : ℕ) : V) * ((fin.R / m ^ w0 : ℕ) : V) +
                ((fin.R % m ^ w0 : ℕ) : V) := by exact_mod_cast (Nat.div_add_mod fin.R (m ^ w0)).symm
            have hpowV : ((m ^ fin.w : ℕ) : V) = ((m ^ w0 : ℕ) : V) * ((m ^ (fin.w - w0) : ℕ) : V) := by
              exact_mod_cast hpow
            rw [hdm0, hfR, hpowV, mul_add, mul_assoc]
            simp only [add_assoc, add_left_comm, add_comm]
          exact rem_eq_of_eq (nat_lt (Nat.mod_lt _ hmod_pos)) hfinR
      set q := (t - (t0 : V)) / (p : V)
      set rV := (t - (t0 : V)) % (p : V)
      have hdm_t := div_add_mod (t - (t0 : V)) (p : V)
      have ht_eq : (t0 : V) + (p : V) * q + rV = t := by
        rw [add_assoc, hdm_t, add_tsub_self_of_le ht0_le]
      have hq_le : (t0 : V) + (p : V) * q ≤ t := by
        rw [← ht_eq]; simp
      obtain ⟨hs_q, hL_q, hR_q⟩ := hinv q hq_le
      set base := (t0 : V) + (p : V) * q
      set X := π³₃ (cfg base) / ((m ^ w0 : ℕ) : V)
      have hbase_eq : cfg base = encodeWinL m start X := by
        have hdm := div_add_mod (π³₃ (cfg base)) ((m ^ w0 : ℕ) : V)
        rw [hR_q] at hdm
        conv_lhs => rw [← pair_unpair₃ (cfg base), hs_q, hL_q, ← hdm]
        simp [encodeWinL, X, start, add_comm]
      obtain ⟨r, hr⟩ := lt_nat_exists (mod_lt (t - (t0 : V)) hp_pos)
      have hp_split : p = r.val + (p - r.val) := by omega
      rw [hp_split, runWinL_add] at hsimp
      cases hsim_r : runWinL ptm start r.val with
      | none => simp [hsim_r] at hsimp
      | some cr =>
        simp only [hsim_r, Option.bind_some] at hsimp
        obtain ⟨k, hk⟩ : ∃ k, p - r.val = k + 1 := ⟨p - r.val - 1, by omega⟩
        rw [hk] at hsimp
        simp only [runWinL] at hsimp
        cases hst : stepWinL ptm cr with
        | none => simp [hst] at hsimp
        | some _ =>
          have hcr_lt : cr.s < n := stepWinL_lt_n hst
          have hcfg_t := runWinL_eq_cfg hmatch hrun hbase_eq hsim_r (by rw [← hr, ht_eq])
          rw [← hr, ht_eq] at hcfg_t
          rcases hrun.halted with ⟨L, _, R, _, hhalt⟩
          rw [hcfg_t, encodeWinL] at hhalt
          have hsn : (cr.s : V) = (n : V) := (pair_ext_iff.mp hhalt).1
          exact nat_cast_ne (by omega : cr.s ≠ n) hsn

end Soundness

end BeaverFoundations
