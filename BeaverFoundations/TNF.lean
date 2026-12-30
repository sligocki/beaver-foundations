import BeaverFoundations.Deciders.Loops

/-!
# Tree Normal Form (TNF) Enumeration with Last-Undefined-Transition Pruning in `𝗜𝚺₀`

This file implements a computable, generic TNF + Loops checker `decideTNF` for `n`-state,
`m`-symbol Turing machines and proves its soundness in any model `V ⊧* 𝗜𝚺₀`.

Following Brady's / bbchallenge's Tree Normal Form:
- Every defined transition in a partial TM is non-halting (`s' < n`).
- When execution reaches an undefined transition `(s, r)` at step `k`:
  1. We verify `k + 1 ≤ B` (covering the case where `(s, r)` is a halting transition).
  2. **Last-undefined-transition pruning:** If `(s, r)` is the *last* undefined transition
     remaining, we stop branching immediately—any non-halting completion has zero halting
     transitions and therefore cannot halt (`no_halt_of_all_nonhalting`).
  3. Otherwise, we branch over all non-halting transitions `(out, dir, s')` (`s' < n`).
- When execution runs `maxSteps` steps without hitting any undefined transition, we find
  and verify a Loop certificate (`Cycler`, `TransCyclerR`, or `TransCyclerL`).
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Partial TM helpers -/

/-- The empty partial TM (all transitions undefined). -/
def emptyPTM (n m : ℕ) : PartialTM n m := fun _ _ ↦ none

/-- Update entry `(s, r)` of a partial TM. -/
def updatePTM {n m : ℕ} (ptm : PartialTM n m) (s : Fin n) (r : Fin m) (tr : Trans n m) :
    PartialTM n m :=
  fun s' r' ↦ if s' = s ∧ r' = r then some tr else ptm s' r'

/-- Every defined transition in `ptm` is non-halting (`tr.nxt.val < n`). -/
def AllNonHalting {n m : ℕ} (ptm : PartialTM n m) : Prop :=
  ∀ (s : Fin n) (r : Fin m) (tr : Trans n m), ptm s r = some tr → tr.nxt.val < n

/-- List of all `(s, r)` pairs in `Fin n × Fin m`. -/
def allSlots (n m : ℕ) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun s ↦ (List.finRange m).map fun r ↦ (s, r)

/-- Number of undefined (`none`) transitions in `ptm`. -/
def countUndef {n m : ℕ} (ptm : PartialTM n m) : ℕ :=
  ((allSlots n m).filter fun p ↦ (ptm p.1 p.2).isNone).length

/-! ### Execution until first undefined transition & Loop certificate search -/

deriving instance Inhabited for Cfg

/-- Result of running `ptm` up to `budget` steps from `⟨0, 0, 0⟩`. -/
inductive SimUntilUndef (n m : ℕ) where
  | undef (k : ℕ) (c : Cfg) (s : Fin n) (r : Fin m)
  | ranOut (trace : List Cfg)

/-- Run `ptm` for up to `budget` steps, stopping at the first undefined transition. -/
def simUntilUndef {n m : ℕ} (hm : 0 < m) (ptm : PartialTM n m) (budget : ℕ) :
    SimUntilUndef n m :=
  go 0 ⟨0, 0, 0⟩ [⟨0, 0, 0⟩] budget
where
  go (k : ℕ) (c : Cfg) (acc : List Cfg) : ℕ → SimUntilUndef n m
    | 0 => .ranOut acc.reverse
    | fuel + 1 =>
      if hs : c.s < n then
        let r : Fin m := ⟨c.R % m, Nat.mod_lt _ hm⟩
        match ptm ⟨c.s, hs⟩ r with
        | none => .undef k c ⟨c.s, hs⟩ r
        | some tr =>
          let (L', R') := tapeStepNat m tr.dir.val tr.out.val c.L c.R
          let c' : Cfg := ⟨tr.nxt.val, L', R'⟩
          go (k + 1) c' (c' :: acc) fuel
      else .ranOut acc.reverse

/-- Loop certificate for a non-halting partial TM. -/
inductive LoopCert where
  | cycler (t0 p : ℕ)
  | transR (t0 p w0 : ℕ)
  | transL (t0 p w0 : ℕ)
  deriving DecidableEq, Repr

/-- Verify a `LoopCert` using the soundness-proved checkers from `Deciders/Loops.lean`. -/
def checkLoopCert {n m : ℕ} (ptm : PartialTM n m) : LoopCert → Bool
  | .cycler t0 p => checkCycler ptm t0 p
  | .transR t0 p w0 => checkTransCyclerR ptm t0 p w0
  | .transL t0 p w0 => checkTransCyclerL ptm t0 p w0

/-- Pure structural search for a `LoopCert` (kernel-friendly for `decide`). -/
def findFirstNat {α : Type} (n : ℕ) (f : ℕ → Option α) : Option α :=
  go 0 n
where
  go (i : ℕ) : ℕ → Option α
    | 0 => none
    | fuel + 1 =>
      match f i with
      | some a => some a
      | none => go (i + 1) fuel

def findLoopCert {n m : ℕ} (ptm : PartialTM n m) (arr : List Cfg) (maxW : ℕ) :
    Option LoopCert :=
  let indexed := arr.zipIdx
  -- 1. Try exact Cycler
  let tryCycler := indexed.findSome? fun (c1, t1) ↦
    if t1 = 0 then none
    else indexed.findSome? fun (c0, t0) ↦
      if t0 < t1 && c0 == c1 then
        let p := t1 - t0
        if checkCycler ptm t0 p then some (.cycler t0 p) else none
      else none
  match tryCycler with
  | some cert => some cert
  | none =>
    -- 2. Try Right Translated Cycler
    let tryR := indexed.findSome? fun (c1, t1) ↦
      if t1 = 0 then none
      else indexed.findSome? fun (c0, t0) ↦
        if t0 < t1 && c0.s == c1.s && c0.R == c1.R then
          let p := t1 - t0
          findFirstNat (maxW + 1) fun w0 ↦
            if checkTransCyclerR ptm t0 p w0 then some (.transR t0 p w0) else none
        else none
    match tryR with
    | some cert => some cert
    | none =>
      -- 3. Try Left Translated Cycler
      indexed.findSome? fun (c1, t1) ↦
        if t1 = 0 then none
        else indexed.findSome? fun (c0, t0) ↦
          if t0 < t1 && c0.s == c1.s && c0.L == c1.L then
            let p := t1 - t0
            findFirstNat maxW fun w0' ↦
              let w0 := w0' + 1
              if checkTransCyclerL ptm t0 p w0 then some (.transL t0 p w0) else none
          else none

/-- Computable TNF + Loops upper-bound checker for `BB(n, m) ≤ B`. -/
def decideTNFNode {n m : ℕ} (hm : 0 < m) (B maxSteps maxW : ℕ)
    (ptm : PartialTM n m) : ℕ → Bool
  | 0 =>
    match simUntilUndef hm ptm maxSteps with
    | .undef k _ _ _ => decide (k + 1 ≤ B) && decide (countUndef ptm ≤ 1)
    | .ranOut arr =>
      match findLoopCert ptm arr maxW with
      | none => false
      | some cert => checkLoopCert ptm cert
  | fuel' + 1 =>
    match simUntilUndef hm ptm maxSteps with
    | .undef k _ s r =>
      if !(k + 1 ≤ B) then false
      else if countUndef ptm ≤ 1 then true
      else
        (List.finRange m).all fun out ↦
          (List.finRange 2).all fun dir ↦
            (List.finRange n).all fun s' ↦
              let tr : Trans n m := ⟨out, dir, ⟨s'.val, by omega⟩⟩
              decideTNFNode hm B maxSteps maxW (updatePTM ptm s r tr) fuel'
    | .ranOut arr =>
      match findLoopCert ptm arr maxW with
      | none => false
      | some cert => checkLoopCert ptm cert

/-- Top-level TNF checker starting from `emptyPTM n m`. -/
def decideTNF (n m B maxSteps maxW : ℕ) (hm : 0 < m) : Bool :=
  decideTNFNode hm B maxSteps maxW (emptyPTM n m) (n * m)

/-! ### Soundness proofs in any model `V ⊧* 𝗜𝚺₀` -/

section Soundness

private lemma mem_allSlots {n m : ℕ} (s : Fin n) (r : Fin m) : (s, r) ∈ allSlots n m := by
  simp [allSlots]

private lemma countUndef_le_one_unique {n m : ℕ} (ptm : PartialTM n m)
    (s : Fin n) (r : Fin m) (hnone : ptm s r = none) (hle : countUndef ptm ≤ 1) :
    ∀ (s' : Fin n) (r' : Fin m), (s' ≠ s ∨ r' ≠ r) → (ptm s' r').isSome := by
  intro s' r' hne
  by_contra hnot
  have hnone' : ptm s' r' = none := Option.not_isSome_iff_eq_none.mp hnot
  have hmem1 : (s, r) ∈ (allSlots n m).filter fun p ↦ (ptm p.1 p.2).isNone := by
    simp [mem_allSlots, hnone]
  have hmem2 : (s', r') ∈ (allSlots n m).filter fun p ↦ (ptm p.1 p.2).isNone := by
    simp [mem_allSlots, hnone']
  have hneq : (s', r') ≠ (s, r) := by
    intro h; cases h; rcases hne with h | h <;> exact h rfl
  have hlen : 2 ≤ countUndef ptm := by
    unfold countUndef
    generalize ((allSlots n m).filter fun p ↦ (ptm p.1 p.2).isNone) = L at hmem1 hmem2 ⊢
    cases L with
    | nil => cases hmem1
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.mem_singleton] at hmem1 hmem2
        exact absurd (hmem2.trans hmem1.symm) hneq
      | cons b t' => simp
  omega

private lemma simUntilUndef_go_spec {n m : ℕ} (hm : 0 < m) (ptm : PartialTM n m)
    (k : ℕ) (c : Cfg) (acc : List Cfg) (fuel : ℕ)
    (hrun0 : runPartial ptm ⟨0, 0, 0⟩ k = some c)
    {k' : ℕ} {c' : Cfg} {s : Fin n} {r : Fin m}
    (hres : simUntilUndef.go hm ptm k c acc fuel = .undef k' c' s r) :
    runPartial ptm ⟨0, 0, 0⟩ k' = some c' ∧ c'.s = s.val ∧ c'.R % m = r.val ∧ ptm s r = none := by
  induction fuel generalizing k c acc with
  | zero => simp [simUntilUndef.go] at hres
  | succ fuel ih =>
    unfold simUntilUndef.go at hres
    by_cases hs : c.s < n
    · simp only [hs, ↓reduceDIte] at hres
      cases htr : ptm ⟨c.s, hs⟩ ⟨c.R % m, Nat.mod_lt _ hm⟩ with
      | none =>
        simp only [htr, SimUntilUndef.undef.injEq] at hres
        rcases hres with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨hrun0, rfl, rfl, htr⟩
      | some tr =>
        simp only [htr] at hres
        have hstep : stepPartial ptm c = some ⟨tr.nxt.val, (tapeStepNat m tr.dir.val tr.out.val c.L c.R).1,
            (tapeStepNat m tr.dir.val tr.out.val c.L c.R).2⟩ := by
          unfold stepPartial
          simp only [hs, hm, ↓reduceDIte, htr]
        have hrun1 : runPartial ptm ⟨0, 0, 0⟩ (k + 1) =
            some ⟨tr.nxt.val, (tapeStepNat m tr.dir.val tr.out.val c.L c.R).1,
              (tapeStepNat m tr.dir.val tr.out.val c.L c.R).2⟩ := by
          rw [runPartial_add, hrun0]
          simp [runPartial, hstep]
        exact ih (k + 1) _ _ hrun1 hres
    · simp [hs] at hres

private lemma allNonHalting_update {n m : ℕ} {ptm : PartialTM n m} (h : AllNonHalting ptm)
    (s : Fin n) (r : Fin m) (out : Fin m) (dir : Fin 2) (s' : Fin n) :
    AllNonHalting (updatePTM ptm s r ⟨out, dir, ⟨s'.val, by omega⟩⟩) := by
  intro s1 r1 tr1 htr1
  unfold updatePTM at htr1
  split_ifs at htr1
  · cases htr1; exact s'.isLt
  · exact h s1 r1 tr1 htr1

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma loopCert_sound {n m : ℕ} {mc md t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) (hrun : TraceRun n m mc md t cfg)
    {cert : LoopCert} (hcheck : checkLoopCert ptm cert = true) : False := by
  cases cert with
  | cycler t0 p => exact cycler_sound hmatch hrun hcheck
  | transR t0 p w0 => exact transCyclerR_sound hmatch hrun hcheck
  | transL t0 p w0 => exact transCyclerL_sound hmatch hrun hcheck

private lemma matches_update {n m : ℕ} {mc md : V} {ptm : PartialTM n m}
    (hmatch : Matches mc md ptm) (s : Fin n) (r : Fin m) (tr : Trans n m)
    (htr : beta mc md (((m * s.val + r.val : ℕ) : V)) =
      ⟪(tr.out.val : V), (tr.dir.val : V), (tr.nxt.val : V)⟫) :
    Matches mc md (updatePTM ptm s r tr) := by
  intro s1 r1 tr1 h1
  unfold updatePTM at h1
  split_ifs at h1 with hsr
  · rcases hsr with ⟨rfl, rfl⟩
    cases h1
    exact htr
  · exact hmatch s1 r1 tr1 h1

/-- Soundness of `decideTNFNode` in any model `V ⊧* 𝗜𝚺₀`. -/
lemma decideTNFNode_sound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (B maxSteps maxW : ℕ)
    {mc md t : V} {cfg : V → V}
    (htm : IsTM n m mc md) (hrun : TraceRun n m mc md t cfg)
    (fuel : ℕ) (ptm : PartialTM n m)
    (hnh : AllNonHalting ptm) (hmatch : Matches mc md ptm)
    (hdec : decideTNFNode hm B maxSteps maxW ptm fuel = true) :
    t ≤ (B : V) := by
  induction fuel generalizing ptm with
  | zero =>
    unfold decideTNFNode at hdec
    cases hsim : simUntilUndef hm ptm maxSteps with
    | undef k c s r =>
      simp only [hsim, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with ⟨hk, hcu⟩
      have ⟨hrun_k, hcs, hcR, hnone⟩ := simUntilUndef_go_spec hm ptm 0 ⟨0, 0, 0⟩ [⟨0, 0, 0⟩]
        maxSteps rfl hsim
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
      by_cases hs'n : s'.val = n
      · -- Halting transition at (s, r): halts at step k + 1 ≤ B
        let trH : Trans n m := ⟨out, dir, s'⟩
        have hmatch' : Matches mc md (updatePTM ptm s r trH) := matches_update hmatch s r trH hbeta
        have hrun_k' : runPartial (updatePTM ptm s r trH) ⟨0, 0, 0⟩ k = some c := by
          -- Every step before k only used transitions already in ptm
          have hsub : ∀ c0 a c1, runPartial ptm c0 a = some c1 →
              runPartial (updatePTM ptm s r trH) c0 a = some c1 := by
            intro c0 a
            induction a generalizing c0 with
            | zero => intro c1 h; exact h
            | succ a iha =>
              intro c1 h
              simp only [runPartial] at h ⊢
              cases hst : stepPartial ptm c0 with
              | none => simp [hst] at h
              | some c2 =>
                simp only [hst] at h
                have hst' : stepPartial (updatePTM ptm s r trH) c0 = some c2 := by
                  unfold stepPartial at hst ⊢
                  by_cases hcs0 : c0.s < n
                  · simp only [hcs0, hm, ↓reduceDIte] at hst ⊢
                    cases htr0 : ptm ⟨c0.s, hcs0⟩ ⟨c0.R % m, Nat.mod_lt _ hm⟩ with
                    | none => simp [htr0] at hst
                    | some tr0 =>
                      have hne : ¬ (⟨c0.s, hcs0⟩ = s ∧ ⟨c0.R % m, Nat.mod_lt _ hm⟩ = r) := by
                        rintro ⟨h1, h2⟩; rw [h1, h2, hnone] at htr0; cases htr0
                      simp only [updatePTM, hne, ↓reduceIte, htr0] at hst ⊢
                      exact hst
                  · simp [hcs0] at hst
                rw [hst']
                exact iha c2 c1 h
          exact hsub ⟨0, 0, 0⟩ k c hrun_k
        have hstep_halt : stepPartial (updatePTM ptm s r trH) c =
            some ⟨s'.val, (tapeStepNat m dir.val out.val c.L c.R).1,
              (tapeStepNat m dir.val out.val c.L c.R).2⟩ := by
          unfold stepPartial
          have hcs_lt : c.s < n := by rw [hcs]; exact s.isLt
          simp only [hcs_lt, hm, ↓reduceDIte]
          have hsr1 : (⟨c.s, hcs_lt⟩ : Fin n) = s := Fin.ext hcs
          have hsr2 : (⟨c.R % m, Nat.mod_lt _ hm⟩ : Fin m) = r := Fin.ext hcR
          simp only [hsr1, hsr2, updatePTM, and_self, ↓reduceIte]
          rfl
        have hrun_k1 : runPartial (updatePTM ptm s r trH) ⟨0, 0, 0⟩ (k + 1) =
            some ⟨s'.val, (tapeStepNat m dir.val out.val c.L c.R).1,
              (tapeStepNat m dir.val out.val c.L c.R).2⟩ := by
          rw [runPartial_add, hrun_k']
          simp [runPartial, hstep_halt]
        have ht_eq := halt_time_eq_of_runPartial hmatch' hrun hrun_k1 hs'n
        rw [ht_eq]
        exact nat_le hk
      · -- Non-halting completion of the last undefined transition: no halt transitions exist!
        exfalso
        have hs'_lt : s'.val < n := by omega
        have huniq := countUndef_le_one_unique ptm s r hnone hcu
        apply no_halt_of_all_nonhalting hn hrun
        intro s1 r1
        by_cases hsr : s1 = s ∧ r1 = r
        · rcases hsr with ⟨rfl, rfl⟩
          exact ⟨(out.val : V), nat_lt out.isLt, (dir.val : V), nat_lt dir.isLt,
            (s'.val : V), nat_lt hs'_lt, hbeta⟩
        · have hne : s1 ≠ s ∨ r1 ≠ r := by tauto
          have hsome := huniq s1 r1 hne
          cases htr1 : ptm s1 r1 with
          | none => simp [htr1] at hsome
          | some tr1 =>
            exact ⟨(tr1.out.val : V), nat_lt tr1.out.isLt, (tr1.dir.val : V), nat_lt tr1.dir.isLt,
              (tr1.nxt.val : V), nat_lt (hnh s1 r1 tr1 htr1), hmatch s1 r1 tr1 htr1⟩
    | ranOut trace =>
      simp only [hsim] at hdec
      cases hcert : findLoopCert ptm trace maxW with
      | none => simp [hcert] at hdec
      | some cert =>
        simp only [hcert] at hdec
        exact False.elim (loopCert_sound hmatch hrun hdec)
  | succ fuel' ih =>
    unfold decideTNFNode at hdec
    cases hsim : simUntilUndef hm ptm maxSteps with
    | undef k c s r =>
      simp only [hsim] at hdec
      by_cases hk : k + 1 ≤ B
      swap; · simp [hk] at hdec
      simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
      have ⟨hrun_k, hcs, hcR, hnone⟩ := simUntilUndef_go_spec hm ptm 0 ⟨0, 0, 0⟩ [⟨0, 0, 0⟩]
        maxSteps rfl hsim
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
      by_cases hs'n : s'.val = n
      · -- Halting transition at (s, r): halts at step k + 1 ≤ B
        let trH : Trans n m := ⟨out, dir, s'⟩
        have hmatch' : Matches mc md (updatePTM ptm s r trH) := matches_update hmatch s r trH hbeta
        have hrun_k' : runPartial (updatePTM ptm s r trH) ⟨0, 0, 0⟩ k = some c := by
          have hsub : ∀ c0 a c1, runPartial ptm c0 a = some c1 →
              runPartial (updatePTM ptm s r trH) c0 a = some c1 := by
            intro c0 a
            induction a generalizing c0 with
            | zero => intro c1 h; exact h
            | succ a iha =>
              intro c1 h
              simp only [runPartial] at h ⊢
              cases hst : stepPartial ptm c0 with
              | none => simp [hst] at h
              | some c2 =>
                simp only [hst] at h
                have hst' : stepPartial (updatePTM ptm s r trH) c0 = some c2 := by
                  unfold stepPartial at hst ⊢
                  by_cases hcs0 : c0.s < n
                  · simp only [hcs0, hm, ↓reduceDIte] at hst ⊢
                    cases htr0 : ptm ⟨c0.s, hcs0⟩ ⟨c0.R % m, Nat.mod_lt _ hm⟩ with
                    | none => simp [htr0] at hst
                    | some tr0 =>
                      have hne : ¬ (⟨c0.s, hcs0⟩ = s ∧ ⟨c0.R % m, Nat.mod_lt _ hm⟩ = r) := by
                        rintro ⟨h1, h2⟩; rw [h1, h2, hnone] at htr0; cases htr0
                      simp only [updatePTM, hne, ↓reduceIte, htr0] at hst ⊢
                      exact hst
                  · simp [hcs0] at hst
                rw [hst']
                exact iha c2 c1 h
          exact hsub ⟨0, 0, 0⟩ k c hrun_k
        have hstep_halt : stepPartial (updatePTM ptm s r trH) c =
            some ⟨s'.val, (tapeStepNat m dir.val out.val c.L c.R).1,
              (tapeStepNat m dir.val out.val c.L c.R).2⟩ := by
          unfold stepPartial
          have hcs_lt : c.s < n := by rw [hcs]; exact s.isLt
          simp only [hcs_lt, hm, ↓reduceDIte]
          have hsr1 : (⟨c.s, hcs_lt⟩ : Fin n) = s := Fin.ext hcs
          have hsr2 : (⟨c.R % m, Nat.mod_lt _ hm⟩ : Fin m) = r := Fin.ext hcR
          simp only [hsr1, hsr2, updatePTM, and_self, ↓reduceIte]
          rfl
        have hrun_k1 : runPartial (updatePTM ptm s r trH) ⟨0, 0, 0⟩ (k + 1) =
            some ⟨s'.val, (tapeStepNat m dir.val out.val c.L c.R).1,
              (tapeStepNat m dir.val out.val c.L c.R).2⟩ := by
          rw [runPartial_add, hrun_k']
          simp [runPartial, hstep_halt]
        have ht_eq := halt_time_eq_of_runPartial hmatch' hrun hrun_k1 hs'n
        rw [ht_eq]
        exact nat_le hk
      · -- Non-halting transition at (s, r)
        have hs'_lt : s'.val < n := by omega
        by_cases hcu : countUndef ptm ≤ 1
        · -- Last undefined transition: no halt transitions exist!
          exfalso
          have huniq := countUndef_le_one_unique ptm s r hnone hcu
          apply no_halt_of_all_nonhalting hn hrun
          intro s1 r1
          by_cases hsr : s1 = s ∧ r1 = r
          · rcases hsr with ⟨rfl, rfl⟩
            exact ⟨(out.val : V), nat_lt out.isLt, (dir.val : V), nat_lt dir.isLt,
              (s'.val : V), nat_lt hs'_lt, hbeta⟩
          · have hne : s1 ≠ s ∨ r1 ≠ r := by tauto
            have hsome := huniq s1 r1 hne
            cases htr1 : ptm s1 r1 with
            | none => simp [htr1] at hsome
            | some tr1 =>
              exact ⟨(tr1.out.val : V), nat_lt tr1.out.isLt, (tr1.dir.val : V), nat_lt tr1.dir.isLt,
                (tr1.nxt.val : V), nat_lt (hnh s1 r1 tr1 htr1), hmatch s1 r1 tr1 htr1⟩
        · -- Recurse into child partial TM
          simp only [hcu, ↓reduceIte, List.all_eq_true] at hdec
          let s'Fin : Fin n := ⟨s'.val, hs'_lt⟩
          have hchild := hdec out (List.mem_finRange out) dir (List.mem_finRange dir)
            s'Fin (List.mem_finRange s'Fin)
          let tr : Trans n m := ⟨out, dir, ⟨s'Fin.val, by omega⟩⟩
          exact ih (updatePTM ptm s r tr)
            (allNonHalting_update hnh s r out dir s'Fin)
            (matches_update hmatch s r tr hbeta)
            hchild
    | ranOut trace =>
      simp only [hsim] at hdec
      cases hcert : findLoopCert ptm trace maxW with
      | none => simp [hcert] at hdec
      | some cert =>
        simp only [hcert] at hdec
        exact False.elim (loopCert_sound hmatch hrun hdec)

/-- Top-level soundness theorem: if `decideTNF n m B maxSteps maxW hm = true`, then in
    every model `V ⊧* 𝗜𝚺₀`, every `n`-state, `m`-symbol TM that halts at step `t`
    satisfies `t ≤ B`. -/
theorem decideTNF_sound (n m B maxSteps maxW : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hdec : decideTNF n m B maxSteps maxW hm = true) :
    ∀ mc md : V, IsTM n m mc md → ∀ t : V, HaltsAt n m mc md t → t ≤ (B : V) := by
  intro mc md htm t hhalts
  obtain ⟨cfg, hrun⟩ := traceRun_of_haltsAt hhalts
  exact decideTNFNode_sound hn hm B maxSteps maxW htm hrun (n * m) (emptyPTM n m)
    (fun _ _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) hdec

end Soundness

end BeaverFoundations
