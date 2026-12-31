import BeaverFoundations.Deciders.Loops
import BeaverFoundations.Deciders.CTL
import BeaverFoundations.Deciders.NGramCPS
import BeaverFoundations.Deciders.CTL3

/-!
# Tree Normal Form (TNF) Enumeration with Symmetries in `𝗜𝚺₀`

This file provides two computable TNF upper-bound checkers and proves their soundness
in any model `V ⊧* 𝗜𝚺₀`:

1. `decideTNF`: automatic search-based TNF + Loops checker (used for small cases like `BB(2, 2)`).
2. `verifyTNF`: certificate-tree verifier (`TNFCert`) supporting Loops and CTL deciders
   (used for larger cases like `BB(3, 2)` so Lean's kernel only verifies certificates).

Both incorporate the full Tree Normal Form reductions:
- **Mirror symmetry** at the root (`dir = 1`, Right).
- **State-permutation symmetry** (`s' ≤ maxState + 1`, via single state-swap transpositions).
- **Last-undefined-transition pruning** (`countUndef ptm ≤ 1 → true`).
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

/-- Every defined transition in `ptm` only involves states `≤ maxState`. -/
def MaxStateBound {n m : ℕ} (ptm : PartialTM n m) (maxState : ℕ) : Prop :=
  ∀ (s : Fin n) (r : Fin m) (tr : Trans n m),
    ptm s r = some tr → s.val ≤ maxState ∧ tr.nxt.val ≤ maxState

/-- List of all `(s, r)` pairs in `Fin n × Fin m`. -/
def allSlots (n m : ℕ) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun s ↦ (List.finRange m).map fun r ↦ (s, r)

/-- Number of undefined (`none`) transitions in `ptm`. -/
def countUndef {n m : ℕ} (ptm : PartialTM n m) : ℕ :=
  ((allSlots n m).filter fun p ↦ (ptm p.1 p.2).isNone).length

/-- Branching transition list at a TNF node with symmetry reductions:
    - If `isRoot = true`, only `dir = 1` (mirror symmetry).
    - Next states `s'` are restricted to `s'.val ≤ maxState + 1` (state-permutation symmetry). -/
def branchTransitions (n m maxState : ℕ) (isRoot : Bool) : List (Trans n m) :=
  let dirs : List (Fin 2) :=
    if isRoot then [⟨1, by omega⟩] else [⟨0, by omega⟩, ⟨1, by omega⟩]
  let states : List (Fin n) := (List.finRange n).filter fun s' ↦ s'.val ≤ maxState + 1
  (List.finRange m).flatMap fun out ↦
    dirs.flatMap fun dir ↦
      states.map fun s' ↦
        ⟨out, dir, ⟨s'.val, by omega⟩⟩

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
      indexed.findSome? fun (c1, t1) ↦
        if t1 = 0 then none
        else indexed.findSome? fun (c0, t0) ↦
          if t0 < t1 && c0.s == c1.s && c0.L == c1.L then
            let p := t1 - t0
            findFirstNat maxW fun w0' ↦
              let w0 := w0' + 1
              if checkTransCyclerL ptm t0 p w0 then some (.transL t0 p w0) else none
          else none

/-! ### 1. Automatic search-based TNF checker (`decideTNF`) -/

/-- Computable TNF + Loops upper-bound checker with mirror & state-swap symmetries. -/
def decideTNFNode {n m : ℕ} (hm : 0 < m) (B maxSteps maxW : ℕ)
    (ptm : PartialTM n m) (maxState : ℕ) (isRoot : Bool) : ℕ → Bool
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
        (branchTransitions n m maxState isRoot).all fun tr ↦
          decideTNFNode hm B maxSteps maxW (updatePTM ptm s r tr)
            (max maxState tr.nxt.val) false fuel'
    | .ranOut arr =>
      match findLoopCert ptm arr maxW with
      | none => false
      | some cert => checkLoopCert ptm cert

/-- Top-level automatic TNF checker starting from `emptyPTM n m`. -/
def decideTNF (n m B maxSteps maxW : ℕ) (hm : 0 < m) : Bool :=
  decideTNFNode hm B maxSteps maxW (emptyPTM n m) 0 true (n * m)

/-! ### 2. Certificate-tree TNF verifier (`verifyTNF`) for binary TMs (`m = 2`) -/

/-- Certificate tree for a binary (`m = 2`) TNF proof. -/
inductive TNFCert where
  | haltLeaf (k : ℕ)
  | loop (cert : LoopCert)
  | ctl (inv : List CTLEntry)
  | ngram (cert : NGramCert)
  | branch (k : ℕ) (children : List TNFCert)
  deriving Repr

mutual
/-- Verify a `TNFCert` against a binary partial TM `ptm`. -/
def verifyTNFNode {n : ℕ} (B : ℕ) (ptm : PartialTM n 2) (maxState : ℕ) (isRoot : Bool) :
    TNFCert → Bool
  | .haltLeaf k =>
    if !(k + 1 ≤ B) then false
    else if !(countUndef ptm ≤ 1) then false
    else
      match runPartial ptm ⟨0, 0, 0⟩ k with
      | none => false
      | some c =>
        if hs : c.s < n then
          (ptm ⟨c.s, hs⟩ ⟨c.R % 2, Nat.mod_lt _ (by omega)⟩).isNone
        else false
  | .loop cert => checkLoopCert ptm cert
  | .ctl inv => checkCTL ptm inv
  | .ngram cert => checkNGramCPS (by omega) ptm cert
  | .branch k children =>
    if !(k + 1 ≤ B) then false
    else
      match runPartial ptm ⟨0, 0, 0⟩ k with
      | none => false
      | some c =>
        if hs : c.s < n then
          let s : Fin n := ⟨c.s, hs⟩
          let r : Fin 2 := ⟨c.R % 2, Nat.mod_lt _ (by omega)⟩
          if (ptm s r).isNone then
            verifyTNFChildren B ptm s r maxState (branchTransitions n 2 maxState isRoot) children
          else false
        else false

/-- Check a list of `(tr, child)` pairs in lockstep. -/
def verifyTNFChildren {n : ℕ} (B : ℕ) (ptm : PartialTM n 2) (s : Fin n) (r : Fin 2)
    (maxState : ℕ) : List (Trans n 2) → List TNFCert → Bool
  | [], [] => true
  | tr :: trs, c :: cs =>
    verifyTNFNode B (updatePTM ptm s r tr) (max maxState tr.nxt.val) false c &&
    verifyTNFChildren B ptm s r maxState trs cs
  | _, _ => false
end

/-- Top-level certificate-tree verifier for `BB(n, 2) ≤ B`. -/
def verifyTNF (n B : ℕ) (cert : TNFCert) : Bool :=
  verifyTNFNode (n := n) B (emptyPTM n 2) 0 true cert

/-! ### 3. Certificate-tree TNF verifier (`verifyTNF3`) for ternary TMs (`m = 3`) -/

/-- Certificate tree for a ternary (`m = 3`) TNF proof. -/
inductive TNFCert3 where
  | haltLeaf (k : ℕ)
  | loop (cert : LoopCert)
  | ngram (cert : NGramCert)
  | ctl3 (inv : List CTLEntry3)
  | branch (k : ℕ) (children : List TNFCert3)
  deriving Repr

mutual
/-- Verify a `TNFCert3` against a ternary partial TM `ptm`. -/
def verifyTNF3Node {n : ℕ} (B : ℕ) (ptm : PartialTM n 3) (maxState : ℕ) (isRoot : Bool) :
    TNFCert3 → Bool
  | .haltLeaf k =>
    if !(k + 1 ≤ B) then false
    else if !(countUndef ptm ≤ 1) then false
    else
      match runPartial ptm ⟨0, 0, 0⟩ k with
      | none => false
      | some c =>
        if hs : c.s < n then
          (ptm ⟨c.s, hs⟩ ⟨c.R % 3, Nat.mod_lt _ (by omega)⟩).isNone
        else false
  | .loop cert => checkLoopCert ptm cert
  | .ngram cert => checkNGramCPS (by omega) ptm cert
  | .ctl3 inv => checkCTL3 ptm inv
  | .branch k children =>
    if !(k + 1 ≤ B) then false
    else
      match runPartial ptm ⟨0, 0, 0⟩ k with
      | none => false
      | some c =>
        if hs : c.s < n then
          let s : Fin n := ⟨c.s, hs⟩
          let r : Fin 3 := ⟨c.R % 3, Nat.mod_lt _ (by omega)⟩
          if (ptm s r).isNone then
            verifyTNF3Children B ptm s r maxState (branchTransitions n 3 maxState isRoot) children
          else false
        else false

/-- Check a list of ternary `(tr, child)` pairs in lockstep. -/
def verifyTNF3Children {n : ℕ} (B : ℕ) (ptm : PartialTM n 3) (s : Fin n) (r : Fin 3)
    (maxState : ℕ) : List (Trans n 3) → List TNFCert3 → Bool
  | [], [] => true
  | tr :: trs, c :: cs =>
    verifyTNF3Node B (updatePTM ptm s r tr) (max maxState tr.nxt.val) false c &&
    verifyTNF3Children B ptm s r maxState trs cs
  | _, _ => false
end

/-- Top-level certificate-tree verifier for `BB(n, 3) ≤ B`. -/
def verifyTNF3 (n B : ℕ) (cert : TNFCert3) : Bool :=
  verifyTNF3Node (n := n) B (emptyPTM n 3) 0 true cert

lemma verifyTNF3Children_nil {n : ℕ} (B : ℕ) (ptm : PartialTM n 3) (s : Fin n) (r : Fin 3)
    (ms : ℕ) : verifyTNF3Children B ptm s r ms [] [] = true := rfl

lemma verifyTNF3Children_cons {n : ℕ} (B : ℕ) (ptm : PartialTM n 3) (s : Fin n) (r : Fin 3)
    (ms ms' : ℕ) (tr : Trans n 3) (trs : List (Trans n 3)) (c : TNFCert3) (cs : List TNFCert3)
    (hms : max ms tr.nxt.val = ms')
    (h1 : verifyTNF3Node B (updatePTM ptm s r tr) ms' false c = true)
    (h2 : verifyTNF3Children B ptm s r ms trs cs = true) :
    verifyTNF3Children B ptm s r ms (tr :: trs) (c :: cs) = true := by
  simp [verifyTNF3Children, hms, h1, h2]

lemma verifyTNF3Node_branch {n : ℕ} (B : ℕ) (ptm : PartialTM n 3) (maxState : ℕ) (isRoot : Bool)
    (k : ℕ) (children : List TNFCert3) (s : Fin n) (r : Fin 3) (trs : List (Trans n 3))
    (hk : k + 1 ≤ B)
    (hrun : (match runPartial ptm ⟨0, 0, 0⟩ k with
      | none => false
      | some c =>
        if hs : c.s < n then
          decide (⟨c.s, hs⟩ = s) &&
          decide (⟨c.R % 3, Nat.mod_lt _ (by omega)⟩ = r) &&
          (ptm s r).isNone
        else false) = true)
    (htrs : branchTransitions n 3 maxState isRoot = trs)
    (hch : verifyTNF3Children B ptm s r maxState trs children = true) :
    verifyTNF3Node B ptm maxState isRoot (.branch k children) = true := by
  unfold verifyTNF3Node
  simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases h : runPartial ptm ⟨0, 0, 0⟩ k with
  | none => simp [h] at hrun
  | some c =>
    simp only [h] at hrun ⊢
    split at hrun
    · rename_i hs
      simp only [hs, ↓reduceDIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrun
      rcases hrun with ⟨⟨hs_eq, hr_eq⟩, hnone⟩
      rw [hs_eq, hr_eq, hnone, htrs]
      simpa using hch
    · simp at hrun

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

lemma runPartial_state_le {n m : ℕ} {ptm : PartialTM n m} {maxState : ℕ}
    (hms : MaxStateBound ptm maxState) {k : ℕ} {c : Cfg}
    (hrun : runPartial ptm ⟨0, 0, 0⟩ k = some c) : c.s ≤ maxState := by
  induction k generalizing c with
  | zero =>
    simp only [runPartial, Option.some.injEq] at hrun
    rw [← hrun]; exact Nat.zero_le _
  | succ k ih =>
    rw [show k + 1 = k + 1 from rfl, runPartial_add] at hrun
    cases h0 : runPartial ptm ⟨0, 0, 0⟩ k with
    | none => simp [h0] at hrun
    | some c0 =>
      simp only [h0, Option.bind_some, runPartial] at hrun
      cases hst : stepPartial ptm c0 with
      | none => simp [hst] at hrun
      | some c1 =>
        simp only [hst, Option.some.injEq] at hrun
        subst hrun
        unfold stepPartial at hst
        split_ifs at hst with hs hm
        cases htr : ptm ⟨c0.s, hs⟩ ⟨c0.R % m, Nat.mod_lt _ hm⟩ with
        | none => simp [htr] at hst
        | some tr =>
          simp only [htr, Option.some.injEq] at hst
          rw [← hst]
          exact (hms _ _ tr htr).2

lemma allNonHalting_update {n m : ℕ} {ptm : PartialTM n m} (h : AllNonHalting ptm)
    (s : Fin n) (r : Fin m) (tr : Trans n m) (htr : tr.nxt.val < n) :
    AllNonHalting (updatePTM ptm s r tr) := by
  intro s1 r1 tr1 htr1
  unfold updatePTM at htr1
  split_ifs at htr1
  · cases htr1; exact htr
  · exact h s1 r1 tr1 htr1

lemma maxStateBound_update {n m : ℕ} {ptm : PartialTM n m} {maxState : ℕ}
    (h : MaxStateBound ptm maxState) (s : Fin n) (r : Fin m) (tr : Trans n m)
    (hs : s.val ≤ maxState) :
    MaxStateBound (updatePTM ptm s r tr) (max maxState tr.nxt.val) := by
  intro s1 r1 tr1 htr1
  unfold updatePTM at htr1
  split_ifs at htr1 with hsr
  · rcases hsr with ⟨rfl, rfl⟩
    cases htr1
    exact ⟨le_trans hs (le_max_left _ _), le_max_right _ _⟩
  · have ⟨h1, h2⟩ := h s1 r1 tr1 htr1
    exact ⟨le_trans h1 (le_max_left _ _), le_trans h2 (le_max_left _ _)⟩

private lemma matchesM_update {n m : ℕ} {M : FullTM n m} {ptm : PartialTM n m}
    (hmatch : MatchesM M ptm) (s : Fin n) (r : Fin m) (tr : Trans n m)
    (hM : M s r = tr) :
    MatchesM M (updatePTM ptm s r tr) := by
  intro s1 r1 tr1 h1
  unfold updatePTM at h1
  split_ifs at h1 with hsr
  · rcases hsr with ⟨rfl, rfl⟩
    cases h1
    exact hM
  · exact hmatch s1 r1 tr1 h1

private lemma matchesM_swapState_of_maxStateBound {n m : ℕ} {M : FullTM n m} {ptm : PartialTM n m}
    {maxState : ℕ} (hmatch : MatchesM M ptm) (hms : MaxStateBound ptm maxState)
    (a b : Fin n) (ha : maxState < a.val) (hb : maxState < b.val) :
    MatchesM (M.swapState a b) ptm := by
  intro s1 r1 tr1 htr1
  have ⟨hs1, hnxt1⟩ := hms s1 r1 tr1 htr1
  have hs1a : s1 ≠ a := fun h ↦ by subst h; omega
  have hs1b : s1 ≠ b := fun h ↦ by subst h; omega
  have hM1 : M s1 r1 = tr1 := hmatch s1 r1 tr1 htr1
  unfold FullTM.swapState swapFin
  simp only [hs1a, hs1b, ↓reduceIte, hM1]
  unfold Trans.swapState
  have hlt : tr1.nxt.val < n := by
    have : tr1.nxt.val ≤ maxState := hnxt1
    omega
  have hna : (⟨tr1.nxt.val, hlt⟩ : Fin n) ≠ a := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hnb : (⟨tr1.nxt.val, hlt⟩ : Fin n) ≠ b := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp only [hlt, ↓reduceDIte, swapFin, hna, hnb, ↓reduceIte]

private lemma mem_branchTransitions {n m maxState : ℕ} {isRoot : Bool} {tr : Trans n m}
    (hlt : tr.nxt.val < n) (hms : tr.nxt.val ≤ maxState + 1)
    (hdir : isRoot = true → tr.dir.val = 1) :
    tr ∈ branchTransitions n m maxState isRoot := by
  unfold branchTransitions
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, List.mem_filter,
    decide_eq_true_eq]
  refine ⟨tr.out, tr.dir, ?_, ⟨tr.nxt.val, hlt⟩, hms, ?_⟩
  · cases isRoot
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      rcases show tr.dir.val = 0 ∨ tr.dir.val = 1 by omega with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    · simp only [↓reduceIte, List.mem_singleton]
      exact Fin.ext (hdir rfl)
  · cases tr; rfl

private lemma runPartial_update_preserved {n m : ℕ} (hm : 0 < m) {ptm : PartialTM n m}
    {s : Fin n} {r : Fin m} (hnone : ptm s r = none) (tr : Trans n m)
    {c0 c1 : Cfg} {a : ℕ} (h : runPartial ptm c0 a = some c1) :
    runPartial (updatePTM ptm s r tr) c0 a = some c1 := by
  induction a generalizing c0 with
  | zero => exact h
  | succ a iha =>
    simp only [runPartial] at h ⊢
    cases hst : stepPartial ptm c0 with
    | none => simp [hst] at h
    | some c2 =>
      simp only [hst] at h
      have hst' : stepPartial (updatePTM ptm s r tr) c0 = some c2 := by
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
      exact iha h

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma loopCert_sound {n m : ℕ} {M : FullTM n m} {t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : MatchesM M ptm) (hrun : TraceRunM M t cfg)
    {cert : LoopCert} (hcheck : checkLoopCert ptm cert = true) : False := by
  cases cert with
  | cycler t0 p => exact cycler_sound hmatch hrun hcheck
  | transR t0 p w0 => exact transCyclerR_sound hmatch hrun hcheck
  | transL t0 p w0 => exact transCyclerL_sound hmatch hrun hcheck

/-- Helper: at an undefined slot `(s, r)` reached at step `k` with `k + 1 ≤ B`, if `M s r` is
    a halting transition, then `t ≤ B`. -/
lemma undef_halt_case {n m : ℕ} (hm : 0 < m) {B k : ℕ} (hk : k + 1 ≤ B)
    {M : FullTM n m} {t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hmatch : MatchesM M ptm) (hrun : TraceRunM M t cfg)
    {c : Cfg} {s : Fin n} {r : Fin m}
    (hrun_k : runPartial ptm ⟨0, 0, 0⟩ k = some c)
    (hcs : c.s = s.val) (hcR : c.R % m = r.val) (hnone : ptm s r = none)
    (hhalt : (M s r).nxt.val = n) : t ≤ (B : V) := by
  let trH : Trans n m := M s r
  have hmatch' : MatchesM M (updatePTM ptm s r trH) := matchesM_update hmatch s r trH rfl
  have hrun_k' : runPartial (updatePTM ptm s r trH) ⟨0, 0, 0⟩ k = some c :=
    runPartial_update_preserved hm hnone trH hrun_k
  have hstep_halt : stepPartial (updatePTM ptm s r trH) c =
      some ⟨trH.nxt.val, (tapeStepNat m trH.dir.val trH.out.val c.L c.R).1,
        (tapeStepNat m trH.dir.val trH.out.val c.L c.R).2⟩ := by
    unfold stepPartial
    have hcs_lt : c.s < n := by rw [hcs]; exact s.isLt
    simp only [hcs_lt, hm, ↓reduceDIte]
    have hsr1 : (⟨c.s, hcs_lt⟩ : Fin n) = s := Fin.ext hcs
    have hsr2 : (⟨c.R % m, Nat.mod_lt _ hm⟩ : Fin m) = r := Fin.ext hcR
    simp only [hsr1, hsr2, updatePTM, and_self, ↓reduceIte]
  have hrun_k1 : runPartial (updatePTM ptm s r trH) ⟨0, 0, 0⟩ (k + 1) =
      some ⟨trH.nxt.val, (tapeStepNat m trH.dir.val trH.out.val c.L c.R).1,
        (tapeStepNat m trH.dir.val trH.out.val c.L c.R).2⟩ := by
    rw [runPartial_add, hrun_k']
    simp [runPartial, hstep_halt]
  have ht_eq := halt_time_eq_of_runPartial hmatch' hrun hrun_k1 hhalt
  rw [ht_eq]
  exact nat_le hk

/-- Helper: if `(s, r)` is the last undefined transition and `M s r` is non-halting, contradiction. -/
private lemma undef_last_nonhalt_case {n m : ℕ} (hn : 0 < n)
    {M : FullTM n m} {t : V} {cfg : V → V} {ptm : PartialTM n m}
    (hnh : AllNonHalting ptm) (hmatch : MatchesM M ptm) (hrun : TraceRunM M t cfg)
    {s : Fin n} {r : Fin m} (hnone : ptm s r = none) (hcu : countUndef ptm ≤ 1)
    (hs'_lt : (M s r).nxt.val < n) : False := by
  have huniq := countUndef_le_one_unique ptm s r hnone hcu
  apply no_halt_of_all_nonhaltingM hn hrun
  intro s1 r1
  by_cases hsr : s1 = s ∧ r1 = r
  · rcases hsr with ⟨rfl, rfl⟩; exact hs'_lt
  · have hsome := huniq s1 r1 (by tauto)
    cases htr1 : ptm s1 r1 with
    | none => simp [htr1] at hsome
    | some tr1 =>
      rw [hmatch s1 r1 tr1 htr1]
      exact hnh s1 r1 tr1 htr1

/-- Helper: reduce a non-halting `(M, cfg)` at undefined slot `(s, r)` via mirror (at root) and
    state-swap (if `nxt > maxState + 1`) so it matches a transition `tr ∈ branchTransitions`. -/
lemma symmetry_reduce_branch {n m : ℕ} (hm : 0 < m)
    {M : FullTM n m} {t : V} {cfg : V → V} {ptm : PartialTM n m}
    {maxState : ℕ} {isRoot : Bool}
    (hroot : isRoot = true → ptm = emptyPTM n m)
    (hms : MaxStateBound ptm maxState) (hmatch : MatchesM M ptm) (hrun : TraceRunM M t cfg)
    {s : Fin n} {r : Fin m} (hs_le : s.val ≤ maxState)
    (hs'_lt : (M s r).nxt.val < n) :
    ∃ (M' : FullTM n m) (cfg' : V → V) (tr : Trans n m),
      tr ∈ branchTransitions n m maxState isRoot ∧
      tr.nxt.val < n ∧
      MatchesM M' (updatePTM ptm s r tr) ∧
      TraceRunM M' t cfg' := by
  -- Step 1: Mirror symmetry if isRoot = true and (M s r).dir.val = 0
  have hstep1 : ∃ (M1 : FullTM n m) (cfg1 : V → V),
      MatchesM M1 ptm ∧ TraceRunM M1 t cfg1 ∧
      (M1 s r).nxt.val < n ∧ (isRoot = true → (M1 s r).dir.val = 1) := by
    by_cases hrt : isRoot = true
    · by_cases hd1 : (M s r).dir.val = 1
      · exact ⟨M, cfg, hmatch, hrun, hs'_lt, fun _ ↦ hd1⟩
      · have hd0 : (M s r).dir.val = 0 := by omega
        refine ⟨M.mirror, fun i ↦ mirrorCfg m (cfg i), ?_, traceRunM_mirror hm hrun, ?_, ?_⟩
        · rw [hroot hrt]; intro _ _ _ h; cases h
        · exact hs'_lt
        · intro _; unfold FullTM.mirror Trans.mirror; dsimp; omega
    · exact ⟨M, cfg, hmatch, hrun, hs'_lt, fun h ↦ absurd h hrt⟩
  rcases hstep1 with ⟨M1, cfg1, hmatch1, hrun1, hs1_lt, hdir1⟩
  -- Step 2: State-swap symmetry if (M1 s r).nxt.val > maxState + 1
  by_cases hle : (M1 s r).nxt.val ≤ maxState + 1
  · exact ⟨M1, cfg1, M1 s r, mem_branchTransitions hs1_lt hle hdir1, hs1_lt,
      matchesM_update hmatch1 s r (M1 s r) rfl, hrun1⟩
  · let a : Fin n := ⟨maxState + 1, by omega⟩
    let b : Fin n := ⟨(M1 s r).nxt.val, hs1_lt⟩
    have ha0 : a.val ≠ 0 := by dsimp [a]; omega
    have hb0 : b.val ≠ 0 := by dsimp [b]; omega
    have hsa : s ≠ a := fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega
    have hsb : s ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega
    let M2 := M1.swapState a b
    let cfg2 := fun i ↦ swapCfg a.val b.val (cfg1 i)
    have hmatch2 : MatchesM M2 ptm :=
      matchesM_swapState_of_maxStateBound hmatch1 hms a b (by dsimp [a]; omega) (by dsimp [b]; omega)
    have hrun2 : TraceRunM M2 t cfg2 := traceRunM_swapState a b ha0 hb0 hrun1
    have hM2_sr : M2 s r = ⟨(M1 s r).out, (M1 s r).dir, ⟨a.val, by omega⟩⟩ := by
      unfold M2 FullTM.swapState Trans.swapState swapFin
      simp only [hsa, hsb, ↓reduceIte, hs1_lt, ↓reduceDIte]
      have hba : b ≠ a := fun h ↦ by
        have := congrArg Fin.val h; dsimp [a, b] at this; omega
      have hbb : (⟨(M1 s r).nxt.val, hs1_lt⟩ : Fin n) = b := rfl
      simp only [hbb, hba, ↓reduceIte]
    have hM2_lt : (M2 s r).nxt.val < n := by rw [hM2_sr]; exact a.isLt
    have hM2_le : (M2 s r).nxt.val ≤ maxState + 1 := by rw [hM2_sr]
    have hM2_dir : isRoot = true → (M2 s r).dir.val = 1 := by rw [hM2_sr]; exact hdir1
    exact ⟨M2, cfg2, M2 s r, mem_branchTransitions hM2_lt hM2_le hM2_dir, hM2_lt,
      matchesM_update hmatch2 s r (M2 s r) rfl, hrun2⟩

/-- Soundness of `decideTNFNode` in any model `V ⊧* 𝗜𝚺₀`. -/
lemma decideTNFNode_sound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (B maxSteps maxW : ℕ)
    {t : V} (fuel : ℕ) (ptm : PartialTM n m) (maxState : ℕ) (isRoot : Bool)
    (hroot : isRoot = true → ptm = emptyPTM n m)
    (hnh : AllNonHalting ptm) (hms : MaxStateBound ptm maxState)
    (hdec : decideTNFNode hm B maxSteps maxW ptm maxState isRoot fuel = true) :
    ∀ (M : FullTM n m) (cfg : V → V), MatchesM M ptm → TraceRunM M t cfg → t ≤ (B : V) := by
  induction fuel generalizing ptm maxState isRoot with
  | zero =>
    intro M cfg hmatch hrun
    unfold decideTNFNode at hdec
    cases hsim : simUntilUndef hm ptm maxSteps with
    | undef k c s r =>
      simp only [hsim, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases hdec with ⟨hk, hcu⟩
      have ⟨hrun_k, hcs, hcR, hnone⟩ := simUntilUndef_go_spec hm ptm 0 ⟨0, 0, 0⟩ [⟨0, 0, 0⟩]
        maxSteps rfl hsim
      by_cases hs'n : (M s r).nxt.val = n
      · exact undef_halt_case hm hk hmatch hrun hrun_k hcs hcR hnone hs'n
      · exact False.elim (undef_last_nonhalt_case hn hnh hmatch hrun hnone hcu (by omega))
    | ranOut arr =>
      simp only [hsim] at hdec
      cases hcert : findLoopCert ptm arr maxW with
      | none => simp [hcert] at hdec
      | some cert =>
        simp only [hcert] at hdec
        exact False.elim (loopCert_sound hmatch hrun hdec)
  | succ fuel' ih =>
    intro M cfg hmatch hrun
    unfold decideTNFNode at hdec
    cases hsim : simUntilUndef hm ptm maxSteps with
    | undef k c s r =>
      simp only [hsim] at hdec
      by_cases hk : k + 1 ≤ B
      swap; · simp [hk] at hdec
      simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec
      have ⟨hrun_k, hcs, hcR, hnone⟩ := simUntilUndef_go_spec hm ptm 0 ⟨0, 0, 0⟩ [⟨0, 0, 0⟩]
        maxSteps rfl hsim
      by_cases hs'n : (M s r).nxt.val = n
      · exact undef_halt_case hm hk hmatch hrun hrun_k hcs hcR hnone hs'n
      · have hs'_lt : (M s r).nxt.val < n := by omega
        by_cases hcu : countUndef ptm ≤ 1
        · exact False.elim (undef_last_nonhalt_case hn hnh hmatch hrun hnone hcu hs'_lt)
        · simp only [hcu, ↓reduceIte, List.all_eq_true] at hdec
          have hs_le : s.val ≤ maxState := hcs ▸ runPartial_state_le hms hrun_k
          obtain ⟨M', cfg', tr, htr_mem, htr_lt, hmatch', hrun'⟩ :=
            symmetry_reduce_branch hm hroot hms hmatch hrun hs_le hs'_lt
          exact ih (updatePTM ptm s r tr) (max maxState tr.nxt.val) false
            (fun h ↦ by cases h)
            (allNonHalting_update hnh s r tr htr_lt)
            (maxStateBound_update hms s r tr hs_le)
            (hdec tr htr_mem) M' cfg' hmatch' hrun'
    | ranOut arr =>
      simp only [hsim] at hdec
      cases hcert : findLoopCert ptm arr maxW with
      | none => simp [hcert] at hdec
      | some cert =>
        simp only [hcert] at hdec
        exact False.elim (loopCert_sound hmatch hrun hdec)

/-- Top-level soundness theorem for `decideTNF`. -/
theorem decideTNF_sound (n m B maxSteps maxW : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hdec : decideTNF n m B maxSteps maxW hm = true) :
    ∀ mc md : V, IsTM n m mc md → ∀ t : V, HaltsAt n m mc md t → t ≤ (B : V) := by
  intro mc md htm t hhalts
  obtain ⟨M, cfg, hrun⟩ := traceRunM_of_haltsAt htm hhalts
  exact decideTNFNode_sound hn hm B maxSteps maxW (n * m) (emptyPTM n m) 0 true
    (fun _ ↦ rfl) (fun _ _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) hdec
    M cfg (fun _ _ _ h ↦ by cases h) hrun

private lemma verifyTNFChildren_mem {n : ℕ} {B : ℕ} {ptm : PartialTM n 2} {s : Fin n} {r : Fin 2}
    {maxState : ℕ} {trs : List (Trans n 2)} {cs : List TNFCert}
    (h : verifyTNFChildren B ptm s r maxState trs cs = true)
    {tr : Trans n 2} (hmem : tr ∈ trs) :
    ∃ c ∈ cs, verifyTNFNode B (updatePTM ptm s r tr) (max maxState tr.nxt.val) false c = true := by
  induction trs generalizing cs with
  | nil => cases hmem
  | cons tr0 trs ih =>
    cases cs with
    | nil => simp [verifyTNFChildren] at h
    | cons c0 cs =>
      simp only [verifyTNFChildren, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨c0, List.mem_cons_self .., h.1⟩
      · obtain ⟨c, hc_mem, hc_ok⟩ := ih h.2 hmem'
        exact ⟨c, List.mem_cons_of_mem c0 hc_mem, hc_ok⟩

/-- Soundness of `verifyTNFNode` in any model `V ⊧* 𝗜𝚺₀`. -/
lemma verifyTNFNode_sound {n : ℕ} (hn : 0 < n) (B : ℕ) {t : V} (cert : TNFCert) :
    ∀ (ptm : PartialTM n 2) (maxState : ℕ) (isRoot : Bool),
      (isRoot = true → ptm = emptyPTM n 2) →
      AllNonHalting ptm →
      MaxStateBound ptm maxState →
      verifyTNFNode B ptm maxState isRoot cert = true →
      ∀ (M : FullTM n 2) (cfg : V → V), MatchesM M ptm → TraceRunM M t cfg → t ≤ (B : V) := by
  match cert with
  | .haltLeaf k =>
    intro ptm maxState isRoot _ hnh _ hver M cfg hmatch hrun
    simp only [verifyTNFNode] at hver
    by_cases hk : k + 1 ≤ B
    swap; · simp [hk] at hver
    by_cases hcu : countUndef ptm ≤ 1
    swap; · simp [hk, hcu] at hver
    simp only [hk, hcu, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
    cases hrun_k : runPartial ptm ⟨0, 0, 0⟩ k with
    | none => simp [hrun_k] at hver
    | some c =>
      simp only [hrun_k] at hver
      by_cases hs : c.s < n
      swap; · simp [hs] at hver
      simp only [hs, ↓reduceDIte] at hver
      let s : Fin n := ⟨c.s, hs⟩
      let r : Fin 2 := ⟨c.R % 2, Nat.mod_lt _ (by omega)⟩
      have hnone : ptm s r = none := Option.isNone_iff_eq_none.mp hver
      by_cases hs'n : (M s r).nxt.val = n
      · exact undef_halt_case (by omega) hk hmatch hrun hrun_k rfl rfl hnone hs'n
      · exact False.elim (undef_last_nonhalt_case hn hnh hmatch hrun hnone hcu (by omega))
  | .loop lcert =>
    intro ptm _ _ _ _ _ hver M cfg hmatch hrun
    simp only [verifyTNFNode] at hver
    exact False.elim (loopCert_sound hmatch hrun hver)
  | .ctl inv =>
    intro ptm _ _ _ _ _ hver M cfg hmatch hrun
    simp only [verifyTNFNode] at hver
    exact False.elim (ctl_sound hmatch hrun hver)
  | .ngram ncert =>
    intro ptm _ _ _ _ _ hver M cfg hmatch hrun
    simp only [verifyTNFNode] at hver
    have := hrun.def_cfg
    have := hrun.bdd_cfg
    exact False.elim (ngramCPS_sound (Or.inl rfl) ptm ncert hver M hmatch hrun)
  | .branch k children =>
    intro ptm maxState isRoot hroot hnh hms hver M cfg hmatch hrun
    simp only [verifyTNFNode] at hver
    by_cases hk : k + 1 ≤ B
    swap; · simp [hk] at hver
    simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
    cases hrun_k : runPartial ptm ⟨0, 0, 0⟩ k with
    | none => simp [hrun_k] at hver
    | some c =>
      simp only [hrun_k] at hver
      by_cases hs : c.s < n
      swap; · simp [hs] at hver
      simp only [hs, ↓reduceDIte] at hver
      let s : Fin n := ⟨c.s, hs⟩
      let r : Fin 2 := ⟨c.R % 2, Nat.mod_lt _ (by omega)⟩
      by_cases hnoneB : (ptm s r).isNone = true
      swap; · simp [s, r, hnoneB] at hver
      simp only [s, r, hnoneB, ↓reduceIte] at hver
      have hnone : ptm s r = none := Option.isNone_iff_eq_none.mp hnoneB
      by_cases hs'n : (M s r).nxt.val = n
      · exact undef_halt_case (by omega) hk hmatch hrun hrun_k rfl rfl hnone hs'n
      · have hs'_lt : (M s r).nxt.val < n := by omega
        have hs_le : s.val ≤ maxState := runPartial_state_le hms hrun_k
        obtain ⟨M', cfg', tr, htr_mem, htr_lt, hmatch', hrun'⟩ :=
          symmetry_reduce_branch (by omega) hroot hms hmatch hrun hs_le hs'_lt
        obtain ⟨child, hchild_mem, hchild_ok⟩ := verifyTNFChildren_mem hver htr_mem
        exact verifyTNFNode_sound hn B child (updatePTM ptm s r tr)
          (max maxState tr.nxt.val) false (fun h ↦ by cases h)
          (allNonHalting_update hnh s r tr htr_lt)
          (maxStateBound_update hms s r tr hs_le)
          hchild_ok M' cfg' hmatch' hrun'

/-- Top-level soundness theorem for `verifyTNF`. -/
theorem verifyTNF_sound (n B : ℕ) (hn : 0 < n) (cert : TNFCert)
    (hver : verifyTNF n B cert = true) :
    ∀ mc md : V, IsTM n 2 mc md → ∀ t : V, HaltsAt n 2 mc md t → t ≤ (B : V) := by
  intro mc md htm t hhalts
  obtain ⟨M, cfg, hrun⟩ := traceRunM_of_haltsAt htm hhalts
  exact verifyTNFNode_sound hn B cert (emptyPTM n 2) 0 true
    (fun _ ↦ rfl) (fun _ _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) hver
    M cfg (fun _ _ _ h ↦ by cases h) hrun

private lemma verifyTNF3Children_mem {n : ℕ} {B : ℕ} {ptm : PartialTM n 3} {s : Fin n} {r : Fin 3}
    {maxState : ℕ} {trs : List (Trans n 3)} {cs : List TNFCert3}
    (h : verifyTNF3Children B ptm s r maxState trs cs = true)
    {tr : Trans n 3} (hmem : tr ∈ trs) :
    ∃ c ∈ cs, verifyTNF3Node B (updatePTM ptm s r tr) (max maxState tr.nxt.val) false c = true := by
  induction trs generalizing cs with
  | nil => cases hmem
  | cons tr0 trs ih =>
    cases cs with
    | nil => simp [verifyTNF3Children] at h
    | cons c0 cs =>
      simp only [verifyTNF3Children, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨c0, List.mem_cons_self .., h.1⟩
      · obtain ⟨c, hc_mem, hc_ok⟩ := ih h.2 hmem'
        exact ⟨c, List.mem_cons_of_mem c0 hc_mem, hc_ok⟩

/-- Soundness of `verifyTNF3Node` in any model `V ⊧* 𝗜𝚺₀`. -/
lemma verifyTNF3Node_sound {n : ℕ} (hn : 0 < n) (B : ℕ) {t : V} (cert : TNFCert3) :
    ∀ (ptm : PartialTM n 3) (maxState : ℕ) (isRoot : Bool),
      (isRoot = true → ptm = emptyPTM n 3) →
      AllNonHalting ptm →
      MaxStateBound ptm maxState →
      verifyTNF3Node B ptm maxState isRoot cert = true →
      ∀ (M : FullTM n 3) (cfg : V → V), MatchesM M ptm → TraceRunM M t cfg → t ≤ (B : V) := by
  match cert with
  | .haltLeaf k =>
    intro ptm maxState isRoot _ hnh _ hver M cfg hmatch hrun
    simp only [verifyTNF3Node] at hver
    by_cases hk : k + 1 ≤ B
    swap; · simp [hk] at hver
    by_cases hcu : countUndef ptm ≤ 1
    swap; · simp [hk, hcu] at hver
    simp only [hk, hcu, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
    cases hrun_k : runPartial ptm ⟨0, 0, 0⟩ k with
    | none => simp [hrun_k] at hver
    | some c =>
      simp only [hrun_k] at hver
      by_cases hs : c.s < n
      swap; · simp [hs] at hver
      simp only [hs, ↓reduceDIte] at hver
      let s : Fin n := ⟨c.s, hs⟩
      let r : Fin 3 := ⟨c.R % 3, Nat.mod_lt _ (by omega)⟩
      have hnone : ptm s r = none := Option.isNone_iff_eq_none.mp hver
      by_cases hs'n : (M s r).nxt.val = n
      · exact undef_halt_case (by omega) hk hmatch hrun hrun_k rfl rfl hnone hs'n
      · exact False.elim (undef_last_nonhalt_case hn hnh hmatch hrun hnone hcu (by omega))
  | .loop lcert =>
    intro ptm _ _ _ _ _ hver M cfg hmatch hrun
    simp only [verifyTNF3Node] at hver
    exact False.elim (loopCert_sound hmatch hrun hver)
  | .ngram ncert =>
    intro ptm _ _ _ _ _ hver M cfg hmatch hrun
    simp only [verifyTNF3Node] at hver
    have := hrun.def_cfg
    have := hrun.bdd_cfg
    exact False.elim (ngramCPS_sound (Or.inr rfl) ptm ncert hver M hmatch hrun)
  | .ctl3 inv =>
    intro ptm _ _ _ _ _ hver M cfg hmatch hrun
    simp only [verifyTNF3Node] at hver
    have := hrun.def_cfg
    have := hrun.bdd_cfg
    exact False.elim (ctl3_sound ptm inv hver M hmatch hrun)
  | .branch k children =>
    intro ptm maxState isRoot hroot hnh hms hver M cfg hmatch hrun
    simp only [verifyTNF3Node] at hver
    by_cases hk : k + 1 ≤ B
    swap; · simp [hk] at hver
    simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
    cases hrun_k : runPartial ptm ⟨0, 0, 0⟩ k with
    | none => simp [hrun_k] at hver
    | some c =>
      simp only [hrun_k] at hver
      by_cases hs : c.s < n
      swap; · simp [hs] at hver
      simp only [hs, ↓reduceDIte] at hver
      let s : Fin n := ⟨c.s, hs⟩
      let r : Fin 3 := ⟨c.R % 3, Nat.mod_lt _ (by omega)⟩
      by_cases hnoneB : (ptm s r).isNone = true
      swap; · simp [s, r, hnoneB] at hver
      simp only [s, r, hnoneB, ↓reduceIte] at hver
      have hnone : ptm s r = none := Option.isNone_iff_eq_none.mp hnoneB
      by_cases hs'n : (M s r).nxt.val = n
      · exact undef_halt_case (by omega) hk hmatch hrun hrun_k rfl rfl hnone hs'n
      · have hs'_lt : (M s r).nxt.val < n := by omega
        have hs_le : s.val ≤ maxState := runPartial_state_le hms hrun_k
        obtain ⟨M', cfg', tr, htr_mem, htr_lt, hmatch', hrun'⟩ :=
          symmetry_reduce_branch (by omega) hroot hms hmatch hrun hs_le hs'_lt
        obtain ⟨child, hchild_mem, hchild_ok⟩ := verifyTNF3Children_mem hver htr_mem
        exact verifyTNF3Node_sound hn B child (updatePTM ptm s r tr)
          (max maxState tr.nxt.val) false (fun h ↦ by cases h)
          (allNonHalting_update hnh s r tr htr_lt)
          (maxStateBound_update hms s r tr hs_le)
          hchild_ok M' cfg' hmatch' hrun'

/-- Top-level soundness theorem for `verifyTNF3`. -/
theorem verifyTNF3_sound (n B : ℕ) (hn : 0 < n) (cert : TNFCert3)
    (hver : verifyTNF3 n B cert = true) :
    ∀ mc md : V, IsTM n 3 mc md → ∀ t : V, HaltsAt n 3 mc md t → t ≤ (B : V) := by
  intro mc md htm t hhalts
  obtain ⟨M, cfg, hrun⟩ := traceRunM_of_haltsAt htm hhalts
  exact verifyTNF3Node_sound hn B cert (emptyPTM n 3) 0 true
    (fun _ ↦ rfl) (fun _ _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) hver
    M cfg (fun _ _ _ h ↦ by cases h) hrun

/-! ### Generic concrete lower-bound witness verification -/

def pairNat (a b : ℕ) : ℕ :=
  if a < b then b * b + a else a * a + a + b

def pair3Nat (a b c : ℕ) : ℕ :=
  pairNat a (pairNat b c)

def betaNat (c d i : ℕ) : ℕ :=
  c % (1 + (i + 1) * d)

/-- Computable checker for a concrete lower-bound witness `(mc, md, wc, wd)` halting in `k` steps. -/
def checkLowerBound (n m k mc md wc wd : ℕ) (ptm : PartialTM n m) : Bool :=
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

/-- Soundness of `checkLowerBound` in any model `V ⊧* 𝗜𝚺₀`. -/
theorem lowerBound_sound {n m k mc md wc wd : ℕ} (hm : 0 < m) (ptm : PartialTM n m)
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

end Soundness

end BeaverFoundations
