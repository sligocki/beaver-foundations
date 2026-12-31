import BeaverFoundations.TNF
import BeaverFoundations.Deciders.FAR

/-!
# Fast Flat-Table TNF Certificate Verifier for `BB(4, 2) ≤ 107`

To make pure Lean kernel verification (`by decide`) of all 858,909 `BB(4, 2)` TNF nodes
fast across parallel shard files, this file represents a 4-state, 2-symbol partial TM as
a flat 8-field structure `PTM4` (so every transition lookup and update is `O(1)` rather than
a nested closure chain), precomputes the branching transition lists for each `maxState`,
and proves `verifyBB4_sound` in any model `V ⊧* 𝗜𝚺₀` using `Loops`, `NGramCPS`, and `FAR`.
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Flat 8-slot partial TM for `n = 4, m = 2` -/

/-- Flat 8-slot representation of a `PartialTM 4 2` for `O(1)` kernel lookup and update. -/
structure PTM4 where
  t00 : Option (Trans 4 2)
  t01 : Option (Trans 4 2)
  t10 : Option (Trans 4 2)
  t11 : Option (Trans 4 2)
  t20 : Option (Trans 4 2)
  t21 : Option (Trans 4 2)
  t30 : Option (Trans 4 2)
  t31 : Option (Trans 4 2)
  deriving DecidableEq, Repr

/-- The empty `PTM4` (all 8 transitions undefined). -/
def PTM4.empty : PTM4 := ⟨none, none, none, none, none, none, none, none⟩

/-- `O(1)` lookup in a `PTM4`. -/
def PTM4.toPartialTM (p : PTM4) : PartialTM 4 2
  | ⟨0, _⟩, ⟨0, _⟩ => p.t00
  | ⟨0, _⟩, ⟨1, _⟩ => p.t01
  | ⟨1, _⟩, ⟨0, _⟩ => p.t10
  | ⟨1, _⟩, ⟨1, _⟩ => p.t11
  | ⟨2, _⟩, ⟨0, _⟩ => p.t20
  | ⟨2, _⟩, ⟨1, _⟩ => p.t21
  | ⟨3, _⟩, ⟨0, _⟩ => p.t30
  | ⟨3, _⟩, ⟨1, _⟩ => p.t31

/-- `O(1)` update of slot `(s, r)` in a `PTM4`. -/
def PTM4.set (p : PTM4) (s : Fin 4) (r : Fin 2) (tr : Trans 4 2) : PTM4 :=
  match s.val, r.val with
  | 0, 0 => { p with t00 := some tr }
  | 0, 1 => { p with t01 := some tr }
  | 1, 0 => { p with t10 := some tr }
  | 1, 1 => { p with t11 := some tr }
  | 2, 0 => { p with t20 := some tr }
  | 2, 1 => { p with t21 := some tr }
  | 3, 0 => { p with t30 := some tr }
  | _, _ => { p with t31 := some tr }

/-- `O(1)` count of undefined transitions in a `PTM4`. -/
def PTM4.undefCount (p : PTM4) : ℕ :=
  (if p.t00.isNone then 1 else 0) + (if p.t01.isNone then 1 else 0) +
  (if p.t10.isNone then 1 else 0) + (if p.t11.isNone then 1 else 0) +
  (if p.t20.isNone then 1 else 0) + (if p.t21.isNone then 1 else 0) +
  (if p.t30.isNone then 1 else 0) + (if p.t31.isNone then 1 else 0)

lemma PTM4.toPartialTM_empty : PTM4.empty.toPartialTM = emptyPTM 4 2 := by
  funext s r
  rcases s with ⟨sv, hsv⟩; rcases r with ⟨rv, hrv⟩
  rcases show sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 by omega with rfl | rfl | rfl | rfl <;>
    rcases show rv = 0 ∨ rv = 1 by omega with rfl | rfl <;> rfl

lemma PTM4.toPartialTM_set (p : PTM4) (s : Fin 4) (r : Fin 2) (tr : Trans 4 2) :
    (p.set s r tr).toPartialTM = updatePTM p.toPartialTM s r tr := by
  funext s' r'
  rcases s with ⟨sv, hsv⟩; rcases r with ⟨rv, hrv⟩
  rcases s' with ⟨sv', hsv'⟩; rcases r' with ⟨rv', hrv'⟩
  rcases show sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 by omega with rfl | rfl | rfl | rfl <;>
    rcases show rv = 0 ∨ rv = 1 by omega with rfl | rfl <;>
    rcases show sv' = 0 ∨ sv' = 1 ∨ sv' = 2 ∨ sv' = 3 by omega with rfl | rfl | rfl | rfl <;>
    rcases show rv' = 0 ∨ rv' = 1 by omega with rfl | rfl <;> rfl

lemma PTM4.countUndef_eq (p : PTM4) : countUndef p.toPartialTM = p.undefCount := by
  unfold countUndef allSlots PTM4.undefCount
  simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.filter_cons,
    List.filter_nil, Fin.isValue, PTM4.toPartialTM]
  cases p.t00 <;> cases p.t01 <;> cases p.t10 <;> cases p.t11 <;>
    cases p.t20 <;> cases p.t21 <;> cases p.t30 <;> cases p.t31 <;> rfl

/-! ### Precomputed branching transition lists for `n = 4, m = 2` -/

def tr4 (out dir nxt : ℕ) (ho : out < 2 := by omega) (hd : dir < 2 := by omega)
    (hn : nxt < 5 := by omega) : Trans 4 2 :=
  ⟨⟨out, ho⟩, ⟨dir, hd⟩, ⟨nxt, hn⟩⟩

def trs4_root : List (Trans 4 2) :=
  [tr4 0 1 0, tr4 0 1 1, tr4 1 1 0, tr4 1 1 1]

def trs4_ms0 : List (Trans 4 2) :=
  [tr4 0 0 0, tr4 0 0 1, tr4 0 1 0, tr4 0 1 1,
   tr4 1 0 0, tr4 1 0 1, tr4 1 1 0, tr4 1 1 1]

def trs4_ms1 : List (Trans 4 2) :=
  [tr4 0 0 0, tr4 0 0 1, tr4 0 0 2, tr4 0 1 0, tr4 0 1 1, tr4 0 1 2,
   tr4 1 0 0, tr4 1 0 1, tr4 1 0 2, tr4 1 1 0, tr4 1 1 1, tr4 1 1 2]

def trs4_ms2 : List (Trans 4 2) :=
  [tr4 0 0 0, tr4 0 0 1, tr4 0 0 2, tr4 0 0 3, tr4 0 1 0, tr4 0 1 1, tr4 0 1 2, tr4 0 1 3,
   tr4 1 0 0, tr4 1 0 1, tr4 1 0 2, tr4 1 0 3, tr4 1 1 0, tr4 1 1 1, tr4 1 1 2, tr4 1 1 3]

/-- Fast `O(1)` lookup of `branchTransitions 4 2 maxState isRoot`. -/
def fastBranch4 (maxState : ℕ) (isRoot : Bool) : List (Trans 4 2) :=
  if isRoot then
    match maxState with
    | 0 => trs4_root
    | _ => branchTransitions 4 2 maxState true
  else
    match maxState with
    | 0 => trs4_ms0
    | 1 => trs4_ms1
    | _ => trs4_ms2

lemma fastBranch4_eq (maxState : ℕ) (isRoot : Bool) :
    fastBranch4 maxState isRoot = branchTransitions 4 2 maxState isRoot := by
  cases isRoot
  · cases maxState with
    | zero => decide
    | succ m1 =>
      cases m1 with
      | zero => decide
      | succ m2 =>
        unfold fastBranch4 branchTransitions trs4_ms2
        have hfilt : (List.finRange 4).filter (fun s' : Fin 4 ↦ decide (s'.val ≤ m2 + 1 + 1 + 1)) =
            List.finRange 4 := by
          apply List.filter_eq_self.mpr
          intro s _; simp; omega
        simp only [Bool.false_eq_true, ↓reduceIte, hfilt]
        decide
  · cases maxState with
    | zero => decide
    | succ _ => rfl

/-! ### `BB4Cert` and fast verifier `verifyBB4` -/

/-- Certificate tree for `BB(4, 2) ≤ 107`. -/
inductive BB4Cert where
  | haltLeaf (k : ℕ)
  | loop (cert : LoopCert)
  | ngram (cert : NGramCert)
  | far (cert : FARCert)
  | branch (k : ℕ) (children : List BB4Cert)
  deriving Repr

mutual
/-- Verify a `BB4Cert` against a flat `PTM4` with bound `107`. -/
def verifyBB4Node (p : PTM4) (maxState : ℕ) (isRoot : Bool) : BB4Cert → Bool
  | .haltLeaf k =>
    if !(k + 1 ≤ 107) then false
    else if !(p.undefCount ≤ 1) then false
    else
      match runPartial p.toPartialTM ⟨0, 0, 0⟩ k with
      | none => false
      | some c =>
        if hs : c.s < 4 then
          (p.toPartialTM ⟨c.s, hs⟩ ⟨c.R % 2, Nat.mod_lt _ (by omega)⟩).isNone
        else false
  | .loop cert => checkLoopCert p.toPartialTM cert
  | .ngram cert => checkNGramCPS (by omega) p.toPartialTM cert
  | .far cert => checkFAR p.toPartialTM cert
  | .branch k children =>
    if !(k + 1 ≤ 107) then false
    else
      match runPartial p.toPartialTM ⟨0, 0, 0⟩ k with
      | none => false
      | some c =>
        if hs : c.s < 4 then
          let s : Fin 4 := ⟨c.s, hs⟩
          let r : Fin 2 := ⟨c.R % 2, Nat.mod_lt _ (by omega)⟩
          if (p.toPartialTM s r).isNone then
            verifyBB4Children p s r maxState (fastBranch4 maxState isRoot) children
          else false
        else false

/-- Check a list of `(tr, child)` pairs in lockstep against flat `PTM4`. -/
def verifyBB4Children (p : PTM4) (s : Fin 4) (r : Fin 2)
    (maxState : ℕ) : List (Trans 4 2) → List BB4Cert → Bool
  | [], [] => true
  | tr :: trs, c :: cs =>
    verifyBB4Node (p.set s r tr) (max maxState tr.nxt.val) false c &&
    verifyBB4Children p s r maxState trs cs
  | _, _ => false
end

/-- Top-level fast verifier for `BB(4, 2) ≤ 107`. -/
def verifyBB4 (cert : BB4Cert) : Bool :=
  verifyBB4Node PTM4.empty 0 true cert

/-! ### Instantaneous shard-gluing lemmas (no unfolding of child certificates) -/

lemma verifyBB4Children_nil {p : PTM4} {s : Fin 4} {r : Fin 2} {ms : ℕ} :
    verifyBB4Children p s r ms [] [] = true := rfl

lemma verifyBB4Children_cons {p p' : PTM4} {s : Fin 4} {r : Fin 2}
    {ms ms' : ℕ} {tr : Trans 4 2} {trs : List (Trans 4 2)} {c : BB4Cert} {cs : List BB4Cert}
    (h1 : verifyBB4Node p' ms' false c = true)
    (h2 : verifyBB4Children p s r ms trs cs = true)
    (hp : p.set s r tr = p' := by rfl)
    (hms : max ms tr.nxt.val = ms' := by rfl) :
    verifyBB4Children p s r ms (tr :: trs) (c :: cs) = true := by
  simp [verifyBB4Children, hp, hms, h1, h2]

lemma verifyBB4Node_branch (p : PTM4) (maxState : ℕ) (isRoot : Bool)
    (k : ℕ) (children : List BB4Cert) (s : Fin 4) (r : Fin 2) (trs : List (Trans 4 2))
    (hk : k + 1 ≤ 107)
    (hrun : (match runPartial p.toPartialTM ⟨0, 0, 0⟩ k with
      | none => false
      | some c =>
        if hs : c.s < 4 then
          decide (⟨c.s, hs⟩ = s) &&
          decide (⟨c.R % 2, Nat.mod_lt _ (by omega)⟩ = r) &&
          (p.toPartialTM s r).isNone
        else false) = true)
    (htrs : fastBranch4 maxState isRoot = trs)
    (hch : verifyBB4Children p s r maxState trs children = true) :
    verifyBB4Node p maxState isRoot (.branch k children) = true := by
  unfold verifyBB4Node
  simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases h : runPartial p.toPartialTM ⟨0, 0, 0⟩ k with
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

/-! ### Soundness of `verifyBB4` in any model `V ⊧* 𝗜𝚺₀` -/

section Soundness

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

private lemma verifyBB4Children_mem {p : PTM4} {s : Fin 4} {r : Fin 2}
    {maxState : ℕ} {trs : List (Trans 4 2)} {cs : List BB4Cert}
    (h : verifyBB4Children p s r maxState trs cs = true)
    {tr : Trans 4 2} (hmem : tr ∈ trs) :
    ∃ c ∈ cs, verifyBB4Node (p.set s r tr) (max maxState tr.nxt.val) false c = true := by
  induction trs generalizing cs with
  | nil => cases hmem
  | cons tr0 trs ih =>
    cases cs with
    | nil => simp [verifyBB4Children] at h
    | cons c0 cs =>
      simp only [verifyBB4Children, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨c0, List.mem_cons_self .., h.1⟩
      · obtain ⟨c, hc_mem, hc_ok⟩ := ih h.2 hmem'
        exact ⟨c, List.mem_cons_of_mem c0 hc_mem, hc_ok⟩

/-- Soundness of `verifyBB4Node` in any model `V ⊧* 𝗜𝚺₀`. -/
lemma verifyBB4Node_sound {t : V} (cert : BB4Cert) :
    ∀ (p : PTM4) (maxState : ℕ) (isRoot : Bool),
      (isRoot = true → p.toPartialTM = emptyPTM 4 2) →
      AllNonHalting p.toPartialTM →
      MaxStateBound p.toPartialTM maxState →
      verifyBB4Node p maxState isRoot cert = true →
      ∀ (M : FullTM 4 2) (cfg : V → V),
        MatchesM M p.toPartialTM → TraceRunM M t cfg → t ≤ (107 : V) := by
  match cert with
  | .haltLeaf k =>
    intro p maxState _ _ hnh hms hver M cfg hmatch hrun
    simp only [verifyBB4Node] at hver
    by_cases hk : k + 1 ≤ 107
    swap; · simp [hk] at hver
    by_cases hcu : p.undefCount ≤ 1
    swap; · simp [hk, hcu] at hver
    simp only [hk, hcu, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
    cases hrun_k : runPartial p.toPartialTM ⟨0, 0, 0⟩ k with
    | none => simp [hrun_k] at hver
    | some c =>
      simp only [hrun_k] at hver
      by_cases hs : c.s < 4
      swap; · simp [hs] at hver
      simp only [hs, ↓reduceDIte] at hver
      have hcu' : countUndef p.toPartialTM ≤ 1 := by rw [PTM4.countUndef_eq]; exact hcu
      have hver' : verifyTNFNode 107 p.toPartialTM maxState false (.haltLeaf k) = true := by
        simp only [verifyTNFNode, hk, hcu', decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, hrun_k, hs, ↓reduceDIte]
        exact hver
      exact verifyTNFNode_sound (by omega) 107 (.haltLeaf k) p.toPartialTM maxState false
        (fun h ↦ by cases h) hnh hms hver' M cfg hmatch hrun
  | .loop lcert =>
    intro p maxState _ _ hnh hms hver M cfg hmatch hrun
    simp only [verifyBB4Node] at hver
    have hver' : verifyTNFNode 107 p.toPartialTM maxState false (.loop lcert) = true := hver
    exact verifyTNFNode_sound (by omega) 107 (.loop lcert) p.toPartialTM maxState false
      (fun h ↦ by cases h) hnh hms hver' M cfg hmatch hrun
  | .ngram ncert =>
    intro p _ _ _ _ _ hver M cfg hmatch hrun
    simp only [verifyBB4Node] at hver
    have := hrun.def_cfg
    have := hrun.bdd_cfg
    exact False.elim (ngramCPS_sound (Or.inl rfl) p.toPartialTM ncert hver M hmatch hrun)
  | .far fcert =>
    intro p _ _ _ _ _ hver M cfg hmatch hrun
    simp only [verifyBB4Node] at hver
    exact False.elim (far_sound p.toPartialTM fcert hver M hmatch hrun)
  | .branch k children =>
    intro p maxState isRoot hroot hnh hms hver M cfg hmatch hrun
    simp only [verifyBB4Node] at hver
    by_cases hk : k + 1 ≤ 107
    swap; · simp [hk] at hver
    simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
    cases hrun_k : runPartial p.toPartialTM ⟨0, 0, 0⟩ k with
    | none => simp [hrun_k] at hver
    | some c =>
      simp only [hrun_k] at hver
      by_cases hs : c.s < 4
      swap; · simp [hs] at hver
      simp only [hs, ↓reduceDIte] at hver
      let s : Fin 4 := ⟨c.s, hs⟩
      let r : Fin 2 := ⟨c.R % 2, Nat.mod_lt _ (by omega)⟩
      by_cases hnoneB : (p.toPartialTM s r).isNone = true
      swap; · simp [s, r, hnoneB] at hver
      simp only [s, r, hnoneB, ↓reduceIte] at hver
      have hnone : p.toPartialTM s r = none := Option.isNone_iff_eq_none.mp hnoneB
      by_cases hs'n : (M s r).nxt.val = 4
      · exact undef_halt_case (by omega) hk hmatch hrun hrun_k rfl rfl hnone hs'n
      · have hs'_lt : (M s r).nxt.val < 4 := by omega
        have hs_le : s.val ≤ maxState := runPartial_state_le hms hrun_k
        obtain ⟨M', cfg', tr, htr_mem, htr_lt, hmatch', hrun'⟩ :=
          symmetry_reduce_branch (by omega) hroot hms hmatch hrun hs_le hs'_lt
        rw [← fastBranch4_eq] at htr_mem
        obtain ⟨child, hchild_mem, hchild_ok⟩ := verifyBB4Children_mem hver htr_mem
        have hset : (p.set s r tr).toPartialTM = updatePTM p.toPartialTM s r tr :=
          PTM4.toPartialTM_set p s r tr
        exact verifyBB4Node_sound child (p.set s r tr)
          (max maxState tr.nxt.val) false (fun h ↦ by cases h)
          (hset ▸ allNonHalting_update hnh s r tr htr_lt)
          (hset ▸ maxStateBound_update hms s r tr hs_le)
          hchild_ok M' cfg' (hset ▸ hmatch') hrun'

/-- Top-level soundness theorem for `verifyBB4`. -/
theorem verifyBB4_sound (cert : BB4Cert) (hver : verifyBB4 cert = true) :
    ∀ mc md : V, IsTM 4 2 mc md → ∀ t : V, HaltsAt 4 2 mc md t → t ≤ (107 : V) := by
  intro mc md htm t hhalts
  obtain ⟨M, cfg, hrun⟩ := traceRunM_of_haltsAt htm hhalts
  exact verifyBB4Node_sound cert PTM4.empty 0 true
    (fun _ ↦ PTM4.toPartialTM_empty)
    (fun s r tr h ↦ by rw [PTM4.toPartialTM_empty] at h; cases h)
    (fun s r tr h ↦ by rw [PTM4.toPartialTM_empty] at h; cases h)
    hver M cfg
    (fun s r tr h ↦ by rw [PTM4.toPartialTM_empty] at h; cases h)
    hrun

end Soundness

end BeaverFoundations
