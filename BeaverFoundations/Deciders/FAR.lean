import BeaverFoundations.Model
import Foundation.FirstOrder.Arithmetic.Exponential.Pow2

/-!
# Finite Automata Reduction (`FAR`) Decider in `𝗜𝚺₀`

This file implements a computable certificate verifier `checkFAR` for binary (`m = 2`)
Turing machines using Finite Automata Reduction (a left-tape DFA `dL` and right-tape DFA `dR`
with up to 64 states each, plus a closed reachable set `sCfg ⊆ Fin n × Fin Q_L × Fin Q_R`)
and proves `far_sound` in any model `V ⊧* 𝗜𝚺₀`.

Why is `FAR` definable in `𝗜𝚺₀` without `exp`?
For a DFA with `Q ≤ 64 = 2^6` states reading a half-tape `x : V` from MSB to LSB, the
entire run of states `(s_0, s_1, ..., s_{L-1})` encoded in base `64` has value
`w < 64^L = (2^L)^6 ≤ (2 * x + 1)^6`, which is **polynomially bounded** in `x`!
Thus the existence of a valid DFA run on `x` is a `𝚺ᴬ₀` predicate in `𝗜𝚺₀`.
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Computable `FAR` certificate and verifier -/

/-- Certificate for a binary Finite Automata Reduction invariant.
    `dL` and `dR` are MSB-to-LSB DFA transition tables (`d[q] = (δ(q, 0), δ(q, 1))`)
    with `d.length ≤ 64` and `δ(0, 0) = 0`. -/
structure FARCert where
  dL : List (ℕ × ℕ)
  dR : List (ℕ × ℕ)
  sCfg : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Check that a DFA table `d` is well-formed (`1 ≤ Q ≤ 64`, `δ(0, 0) = 0`, all outputs `< Q`). -/
def validDFA (d : List (ℕ × ℕ)) : Bool :=
  let Q := d.length
  (1 ≤ Q) && (Q ≤ 64) &&
  (match d with | [] => false | (q0, _) :: _ => q0 == 0) &&
  d.all fun (a, b) ↦ (a < Q) && (b < Q)

/-- Look up `δ(q, bit)` in a DFA table `d` (returns `0` if out of range). -/
def dfaStep (d : List (ℕ × ℕ)) (q bit : ℕ) : ℕ :=
  match d[q]? with
  | none => 0
  | some (a, b) => if bit == 0 then a else b

/-- Verify that `cert` is a closed, non-halting `FAR` invariant for binary partial TM `ptm`. -/
def checkFAR {n : ℕ} (ptm : PartialTM n 2) (cert : FARCert) : Bool :=
  validDFA cert.dL &&
  validDFA cert.dR &&
  cert.sCfg.contains (0, 0, 0) &&
  let QL := cert.dL.length
  let QR := cert.dR.length
  cert.sCfg.all fun (s, qL, qR) ↦
    if hs : s < n then
      (qL < QL) && (qR < QR) &&
      (List.range QR).all fun qR' ↦
        let (r0, r1) := cert.dR.getD qR' (0, 0)
        (if r0 == qR then
          match ptm ⟨s, hs⟩ ⟨0, by omega⟩ with
          | none => false
          | some tr =>
            decide (tr.nxt.val < n) &&
            if tr.dir.val == 1 then
              cert.sCfg.contains (tr.nxt.val, dfaStep cert.dL qL tr.out.val, qR')
            else
              let qRmid := dfaStep cert.dR qR' tr.out.val
              (List.range QL).all fun qL' ↦
                let (l0, l1) := cert.dL.getD qL' (0, 0)
                (if l0 == qL then cert.sCfg.contains (tr.nxt.val, qL', dfaStep cert.dR qRmid 0) else true) &&
                (if l1 == qL then cert.sCfg.contains (tr.nxt.val, qL', dfaStep cert.dR qRmid 1) else true)
        else true) &&
        (if r1 == qR then
          match ptm ⟨s, hs⟩ ⟨1, by omega⟩ with
          | none => false
          | some tr =>
            decide (tr.nxt.val < n) &&
            if tr.dir.val == 1 then
              cert.sCfg.contains (tr.nxt.val, dfaStep cert.dL qL tr.out.val, qR')
            else
              let qRmid := dfaStep cert.dR qR' tr.out.val
              (List.range QL).all fun qL' ↦
                let (l0, l1) := cert.dL.getD qL' (0, 0)
                (if l0 == qL then cert.sCfg.contains (tr.nxt.val, qL', dfaStep cert.dR qRmid 0) else true) &&
                (if l1 == qL then cert.sCfg.contains (tr.nxt.val, qL', dfaStep cert.dR qRmid 1) else true)
        else true)
    else false

/-! ### `DFARun` semantics and soundness in `V ⊧* 𝗜𝚺₀` -/

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- `p^6`, used to index base-64 state sequences in `V ⊧* 𝗜𝚺₀`. -/
def pow6 (p : V) : V := (p * p * p) * (p * p * p)

lemma pow6_one : pow6 (1 : V) = 1 := by simp [pow6]

lemma pow6_pos {p : V} (hp : 0 < p) : 0 < pow6 p := by
  unfold pow6
  exact mul_pos (mul_pos (mul_pos hp hp) hp) (mul_pos (mul_pos hp hp) hp)

lemma pow6_two_mul (p : V) : pow6 (2 * p) = 64 * pow6 p := by
  unfold pow6
  have h64 : (2 : V) * 2 * 2 * (2 * 2 * 2) = 64 := by norm_num
  calc (2 * p * (2 * p) * (2 * p)) * (2 * p * (2 * p) * (2 * p))
      = (2 * 2 * 2 * (2 * 2 * 2)) * ((p * p * p) * (p * p * p)) := by
        simp only [mul_assoc, mul_left_comm]
    _ = 64 * ((p * p * p) * (p * p * p)) := by rw [h64]

lemma pow6_two : pow6 (2 : V) = 64 := by
  have := pow6_two_mul (1 : V)
  simpa [pow6_one] using this

/-- Division by a product `a * b` in `V ⊧* 𝗜𝚺₀`. -/
private lemma far_div_mul {x a b : V} (ha : 0 < a) (hb : 0 < b) :
    x / (a * b) = (x / a) / b := by
  set q1 := x / a
  set r1 := x % a
  set q2 := q1 / b
  set r2 := q1 % b
  have h1 : x = a * q1 + r1 := (div_add_mod x a).symm
  have hr1 : r1 < a := mod_lt x ha
  have h2 : q1 = b * q2 + r2 := (div_add_mod q1 b).symm
  have hr2 : r2 < b := mod_lt q1 hb
  have hrem_lt : a * r2 + r1 < a * b := by
    have hr2_le : r2 + 1 ≤ b := succ_le_iff_lt.mpr hr2
    calc a * r2 + r1 < a * r2 + a := add_lt_add_of_le_of_lt (le_refl _) hr1
      _ = a * (r2 + 1) := by rw [mul_add, mul_one]
      _ ≤ a * b := mul_le_mul_of_nonneg_left hr2_le zero_le
  exact div_eq_of_eq hrem_lt (by rw [h1, h2]; simp only [mul_add, mul_assoc, add_assoc])

/-- Finite disjunction encoding `δ(s_prev, bit) = s_cur` for DFA table `d`. -/
def DFAStepRel (d : List (ℕ × ℕ)) (s_prev bit s_cur : V) : Prop :=
  go 0 d
where
  go (idx : ℕ) : List (ℕ × ℕ) → Prop
    | [] => False
    | (a, b) :: rest =>
      (s_prev = (idx : V) ∧ ((bit = 0 ∧ s_cur = (a : V)) ∨ (bit = 1 ∧ s_cur = (b : V)))) ∨
      go (idx + 1) rest

instance dfaStepRel_go_definable :
    ∀ (idx : ℕ) (d : List (ℕ × ℕ)),
      𝚺ᴬ₀-Relation₃ (fun s_prev bit s_cur : V ↦ DFAStepRel.go s_prev bit s_cur idx d)
  | _, [] => by
    show 𝚺ᴬ₀-Relation₃ (fun _ _ _ : V ↦ False)
    definability
  | idx, (a, b) :: rest => by
    have := dfaStepRel_go_definable (idx + 1) rest
    show 𝚺ᴬ₀-Relation₃ (fun s_prev bit s_cur : V ↦
      (s_prev = (idx : V) ∧ ((bit = 0 ∧ s_cur = (a : V)) ∨ (bit = 1 ∧ s_cur = (b : V)))) ∨
      DFAStepRel.go s_prev bit s_cur (idx + 1) rest)
    definability

instance dfaStepRel_definable (d : List (ℕ × ℕ)) :
    𝚺ᴬ₀-Relation₃ (DFAStepRel d : V → V → V → Prop) :=
  dfaStepRel_go_definable 0 d

private lemma dfaStepRel_go_iff (d : List (ℕ × ℕ)) (idx : ℕ) (s_prev bit s_cur : V) :
    DFAStepRel.go s_prev bit s_cur idx d ↔
      ∃ j < d.length, s_prev = ((idx + j : ℕ) : V) ∧
        ((bit = 0 ∧ s_cur = ((d.getD j (0, 0)).1 : V)) ∨
         (bit = 1 ∧ s_cur = ((d.getD j (0, 0)).2 : V))) := by
  induction d generalizing idx with
  | nil => simp [DFAStepRel.go]
  | cons hd rest ih =>
    rcases hd with ⟨a, b⟩
    simp only [DFAStepRel.go, ih (idx + 1)]
    constructor
    · rintro (⟨hs, hb⟩ | ⟨j, hj, hs, hb⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using hs, by simpa using hb⟩
      · exact ⟨j + 1, Nat.succ_lt_succ hj, by
          have : idx + 1 + j = idx + (j + 1) := by omega
          rw [← this]; exact hs, by simpa using hb⟩
    · rintro ⟨j, hj, hs, hb⟩
      cases j with
      | zero => left; exact ⟨by simpa using hs, by simpa using hb⟩
      | succ j' =>
        right
        refine ⟨j', Nat.lt_of_succ_lt_succ hj, ?_, by simpa using hb⟩
        have : idx + 1 + j' = idx + (j' + 1) := by omega
        rw [this]; exact hs

lemma dfaStepRel_iff (d : List (ℕ × ℕ)) (s_prev bit s_cur : V) :
    DFAStepRel d s_prev bit s_cur ↔
      ∃ j < d.length, s_prev = (j : V) ∧
        ((bit = 0 ∧ s_cur = ((d.getD j (0, 0)).1 : V)) ∨
         (bit = 1 ∧ s_cur = ((d.getD j (0, 0)).2 : V))) := by
  unfold DFAStepRel
  simpa using dfaStepRel_go_iff d 0 s_prev bit s_cur

lemma dfaStepRel_intro {d : List (ℕ × ℕ)} {q bit : ℕ} (hq : q < d.length) (hb : bit = 0 ∨ bit = 1) :
    DFAStepRel d (q : V) (bit : V) ((dfaStep d q bit : ℕ) : V) := by
  rw [dfaStepRel_iff]
  refine ⟨q, hq, rfl, ?_⟩
  unfold dfaStep
  have hget : d[q]? = some (d.getD q (0, 0)) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
  rw [hget]
  rcases hb with rfl | rfl
  · left; simp
  · right; simp

/-- `DFARun d x q`: running DFA `d` MSB-to-LSB on `x : V` (starting from `0` on `0*`) ends in `q`.
    `𝚺ᴬ₀`-definable in `𝗜𝚺₀` since `w < ptop^6 ≤ (2*x + 1)^6`. -/
def DFARun (d : List (ℕ × ℕ)) (x : V) (q : ℕ) : Prop :=
  ∃ ptop ≤ 2 * x + 1, ∃ w < pow6 ptop,
    Pow2 ptop ∧ x < ptop ∧
    (x = 0 → q = 0) ∧
    (0 < x → w % 64 = (q : V)) ∧
    ∀ p ≤ x, Pow2 p →
      DFAStepRel d ((w / pow6 (2 * p)) % 64) ((x / p) % 2) ((w / pow6 p) % 64)

instance dfaRun_definable (d : List (ℕ × ℕ)) (q : ℕ) :
    𝚺ᴬ₀-Predicate (fun x : V ↦ DFARun d x q) := by
  unfold DFARun pow6
  definability

lemma validDFA_props {d : List (ℕ × ℕ)} (hv : validDFA d = true) :
    1 ≤ d.length ∧ d.length ≤ 64 ∧ dfaStep d 0 0 = 0 ∧
    ∀ q < d.length, (d.getD q (0, 0)).1 < d.length ∧ (d.getD q (0, 0)).2 < d.length := by
  unfold validDFA at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  rcases hv with ⟨⟨⟨h1, h64⟩, h00⟩, hall⟩
  refine ⟨h1, h64, ?_, ?_⟩
  · cases d with
    | nil => simp at h1
    | cons hd rest =>
      rcases hd with ⟨a, b⟩
      simp only [beq_iff_eq] at h00
      simp [dfaStep, h00]
  · intro q hq
    have hmem : d.getD q (0, 0) ∈ d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
      exact List.getElem_mem hq
    exact hall (d.getD q (0, 0)) hmem

lemma dfaStep_lt {d : List (ℕ × ℕ)} (hv : validDFA d = true) {q bit : ℕ} (hq : q < d.length) :
    dfaStep d q bit < d.length := by
  obtain ⟨_, _, _, hall⟩ := validDFA_props hv
  have h1 := hall q hq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at h1
  unfold dfaStep
  rw [List.getElem?_eq_getElem hq]
  by_cases hb : (bit == 0) = true
  · simp only [hb, ↓reduceIte]; exact h1.1
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact h1.2

/-- Base case: `DFARun d 0 0` holds for any DFA `d`. -/
lemma dfaRun_zero (d : List (ℕ × ℕ)) : DFARun d (0 : V) 0 := by
  refine ⟨1, by simp, 0, by simp [pow6_one], pow2_one, by simp, fun _ ↦ rfl, fun h ↦ by simp at h, ?_⟩
  intro p hp hpow
  have : p = 0 := nonpos_iff_eq_zero.mp hp
  exact absurd (this ▸ hpow.pos) (Arithmetic.lt_irrefl 0)

/-- Push a bit `b ∈ {0, 1}` onto the LSB of `x`: `DFARun d x q → DFARun d (2 * x + b) (δ(q, b))`. -/
lemma dfaRun_push {d : List (ℕ × ℕ)} (hv : validDFA d = true)
    {x : V} {q bit : ℕ} (hq : q < d.length) (hb : bit = 0 ∨ bit = 1)
    (hx : DFARun d x q) :
    DFARun d (2 * x + (bit : V)) (dfaStep d q bit) := by
  have h64_pos : (0 : V) < 64 := nat_lt (V := V) (a := 0) (b := 64) (by omega)
  have h2_pos : (0 : V) < 2 := nat_lt (V := V) (a := 0) (b := 2) (by omega)
  obtain ⟨h1, h64, h00, _⟩ := validDFA_props hv
  have hq'_lt : dfaStep d q bit < d.length := dfaStep_lt hv hq
  have hq'_lt64 : ((dfaStep d q bit : ℕ) : V) < 64 :=
    nat_lt (V := V) (a := dfaStep d q bit) (b := 64) (by omega)
  have h1_lt2 : (1 : V) < 2 := by simp
  rcases hx with ⟨ptop, hptop_le, w, hw_lt, hptop_pow, hx_lt, hx0, hxpos, hsteps⟩
  rcases zero_or_succ x with rfl | ⟨x', hx'_eq⟩
  · -- x = 0
    have hq0 : q = 0 := hx0 rfl
    subst hq0
    rcases hb with rfl | rfl
    · simp only [mul_zero, Nat.cast_zero, add_zero, h00]
      exact dfaRun_zero d
    · -- 2 * 0 + 1 = 1
      simp only [mul_zero, Nat.cast_one, zero_add]
      refine ⟨2, by simp, ((dfaStep d 0 1 : ℕ) : V), by rw [pow6_two]; exact hq'_lt64,
        pow2_two, by simp, fun h ↦ by simp at h,
        fun _ ↦ rem_eq_of_eq (q := 0) hq'_lt64 (by simp), ?_⟩
      intro p hp hpow
      have hp1 : p = 1 := le_antisymm hp (by simpa using succ_le_iff_lt.mpr hpow.pos)
      subst hp1
      rw [mul_one, pow6_two, pow6_one, Arithmetic.div_one, Arithmetic.div_one]
      have hdiv0 : ((dfaStep d 0 1 : ℕ) : V) / 64 = 0 := div_eq_of_eq (q := 0) hq'_lt64 (by simp)
      have hmod0 : (0 : V) % 64 = 0 := rem_eq_of_eq (q := 0) h64_pos (by simp)
      have h1mod2 : (1 : V) % 2 = 1 := rem_eq_of_eq (q := 0) h1_lt2 (by simp)
      have hqmod : ((dfaStep d 0 1 : ℕ) : V) % 64 = ((dfaStep d 0 1 : ℕ) : V) :=
        rem_eq_of_eq (q := 0) hq'_lt64 (by simp)
      rw [hdiv0, hmod0, h1mod2, hqmod]
      simpa using dfaStepRel_intro (V := V) (d := d) (q := 0) (bit := 1) (by omega) (Or.inr rfl)
  · -- x = x' + 1 > 0
    have hx_pos : 0 < x := by rw [hx'_eq]; simp
    have hptop_gt1 : 1 < ptop := lt_of_le_of_lt (by simpa using succ_le_iff_lt.mpr hx_pos) hx_lt
    have h2_dvd : (2 : V) ∣ ptop := hptop_pow.2 ptop (le_refl _) hptop_gt1 ⟨1, (mul_one _).symm⟩
    -- Since 2 ∣ ptop and ptop ≤ 2 * x + 1, we must have ptop ≤ 2 * x!
    have hptop_le_2x : ptop ≤ 2 * x := by
      rcases lt_or_eq_of_le hptop_le with hlt | heq
      · exact lt_succ_iff_le.mp hlt
      · exfalso
        rcases h2_dvd with ⟨k, hk⟩
        have h1 : ptop % 2 = 0 := by rw [hk]; exact rem_eq_of_eq (q := k) h2_pos (by simp)
        have h2 : ptop % 2 = 1 := by rw [heq]; exact rem_eq_of_eq (q := x) h1_lt2 rfl
        rw [h1] at h2; simp at h2
    have hptop'_le : 2 * ptop ≤ 2 * (2 * x + (bit : V)) + 1 := by
      calc 2 * ptop ≤ 2 * (2 * x) := mul_le_mul_of_nonneg_left hptop_le_2x zero_le
        _ ≤ 2 * (2 * x + (bit : V)) :=
          mul_le_mul_of_nonneg_left le_self_add zero_le
        _ ≤ 2 * (2 * x + (bit : V)) + 1 := le_self_add
    have hbit_lt2 : (bit : V) < 2 := nat_lt (V := V) (a := bit) (b := 2) (by rcases hb with rfl | rfl <;> omega)
    have hx'_lt : 2 * x + (bit : V) < 2 * ptop := by
      have hx1 : x + 1 ≤ ptop := succ_le_iff_lt.mpr hx_lt
      calc 2 * x + (bit : V) < 2 * x + 2 := add_lt_add_of_le_of_lt (le_refl _) hbit_lt2
        _ = 2 * (x + 1) := by rw [mul_add, mul_one]
        _ ≤ 2 * ptop := mul_le_mul_of_nonneg_left hx1 zero_le
    set q' := dfaStep d q bit
    set w' : V := 64 * w + (q' : V)
    have hw'_lt : w' < pow6 (2 * ptop) := by
      rw [pow6_two_mul]
      have hw1 : w + 1 ≤ pow6 ptop := succ_le_iff_lt.mpr hw_lt
      calc 64 * w + (q' : V) < 64 * w + 64 := add_lt_add_of_le_of_lt (le_refl _) hq'_lt64
        _ = 64 * (w + 1) := by rw [mul_add, mul_one]
        _ ≤ 64 * pow6 ptop := mul_le_mul_of_nonneg_left hw1 zero_le
    have h2xb_pos : 0 < 2 * x + (bit : V) :=
      lt_of_lt_of_le (mul_pos h2_pos hx_pos) le_self_add
    refine ⟨2 * ptop, hptop'_le, w', hw'_lt, pow2_two.mul hptop_pow, hx'_lt,
      fun h ↦ absurd (h ▸ h2xb_pos) (Arithmetic.lt_irrefl 0),
      fun _ ↦ rem_eq_of_eq (q := w) hq'_lt64 rfl, ?_⟩
    intro p hp hpow
    rcases Pow2.elim.mp hpow with rfl | ⟨p', rfl, hp'⟩
    · -- p = 1
      rw [mul_one, pow6_two, pow6_one, Arithmetic.div_one, Arithmetic.div_one]
      have hw'_div : w' / 64 = w := div_eq_of_eq hq'_lt64 rfl
      have hw'_mod : w' % 64 = (q' : V) := rem_eq_of_eq (q := w) hq'_lt64 rfl
      have hx'_mod : (2 * x + (bit : V)) % 2 = (bit : V) := rem_eq_of_eq (q := x) hbit_lt2 rfl
      rw [hw'_div, hw'_mod, hx'_mod, hxpos hx_pos]
      exact dfaStepRel_intro hq hb
    · -- p = 2 * p'
      have hp'_le_x : p' ≤ x := by
        by_contra hnot
        have hxp : x < p' := not_le.mp hnot
        have hx1 : x + 1 ≤ p' := succ_le_iff_lt.mpr hxp
        have hlt : 2 * x + (bit : V) < 2 * p' := by
          calc 2 * x + (bit : V) < 2 * x + 2 := add_lt_add_of_le_of_lt (le_refl _) hbit_lt2
            _ = 2 * (x + 1) := by rw [mul_add, mul_one]
            _ ≤ 2 * p' := mul_le_mul_of_nonneg_left hx1 zero_le
        exact not_lt.mpr hp hlt
      have hdiv_w1 : w' / pow6 (2 * p') = w / pow6 p' := by
        rw [pow6_two_mul, far_div_mul h64_pos (pow6_pos hp'.pos)]
        have : w' / 64 = w := div_eq_of_eq hq'_lt64 rfl
        rw [this]
      have hdiv_w2 : w' / pow6 (2 * (2 * p')) = w / pow6 (2 * p') := by
        rw [pow6_two_mul, far_div_mul h64_pos (pow6_pos (mul_pos h2_pos hp'.pos))]
        have : w' / 64 = w := div_eq_of_eq hq'_lt64 rfl
        rw [this]
      have hdiv_x : (2 * x + (bit : V)) / (2 * p') = x / p' := by
        rw [far_div_mul h2_pos hp'.pos]
        have : (2 * x + (bit : V)) / 2 = x := div_eq_of_eq hbit_lt2 rfl
        rw [this]
      rw [hdiv_w1, hdiv_w2, hdiv_x]
      exact hsteps p' hp'_le_x hp'

/-- Pop the LSB of `x`: `DFARun d x q` yields a predecessor state `q' < d.length` with
    `δ(q', x % 2) = q` and `DFARun d (x / 2) q'`. -/
lemma dfaRun_pop {d : List (ℕ × ℕ)} (hv : validDFA d = true)
    {x : V} {q : ℕ} (hx : DFARun d x q) :
    ∃ q' < d.length,
      ((x % 2 = 0 ∧ (d.getD q' (0, 0)).1 = q) ∨ (x % 2 = 1 ∧ (d.getD q' (0, 0)).2 = q)) ∧
      DFARun d (x / 2) q' := by
  have h64_pos : (0 : V) < 64 := nat_lt (V := V) (a := 0) (b := 64) (by omega)
  have h2_pos : (0 : V) < 2 := nat_lt (V := V) (a := 0) (b := 2) (by omega)
  obtain ⟨h1, h64, h00, _⟩ := validDFA_props hv
  rcases hx with ⟨ptop, hptop_le, w, hw_lt, hptop_pow, hx_lt, hx0, hxpos, hsteps⟩
  rcases zero_or_succ x with rfl | ⟨x', hx'_eq⟩
  · -- x = 0
    have hq0 : q = 0 := hx0 rfl
    subst hq0
    have h0div : (0 : V) / 2 = 0 := div_eq_of_eq (q := 0) h2_pos (by simp)
    have h0mod : (0 : V) % 2 = 0 := rem_eq_of_eq (q := 0) h2_pos (by simp)
    refine ⟨0, by omega, Or.inl ⟨h0mod, ?_⟩, by rw [h0div]; exact dfaRun_zero d⟩
    cases d with
    | nil => simp at h1
    | cons hd rest =>
      rcases hd with ⟨a, b⟩
      simp [dfaStep] at h00
      simp [h00]
  · -- x = x' + 1 > 0
    have hx_pos : 0 < x := by rw [hx'_eq]; simp
    have hptop_gt1 : 1 < ptop := lt_of_le_of_lt (by simpa using succ_le_iff_lt.mpr hx_pos) hx_lt
    rcases Pow2.elim.mp hptop_pow with rfl | ⟨ptop', rfl, hptop'_pow⟩
    · exact absurd hptop_gt1 (Arithmetic.lt_irrefl 1)
    · -- ptop = 2 * ptop'
      -- Step relation at p = 1 ≤ x:
      have h1_le_x : 1 ≤ x := by simpa using succ_le_iff_lt.mpr hx_pos
      have hst1 := hsteps 1 h1_le_x pow2_one
      rw [mul_one, pow6_two, pow6_one, Arithmetic.div_one, Arithmetic.div_one, hxpos hx_pos] at hst1
      rw [dfaStepRel_iff] at hst1
      rcases hst1 with ⟨q', hq'_lt, hq'_eq, hbit_case⟩
      refine ⟨q', hq'_lt, ?_, ?_⟩
      · rcases hbit_case with ⟨hb0, hqeq⟩ | ⟨hb1, hqeq⟩
        · exact Or.inl ⟨hb0, by exact_mod_cast hqeq.symm⟩
        · exact Or.inr ⟨hb1, by exact_mod_cast hqeq.symm⟩
      · -- Now show DFARun d (x / 2) q'!
        rcases zero_or_succ (x / 2) with hx2_0 | ⟨y, hy⟩
        · -- x / 2 = 0, so x = 1, so 1 < 2 * ptop' ≤ 3, hence ptop' = 1!
          have hx_lt2 : x < 2 := by
            have hdm := (div_add_mod x 2).symm
            rw [hx2_0, mul_zero, zero_add] at hdm
            rw [hdm]; exact mod_lt x h2_pos
          have hx1 : x = 1 :=
            le_antisymm (lt_succ_iff_le.mp (by rw [one_add_one_eq_two]; exact hx_lt2)) h1_le_x
          have hptop'_1 : ptop' = 1 := by
            have hle3 : 2 * ptop' ≤ 3 := by
              rw [hx1] at hptop_le
              have h21 : (2 : V) * 1 + 1 = 3 := by norm_num
              rwa [h21] at hptop_le
            have hlt2 : ptop' < 2 := by
              by_contra hnot
              have hge2 : 2 ≤ ptop' := not_lt.mp hnot
              have hge4 : 4 ≤ 2 * ptop' := by
                have h22 : (2 : V) * 2 = 4 := by norm_num
                rw [← h22]; exact mul_le_mul_of_nonneg_left hge2 zero_le
              exact not_lt.mpr (le_trans hge4 hle3) (nat_lt (V := V) (a := 3) (b := 4) (by omega))
            exact le_antisymm (lt_succ_iff_le.mp (by rw [one_add_one_eq_two]; exact hlt2))
              (by simpa using succ_le_iff_lt.mpr hptop'_pow.pos)
          subst hptop'_1
          rw [mul_one, pow6_two] at hw_lt
          have hw_div0 : w / 64 = 0 := div_eq_of_eq (q := 0) hw_lt (by simp)
          rw [hw_div0, rem_eq_of_eq (q := 0) h64_pos (by simp)] at hq'_eq
          have hq'0 : q' = 0 := by exact_mod_cast hq'_eq.symm
          rw [hx2_0, hq'0]
          exact dfaRun_zero d
        · -- x / 2 = y + 1 > 0
          have hx2_pos : 0 < x / 2 := by rw [hy]; simp
          have hptop'_le : ptop' ≤ 2 * (x / 2) + 1 := by
            have h2_le : 2 * ptop' ≤ 2 * x := by
              rcases lt_or_eq_of_le hptop_le with hlt | heq
              · exact lt_succ_iff_le.mp hlt
              · exfalso
                have h1' : (2 * ptop') % 2 = 0 := rem_eq_of_eq (q := ptop') h2_pos (by simp)
                have h2' : (2 * ptop') % 2 = 1 := by
                  rw [heq]; exact rem_eq_of_eq (q := x) (by simp) rfl
                rw [h1'] at h2'; simp at h2'
            have hpx : ptop' ≤ x := by
              by_contra hnot
              have hxp : x < ptop' := not_le.mp hnot
              exact not_lt.mpr h2_le (mul_lt_mul_of_pos_left hxp h2_pos)
            have hx_dm : x ≤ 2 * (x / 2) + 1 := by
              have hdm := (div_add_mod x 2).symm
              have hmod_le : x % 2 ≤ 1 :=
                lt_succ_iff_le.mp (by rw [one_add_one_eq_two]; exact mod_lt x h2_pos)
              conv_lhs => rw [hdm]
              exact add_le_add (le_refl _) hmod_le
            exact le_trans hpx hx_dm
          have hx2_lt : x / 2 < ptop' := by
            by_contra hnot
            have hge : ptop' ≤ x / 2 := not_lt.mp hnot
            have h2ge : 2 * ptop' ≤ x := by
              calc 2 * ptop' ≤ 2 * (x / 2) := mul_le_mul_of_nonneg_left hge zero_le
                _ ≤ 2 * (x / 2) + x % 2 := le_self_add
                _ = x := div_add_mod x 2
            exact not_lt.mpr h2ge hx_lt
          have hw'_lt : w / 64 < pow6 ptop' := by
            by_contra hnot
            have hge : pow6 ptop' ≤ w / 64 := not_lt.mp hnot
            have h64ge : pow6 (2 * ptop') ≤ w := by
              rw [pow6_two_mul]
              calc 64 * pow6 ptop' ≤ 64 * (w / 64) := mul_le_mul_of_nonneg_left hge zero_le
                _ ≤ 64 * (w / 64) + w % 64 := le_self_add
                _ = w := div_add_mod w 64
            exact not_lt.mpr h64ge hw_lt
          refine ⟨ptop', hptop'_le, w / 64, hw'_lt, hptop'_pow, hx2_lt,
            fun h ↦ absurd (h ▸ hx2_pos) (Arithmetic.lt_irrefl 0),
            fun _ ↦ hq'_eq, ?_⟩
          intro p' hp'_le hp'_pow
          have h2p'_le : 2 * p' ≤ x := by
            calc 2 * p' ≤ 2 * (x / 2) := mul_le_mul_of_nonneg_left hp'_le zero_le
              _ ≤ 2 * (x / 2) + x % 2 := le_self_add
              _ = x := div_add_mod x 2
          have hst := hsteps (2 * p') h2p'_le (pow2_two.mul hp'_pow)
          have h1' : (w / 64) / pow6 p' = w / pow6 (2 * p') := by
            rw [pow6_two_mul, far_div_mul h64_pos (pow6_pos hp'_pow.pos)]
          have h2' : (w / 64) / pow6 (2 * p') = w / pow6 (2 * (2 * p')) := by
            conv_rhs => rw [pow6_two_mul]
            rw [far_div_mul h64_pos (pow6_pos (mul_pos h2_pos hp'_pow.pos))]
          have h3' : (x / 2) / p' = x / (2 * p') := by
            rw [far_div_mul h2_pos hp'_pow.pos]
          rw [h1', h2', h3']
          exact hst

/-! ### `FARInvCfg` and main soundness theorem `far_sound` -/

/-- `FAR` invariant on a paired configuration `c = ⟪s, L, R⟫`. -/
def FARInvCfg (cert : FARCert) (c : V) : Prop :=
  go cert.sCfg
where
  go : List (ℕ × ℕ × ℕ) → Prop
    | [] => False
    | (s0, qL, qR) :: rest =>
      (π₁ c = (s0 : V) ∧ DFARun cert.dL (π₁ (π₂ c)) qL ∧ DFARun cert.dR (π₂ (π₂ c)) qR) ∨
      go rest

instance farInvCfg_go_definable (cert : FARCert) :
    ∀ (sCfg : List (ℕ × ℕ × ℕ)),
      𝚺ᴬ₀-Predicate (fun c : V ↦ FARInvCfg.go cert c sCfg)
  | [] => by
    show 𝚺ᴬ₀-Predicate (fun _ : V ↦ False)
    definability
  | (s0, qL, qR) :: rest => by
    have := farInvCfg_go_definable cert rest
    show 𝚺ᴬ₀-Predicate (fun c : V ↦
      (π₁ c = (s0 : V) ∧ DFARun cert.dL (π₁ (π₂ c)) qL ∧ DFARun cert.dR (π₂ (π₂ c)) qR) ∨
      FARInvCfg.go cert c rest)
    definability

instance farInvCfg_definable (cert : FARCert) :
    𝚺ᴬ₀-Predicate (FARInvCfg cert : V → Prop) :=
  farInvCfg_go_definable cert cert.sCfg

private lemma farInvCfg_go_iff (cert : FARCert) (c : V) (sCfg : List (ℕ × ℕ × ℕ)) :
    FARInvCfg.go cert c sCfg ↔
      ∃ s0 qL qR, (s0, qL, qR) ∈ sCfg ∧
        π₁ c = (s0 : V) ∧ DFARun cert.dL (π₁ (π₂ c)) qL ∧ DFARun cert.dR (π₂ (π₂ c)) qR := by
  induction sCfg with
  | nil => simp [FARInvCfg.go]
  | cons hd rest ih =>
    rcases hd with ⟨s0, qL, qR⟩
    simp only [FARInvCfg.go, List.mem_cons, ih]
    constructor
    · rintro (⟨hs, hL, hR⟩ | ⟨a, b, e, hm, hs, hL, hR⟩)
      · exact ⟨s0, qL, qR, Or.inl rfl, hs, hL, hR⟩
      · exact ⟨a, b, e, Or.inr hm, hs, hL, hR⟩
    · rintro ⟨a, b, e, (heq | hm), hs, hL, hR⟩
      · cases heq; exact Or.inl ⟨hs, hL, hR⟩
      · exact Or.inr ⟨a, b, e, hm, hs, hL, hR⟩

lemma farInvCfg_iff (cert : FARCert) (c : V) :
    FARInvCfg cert c ↔
      ∃ s0 qL qR, (s0, qL, qR) ∈ cert.sCfg ∧
        π₁ c = (s0 : V) ∧ DFARun cert.dL (π₁ (π₂ c)) qL ∧ DFARun cert.dR (π₂ (π₂ c)) qR :=
  farInvCfg_go_iff cert c cert.sCfg

/-- Main soundness theorem for `checkFAR` in any model `V ⊧* 𝗜𝚺₀`. -/
theorem far_sound {n : ℕ} (ptm : PartialTM n 2) (cert : FARCert)
    (hchk : checkFAR ptm cert = true)
    (M : FullTM n 2) (hmatch : MatchesM M ptm)
    {t : V} {cfg : V → V}
    (hrun : TraceRunM M t cfg) : False := by
  have := hrun.def_cfg
  have := hrun.bdd_cfg
  unfold checkFAR at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hvL, hvR⟩, hcfg0_b⟩, hall_b⟩
  have hcfg0 : (0, 0, 0) ∈ cert.sCfg := List.contains_iff_mem.mp hcfg0_b
  have hinv_all : ∀ k : V, k ≤ t → FARInvCfg cert (cfg k) := by
    intro k
    induction k using ISigma0.succ_induction with
    | hP => definability
    | zero =>
      intro _
      rw [hrun.init, farInvCfg_iff]
      exact ⟨0, 0, 0, hcfg0, by simp, by simp [dfaRun_zero], by simp [dfaRun_zero]⟩
    | succ k ih =>
      intro hk1
      have hkt : k < t := lt_of_lt_of_le (by simp) hk1
      obtain ⟨s0, qL, qR, hmem, hs_eq, hL_run, hR_run⟩ := (farInvCfg_iff cert _).mp (ih (le_of_lt hkt))
      have hent := hall_b (s0, qL, qR) hmem
      simp only at hent
      by_cases hs0_lt : s0 < n
      swap; · simp [hs0_lt] at hent
      simp only [hs0_lt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at hent
      rcases hent with ⟨⟨hqL_lt, hqR_lt⟩, hstep_qR⟩
      rcases hrun.steps k hkt with ⟨s_fin, L, _, R, _, hc, r_fin, rhi, _, hR_eq, L', _, R', _, hc', htape⟩
      rw [hc, pi₁_pair] at hs_eq
      rw [hc, pi₂_pair, pi₁_pair] at hL_run
      rw [hc, pi₂_pair, pi₂_pair] at hR_run
      have hs_fin_eq : s_fin = ⟨s0, hs0_lt⟩ := Fin.ext (by exact_mod_cast hs_eq)
      subst hs_fin_eq
      obtain ⟨qR', hqR'_lt, hR_bit, hRdiv_run⟩ := dfaRun_pop hvR hR_run
      have hR_mod : R % 2 = (r_fin.val : V) := rem_eq_of_eq (nat_lt r_fin.isLt) hR_eq
      have hR_div : R / 2 = rhi := div_eq_of_eq (nat_lt r_fin.isLt) hR_eq
      rw [hR_div] at hRdiv_run
      have hqR'_chk := hstep_qR qR' hqR'_lt
      -- Split on r_fin = 0 or r_fin = 1
      rcases show r_fin = ⟨0, by omega⟩ ∨ r_fin = ⟨1, by omega⟩ by
          rcases r_fin with ⟨rv, hrv⟩
          rcases show rv = 0 ∨ rv = 1 by omega with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl with rfl | rfl
      · -- r_fin = 0
        have hr0_eq : (cert.dR.getD qR' (0, 0)).1 = qR := by
          rcases hR_bit with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · rw [hR_mod] at h1; simp at h1
        have hbr := hqR'_chk.1
        simp only [hr0_eq, beq_self_eq_true, ↓reduceIte] at hbr
        cases htr : ptm ⟨s0, hs0_lt⟩ ⟨0, by omega⟩ with
        | none => simp only [htr] at hbr; cases hbr
        | some tr =>
          simp only [htr, Bool.and_eq_true, decide_eq_true_eq] at hbr
          have hM : M ⟨s0, hs0_lt⟩ ⟨0, by omega⟩ = tr := hmatch _ _ tr htr
          rw [hc', farInvCfg_iff]
          rcases tapeStep_eq htape with ⟨hdir0, hL'eq, hR'eq⟩ | ⟨hdir1, hL'eq, hR'eq⟩
          · simp only [Nat.cast_ofNat] at hL'eq hR'eq
            have hd0 : tr.dir.val = 0 := by rw [hM] at hdir0; exact_mod_cast hdir0
            simp only [hd0, show ((0 : ℕ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
              List.all_eq_true, List.mem_range] at hbr
            obtain ⟨qL', hqL'_lt, hL_bit, hLdiv_run⟩ := dfaRun_pop hvL hL_run
            have hqL'_chk := hbr.2 qL' hqL'_lt
            simp only [Bool.and_eq_true] at hqL'_chk
            have hRmid_run : DFARun cert.dR (2 * rhi + (tr.out.val : V)) (dfaStep cert.dR qR' tr.out.val) :=
              dfaRun_push hvR hqR'_lt (by have := tr.out.isLt; omega) hRdiv_run
            have hqRmid_lt : dfaStep cert.dR qR' tr.out.val < cert.dR.length := dfaStep_lt hvR hqR'_lt
            rcases hL_bit with ⟨hL0, hl0_eq⟩ | ⟨hL1, hl1_eq⟩
            · have hmem' := hqL'_chk.1
              simp only [hl0_eq, beq_self_eq_true, ↓reduceIte] at hmem'
              refine ⟨tr.nxt.val, qL', dfaStep cert.dR (dfaStep cert.dR qR' tr.out.val) 0,
                List.contains_iff_mem.mp hmem', by rw [pi₁_pair, hM], ?_, ?_⟩
              · simp only [pi₂_pair, pi₁_pair, hL'eq]; exact hLdiv_run
              · simp only [pi₂_pair]
                have hR'val : R' = 2 * (2 * rhi + (tr.out.val : V)) + (0 : ℕ) := by
                  rw [hR'eq, hL0, hR_div, hM]
                  have h4 : ((2 * 2 : ℕ) : V) = 2 * 2 := by norm_num
                  rw [h4]; simp only [Nat.cast_zero, zero_add, mul_add, mul_assoc, add_comm]
                rw [hR'val]
                exact dfaRun_push hvR hqRmid_lt (Or.inl rfl) hRmid_run
            · have hmem' := hqL'_chk.2
              simp only [hl1_eq, beq_self_eq_true, ↓reduceIte] at hmem'
              refine ⟨tr.nxt.val, qL', dfaStep cert.dR (dfaStep cert.dR qR' tr.out.val) 1,
                List.contains_iff_mem.mp hmem', by rw [pi₁_pair, hM], ?_, ?_⟩
              · simp only [pi₂_pair, pi₁_pair, hL'eq]; exact hLdiv_run
              · simp only [pi₂_pair]
                have hR'val : R' = 2 * (2 * rhi + (tr.out.val : V)) + (1 : ℕ) := by
                  rw [hR'eq, hL1, hR_div, hM]
                  have h4 : ((2 * 2 : ℕ) : V) = 2 * 2 := by norm_num
                  rw [h4]; simp only [Nat.cast_one, mul_add, mul_assoc, add_assoc, add_comm]
                rw [hR'val]
                exact dfaRun_push hvR hqRmid_lt (Or.inr rfl) hRmid_run
          · simp only [Nat.cast_ofNat] at hL'eq hR'eq
            have hd1 : tr.dir.val = 1 := by rw [hM] at hdir1; exact_mod_cast hdir1
            simp only [hd1, beq_self_eq_true, ↓reduceIte] at hbr
            refine ⟨tr.nxt.val, dfaStep cert.dL qL tr.out.val, qR',
              List.contains_iff_mem.mp hbr.2, by rw [pi₁_pair, hM], ?_, ?_⟩
            · rw [pi₂_pair, pi₁_pair, hL'eq, hM]
              exact dfaRun_push hvL hqL_lt (by have := tr.out.isLt; omega) hL_run
            · simp only [pi₂_pair, hR'eq, hR_div]
              exact hRdiv_run
      · -- r_fin = 1
        have hr1_eq : (cert.dR.getD qR' (0, 0)).2 = qR := by
          rcases hR_bit with ⟨h0, _⟩ | ⟨_, h⟩
          · rw [hR_mod] at h0; simp at h0
          · exact h
        have hbr := hqR'_chk.2
        simp only [hr1_eq, beq_self_eq_true, ↓reduceIte] at hbr
        cases htr : ptm ⟨s0, hs0_lt⟩ ⟨1, by omega⟩ with
        | none => simp only [htr] at hbr; cases hbr
        | some tr =>
          simp only [htr, Bool.and_eq_true, decide_eq_true_eq] at hbr
          have hM : M ⟨s0, hs0_lt⟩ ⟨1, by omega⟩ = tr := hmatch _ _ tr htr
          rw [hc', farInvCfg_iff]
          rcases tapeStep_eq htape with ⟨hdir0, hL'eq, hR'eq⟩ | ⟨hdir1, hL'eq, hR'eq⟩
          · simp only [Nat.cast_ofNat] at hL'eq hR'eq
            have hd0 : tr.dir.val = 0 := by rw [hM] at hdir0; exact_mod_cast hdir0
            simp only [hd0, show ((0 : ℕ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
              List.all_eq_true, List.mem_range] at hbr
            obtain ⟨qL', hqL'_lt, hL_bit, hLdiv_run⟩ := dfaRun_pop hvL hL_run
            have hqL'_chk := hbr.2 qL' hqL'_lt
            simp only [Bool.and_eq_true] at hqL'_chk
            have hRmid_run : DFARun cert.dR (2 * rhi + (tr.out.val : V)) (dfaStep cert.dR qR' tr.out.val) :=
              dfaRun_push hvR hqR'_lt (by have := tr.out.isLt; omega) hRdiv_run
            have hqRmid_lt : dfaStep cert.dR qR' tr.out.val < cert.dR.length := dfaStep_lt hvR hqR'_lt
            rcases hL_bit with ⟨hL0, hl0_eq⟩ | ⟨hL1, hl1_eq⟩
            · have hmem' := hqL'_chk.1
              simp only [hl0_eq, beq_self_eq_true, ↓reduceIte] at hmem'
              refine ⟨tr.nxt.val, qL', dfaStep cert.dR (dfaStep cert.dR qR' tr.out.val) 0,
                List.contains_iff_mem.mp hmem', by rw [pi₁_pair, hM], ?_, ?_⟩
              · simp only [pi₂_pair, pi₁_pair, hL'eq]; exact hLdiv_run
              · simp only [pi₂_pair]
                have hR'val : R' = 2 * (2 * rhi + (tr.out.val : V)) + (0 : ℕ) := by
                  rw [hR'eq, hL0, hR_div, hM]
                  have h4 : ((2 * 2 : ℕ) : V) = 2 * 2 := by norm_num
                  rw [h4]; simp only [Nat.cast_zero, zero_add, mul_add, mul_assoc, add_comm]
                rw [hR'val]
                exact dfaRun_push hvR hqRmid_lt (Or.inl rfl) hRmid_run
            · have hmem' := hqL'_chk.2
              simp only [hl1_eq, beq_self_eq_true, ↓reduceIte] at hmem'
              refine ⟨tr.nxt.val, qL', dfaStep cert.dR (dfaStep cert.dR qR' tr.out.val) 1,
                List.contains_iff_mem.mp hmem', by rw [pi₁_pair, hM], ?_, ?_⟩
              · simp only [pi₂_pair, pi₁_pair, hL'eq]; exact hLdiv_run
              · simp only [pi₂_pair]
                have hR'val : R' = 2 * (2 * rhi + (tr.out.val : V)) + (1 : ℕ) := by
                  rw [hR'eq, hL1, hR_div, hM]
                  have h4 : ((2 * 2 : ℕ) : V) = 2 * 2 := by norm_num
                  rw [h4]; simp only [Nat.cast_one, mul_add, mul_assoc, add_assoc, add_comm]
                rw [hR'val]
                exact dfaRun_push hvR hqRmid_lt (Or.inr rfl) hRmid_run
          · simp only [Nat.cast_ofNat] at hL'eq hR'eq
            have hd1 : tr.dir.val = 1 := by rw [hM] at hdir1; exact_mod_cast hdir1
            simp only [hd1, beq_self_eq_true, ↓reduceIte] at hbr
            refine ⟨tr.nxt.val, dfaStep cert.dL qL tr.out.val, qR',
              List.contains_iff_mem.mp hbr.2, by rw [pi₁_pair, hM], ?_, ?_⟩
            · rw [pi₂_pair, pi₁_pair, hL'eq, hM]
              exact dfaRun_push hvL hqL_lt (by have := tr.out.isLt; omega) hL_run
            · simp only [pi₂_pair, hR'eq, hR_div]
              exact hRdiv_run
  -- At k = t, FARInvCfg gives s0 < n, contradicting hrun.halted (π₁ (cfg t) = n).
  obtain ⟨s0, qL, qR, hmem, hs_eq, _, _⟩ := (farInvCfg_iff cert _).mp (hinv_all t (le_refl t))
  have hent := hall_b (s0, qL, qR) hmem
  simp only at hent
  by_cases hs0_lt : s0 < n
  swap; · simp [hs0_lt] at hent
  rcases hrun.halted with ⟨L, _, R, _, hc⟩
  rw [hc, pi₁_pair] at hs_eq
  exact nat_cast_ne (V := V) (Nat.ne_of_lt hs0_lt) hs_eq.symm

end Model

end BeaverFoundations
