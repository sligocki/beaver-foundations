import BeaverFoundations.Model
import Foundation.FirstOrder.Arithmetic.Exponential.Pow2

/-!
# Closed Tape Language (CTL) Decider in `𝗜𝚺₀`

This file implements a computable certificate verifier `checkCTL` for binary (`m = 2`)
Turing machines using Closed Tape Languages built from:
- `bit b`: exact bit `b ∈ {0, 1}`,
- `star1 b`: `b*` (via `Pow2`),
- `star2 b0 b1`: `(b0 b1)*` (via `Pow4`),
- `block2 s1 s2 s3`: tail `S*` of 2-bit blocks with `0 ∈ S` (via `Pow4`),

and proves `ctl_sound` in any model `V ⊧* 𝗜𝚺₀`.
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Computable CTL patterns and verifier -/

/-- Convert a `Bool` to a binary digit `0` or `1`. -/
def boolNat (b : Bool) : ℕ := if b then 1 else 0

/-- Atomic building block of a binary Closed Tape Language pattern (LSB-first). -/
inductive TapeAtom where
  | bit (b : Bool)
  | star1 (b : Bool)
  | star2 (b0 b1 : Bool)
  | block2 (s1 s2 s3 : Bool)
  deriving DecidableEq, Repr

/-- A tape pattern is a list of `TapeAtom`s (implicitly followed by `0*`). -/
abbrev TapePat := List TapeAtom

/-- One entry `(state, L-pattern, R-pattern)` in a CTL invariant. -/
structure CTLEntry where
  s : ℕ
  L : TapePat
  R : TapePat
  deriving DecidableEq, Repr

/-- Pop the least-significant bit from a `TapePat`, returning a covering list of `(bit, tail)`. -/
def popBit : TapePat → List (Bool × TapePat)
  | [] => [(false, [])]
  | .bit b :: rest => [(b, rest)]
  | .star1 b :: rest => popBit rest ++ [(b, .star1 b :: rest)]
  | .star2 b0 b1 :: rest => popBit rest ++ [(b0, .bit b1 :: .star2 b0 b1 :: rest)]
  | .block2 s1 s2 s3 :: _ =>
    let tail : TapePat := [.block2 s1 s2 s3]
    [(false, .bit false :: tail)] ++
    (if s1 then [(true, .bit false :: tail)] else []) ++
    (if s2 then [(false, .bit true :: tail)] else []) ++
    (if s3 then [(true, .bit true :: tail)] else [])

/-- Check whether the 2-bit block `(b0, b1)` belongs to the block set `{0} ∪ {i | si}`. -/
def pairIn (s1 s2 s3 b0 b1 : Bool) : Bool :=
  match b0, b1 with
  | false, false => true
  | true, false => s1
  | false, true => s2
  | true, true => s3

/-- Sufficient check that every tape matching `spec` satisfies `block2 s1 s2 s3`. -/
def inBlock2 (s1 s2 s3 : Bool) (spec : TapePat) : Bool :=
  if s1 && s2 && s3 then true
  else match spec with
  | [] => true
  | .block2 t1 t2 t3 :: _ => (!t1 || s1) && (!t2 || s2) && (!t3 || s3)
  | .bit c0 :: .bit c1 :: srest => pairIn s1 s2 s3 c0 c1 && inBlock2 s1 s2 s3 srest
  | .bit c0 :: [] => pairIn s1 s2 s3 c0 false
  | .star2 c0 c1 :: srest => pairIn s1 s2 s3 c0 c1 && inBlock2 s1 s2 s3 srest
  | _ => false

/-- Structurally recursive fuel-bounded subsumption check (kernel-friendly for `decide`). -/
def subsumesFuel : ℕ → TapePat → TapePat → Bool
  | 0, _, _ => false
  | fuel + 1, gen, spec =>
    if gen == spec then true
    else match gen with
    | [] =>
      match spec with
      | [] => true
      | .bit false :: srest => subsumesFuel fuel [] srest
      | .star1 false :: srest => subsumesFuel fuel [] srest
      | .star2 false false :: srest => subsumesFuel fuel [] srest
      | .block2 false false false :: _ => true
      | _ => false
    | .bit b :: grest =>
      match spec with
      | .bit b' :: srest => b == b' && subsumesFuel fuel grest srest
      | [] => !b && subsumesFuel fuel grest []
      | _ => false
    | .star1 b :: grest =>
      subsumesFuel fuel grest spec ||
      match spec with
      | .star1 b' :: srest => b == b' && subsumesFuel fuel (.star1 b :: grest) srest
      | .bit b' :: srest => b == b' && subsumesFuel fuel (.star1 b :: grest) srest
      | _ => false
    | .star2 b0 b1 :: grest =>
      subsumesFuel fuel grest spec ||
      match spec with
      | .star2 c0 c1 :: srest => b0 == c0 && b1 == c1 && subsumesFuel fuel (.star2 b0 b1 :: grest) srest
      | .bit c0 :: .bit c1 :: srest => b0 == c0 && b1 == c1 && subsumesFuel fuel (.star2 b0 b1 :: grest) srest
      | .bit c0 :: [] => b0 == c0 && !b1 && subsumesFuel fuel (.star2 b0 b1 :: grest) []
      | _ => false
    | .block2 s1 s2 s3 :: _ => inBlock2 s1 s2 s3 spec

/-- Sound sufficient check that `L(spec) ⊆ L(gen)`. -/
def subsumes (gen spec : TapePat) : Bool :=
  subsumesFuel (gen.length + spec.length + 1) gen spec

/-- Verify that `inv` is a closed, non-halting CTL invariant for binary partial TM `ptm`. -/
def checkCTL {n : ℕ} (ptm : PartialTM n 2) (inv : List CTLEntry) : Bool :=
  (inv.any fun e ↦ e.s == 0 && subsumes e.L [] && subsumes e.R []) &&
  (inv.all fun e ↦
    if hs : e.s < n then
      (popBit e.R).all fun (r, Rrem) ↦
        match ptm ⟨e.s, hs⟩ ⟨boolNat r, by cases r <;> simp [boolNat]⟩ with
        | none => false
        | some tr =>
          decide (tr.nxt.val < n) &&
          let outB : Bool := tr.out.val == 1
          if tr.dir.val == 1 then
            inv.any fun e' ↦
              e'.s == tr.nxt.val && subsumes e'.L (.bit outB :: e.L) && subsumes e'.R Rrem
          else
            (popBit e.L).all fun (l, Lrem) ↦
              inv.any fun e' ↦
                e'.s == tr.nxt.val && subsumes e'.L Lrem &&
                subsumes e'.R (.bit l :: .bit outB :: Rrem)
    else false)

/-! ### `Pow4` and `MatchesPat` semantics in `V ⊧* 𝗜𝚺₀` -/

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- `a` is a power of 4 (`a = 4^k`), `𝚺ᴬ₀`-definable in `𝗜𝚺₀`. -/
def Pow4 (a : V) : Prop := Pow2 a ∧ ∃ q ≤ a, a = q * q

instance pow4_definable : 𝚺ᴬ₀-Predicate (Pow4 : V → Prop) := by
  unfold Pow4
  definability

lemma pow4_one : Pow4 (1 : V) := ⟨pow2_one, 1, le_refl _, by simp⟩

lemma Pow4.pos {a : V} (h : Pow4 a) : 0 < a := h.1.pos

lemma Pow4.mul {a b : V} (ha : Pow4 a) (hb : Pow4 b) : Pow4 (a * b) := by
  rcases ha with ⟨pa, qa, _, rfl⟩
  rcases hb with ⟨pb, qb, _, rfl⟩
  refine ⟨pa.mul pb, qa * qb, ?_, ?_⟩
  · have hq0 : 0 < qa * qb := by
      have hpa : 0 < qa * qa := pa.pos
      have hpb : 0 < qb * qb := pb.pos
      have hqa : 0 < qa := by
        by_contra h; simp only [not_lt, nonpos_iff_eq_zero] at h; rw [h, zero_mul] at hpa; exact _root_.lt_irrefl _ hpa
      have hqb : 0 < qb := by
        by_contra h; simp only [not_lt, nonpos_iff_eq_zero] at h; rw [h, zero_mul] at hpb; exact _root_.lt_irrefl _ hpb
      exact mul_pos hqa hqb
    have h1 : 1 ≤ qa * qb := pos_iff_one_le.mp hq0
    calc qa * qb = 1 * (qa * qb) := by simp
      _ ≤ (qa * qb) * (qa * qb) := mul_le_mul_of_nonneg_right h1 (Arithmetic.zero_le _)
      _ = qa * qa * (qb * qb) := by simp only [mul_assoc, mul_left_comm]
  · simp only [mul_assoc, mul_left_comm]

lemma pow4_mul_four {a : V} : Pow4 (4 * a) ↔ Pow4 a := by
  constructor
  · rintro ⟨hp, r, _, hr⟩
    have hpa : Pow2 a := pow2_mul_four.mp hp
    have h2r : 2 ∣ r := by
      have h2rr : 2 ∣ r * r := ⟨2 * a, by rw [← hr, ← mul_assoc]; norm_num⟩
      rcases (two_prime (V := V)).dvd_or_dvd h2rr with h | h <;> exact h
    rcases h2r with ⟨q, rfl⟩
    have ha : a = q * q := by
      have h4 : (4 : V) * a = 4 * (q * q) := by
        calc (4 : V) * a = (2 * q) * (2 * q) := hr
          _ = (2 * 2) * (q * q) := by simp only [mul_assoc, mul_left_comm]
          _ = 4 * (q * q) := by norm_num
      exact mul_left_cancel₀ (by norm_num) h4
    refine ⟨hpa, q, ?_, ha⟩
    have hq0 : 0 < q := by
      by_contra h; simp only [not_lt, nonpos_iff_eq_zero] at h
      rw [h, zero_mul] at ha; exact not_pow2_zero (ha ▸ hpa)
    calc q = 1 * q := by simp
      _ ≤ q * q := mul_le_mul_of_nonneg_right (pos_iff_one_le.mp hq0) (Arithmetic.zero_le _)
      _ = a := ha.symm
  · rintro ⟨hpa, q, _, rfl⟩
    refine ⟨pow2_mul_four.mpr hpa, 2 * q, ?_, ?_⟩
    · have hq0 : 0 < q := by
        by_contra h; simp only [not_lt, nonpos_iff_eq_zero] at h
        rw [h, zero_mul] at hpa; exact not_pow2_zero hpa
      have h1 : 1 ≤ 2 * q := le_trans (by norm_num)
        (mul_le_mul_of_nonneg_left (pos_iff_one_le.mp hq0) (Arithmetic.zero_le 2))
      calc 2 * q = 1 * (2 * q) := by simp
        _ ≤ (2 * q) * (2 * q) := mul_le_mul_of_nonneg_right h1 (Arithmetic.zero_le _)
        _ = 4 * (q * q) := by
          calc (2 * q) * (2 * q) = (2 * 2) * (q * q) := by simp only [mul_assoc, mul_left_comm]
            _ = 4 * (q * q) := by norm_num
    · calc 4 * (q * q) = (2 * 2) * (q * q) := by norm_num
        _ = (2 * q) * (2 * q) := by simp only [mul_assoc, mul_left_comm]

lemma Pow4.elim {p : V} : Pow4 p ↔ p = 1 ∨ ∃ q, p = 4 * q ∧ Pow4 q := by
  constructor
  · intro hp
    rcases Pow2.elim.mp hp.1 with rfl | ⟨q1, rfl, hq1⟩
    · exact Or.inl rfl
    · rcases Pow2.elim.mp hq1 with rfl | ⟨q2, rfl, _⟩
      · exfalso
        rcases hp.2 with ⟨r, _, hr⟩
        have hr2 : r * r = 2 := by simpa using hr.symm
        rcases zero_or_succ r with rfl | ⟨r', rfl⟩
        · simp at hr2
        · rcases zero_or_succ r' with rfl | ⟨r'', rfl⟩
          · simp at hr2
          · have hge : (4 : V) ≤ (r'' + 1 + 1) * (r'' + 1 + 1) := by
              have h2 : (2 : V) ≤ r'' + 1 + 1 := by
                have : (0 : V) ≤ r'' := Arithmetic.zero_le _
                calc (2 : V) = 0 + 1 + 1 := by norm_num
                  _ ≤ r'' + 1 + 1 := add_le_add (add_le_add this (le_refl 1)) (le_refl 1)
              calc (4 : V) = 2 * 2 := by norm_num
                _ ≤ (r'' + 1 + 1) * (r'' + 1 + 1) := mul_le_mul' h2 h2
            rw [hr2] at hge
            exact not_lt.mpr hge (nat_lt (a := 2) (b := 4) (by omega))
      · right
        have h4 : 2 * (2 * q2) = 4 * q2 := by rw [← mul_assoc]; norm_num
        rw [h4] at hp ⊢
        exact ⟨q2, rfl, pow4_mul_four.mp hp⟩
  · rintro (rfl | ⟨q, rfl, hq⟩)
    · exact pow4_one
    · exact pow4_mul_four.mpr hq

/-- Check whether `v : V` matches the 2-bit block set `{0} ∪ {i | si}`. -/
def Block2Mem (s1 s2 s3 : Bool) (v : V) : Prop :=
  v = 0 ∨ (s1 = true ∧ v = 1) ∨ (s2 = true ∧ v = 2) ∨ (s3 = true ∧ v = 3)

lemma block2Mem_definable (s1 s2 s3 : Bool) : 𝚺ᴬ₀-Predicate (Block2Mem s1 s2 s3 : V → Prop) := by
  unfold Block2Mem
  cases s1 <;> cases s2 <;> cases s3 <;> simp <;> definability

/-- Semantic interpretation of a `TapePat` on a half-tape `x : V`. -/
def MatchesPat : TapePat → V → Prop
  | [], x => x = 0
  | .bit b :: rest, x => x % 2 = (boolNat b : V) ∧ MatchesPat rest (x / 2)
  | .star1 b :: rest, x =>
    ∃ p ≤ x + 1, Pow2 p ∧ ∃ y ≤ x, x = (boolNat b : V) * (p - 1) + p * y ∧ MatchesPat rest y
  | .star2 b0 b1 :: rest, x =>
    ∃ p ≤ 3 * x + 1, Pow4 p ∧ ∃ y ≤ x,
      3 * x = ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * (p - 1) + 3 * p * y ∧ MatchesPat rest y
  | .block2 s1 s2 s3 :: _, x =>
    ∀ p ≤ x, Pow4 p → Block2Mem s1 s2 s3 ((x / p) % 4)

lemma matchesPat_definable (pat : TapePat) : 𝚺ᴬ₀-Predicate (MatchesPat pat : V → Prop) := by
  induction pat with
  | nil =>
    change 𝚺ᴬ₀-Predicate (fun x : V ↦ x = 0)
    definability
  | cons a rest ih =>
    have : 𝚺ᴬ₀-Predicate (MatchesPat rest : V → Prop) := ih
    cases a with
    | bit b =>
      change 𝚺ᴬ₀-Predicate (fun x : V ↦ x % 2 = (boolNat b : V) ∧ MatchesPat rest (x / 2))
      definability
    | star1 b =>
      change 𝚺ᴬ₀-Predicate (fun x : V ↦ ∃ p ≤ x + 1, Pow2 p ∧ ∃ y ≤ x,
        x = (boolNat b : V) * (p - 1) + p * y ∧ MatchesPat rest y)
      definability
    | star2 b0 b1 =>
      change 𝚺ᴬ₀-Predicate (fun x : V ↦ ∃ p ≤ 3 * x + 1, Pow4 p ∧ ∃ y ≤ x,
        3 * x = ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * (p - 1) + 3 * p * y ∧ MatchesPat rest y)
      definability
    | block2 s1 s2 s3 =>
      have : 𝚺ᴬ₀-Predicate (Block2Mem s1 s2 s3 : V → Prop) := block2Mem_definable s1 s2 s3
      change 𝚺ᴬ₀-Predicate (fun x : V ↦ ∀ p ≤ x, Pow4 p → Block2Mem s1 s2 s3 ((x / p) % 4))
      definability

/-! ### Arithmetic helpers for `MatchesPat` -/

private lemma div2_mul2_add {b : Bool} {y : V} :
    ((boolNat b : V) + 2 * y) / 2 = y := by
  have hb : (boolNat b : V) < 2 := nat_lt (by cases b <;> simp [boolNat])
  exact div_eq_of_eq hb (add_comm _ _)

private lemma mod2_mul2_add {b : Bool} {y : V} :
    ((boolNat b : V) + 2 * y) % 2 = (boolNat b : V) := by
  have hb : (boolNat b : V) < 2 := nat_lt (by cases b <;> simp [boolNat])
  exact rem_eq_of_eq hb (add_comm _ _)

private lemma mul_pred_two_mul {p : V} (hp : 0 < p) :
    2 * p - 1 = 1 + 2 * (p - 1) := by
  have h1 : 1 ≤ p := pos_iff_one_le.mp hp
  have h2 : 1 ≤ 2 * p := le_trans h1 (by simp)
  have h3 : (1 + 2 * (p - 1)) + 1 = 2 * p := by
    calc (1 + 2 * (p - 1)) + 1 = 2 * (p - 1) + (1 + 1) := by simp only [add_assoc, add_comm]
      _ = 2 * (p - 1) + 2 := by norm_num
      _ = 2 * ((p - 1) + 1) := by rw [mul_add, mul_one]
      _ = 2 * p := by rw [tsub_add_cancel_of_le h1]
  have h4 : (2 * p - 1) + 1 = (1 + 2 * (p - 1)) + 1 := by
    rw [tsub_add_cancel_of_le h2, h3]
  exact add_right_cancel h4

private lemma mul_pred_four_mul {p : V} (hp : 0 < p) :
    4 * p - 1 = 3 + 4 * (p - 1) := by
  have h1 : 1 ≤ p := pos_iff_one_le.mp hp
  have h2 : 1 ≤ 4 * p := le_trans h1 (by
    simpa [one_mul] using mul_le_mul_of_nonneg_right (show (1 : V) ≤ 4 by norm_num) (Arithmetic.zero_le p))
  have h3 : (3 + 4 * (p - 1)) + 1 = 4 * p := by
    calc (3 + 4 * (p - 1)) + 1 = 4 * (p - 1) + (3 + 1) := by simp only [add_assoc, add_comm]
      _ = 4 * (p - 1) + 4 := by norm_num
      _ = 4 * ((p - 1) + 1) := by rw [mul_add, mul_one]
      _ = 4 * p := by rw [tsub_add_cancel_of_le h1]
  have h4 : (4 * p - 1) + 1 = (3 + 4 * (p - 1)) + 1 := by
    rw [tsub_add_cancel_of_le h2, h3]
  exact add_right_cancel h4

private lemma star1_bound {b : Bool} {p y x : V} (hp : Pow2 p)
    (hx : x = (boolNat b : V) * (p - 1) + p * y) : p ≤ x + 1 ∨ (b = false ∧ y = 0) := by
  cases b with
  | true =>
    left
    have h1 : 1 ≤ p := pos_iff_one_le.mp hp.pos
    have hle : p - 1 ≤ x := by rw [hx]; simp [boolNat]
    have hadd := add_le_add hle (le_refl (1 : V))
    rwa [tsub_add_cancel_of_le h1] at hadd
  | false =>
    rcases zero_or_succ y with rfl | ⟨y', rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · left
      have hpy : p ≤ p * (y' + 1) := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (show (1 : V) ≤ y' + 1 by simp) (Arithmetic.zero_le p)
      have hxe : x = p * (y' + 1) := by simpa [boolNat] using hx
      rw [hxe]
      exact le_trans hpy le_self_add

private lemma star2_bound {b0 b1 : Bool} {p y x : V} (hp : Pow4 p)
    (hx : 3 * x = ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * (p - 1) + 3 * p * y) :
    p ≤ 3 * x + 1 ∨ (b0 = false ∧ b1 = false ∧ y = 0) := by
  set c : ℕ := boolNat b0 + 2 * boolNat b1
  by_cases hc : c = 0
  · have hb : b0 = false ∧ b1 = false := by cases b0 <;> cases b1 <;> simp [c, boolNat] at hc ⊢
    rcases zero_or_succ y with rfl | ⟨y', rfl⟩
    · exact Or.inr ⟨hb.1, hb.2, rfl⟩
    · left
      have h1 : p ≤ 3 * p * (y' + 1) := by
        have hp3 : p ≤ 3 * p := by
          simpa [one_mul] using mul_le_mul_of_nonneg_right (show (1 : V) ≤ 3 by norm_num) (Arithmetic.zero_le p)
        exact le_trans hp3 (by
          simpa [mul_one] using mul_le_mul_of_nonneg_left (show (1 : V) ≤ y' + 1 by simp) (Arithmetic.zero_le (3 * p)))
      have hxe : 3 * x = 3 * p * (y' + 1) := by rw [hx, hc]; simp
      rw [hxe]
      exact le_trans h1 le_self_add
  · left
    have h1 : 1 ≤ p := pos_iff_one_le.mp hp.pos
    have hc1 : (1 : V) ≤ (c : V) := by simpa using nat_le (V := V) (a := 1) (b := c) (by omega)
    have hle : p - 1 ≤ (c : V) * (p - 1) := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hc1 (Arithmetic.zero_le (p - 1))
    have hle2 : p - 1 ≤ 3 * x := le_trans hle (by rw [hx]; exact le_self_add)
    have hadd := add_le_add hle2 (le_refl (1 : V))
    rwa [tsub_add_cancel_of_le h1] at hadd

private lemma y_le_of_star1 {b : Bool} {p y x : V} (hp : Pow2 p)
    (hx : x = (boolNat b : V) * (p - 1) + p * y) : y ≤ x := by
  have h1 : 1 ≤ p := pos_iff_one_le.mp hp.pos
  have : y ≤ p * y := by simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (Arithmetic.zero_le y)
  rw [hx]; exact le_trans this le_add_self

private lemma y_le_of_star2 {b0 b1 : Bool} {p y x : V} (hp : Pow4 p)
    (hx : 3 * x = ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * (p - 1) + 3 * p * y) : y ≤ x := by
  have h1 : 1 ≤ p := pos_iff_one_le.mp hp.pos
  have h3 : 3 * y ≤ 3 * x := by
    have : 3 * y ≤ 3 * p * y := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (Arithmetic.zero_le y))
        (Arithmetic.zero_le 3)
    rw [hx]; exact le_trans this le_add_self
  by_contra hlt
  exact not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hlt) (by simp)) h3

private lemma mk_star1 {b : Bool} {rest : TapePat} {p y x : V}
    (hp : Pow2 p) (hx : x = (boolNat b : V) * (p - 1) + p * y) (hy : MatchesPat rest y) :
    MatchesPat (.star1 b :: rest) x := by
  rcases star1_bound hp hx with hpb | ⟨rfl, rfl⟩
  · exact ⟨p, hpb, hp, y, y_le_of_star1 hp hx, hx, hy⟩
  · have hx0 : x = 0 := by rw [hx]; simp [boolNat]
    refine ⟨1, by simp, pow2_one, 0, Arithmetic.zero_le _, ?_, hy⟩
    rw [hx0]; simp [boolNat]

private lemma mk_star2 {b0 b1 : Bool} {rest : TapePat} {p y x : V}
    (hp : Pow4 p)
    (hx : 3 * x = ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * (p - 1) + 3 * p * y)
    (hy : MatchesPat rest y) :
    MatchesPat (.star2 b0 b1 :: rest) x := by
  rcases star2_bound hp hx with hpb | ⟨rfl, rfl, rfl⟩
  · exact ⟨p, hpb, hp, y, y_le_of_star2 hp hx, hx, hy⟩
  · have hx0 : x = 0 := by
      have : 3 * x = 0 := by rw [hx]; simp [boolNat]
      rcases mul_eq_zero.mp this with h3 | hx0
      · norm_num at h3
      · exact hx0
    refine ⟨1, by simp, pow4_one, 0, Arithmetic.zero_le _, ?_, hy⟩
    rw [hx0]; simp [boolNat]

/-! ### Soundness of `popBit` and `subsumes` -/

private lemma div_four_eq_div_two_div_two (x : V) : x / 4 = (x / 2) / 2 := by
  have h1 := (div_add_mod x 2).symm
  have h2 := (div_add_mod (x / 2) 2).symm
  have hlt : 2 * ((x / 2) % 2) + x % 2 < 4 := by
    have ha : (x / 2) % 2 < 2 := mod_lt _ (by norm_num)
    have hb : x % 2 < 2 := mod_lt _ (by norm_num)
    rcases lt_two_cases ha with h | h <;> rcases lt_two_cases hb with h' | h' <;> rw [h, h']
    · simp
    · simp
    · simpa using nat_lt (V := V) (a := 2) (b := 4) (by omega)
    · rw [show (2 : V) * 1 + 1 = 3 by norm_num]
      simpa using nat_lt (V := V) (a := 3) (b := 4) (by omega)
  have hEq : x = 4 * ((x / 2) / 2) + (2 * ((x / 2) % 2) + x % 2) := by
    calc x = 2 * (x / 2) + x % 2 := h1
      _ = 2 * (2 * ((x / 2) / 2) + (x / 2) % 2) + x % 2 := by rw [← h2]
      _ = (2 * 2) * ((x / 2) / 2) + (2 * ((x / 2) % 2) + x % 2) := by
        rw [mul_add, ← mul_assoc, add_assoc]
      _ = 4 * ((x / 2) / 2) + (2 * ((x / 2) % 2) + x % 2) := by
        rw [show (2 : V) * 2 = 4 by norm_num]
  exact div_eq_of_eq hlt hEq

private lemma mod_four_eq (x : V) : x % 4 = x % 2 + 2 * ((x / 2) % 2) := by
  have h1 := (div_add_mod x 2).symm
  have h2 := (div_add_mod (x / 2) 2).symm
  have hlt : x % 2 + 2 * ((x / 2) % 2) < 4 := by
    have ha : (x / 2) % 2 < 2 := mod_lt _ (by norm_num)
    have hb : x % 2 < 2 := mod_lt _ (by norm_num)
    rcases lt_two_cases ha with h | h <;> rcases lt_two_cases hb with h' | h' <;> rw [h, h']
    · simp
    · simp
    · simpa using nat_lt (V := V) (a := 2) (b := 4) (by omega)
    · rw [show (1 : V) + 2 * 1 = 3 by norm_num]
      simpa using nat_lt (V := V) (a := 3) (b := 4) (by omega)
  have hEq : x = 4 * ((x / 2) / 2) + (x % 2 + 2 * ((x / 2) % 2)) := by
    calc x = 2 * (x / 2) + x % 2 := h1
      _ = 2 * (2 * ((x / 2) / 2) + (x / 2) % 2) + x % 2 := by rw [← h2]
      _ = (2 * 2) * ((x / 2) / 2) + (x % 2 + 2 * ((x / 2) % 2)) := by
        rw [mul_add, ← mul_assoc, add_assoc, add_comm (2 * ((x / 2) % 2)) (x % 2)]
      _ = 4 * ((x / 2) / 2) + (x % 2 + 2 * ((x / 2) % 2)) := by
        rw [show (2 : V) * 2 = 4 by norm_num]
  exact rem_eq_of_eq hlt hEq

private lemma div_mul_eq_div_div {x a b : V} (ha : 0 < a) (hb : 0 < b) :
    x / (a * b) = (x / a) / b := by
  have h1 := (div_add_mod x a).symm
  have h2 := (div_add_mod (x / a) b).symm
  have hr1 : x % a < a := mod_lt x ha
  have hr2 : (x / a) % b < b := mod_lt (x / a) hb
  have hlt : a * ((x / a) % b) + x % a < a * b := by
    have hle : (x / a) % b + 1 ≤ b := lt_iff_succ_le.mp hr2
    calc a * ((x / a) % b) + x % a < a * ((x / a) % b) + a := add_lt_add_right hr1 _
      _ = a * ((x / a) % b + 1) := by rw [mul_add, mul_one]
      _ ≤ a * b := mul_le_mul_of_nonneg_left hle (Arithmetic.zero_le a)
  have hEq : x = (a * b) * ((x / a) / b) + (a * ((x / a) % b) + x % a) := by
    calc x = a * (x / a) + x % a := h1
      _ = a * (b * ((x / a) / b) + (x / a) % b) + x % a := by rw [← h2]
      _ = (a * b) * ((x / a) / b) + (a * ((x / a) % b) + x % a) := by
        rw [mul_add, ← mul_assoc, add_assoc]
  exact div_eq_of_eq hlt hEq

private lemma mod4_eq_of_three_mul_mod4 {a b : V} (ha : a < 4) (hb : b < 4)
    (h : (3 * a) % 4 = (3 * b) % 4) : a = b := by
  have hlt4 : ∀ u : V, u < 4 → u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
    intro u hu
    rcases zero_or_succ u with rfl | ⟨u1, rfl⟩; · exact Or.inl rfl
    rcases zero_or_succ u1 with rfl | ⟨u2, rfl⟩; · exact Or.inr (Or.inl (by simp))
    rcases zero_or_succ u2 with rfl | ⟨u3, rfl⟩; · exact Or.inr (Or.inr (Or.inl (by norm_num)))
    rcases zero_or_succ u3 with rfl | ⟨u4, rfl⟩; · exact Or.inr (Or.inr (Or.inr (by norm_num)))
    exfalso
    have h4 : (4 : V) ≤ u4 + 1 + 1 + 1 + 1 := by
      have h0 : (0 : V) ≤ u4 := Arithmetic.zero_le _
      calc (4 : V) = 0 + 1 + 1 + 1 + 1 := by norm_num
        _ ≤ u4 + 1 + 1 + 1 + 1 :=
          add_le_add (add_le_add (add_le_add (add_le_add h0 (le_refl 1)) (le_refl 1)) (le_refl 1)) (le_refl 1)
    exact not_le.mpr hu h4
  have h04 : (3 * (0 : V)) % 4 = 0 := by rw [mul_zero]; exact Arithmetic.zero_mod 4
  have h14 : (3 * (1 : V)) % 4 = 3 :=
    rem_eq_of_eq (q := 0) (by simpa using nat_lt (V := V) (a := 3) (b := 4) (by omega)) (by simp)
  have h24 : (3 * (2 : V)) % 4 = 2 :=
    rem_eq_of_eq (q := 1) (by simpa using nat_lt (V := V) (a := 2) (b := 4) (by omega)) (by norm_num)
  have h34 : (3 * (3 : V)) % 4 = 1 :=
    rem_eq_of_eq (q := 2) (by simp) (by norm_num)
  rcases hlt4 a ha with rfl | rfl | rfl | rfl <;>
  rcases hlt4 b hb with rfl | rfl | rfl | rfl <;>
  try rfl
  all_goals
    exfalso
    try rw [h04] at h
    try rw [h14] at h
    try rw [h24] at h
    try rw [h34] at h
    norm_num at h

private lemma mod4_add_four_mul (a q : V) : (4 * q + a) % 4 = a % 4 := by
  have hdm := (div_add_mod a 4).symm
  have h1 : 4 * q + a = 4 * (q + a / 4) + a % 4 := by
    rw [mul_add, add_assoc, ← hdm]
  exact rem_eq_of_eq (mod_lt a (by norm_num)) h1

lemma popBit_sound (pat : TapePat) (x : V) (h : MatchesPat pat x) :
    ∃ br ∈ popBit pat, x % 2 = (boolNat br.1 : V) ∧ MatchesPat br.2 (x / 2) := by
  induction pat generalizing x with
  | nil =>
    have hx : x = 0 := h
    subst hx
    exact ⟨(false, []), by simp [popBit], by simp [boolNat],
      by simp [MatchesPat]⟩
  | cons a rest ih =>
    cases a with
    | bit b =>
      exact ⟨(b, rest), by simp [popBit], h.1, h.2⟩
    | star1 b =>
      rcases h with ⟨p, _, hp, y, _, hx, hy⟩
      rcases Pow2.elim.mp hp with rfl | ⟨q, rfl, hq⟩
      · have hxy : x = y := by simpa using hx
        subst hxy
        obtain ⟨br, hmem, hmod, hdiv⟩ := ih x hy
        exact ⟨br, by simp [popBit, hmem], hmod, hdiv⟩
      · have hEq : x = 2 * ((boolNat b : V) * (q - 1) + q * y) + (boolNat b : V) := by
          rw [hx, mul_pred_two_mul hq.pos, mul_add, mul_add, mul_one]
          simp only [mul_assoc, mul_left_comm, add_left_comm, add_comm]
        have hb_lt : (boolNat b : V) < 2 := nat_lt (by cases b <;> simp [boolNat])
        have hmod : x % 2 = (boolNat b : V) := rem_eq_of_eq hb_lt hEq
        have hdiv : x / 2 = (boolNat b : V) * (q - 1) + q * y := div_eq_of_eq hb_lt hEq
        refine ⟨(b, .star1 b :: rest), by simp [popBit], hmod, ?_⟩
        exact mk_star1 hq hdiv hy
    | star2 b0 b1 =>
      rcases h with ⟨p, _, hp, y, _, hx, hy⟩
      rcases Pow4.elim.mp hp with rfl | ⟨q, rfl, hq⟩
      · have h3xy : 3 * x = 3 * y := by simpa using hx
        have hxy : x = y := mul_left_cancel₀ (by norm_num) h3xy
        subst hxy
        obtain ⟨br, hmem, hmod, hdiv⟩ := ih x hy
        exact ⟨br, by simp [popBit, hmem], hmod, hdiv⟩
      · set c : ℕ := boolNat b0 + 2 * boolNat b1
        have hc_lt : (c : V) < 4 := nat_lt (by cases b0 <;> cases b1 <;> simp [c, boolNat])
        have h3eq : 3 * x = 4 * ((c : V) * (q - 1) + 3 * q * y) + 3 * (c : V) := by
          have hx' : 3 * x = (c : V) * (3 + 4 * (q - 1)) + 3 * (4 * q) * y := by
            change 3 * x = (c : V) * (4 * q - 1) + 3 * (4 * q) * y at hx
            rw [hx, mul_pred_four_mul hq.pos]
          rw [hx', mul_add, mul_add]
          simp only [mul_assoc, mul_left_comm, mul_comm, add_left_comm, add_comm]
        have h3x_decomp : 3 * x = 4 * (3 * (x / 4)) + 3 * (x % 4) := by
          have hdm := (div_add_mod x 4).symm
          conv_lhs => rw [hdm]
          rw [mul_add]
          simp only [mul_left_comm]
        have hmod4_eq : (3 * (x % 4)) % 4 = (3 * (c : V)) % 4 := by
          have hL : (3 * x) % 4 = (3 * (x % 4)) % 4 := by
            rw [h3x_decomp]; exact mod4_add_four_mul _ _
          have hR : (3 * x) % 4 = (3 * (c : V)) % 4 := by
            rw [h3eq]; exact mod4_add_four_mul _ _
          rw [← hL, hR]
        have hxm4 : x % 4 = (c : V) :=
          mod4_eq_of_three_mul_mod4 (mod_lt x (by norm_num)) hc_lt hmod4_eq
        have h3div4 : 3 * (x / 4) = (c : V) * (q - 1) + 3 * q * y := by
          have h4eq : 4 * (3 * (x / 4)) = 4 * ((c : V) * (q - 1) + 3 * q * y) := by
            have := h3x_decomp.symm.trans h3eq
            rw [hxm4] at this
            exact add_right_cancel this
          exact mul_left_cancel₀ (by norm_num) h4eq
        have hbit0 : x % 2 = (boolNat b0 : V) := by
          have hm4 := mod_four_eq x
          rw [hxm4] at hm4
          have hc_eq : (c : V) = (boolNat b0 : V) + 2 * (boolNat b1 : V) := by
            simp only [c]; push_cast; rfl
          rw [hc_eq] at hm4
          have h2eq : ((boolNat b0 : V) + 2 * (boolNat b1 : V)) % 2 = (x % 2 + 2 * ((x / 2) % 2)) % 2 := by
            rw [hm4]
          rw [mod2_mul2_add] at h2eq
          have hrhs : (x % 2 + 2 * ((x / 2) % 2)) % 2 = x % 2 :=
            rem_eq_of_eq (mod_lt x (by norm_num)) (add_comm _ _)
          rw [hrhs] at h2eq
          exact h2eq.symm
        have hbit1 : (x / 2) % 2 = (boolNat b1 : V) := by
          have hm4 := mod_four_eq x
          rw [hxm4, hbit0] at hm4
          have hc_eq : (c : V) = (boolNat b0 : V) + 2 * (boolNat b1 : V) := by
            simp only [c]; push_cast; rfl
          rw [hc_eq] at hm4
          have h2 : 2 * (boolNat b1 : V) = 2 * ((x / 2) % 2) := add_left_cancel hm4
          exact (mul_left_cancel₀ (by norm_num) h2).symm
        refine ⟨(b0, .bit b1 :: .star2 b0 b1 :: rest), by simp [popBit], hbit0, ⟨hbit1, ?_⟩⟩
        rw [← div_four_eq_div_two_div_two x]
        exact mk_star2 hq h3div4 hy
    | block2 s1 s2 s3 =>
      have h0 : Block2Mem s1 s2 s3 (x % 4) := by
        have h1 : (1 : V) ≤ x ∨ x = 0 := by
          rcases zero_or_succ x with rfl | ⟨y, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl (by simp)
        rcases h1 with hle | rfl
        · simpa [Arithmetic.div_one] using h 1 hle pow4_one
        · left; simp
      have hdiv4 : MatchesPat [.block2 s1 s2 s3] (x / 4) := by
        intro p hp hp4
        have h4p : Pow4 (4 * p) := pow4_mul_four.mpr hp4
        by_cases h4ple : 4 * p ≤ x
        · have hd := h (4 * p) h4ple h4p
          rwa [div_mul_eq_div_div (by norm_num : (0 : V) < 4) hp4.pos] at hd
        · have hlt : x / 4 < p := by
            by_contra hge
            have hle : p ≤ x / 4 := by simpa using hge
            have h1 : 4 * p ≤ 4 * (x / 4) := mul_le_mul_of_nonneg_left hle (Arithmetic.zero_le 4)
            have h2 : 4 * (x / 4) ≤ x := by
              have hdm := div_add_mod x 4
              have : 4 * (x / 4) ≤ 4 * (x / 4) + x % 4 := le_self_add
              rwa [hdm] at this
            exact h4ple (le_trans h1 h2)
          have hdz : (x / 4) / p = 0 := div_eq_of_eq (q := 0) hlt (by simp)
          left; rw [hdz, Arithmetic.zero_mod]
      have hm4 := mod_four_eq x
      have hd4 := div_four_eq_div_two_div_two x
      rcases h0 with h0 | ⟨hs1, h1⟩ | ⟨hs2, h2⟩ | ⟨hs3, h3⟩
      · have hmod : x % 2 = 0 ∧ (x / 2) % 2 = 0 := by
          rw [h0] at hm4
          have h2a := add_eq_zero.mp hm4.symm
          exact ⟨h2a.1, (mul_eq_zero.mp h2a.2).resolve_left (by norm_num)⟩
        refine ⟨(false, .bit false :: [.block2 s1 s2 s3]), by simp [popBit], by simp [boolNat, hmod.1],
          ⟨by simp [boolNat, hmod.2], by rw [← hd4]; exact hdiv4⟩⟩
      · have hmod : x % 2 = 1 ∧ (x / 2) % 2 = 0 := by
          rw [h1] at hm4
          rcases lt_two_cases (mod_lt x (by norm_num : (0 : V) < 2)) with ha | ha <;>
          rcases lt_two_cases (mod_lt (x / 2) (by norm_num : (0 : V) < 2)) with hb | hb <;>
          rw [ha, hb] at hm4 <;> norm_num at hm4
          exact ⟨ha, hb⟩
        refine ⟨(true, .bit false :: [.block2 s1 s2 s3]), by simp [popBit, hs1], by simp [boolNat, hmod.1],
          ⟨by simp [boolNat, hmod.2], by rw [← hd4]; exact hdiv4⟩⟩
      · have hmod : x % 2 = 0 ∧ (x / 2) % 2 = 1 := by
          rw [h2] at hm4
          rcases lt_two_cases (mod_lt x (by norm_num : (0 : V) < 2)) with ha | ha <;>
          rcases lt_two_cases (mod_lt (x / 2) (by norm_num : (0 : V) < 2)) with hb | hb <;>
          rw [ha, hb] at hm4 <;> norm_num at hm4
          exact ⟨ha, hb⟩
        refine ⟨(false, .bit true :: [.block2 s1 s2 s3]), by simp [popBit, hs2], by simp [boolNat, hmod.1],
          ⟨by simp [boolNat, hmod.2], by rw [← hd4]; exact hdiv4⟩⟩
      · have hmod : x % 2 = 1 ∧ (x / 2) % 2 = 1 := by
          rw [h3] at hm4
          rcases lt_two_cases (mod_lt x (by norm_num : (0 : V) < 2)) with ha | ha <;>
          rcases lt_two_cases (mod_lt (x / 2) (by norm_num : (0 : V) < 2)) with hb | hb <;>
          rw [ha, hb] at hm4 <;> norm_num at hm4
          exact ⟨ha, hb⟩
        refine ⟨(true, .bit true :: [.block2 s1 s2 s3]), by simp [popBit, hs3], by simp [boolNat, hmod.1],
          ⟨by simp [boolNat, hmod.2], by rw [← hd4]; exact hdiv4⟩⟩

private lemma block2Mem_of_pairIn {s1 s2 s3 b0 b1 : Bool}
    (h : pairIn s1 s2 s3 b0 b1 = true) :
    Block2Mem s1 s2 s3 ((boolNat b0 : V) + 2 * (boolNat b1 : V)) := by
  cases b0 <;> cases b1
  · left; simp [boolNat]
  · right; right; left; exact ⟨h, by norm_num [boolNat]⟩
  · right; left; exact ⟨h, by norm_num [boolNat]⟩
  · right; right; right; exact ⟨h, by norm_num [boolNat]⟩

private lemma block2_cons_four {s1 s2 s3 : Bool} {c y : V}
    (hc_lt : c < 4) (hc_mem : Block2Mem s1 s2 s3 c)
    (hy : ∀ p ≤ y, Pow4 p → Block2Mem s1 s2 s3 ((y / p) % 4)) :
    ∀ p ≤ c + 4 * y, Pow4 p → Block2Mem s1 s2 s3 (((c + 4 * y) / p) % 4) := by
  intro p _ hp4
  rcases Pow4.elim.mp hp4 with rfl | ⟨q, rfl, hq4⟩
  · rw [Arithmetic.div_one, add_comm c (4 * y), mod4_add_four_mul, rem_eq_of_eq (q := 0) hc_lt (by simp)]
    exact hc_mem
  · have hdiv4 : (c + 4 * y) / 4 = y := div_eq_of_eq hc_lt (add_comm _ _)
    rw [div_mul_eq_div_div (by norm_num : (0 : V) < 4) hq4.pos, hdiv4]
    by_cases hqy : q ≤ y
    · exact hy q hqy hq4
    · left
      rw [div_eq_of_eq (q := 0) (not_le.mp hqy) (by simp), Arithmetic.zero_mod]

private lemma pow4_mul_sub_one {p q : V} (hp : Pow4 p) (hq : Pow4 q) :
    p * q - 1 = (p - 1) + p * (q - 1) := by
  have hp1 : 1 ≤ p := pos_iff_one_le.mp hp.pos
  have hq1 : 1 ≤ q := pos_iff_one_le.mp hq.pos
  have hpq1 : 1 ≤ p * q := le_trans hp1 (by simpa [mul_one] using mul_le_mul_of_nonneg_left hq1 (Arithmetic.zero_le p))
  have h1 : ((p - 1) + p * (q - 1)) + 1 = p * q := by
    calc (p - 1) + p * (q - 1) + 1 = p * (q - 1) + ((p - 1) + 1) := by simp only [add_assoc, add_comm]
      _ = p * (q - 1) + p := by rw [tsub_add_cancel_of_le hp1]
      _ = p * ((q - 1) + 1) := by rw [mul_add, mul_one]
      _ = p * q := by rw [tsub_add_cancel_of_le hq1]
  exact add_right_cancel (by rw [tsub_add_cancel_of_le hpq1, h1])

private lemma pow2_mul_sub_one {p q : V} (hp : Pow2 p) (hq : Pow2 q) :
    p * q - 1 = (p - 1) + p * (q - 1) := by
  have hp1 : 1 ≤ p := pos_iff_one_le.mp hp.pos
  have hq1 : 1 ≤ q := pos_iff_one_le.mp hq.pos
  have hpq1 : 1 ≤ p * q := le_trans hp1 (by simpa [mul_one] using mul_le_mul_of_nonneg_left hq1 (Arithmetic.zero_le p))
  have h1 : ((p - 1) + p * (q - 1)) + 1 = p * q := by
    calc (p - 1) + p * (q - 1) + 1 = p * (q - 1) + ((p - 1) + 1) := by simp only [add_assoc, add_comm]
      _ = p * (q - 1) + p := by rw [tsub_add_cancel_of_le hp1]
      _ = p * ((q - 1) + 1) := by rw [mul_add, mul_one]
      _ = p * q := by rw [tsub_add_cancel_of_le hq1]
  exact add_right_cancel (by rw [tsub_add_cancel_of_le hpq1, h1])

private lemma pow4_dvd_of_le {a b : V} (ha : Pow4 a) (hb : Pow4 b) (hle : a ≤ b) :
    ∃ r, b = a * r ∧ Pow4 r := by
  rcases ha.1.dvd_of_le hb.1 hle with ⟨r, hr⟩
  have hr2 : Pow2 r := (Pow2.mul_iff.mp (hr ▸ hb.1)).2
  rcases hb.2 with ⟨x, _, hx⟩
  rcases ha.2 with ⟨y, _, hy⟩
  have hy_pos : 0 < y := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, zero_mul] at hy; exact not_pow2_zero (hy ▸ ha.1)
  have hyx : y ≤ x := by
    by_contra hgt
    have hxy : x < y := not_le.mp hgt
    have hlt : x * x < y * y := mul_lt_mul' (le_of_lt hxy) hxy (Arithmetic.zero_le x) hy_pos
    rw [← hx, ← hy] at hlt
    exact not_le.mpr hlt hle
  have hy2 : Pow2 y := (Pow2.mul_iff.mp (hy ▸ ha.1)).1
  have hx2 : Pow2 x := (Pow2.mul_iff.mp (hx ▸ hb.1)).1
  rcases hy2.dvd_of_le hx2 hyx with ⟨d, hd⟩
  have hr_sq : r = d * d := by
    have har : a * r = a * (d * d) := by
      calc a * r = b := hr.symm
        _ = x * x := hx
        _ = (y * d) * (y * d) := by rw [hd]
        _ = (y * y) * (d * d) := by simp only [mul_assoc, mul_left_comm]
        _ = a * (d * d) := by rw [← hy]
    exact mul_left_cancel₀ (ne_of_gt ha.pos) har
  refine ⟨r, hr, hr2, d, ?_, hr_sq⟩
  have hd0 : 0 < d := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, zero_mul] at hr_sq; exact not_pow2_zero (hr_sq ▸ hr2)
  calc d = 1 * d := by simp
    _ ≤ d * d := mul_le_mul_of_nonneg_right (pos_iff_one_le.mp hd0) (Arithmetic.zero_le d)
    _ = r := hr_sq.symm

private lemma pow4_sub_one_dvd_three {q : V} (hq4 : Pow4 q) : ∃ w, q - 1 = 3 * w := by
  rcases hq4.2 with ⟨b, _, hb⟩
  have hb3 : b % 3 ≠ 0 := by
    intro h0
    have h3b : 3 ∣ b := ⟨b / 3, by have := (div_add_mod b 3).symm; rwa [h0, add_zero] at this⟩
    have h3q : 3 ∣ q := hb.symm ▸ dvd_mul_of_dvd_left h3b b
    have h23 : 2 ∣ (3 : V) := hq4.1.dvd (le_of_dvd hq4.pos h3q) (by norm_num) h3q
    rcases h23 with ⟨k, hk⟩
    rcases zero_or_succ k with rfl | ⟨k1, rfl⟩; · norm_num at hk
    rcases zero_or_succ k1 with rfl | ⟨k2, rfl⟩; · norm_num at hk
    have h4 : (4 : V) ≤ 2 * (k2 + 1 + 1) := by
      calc (4 : V) = 2 * (0 + 1 + 1) := by norm_num
        _ ≤ 2 * (k2 + 1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (Arithmetic.zero_le _) (le_refl 1)) (le_refl 1))
            (Arithmetic.zero_le 2)
    rw [← hk] at h4; exact not_lt.mpr h4 (nat_lt (a := 3) (b := 4) (by omega))
  have hbmod : b % 3 = 1 ∨ b % 3 = 2 := by
    have hlt := mod_lt b (by norm_num : (0 : V) < 3)
    rcases zero_or_succ (b % 3) with h0 | ⟨r1, hr1⟩
    · exact absurd h0 hb3
    · rcases zero_or_succ r1 with rfl | ⟨r2, rfl⟩
      · exact Or.inl (by simpa using hr1)
      · rcases zero_or_succ r2 with rfl | ⟨r3, rfl⟩
        · exact Or.inr (by rw [hr1]; norm_num)
        · exfalso
          have h3 : (3 : V) ≤ r3 + 1 + 1 + 1 := by
            calc (3 : V) = 0 + 1 + 1 + 1 := by norm_num
              _ ≤ r3 + 1 + 1 + 1 :=
                add_le_add (add_le_add (add_le_add (Arithmetic.zero_le _) (le_refl 1)) (le_refl 1)) (le_refl 1)
          rw [← hr1] at h3
          exact not_le.mpr hlt h3
  set k : V := b / 3
  have hdm : b = 3 * k + b % 3 := (div_add_mod b 3).symm
  rcases hbmod with h1 | h2
  · refine ⟨3 * k * k + 2 * k, ?_⟩
    have h6 : (3 : V) * k + 3 * k = 3 * (2 * k) := by rw [← mul_add, ← two_mul]
    have hqeq : q = 3 * (3 * k * k + 2 * k) + 1 := by
      have hb1 : b = 3 * k + 1 := by rw [hdm, h1]
      rw [hb, hb1]
      calc (3 * k + 1) * (3 * k + 1)
          = (3 * k) * (3 * k) + 3 * k + (3 * k + 1) := by
            rw [add_mul, mul_add, mul_add, mul_one, one_mul, mul_one]
        _ = 3 * (3 * k * k) + (3 * k + 3 * k) + 1 := by
            rw [show (3 * k) * (3 * k) = 3 * (3 * k * k) by simp only [mul_assoc, mul_left_comm]]
            simp only [add_assoc]
        _ = 3 * (3 * k * k) + 3 * (2 * k) + 1 := by rw [h6]
        _ = 3 * (3 * k * k + 2 * k) + 1 := by rw [← mul_add]
    exact add_right_cancel (by rw [tsub_add_cancel_of_le (pos_iff_one_le.mp hq4.pos), hqeq])
  · refine ⟨3 * k * k + 4 * k + 1, ?_⟩
    have h12 : 3 * k * 2 + 2 * (3 * k) = 3 * (4 * k) := by
      calc 3 * k * 2 + 2 * (3 * k)
          = 3 * (2 * k) + 3 * (2 * k) := by simp only [mul_left_comm, mul_comm]
        _ = 3 * (2 * k + 2 * k) := by rw [← mul_add]
        _ = 3 * ((2 + 2) * k) := by rw [← add_mul]
        _ = 3 * (4 * k) := by rw [show (2 : V) + 2 = 4 by norm_num]
    have hqeq : q = 3 * (3 * k * k + 4 * k + 1) + 1 := by
      have hb2 : b = 3 * k + 2 := by rw [hdm, h2]
      rw [hb, hb2]
      calc (3 * k + 2) * (3 * k + 2)
          = (3 * k) * (3 * k) + 3 * k * 2 + (2 * (3 * k) + 2 * 2) := by
            rw [add_mul, mul_add, mul_add]
        _ = 3 * (3 * k * k) + (3 * k * 2 + 2 * (3 * k)) + (3 * 1 + 1) := by
            rw [show (3 * k) * (3 * k) = 3 * (3 * k * k) by simp only [mul_assoc, mul_left_comm],
              show (2 : V) * 2 = 3 * 1 + 1 by norm_num]
            simp only [add_assoc]
        _ = 3 * (3 * k * k) + 3 * (4 * k) + 3 * 1 + 1 := by
            rw [h12, ← add_assoc]
        _ = 3 * (3 * k * k + 4 * k + 1) + 1 := by
            rw [← mul_add, ← mul_add]
    exact add_right_cancel (by rw [tsub_add_cancel_of_le (pos_iff_one_le.mp hq4.pos), hqeq])

private lemma block2_star2 {s1 s2 s3 c0 c1 : Bool}
    (hc : pairIn s1 s2 s3 c0 c1 = true) {p y x : V} (hp : Pow4 p)
    (hx : 3 * x = ((boolNat c0 + 2 * boolNat c1 : ℕ) : V) * (p - 1) + 3 * p * y)
    (hy : ∀ q ≤ y, Pow4 q → Block2Mem s1 s2 s3 ((y / q) % 4)) :
    ∀ q ≤ x, Pow4 q → Block2Mem s1 s2 s3 ((x / q) % 4) := by
  set c : ℕ := boolNat c0 + 2 * boolNat c1
  have hc_lt : (c : V) < 4 := nat_lt (by cases c0 <;> cases c1 <;> simp [c, boolNat])
  have hc_le3 : (c : V) ≤ 3 := nat_le (by cases c0 <;> cases c1 <;> simp [c, boolNat])
  have hc_mem : Block2Mem s1 s2 s3 (c : V) := by
    have hce : (c : V) = (boolNat c0 : V) + 2 * (boolNat c1 : V) := by simp only [c]; push_cast; rfl
    rw [hce]; exact block2Mem_of_pairIn hc
  intro q _ hq4
  by_cases hqp : q < p
  · obtain ⟨r, hr, hr4⟩ := pow4_dvd_of_le hq4 hp (le_of_lt hqp)
    have hr_ne1 : r ≠ 1 := fun h1 ↦ _root_.lt_irrefl _ (by rw [h1, mul_one] at hr; exact hr ▸ hqp)
    rcases Pow4.elim.mp hr4 with rfl | ⟨r', rfl, hr'4⟩
    · exact absurd rfl hr_ne1
    · obtain ⟨wq, hwq⟩ := pow4_sub_one_dvd_three hq4
      obtain ⟨wr, hwr⟩ := pow4_sub_one_dvd_three hr4
      have hxeq : x = q * ((c : V) * wr + 4 * r' * y) + (c : V) * wq := by
        have h3 : 3 * x = 3 * (q * ((c : V) * wr + 4 * r' * y) + (c : V) * wq) := by
          rw [hx, hr, pow4_mul_sub_one hq4 hr4, hwq, hwr, mul_add]
          rw [mul_add, mul_add, mul_add]
          simp only [mul_assoc, mul_left_comm, mul_comm, add_left_comm, add_comm]
        exact mul_left_cancel₀ (by norm_num) h3
      have hcwq_lt : (c : V) * wq < q := by
        have h3lt : 3 * ((c : V) * wq) < 3 * q := by
          have h1 : 3 * ((c : V) * wq) = (c : V) * (q - 1) := by
            rw [hwq]; simp only [mul_assoc, mul_left_comm, mul_comm]
          have hq1 : q - 1 < q := by
            have hqeq : (q - 1) + 1 = q := tsub_add_cancel_of_le (pos_iff_one_le.mp hq4.pos)
            rw [← hqeq]; simp
          rw [h1]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc_le3 (Arithmetic.zero_le _))
            (mul_lt_mul_of_pos_left hq1 (by norm_num))
        exact lt_of_mul_lt_mul_left h3lt (Arithmetic.zero_le _)
      have hdivq : x / q = (c : V) * wr + 4 * r' * y := div_eq_of_eq hcwq_lt hxeq
      have h3divq : 3 * (x / q) = 4 * ((c : V) * (r' - 1) + 3 * r' * y) + 3 * (c : V) := by
        calc 3 * (x / q) = 3 * ((c : V) * wr + 4 * r' * y) := by rw [hdivq]
          _ = (c : V) * (3 * wr) + 3 * (4 * r') * y := by
            rw [mul_add]; simp only [mul_assoc, mul_left_comm]
          _ = (c : V) * (4 * r' - 1) + 3 * (4 * r') * y := by rw [← hwr]
          _ = (c : V) * (3 + 4 * (r' - 1)) + 3 * (4 * r') * y := by rw [mul_pred_four_mul hr'4.pos]
          _ = 4 * ((c : V) * (r' - 1) + 3 * r' * y) + 3 * (c : V) := by
            rw [mul_add, mul_add]
            simp only [mul_assoc, mul_left_comm, mul_comm, add_left_comm, add_comm]
      have h3decomp : 3 * (x / q) = 4 * (3 * ((x / q) / 4)) + 3 * ((x / q) % 4) := by
        conv_lhs => rw [← div_add_mod (x / q) 4]
        rw [mul_add]; simp only [mul_left_comm]
      have hm4 : (3 * ((x / q) % 4)) % 4 = (3 * (c : V)) % 4 := by
        have hL : (3 * (x / q)) % 4 = (3 * ((x / q) % 4)) % 4 := by
          rw [h3decomp]; exact mod4_add_four_mul _ _
        have hR : (3 * (x / q)) % 4 = (3 * (c : V)) % 4 := by
          rw [h3divq]; exact mod4_add_four_mul _ _
        rw [← hL, hR]
      have heq : (x / q) % 4 = (c : V) :=
        mod4_eq_of_three_mul_mod4 (mod_lt _ (by norm_num)) hc_lt hm4
      rw [heq]; exact hc_mem
  · have hpq : p ≤ q := not_lt.mp hqp
    obtain ⟨r, hr, hr4⟩ := pow4_dvd_of_le hp hq4 hpq
    obtain ⟨wp, hwp⟩ := pow4_sub_one_dvd_three hp
    have hxeq : x = p * y + (c : V) * wp := by
      have h3 : 3 * x = 3 * (p * y + (c : V) * wp) := by
        rw [hx, hwp, mul_add]
        simp only [mul_assoc, mul_left_comm, mul_comm, add_comm]
      exact mul_left_cancel₀ (by norm_num) h3
    have hcwp_lt : (c : V) * wp < p := by
      have h3lt : 3 * ((c : V) * wp) < 3 * p := by
        have h1 : 3 * ((c : V) * wp) = (c : V) * (p - 1) := by
          rw [hwp]; simp only [mul_assoc, mul_left_comm, mul_comm]
        have hp1 : p - 1 < p := by
          have hpeq : (p - 1) + 1 = p := tsub_add_cancel_of_le (pos_iff_one_le.mp hp.pos)
          rw [← hpeq]; simp
        rw [h1]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc_le3 (Arithmetic.zero_le _))
          (mul_lt_mul_of_pos_left hp1 (by norm_num))
      exact lt_of_mul_lt_mul_left h3lt (Arithmetic.zero_le _)
    have hdivp : x / p = y := div_eq_of_eq hcwp_lt hxeq
    rw [hr, div_mul_eq_div_div hp.pos hr4.pos, hdivp]
    by_cases hry : r ≤ y
    · exact hy r hry hr4
    · left; rw [div_eq_of_eq (q := 0) (not_le.mp hry) (by simp), Arithmetic.zero_mod]

private lemma inBlock2_sound (s1 s2 s3 : Bool) (spec : TapePat)
    (h : inBlock2 s1 s2 s3 spec = true) :
    ∀ x : V, MatchesPat spec x → MatchesPat [.block2 s1 s2 s3] x := by
  by_cases hall : (s1 && s2 && s3) = true
  · simp only [Bool.and_eq_true] at hall
    rcases hall with ⟨⟨rfl, rfl⟩, rfl⟩
    intro x _ p _ _
    have hlt := mod_lt (x / p) (by norm_num : (0 : V) < 4)
    rcases zero_or_succ ((x / p) % 4) with h0 | ⟨u1, hu1⟩; · exact Or.inl h0
    rcases zero_or_succ u1 with rfl | ⟨u2, rfl⟩; · exact Or.inr (Or.inl ⟨rfl, by simpa using hu1⟩)
    rcases zero_or_succ u2 with rfl | ⟨u3, rfl⟩; · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hu1]; norm_num⟩))
    rcases zero_or_succ u3 with rfl | ⟨u4, rfl⟩; · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hu1]; norm_num⟩))
    exfalso
    have h4 : (4 : V) ≤ u4 + 1 + 1 + 1 + 1 := by
      calc (4 : V) = 0 + 1 + 1 + 1 + 1 := by norm_num
        _ ≤ u4 + 1 + 1 + 1 + 1 :=
          add_le_add (add_le_add (add_le_add (add_le_add (Arithmetic.zero_le _) (le_refl 1)) (le_refl 1)) (le_refl 1)) (le_refl 1)
    rw [← hu1] at h4
    exact not_le.mpr hlt h4
  · unfold inBlock2 at h
    simp only [hall, Bool.false_eq_true, ↓reduceIte] at h
    cases spec with
    | nil =>
      intro x hx
      have hx0 : x = 0 := hx
      subst hx0
      intro p _ _
      left; simp [Arithmetic.zero_div]
    | cons a rest =>
      cases a with
      | bit c0 =>
        cases rest with
        | nil =>
          intro x ⟨hmod, hdiv⟩
          have hdiv0 : x / 2 = 0 := hdiv
          have hx_eq : x = (boolNat c0 : V) + 2 * (boolNat false : V) + 4 * 0 := by
            have hdm := (div_add_mod x 2).symm
            rw [hdiv0, hmod] at hdm
            simp [boolNat, hdm]
          have hclt : (boolNat c0 : V) + 2 * (boolNat false : V) < 4 := by
            cases c0
            · simp [boolNat]
            · simp [boolNat]
          rw [hx_eq]
          exact block2_cons_four hclt (block2Mem_of_pairIn h)
            (fun p _ _ ↦ Or.inl (by simp [Arithmetic.zero_div]))
        | cons a2 rest2 =>
          cases a2 with
          | bit c1 =>
            simp only [Bool.and_eq_true] at h
            intro x ⟨hmod0, hmod1, hrest⟩
            have hx_eq : x = ((boolNat c0 : V) + 2 * (boolNat c1 : V)) + 4 * (x / 4) := by
              have h1 := (div_add_mod x 2).symm
              have h2 := (div_add_mod (x / 2) 2).symm
              rw [div_four_eq_div_two_div_two x]
              calc x = 2 * (x / 2) + x % 2 := h1
                _ = 2 * (2 * ((x / 2) / 2) + (x / 2) % 2) + x % 2 := by rw [← h2]
                _ = (x % 2 + 2 * ((x / 2) % 2)) + (2 * 2) * ((x / 2) / 2) := by
                  rw [mul_add, ← mul_assoc]; simp only [add_assoc, add_comm]
                _ = ((boolNat c0 : V) + 2 * (boolNat c1 : V)) + 4 * ((x / 2) / 2) := by
                  rw [hmod0, hmod1, show (2 : V) * 2 = 4 by norm_num]
            have hclt : (boolNat c0 : V) + 2 * (boolNat c1 : V) < 4 := by
              cases c0 <;> cases c1
              · simp [boolNat]
              · simpa [boolNat] using nat_lt (V := V) (a := 2) (b := 4) (by omega)
              · simp [boolNat]
              · rw [show (boolNat true : V) + 2 * (boolNat true : V) = 3 by norm_num [boolNat]]
                simpa using nat_lt (V := V) (a := 3) (b := 4) (by omega)
            have hih : MatchesPat [.block2 s1 s2 s3] (x / 4) := by
              rw [div_four_eq_div_two_div_two x]
              exact inBlock2_sound s1 s2 s3 rest2 h.2 _ hrest
            rw [hx_eq]
            exact block2_cons_four hclt (block2Mem_of_pairIn h.1) hih
          | star1 _ => simp at h
          | star2 _ _ => simp at h
          | block2 _ _ _ => simp at h
      | star1 _ => simp at h
      | star2 c0 c1 =>
        simp only [Bool.and_eq_true] at h
        intro x ⟨p, _, hp4, y, _, hx, hy⟩
        exact block2_star2 h.1 hp4 hx (inBlock2_sound s1 s2 s3 rest h.2 y hy)
      | block2 t1 t2 t3 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
        intro x hx p hp hp4
        rcases hx p hp hp4 with h0 | ⟨ht1, h1⟩ | ⟨ht2, h2⟩ | ⟨ht3, h3⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl ⟨by rcases h.1.1 with h' | h' <;> simp_all, h1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by rcases h.1.2 with h' | h' <;> simp_all, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by rcases h.2 with h' | h' <;> simp_all, h3⟩))
termination_by spec.length

lemma subsumesFuel_sound (fuel : ℕ) (gen spec : TapePat) (h : subsumesFuel fuel gen spec = true) :
    ∀ x : V, MatchesPat spec x → MatchesPat gen x := by
  induction fuel generalizing gen spec with
  | zero => simp [subsumesFuel] at h
  | succ fuel ih =>
    unfold subsumesFuel at h
    by_cases heq : (gen == spec) = true
    · have hge : gen = spec := beq_iff_eq.mp heq
      subst hge; intro x hx; exact hx
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      cases gen with
      | nil =>
        cases spec with
        | nil => intro x hx; exact hx
        | cons a srest =>
          cases a with
          | bit b =>
            cases b with
            | true => simp at h
            | false =>
              intro x ⟨hmod, hdiv⟩
              have h0 : x / 2 = 0 := ih [] srest h (x / 2) hdiv
              have hdm := (div_add_mod x 2).symm
              rw [h0, hmod] at hdm
              simpa [MatchesPat, boolNat] using hdm
          | star1 b =>
            cases b with
            | true => simp at h
            | false =>
              intro x ⟨p, _, _, y, _, hx, hy⟩
              have hy0 : y = 0 := ih [] srest h y hy
              change x = 0
              rw [hx, hy0]; simp [boolNat]
          | star2 b0 b1 =>
            cases b0 <;> cases b1 <;> simp at h
            intro x ⟨p, _, _, y, _, hx, hy⟩
            have hy0 : y = 0 := ih [] srest h y hy
            have h3x : 3 * x = 0 := by rw [hx, hy0]; simp [boolNat]
            exact (mul_eq_zero.mp h3x).resolve_left (by norm_num)
          | block2 t1 t2 t3 =>
            cases t1 <;> cases t2 <;> cases t3 <;> simp at h
            intro x hx
            have hzero : ∀ z : V, MatchesPat [.block2 false false false] z → z = 0 := by
              intro z
              induction z using ISigma0.order_induction with
              | hP =>
                have : 𝚺ᴬ₀-Predicate (MatchesPat [.block2 false false false] : V → Prop) :=
                  matchesPat_definable _
                definability
              | ind z ihz =>
                intro hz
                rcases zero_or_succ z with rfl | ⟨z', rfl⟩
                · rfl
                · have h0 : ((z' + 1) / 1) % 4 = 0 := by
                    rcases hz 1 (by simp) pow4_one with h0 | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
                    · exact h0
                    · cases h1
                    · cases h2
                    · cases h3
                  rw [Arithmetic.div_one] at h0
                  have hdiv_lt : (z' + 1) / 4 < z' + 1 := by
                    have hdm := (div_add_mod (z' + 1) 4).symm
                    have hpos : 0 < (z' + 1) / 4 := by
                      by_contra hnp
                      have hz0 : (z' + 1) / 4 = 0 := by simpa using hnp
                      rw [hz0, h0] at hdm; simp at hdm
                    have h1 : (z' + 1) / 4 < 4 * ((z' + 1) / 4) := by
                      calc (z' + 1) / 4 = 1 * ((z' + 1) / 4) := by simp
                        _ < 4 * ((z' + 1) / 4) := mul_lt_mul_of_pos_right (by simp) hpos
                    exact lt_of_lt_of_le h1 (by
                      have hdm' : 4 * ((z' + 1) / 4) = z' + 1 := by
                        rw [← add_zero (4 * ((z' + 1) / 4)), ← h0, div_add_mod]
                      exact le_of_eq hdm')
                  have hdiv_mem : MatchesPat [.block2 false false false] ((z' + 1) / 4) := by
                    intro p _ hp4
                    have h4p : Pow4 (4 * p) := pow4_mul_four.mpr hp4
                    by_cases h4ple : 4 * p ≤ z' + 1
                    · have := hz (4 * p) h4ple h4p
                      rwa [div_mul_eq_div_div (by norm_num : (0 : V) < 4) hp4.pos] at this
                    · left
                      have hlt : (z' + 1) / 4 < p := by
                        by_contra hge
                        have hle : p ≤ (z' + 1) / 4 := not_lt.mp hge
                        have h1 : 4 * p ≤ 4 * ((z' + 1) / 4) :=
                          mul_le_mul_of_nonneg_left hle (Arithmetic.zero_le 4)
                        have h2 : 4 * ((z' + 1) / 4) ≤ z' + 1 := by
                          have hdm := div_add_mod (z' + 1) 4
                          have : 4 * ((z' + 1) / 4) ≤ 4 * ((z' + 1) / 4) + (z' + 1) % 4 := le_self_add
                          rwa [hdm] at this
                        exact h4ple (le_trans h1 h2)
                      rw [div_eq_of_eq (q := 0) hlt (by simp), Arithmetic.zero_mod]
                  have hdiv0 := ihz ((z' + 1) / 4) hdiv_lt hdiv_mem
                  have hdm := (div_add_mod (z' + 1) 4).symm
                  rw [hdiv0, h0] at hdm
                  simp at hdm
            exact hzero x hx
      | cons g grest =>
        cases g with
        | bit b =>
          cases spec with
          | nil =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
            intro x hx
            have hx0 : x = 0 := hx
            subst hx0
            rw [h.1]
            exact ⟨by simp [boolNat],
              by rw [Arithmetic.zero_div]; exact ih grest [] h.2 0 rfl⟩
          | cons a srest =>
            cases a with
            | bit b' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨rfl, hsub⟩
              intro x ⟨hmod, hdiv⟩
              exact ⟨hmod, ih grest srest hsub (x / 2) hdiv⟩
            | star1 _ => simp at h
            | star2 _ _ => simp at h
            | block2 _ _ _ => simp at h
        | star1 b =>
          simp only [Bool.or_eq_true] at h
          rcases h with h0 | h1
          · intro x hx
            exact mk_star1 pow2_one (by simp) (ih grest spec h0 x hx)
          · cases spec with
            | nil => simp at h1
            | cons a srest =>
              cases a with
              | star1 b' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at h1
                rcases h1 with ⟨rfl, hsub⟩
                intro x ⟨p1, _, hp1, y1, _, hx1, hy1⟩
                obtain ⟨p2, _, hp2, y2, _, hy2_eq, hy2⟩ := ih (.star1 b :: grest) srest hsub y1 hy1
                have hx_eq : x = (boolNat b : V) * (p1 * p2 - 1) + (p1 * p2) * y2 := by
                  rw [hx1, hy2_eq, pow2_mul_sub_one hp1 hp2, mul_add, mul_add]
                  simp only [mul_assoc, mul_left_comm, add_assoc]
                exact mk_star1 (hp1.mul hp2) hx_eq hy2
              | bit b' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at h1
                rcases h1 with ⟨rfl, hsub⟩
                intro x ⟨hmod, hdiv⟩
                obtain ⟨p2, _, hp2, y2, _, hy2_eq, hy2⟩ := ih (.star1 b :: grest) srest hsub (x / 2) hdiv
                have hx_eq : x = (boolNat b : V) * (2 * p2 - 1) + (2 * p2) * y2 := by
                  have hdm := (div_add_mod x 2).symm
                  rw [hdm, hmod, hy2_eq, mul_pred_two_mul hp2.pos, mul_add, mul_add, mul_one]
                  simp only [mul_assoc, mul_left_comm, add_left_comm, add_comm]
                exact mk_star1 (pow2_mul_two.mpr hp2) hx_eq hy2
              | star2 _ _ => simp at h1
              | block2 _ _ _ => simp at h1
        | star2 b0 b1 =>
          simp only [Bool.or_eq_true] at h
          rcases h with h0 | h1
          · intro x hx
            exact mk_star2 pow4_one (by simp) (ih grest spec h0 x hx)
          · cases spec with
            | nil => simp at h1
            | cons a srest =>
              cases a with
              | star2 c0 c1 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at h1
                rcases h1 with ⟨⟨rfl, rfl⟩, hsub⟩
                intro x ⟨p1, _, hp1, y1, _, hx1, hy1⟩
                obtain ⟨p2, _, hp2, y2, _, hy2_eq, hy2⟩ :=
                  ih (.star2 b0 b1 :: grest) srest hsub y1 hy1
                have hx_eq : 3 * x = ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * (p1 * p2 - 1) +
                    3 * (p1 * p2) * y2 := by
                  have hp1_mul : 3 * p1 * y1 = p1 * (3 * y1) := by simp only [mul_assoc, mul_left_comm]
                  rw [hx1, hp1_mul, hy2_eq, pow4_mul_sub_one hp1 hp2, mul_add, mul_add]
                  simp only [mul_assoc, mul_left_comm, add_assoc]
                exact mk_star2 (hp1.mul hp2) hx_eq hy2
              | bit c0 =>
                cases srest with
                | nil =>
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
                  rcases h1 with ⟨⟨rfl, rfl⟩, hsub⟩
                  intro x ⟨hmod, hdiv⟩
                  obtain ⟨p2, _, hp2, y2, _, hy2_eq, hy2⟩ :=
                    ih (.star2 b0 false :: grest) [] hsub (x / 2) hdiv
                  have hdiv0 : x / 2 = 0 := hdiv
                  have hx_eq : 3 * x = ((boolNat b0 + 2 * boolNat false : ℕ) : V) * (4 * p2 - 1) +
                      3 * (4 * p2) * y2 := by
                    have hdm := (div_add_mod x 2).symm
                    rw [hdiv0, hmod] at hdm
                    have h3y2 : ((boolNat b0 + 2 * boolNat false : ℕ) : V) * (p2 - 1) + 3 * p2 * y2 = 0 := by
                      rw [← hy2_eq, hdiv0, mul_zero]
                    have hc_eq : ((boolNat b0 + 2 * boolNat false : ℕ) : V) = (boolNat b0 : V) := by
                      simp [boolNat]
                    calc 3 * x = 3 * (boolNat b0 : V) := by rw [hdm]; simp
                      _ = ((boolNat b0 + 2 * boolNat false : ℕ) : V) * 3 + 4 * 0 := by
                          rw [hc_eq, mul_zero, add_zero, mul_comm]
                      _ = ((boolNat b0 + 2 * boolNat false : ℕ) : V) * 3 +
                            4 * (((boolNat b0 + 2 * boolNat false : ℕ) : V) * (p2 - 1) + 3 * p2 * y2) := by
                          rw [h3y2]
                      _ = ((boolNat b0 + 2 * boolNat false : ℕ) : V) * (3 + 4 * (p2 - 1)) +
                            3 * (4 * p2) * y2 := by
                          rw [mul_add, mul_add]
                          simp only [mul_assoc, mul_left_comm, mul_comm, add_assoc]
                      _ = ((boolNat b0 + 2 * boolNat false : ℕ) : V) * (4 * p2 - 1) +
                            3 * (4 * p2) * y2 := by
                          rw [mul_pred_four_mul hp2.pos]
                  exact mk_star2 (pow4_mul_four.mpr hp2) hx_eq hy2
                | cons a2 srest2 =>
                  cases a2 with
                  | bit c1 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at h1
                    rcases h1 with ⟨⟨rfl, rfl⟩, hsub⟩
                    intro x ⟨hmod0, hmod1, hrest⟩
                    obtain ⟨p2, _, hp2, y2, _, hy2_eq, hy2⟩ :=
                      ih (.star2 b0 b1 :: grest) srest2 hsub ((x / 2) / 2) hrest
                    have hx_decomp : x = (boolNat b0 : V) + 2 * (boolNat b1 : V) + 4 * ((x / 2) / 2) := by
                      have h1 := (div_add_mod x 2).symm
                      have h2 := (div_add_mod (x / 2) 2).symm
                      calc x = 2 * (x / 2) + x % 2 := h1
                        _ = 2 * (2 * ((x / 2) / 2) + (x / 2) % 2) + x % 2 := by rw [← h2]
                        _ = (x % 2 + 2 * ((x / 2) % 2)) + (2 * 2) * ((x / 2) / 2) := by
                          rw [mul_add, ← mul_assoc]; simp only [add_assoc, add_comm]
                        _ = (boolNat b0 : V) + 2 * (boolNat b1 : V) + 4 * ((x / 2) / 2) := by
                          rw [hmod0, hmod1, show (2 : V) * 2 = 4 by norm_num]
                    have hx_eq : 3 * x = ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * (4 * p2 - 1) +
                        3 * (4 * p2) * y2 := by
                      have hc_eq : ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) =
                          (boolNat b0 : V) + 2 * (boolNat b1 : V) := by push_cast; rfl
                      calc 3 * x = 3 * ((boolNat b0 : V) + 2 * (boolNat b1 : V)) +
                              4 * (3 * ((x / 2) / 2)) := by
                            conv_lhs => rw [hx_decomp]
                            rw [mul_add]; simp only [mul_left_comm]
                        _ = ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * 3 +
                              4 * (((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * (p2 - 1) + 3 * p2 * y2) := by
                            rw [← hc_eq, hy2_eq, mul_comm 3]
                        _ = ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * (3 + 4 * (p2 - 1)) +
                              3 * (4 * p2) * y2 := by
                            rw [mul_add, mul_add]
                            simp only [mul_assoc, mul_left_comm, mul_comm, add_assoc]
                        _ = ((boolNat b0 + 2 * boolNat b1 : ℕ) : V) * (4 * p2 - 1) +
                              3 * (4 * p2) * y2 := by
                            rw [mul_pred_four_mul hp2.pos]
                    exact mk_star2 (pow4_mul_four.mpr hp2) hx_eq hy2
                  | star1 _ => simp at h1
                  | star2 _ _ => simp at h1
                  | block2 _ _ _ => simp at h1
              | star1 _ => simp at h1
              | block2 _ _ _ => simp at h1
        | block2 s1 s2 s3 =>
          exact inBlock2_sound s1 s2 s3 spec h

lemma subsumes_sound (gen spec : TapePat) (h : subsumes gen spec = true) :
    ∀ x : V, MatchesPat spec x → MatchesPat gen x :=
  subsumesFuel_sound (gen.length + spec.length + 1) gen spec h

/-! ### Top-level soundness of `checkCTL` in `V ⊧* 𝗜𝚺₀` -/

/-- Disjunctive membership in a concrete CTL invariant list. -/
def InCTLInv (inv : List CTLEntry) (c : V) : Prop :=
  match inv with
  | [] => False
  | e :: rest =>
    (π³₁ c = (e.s : V) ∧ MatchesPat e.L (π³₂ c) ∧ MatchesPat e.R (π³₃ c)) ∨ InCTLInv rest c

lemma inCTLInv_definable (inv : List CTLEntry) : 𝚺ᴬ₀-Predicate (InCTLInv inv : V → Prop) := by
  induction inv with
  | nil =>
    change 𝚺ᴬ₀-Predicate (fun _ : V ↦ False)
    definability
  | cons e rest ih =>
    have : 𝚺ᴬ₀-Predicate (InCTLInv rest : V → Prop) := ih
    have : 𝚺ᴬ₀-Predicate (MatchesPat e.L : V → Prop) := matchesPat_definable e.L
    have : 𝚺ᴬ₀-Predicate (MatchesPat e.R : V → Prop) := matchesPat_definable e.R
    change 𝚺ᴬ₀-Predicate (fun c : V ↦
      (π³₁ c = (e.s : V) ∧ MatchesPat e.L (π³₂ c) ∧ MatchesPat e.R (π³₃ c)) ∨ InCTLInv rest c)
    definability

private lemma inCTLInv_iff (inv : List CTLEntry) (c : V) :
    InCTLInv inv c ↔ ∃ e ∈ inv, π³₁ c = (e.s : V) ∧ MatchesPat e.L (π³₂ c) ∧ MatchesPat e.R (π³₃ c) := by
  induction inv with
  | nil => simp [InCTLInv]
  | cons e rest ih =>
    simp only [InCTLInv, ih, List.mem_cons, exists_eq_or_imp]

/-- Soundness of `checkCTL`: if `checkCTL ptm inv = true`, then no matching `FullTM` can halt. -/
theorem ctl_sound {n : ℕ} {M : FullTM n 2} {t : V} {cfg : V → V} {ptm : PartialTM n 2}
    (hmatch : MatchesM M ptm) (hrun : TraceRunM M t cfg)
    {inv : List CTLEntry} (hcheck : checkCTL ptm inv = true) : False := by
  unfold checkCTL at hcheck
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hcheck
  rcases hcheck with ⟨⟨e0, he0_mem, he0_ok⟩, hstep_ok⟩
  have : 𝚺ᴬ₀-Function₁[V] cfg := hrun.def_cfg
  have : Bounded₁ cfg := hrun.bdd_cfg
  have : 𝚺ᴬ₀-Predicate (InCTLInv inv : V → Prop) := inCTLInv_definable inv
  have hinv : ∀ i : V, i ≤ t → InCTLInv inv (cfg i) := by
    intro i
    induction i using ISigma0.succ_induction with
    | hP => definability
    | zero =>
      intro _
      rw [hrun.init, inCTLInv_iff]
      simp only [beq_iff_eq] at he0_ok
      refine ⟨e0, he0_mem, by simp [he0_ok.1.1],
        by simp only [pi₂_pair, pi₁_pair]; exact subsumes_sound e0.L [] he0_ok.1.2 0 rfl,
        by simp only [pi₂_pair]; exact subsumes_sound e0.R [] he0_ok.2 0 rfl⟩
    | succ i ih =>
      intro hi1
      have hi_lt : i < t := lt_of_lt_of_le (by simp) hi1
      have hcur := (inCTLInv_iff inv (cfg i)).mp (ih (le_of_lt hi_lt))
      rcases hcur with ⟨e, he_mem, hes, heL, heR⟩
      have he_all := hstep_ok e he_mem
      by_cases hs_lt : e.s < n
      swap; · simp [hs_lt] at he_all
      simp only [hs_lt, ↓reduceDIte, List.all_eq_true] at he_all
      rcases hrun.steps i hi_lt with ⟨s, L, _, R, _, hc, r, rhi, _, hR, L', _, R', _, hc', htape⟩
      have hs_eq : s = ⟨e.s, hs_lt⟩ := by
        rw [hc, pi₁_pair] at hes
        exact Fin.ext (by exact_mod_cast hes)
      subst hs_eq
      rw [hc, pi₂_pair, pi₁_pair] at heL
      rw [hc, pi₂_pair, pi₂_pair] at heR
      obtain ⟨⟨rB, Rrem⟩, hr_mem, hRmod, hRdiv⟩ := popBit_sound e.R R heR
      let rFin : Fin 2 := ⟨boolNat rB, by cases rB <;> simp [boolNat]⟩
      have hr_val : r = rFin := by
        have hrm : R % 2 = (r.val : V) := rem_eq_of_eq (nat_lt r.isLt) hR
        rw [hrm] at hRmod
        exact Fin.ext (by exact_mod_cast hRmod)
      subst hr_val
      have hr_check := he_all (rB, Rrem) hr_mem
      cases htr : ptm ⟨e.s, hs_lt⟩ rFin with
      | none => simp [rFin, htr] at hr_check
      | some tr =>
        simp only [rFin, htr, Bool.and_eq_true, decide_eq_true_eq] at hr_check
        have hM : M ⟨e.s, hs_lt⟩ rFin = tr := hmatch _ _ tr htr
        have hRdiv_eq : R / 2 = rhi := div_eq_of_eq (nat_lt rFin.isLt) hR
        rw [hRdiv_eq] at hRdiv
        have hout_eq : (boolNat (tr.out.val == 1) : V) = (tr.out.val : V) := by
          rcases show tr.out.val = 0 ∨ tr.out.val = 1 by omega with h0 | h1
          · simp [h0, boolNat]
          · simp [h1, boolNat]
        rw [inCTLInv_iff]
        rcases tapeStep_eq htape with ⟨hdir0, hL'eq, hR'eq⟩ | ⟨hdir1, hL'eq, hR'eq⟩
        · simp only [Nat.cast_ofNat] at hL'eq hR'eq
          have hd0 : tr.dir.val = 0 := by rw [hM] at hdir0; exact_mod_cast hdir0
          simp only [hd0, show ((0 : ℕ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
            List.all_eq_true, List.any_eq_true] at hr_check
          obtain ⟨⟨lB, Lrem⟩, hl_mem, hLmod, hLdiv⟩ := popBit_sound e.L L heL
          obtain ⟨e', he'_mem, he'_ok⟩ := hr_check.2 (lB, Lrem) hl_mem
          simp only [Bool.and_eq_true, beq_iff_eq] at he'_ok
          refine ⟨e', he'_mem, by rw [hc', pi₁_pair, hM, he'_ok.1.1], ?_, ?_⟩
          · rw [hc', pi₂_pair, pi₁_pair, hL'eq]
            exact subsumes_sound e'.L Lrem he'_ok.1.2 (L / 2) hLdiv
          · rw [hc', pi₂_pair, pi₂_pair]
            apply subsumes_sound e'.R (.bit lB :: .bit (tr.out.val == 1) :: Rrem) he'_ok.2 R'
            have hR'simp : R' = (boolNat lB : V) + 2 * ((boolNat (tr.out.val == 1) : V) + 2 * rhi) := by
              change L % 2 = (boolNat lB : V) at hLmod
              have hMout : ((M ⟨e.s, hs_lt⟩ rFin).out.val : V) = (boolNat (tr.out.val == 1) : V) := by
                rw [hM]; exact hout_eq.symm
              rw [hR'eq, hLmod, hRdiv_eq, hMout, mul_add]
              have h4 : ((2 * 2 : ℕ) : V) = 2 * 2 := by norm_num
              rw [h4, mul_assoc, add_assoc]
            rw [hR'simp]
            exact ⟨mod2_mul2_add, by rw [div2_mul2_add]; exact ⟨mod2_mul2_add, by rw [div2_mul2_add]; exact hRdiv⟩⟩
        · simp only [Nat.cast_ofNat] at hL'eq hR'eq
          have hd1 : tr.dir.val = 1 := by rw [hM] at hdir1; exact_mod_cast hdir1
          simp only [hd1, beq_self_eq_true, ↓reduceIte, List.any_eq_true] at hr_check
          obtain ⟨e', he'_mem, he'_ok⟩ := hr_check.2
          simp only [Bool.and_eq_true, beq_iff_eq] at he'_ok
          refine ⟨e', he'_mem, by rw [hc', pi₁_pair, hM, he'_ok.1.1], ?_, ?_⟩
          · rw [hc', pi₂_pair, pi₁_pair]
            apply subsumes_sound e'.L (.bit (tr.out.val == 1) :: e.L) he'_ok.1.2 L'
            have hL'simp : L' = (boolNat (tr.out.val == 1) : V) + 2 * L := by
              rw [hL'eq, hM, ← hout_eq, add_comm]
            rw [hL'simp]
            exact ⟨mod2_mul2_add, by rw [div2_mul2_add]; exact heL⟩
          · rw [hc', pi₂_pair, pi₂_pair, hR'eq, hRdiv_eq]
            exact subsumes_sound e'.R Rrem he'_ok.2 rhi hRdiv
  -- At i = t, cfg t is halted (state n), contradicting e.s < n!
  have ht := (inCTLInv_iff inv (cfg t)).mp (hinv t (le_refl t))
  rcases ht with ⟨e, he_mem, hes, _, _⟩
  have he_all := hstep_ok e he_mem
  by_cases hs_lt : e.s < n
  swap; · simp [hs_lt] at he_all
  rcases hrun.halted with ⟨L, _, R, _, hc⟩
  rw [hc, pi₁_pair] at hes
  have hne : (n : V) ≠ (e.s : V) := nat_cast_ne (by omega)
  exact hne hes

end Model

end BeaverFoundations

