import BeaverFoundations.Deciders.NGramCPS

/-!
# Base-3 Closed Tape Language (`CTL3`) Decider in `𝗜𝚺₀`

This file implements a computable certificate verifier `checkCTL3` for ternary (`m = 3`)
Turing machines using Closed Tape Languages built from:
- `dig d`: exact base-3 digit `d ∈ {0, 1, 2}`,
- `star1 d`: `d*` (via `PowM 3`),
- `star2 d0 d1`: `(d0 d1)*` (via `Pow9`),

and proves `ctl3_sound` in any model `V ⊧* 𝗜𝚺₀`.
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Computable base-3 CTL patterns and verifier -/

/-- Atomic building block of a ternary Closed Tape Language pattern (LSB-first). -/
inductive TapeAtom3 where
  | dig (d : Fin 3)
  | star1 (d : Fin 3)
  | star2 (d0 d1 : Fin 3)
  deriving DecidableEq, Repr

/-- A ternary tape pattern is a list of `TapeAtom3`s (implicitly followed by `0*`). -/
abbrev TapePat3 := List TapeAtom3

/-- One entry `(state, L-pattern, R-pattern)` in a ternary CTL invariant. -/
structure CTLEntry3 where
  s : ℕ
  L : TapePat3
  R : TapePat3
  deriving DecidableEq, Repr

/-- Pop the least-significant base-3 digit from a `TapePat3`. -/
def popDig3 : TapePat3 → List (Fin 3 × TapePat3)
  | [] => [(⟨0, by omega⟩, [])]
  | .dig d :: rest => [(d, rest)]
  | .star1 d :: rest => popDig3 rest ++ [(d, .star1 d :: rest)]
  | .star2 d0 d1 :: rest => popDig3 rest ++ [(d0, .dig d1 :: .star2 d0 d1 :: rest)]

/-- Structurally recursive fuel-bounded subsumption check for `TapePat3`. -/
def subsumes3Fuel : ℕ → TapePat3 → TapePat3 → Bool
  | 0, _, _ => false
  | fuel + 1, gen, spec =>
    if gen == spec then true
    else match gen with
    | [] =>
      match spec with
      | [] => true
      | .dig d :: srest => (d.val == 0) && subsumes3Fuel fuel [] srest
      | .star1 d :: srest => (d.val == 0) && subsumes3Fuel fuel [] srest
      | .star2 d0 d1 :: srest => (d0.val == 0) && (d1.val == 0) && subsumes3Fuel fuel [] srest
    | .dig d :: grest =>
      match spec with
      | .dig d' :: srest => (d == d') && subsumes3Fuel fuel grest srest
      | [] => (d.val == 0) && subsumes3Fuel fuel grest []
      | _ => false
    | .star1 d :: grest =>
      subsumes3Fuel fuel grest spec ||
      match spec with
      | .star1 d' :: srest => (d == d') && subsumes3Fuel fuel (.star1 d :: grest) srest
      | .dig d' :: srest => (d == d') && subsumes3Fuel fuel (.star1 d :: grest) srest
      | _ => false
    | .star2 d0 d1 :: grest =>
      subsumes3Fuel fuel grest spec ||
      match spec with
      | .star2 c0 c1 :: srest =>
        (d0 == c0) && (d1 == c1) && subsumes3Fuel fuel (.star2 d0 d1 :: grest) srest
      | .dig c0 :: .dig c1 :: srest =>
        (d0 == c0) && (d1 == c1) && subsumes3Fuel fuel (.star2 d0 d1 :: grest) srest
      | .dig c0 :: [] =>
        (d0 == c0) && (d1.val == 0) && subsumes3Fuel fuel (.star2 d0 d1 :: grest) []
      | _ => false

/-- Sound sufficient check that `L(spec) ⊆ L(gen)`. -/
def subsumes3 (gen spec : TapePat3) : Bool :=
  subsumes3Fuel (gen.length + spec.length + 1) gen spec

/-- Verify that `inv` is a closed, non-halting ternary CTL invariant for `ptm`. -/
def checkCTL3 {n : ℕ} (ptm : PartialTM n 3) (inv : List CTLEntry3) : Bool :=
  (inv.any fun e ↦ e.s == 0 && subsumes3 e.L [] && subsumes3 e.R []) &&
  (inv.all fun e ↦
    if hs : e.s < n then
      (popDig3 e.R).all fun (r, Rrem) ↦
        match ptm ⟨e.s, hs⟩ r with
        | none => false
        | some tr =>
          decide (tr.nxt.val < n) &&
          if tr.dir.val == 1 then
            inv.any fun e' ↦
              e'.s == tr.nxt.val && subsumes3 e'.L (.dig tr.out :: e.L) && subsumes3 e'.R Rrem
          else
            (popDig3 e.L).all fun (l, Lrem) ↦
              inv.any fun e' ↦
                e'.s == tr.nxt.val && subsumes3 e'.L Lrem &&
                subsumes3 e'.R (.dig l :: .dig tr.out :: Rrem)
    else false)

/-! ### `PowM.mul`, `Pow9`, and `MatchesPat3` semantics in `V ⊧* 𝗜𝚺₀` -/

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

lemma PowM.mul {m : ℕ} (hm : m = 2 ∨ m = 3) {a b : V} (ha : PowM m a) (hb : PowM m b) :
    PowM m (a * b) := by
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm0 : (0 : V) < (m : V) := nat_lt hm_pos
  have hm1 : (1 : V) < (m : V) := by
    simpa using nat_lt (V := V) (a := 1) (b := m) (by rcases hm with rfl | rfl <;> omega)
  refine ⟨mul_pos ha.pos hb.pos, fun r _ h1 hdvd ↦ ?_⟩
  have hmain : ∀ x : V, PowM m x → r ∣ x * b → (m : V) ∣ r := by
    intro x
    induction x using ISigma0.order_induction with
    | hP => definability
    | ind x ih =>
      intro hx hrx
      rcases hx.elim hm with rfl | ⟨q, _, rfl, hq⟩
      · rw [one_mul] at hrx
        have hr_le : r ≤ b := by
          rcases hrx with ⟨k, hk⟩
          have hk0 : 0 < k := by
            rcases zero_or_succ k with rfl | ⟨j, rfl⟩
            · simp at hk; exact absurd hk (ne_of_gt hb.pos)
            · simp
          have hk1 : 1 ≤ k := by simpa using succ_le_iff_lt.mpr hk0
          rw [hk]
          calc r = r * 1 := (mul_one r).symm
            _ ≤ r * k := mul_le_mul_of_nonneg_left hk1 zero_le
        exact hb.2 r hr_le h1 hrx
      · by_cases hmr : (m : V) ∣ r
        · exact hmr
        · rcases hrx with ⟨k, hk⟩
          have hm_rk : (m : V) ∣ r * k := ⟨q * b, by rw [← hk, mul_assoc]⟩
          have hmk : (m : V) ∣ k := (prime_dvd_mul hm hm_rk).resolve_left hmr
          rcases hmk with ⟨k', rfl⟩
          have hqb : q * b = r * k' := by
            have h1' : (m : V) * (q * b) = (m : V) * (r * k') := by
              rw [← mul_assoc, hk]; simp only [mul_left_comm]
            exact mul_left_cancel₀ (ne_of_gt hm0) h1'
          have hq_lt : q < (m : V) * q := by
            calc q = 1 * q := (one_mul q).symm
              _ < (m : V) * q := mul_lt_mul_of_pos_right hm1 hq.pos
          exact ih q hq_lt hq ⟨k', hqb⟩
  exact hmain a ha hdvd

/-- `a` is a power of 9 (`a = 9^k`), `𝚺ᴬ₀`-definable in `𝗜𝚺₀`. -/
def Pow9 (a : V) : Prop := PowM 3 a ∧ ∃ q ≤ a, a = q * q

instance pow9_definable : 𝚺ᴬ₀-Predicate (Pow9 : V → Prop) := by
  unfold Pow9
  definability

lemma pow9_one : Pow9 (1 : V) := ⟨powM_one 3, 1, le_refl _, by simp⟩

lemma Pow9.pos {a : V} (h : Pow9 a) : 0 < a := h.1.pos

lemma Pow9.mul {a b : V} (ha : Pow9 a) (hb : Pow9 b) : Pow9 (a * b) := by
  rcases ha with ⟨pa, qa, _, rfl⟩
  rcases hb with ⟨pb, qb, _, rfl⟩
  refine ⟨pa.mul (Or.inr rfl) pb, qa * qb, ?_, ?_⟩
  · have hq0 : 0 < qa * qb := by
      have hqa : 0 < qa := by
        rcases zero_or_succ qa with rfl | ⟨j, rfl⟩
        · simp at pa; exact absurd pa.pos (Arithmetic.lt_irrefl 0)
        · simp
      have hqb : 0 < qb := by
        rcases zero_or_succ qb with rfl | ⟨j, rfl⟩
        · simp at pb; exact absurd pb.pos (Arithmetic.lt_irrefl 0)
        · simp
      exact mul_pos hqa hqb
    have hq1 : 1 ≤ qa * qb := by simpa using succ_le_iff_lt.mpr hq0
    calc qa * qb = (qa * qb) * 1 := (mul_one _).symm
      _ ≤ (qa * qb) * (qa * qb) := mul_le_mul_of_nonneg_left hq1 zero_le
      _ = qa * qa * (qb * qb) := by simp only [mul_assoc, mul_left_comm]
  · simp only [mul_assoc, mul_left_comm]

lemma pow9_nine : Pow9 (9 : V) := by
  have h3 : PowM 3 (3 : V) := powM_m (Or.inr rfl)
  have h9 : (9 : V) = (3 : V) * (3 : V) := by norm_num
  refine ⟨by rw [h9]; exact h3.mul (Or.inr rfl) h3, 3, nat_le (V := V) (a := 3) (b := 9) (by omega), h9⟩

lemma Pow9.mul_nine {a : V} (h : Pow9 a) : Pow9 (9 * a) := pow9_nine.mul h

lemma Pow9.elim {a : V} (ha : Pow9 a) : a = 1 ∨ ∃ b ≤ a, a = 9 * b ∧ Pow9 b := by
  rcases ha with ⟨pa, q, hq_le, rfl⟩
  have hq_pos : 0 < q := by
    rcases zero_or_succ q with rfl | ⟨j, rfl⟩
    · simp at pa; exact absurd pa.pos (Arithmetic.lt_irrefl 0)
    · simp
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · have : q = 0 := lt_one_iff_eq_zero.mp hlt
    exact absurd (this ▸ hq_pos) (Arithmetic.lt_irrefl 0)
  · left; simp
  · right
    have h3q : (3 : V) ∣ q := pa.2 q hq_le hgt ⟨q, rfl⟩
    rcases h3q with ⟨r, rfl⟩
    have hr_pos : 0 < r := by
      rcases zero_or_succ r with rfl | ⟨j, rfl⟩
      · simp at hq_pos
      · simp
    have h9 : (3 : V) * r * ((3 : V) * r) = 9 * (r * r) := by
      have h33 : (3 : V) * 3 = 9 := by norm_num
      calc (3 : V) * r * ((3 : V) * r) = (3 * 3) * (r * r) := by
            simp only [mul_assoc, mul_left_comm]
        _ = 9 * (r * r) := by rw [h33]
    have hrr_le : r * r ≤ 3 * r * (3 * r) := by
      rw [h9]
      calc r * r = 1 * (r * r) := (one_mul _).symm
        _ ≤ 9 * (r * r) := mul_le_mul_of_nonneg_right (by simp) zero_le
    have hrr_pow3 : PowM 3 (r * r) := by
      refine ⟨mul_pos hr_pos hr_pos, fun d hd h1 ⟨k, hk⟩ ↦ ?_⟩
      exact pa.2 d (le_trans hd hrr_le) h1 ⟨9 * k, by rw [h9, hk]; simp only [mul_left_comm]⟩
    have hr_le : r ≤ r * r := by
      have hr1 : 1 ≤ r := by simpa using succ_le_iff_lt.mpr hr_pos
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * r := mul_le_mul_of_nonneg_left hr1 zero_le
    exact ⟨r * r, hrr_le, h9, hrr_pow3, r, hr_le, rfl⟩

/-! ### Base-3 arithmetic helpers -/

lemma mod3_mul3_add {d : Fin 3} {x : V} : ((d.val : V) + 3 * x) % 3 = (d.val : V) :=
  rem_eq_of_eq (q := x) (nat_lt d.isLt) (by rw [add_comm])

lemma div3_mul3_add {d : Fin 3} {x : V} : ((d.val : V) + 3 * x) / 3 = x :=
  div_eq_of_eq (nat_lt d.isLt) (by rw [add_comm])

lemma eq_of_two_mul_add_eq_three_mul {d : Fin 3} {x k : V}
    (h : 2 * x + (d.val : V) = 3 * k) :
    x % 3 = (d.val : V) ∧ 2 * (x / 3) + (d.val : V) = k := by
  have h3 : (0 : V) < 3 := nat_lt (V := V) (a := 0) (b := 3) (by omega)
  obtain ⟨r, hr⟩ := lt_nat_exists (mod_lt x h3)
  have hx : x = 3 * (x / 3) + (r.val : V) := by rw [← hr]; exact (div_add_mod x 3).symm
  have hmod : (2 * x + (d.val : V)) % 3 = 0 := by
    rw [h]; exact rem_eq_of_eq (q := k) h3 (by simp)
  have hmod2 : (2 * x + (d.val : V)) % 3 = (((2 * r.val + d.val) % 3 : ℕ) : V) := by
    have hnat : 2 * r.val + d.val = 3 * ((2 * r.val + d.val) / 3) + (2 * r.val + d.val) % 3 :=
      (Nat.div_add_mod _ 3).symm
    have hcast : ((2 * r.val + d.val : ℕ) : V) =
        3 * (((2 * r.val + d.val) / 3 : ℕ) : V) + (((2 * r.val + d.val) % 3 : ℕ) : V) := by
      exact_mod_cast hnat
    have h1 : 2 * x + (d.val : V) = 3 * (2 * (x / 3)) + ((2 * r.val + d.val : ℕ) : V) := by
      conv_lhs => rw [hx]
      have hcast2 : ((2 * r.val + d.val : ℕ) : V) = 2 * (r.val : V) + (d.val : V) := by
        push_cast; rfl
      rw [hcast2, mul_add]
      simp only [mul_left_comm, add_assoc]
    apply rem_eq_of_eq (q := 2 * (x / 3) + (((2 * r.val + d.val) / 3 : ℕ) : V))
      (by simpa using nat_lt (V := V) (Nat.mod_lt (2 * r.val + d.val) (by omega)))
    rw [h1, hcast, mul_add, add_assoc]
  rw [hmod] at hmod2
  have h0 : (2 * r.val + d.val) % 3 = 0 := by exact_mod_cast hmod2.symm
  have hrd : r.val = d.val := by
    have h1 : r.val < 3 := r.isLt
    have h2 : d.val < 3 := d.isLt
    omega
  refine ⟨by simpa [hrd] using hr, ?_⟩
  have h3eq : (3 : V) * (2 * (x / 3) + (d.val : V)) = 3 * k := by
    rw [← h]
    conv_rhs => rw [hx]
    rw [hrd]
    have h21 : (2 : V) * (d.val : V) + (d.val : V) = 3 * (d.val : V) := by
      have h21n : 2 * d.val + d.val = 3 * d.val := by omega
      exact_mod_cast h21n
    rw [mul_add, mul_add, add_assoc, h21]
    simp only [mul_left_comm]
  exact mul_left_cancel₀ (ne_of_gt h3) h3eq

lemma eq_of_eight_mul_add_eq_nine_mul {d0 d1 : Fin 3} {x k : V}
    (h : 8 * x + ((d0.val + 3 * d1.val : ℕ) : V) = 9 * k) :
    x % 3 = (d0.val : V) ∧ (x / 3) % 3 = (d1.val : V) ∧
    8 * ((x / 3) / 3) + ((d0.val + 3 * d1.val : ℕ) : V) = k := by
  have h9 : (0 : V) < 9 := nat_lt (V := V) (a := 0) (b := 9) (by omega)
  obtain ⟨r, hr⟩ := lt_nat_exists (mod_lt x h9)
  have hx : x = 9 * (x / 9) + (r.val : V) := by rw [← hr]; exact (div_add_mod x 9).symm
  set v := d0.val + 3 * d1.val
  have hv_lt : v < 9 := by have := d0.isLt; have := d1.isLt; omega
  have hmod : (8 * x + (v : V)) % 9 = 0 := by
    rw [h]; exact rem_eq_of_eq (q := k) h9 (by simp)
  have hmod2 : (8 * x + (v : V)) % 9 = (((8 * r.val + v) % 9 : ℕ) : V) := by
    have hnat : 8 * r.val + v = 9 * ((8 * r.val + v) / 9) + (8 * r.val + v) % 9 :=
      (Nat.div_add_mod _ 9).symm
    have hcast : ((8 * r.val + v : ℕ) : V) =
        9 * (((8 * r.val + v) / 9 : ℕ) : V) + (((8 * r.val + v) % 9 : ℕ) : V) := by
      exact_mod_cast hnat
    have h1 : 8 * x + (v : V) = 9 * (8 * (x / 9)) + ((8 * r.val + v : ℕ) : V) := by
      conv_lhs => rw [hx]
      have hcast2 : ((8 * r.val + v : ℕ) : V) = 8 * (r.val : V) + (v : V) := by
        push_cast; rfl
      rw [hcast2, mul_add]
      simp only [mul_left_comm, add_assoc]
    apply rem_eq_of_eq (q := 8 * (x / 9) + (((8 * r.val + v) / 9 : ℕ) : V))
      (by simpa using nat_lt (V := V) (Nat.mod_lt (8 * r.val + v) (by omega)))
    rw [h1, hcast, mul_add, add_assoc]
  rw [hmod] at hmod2
  have h0 : (8 * r.val + v) % 9 = 0 := by exact_mod_cast hmod2.symm
  have hrv : r.val = v := by
    have h1 : r.val < 9 := r.isLt
    omega
  have hx9 : x = 9 * (x / 9) + ((d0.val + 3 * d1.val : ℕ) : V) := by
    simpa [hrv, v] using hx
  have h33 : (9 : V) = 3 * 3 := by norm_num
  have hx_mod3 : x % 3 = (d0.val : V) := by
    apply rem_eq_of_eq (q := 3 * (x / 9) + (d1.val : V)) (nat_lt d0.isLt)
    conv_lhs => rw [hx9]
    rw [h33]
    push_cast
    simp only [mul_add, mul_assoc, add_assoc, add_comm]
  have hx_div3 : x / 3 = 3 * (x / 9) + (d1.val : V) := by
    apply div_eq_of_eq (nat_lt d0.isLt)
    conv_lhs => rw [hx9]
    rw [h33]
    push_cast
    simp only [mul_add, mul_assoc, add_assoc, add_comm]
  have hx_div3_mod3 : (x / 3) % 3 = (d1.val : V) := by
    rw [hx_div3]
    exact rem_eq_of_eq (q := x / 9) (nat_lt d1.isLt) rfl
  have hx_div3_div3 : (x / 3) / 3 = x / 9 := by
    rw [hx_div3]
    exact div_eq_of_eq (nat_lt d1.isLt) rfl
  refine ⟨hx_mod3, hx_div3_mod3, ?_⟩
  rw [hx_div3_div3]
  have h9eq : (9 : V) * (8 * (x / 9) + (v : V)) = 9 * k := by
    rw [← h]
    conv_rhs => rw [hx9]
    have h81 : (8 : V) * (v : V) + (v : V) = 9 * (v : V) := by
      have h81n : 8 * v + v = 9 * v := by omega
      exact_mod_cast h81n
    rw [mul_add, mul_add, add_assoc, h81]
    simp only [mul_left_comm]
  exact mul_left_cancel₀ (ne_of_gt h9) h9eq

/-! ### `MatchesPat3` semantics in `V ⊧* 𝗜𝚺₀` -/

/-- Semantics of a base-3 `TapePat3` on a half-tape `x : V`, `𝚺ᴬ₀`-definable in `𝗜𝚺₀`. -/
def MatchesPat3 : TapePat3 → V → Prop
  | [], x => x = 0
  | .dig d :: rest, x => x % 3 = (d.val : V) ∧ MatchesPat3 rest (x / 3)
  | .star1 d :: rest, x =>
    ∃ p ≤ 2 * x + 2, ∃ y ≤ x, PowM 3 p ∧
      2 * x + (d.val : V) = (d.val : V) * p + 2 * p * y ∧ MatchesPat3 rest y
  | .star2 d0 d1 :: rest, x =>
    ∃ p ≤ 8 * x + 8, ∃ y ≤ x, Pow9 p ∧
      8 * x + ((d0.val + 3 * d1.val : ℕ) : V) =
        ((d0.val + 3 * d1.val : ℕ) : V) * p + 8 * p * y ∧ MatchesPat3 rest y

instance matchesPat3_definable : ∀ (pat : TapePat3), 𝚺ᴬ₀-Predicate (MatchesPat3 pat : V → Prop)
  | [] => by
    show 𝚺ᴬ₀-Predicate (fun x : V ↦ x = 0)
    definability
  | .dig d :: rest => by
    have := matchesPat3_definable rest
    show 𝚺ᴬ₀-Predicate (fun x : V ↦ x % 3 = (d.val : V) ∧ MatchesPat3 rest (x / 3))
    definability
  | .star1 d :: rest => by
    have := matchesPat3_definable rest
    show 𝚺ᴬ₀-Predicate (fun x : V ↦
      ∃ p ≤ 2 * x + 2, ∃ y ≤ x, PowM 3 p ∧
        2 * x + (d.val : V) = (d.val : V) * p + 2 * p * y ∧ MatchesPat3 rest y)
    definability
  | .star2 d0 d1 :: rest => by
    have := matchesPat3_definable rest
    show 𝚺ᴬ₀-Predicate (fun x : V ↦
      ∃ p ≤ 8 * x + 8, ∃ y ≤ x, Pow9 p ∧
        8 * x + ((d0.val + 3 * d1.val : ℕ) : V) =
          ((d0.val + 3 * d1.val : ℕ) : V) * p + 8 * p * y ∧ MatchesPat3 rest y)
    definability

/-! ### Helper constructors for `star1` and `star2` -/

lemma star1_bound {d : Fin 3} {x p y : V}
    (heq : 2 * x + (d.val : V) = (d.val : V) * p + 2 * p * y) :
    p ≤ 2 * x + 2 ∨ (x = 0 ∧ y = 0 ∧ d.val = 0) := by
  by_cases hd0 : d.val = 0
  · by_cases hy0 : y = 0
    · right
      rw [hd0, hy0] at heq
      simp only [Nat.cast_zero, add_zero, zero_mul, mul_zero] at heq
      have hx0 : x = 0 := by
        have h2 : (2 : V) ≠ 0 := by simp
        exact (mul_eq_zero.mp heq).resolve_left h2
      exact ⟨hx0, hy0, hd0⟩
    · left
      have hy_pos : 0 < y := pos_iff_ne_zero.mpr hy0
      have hy1 : 1 ≤ y := by simpa using succ_le_iff_lt.mpr hy_pos
      rw [hd0] at heq
      simp only [Nat.cast_zero, add_zero, zero_mul, zero_add] at heq
      have h2x : p ≤ 2 * x := by
        rw [heq]
        calc p = 1 * p * 1 := by simp
          _ ≤ 2 * p * y := by
            apply mul_le_mul_of_nonneg_right _ zero_le |>.trans (mul_le_mul_of_nonneg_left hy1 zero_le)
            exact mul_le_mul_of_nonneg_right (by simp) zero_le
      exact le_trans h2x le_self_add
  · left
    have hd1 : (1 : V) ≤ (d.val : V) := by
      simpa using nat_le (V := V) (a := 1) (b := d.val) (by omega)
    have hd2 : (d.val : V) ≤ 2 := nat_le (V := V) (a := d.val) (b := 2) (by have := d.isLt; omega)
    calc p = 1 * p := (one_mul p).symm
      _ ≤ (d.val : V) * p := mul_le_mul_of_nonneg_right hd1 zero_le
      _ ≤ (d.val : V) * p + 2 * p * y := le_self_add
      _ = 2 * x + (d.val : V) := heq.symm
      _ ≤ 2 * x + 2 := add_le_add (le_refl _) hd2

lemma star1_y_le {d : Fin 3} {x p y : V} (hp : PowM 3 p)
    (heq : 2 * x + (d.val : V) = (d.val : V) * p + 2 * p * y) : y ≤ x := by
  have hp1 : 1 ≤ p := by simpa using succ_le_iff_lt.mpr hp.pos
  have h2y_le : 2 * y ≤ 2 * x := by
    have hd_le : (d.val : V) ≤ (d.val : V) * p := by
      calc (d.val : V) = (d.val : V) * 1 := (mul_one _).symm
        _ ≤ (d.val : V) * p := mul_le_mul_of_nonneg_left hp1 zero_le
    have h1 : 2 * y + (d.val : V) ≤ 2 * x + (d.val : V) := by
      rw [heq]
      calc 2 * y + (d.val : V) = (d.val : V) + 2 * 1 * y := by simp [add_comm]
        _ ≤ (d.val : V) * p + 2 * p * y :=
          add_le_add hd_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 zero_le) zero_le)
    exact le_of_add_le_add_right h1
  by_contra hlt
  have hxy : x < y := not_le.mp hlt
  have : 2 * x < 2 * y := mul_lt_mul_of_pos_left hxy (by simp)
  exact not_lt.mpr h2y_le this

lemma matches_star1_intro {d : Fin 3} {rest : TapePat3} {x p y : V}
    (hp : PowM 3 p) (heq : 2 * x + (d.val : V) = (d.val : V) * p + 2 * p * y)
    (hy : MatchesPat3 rest y) : MatchesPat3 (.star1 d :: rest) x := by
  rcases star1_bound heq with hp_le | ⟨rfl, rfl, hd0⟩
  · exact ⟨p, hp_le, y, star1_y_le hp heq, hp, heq, hy⟩
  · exact ⟨1, by simp, 0, le_refl _, powM_one 3, by simp [hd0], hy⟩

lemma star2_bound {d0 d1 : Fin 3} {x p y : V}
    (heq : 8 * x + ((d0.val + 3 * d1.val : ℕ) : V) =
      ((d0.val + 3 * d1.val : ℕ) : V) * p + 8 * p * y) :
    p ≤ 8 * x + 8 ∨ (x = 0 ∧ y = 0 ∧ d0.val + 3 * d1.val = 0) := by
  set v := d0.val + 3 * d1.val
  have hv_le : v ≤ 8 := by have := d0.isLt; have := d1.isLt; omega
  by_cases hv0 : v = 0
  · by_cases hy0 : y = 0
    · right
      rw [hv0, hy0] at heq
      simp only [Nat.cast_zero, add_zero, zero_mul, mul_zero] at heq
      have hx0 : x = 0 := by
        have h8 : (8 : V) ≠ 0 := by simp
        exact (mul_eq_zero.mp heq).resolve_left h8
      exact ⟨hx0, hy0, hv0⟩
    · left
      have hy_pos : 0 < y := pos_iff_ne_zero.mpr hy0
      have hy1 : 1 ≤ y := by simpa using succ_le_iff_lt.mpr hy_pos
      rw [hv0] at heq
      simp only [Nat.cast_zero, add_zero, zero_mul, zero_add] at heq
      have h8x : p ≤ 8 * x := by
        rw [heq]
        calc p = 1 * p * 1 := by simp
          _ ≤ 8 * p * y := by
            apply (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by simp) zero_le)
              zero_le).trans (mul_le_mul_of_nonneg_left hy1 zero_le)
      exact le_trans h8x le_self_add
  · left
    have hv1 : (1 : V) ≤ (v : V) := by
      simpa using nat_le (V := V) (a := 1) (b := v) (by omega)
    have hv8 : (v : V) ≤ 8 := nat_le (V := V) (a := v) (b := 8) hv_le
    calc p = 1 * p := (one_mul p).symm
      _ ≤ (v : V) * p := mul_le_mul_of_nonneg_right hv1 zero_le
      _ ≤ (v : V) * p + 8 * p * y := le_self_add
      _ = 8 * x + (v : V) := heq.symm
      _ ≤ 8 * x + 8 := add_le_add (le_refl _) hv8

lemma star2_y_le {d0 d1 : Fin 3} {x p y : V} (hp : Pow9 p)
    (heq : 8 * x + ((d0.val + 3 * d1.val : ℕ) : V) =
      ((d0.val + 3 * d1.val : ℕ) : V) * p + 8 * p * y) : y ≤ x := by
  set v := d0.val + 3 * d1.val
  have hp1 : 1 ≤ p := by simpa using succ_le_iff_lt.mpr hp.pos
  have h8y_le : 8 * y ≤ 8 * x := by
    have hv_le : (v : V) ≤ (v : V) * p := by
      calc (v : V) = (v : V) * 1 := (mul_one _).symm
        _ ≤ (v : V) * p := mul_le_mul_of_nonneg_left hp1 zero_le
    have h1 : 8 * y + (v : V) ≤ 8 * x + (v : V) := by
      rw [heq]
      calc 8 * y + (v : V) = (v : V) + 8 * 1 * y := by simp [add_comm]
        _ ≤ (v : V) * p + 8 * p * y :=
          add_le_add hv_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 zero_le) zero_le)
    exact le_of_add_le_add_right h1
  by_contra hlt
  have hxy : x < y := not_le.mp hlt
  have h80 : (0 : V) < 8 := nat_lt (V := V) (a := 0) (b := 8) (by omega)
  have : 8 * x < 8 * y := mul_lt_mul_of_pos_left hxy h80
  exact not_lt.mpr h8y_le this

lemma matches_star2_intro {d0 d1 : Fin 3} {rest : TapePat3} {x p y : V}
    (hp : Pow9 p)
    (heq : 8 * x + ((d0.val + 3 * d1.val : ℕ) : V) =
      ((d0.val + 3 * d1.val : ℕ) : V) * p + 8 * p * y)
    (hy : MatchesPat3 rest y) : MatchesPat3 (.star2 d0 d1 :: rest) x := by
  rcases star2_bound heq with hp_le | ⟨rfl, rfl, hv0⟩
  · exact ⟨p, hp_le, y, star2_y_le hp heq, hp, heq, hy⟩
  · exact ⟨1, by simp, 0, le_refl _, pow9_one, by simp [hv0], hy⟩

/-! ### Soundness of `popDig3` and `subsumes3` -/

lemma popDig3_sound : ∀ (pat : TapePat3) (x : V),
    MatchesPat3 pat x →
    ∃ pair ∈ popDig3 pat, x % 3 = (pair.1.val : V) ∧ MatchesPat3 pair.2 (x / 3)
  | [], x, hx => by
    have hx0 : x = 0 := hx
    subst hx0
    have h3 : (0 : V) < 3 := nat_lt (V := V) (a := 0) (b := 3) (by omega)
    refine ⟨(⟨0, by omega⟩, []), List.mem_singleton_self _,
      rem_eq_of_eq (q := 0) h3 (by simp), div_eq_of_eq (q := 0) h3 (by simp)⟩
  | .dig d :: rest, x, ⟨hmod, hdiv⟩ =>
    ⟨(d, rest), List.mem_singleton_self _, hmod, hdiv⟩
  | .star1 d :: rest, x, ⟨p, _, y, _, hp, heq, hy⟩ => by
    rcases hp.elim (Or.inr rfl) with rfl | ⟨q, _, rfl, hq⟩
    · have hxy : x = y := by
        simp only [mul_one] at heq
        have h2 : 2 * x = 2 * y := by
          have := add_right_cancel (by simpa [add_comm] using heq : 2 * x + (d.val : V) = 2 * y + (d.val : V))
          exact this
        exact mul_left_cancel₀ (by simp) h2
      subst hxy
      obtain ⟨pair, hmem, hmod, hdiv⟩ := popDig3_sound rest x hy
      exact ⟨pair, List.mem_append_left _ hmem, hmod, hdiv⟩
    · have h3eq : 2 * x + (d.val : V) = 3 * ((d.val : V) * q + 2 * q * y) := by
        rw [heq]; simp only [Nat.cast_ofNat, mul_add, mul_assoc, mul_left_comm]
      obtain ⟨hmod, heq'⟩ := eq_of_two_mul_add_eq_three_mul h3eq
      refine ⟨(d, .star1 d :: rest), List.mem_append_right _ (List.mem_singleton_self _),
        hmod, matches_star1_intro hq heq' hy⟩
  | .star2 d0 d1 :: rest, x, ⟨p, _, y, _, hp, heq, hy⟩ => by
    rcases hp.elim with rfl | ⟨q, _, rfl, hq⟩
    · have hxy : x = y := by
        simp only [mul_one] at heq
        have h8 : 8 * x = 8 * y :=
          add_right_cancel (by simpa [add_comm] using heq :
            8 * x + ((d0.val + 3 * d1.val : ℕ) : V) = 8 * y + ((d0.val + 3 * d1.val : ℕ) : V))
        exact mul_left_cancel₀ (by simp) h8
      subst hxy
      obtain ⟨pair, hmem, hmod, hdiv⟩ := popDig3_sound rest x hy
      exact ⟨pair, List.mem_append_left _ hmem, hmod, hdiv⟩
    · have h9eq : 8 * x + ((d0.val + 3 * d1.val : ℕ) : V) =
          9 * (((d0.val + 3 * d1.val : ℕ) : V) * q + 8 * q * y) := by
        rw [heq]; simp only [mul_add, mul_assoc, mul_left_comm]
      obtain ⟨hmod, hmod2, heq'⟩ := eq_of_eight_mul_add_eq_nine_mul h9eq
      refine ⟨(d0, .dig d1 :: .star2 d0 d1 :: rest),
        List.mem_append_right _ (List.mem_singleton_self _),
        hmod, hmod2, matches_star2_intro hq heq' hy⟩

lemma subsumes3Fuel_sound : ∀ (fuel : ℕ) (gen spec : TapePat3),
    subsumes3Fuel fuel gen spec = true →
    ∀ x : V, MatchesPat3 spec x → MatchesPat3 gen x := by
  intro fuel
  induction fuel with
  | zero =>
    intro gen spec h; simp [subsumes3Fuel] at h
  | succ fuel ih =>
    intro gen spec h x hx
    unfold subsumes3Fuel at h
    by_cases heq : gen == spec
    · have hgs : gen = spec := beq_iff_eq.mp heq
      subst hgs; exact hx
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      have h3 : (0 : V) < 3 := nat_lt (V := V) (a := 0) (b := 3) (by omega)
      cases gen with
      | nil =>
        cases spec with
        | nil => exact hx
        | cons a srest =>
          cases a with
          | dig d =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨hd0, hsub⟩
            rcases hx with ⟨hmod, hrest⟩
            have hdiv0 : x / 3 = 0 := ih [] srest hsub (x / 3) hrest
            have hdm := (div_add_mod x 3).symm
            rw [hdiv0, hmod, hd0] at hdm
            simpa [MatchesPat3] using hdm
          | star1 d =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨hd0, hsub⟩
            rcases hx with ⟨p, _, y, _, _, heq_x, hrest⟩
            have hy0 : y = 0 := ih [] srest hsub y hrest
            rw [hd0, hy0] at heq_x
            simp only [Nat.cast_zero, add_zero, zero_mul, mul_zero] at heq_x
            exact (mul_eq_zero.mp heq_x).resolve_left (by simp)
          | star2 d0 d1 =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨hd0, hd1⟩, hsub⟩
            rcases hx with ⟨p, _, y, _, _, heq_x, hrest⟩
            have hy0 : y = 0 := ih [] srest hsub y hrest
            rw [hd0, hd1, hy0] at heq_x
            simp only [Nat.cast_zero, add_zero, zero_mul, mul_zero] at heq_x
            exact (mul_eq_zero.mp heq_x).resolve_left (by simp)
      | cons ga grest =>
        cases ga with
        | dig d =>
          cases spec with
          | nil =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨hd0, hsub⟩
            have hx0 : x = 0 := hx
            subst hx0
            refine ⟨?_, ?_⟩
            · rw [hd0]; exact rem_eq_of_eq (q := 0) h3 (by simp)
            · rw [div_eq_of_eq (q := 0) h3 (by simp)]
              exact ih grest [] hsub 0 rfl
          | cons sa srest =>
            cases sa with
            | dig d' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨rfl, hsub⟩
              exact ⟨hx.1, ih grest srest hsub (x / 3) hx.2⟩
            | star1 _ => simp at h
            | star2 _ _ => simp at h
        | star1 d =>
          simp only [Bool.or_eq_true] at h
          rcases h with hskip | hmatch
          · exact matches_star1_intro (powM_one 3) (by simp [add_comm]) (ih grest spec hskip x hx)
          · cases spec with
            | nil => simp at hmatch
            | cons sa srest =>
              cases sa with
              | star1 d' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
                rcases hmatch with ⟨rfl, hsub⟩
                rcases hx with ⟨p1, _, y1, _, hp1, heq1, hy1⟩
                rcases ih (.star1 d :: grest) srest hsub y1 hy1 with ⟨p2, _, y2, _, hp2, heq2, hy2⟩
                refine matches_star1_intro (hp1.mul (Or.inr rfl) hp2) ?_ hy2
                have hadd : (2 * x + (d.val : V)) + (d.val : V) * p1 =
                    ((d.val : V) * (p1 * p2) + 2 * (p1 * p2) * y2) + (d.val : V) * p1 := by
                  calc (2 * x + (d.val : V)) + (d.val : V) * p1
                      = ((d.val : V) * p1 + 2 * p1 * y1) + (d.val : V) * p1 := by rw [heq1]
                    _ = p1 * (2 * y1 + (d.val : V)) + (d.val : V) * p1 := by
                        simp only [mul_add, mul_left_comm, mul_comm, add_comm]
                    _ = p1 * ((d.val : V) * p2 + 2 * p2 * y2) + (d.val : V) * p1 := by rw [heq2]
                    _ = ((d.val : V) * (p1 * p2) + 2 * (p1 * p2) * y2) + (d.val : V) * p1 := by
                        simp only [mul_add, mul_assoc, mul_left_comm]
                exact add_right_cancel hadd
              | dig d' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
                rcases hmatch with ⟨rfl, hsub⟩
                rcases hx with ⟨hmod, hdiv⟩
                rcases ih (.star1 d :: grest) srest hsub (x / 3) hdiv with ⟨p, _, y, _, hp, heq_y, hy⟩
                refine matches_star1_intro (powM_mul_m (Or.inr rfl) hp) ?_ hy
                have hx_dm : x = 3 * (x / 3) + (d.val : V) := by
                  rw [← hmod]; exact (div_add_mod x 3).symm
                have h21 : (2 : V) * (d.val : V) + (d.val : V) = 3 * (d.val : V) := by
                  have : 2 * d.val + d.val = 3 * d.val := by omega
                  exact_mod_cast this
                calc 2 * x + (d.val : V)
                    = 2 * (3 * (x / 3) + (d.val : V)) + (d.val : V) := by rw [← hx_dm]
                  _ = 3 * (2 * (x / 3) + (d.val : V)) := by
                      rw [mul_add, add_assoc, h21, mul_add]
                      simp only [mul_left_comm]
                  _ = 3 * ((d.val : V) * p + 2 * p * y) := by rw [heq_y]
                  _ = (d.val : V) * (3 * p) + 2 * (3 * p) * y := by
                      simp only [mul_add, mul_assoc, mul_left_comm]
              | star2 _ _ => simp at hmatch
        | star2 d0 d1 =>
          simp only [Bool.or_eq_true] at h
          rcases h with hskip | hmatch
          · exact matches_star2_intro pow9_one (by simp [add_comm]) (ih grest spec hskip x hx)
          · cases spec with
            | nil => simp at hmatch
            | cons sa srest =>
              cases sa with
              | star2 c0 c1 =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
                rcases hmatch with ⟨⟨rfl, rfl⟩, hsub⟩
                rcases hx with ⟨p1, _, y1, _, hp1, heq1, hy1⟩
                rcases ih (.star2 d0 d1 :: grest) srest hsub y1 hy1 with ⟨p2, _, y2, _, hp2, heq2, hy2⟩
                refine matches_star2_intro (hp1.mul hp2) ?_ hy2
                -- No subtraction needed: add v * p1 to both sides!
                set v := d0.val + 3 * d1.val
                have hadd : (8 * x + (v : V)) + (v : V) * p1 =
                    ((v : V) * (p1 * p2) + 8 * (p1 * p2) * y2) + (v : V) * p1 := by
                  calc (8 * x + (v : V)) + (v : V) * p1
                      = ((v : V) * p1 + 8 * p1 * y1) + (v : V) * p1 := by rw [heq1]
                    _ = p1 * (8 * y1 + (v : V)) + (v : V) * p1 := by
                        simp only [mul_add, mul_left_comm, mul_comm, add_comm]
                    _ = p1 * ((v : V) * p2 + 8 * p2 * y2) + (v : V) * p1 := by rw [heq2]
                    _ = ((v : V) * (p1 * p2) + 8 * (p1 * p2) * y2) + (v : V) * p1 := by
                        simp only [mul_add, mul_assoc, mul_left_comm]
                exact add_right_cancel hadd
              | dig c0 =>
                cases srest with
                | nil =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
                  rcases hmatch with ⟨⟨rfl, hd1_0⟩, hsub⟩
                  rcases hx with ⟨hmod, hdiv0⟩
                  have hdiv0' : x / 3 = 0 := hdiv0
                  have hx_eq : x = (d0.val : V) := by
                    have hdm := (div_add_mod x 3).symm
                    rw [hdiv0', hmod] at hdm; simpa using hdm
                  rcases ih (.star2 d0 d1 :: grest) [] hsub 0 rfl with ⟨p, _, y, _, hp, heq_y, hy⟩
                  refine matches_star2_intro hp.mul_nine ?_ hy
                  set v := d0.val + 3 * d1.val
                  have hv_eq : (v : V) = (d0.val : V) := by simp [v, hd1_0]
                  have h81 : (8 : V) * (d0.val : V) + (d0.val : V) = 9 * (d0.val : V) := by
                    have : 8 * d0.val + d0.val = 9 * d0.val := by omega
                    exact_mod_cast this
                  calc 8 * x + (v : V)
                      = 9 * (v : V) := by rw [hx_eq, hv_eq, h81]
                    _ = 9 * (8 * 0 + (v : V)) := by simp
                    _ = 9 * ((v : V) * p + 8 * p * y) := by rw [heq_y]
                    _ = (v : V) * (9 * p) + 8 * (9 * p) * y := by
                        simp only [mul_add, mul_assoc, mul_left_comm]
                | cons sb srest2 =>
                  cases sb with
                  | dig c1 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
                    rcases hmatch with ⟨⟨rfl, rfl⟩, hsub⟩
                    rcases hx with ⟨hmod1, hmod2, hdiv2⟩
                    rcases ih (.star2 d0 d1 :: grest) srest2 hsub ((x / 3) / 3) hdiv2 with
                      ⟨p, _, y, _, hp, heq_y, hy⟩
                    refine matches_star2_intro hp.mul_nine ?_ hy
                    set v := d0.val + 3 * d1.val
                    have hx_eq : x = 9 * ((x / 3) / 3) + (v : V) := by
                      have h1 : x = 3 * (x / 3) + (d0.val : V) := by
                        rw [← hmod1]; exact (div_add_mod x 3).symm
                      have h2 : x / 3 = 3 * ((x / 3) / 3) + (d1.val : V) := by
                        rw [← hmod2]; exact (div_add_mod (x / 3) 3).symm
                      have h33 : (3 : V) * 3 = 9 := by norm_num
                      have hv_cast : (v : V) = (d0.val : V) + 3 * (d1.val : V) := by
                        simp only [v]; push_cast; rfl
                      calc x = 3 * (3 * ((x / 3) / 3) + (d1.val : V)) + (d0.val : V) := by
                            conv_lhs => rw [h1, h2]
                        _ = 9 * ((x / 3) / 3) + (3 * (d1.val : V) + (d0.val : V)) := by
                            rw [mul_add, ← mul_assoc, h33, add_assoc]
                        _ = 9 * ((x / 3) / 3) + (v : V) := by rw [hv_cast, add_comm (3 * (d1.val : V))]
                    have h81 : (8 : V) * (v : V) + (v : V) = 9 * (v : V) := by
                      have : 8 * v + v = 9 * v := by omega
                      exact_mod_cast this
                    calc 8 * x + (v : V)
                        = 8 * (9 * ((x / 3) / 3) + (v : V)) + (v : V) := by rw [← hx_eq]
                      _ = 9 * (8 * ((x / 3) / 3) + (v : V)) := by
                          rw [mul_add, add_assoc, h81, mul_add]
                          simp only [mul_left_comm]
                      _ = 9 * ((v : V) * p + 8 * p * y) := by rw [heq_y]
                      _ = (v : V) * (9 * p) + 8 * (9 * p) * y := by
                          simp only [mul_add, mul_assoc, mul_left_comm]
                  | star1 _ => simp at hmatch
                  | star2 _ _ => simp at hmatch
              | star1 _ => simp at hmatch

lemma subsumes3_sound (gen spec : TapePat3) (h : subsumes3 gen spec = true)
    (x : V) (hx : MatchesPat3 spec x) : MatchesPat3 gen x :=
  subsumes3Fuel_sound (gen.length + spec.length + 1) gen spec h x hx

/-! ### Main soundness theorem for `checkCTL3` in `V ⊧* 𝗜𝚺₀` -/

def InCTL3Inv (inv : List CTLEntry3) (c : V) : Prop :=
  match inv with
  | [] => False
  | e :: rest =>
    (π₁ c = (e.s : V) ∧ MatchesPat3 e.L (π₁ (π₂ c)) ∧ MatchesPat3 e.R (π₂ (π₂ c))) ∨
    InCTL3Inv rest c

instance inCTL3Inv_definable : ∀ (inv : List CTLEntry3), 𝚺ᴬ₀-Predicate (InCTL3Inv inv : V → Prop)
  | [] => by
    show 𝚺ᴬ₀-Predicate (fun _ : V ↦ False)
    definability
  | e :: rest => by
    have := inCTL3Inv_definable rest
    show 𝚺ᴬ₀-Predicate (fun c : V ↦
      (π₁ c = (e.s : V) ∧ MatchesPat3 e.L (π₁ (π₂ c)) ∧ MatchesPat3 e.R (π₂ (π₂ c))) ∨
      InCTL3Inv rest c)
    definability

lemma inCTL3Inv_iff (inv : List CTLEntry3) (c : V) :
    InCTL3Inv inv c ↔
      ∃ e ∈ inv, π₁ c = (e.s : V) ∧ MatchesPat3 e.L (π₁ (π₂ c)) ∧ MatchesPat3 e.R (π₂ (π₂ c)) := by
  induction inv with
  | nil => simp [InCTL3Inv]
  | cons e rest ih =>
    simp only [InCTL3Inv, List.mem_cons, exists_eq_or_imp, ih]

theorem ctl3_sound {n : ℕ} (ptm : PartialTM n 3) (inv : List CTLEntry3)
    (hchk : checkCTL3 ptm inv = true)
    (M : FullTM n 3) (hmatch : MatchesM M ptm)
    {t : V} {cfg : V → V}
    [𝚺ᴬ₀-Function₁ cfg] [Bounded₁ cfg]
    (hrun : TraceRunM M t cfg) : False := by
  unfold checkCTL3 at hchk
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨e0, he0_mem, he0_ok⟩, hstep_ok⟩
  simp only [beq_iff_eq] at he0_ok
  have hinv : ∀ i : V, i ≤ t → InCTL3Inv inv (cfg i) := by
    intro i
    induction i using ISigma0.succ_induction with
    | hP => definability
    | zero =>
      intro _
      rw [hrun.init, inCTL3Inv_iff]
      refine ⟨e0, he0_mem, by simp [he0_ok.1.1],
        by simp only [pi₂_pair, pi₁_pair]; exact subsumes3_sound e0.L [] he0_ok.1.2 0 rfl,
        by simp only [pi₂_pair]; exact subsumes3_sound e0.R [] he0_ok.2 0 rfl⟩
    | succ i ih =>
      intro hi1
      have hi_lt : i < t := lt_of_lt_of_le (by simp) hi1
      have hcur := (inCTL3Inv_iff inv (cfg i)).mp (ih (le_of_lt hi_lt))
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
      obtain ⟨⟨rD, Rrem⟩, hr_mem, hRmod, hRdiv⟩ := popDig3_sound e.R R heR
      have hr_val : r = rD := by
        have hrm : R % 3 = (r.val : V) := rem_eq_of_eq (nat_lt r.isLt) hR
        rw [hrm] at hRmod
        exact Fin.ext (by exact_mod_cast hRmod)
      subst hr_val
      have hr_check := he_all (r, Rrem) hr_mem
      cases htr : ptm ⟨e.s, hs_lt⟩ r with
      | none => simp [htr] at hr_check
      | some tr =>
        simp only [htr, Bool.and_eq_true, decide_eq_true_eq] at hr_check
        have hM : M ⟨e.s, hs_lt⟩ r = tr := hmatch _ _ tr htr
        have hRdiv_eq : R / 3 = rhi := div_eq_of_eq (nat_lt r.isLt) hR
        rw [hRdiv_eq] at hRdiv
        rw [inCTL3Inv_iff]
        rcases tapeStep_eq htape with ⟨hdir0, hL'eq, hR'eq⟩ | ⟨hdir1, hL'eq, hR'eq⟩
        · simp only [Nat.cast_ofNat] at hL'eq hR'eq
          have hd0 : tr.dir.val = 0 := by rw [hM] at hdir0; exact_mod_cast hdir0
          simp only [hd0, show ((0 : ℕ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
            List.all_eq_true, List.any_eq_true] at hr_check
          obtain ⟨⟨lD, Lrem⟩, hl_mem, hLmod, hLdiv⟩ := popDig3_sound e.L L heL
          obtain ⟨e', he'_mem, he'_ok⟩ := hr_check.2 (lD, Lrem) hl_mem
          simp only [Bool.and_eq_true, beq_iff_eq] at he'_ok
          refine ⟨e', he'_mem, by rw [hc', pi₁_pair, hM, he'_ok.1.1], ?_, ?_⟩
          · rw [hc', pi₂_pair, pi₁_pair, hL'eq]
            exact subsumes3_sound e'.L Lrem he'_ok.1.2 (L / 3) hLdiv
          · rw [hc', pi₂_pair, pi₂_pair]
            apply subsumes3_sound e'.R (.dig lD :: .dig tr.out :: Rrem) he'_ok.2 R'
            have hR'simp : R' = (lD.val : V) + 3 * ((tr.out.val : V) + 3 * rhi) := by
              rw [hR'eq, hLmod, hRdiv_eq, hM, mul_add]
              have h9 : ((3 * 3 : ℕ) : V) = 3 * 3 := by norm_num
              rw [h9, mul_assoc, add_assoc]
            rw [hR'simp]
            exact ⟨mod3_mul3_add, by rw [div3_mul3_add]; exact ⟨mod3_mul3_add, by rw [div3_mul3_add]; exact hRdiv⟩⟩
        · simp only [Nat.cast_ofNat] at hL'eq hR'eq
          have hd1 : tr.dir.val = 1 := by rw [hM] at hdir1; exact_mod_cast hdir1
          simp only [hd1, beq_self_eq_true, ↓reduceIte, List.any_eq_true] at hr_check
          obtain ⟨e', he'_mem, he'_ok⟩ := hr_check.2
          simp only [Bool.and_eq_true, beq_iff_eq] at he'_ok
          refine ⟨e', he'_mem, by rw [hc', pi₁_pair, hM, he'_ok.1.1], ?_, ?_⟩
          · rw [hc', pi₂_pair, pi₁_pair]
            apply subsumes3_sound e'.L (.dig tr.out :: e.L) he'_ok.1.2 L'
            have hL'simp : L' = (tr.out.val : V) + 3 * L := by
              rw [hL'eq, hM, add_comm]
            rw [hL'simp]
            exact ⟨mod3_mul3_add, by rw [div3_mul3_add]; exact heL⟩
          · rw [hc', pi₂_pair, pi₂_pair, hR'eq, hRdiv_eq]
            exact subsumes3_sound e'.R Rrem he'_ok.2 rhi hRdiv
  have ht := (inCTL3Inv_iff inv (cfg t)).mp (hinv t (le_refl t))
  rcases ht with ⟨e, he_mem, hes, _, _⟩
  have he_all := hstep_ok e he_mem
  by_cases hs_lt : e.s < n
  swap; · simp [hs_lt] at he_all
  rcases hrun.halted with ⟨L, _, R, _, hc⟩
  rw [hc, pi₁_pair] at hes
  exact nat_cast_ne (V := V) (by omega) hes

end Model

end BeaverFoundations
