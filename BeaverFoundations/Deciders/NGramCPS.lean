import BeaverFoundations.Model

/-!
# Overlapping `n`-Gram Closed Position Set (`NGramCPS`) Decider in `𝗜𝚺₀`

This file implements a computable certificate verifier `checkNGramCPS` for prime bases
`m ∈ {2, 3}` (covering both binary `BB(n, 2)` and ternary `BB(2, 3)` machines) and proves
`ngramCPS_sound` in any model `V ⊧* 𝗜𝚺₀`.

The invariant for a certificate `(w, sL, sR, sCfg)` with `w ≥ 1`, `P = m^w` is:
- `(s, L % P, R % P) ∈ sCfg` (which implies `s < n`),
- every contiguous base-`m` `w`-digit window `(L / p) % P` (for `PowM m p`, `p ≤ L`) lies in `sL`,
- every contiguous base-`m` `w`-digit window `(R / p) % P` (for `PowM m p`, `p ≤ R`) lies in `sR`.

All quantifiers are bounded, so the invariant is `𝚺ᴬ₀`-definable in `𝗜𝚺₀`.
-/

namespace BeaverFoundations

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Computable `NGramCPS` certificate and verifier -/

/-- Certificate for an overlapping `w`-gram Closed Position Set invariant. -/
structure NGramCert where
  w : ℕ
  sL : List ℕ
  sR : List ℕ
  sCfg : List (ℕ × ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Verify that `cert` is a closed, non-halting `w`-gram CPS invariant for `ptm`. -/
def checkNGramCPS {n m : ℕ} (hm : 0 < m) (ptm : PartialTM n m) (cert : NGramCert) : Bool :=
  if cert.w == 0 then false
  else
    let P := m ^ cert.w
    let Plo := m ^ (cert.w - 1)
    cert.sL.contains 0 &&
    cert.sR.contains 0 &&
    cert.sCfg.contains (0, 0, 0) &&
    cert.sCfg.all fun (s, lw, rw) ↦
      if hs : s < n then
        if lw < P && rw < P then
          let r : Fin m := ⟨rw % m, Nat.mod_lt _ hm⟩
          match ptm ⟨s, hs⟩ r with
          | none => false
          | some tr =>
            decide (tr.nxt.val < n) &&
            if tr.dir.val == 1 then
              let lw2 := (m * lw + tr.out.val) % P
              let rwHi := rw / m
              cert.sL.contains lw2 &&
              cert.sR.all fun r2 ↦
                if r2 % Plo == rwHi then cert.sCfg.contains (tr.nxt.val, lw2, r2) else true
            else
              let ldig := lw % m
              let rmid := m * (rw / m) + tr.out.val
              let rw2 := (m * rmid + ldig) % P
              let lwHi := lw / m
              cert.sR.contains rmid &&
              cert.sR.contains rw2 &&
              cert.sL.all fun l2 ↦
                if l2 % Plo == lwHi then cert.sCfg.contains (tr.nxt.val, l2, rw2) else true
        else false
      else false

/-! ### `PowM` (powers of prime `m ∈ {2, 3}`) and `AllWindowsIn` in `V ⊧* 𝗜𝚺₀` -/

section Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

/-- `a` is a power of `m` (for prime `m`), `𝚺ᴬ₀`-definable in `𝗜𝚺₀`. -/
def PowM (m : ℕ) (a : V) : Prop :=
  0 < a ∧ ∀ r ≤ a, 1 < r → r ∣ a → (m : V) ∣ r

instance powM_definable (m : ℕ) : 𝚺ᴬ₀-Predicate (PowM m : V → Prop) := by
  unfold PowM
  definability

lemma powM_one (m : ℕ) : PowM m (1 : V) := by
  refine ⟨by simp, fun r hr h1 _ ↦ ?_⟩
  exact absurd (lt_of_lt_of_le h1 hr) (Arithmetic.lt_irrefl _)

lemma PowM.pos {m : ℕ} {a : V} (h : PowM m a) : 0 < a := h.1

/-- Euclid's lemma for prime `m ∈ {2, 3}` inside any model `V ⊧* 𝗜𝚺₀`. -/
lemma prime_dvd_mul {m : ℕ} (hm : m = 2 ∨ m = 3) {a b : V}
    (h : (m : V) ∣ a * b) : (m : V) ∣ a ∨ (m : V) ∣ b := by
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm0 : (0 : V) < (m : V) := nat_lt hm_pos
  have ha_lt : a % (m : V) < (m : V) := mod_lt a hm0
  have hb_lt : b % (m : V) < (m : V) := mod_lt b hm0
  obtain ⟨ia, hia⟩ := lt_nat_exists ha_lt
  obtain ⟨ib, hib⟩ := lt_nat_exists hb_lt
  by_cases ha0 : ia.val = 0
  · left
    have hrem : a % (m : V) = 0 := by rw [hia, ha0]; simp
    refine ⟨a / (m : V), ?_⟩
    have hdm := div_add_mod a (m : V)
    rw [hrem, add_zero] at hdm
    exact hdm.symm
  · by_cases hb0 : ib.val = 0
    · right
      have hrem : b % (m : V) = 0 := by rw [hib, hb0]; simp
      refine ⟨b / (m : V), ?_⟩
      have hdm := div_add_mod b (m : V)
      rw [hrem, add_zero] at hdm
      exact hdm.symm
    · exfalso
      have hda : a = (m : V) * (a / (m : V)) + (ia.val : V) := by
        rw [← hia]; exact (div_add_mod a (m : V)).symm
      have hdb : b = (m : V) * (b / (m : V)) + (ib.val : V) := by
        rw [← hib]; exact (div_add_mod b (m : V)).symm
      rcases h with ⟨k, hk⟩
      have hab : a * b = (m : V) * ((a / (m : V)) * b + (ia.val : V) * (b / (m : V))) +
          ((ia.val * ib.val : ℕ) : V) := by
        calc a * b
            = ((m : V) * (a / (m : V)) + (ia.val : V)) * b := by rw [← hda]
          _ = (m : V) * ((a / (m : V)) * b) + (ia.val : V) * b := by rw [add_mul, mul_assoc]
          _ = (m : V) * ((a / (m : V)) * b) +
              (ia.val : V) * ((m : V) * (b / (m : V)) + (ib.val : V)) := by rw [← hdb]
          _ = (m : V) * ((a / (m : V)) * b + (ia.val : V) * (b / (m : V))) +
              ((ia.val * ib.val : ℕ) : V) := by
            push_cast
            simp only [mul_add, mul_left_comm, add_assoc]
      have hmod0 : (a * b) % (m : V) = 0 := by
        rw [hk]
        exact rem_eq_of_eq (q := k) hm0 (by simp)
      have hmod_prod : (a * b) % (m : V) = (((ia.val * ib.val) % m : ℕ) : V) := by
        have hnat : ia.val * ib.val = m * ((ia.val * ib.val) / m) + (ia.val * ib.val) % m :=
          (Nat.div_add_mod (ia.val * ib.val) m).symm
        have hcast : ((ia.val * ib.val : ℕ) : V) =
            (m : V) * (((ia.val * ib.val) / m : ℕ) : V) + (((ia.val * ib.val) % m : ℕ) : V) := by
          exact_mod_cast hnat
        have hr_lt : (((ia.val * ib.val) % m : ℕ) : V) < (m : V) :=
          nat_lt (Nat.mod_lt _ hm_pos)
        rw [hab, hcast]
        exact rem_eq_of_eq (q := (a / (m : V)) * b + (ia.val : V) * (b / (m : V)) +
          (((ia.val * ib.val) / m : ℕ) : V)) hr_lt (by simp only [mul_add, add_assoc])
      rw [hmod0] at hmod_prod
      have hne : (ia.val * ib.val) % m ≠ 0 := by
        rcases hm with rfl | rfl
        · have h1 : ia.val = 1 := by have := ia.isLt; omega
          have h2 : ib.val = 1 := by have := ib.isLt; omega
          simp [h1, h2]
        · have := ia.isLt; have := ib.isLt
          have h1 : ia.val = 1 ∨ ia.val = 2 := by omega
          have h2 : ib.val = 1 ∨ ib.val = 2 := by omega
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
      exact nat_cast_ne (V := V) hne hmod_prod.symm

lemma powM_mul_m {m : ℕ} (hm : m = 2 ∨ m = 3) {a : V} (ha : PowM m a) :
    PowM m ((m : V) * a) := by
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm0 : (0 : V) < (m : V) := nat_lt hm_pos
  refine ⟨mul_pos hm0 ha.pos, fun r _ h1 hdvd ↦ ?_⟩
  by_cases hmr : (m : V) ∣ r
  · exact hmr
  · rcases hdvd with ⟨k, hk⟩
    have hm_rk : (m : V) ∣ r * k := ⟨a, hk.symm⟩
    have hmk : (m : V) ∣ k := (prime_dvd_mul hm hm_rk).resolve_left hmr
    rcases hmk with ⟨k', rfl⟩
    have ha_eq : a = r * k' := by
      have h1' : (m : V) * a = (m : V) * (r * k') := by
        rw [hk]; simp only [mul_left_comm]
      exact mul_left_cancel₀ (ne_of_gt hm0) h1'
    have hr_le_a : r ≤ a := by
      have hk'0 : 0 < k' := by
        rcases zero_or_succ k' with rfl | ⟨j, rfl⟩
        · simp at ha_eq; exact absurd ha_eq (ne_of_gt ha.pos)
        · simp
      have hk'1 : 1 ≤ k' := by simpa using succ_le_iff_lt.mpr hk'0
      rw [ha_eq]
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * k' := mul_le_mul_of_nonneg_left hk'1 zero_le
    exact ha.2 r hr_le_a h1 ⟨k', ha_eq⟩

lemma powM_m {m : ℕ} (hm : m = 2 ∨ m = 3) : PowM m (m : V) := by
  simpa using powM_mul_m hm (powM_one (V := V) m)

lemma PowM.elim {m : ℕ} (hm : m = 2 ∨ m = 3) {a : V} (ha : PowM m a) :
    a = 1 ∨ ∃ b ≤ a, a = (m : V) * b ∧ PowM m b := by
  have hm1 : (1 : V) ≤ (m : V) := by
    simpa using nat_le (V := V) (a := 1) (b := m) (by rcases hm with rfl | rfl <;> omega)
  rcases lt_trichotomy a 1 with hlt | rfl | hgt
  · have : a = 0 := lt_one_iff_eq_zero.mp hlt
    exact absurd (this ▸ ha.pos) (Arithmetic.lt_irrefl 0)
  · exact Or.inl rfl
  · right
    have hm_dvd : (m : V) ∣ a := ha.2 a (le_refl a) hgt ⟨1, (mul_one a).symm⟩
    rcases hm_dvd with ⟨b, rfl⟩
    have hb_pos : 0 < b := by
      rcases zero_or_succ b with rfl | ⟨j, rfl⟩
      · simp at ha; exact absurd ha.pos (Arithmetic.lt_irrefl 0)
      · simp
    have hb_le : b ≤ (m : V) * b := by
      calc b = 1 * b := (one_mul b).symm
        _ ≤ (m : V) * b := mul_le_mul_of_nonneg_right hm1 zero_le
    refine ⟨b, hb_le, rfl, hb_pos, fun r hr h1 ⟨k, hk⟩ ↦ ?_⟩
    have hr_le : r ≤ (m : V) * b := le_trans hr hb_le
    exact ha.2 r hr_le h1 ⟨(m : V) * k, by rw [hk]; simp only [mul_left_comm]⟩

/-- Division by a product `a * b` in `V ⊧* 𝗜𝚺₀`. -/
lemma div_mul_eq_div_div {x a b : V} (ha : 0 < a) (hb : 0 < b) :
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

/-- `x` belongs to the finite `List ℕ` `S` (as a `𝚺ᴬ₀` disjunction). -/
def InNatList (S : List ℕ) (x : V) : Prop :=
  match S with
  | [] => False
  | a :: rest => x = (a : V) ∨ InNatList rest x

instance inNatList_definable : ∀ (S : List ℕ), 𝚺ᴬ₀-Predicate (InNatList S : V → Prop)
  | [] => by
    show 𝚺ᴬ₀-Predicate (fun _ : V ↦ False)
    definability
  | a :: rest => by
    have := inNatList_definable rest
    show 𝚺ᴬ₀-Predicate (fun x : V ↦ x = (a : V) ∨ InNatList rest x)
    definability

lemma inNatList_of_mem {S : List ℕ} {a : ℕ} (h : a ∈ S) : InNatList S (a : V) := by
  induction S with
  | nil => simp at h
  | cons b rest ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (ih h)

lemma mem_of_inNatList {S : List ℕ} {x : V} (h : InNatList S x) :
    ∃ a ∈ S, x = (a : V) := by
  induction S with
  | nil => exact False.elim h
  | cons b rest ih =>
    rcases h with rfl | h
    · exact ⟨b, List.mem_cons_self, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem b ha, rfl⟩

/-- Every contiguous `w`-digit base-`m` window of `x` lies in `S`. -/
def AllWindowsIn (m w : ℕ) (S : List ℕ) (x : V) : Prop :=
  ∀ p ≤ x, PowM m p → InNatList S ((x / p) % ((m ^ w : ℕ) : V))

instance allWindowsIn_definable (m w : ℕ) (S : List ℕ) :
    𝚺ᴬ₀-Predicate (AllWindowsIn m w S : V → Prop) := by
  unfold AllWindowsIn
  definability

/-- Membership of `(s, lw, rw)` in `sCfg` as a `𝚺ᴬ₀` disjunction. -/
def InCfgList (sCfg : List (ℕ × ℕ × ℕ)) (s lw rw : V) : Prop :=
  match sCfg with
  | [] => False
  | (s0, lw0, rw0) :: rest =>
    (s = (s0 : V) ∧ lw = (lw0 : V) ∧ rw = (rw0 : V)) ∨ InCfgList rest s lw rw

instance inCfgList_definable :
    ∀ (sCfg : List (ℕ × ℕ × ℕ)), 𝚺ᴬ₀-Relation₃ (InCfgList sCfg : V → V → V → Prop)
  | [] => by
    show 𝚺ᴬ₀-Relation₃ (fun _ _ _ : V ↦ False)
    definability
  | (s0, lw0, rw0) :: rest => by
    have := inCfgList_definable rest
    show 𝚺ᴬ₀-Relation₃ (fun s lw rw : V ↦
      (s = (s0 : V) ∧ lw = (lw0 : V) ∧ rw = (rw0 : V)) ∨ InCfgList rest s lw rw)
    definability

lemma inCfgList_of_mem {sCfg : List (ℕ × ℕ × ℕ)} {s0 lw0 rw0 : ℕ}
    (h : (s0, lw0, rw0) ∈ sCfg) : InCfgList sCfg (s0 : V) (lw0 : V) (rw0 : V) := by
  induction sCfg with
  | nil => simp at h
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [List.mem_cons] at h
    rcases h with h | h
    · cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (ih h)

lemma mem_of_inCfgList {sCfg : List (ℕ × ℕ × ℕ)} {s lw rw : V}
    (h : InCfgList sCfg s lw rw) :
    ∃ a b c, (a, b, c) ∈ sCfg ∧ s = (a : V) ∧ lw = (b : V) ∧ rw = (c : V) := by
  induction sCfg with
  | nil => exact False.elim h
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c⟩
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨a, b, c, List.mem_cons_self, rfl, rfl, rfl⟩
    · obtain ⟨a', b', c', hmem, hs, hlw, hrw⟩ := ih h
      exact ⟨a', b', c', List.mem_cons_of_mem _ hmem, hs, hlw, hrw⟩

/-- Full `NGramCPS` invariant on a paired configuration `c = ⟪s, L, R⟫`. -/
def NGramInvCfg (m : ℕ) (cert : NGramCert) (c : V) : Prop :=
  InCfgList cert.sCfg (π₁ c) (π₁ (π₂ c) % ((m ^ cert.w : ℕ) : V))
    (π₂ (π₂ c) % ((m ^ cert.w : ℕ) : V)) ∧
  AllWindowsIn m cert.w cert.sL (π₁ (π₂ c)) ∧
  AllWindowsIn m cert.w cert.sR (π₂ (π₂ c))

instance ngramInvCfg_definable (m : ℕ) (cert : NGramCert) :
    𝚺ᴬ₀-Predicate (NGramInvCfg m cert : V → Prop) := by
  unfold NGramInvCfg
  definability

/-! ### Helper lemmas for `AllWindowsIn` under pop and push -/

lemma allWindowsIn_zero (m w : ℕ) (S : List ℕ) : AllWindowsIn m w S (0 : V) := by
  intro p hp hpow
  have : p = 0 := nonpos_iff_eq_zero.mp hp
  exact absurd (this ▸ hpow.pos) (Arithmetic.lt_irrefl 0)

lemma allWindowsIn_div_m {m w : ℕ} (hm : m = 2 ∨ m = 3) {S : List ℕ} {x : V}
    (hx : AllWindowsIn m w S x) : AllWindowsIn m w S (x / (m : V)) := by
  have hm0 : (0 : V) < (m : V) := nat_lt (V := V) (a := 0) (b := m) (by rcases hm with rfl | rfl <;> omega)
  intro p hp hpow
  have hmp_le : (m : V) * p ≤ x := by
    calc (m : V) * p ≤ (m : V) * (x / (m : V)) := mul_le_mul_of_nonneg_left hp zero_le
      _ ≤ (m : V) * (x / (m : V)) + x % (m : V) := le_self_add
      _ = x := div_add_mod x (m : V)
  have hdiv : (x / (m : V)) / p = x / ((m : V) * p) :=
    (div_mul_eq_div_div hm0 hpow.pos).symm
  rw [hdiv]
  exact hx ((m : V) * p) hmp_le (powM_mul_m hm hpow)

lemma div_m_mod_P_in {m w : ℕ} (hm : m = 2 ∨ m = 3) {S : List ℕ}
    (h0 : 0 ∈ S) {x : V} (hx : AllWindowsIn m w S x) :
    InNatList S ((x / (m : V)) % ((m ^ w : ℕ) : V)) := by
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  rcases le_or_gt (m : V) x with hle | hlt
  · exact hx (m : V) hle (powM_m hm)
  · have hdiv0 : x / (m : V) = 0 := div_eq_of_eq (q := 0) hlt (by simp)
    rw [hdiv0]
    have hP0 : (0 : V) < ((m ^ w : ℕ) : V) := nat_lt (Nat.pow_pos hm_pos)
    have hmod0 : (0 : V) % ((m ^ w : ℕ) : V) = 0 := rem_eq_of_eq (q := 0) hP0 (by simp)
    rw [hmod0]
    exact inNatList_of_mem h0

lemma allWindowsIn_push {m w : ℕ} (hm : m = 2 ∨ m = 3) {S : List ℕ}
    (h0 : 0 ∈ S) {x : V} {d : ℕ} (hd : d < m)
    (hx : AllWindowsIn m w S x)
    (hnew : InNatList S (((m : V) * x + (d : V)) % ((m ^ w : ℕ) : V))) :
    AllWindowsIn m w S ((m : V) * x + (d : V)) := by
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm0 : (0 : V) < (m : V) := nat_lt hm_pos
  have hd_lt : (d : V) < (m : V) := nat_lt hd
  intro p _ hpow
  rcases hpow.elim hm with rfl | ⟨q, _, rfl, hq⟩
  · rw [Arithmetic.div_one]
    exact hnew
  · have hdiv : ((m : V) * x + (d : V)) / ((m : V) * q) = x / q := by
      rw [div_mul_eq_div_div hm0 hq.pos]
      have h1 : ((m : V) * x + (d : V)) / (m : V) = x := div_eq_of_eq hd_lt rfl
      rw [h1]
    rw [hdiv]
    rcases le_or_gt q x with hle | hlt
    · exact hx q hle hq
    · have h0' : x / q = 0 := div_eq_of_eq (q := 0) hlt (by simp)
      rw [h0']
      have hP0 : (0 : V) < ((m ^ w : ℕ) : V) := nat_lt (Nat.pow_pos hm_pos)
      have hmod0 : (0 : V) % ((m ^ w : ℕ) : V) = 0 := rem_eq_of_eq (q := 0) hP0 (by simp)
      rw [hmod0]
      exact inNatList_of_mem h0

/-- For `w ≥ 1`, `P = m^w`, `Plo = m^(w-1)`: `((x / m) % P) % Plo = (x % P) / m`. -/
lemma div_m_mod_P_mod_Plo {m w : ℕ} (hm : 0 < m) (hw : 1 ≤ w) (x : V)
    {rw0 : ℕ} (hrw : x % ((m ^ w : ℕ) : V) = (rw0 : V)) (hrw_lt : rw0 < m ^ w) :
    ((x / (m : V)) % ((m ^ w : ℕ) : V)) % ((m ^ (w - 1) : ℕ) : V) = ((rw0 / m : ℕ) : V) := by
  have hP_eq : m ^ w = m * m ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, Nat.mul_comm]
  have hP_cast : ((m ^ w : ℕ) : V) = (m : V) * ((m ^ (w - 1) : ℕ) : V) := by
    exact_mod_cast hP_eq
  have hPlo0 : (0 : V) < ((m ^ (w - 1) : ℕ) : V) := nat_lt (Nat.pow_pos hm)
  set q := x / ((m ^ w : ℕ) : V)
  have hx : x = ((m ^ w : ℕ) : V) * q + (rw0 : V) := by
    rw [← hrw]; exact (div_add_mod x _).symm
  have hrw_nat : rw0 = m * (rw0 / m) + rw0 % m := (Nat.div_add_mod rw0 m).symm
  have hrw_cast : (rw0 : V) = (m : V) * ((rw0 / m : ℕ) : V) + ((rw0 % m : ℕ) : V) := by
    exact_mod_cast hrw_nat
  have hrem_lt : ((rw0 % m : ℕ) : V) < (m : V) := nat_lt (Nat.mod_lt rw0 hm)
  have hxm : x / (m : V) = ((m ^ (w - 1) : ℕ) : V) * q + ((rw0 / m : ℕ) : V) := by
    apply div_eq_of_eq hrem_lt
    rw [hx, hP_cast, hrw_cast]
    simp only [mul_add, mul_assoc, add_assoc]
  set q' := (x / (m : V)) / ((m ^ w : ℕ) : V)
  set r' := (x / (m : V)) % ((m ^ w : ℕ) : V)
  have hdm' : x / (m : V) = ((m ^ w : ℕ) : V) * q' + r' := (div_add_mod _ _).symm
  have hquot_lt : ((rw0 / m : ℕ) : V) < ((m ^ (w - 1) : ℕ) : V) := by
    apply nat_lt
    rw [hP_eq] at hrw_lt
    exact Nat.div_lt_of_lt_mul hrw_lt
  have hxm_mod : (x / (m : V)) % ((m ^ (w - 1) : ℕ) : V) = ((rw0 / m : ℕ) : V) := by
    rw [hxm]
    exact rem_eq_of_eq hquot_lt rfl
  have hr'_mod : r' % ((m ^ (w - 1) : ℕ) : V) = (x / (m : V)) % ((m ^ (w - 1) : ℕ) : V) := by
    set qr := r' / ((m ^ (w - 1) : ℕ) : V)
    set rr := r' % ((m ^ (w - 1) : ℕ) : V)
    have hr'_dm : r' = ((m ^ (w - 1) : ℕ) : V) * qr + rr := (div_add_mod _ _).symm
    have hrr_lt : rr < ((m ^ (w - 1) : ℕ) : V) := mod_lt _ hPlo0
    symm
    apply rem_eq_of_eq hrr_lt
    rw [hdm', hP_cast, hr'_dm]
    have hcomm : (m : V) * ((m ^ (w - 1) : ℕ) : V) * q' + (((m ^ (w - 1) : ℕ) : V) * qr + rr) =
        ((m ^ (w - 1) : ℕ) : V) * ((m : V) * q' + qr) + rr := by
      simp only [mul_add, mul_assoc, mul_left_comm, add_assoc]
    exact hcomm
  rw [hr'_mod, hxm_mod]

/-- `(m * x + d) % P = (m * (x % P) + d) % P`. -/
lemma mul_add_mod_P {m w d : ℕ} (hm : 0 < m) (x : V)
    {xw : ℕ} (hxw : x % ((m ^ w : ℕ) : V) = (xw : V)) :
    ((m : V) * x + (d : V)) % ((m ^ w : ℕ) : V) = (((m * xw + d) % (m ^ w) : ℕ) : V) := by
  have hP0 : 0 < m ^ w := Nat.pow_pos hm
  have hx : x = ((m ^ w : ℕ) : V) * (x / ((m ^ w : ℕ) : V)) + (xw : V) := by
    rw [← hxw]; exact (div_add_mod x _).symm
  have hnat : m * xw + d = (m ^ w) * ((m * xw + d) / (m ^ w)) + (m * xw + d) % (m ^ w) :=
    (Nat.div_add_mod _ _).symm
  have hcast : ((m * xw + d : ℕ) : V) =
      ((m ^ w : ℕ) : V) * (((m * xw + d) / (m ^ w) : ℕ) : V) +
      (((m * xw + d) % (m ^ w) : ℕ) : V) := by
    exact_mod_cast hnat
  have hrem_lt : (((m * xw + d) % (m ^ w) : ℕ) : V) < ((m ^ w : ℕ) : V) :=
    nat_lt (Nat.mod_lt _ hP0)
  have h1 : (m : V) * x + (d : V) =
      ((m ^ w : ℕ) : V) * ((m : V) * (x / ((m ^ w : ℕ) : V))) + ((m * xw + d : ℕ) : V) := by
    conv_lhs => rw [hx]
    have hmd : ((m * xw + d : ℕ) : V) = (m : V) * (xw : V) + (d : V) := by push_cast; rfl
    rw [hmd, mul_add]
    simp only [mul_left_comm, add_assoc]
  apply rem_eq_of_eq (q := (m : V) * (x / ((m ^ w : ℕ) : V)) + (((m * xw + d) / (m ^ w) : ℕ) : V)) hrem_lt
  rw [h1, hcast, mul_add, add_assoc]

/-! ### Main soundness theorem for `checkNGramCPS` in `V ⊧* 𝗜𝚺₀` -/

theorem ngramCPS_sound {n m : ℕ} (hm : m = 2 ∨ m = 3)
    (ptm : PartialTM n m) (cert : NGramCert)
    (hchk : checkNGramCPS (by rcases hm with rfl | rfl <;> omega) ptm cert = true)
    (M : FullTM n m) (hM : MatchesM M ptm)
    {t : V} {cfg : V → V}
    [𝚺ᴬ₀-Function₁ cfg] [Bounded₁ cfg]
    (hrun : TraceRunM M t cfg) : False := by
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  unfold checkNGramCPS at hchk
  have hw_ne : cert.w ≠ 0 := by
    intro h0; simp [h0] at hchk
  have hw_pos : 1 ≤ cert.w := Nat.pos_of_ne_zero hw_ne
  simp only [hw_ne, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hsL0_b, hsR0_b⟩, hcfg0_b⟩, hall_b⟩
  have hsL0 : 0 ∈ cert.sL := List.contains_iff_mem.mp hsL0_b
  have hsR0 : 0 ∈ cert.sR := List.contains_iff_mem.mp hsR0_b
  have hcfg0 : (0, 0, 0) ∈ cert.sCfg := List.contains_iff_mem.mp hcfg0_b
  rw [List.all_eq_true] at hall_b
  set P := m ^ cert.w
  set Plo := m ^ (cert.w - 1)
  have hP_pos : 0 < P := Nat.pow_pos hm_pos
  have hP0 : (0 : V) < (P : V) := nat_lt hP_pos
  have hP_eq : P = m * Plo := by
    have : cert.w = (cert.w - 1) + 1 := by omega
    show m ^ cert.w = m * m ^ (cert.w - 1)
    conv_lhs => rw [this, pow_succ, Nat.mul_comm]
  have hP_cast : (P : V) = (m : V) * (Plo : V) := by exact_mod_cast hP_eq
  -- Prove by Σ₀-induction along `hrun` that `NGramInvCfg m cert (cfg k)` holds for all `k ≤ t`.
  have hinv_all : ∀ k : V, k ≤ t → NGramInvCfg m cert (cfg k) := by
    intro k
    induction k using ISigma0.succ_induction with
    | hP => definability
    | zero =>
      intro _
      rw [hrun.init]
      simp only [NGramInvCfg, pi₁_pair, pi₂_pair]
      have hmod0 : (0 : V) % (P : V) = 0 := rem_eq_of_eq (q := 0) hP0 (by simp)
      refine ⟨?_, allWindowsIn_zero m cert.w cert.sL, allWindowsIn_zero m cert.w cert.sR⟩
      rw [hmod0]
      exact inCfgList_of_mem hcfg0
    | succ k ih =>
      intro hk1
      have hkt : k < t := lt_of_lt_of_le (by simp) hk1
      rcases ih (le_of_lt hkt) with ⟨hcfg_k, hwinL_k, hwinR_k⟩
      obtain ⟨s0, lw0, rw0, hmem_cfg, hs_eq, hlw_eq, hrw_eq⟩ := mem_of_inCfgList hcfg_k
      have hent := hall_b (s0, lw0, rw0) hmem_cfg
      simp only at hent
      split at hent
      · rename_i hs0_lt
        split at hent
        · rename_i hbounds
          simp only [decide_eq_true_eq] at hbounds
          rcases hbounds with ⟨hlw_lt, hrw_lt⟩
          let rFin : Fin m := ⟨rw0 % m, Nat.mod_lt _ hm_pos⟩
          cases hptm : ptm ⟨s0, hs0_lt⟩ rFin with
          | none => simp [rFin, hptm] at hent
          | some tr =>
            simp only [rFin, hptm, Bool.and_eq_true, decide_eq_true_eq] at hent
            rcases hent with ⟨hnxt_lt, hdir_chk⟩
            have hM_eq : M ⟨s0, hs0_lt⟩ rFin = tr := hM ⟨s0, hs0_lt⟩ rFin tr hptm
            rcases hrun.steps k hkt with
              ⟨s_fin, L, _, R, _, hc, r_fin, rhi, _, hR_eq, L', _, R', _, hc', htape⟩
            rw [hc, pi₁_pair] at hs_eq
            rw [hc, pi₂_pair, pi₁_pair] at hlw_eq hwinL_k
            rw [hc, pi₂_pair, pi₂_pair] at hrw_eq hwinR_k
            have hs_fin_eq : s_fin = ⟨s0, hs0_lt⟩ := Fin.ext (by exact_mod_cast hs_eq)
            subst hs_fin_eq
            have hR_mod : R % (m : V) = (rFin.val : V) := by
              have hR_dm : R = (P : V) * (R / (P : V)) + (rw0 : V) := by
                rw [← hrw_eq]; exact (div_add_mod _ _).symm
              have hrw_dm : (rw0 : V) =
                  (m : V) * ((rw0 / m : ℕ) : V) + ((rw0 % m : ℕ) : V) := by
                exact_mod_cast (Nat.div_add_mod rw0 m).symm
              apply rem_eq_of_eq (q := (Plo : V) * (R / (P : V)) + ((rw0 / m : ℕ) : V)) (nat_lt rFin.isLt)
              conv_lhs => rw [hR_dm, hrw_dm]
              rw [hP_cast]
              simp only [mul_add, mul_assoc, add_assoc, rFin]
            have hr_fin_eq : r_fin = rFin := by
              have hrm : R % (m : V) = (r_fin.val : V) := rem_eq_of_eq (nat_lt r_fin.isLt) hR_eq
              rw [hrm] at hR_mod
              exact Fin.ext (by exact_mod_cast hR_mod)
            subst hr_fin_eq
            have hRdiv_eq : R / (m : V) = rhi := div_eq_of_eq (nat_lt rFin.isLt) hR_eq
            rw [hc']
            simp only [NGramInvCfg, pi₁_pair, pi₂_pair, hM_eq]
            rcases tapeStep_eq htape with ⟨hdir0, hL'eq, hR'eq⟩ | ⟨hdir1, hL'eq, hR'eq⟩
            · -- Move Left: dir = 0
              have hdir_nat : tr.dir.val = 0 := by rw [hM_eq] at hdir0; exact_mod_cast hdir0
              simp only [hdir_nat, zero_ne_one, ↓reduceIte, Bool.and_eq_true] at hdir_chk
              rcases hdir_chk with ⟨⟨hrmid_b, hrw2_b⟩, hallL_b⟩
              have hrmid_mem : m * (rw0 / m) + tr.out.val ∈ cert.sR :=
                List.contains_iff_mem.mp hrmid_b
              have hrw2_mem : (m * (m * (rw0 / m) + tr.out.val) + lw0 % m) % P ∈ cert.sR :=
                List.contains_iff_mem.mp hrw2_b
              rw [List.all_eq_true] at hallL_b
              have hL_mod : L % (m : V) = ((lw0 % m : ℕ) : V) := by
                have hL_dm : L = (P : V) * (L / (P : V)) + (lw0 : V) := by
                  rw [← hlw_eq]; exact (div_add_mod _ _).symm
                have hlw_dm : (lw0 : V) =
                    (m : V) * ((lw0 / m : ℕ) : V) + ((lw0 % m : ℕ) : V) := by
                  exact_mod_cast (Nat.div_add_mod lw0 m).symm
                apply rem_eq_of_eq (q := (Plo : V) * (L / (P : V)) + ((lw0 / m : ℕ) : V)) (nat_lt (Nat.mod_lt lw0 hm_pos))
                conv_lhs => rw [hL_dm, hlw_dm]
                rw [hP_cast]
                simp only [mul_add, mul_assoc, add_assoc]
              set Rmid := (m : V) * (R / (m : V)) + (tr.out.val : V)
              have hR'push : R' = (m : V) * Rmid + ((lw0 % m : ℕ) : V) := by
                rw [hR'eq, hL_mod, hM_eq]
                simp only [Rmid]
                have hsq : ((m * m : ℕ) : V) = (m : V) * (m : V) := by push_cast; rfl
                rw [hsq]
                simp only [mul_add, mul_assoc, add_assoc, add_comm]
              have hrmid_lt : m * (rw0 / m) + tr.out.val < P := by
                have h1 : rw0 / m < Plo := by
                  rw [hP_eq] at hrw_lt
                  exact Nat.div_lt_of_lt_mul hrw_lt
                have h2 : tr.out.val < m := tr.out.isLt
                rw [hP_eq]
                have h3 : m * (rw0 / m) + tr.out.val < m * (rw0 / m) + m := by omega
                have h4 : m * (rw0 / m) + m = m * (rw0 / m + 1) := by rw [Nat.mul_add, Nat.mul_one]
                have h5 : m * (rw0 / m + 1) ≤ m * Plo := Nat.mul_le_mul_left m h1
                omega
              have hRmid_mod : Rmid % (P : V) = ((m * (rw0 / m) + tr.out.val : ℕ) : V) := by
                have hR_dm : R = (P : V) * (R / (P : V)) + (rw0 : V) := by
                  rw [← hrw_eq]; exact (div_add_mod _ _).symm
                have hrw_dm : (rw0 : V) =
                    (m : V) * ((rw0 / m : ℕ) : V) + ((rw0 % m : ℕ) : V) := by
                  exact_mod_cast (Nat.div_add_mod rw0 m).symm
                have hRdiv : R / (m : V) =
                    (Plo : V) * (R / (P : V)) + ((rw0 / m : ℕ) : V) := by
                  apply div_eq_of_eq (nat_lt (Nat.mod_lt rw0 hm_pos))
                  conv_lhs => rw [hR_dm, hrw_dm]
                  rw [hP_cast]
                  simp only [mul_add, mul_assoc, add_assoc]
                apply rem_eq_of_eq (q := R / (P : V)) (nat_lt hrmid_lt)
                simp only [Rmid]
                rw [hRdiv, hP_cast]
                have hcast : ((m * (rw0 / m) + tr.out.val : ℕ) : V) =
                    (m : V) * ((rw0 / m : ℕ) : V) + (tr.out.val : V) := by push_cast; rfl
                rw [hcast]
                simp only [mul_add, mul_assoc, add_assoc]
              have hR'mod : R' % (P : V) =
                  (((m * (m * (rw0 / m) + tr.out.val) + lw0 % m) % P : ℕ) : V) := by
                rw [hR'push]
                exact mul_add_mod_P hm_pos Rmid hRmid_mod
              have hwinL' : AllWindowsIn m cert.w cert.sL L' := by
                rw [hL'eq]; exact allWindowsIn_div_m hm hwinL_k
              have hwinRdiv : AllWindowsIn m cert.w cert.sR (R / (m : V)) :=
                allWindowsIn_div_m hm hwinR_k
              have hwinRmid : AllWindowsIn m cert.w cert.sR Rmid := by
                apply allWindowsIn_push hm hsR0 tr.out.isLt hwinRdiv
                rw [hRmid_mod]
                exact inNatList_of_mem hrmid_mem
              have hwinR' : AllWindowsIn m cert.w cert.sR R' := by
                rw [hR'push]
                apply allWindowsIn_push hm hsR0 (Nat.mod_lt lw0 hm_pos) hwinRmid
                rw [← hR'push, hR'mod]
                exact inNatList_of_mem hrw2_mem
              have hL'in : InNatList cert.sL (L' % (P : V)) := by
                rw [hL'eq]; exact div_m_mod_P_in hm hsL0 hwinL_k
              obtain ⟨l2, hl2_mem, hl2_eq⟩ := mem_of_inNatList hL'in
              have hl2_mod_Plo : l2 % Plo = lw0 / m := by
                have hV : ((l2 % Plo : ℕ) : V) = ((lw0 / m : ℕ) : V) := by
                  have h1 := div_m_mod_P_mod_Plo hm_pos hw_pos L hlw_eq hlw_lt
                  rw [← hL'eq, hl2_eq] at h1
                  have h2 : (l2 : V) % (Plo : V) = ((l2 % Plo : ℕ) : V) := by
                    have hnat : l2 = Plo * (l2 / Plo) + l2 % Plo := (Nat.div_add_mod l2 Plo).symm
                    have hcast : (l2 : V) =
                        (Plo : V) * ((l2 / Plo : ℕ) : V) + ((l2 % Plo : ℕ) : V) := by
                      exact_mod_cast hnat
                    exact rem_eq_of_eq (nat_lt (Nat.mod_lt l2 (Nat.pow_pos hm_pos))) hcast
                  rw [← h2]; exact h1
                exact_mod_cast hV
              have hcfg1_b := hallL_b l2 hl2_mem
              simp only [hl2_mod_Plo, ↓reduceIte] at hcfg1_b
              refine ⟨?_, hwinL', hwinR'⟩
              rw [hl2_eq, hR'mod]
              exact inCfgList_of_mem (List.contains_iff_mem.mp hcfg1_b)
            · -- Move Right: dir = 1
              have hdir_nat : tr.dir.val = 1 := by rw [hM_eq] at hdir1; exact_mod_cast hdir1
              simp only [hdir_nat, ↓reduceIte, Bool.and_eq_true] at hdir_chk
              rcases hdir_chk with ⟨hlw2_b, hallR_b⟩
              have hlw2_mem : (m * lw0 + tr.out.val) % P ∈ cert.sL :=
                List.contains_iff_mem.mp hlw2_b
              rw [List.all_eq_true] at hallR_b
              rw [hM_eq] at hL'eq
              have hL'mod : L' % (P : V) = (((m * lw0 + tr.out.val) % P : ℕ) : V) := by
                rw [hL'eq]
                exact mul_add_mod_P hm_pos L hlw_eq
              have hwinL' : AllWindowsIn m cert.w cert.sL L' := by
                rw [hL'eq]
                apply allWindowsIn_push hm hsL0 tr.out.isLt hwinL_k
                rw [← hL'eq, hL'mod]
                exact inNatList_of_mem hlw2_mem
              have hwinR' : AllWindowsIn m cert.w cert.sR R' := by
                rw [hR'eq]; exact allWindowsIn_div_m hm hwinR_k
              have hR'in : InNatList cert.sR (R' % (P : V)) := by
                rw [hR'eq]; exact div_m_mod_P_in hm hsR0 hwinR_k
              obtain ⟨r2, hr2_mem, hr2_eq⟩ := mem_of_inNatList hR'in
              have hr2_mod_Plo : r2 % Plo = rw0 / m := by
                have hV : ((r2 % Plo : ℕ) : V) = ((rw0 / m : ℕ) : V) := by
                  have h1 := div_m_mod_P_mod_Plo hm_pos hw_pos R hrw_eq hrw_lt
                  rw [← hR'eq, hr2_eq] at h1
                  have h2 : (r2 : V) % (Plo : V) = ((r2 % Plo : ℕ) : V) := by
                    have hnat : r2 = Plo * (r2 / Plo) + r2 % Plo := (Nat.div_add_mod r2 Plo).symm
                    have hcast : (r2 : V) =
                        (Plo : V) * ((r2 / Plo : ℕ) : V) + ((r2 % Plo : ℕ) : V) := by
                      exact_mod_cast hnat
                    exact rem_eq_of_eq (nat_lt (Nat.mod_lt r2 (Nat.pow_pos hm_pos))) hcast
                  rw [← h2]; exact h1
                exact_mod_cast hV
              have hcfg1_b := hallR_b r2 hr2_mem
              simp only [hr2_mod_Plo, ↓reduceIte] at hcfg1_b
              refine ⟨?_, hwinL', hwinR'⟩
              rw [hL'mod, hr2_eq]
              exact inCfgList_of_mem (List.contains_iff_mem.mp hcfg1_b)
        · simp at hent
      · simp at hent
  -- At k = t, `NGramInvCfg` gives `π₁ (cfg t) < n`, contradicting `hrun.halted` (`π₁ (cfg t) = n`).
  have hinv_t := hinv_all t (le_refl t)
  obtain ⟨s0, lw0, rw0, hmem_cfg, hs_eq, _, _⟩ := mem_of_inCfgList hinv_t.1
  have hent := hall_b (s0, lw0, rw0) hmem_cfg
  simp only at hent
  split at hent
  · rename_i hs0_lt
    rcases hrun.halted with ⟨L, _, R, _, hc⟩
    rw [hc, pi₁_pair] at hs_eq
    exact nat_cast_ne (V := V) (Nat.ne_of_lt hs0_lt) hs_eq.symm
  · simp at hent

end Model

end BeaverFoundations
