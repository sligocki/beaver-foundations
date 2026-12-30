import Foundation.FirstOrder.Arithmetic.IOpen.Basic
import Foundation.FirstOrder.Arithmetic.IDelta.Basic

/-!
# General Busy Beaver Problem Statement: `BB(n) = k`

This file contains **only definitions** (no proofs or lemmas) so that an auditor
can inspect the entire formal problem statement for any `BB(n) = k` in one small,
self-contained file.

All first-order logic, provability (`⊢`), arithmetic theories (`𝗤`, `𝗜𝗢𝗽𝗲𝗻`, `𝗜𝚺₀`, `𝗘𝗔`,
`𝗜𝚺₁`, `𝗣𝗔`), pairing (`pairDef`, `pair₃Def`), and remainder (`remDef`) are imported
directly from `FormalizedFormalLogic/Foundation`.

## Encoding summary

- **Sequences (`betaDef`)**: Gödel's β-function `β(w, i) = π₁(w) mod (1 + (i + 1) * π₂(w))`.
- **Turing machines (`isTMDef n`)**: An `n`-state, 2-symbol Turing machine `m` is a
  β-encoded table of `2 * n` transitions indexed by `2 * s + r` (state `s < n`,
  read symbol `r < 2`). Each transition `tr < 1 + 4 * n` is either:
  - `0`: Halt (undefined transition), or
  - `1 + 4 * s' + 2 * dir + out`: write `out ∈ {0, 1}`, move `dir` (`0` = Left,
    `1` = Right), and transition to state `s' < n`.
- **Configurations**: A triple `⟪s, L, R⟫` (`pair₃Def`) where:
  - `s < n` is the current state (`0` = initial state `A`),
  - `R` encodes the tape at the head and to the right in binary (`R mod 2` is the
    symbol under the head),
  - `L` encodes the tape strictly to the left of the head in binary (`L mod 2` is
    the symbol one cell left of the head).
  The initial configuration is `⟪0, 0, 0⟫` (state `0`, all-`0` tape).
- **Halting time (`haltsAtDef n`)**: `m` halts at step `t` (`t ≥ 1`) iff there exists a
  valid trace `w` of `t - 1` non-halting steps starting from `⟪0, 0, 0⟫` whose final
  configuration has a halting (`tr = 0`) transition. This matches Radó's `BB(n)` and
  `Coq-BB5`'s `HaltsAtPlusOne` (so a machine that halts immediately has halting time `1`).
-/

namespace BeaverFoundations

open FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Gödel's β-function: `y = π₁(w) mod (1 + (i + 1) * π₂(w))`. -/
def betaDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “y w i. ∃ c <⁺ w, ∃ d <⁺ w, !pairDef w c d ∧ !remDef y c (1 + (i + 1) * d)”

/-- `m` encodes a valid `n`-state, 2-symbol Turing machine transition table of length `2 * n`,
    where each entry is `< 1 + 4 * n`. -/
def isTMDef (n : ℕ) : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “m. ∀ idx < ↑(2 * n), ∃ tr < ↑(1 + 4 * n), !betaDef tr m idx”

/-- Single-step tape update for binary half-tapes `(L, R) ↦ (L', R')` when writing `out < 2`
    and moving `dir` (`0` = Left, `1` = Right).
    - Left (`dir = 0`):  `L' = L / 2`, `R' = (L mod 2) + 2 * out + 4 * (R / 2)`
    - Right (`dir = 1`): `L' = 2 * L + out`, `R' = R / 2` -/
def tapeStepDef : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “dir out L R L' R'.
    (dir = 0 ∧
      ∃ l < 2, L = 2 * L' + l ∧
      ∃ r < 2, ∃ rhi <⁺ R, R = 2 * rhi + r ∧ R' = l + 2 * out + 4 * rhi) ∨
    (dir = 1 ∧
      L' = 2 * L + out ∧
      ∃ r < 2, R = 2 * R' + r)”

/-- Single non-halting step `c ↦ c'` of an `n`-state Turing machine `m`. -/
def stepDef (n : ℕ) : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “m c c'.
    ∃ s < ↑n, ∃ L <⁺ c, ∃ R <⁺ c, !pair₃Def c s L R ∧
    ∃ s' < ↑n, ∃ L' <⁺ c', ∃ R' <⁺ c', !pair₃Def c' s' L' R' ∧
    ∃ r < 2, ∃ rhi <⁺ R, R = 2 * rhi + r ∧
    ∃ dir < 2, ∃ out < 2,
      !betaDef (1 + 4 * s' + 2 * dir + out) m (2 * s + r) ∧
      !tapeStepDef dir out L R L' R'”

/-- Configuration `c` of an `n`-state Turing machine `m` triggers a halting transition (`tr = 0`). -/
def isHaltingDef (n : ℕ) : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “m c.
    ∃ s < ↑n, ∃ L <⁺ c, ∃ R <⁺ c, !pair₃Def c s L R ∧
    ∃ r < 2, ∃ rhi <⁺ R, R = 2 * rhi + r ∧
    !betaDef 0 m (2 * s + r)”

/-- `w` is a valid β-encoded trace of `steps` non-halting transitions of `m`
    starting from the initial configuration `⟪0, 0, 0⟫`. -/
def isValidTraceDef (n : ℕ) : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “m steps w.
    (∃ c0 <⁺ w, !betaDef c0 w 0 ∧ !pair₃Def c0 0 0 0) ∧
    (∀ i < steps, ∃ ci <⁺ w, ∃ ci1 <⁺ w,
      !betaDef ci w i ∧ !betaDef ci1 w (i + 1) ∧ !(stepDef n) m ci ci1)”

/-- Machine `m` halts at step `t` (`t ≥ 1`): after `t - 1` valid non-halting steps from
    the initial configuration, it reaches a configuration whose transition is Halt. -/
def haltsAtDef (n : ℕ) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “m t.
    ∃ steps < t, t = steps + 1 ∧
    ∃ w, !(isValidTraceDef n) m steps w ∧
      ∃ ct <⁺ w, !betaDef ct w steps ∧ !(isHaltingDef n) m ct”

/-- The first-order sentence asserting `BB(n) = k` in the language of arithmetic `ℒₒᵣ`:
    - Lower bound: some `n`-state 2-symbol TM halts at step `k`.
    - Upper bound: every `n`-state 2-symbol TM that halts at step `t` satisfies `t ≤ k`. -/
def BBStatement (n k : ℕ) : ArithmeticSentence :=
  “ (∃ m, !(isTMDef n) m ∧ !(haltsAtDef n) m ↑k) ∧
    (∀ m, !(isTMDef n) m → ∀ t, !(haltsAtDef n) m t → t ≤ ↑k) ”

/-- Theory `T` determines the value of `BB(n)` if there is some `k : ℕ`
    such that `T` proves `"BB(n) = k"`. -/
abbrev DeterminesBB (T : ArithmeticTheory) (n : ℕ) : Prop :=
  ∃ k : ℕ, T ⊢ BBStatement n k

end BeaverFoundations
