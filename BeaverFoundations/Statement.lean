import Foundation.FirstOrder.Arithmetic.IOpen.Basic
import Foundation.FirstOrder.Arithmetic.IDelta.Basic

/-!
# General Multi-Symbol Busy Beaver Problem Statement: `BB(n, m) = k`

This file contains **only definitions** (no proofs or lemmas) so that an auditor
can inspect the entire formal problem statement for any `BB(n, m) = k` in one small,
self-contained file.

All first-order logic, provability (`⊢`), arithmetic theories (`𝗤`, `𝗜𝗢𝗽𝗲𝗻`, `𝗜𝚺₀`, `𝗘𝗔`,
`𝗜𝚺₁`, `𝗣𝗔`), pairing (`pair₃Def`), and remainder (`remDef`) are imported directly from
`FormalizedFormalLogic/Foundation`.

## Encoding summary

- **Sequences (`betaDef`)**: Gödel's 4-argument β-function
  `β(c, d, i) = c mod (1 + (i + 1) * d)`.
- **States & symbols**: For an `n`-state, `m`-symbol Turing machine:
  - Active states are `0, 1, ..., n - 1` (`0` = initial state `A`), and `n` is the
    dedicated Halt state (`Z`).
  - Tape symbols are `0, 1, ..., m - 1` (`0` = blank symbol).
- **Turing machines (`isTMDef n m`)**: A machine `(mc, md)` is a β-encoded table of
  `n * m` transitions indexed by `m * s + r` (active state `s < n`, read symbol `r < m`).
  Each transition `tr` is a triple `⟪out, dir, s'⟫` (`pair₃Def`) with:
  - `out < m`: symbol written to the current tape cell,
  - `dir < 2`: head move direction (`0` = Left, `1` = Right),
  - `s' < n + 1`: next state (`s' = n` is Halt).
- **Configurations**: A triple `⟪s, L, R⟫` (`pair₃Def`) where:
  - `s ≤ n` is the current state,
  - `R` encodes the tape at the head and to the right in base `m` (`R mod m` is the
    symbol under the head),
  - `L` encodes the tape strictly to the left of the head in base `m` (`L mod m` is
    the symbol one cell left of the head).
  The initial configuration is `⟪0, 0, 0⟫` (state `0`, all-`0` tape).
- **Halting time (`haltsAtDef n m`)**: `(mc, md)` halts at step `t` iff there exists a
  valid trace `(wc, wd)` of `t` transitions starting from `⟪0, 0, 0⟫` whose `t`-th
  configuration is in the Halt state `n`. (No transition leaves state `n`.)
-/

namespace BeaverFoundations

open FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Gödel's β-function: `y = c mod (1 + (i + 1) * d)`. -/
def betaDef : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “y c d i. !remDef y c (1 + (i + 1) * d)”

/-- `(mc, md)` encodes a valid `n`-state, `m`-symbol Turing machine transition table of length
    `n * m`, where each entry is a triple `⟪out, dir, s'⟫` with `out < m`, `dir < 2`, `s' < n + 1`. -/
def isTMDef (n m : ℕ) : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “mc md. ∀ idx < ↑(n * m),
    ∃ tr <⁺ mc, !betaDef tr mc md idx ∧
    ∃ out < ↑m, ∃ dir < 2, ∃ s' < ↑(n + 1), !pair₃Def tr out dir s'”

/-- Single-step tape update for base-`m` half-tapes `(L, R) ↦ (L', R')` when writing `out < m`
    and moving `dir` (`0` = Left, `1` = Right).
    - Left (`dir = 0`):  `L' = L / m`, `R' = (L mod m) + m * out + m² * (R / m)`
    - Right (`dir = 1`): `L' = m * L + out`, `R' = R / m` -/
def tapeStepDef (m : ℕ) : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “dir out L R L' R'.
    (dir = 0 ∧
      ∃ l < ↑m, L = ↑m * L' + l ∧
      ∃ r < ↑m, ∃ rhi <⁺ R, R = ↑m * rhi + r ∧
      R' = l + ↑m * out + ↑(m * m) * rhi) ∨
    (dir = 1 ∧
      L' = ↑m * L + out ∧
      ∃ r < ↑m, R = ↑m * R' + r)”

/-- Single transition step `c ↦ c'` of an `n`-state, `m`-symbol Turing machine `(mc, md)`.
    Only active states `s < n` can step; the next state `s' < n + 1` may be the Halt state `n`. -/
def stepDef (n m : ℕ) : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “mc md c c'.
    ∃ s < ↑n, ∃ L <⁺ c, ∃ R <⁺ c, !pair₃Def c s L R ∧
    ∃ s' < ↑(n + 1), ∃ L' <⁺ c', ∃ R' <⁺ c', !pair₃Def c' s' L' R' ∧
    ∃ r < ↑m, ∃ rhi <⁺ R, R = ↑m * rhi + r ∧
    ∃ out < ↑m, ∃ dir < 2,
      ∃ tr <⁺ mc, !betaDef tr mc md (↑m * s + r) ∧ !pair₃Def tr out dir s' ∧
      !(tapeStepDef m) dir out L R L' R'”

/-- Configuration `c` is in the Halt state `n`. -/
def isHaltedDef (n : ℕ) : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “c. ∃ L <⁺ c, ∃ R <⁺ c, !pair₃Def c ↑n L R”

/-- `(wc, wd)` is a valid β-encoded trace of `t` transitions of `(mc, md)`
    starting from the initial configuration `⟪0, 0, 0⟫`. -/
def isValidTraceDef (n m : ℕ) : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “mc md t wc wd.
    (∃ c0 <⁺ wc, !betaDef c0 wc wd 0 ∧ !pair₃Def c0 0 0 0) ∧
    (∀ i < t, ∃ ci <⁺ wc, ∃ ci1 <⁺ wc,
      !betaDef ci wc wd i ∧ !betaDef ci1 wc wd (i + 1) ∧ !(stepDef n m) mc md ci ci1)”

/-- Machine `(mc, md)` halts at step `t`: there is a valid trace of `t` steps from
    the initial configuration ending in the Halt state `n`. -/
def haltsAtDef (n m : ℕ) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “mc md t.
    ∃ wc, ∃ wd, !(isValidTraceDef n m) mc md t wc wd ∧
      ∃ ct <⁺ wc, !betaDef ct wc wd t ∧ !(isHaltedDef n) ct”

/-- The first-order sentence asserting `BB(n, m) = k` in the language of arithmetic `ℒₒᵣ`:
    - Lower bound: some `n`-state, `m`-symbol TM halts at step `k`.
    - Upper bound: every `n`-state, `m`-symbol TM that halts at step `t` satisfies `t ≤ k`. -/
def BBStatement (n m k : ℕ) : ArithmeticSentence :=
  “ (∃ mc, ∃ md, !(isTMDef n m) mc md ∧ !(haltsAtDef n m) mc md ↑k) ∧
    (∀ mc, ∀ md, !(isTMDef n m) mc md → ∀ t, !(haltsAtDef n m) mc md t → t ≤ ↑k) ”

/-- Theory `T` determines the value of `BB(n, m)` if there is some `k : ℕ`
    such that `T` proves `"BB(n, m) = k"`. -/
abbrev DeterminesBB (T : ArithmeticTheory) (n m : ℕ) : Prop :=
  ∃ k : ℕ, T ⊢ BBStatement n m k

end BeaverFoundations
