/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8KernelOneRatio
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum.Prime

/-!
# The levels of the uniform resolution of case (R) of the kernel K1

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the arithmetic of the uniform resolution near `P_W` of case (R) of the kernel K1: the level shift of the toric stage, the reduction of the exponent pairs, the table of the crossing models, the residues mod 15, and the sums of rays of the post-fixes. The sources are Sections 12 and 13 of the research note on Core R of the kernel K1, in the form that the referee reports on Sections 12 and 13 approve.

The rays are triples `(a, b, c)` of weights on `(y, w, z)`. The level shift is `T(a, b, c) = (a + 2c, b + 3c, c)`. The cusp plane is `2b = 3a`. For a ray `ρ`, the `A`-exponent is `α(N, ρ) = Nc - vf(N, ρ)` and the `B`-exponent is `β(N, ρ) = 5b - vf(N, ρ)`, with `vf` and `bexp` of `T8KernelOneRatio`.

## Main definitions and results

* `vf_shift`, `bexp_shift`, `alpha_shift`: Lemma 12.1 of the note. The values at `T^j ρ` for the exponent `N` are the values at `ρ` for `N - 12j`, plus `12jc` for `vf` and `3jc` for `β`.
* `vf_level_zero`: the values of `vf` at the rays `E1_0, E2_0, E3_0, C_0, E7_0, E8_0, E9_0` of level `0`.
* `alpha_cusp`, `bexp_cusp_of_eq`, `bexp_transition`, `G3_transition`: the exponents on the cusp plane, and at a transition end with the fix of the referee.
* `alpha_mu`, `alpha_E3`, `alpha_E9`, `bexp_mu`, `bexp_E3`, `bexp_E9`: the exponents of Section 12.2 at the cusp rays `μ_j`, `E3_j` and `E9_j`.
* `red`, `red_of_le`, `red_of_lt`, `red_add`: Lemma 12.4. The reduction subtracts `2` from both entries while both are at least `2`. The closed form depends only on `α - β` and the parities.
* `redD`, `side`, `red_eq_side`: the closed form of `red` as a function of `d = α - β` and the two parities.
* `C1`, `C2`, `C3`, `crossing_C1`, `crossing_C2`, `crossing_C3`: Lemma 12.9. At a regular level `j`, the minimal models of the three crossings depend only on `D = p - 15j`.
* `table_neg`, `table_large`, `table_band`: the table of Section 12.5, for `D ≤ -4`, for `D ≥ 19`, and the rows of the band `-2 ≤ D ≤ 17`.
* `level_mod`, `isCoprime_level`, `band_cover`, `band_good_iff`, `band_post_iff`: the residues. `D ≡ p mod 15`, `gcd(D, 15) = 1`, and the band entries of the two classes `{1, 7, 8, 11, 13}` and `{2, 4, 14}` mod 15.
* `prime_mod_fifteen`, `twenty_nine_le`, `fifty_nine_le`: every prime `p ≥ 7` is in one of the two classes, and a prime `p ≡ 14 mod 15` is at least `29`, and at least `59` if `p ≥ 37`.
* `base_ez`, `base_r5`, `base_r7`, `base_r11`, `K_eq`, `M_eq`: the base crossings of Section 12.5 and the base plans.
* `N2_sums`, `N4_sums`, `N14_sums`, `N17_sums`: the sums of rays of the post-fixes of Section 13.3, with the names `N2`, `N4`, `N14`, `N17` of the referee.

## The corrections of the referees

* The referee of Section 12 (item H4) shows that a transition end is a ray on the cusp plane with `α < 0`, and that its `B`-exponent is `3k + γ`, not `3k`. Here `bexp_transition` states the corrected value, and `G3_transition` checks the example `G_3` of the referee for `p = 43`.
* The referee of Section 13 (item 1e) asks to rename the new post-fixes `F2, F4, F14, F17` of Section 13.3 to `N2, N4, N14, N17`, because Section 12 already uses `F2` for a pre-fix. This file uses the new names.
* The referee of Section 13 asks to change the wording that suggests that checks at a few primes prove every prime. Here the residue argument is a proof for every prime: `prime_mod_fifteen` covers every prime `p ≥ 7`, and `fifty_nine_le` gives the bound `p ≥ 59` for the post-fix `N14` when `p ≥ 37`.

## References

* The research note on Core R of the kernel K1, Sections 12.1 to 12.5 (Lemmas 12.1, 12.4 and 12.9 and the table of Section 12.5), Section 13.3 and Section 13.5.
* The referee reports on Sections 12 and 13 of that note.
* The handbook, Volume 9, Section 12.16, items 12.16.68 to 12.16.81, and Section 12.22.
-/

namespace Singularity.T8KernelOneLevels

open Singularity.T8KernelOneRatio

/-! ### The level shift (Lemma 12.1) -/

/-- The `A`-exponent `α(N, ρ) = Nc - vf(N, ρ)` of the divisor `E_ρ` (Section 12.2 of the note). -/
def alpha (N a b c : ℤ) : ℤ := N * c - vf N a b c

/-- **Lemma 12.1 of the note, the value of `f_0`.** `vf(N, T^j ρ) = vf(N - 12j, ρ) + 12jc`, with `T^j(a, b, c) = (a + 2jc, b + 3jc, c)`. -/
theorem vf_shift (N a b c j : ℤ) :
    vf N (a + 2 * j * c) (b + 3 * j * c) c = vf (N - 12 * j) a b c + 12 * j * c := by
  unfold vf
  have e1 : N * c = (N - 12 * j) * c + 12 * j * c := by ring
  have e2 : 4 * (b + 3 * j * c) = 4 * b + 12 * j * c := by ring
  have e3 : 2 * (b + 3 * j * c) + 3 * (a + 2 * j * c) = 2 * b + 3 * a + 12 * j * c := by ring
  have e4 : 6 * (a + 2 * j * c) = 6 * a + 12 * j * c := by ring
  rw [e1, e2, e3, e4, min_add_add_right, min_add_add_right, min_add_add_right]

/-- **Lemma 12.1 of the note, the `B`-exponent.** `β(N, T^j ρ) = β(N - 12j, ρ) + 3jc`. -/
theorem bexp_shift (N a b c j : ℤ) :
    bexp N (a + 2 * j * c) (b + 3 * j * c) c = bexp (N - 12 * j) a b c + 3 * j * c := by
  unfold bexp
  rw [vf_shift]
  ring

/-- **Lemma 12.1 of the note, the `A`-exponent.** `α(N, T^j ρ) = α(N - 12j, ρ)`. So the `A`-exponents at level `j` for `p` are the `A`-exponents at level `0` for `p - 12j`. -/
theorem alpha_shift (N a b c j : ℤ) :
    alpha N (a + 2 * j * c) (b + 3 * j * c) c = alpha (N - 12 * j) a b c := by
  unfold alpha
  rw [vf_shift]
  ring

/-- The values of `vf` at the rays of level `0`: `E1_0 = (1, 1, 1)`, `E2_0 = (1, 2, 1)`, `E3_0 = (2, 3, 2)`, `C_0 = (2, 2, 1)`, `E7_0 = (2, 3, 1)`, `E8_0 = (3, 4, 2)` and `E9_0 = (4, 6, 3)`. They are `4, 6, 12, 8, 12, 16, 24`, so the `A`-exponents are `N - 4, N - 6, 2N - 12, N - 8, N - 12, 2N - 16, 3N - 24`. -/
theorem vf_level_zero {N : ℤ} (hN : 12 ≤ N) :
    vf N 1 1 1 = 4 ∧ vf N 1 2 1 = 6 ∧ vf N 2 3 2 = 12 ∧ vf N 2 2 1 = 8 ∧ vf N 2 3 1 = 12 ∧
      vf N 3 4 2 = 16 ∧ vf N 4 6 3 = 24 := by
  simp only [vf, min_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- The `A`-exponent at a ray `(a, b, c) = (2k, 3k, c)` of the cusp plane with `12k ≤ Nc` is `Nc - 12k`. -/
theorem alpha_cusp {N a b c k : ℤ} (ha : a = 2 * k) (hb : b = 3 * k) (h : 12 * k ≤ N * c) :
    alpha N a b c = N * c - 12 * k := by
  subst ha hb
  unfold alpha
  rw [vf_cusp, min_eq_right h]

/-- The `B`-exponent at a ray `(2k, 3k, c)` of the cusp plane with `12k ≤ Nc` is `3k`. -/
theorem bexp_cusp_of_eq {N a b c k : ℤ} (ha : a = 2 * k) (hb : b = 3 * k) (h : 12 * k ≤ N * c) :
    bexp N a b c = 3 * k := by
  subst ha hb
  exact bexp_cusp h

/-- **The fix of the referee of Section 12 (item H4) to Lemma 12.3, part 3.** A transition end is a ray `(2k, 3k, c)` on the cusp plane with `Nc < 12k`. There the strip is `z^N`, so the `A`-exponent is `0`, and the `B`-exponent is `β' = 3k + γ` with `γ = 12k - Nc ≥ 1`, not `3k`. -/
theorem bexp_transition {N k c : ℤ} (h : N * c < 12 * k) :
    alpha N (2 * k) (3 * k) c = 0 ∧ bexp N (2 * k) (3 * k) c = 3 * k + (12 * k - N * c) := by
  unfold alpha bexp
  rw [vf_cusp, min_eq_left h.le]
  constructor <;> ring

/-- **The example of the referee of Section 12 (item H4).** For `p = 43`, the ray `G_3 = (36, 54, 5) = (2 · 18, 3 · 18, 5)` is a transition end with `γ = 12 · 18 - 43 · 5 = 1`, and `β' = 55`. -/
theorem G3_transition :
    alpha 43 (2 * 18) (3 * 18) 5 = 0 ∧ bexp 43 (2 * 18) (3 * 18) 5 = 3 * 18 + 1 := by
  have h := bexp_transition (N := 43) (k := 18) (c := 5) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The value of `f_0` at the cusp ray `μ_j = (2j, 3j, 1)`, for `p ≥ 12j`. -/
theorem alpha_mu {p j : ℤ} (h : 12 * j ≤ p) : alpha p (2 * j) (3 * j) 1 = p - 12 * j := by
  unfold alpha
  rw [vf_cusp, min_eq_right (by omega)]
  ring

/-- The `B`-exponent at `μ_j` is `3j`. -/
theorem bexp_mu {p j : ℤ} (h : 12 * j ≤ p) : bexp p (2 * j) (3 * j) 1 = 3 * j :=
  bexp_cusp (by omega)

/-- The `A`-exponent at `E3_j = (4j + 2, 6j + 3, 2)` is `2p - 24j - 12`, for `p ≥ 12j + 6`. -/
theorem alpha_E3 {p j : ℤ} (h : 12 * j + 6 ≤ p) :
    alpha p (4 * j + 2) (6 * j + 3) 2 = 2 * p - 24 * j - 12 := by
  unfold alpha vf
  simp only [min_def]
  split_ifs <;> omega

/-- The `B`-exponent at `E3_j` is `6j + 3`. -/
theorem bexp_E3 {p j : ℤ} (h : 12 * j + 6 ≤ p) : bexp p (4 * j + 2) (6 * j + 3) 2 = 6 * j + 3 := by
  unfold bexp vf
  simp only [min_def]
  split_ifs <;> omega

/-- The `A`-exponent at `E9_j = (6j + 4, 9j + 6, 3)` is `3p - 36j - 24`, for `p ≥ 12j + 8`. -/
theorem alpha_E9 {p j : ℤ} (h : 12 * j + 8 ≤ p) :
    alpha p (6 * j + 4) (9 * j + 6) 3 = 3 * p - 36 * j - 24 := by
  unfold alpha vf
  simp only [min_def]
  split_ifs <;> omega

/-- The `B`-exponent at `E9_j` is `9j + 6`. -/
theorem bexp_E9 {p j : ℤ} (h : 12 * j + 8 ≤ p) : bexp p (6 * j + 4) (9 * j + 6) 3 = 9 * j + 6 := by
  unfold bexp vf
  simp only [min_def]
  split_ifs <;> omega

/-- The cusp rays `μ_j`, `E3_j` and `E9_j` are on the cusp plane `2b = 3a`, and `T(μ_j) = μ_{j+1}`. -/
theorem cusp_rays (j : ℤ) :
    2 * (3 * j) = 3 * (2 * j) ∧ 2 * (6 * j + 3) = 3 * (4 * j + 2) ∧
      2 * (9 * j + 6) = 3 * (6 * j + 4) ∧
      (2 * j + 2 * 1 * 1, 3 * j + 3 * 1 * 1) = (2 * (j + 1), 3 * (j + 1)) := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  simp only [Prod.mk.injEq]
  constructor <;> ring

/-! ### The reduction (Lemma 12.4) -/

/-- The reduction of an exponent pair `(x, u)`: subtract `2` from both entries while both are at least `2`. This is the effect of the `m = 2` steps of Lemma 12.4 of the note. -/
def red (x u : ℕ) : ℕ × ℕ :=
  if 2 ≤ x ∧ 2 ≤ u then red (x - 2) (u - 2) else (x, u)
termination_by x
decreasing_by omega

/-- **Lemma 12.4 of the note, the case `u ≤ x`.** `red(x, u) = (x - u + (u mod 2), u mod 2)`. -/
theorem red_of_le (x : ℕ) : ∀ u : ℕ, u ≤ x → red x u = (x - u + u % 2, u % 2) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro u h
    rw [red]
    split_ifs with h2
    · rw [ih (x - 2) (by omega) (u - 2) (by omega)]
      simp only [Prod.mk.injEq]
      omega
    · simp only [Prod.mk.injEq]
      omega

/-- **Lemma 12.4 of the note, the case `x < u`.** `red(x, u) = (x mod 2, u - x + (x mod 2))`. -/
theorem red_of_lt (x : ℕ) : ∀ u : ℕ, x < u → red x u = (x % 2, u - x + x % 2) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro u h
    rw [red]
    split_ifs with h2
    · rw [ih (x - 2) (by omega) (u - 2) (by omega)]
      simp only [Prod.mk.injEq]
      omega
    · simp only [Prod.mk.injEq]
      omega

/-- The reduction does not change if `2k` is added to both entries. -/
theorem red_add (x u k : ℕ) : red (x + 2 * k) (u + 2 * k) = red x u := by
  rcases Nat.lt_or_ge x u with h | h
  · rw [red_of_lt _ _ (by omega), red_of_lt _ _ h]
    simp only [Prod.mk.injEq]
    omega
  · rw [red_of_le _ _ (by omega), red_of_le _ _ h]
    simp only [Prod.mk.injEq]
    omega

/-- The closed form of the reduction, as a function of `d = α - β` and the parities `aPar = α mod 2` and `bPar = β mod 2`. -/
def redD (d aPar bPar : ℤ) : ℤ × ℤ := if 0 ≤ d then (d + bPar, bPar) else (aPar, -d + aPar)

/-- The reduced side of the exponent pair `(α, β)`. -/
def side (α β : ℤ) : ℤ × ℤ := redD (α - β) (α % 2) (β % 2)

/-- **Lemma 12.4 of the note.** The reduction of `(x, u)` is `side x u`. So it depends only on `x - u` and the parities of `x` and `u`. -/
theorem red_eq_side (x u : ℕ) :
    ((red x u).1 : ℤ) = (side x u).1 ∧ ((red x u).2 : ℤ) = (side x u).2 := by
  unfold side redD
  rcases Nat.lt_or_ge x u with h | h
  · rw [red_of_lt _ _ h]
    simp only [show ¬ (0 : ℤ) ≤ (x : ℤ) - (u : ℤ) by omega, ↓reduceIte]
    constructor <;> omega
  · rw [red_of_le _ _ h]
    simp only [show (0 : ℤ) ≤ (x : ℤ) - (u : ℤ) by omega, ↓reduceIte]
    constructor <;> omega

/-! ### The crossings of a regular level (Lemma 12.9) -/

/-- The parity of the level `j`, as a function of `D = p - 15j` for odd `p`: `j ≡ D + 1 mod 2`. -/
def jpar (D : ℤ) : ℤ := (D + 1) % 2

/-- The minimal model of the crossing `C1 = (μ_j, E3_j)`, as a function of `D`. -/
def C1 (D : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := (redD D 1 (jpar D), redD (2 * D - 15) 0 1)

/-- The minimal model of the crossing `C2 = (E3_j, E9_j)`, as a function of `D`. -/
def C2 (D : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := (redD (2 * D - 15) 0 1, redD (3 * D - 30) 1 (jpar D))

/-- The minimal model of the crossing `C3 = (E9_j, μ_{j+1})`, as a function of `D`. -/
def C3 (D : ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := (redD (3 * D - 30) 1 (jpar D), redD (D - 15) 1 (1 - jpar D))

/-- **Lemma 12.9 of the note, the crossing `C1`.** For odd `p` and `p ≥ 12j + 6`, the reduced sides of `μ_j` and `E3_j` are `C1(p - 15j)`. -/
theorem crossing_C1 {p j : ℤ} (hp : p % 2 = 1) (h : 12 * j + 6 ≤ p) :
    (side (alpha p (2 * j) (3 * j) 1) (bexp p (2 * j) (3 * j) 1),
      side (alpha p (4 * j + 2) (6 * j + 3) 2) (bexp p (4 * j + 2) (6 * j + 3) 2)) =
      C1 (p - 15 * j) := by
  rw [alpha_mu (by omega), bexp_mu (by omega), alpha_E3 h, bexp_E3 h]
  simp only [side, C1, redD, jpar]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- **Lemma 12.9 of the note, the crossing `C2`.** For odd `p` and `p ≥ 12j + 8`, the reduced sides of `E3_j` and `E9_j` are `C2(p - 15j)`. -/
theorem crossing_C2 {p j : ℤ} (hp : p % 2 = 1) (h : 12 * j + 8 ≤ p) :
    (side (alpha p (4 * j + 2) (6 * j + 3) 2) (bexp p (4 * j + 2) (6 * j + 3) 2),
      side (alpha p (6 * j + 4) (9 * j + 6) 3) (bexp p (6 * j + 4) (9 * j + 6) 3)) =
      C2 (p - 15 * j) := by
  rw [alpha_E3 (by omega), bexp_E3 (by omega), alpha_E9 h, bexp_E9 h]
  simp only [side, C2, redD, jpar]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- **Lemma 12.9 of the note, the crossing `C3`.** For odd `p` and `p ≥ 12j + 12`, the reduced sides of `E9_j` and `μ_{j+1}` are `C3(p - 15j)`. -/
theorem crossing_C3 {p j : ℤ} (hp : p % 2 = 1) (h : 12 * j + 12 ≤ p) :
    (side (alpha p (6 * j + 4) (9 * j + 6) 3) (bexp p (6 * j + 4) (9 * j + 6) 3),
      side (alpha p (2 * (j + 1)) (3 * (j + 1)) 1) (bexp p (2 * (j + 1)) (3 * (j + 1)) 1)) =
      C3 (p - 15 * j) := by
  rw [alpha_E9 (by omega), bexp_E9 (by omega), alpha_mu (by omega), bexp_mu (by omega)]
  simp only [side, C3, redD, jpar]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-! ### The table of Section 12.5 -/

/-- **The table of Section 12.5, the rows `D ≤ -4`.** `C1 = (1, 1 - D, 0, 15 - 2D)`, `C2 = (0, 15 - 2D, 1, 31 - 3D)` and `C3 = (1, 31 - 3D, 1, 16 - D)`. -/
theorem table_neg {D : ℤ} (hD : D ≤ -4) :
    C1 D = ((1, 1 - D), (0, 15 - 2 * D)) ∧ C2 D = ((0, 15 - 2 * D), (1, 31 - 3 * D)) ∧
      C3 D = ((1, 31 - 3 * D), (1, 16 - D)) := by
  have h1 : ¬ (0 : ℤ) ≤ D := by omega
  have h2 : ¬ (0 : ℤ) ≤ 2 * D - 15 := by omega
  have h3 : ¬ (0 : ℤ) ≤ 3 * D - 30 := by omega
  have h4 : ¬ (0 : ℤ) ≤ D - 15 := by omega
  simp only [C1, C2, C3, redD, h1, h2, h3, h4, ↓reduceIte, Prod.mk.injEq, true_and]
  omega

/-- A side `(x, u)` is in state `B0` or `B1` with `x ≥ 4`. -/
def BigB (s : ℤ × ℤ) : Prop := 4 ≤ s.1 ∧ (s.2 = 0 ∨ s.2 = 1)

/-- **The table of Section 12.5, the rows `D ≥ 19`.** All six sides are in state `B0` or `B1`, with the `x` entry at least `4`. -/
theorem table_large {D : ℤ} (hD : 19 ≤ D) :
    BigB (C1 D).1 ∧ BigB (C1 D).2 ∧ BigB (C2 D).1 ∧ BigB (C2 D).2 ∧ BigB (C3 D).1 ∧
      BigB (C3 D).2 := by
  simp only [BigB, C1, C2, C3, redD, jpar]
  split_ifs <;> omega

/-- **The table of Section 12.5, the band `-2 ≤ D ≤ 17`.** The rows `D = -2, -1, 1, 2, 4, 7, 8, 11, 13, 14, 16`. The open entries of Section 12 are `C1` for `D = 2` and `D = 4` and `C3` for `D = 14`; Section 13 closes them with the post-fixes `N2`, `N4` and `N14`. -/
theorem table_band :
    C1 (-2) = ((1, 3), (0, 19)) ∧ C2 (-2) = ((0, 19), (1, 37)) ∧ C3 (-2) = ((1, 37), (1, 18)) ∧
    C1 (-1) = ((1, 2), (0, 17)) ∧ C2 (-1) = ((0, 17), (1, 34)) ∧ C3 (-1) = ((1, 34), (1, 17)) ∧
    C1 1 = ((1, 0), (0, 13)) ∧ C2 1 = ((0, 13), (1, 28)) ∧ C3 1 = ((1, 28), (1, 15)) ∧
    C1 2 = ((3, 1), (0, 11)) ∧ C2 2 = ((0, 11), (1, 25)) ∧ C3 2 = ((1, 25), (1, 14)) ∧
    C1 4 = ((5, 1), (0, 7)) ∧ C2 4 = ((0, 7), (1, 19)) ∧ C3 4 = ((1, 19), (1, 12)) ∧
    C1 7 = ((7, 0), (0, 1)) ∧ C2 7 = ((0, 1), (1, 10)) ∧ C3 7 = ((1, 10), (1, 9)) ∧
    C1 8 = ((9, 1), (2, 1)) ∧ C2 8 = ((2, 1), (1, 7)) ∧ C3 8 = ((1, 7), (1, 8)) ∧
    C1 11 = ((11, 0), (8, 1)) ∧ C2 11 = ((8, 1), (3, 0)) ∧ C3 11 = ((3, 0), (1, 5)) ∧
    C1 13 = ((13, 0), (12, 1)) ∧ C2 13 = ((12, 1), (9, 0)) ∧ C3 13 = ((9, 0), (1, 3)) ∧
    C1 14 = ((15, 1), (14, 1)) ∧ C2 14 = ((14, 1), (13, 1)) ∧ C3 14 = ((13, 1), (1, 2)) ∧
    C1 16 = ((17, 1), (18, 1)) ∧ C2 16 = ((18, 1), (19, 1)) ∧ C3 16 = ((19, 1), (1, 0)) := by
  norm_num [C1, C2, C3, redD, jpar]

/-! ### The residues mod 15 -/

/-- **Lemma 12.9 of the note, the residue.** `D = p - 15j ≡ p mod 15`. -/
theorem level_mod (p j : ℤ) : (p - 15 * j) % 15 = p % 15 := by
  omega

/-- A prime `p ≥ 7` is prime to `15`. -/
theorem coprime_fifteen {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : Nat.Coprime p 15 := by
  have h3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).2 (by omega)
  have h5 : Nat.Coprime p 5 := (Nat.coprime_primes hp Nat.prime_five).2 (by omega)
  simpa using Nat.Coprime.mul_right h3 h5

/-- **Lemma 12.9 of the note, the gcd.** For a prime `p ≥ 7`, `gcd(D, 15) = 1` for `D = p - 15j`. -/
theorem isCoprime_level {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (j : ℤ) :
    IsCoprime ((p : ℤ) - 15 * j) 15 := by
  have h : IsCoprime (p : ℤ) 15 := by
    simpa using Nat.isCoprime_iff_coprime.2 (coprime_fifteen hp h7)
  have := h.add_mul_left_left (-j)
  rwa [show (p : ℤ) + 15 * -j = p - 15 * j by ring] at this

/-- **The residue classes of Theorem 13.5 of the note.** Every prime `p ≥ 7` is in the class `{1, 7, 8, 11, 13}` mod 15 (Theorem 12.11) or in the class `{2, 4, 14}` mod 15 (Theorem 13.5). -/
theorem prime_mod_fifteen {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    (p % 15 = 1 ∨ p % 15 = 7 ∨ p % 15 = 8 ∨ p % 15 = 11 ∨ p % 15 = 13) ∨
      (p % 15 = 2 ∨ p % 15 = 4 ∨ p % 15 = 14) := by
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h5 : p % 5 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

/-- A prime `p ≡ 14 mod 15` is at least `29`. -/
theorem twenty_nine_le {p : ℕ} (hp : p.Prime) (h : p % 15 = 14) : 29 ≤ p := by
  by_contra hlt
  have h14 : p = 14 := by omega
  subst h14
  norm_num at hp

/-- **Theorem 13.5 of the note, the bound for `N14`.** A prime `p ≡ 14 mod 15` with `p ≥ 37` is at least `59`. -/
theorem fifty_nine_le {p : ℕ} (hp : p.Prime) (h : p % 15 = 14) (h37 : 37 ≤ p) : 59 ≤ p := by
  by_contra hlt
  have h44 : p = 44 := by omega
  subst h44
  norm_num at hp

/-- **Theorem 13.5 of the note, the band of the good class.** For `-2 ≤ D ≤ 17`, `D mod 15 ∈ {1, 7, 8, 11, 13}` if and only if `D ∈ {-2, 1, 7, 8, 11, 13, 16}`. -/
theorem band_good_iff {D : ℤ} (h1 : -2 ≤ D) (h2 : D ≤ 17) :
    (D % 15 = 1 ∨ D % 15 = 7 ∨ D % 15 = 8 ∨ D % 15 = 11 ∨ D % 15 = 13) ↔
      (D = -2 ∨ D = 1 ∨ D = 7 ∨ D = 8 ∨ D = 11 ∨ D = 13 ∨ D = 16) := by
  omega

/-- **Theorem 13.5 of the note, the band of the class of the post-fixes.** For `-2 ≤ D ≤ 17`, `D mod 15 ∈ {2, 4, 14}` if and only if `D ∈ {-1, 2, 4, 14, 17}`. -/
theorem band_post_iff {D : ℤ} (h1 : -2 ≤ D) (h2 : D ≤ 17) :
    (D % 15 = 2 ∨ D % 15 = 4 ∨ D % 15 = 14) ↔ (D = -1 ∨ D = 2 ∨ D = 4 ∨ D = 14 ∨ D = 17) := by
  omega

/-- **The cover of Section 12.5.** If `D` is prime to `15` (in the form `D mod 15` is a unit mod 15), then `D ≤ -4`, or `D ≥ 19`, or `D` is a row of the band. So the three parts of the table cover every regular level. -/
theorem band_cover {D : ℤ}
    (h : D % 15 = 1 ∨ D % 15 = 2 ∨ D % 15 = 4 ∨ D % 15 = 7 ∨ D % 15 = 8 ∨ D % 15 = 11 ∨
      D % 15 = 13 ∨ D % 15 = 14) :
    D ≤ -4 ∨ 19 ≤ D ∨ D = -2 ∨ D = -1 ∨ D = 1 ∨ D = 2 ∨ D = 4 ∨ D = 7 ∨ D = 8 ∨ D = 11 ∨
      D = 13 ∨ D = 14 ∨ D = 16 ∨ D = 17 := by
  omega

/-! ### The base crossings and the base plans -/

/-- **The `ez` crossing of Section 12.5.** For `p ≥ 7`, the side of `E3_0 = (2, 3, 2)` reduces to `(2p - 14, 1)`, and the side of `ez = (0, 0, 1)` is `(p, 0)`. -/
theorem base_ez {p : ℤ} (hp : 7 ≤ p) :
    side (alpha p 2 3 2) (bexp p 2 3 2) = (2 * p - 14, 1) ∧
      side (alpha p 0 0 1) (bexp p 0 0 1) = (p, 0) := by
  rw [alpha_cusp (k := 1) (by norm_num) (by norm_num) (by omega),
    bexp_cusp_of_eq (k := 1) (by norm_num) (by norm_num) (by omega),
    alpha_cusp (k := 0) (by norm_num) (by norm_num) (by omega),
    bexp_cusp_of_eq (k := 0) (by norm_num) (by norm_num) (by omega)]
  simp only [side, redD]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- The ray `K_q = E1_q + μ_q + E2_q = (6q + 2, 9q + 3, 3)` of the base plan for `r = 5`. -/
theorem K_eq (q : ℤ) :
    (2 * q + 1) + 2 * q + (2 * q + 1) = 6 * q + 2 ∧ (3 * q + 1) + 3 * q + (3 * q + 2) = 9 * q + 3 ∧
      (1 : ℤ) + 1 + 1 = 3 := by
  refine ⟨by ring, by ring, by norm_num⟩

/-- The ray `M_q = K_q + E3_q = (10q + 4, 15q + 6, 5)` of the base plan for `r = 5`. -/
theorem M_eq (q : ℤ) :
    (6 * q + 2) + (4 * q + 2) = 10 * q + 4 ∧ (9 * q + 3) + (6 * q + 3) = 15 * q + 6 ∧
      (3 : ℤ) + 2 = 5 := by
  refine ⟨by ring, by ring, by norm_num⟩

/-- **The base crossings for `r = 5`.** For `p = 12q + 5` and `q ≥ 2`, the sides of `μ_q`, `K_q` and `M_q` reduce to `(1, 3q - 4)`, `(1, 9q + 1)` and `(1, 15q + 6)`. -/
theorem base_r5 {q : ℤ} (hq : 2 ≤ q) :
    side (alpha (12 * q + 5) (2 * q) (3 * q) 1) (bexp (12 * q + 5) (2 * q) (3 * q) 1) =
        (1, 3 * q - 4) ∧
      side (alpha (12 * q + 5) (6 * q + 2) (9 * q + 3) 3)
          (bexp (12 * q + 5) (6 * q + 2) (9 * q + 3) 3) = (1, 9 * q + 1) ∧
      side (alpha (12 * q + 5) (10 * q + 4) (15 * q + 6) 5)
          (bexp (12 * q + 5) (10 * q + 4) (15 * q + 6) 5) = (1, 15 * q + 6) := by
  rw [alpha_cusp (k := q) rfl rfl (by omega), bexp_cusp_of_eq (k := q) rfl rfl (by omega),
    alpha_cusp (k := 3 * q + 1) (by ring) (by ring) (by omega),
    bexp_cusp_of_eq (k := 3 * q + 1) (by ring) (by ring) (by omega),
    alpha_cusp (k := 5 * q + 2) (by ring) (by ring) (by omega),
    bexp_cusp_of_eq (k := 5 * q + 2) (by ring) (by ring) (by omega)]
  simp only [side, redD]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- **The base crossing for `r = 7`.** For `p = 12q + 7` and `q ≥ 3`, the sides of `μ_q` and `E3_q` reduce to `(1, 3q - 6)` and `(0, 6q + 1)`. -/
theorem base_r7 {q : ℤ} (hq : 3 ≤ q) :
    side (alpha (12 * q + 7) (2 * q) (3 * q) 1) (bexp (12 * q + 7) (2 * q) (3 * q) 1) =
        (1, 3 * q - 6) ∧
      side (alpha (12 * q + 7) (4 * q + 2) (6 * q + 3) 2)
          (bexp (12 * q + 7) (4 * q + 2) (6 * q + 3) 2) = (0, 6 * q + 1) := by
  rw [alpha_cusp (k := q) rfl rfl (by omega), bexp_cusp_of_eq (k := q) rfl rfl (by omega),
    alpha_cusp (k := 2 * q + 1) (by ring) (by ring) (by omega),
    bexp_cusp_of_eq (k := 2 * q + 1) (by ring) (by ring) (by omega)]
  simp only [side, redD]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- **The base crossings for `r = 11`.** For `p = 12q + 11`, the level `q` has `D = p - 15q = 11 - 3q`. For example `p = 47` gives `D = 2`. -/
theorem base_r11 (q : ℤ) : 12 * q + 11 - 15 * q = 11 - 3 * q ∧ (47 : ℤ) - 15 * 3 = 2 := by
  constructor <;> ring

/-- The base plans for `p = 41` and `p = 43` of the note: `K_3 = (20, 30, 3)`, `M_3 = K_3 + E3_3 = (34, 51, 5)`, `N_3 = E1_3 + E3_3 = (21, 31, 3)`, `G_3 = E3_3 + E9_3 = (36, 54, 5)` and `H_3 = E3_3 + E8_3 = (29, 43, 4)`, with `E1_3 = (7, 10, 1)`, `μ_3 = (6, 9, 1)`, `E2_3 = (7, 11, 1)`, `E3_3 = (14, 21, 2)`, `E8_3 = (15, 22, 2)` and `E9_3 = (22, 33, 3)`. -/
theorem base_plans :
    ((7, 10, 1) + (6, 9, 1) + (7, 11, 1) : ℤ × ℤ × ℤ) = (20, 30, 3) ∧
      ((20, 30, 3) + (14, 21, 2) : ℤ × ℤ × ℤ) = (34, 51, 5) ∧
      ((7, 10, 1) + (14, 21, 2) : ℤ × ℤ × ℤ) = (21, 31, 3) ∧
      ((14, 21, 2) + (22, 33, 3) : ℤ × ℤ × ℤ) = (36, 54, 5) ∧
      ((14, 21, 2) + (15, 22, 2) : ℤ × ℤ × ℤ) = (29, 43, 4) := by
  decide

/-! ### The post-fixes of Section 13.3 -/

/-- The ray `ET = (1, 0, 0)` of the local fan. -/
def ET : ℕ × ℕ × ℕ := (1, 0, 0)

/-- The ray `ET2 = (0, 1, 0)` of the local fan. -/
def ET2 : ℕ × ℕ × ℕ := (0, 1, 0)

/-- The ray `ES = (0, 0, 1)` of the local fan. -/
def ES : ℕ × ℕ × ℕ := (0, 0, 1)

/-- **The post-fix `N2` of Section 13.3** (named `F2` in the note), for `(3, 1, 0, 11)`. For each of the nine centers, the new ray is the sum of the rays of the center. -/
theorem N2_sums :
    ES + ET2 + (1, 0, 1) = (1, 1, 2) ∧ (1, 0, 1) + (1, 1, 2) = ((2, 1, 3) : ℕ × ℕ × ℕ) ∧
      ES + (1, 0, 1) + (2, 1, 3) = (3, 1, 5) ∧ (1, 0, 1) + (3, 1, 5) = ((4, 1, 6) : ℕ × ℕ × ℕ) ∧
      ES + (1, 0, 1) + (4, 1, 6) = (5, 1, 8) ∧ (1, 0, 1) + (5, 1, 8) = ((6, 1, 9) : ℕ × ℕ × ℕ) ∧
      (4, 1, 6) + (6, 1, 9) = ((10, 2, 15) : ℕ × ℕ × ℕ) ∧
      (6, 1, 9) + (10, 2, 15) = ((16, 3, 24) : ℕ × ℕ × ℕ) ∧
      (6, 1, 9) + (16, 3, 24) = ((22, 4, 33) : ℕ × ℕ × ℕ) := by
  decide

/-- **The post-fix `N4` of Section 13.3** (named `F4` in the note), for `(5, 1, 0, 7)`. For each of the ten centers, the new ray is the sum of the rays of the center. -/
theorem N4_sums :
    ES + ET2 + (1, 0, 1) = (1, 1, 2) ∧ ES + (1, 0, 1) + (1, 1, 2) = (2, 1, 4) ∧
      (1, 0, 1) + (2, 1, 4) = ((3, 1, 5) : ℕ × ℕ × ℕ) ∧ ES + (1, 1, 2) = (1, 1, 3) ∧
      ES + (2, 1, 4) = (2, 1, 5) ∧ (1, 1, 3) + (2, 1, 4) + (2, 1, 5) = ((5, 3, 12) : ℕ × ℕ × ℕ) ∧
      (1, 1, 3) + (2, 1, 5) = ((3, 2, 8) : ℕ × ℕ × ℕ) ∧
      (2, 1, 5) + (3, 2, 8) = ((5, 3, 13) : ℕ × ℕ × ℕ) ∧
      (2, 1, 5) + (5, 3, 12) + (5, 3, 13) = ((12, 7, 30) : ℕ × ℕ × ℕ) ∧
      (2, 1, 5) + (12, 7, 30) = ((14, 8, 35) : ℕ × ℕ × ℕ) := by
  decide

/-- **The post-fix `N14` of Section 13.3** (named `F14` in the note), for `(13, 1, 1, 2)`. For every `k`, the two kinds of centers have the new rays `(1, k + 1, k + 2)` and `(2, 2k + 2, 2k + 3)`. The note uses `k = 0, ..., 11`. -/
theorem N14_sums (k : ℕ) :
    ES + ET2 + (1, k, k + 1) = (1, k + 1, k + 2) ∧
      ET2 + (1, k, k + 1) + (1, k + 1, k + 2) = (2, 2 * k + 2, 2 * k + 3) := by
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;> simp [ES, ET2] <;> omega

/-- **The post-fix `N17` of Section 13.3** (named `F17` in the note), for `(3, 1, 1, 10)` at `p = 17`. For each of the eight centers, the new ray is the sum of the rays of the center. -/
theorem N17_sums :
    ES + ET2 + (1, 0, 1) = (1, 1, 2) ∧ ES + (1, 0, 1) + (1, 1, 2) = (2, 1, 4) ∧
      (1, 0, 1) + (2, 1, 4) = ((3, 1, 5) : ℕ × ℕ × ℕ) ∧ ES + (1, 0, 1) + (3, 1, 5) = (4, 1, 7) ∧
      (1, 0, 1) + (4, 1, 7) = ((5, 1, 8) : ℕ × ℕ × ℕ) ∧
      (3, 1, 5) + (5, 1, 8) = ((8, 2, 13) : ℕ × ℕ × ℕ) ∧
      (5, 1, 8) + (8, 2, 13) = ((13, 3, 21) : ℕ × ℕ × ℕ) ∧
      (5, 1, 8) + (13, 3, 21) = ((18, 4, 29) : ℕ × ℕ × ℕ) := by
  decide

end Singularity.T8KernelOneLevels
