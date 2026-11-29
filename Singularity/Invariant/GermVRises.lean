/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.TwoRises
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The germ `V` with two rises: the algebra of Theorem 114.9

This file proves the algebraic part of Theorem 114.9 of research note 114. The theorem gives a germ
`V` for `p = 3` and a branch `ξ_0 → N → N_0 → N_1 → N_2 → N_3 → N_4 → N_5 → R` with two rises of the
residual slope `ω`, at `ξ_0 → N` and at `N_2 → N_3`. The second rise goes to `δ = 7/3`, and its gap
is `4/15`. The file uses the terms, the supports and the slopes of `Singularity.Invariant.TwoRises`
(the germ `W` of Theorem 3.44.6 of the handbook). It does not prove the full theorem. It proves the
identities of polynomials of the branch, and it computes the slopes in the coordinates of the note.

## The germ

Let `F = x_0 x_1^3 x_2^2`, `Q = (x_2 - x_0)^2 - x_0^5` and
`W_9 = (z^3 + F)^2 + x_0^9 x_1 x_2^2 z^4 + x_0 x_1^6 x_2^4 z + x_0^3 x_1^7 x_2^3`. The germ is
`V = W_9 + x_0^3 x_1^4 x_2^4 Q^2` (`germV`), with `E = {0, 2}` and `k = 𝔽_3`. Each strict transform
is a monic sextic in `z` with `a_1 = a_4 = 0`. The file gives it as the list of its terms over
`𝔽_3`, with the coefficients `1` and `2`, and the strict transform is the sextic of this list (for
example `germN = evalTerms termsN`). The chart identities of item 1 connect these sextics to `V`.

The branch has two cycles of four steps. The steps of a cycle are:
(a) the chart of `x_0` at `x_1' = 0`, `x_2' = 1`, with `x_1 = y_0 y_1`, `x_2 = y_0 (1 + y_2)` and
    `z = y_0 z'`, and then the translation `z' = Z - c y_0 y_1`, with `c = 1` at `N` and `c = 2` at
    `N_3`;
(b) the divisorial step `Z = y_0 z`;
(c) the origin of the chart of `y_0`: `y_1 ↦ y_0 y_1`, `y_2 ↦ y_0 y_2`, `z ↦ y_0 z`;
(d) the origin of the chart of `y_2`: `y_0 ↦ y_2 y_0`, `y_1 ↦ y_2 y_1`, `z ↦ y_2 z`.

## What is proved

1. **The charts.** For each of the eight steps, the previous strict transform in the chart, after
   the translation of `z` if there is one, is the power `y_0^6` or `y_2^6` of the exceptional
   variable times the next strict transform. These are `germV_chart_N` (the step to `N`),
   `germN_divisorial` (to `N_0`), `germN₀_chart` (to `N_1`), `germN₁_chart` (to `N_2`),
   `germN₂_chart` (to `N_3`), `germN₃_divisorial` (to `N_4`), `germN₄_chart` (to `N_5`) and
   `germN₅_chart` (to `R`). The steps (b), (c) and (d) hold in each commutative ring. The steps (a)
   and the expansion `germV_eq_termsξ₀` of `V` hold in each commutative ring of characteristic `3`.
   The two translations are `germNz_translate` and `germN₃z_translate`.
2. **The two solvable vertices.** Before the two translations, the parts of level `2` for the weight
   `(1, 1, 1)` are `(z + y_0 y_1)^6` (`vertex_Nz`) and `(z + 2 y_0 y_1)^6` (`vertex_N₃z`) in
   characteristic `3`, and the slope for `(1, 1, 1)` is `2` (`phi_Nz`, `phi_N₃z`).
3. **The supports.** Over `ZMod 3`, the support of each strict transform is the set of points of the
   live terms of its list (`ptsOf_polyV`, `ptsOf_polyN`, ..., `ptsOf_polyR`, from `support_toPoly`
   and `ptsOf_toPoly`). The coefficient of the monomial of a term of a list is the coefficient of
   the term (`coeff_toPoly`). The coefficient of a monomial whose key is not the key of a live term
   is `0` (`coeff_toPoly_eq_zero`).
4. **The slopes in the given coordinate.** From these supports the file computes `φ_z(w)` for
   `w = (1, 1, 1)` and the three `e_l` at the nine points (`zData_ξ₀`, ..., `zData_R`), and `ω`
   (`ω_ξ₀`, ..., `ω_R`). The values of `ω` are `13/10, 4/3, 4/3, 19/15, 16/15, 4/3, 4/3, 7/6, 7/6`.
   The steps `0` and `4` are rises, and the other six steps are not rises (`branchData_two_rises`).
   The data at `N_0` and at `N_4` are the divisorial steps of the data at `N` and at `N_3`
   (`zData_N₀_eq_divStep`, `zData_N₄_eq_divStep`).
5. **The shadow and the gap.** For a point step `ξ → ξ'`, the note puts
   `τ = ω(ξ) + ∑_(l ∈ E') μ_l(ξ')` (`tau`). The step is a rise if and only if `τ < δ(ξ')`
   (`lt_ω_iff_tau_lt`). The shadow of the strict transform at `N` and at `N_3` is its restriction to
   `y_2 = 0` (`shadowN`, `shadowN₃`, `evalTerms_shadow`). In the coordinate of the note its slope
   for `(1, 1, 1)` is `σ_z = 12/5` at `N` and `σ_z = 7/3` at `N_3` (`sigma_N`, `sigma_N₃`). The
   values of `τ` are `23/10` and `31/15` (`tau_ξ₀_N`, `tau_N₂_N₃`). So the gaps `σ_z - τ` are `1/10`
   and `4/15` (`gap_N`, `gap_N₃`), and at `N_3` the slope `δ = 7/3` is equal to `σ_z`
   (`delta_N₃_eq_sigma`).
6. **The breaker at `N_2`.** The slope for the weight `(0, 1, 1)` at `N_2` is `δ(1_12) = 3/2`
   (`delta₁₂_N₂`). The only live term at `N_2` with `(b + c) / i < 5/3` is the term
   `y_0^7 y_1^4 y_2^5` of `a_6`, with the coefficient `1` (`breaker_N₂`, `coeff_N₂_breaker`).
7. **The echo of `P` in the coordinates (Proposition 114.10 (3)).** Before the translation at `N_3`,
   the coefficient of `y_0^7 y_1^7` in `a_6` is `0` (`coeff_N₃z_a₆`) and the coefficient of
   `y_0^6 y_1^6` in `a_5` is `1` (`coeff_N₃z_a₅`). After the translation, the coefficient of
   `y_0^7 y_1^7` in `a_6` is `1` (`coeff_N₃_a₆`). At `R`, the coefficient of `y_0^2 y_1^7 y_2^3` in
   `a_6` is `1` (`coeff_R_a₆`), and the coefficient of `y_0^2 y_1^6 y_2^3` in `a_5` is `1`
   (`coeff_R_a₅`).
8. **The link to `δ`.** If the coordinates of the note are prepared for `(1, 1, 1)` and the `e_l`,
   then the slope data of the handbook are the data of item 4 (`dataOf_eq_zData`). Then the two
   steps are rises (`rise_ξ₀_of_isPrepared`, `rise_N₂_of_isPrepared`), and `δ(N_3) = 7/3`
   (`delta_N₃_of_isPrepared`). Preparedness is a hypothesis.

## What is not proved

* Lemma 3.44.1 of the handbook (the vertex criterion) and the preparedness of the coordinates of the
  note. So the values of items 4 to 6 are slopes in these coordinates, and the file does not prove
  that they are the values `δ(w)` of the handbook. In particular, it does not prove that the shadow
  `σ` of note 113 is the value `σ_z` of item 5. Item 8 takes preparedness as a hypothesis.
* The curve weights `1_01`, `1_02` and `1_12` (except the value `δ(1_12)` at `N_2` in the coordinate
  of the note), the values `ω(η)` of the surfaces and the curves, and the choice of the center by
  Rule 61.9' at each point. So the file does not prove that the sequence of points is a branch of
  the rule, and it does not prove that each step is the unique center of the rule.
* That no other translation of `z` occurs on the branch, and Hypotheses (H) and (C) of the note. The
  file uses only the translations of item 1.
* That the points have multiplicity `6` and are `𝔽_3`-rational points that the rule reaches, and the
  boundary `E` at each point. The file takes `E` from the note.
* Parts (1) and (2) of Proposition 114.10. Part (3) is proved only as the statements on coefficients
  of item 7.
* The full rule tree of `V`, the steps after `R`, and the statement that no branch of `V` has three
  rises.

## References

* Research note 114, Theorem 114.9 and Proposition 114.10.
* The handbook, Volume 9, Section 3.44, Definition 3.44.3 and Theorem 3.44.6.
-/

namespace Singularity.GermVRises

open MvPolynomial Singularity.SlopeData Singularity.TwoRises

/-! ### The terms of the strict transforms -/

section Lists

/-- The 13 terms of the germ `V` at `ξ_0` over `𝔽_3`. -/
def termsξ₀ : List Term :=
  [⟨2, 9, 1, 2, 1⟩, ⟨3, 1, 3, 2, 2⟩, ⟨5, 1, 6, 4, 1⟩, ⟨6, 2, 6, 4, 1⟩, ⟨6, 3, 4, 8, 1⟩,
   ⟨6, 3, 7, 3, 1⟩, ⟨6, 4, 4, 7, 2⟩, ⟨6, 6, 4, 5, 2⟩, ⟨6, 7, 4, 4, 1⟩, ⟨6, 8, 4, 6, 1⟩,
   ⟨6, 9, 4, 5, 1⟩, ⟨6, 10, 4, 4, 1⟩, ⟨6, 13, 4, 4, 1⟩]

theorem wellFormed_termsξ₀ : wellFormed termsξ₀ = true := by
  decide +kernel

/-- The 28 terms of the strict transform of `V` in the chart of step (a), before the translation,
over `𝔽_3`. -/
def termsNz : List Term :=
  [⟨2, 10, 1, 0, 1⟩, ⟨2, 10, 1, 1, 2⟩, ⟨2, 10, 1, 2, 1⟩, ⟨3, 3, 3, 0, 2⟩, ⟨3, 3, 3, 1, 1⟩,
   ⟨3, 3, 3, 2, 2⟩, ⟨5, 6, 6, 0, 1⟩, ⟨5, 6, 6, 1, 1⟩, ⟨5, 6, 6, 3, 1⟩, ⟨5, 6, 6, 4, 1⟩,
   ⟨6, 6, 6, 0, 1⟩, ⟨6, 6, 6, 1, 1⟩, ⟨6, 6, 6, 3, 1⟩, ⟨6, 6, 6, 4, 1⟩, ⟨6, 7, 7, 0, 1⟩,
   ⟨6, 7, 7, 3, 1⟩, ⟨6, 9, 4, 4, 1⟩, ⟨6, 9, 4, 5, 1⟩, ⟨6, 9, 4, 7, 1⟩, ⟨6, 9, 4, 8, 1⟩,
   ⟨6, 12, 4, 2, 1⟩, ⟨6, 12, 4, 3, 1⟩, ⟨6, 12, 4, 5, 1⟩, ⟨6, 12, 4, 6, 1⟩, ⟨6, 15, 4, 0, 1⟩,
   ⟨6, 15, 4, 1, 1⟩, ⟨6, 15, 4, 3, 1⟩, ⟨6, 15, 4, 4, 1⟩]

theorem wellFormed_termsNz : wellFormed termsNz = true := by
  decide +kernel

/-- The 35 terms of the strict transform at `N` over `𝔽_3`. -/
def termsN : List Term :=
  [⟨2, 10, 1, 0, 1⟩, ⟨2, 10, 1, 1, 2⟩, ⟨2, 10, 1, 2, 1⟩, ⟨3, 3, 3, 1, 1⟩, ⟨3, 3, 3, 2, 2⟩,
   ⟨3, 11, 2, 0, 2⟩, ⟨3, 11, 2, 1, 1⟩, ⟨3, 11, 2, 2, 2⟩, ⟨5, 6, 6, 0, 1⟩, ⟨5, 6, 6, 1, 1⟩,
   ⟨5, 6, 6, 3, 1⟩, ⟨5, 6, 6, 4, 1⟩, ⟨5, 13, 4, 0, 2⟩, ⟨5, 13, 4, 1, 1⟩, ⟨5, 13, 4, 2, 2⟩,
   ⟨6, 6, 6, 2, 1⟩, ⟨6, 6, 6, 3, 1⟩, ⟨6, 6, 6, 4, 1⟩, ⟨6, 7, 7, 1, 2⟩, ⟨6, 7, 7, 4, 2⟩,
   ⟨6, 9, 4, 4, 1⟩, ⟨6, 9, 4, 5, 1⟩, ⟨6, 9, 4, 7, 1⟩, ⟨6, 9, 4, 8, 1⟩, ⟨6, 12, 4, 2, 1⟩,
   ⟨6, 12, 4, 3, 1⟩, ⟨6, 12, 4, 5, 1⟩, ⟨6, 12, 4, 6, 1⟩, ⟨6, 14, 5, 0, 1⟩, ⟨6, 14, 5, 1, 2⟩,
   ⟨6, 14, 5, 2, 1⟩, ⟨6, 15, 4, 0, 1⟩, ⟨6, 15, 4, 1, 1⟩, ⟨6, 15, 4, 3, 1⟩, ⟨6, 15, 4, 4, 1⟩]

theorem wellFormed_termsN : wellFormed termsN = true := by
  decide +kernel

/-- The 35 terms of the strict transform at `N_0` over `𝔽_3`. -/
def termsN₀ : List Term :=
  [⟨2, 8, 1, 0, 1⟩, ⟨2, 8, 1, 1, 2⟩, ⟨2, 8, 1, 2, 1⟩, ⟨3, 0, 3, 1, 1⟩, ⟨3, 0, 3, 2, 2⟩,
   ⟨3, 8, 2, 0, 2⟩, ⟨3, 8, 2, 1, 1⟩, ⟨3, 8, 2, 2, 2⟩, ⟨5, 1, 6, 0, 1⟩, ⟨5, 1, 6, 1, 1⟩,
   ⟨5, 1, 6, 3, 1⟩, ⟨5, 1, 6, 4, 1⟩, ⟨5, 8, 4, 0, 2⟩, ⟨5, 8, 4, 1, 1⟩, ⟨5, 8, 4, 2, 2⟩,
   ⟨6, 0, 6, 2, 1⟩, ⟨6, 0, 6, 3, 1⟩, ⟨6, 0, 6, 4, 1⟩, ⟨6, 1, 7, 1, 2⟩, ⟨6, 1, 7, 4, 2⟩,
   ⟨6, 3, 4, 4, 1⟩, ⟨6, 3, 4, 5, 1⟩, ⟨6, 3, 4, 7, 1⟩, ⟨6, 3, 4, 8, 1⟩, ⟨6, 6, 4, 2, 1⟩,
   ⟨6, 6, 4, 3, 1⟩, ⟨6, 6, 4, 5, 1⟩, ⟨6, 6, 4, 6, 1⟩, ⟨6, 8, 5, 0, 1⟩, ⟨6, 8, 5, 1, 2⟩,
   ⟨6, 8, 5, 2, 1⟩, ⟨6, 9, 4, 0, 1⟩, ⟨6, 9, 4, 1, 1⟩, ⟨6, 9, 4, 3, 1⟩, ⟨6, 9, 4, 4, 1⟩]

theorem wellFormed_termsN₀ : wellFormed termsN₀ = true := by
  decide +kernel

/-- The 35 terms of the strict transform at `N_1` over `𝔽_3`. -/
def termsN₁ : List Term :=
  [⟨2, 7, 1, 0, 1⟩, ⟨2, 8, 1, 1, 2⟩, ⟨2, 9, 1, 2, 1⟩, ⟨3, 1, 3, 1, 1⟩, ⟨3, 2, 3, 2, 2⟩,
   ⟨3, 7, 2, 0, 2⟩, ⟨3, 8, 2, 1, 1⟩, ⟨3, 9, 2, 2, 2⟩, ⟨5, 2, 6, 0, 1⟩, ⟨5, 3, 6, 1, 1⟩,
   ⟨5, 5, 6, 3, 1⟩, ⟨5, 6, 6, 4, 1⟩, ⟨5, 7, 4, 0, 2⟩, ⟨5, 8, 4, 1, 1⟩, ⟨5, 9, 4, 2, 2⟩,
   ⟨6, 2, 6, 2, 1⟩, ⟨6, 3, 6, 3, 1⟩, ⟨6, 3, 7, 1, 2⟩, ⟨6, 4, 6, 4, 1⟩, ⟨6, 5, 4, 4, 1⟩,
   ⟨6, 6, 4, 2, 1⟩, ⟨6, 6, 4, 5, 1⟩, ⟨6, 6, 7, 4, 2⟩, ⟨6, 7, 4, 0, 1⟩, ⟨6, 7, 4, 3, 1⟩,
   ⟨6, 7, 5, 0, 1⟩, ⟨6, 8, 4, 1, 1⟩, ⟨6, 8, 4, 7, 1⟩, ⟨6, 8, 5, 1, 2⟩, ⟨6, 9, 4, 5, 1⟩,
   ⟨6, 9, 4, 8, 1⟩, ⟨6, 9, 5, 2, 1⟩, ⟨6, 10, 4, 3, 1⟩, ⟨6, 10, 4, 6, 1⟩, ⟨6, 11, 4, 4, 1⟩]

theorem wellFormed_termsN₁ : wellFormed termsN₁ = true := by
  decide +kernel

/-- The 35 terms of the strict transform at `N_2` over `𝔽_3`. -/
def termsN₂ : List Term :=
  [⟨2, 7, 1, 6, 1⟩, ⟨2, 8, 1, 8, 2⟩, ⟨2, 9, 1, 10, 1⟩, ⟨3, 1, 3, 2, 1⟩, ⟨3, 2, 3, 4, 2⟩,
   ⟨3, 7, 2, 6, 2⟩, ⟨3, 8, 2, 8, 1⟩, ⟨3, 9, 2, 10, 2⟩, ⟨5, 2, 6, 3, 1⟩, ⟨5, 3, 6, 5, 1⟩,
   ⟨5, 5, 6, 9, 1⟩, ⟨5, 6, 6, 11, 1⟩, ⟨5, 7, 4, 6, 2⟩, ⟨5, 8, 4, 8, 1⟩, ⟨5, 9, 4, 10, 2⟩,
   ⟨6, 2, 6, 4, 1⟩, ⟨6, 3, 6, 6, 1⟩, ⟨6, 3, 7, 5, 2⟩, ⟨6, 4, 6, 8, 1⟩, ⟨6, 5, 4, 7, 1⟩,
   ⟨6, 6, 4, 6, 1⟩, ⟨6, 6, 4, 9, 1⟩, ⟨6, 6, 7, 11, 2⟩, ⟨6, 7, 4, 5, 1⟩, ⟨6, 7, 4, 8, 1⟩,
   ⟨6, 7, 5, 6, 1⟩, ⟨6, 8, 4, 7, 1⟩, ⟨6, 8, 4, 13, 1⟩, ⟨6, 8, 5, 8, 2⟩, ⟨6, 9, 4, 12, 1⟩,
   ⟨6, 9, 4, 15, 1⟩, ⟨6, 9, 5, 10, 1⟩, ⟨6, 10, 4, 11, 1⟩, ⟨6, 10, 4, 14, 1⟩, ⟨6, 11, 4, 13, 1⟩]

theorem wellFormed_termsN₂ : wellFormed termsN₂ = true := by
  decide +kernel

/-- The 141 terms of the strict transform over `N_2` in the chart of step (a), before the
translation, over `𝔽_3`. -/
def termsN₃z : List Term :=
  [⟨2, 12, 1, 0, 1⟩, ⟨2, 12, 1, 3, 2⟩, ⟨2, 12, 1, 6, 1⟩, ⟨2, 15, 1, 0, 2⟩, ⟨2, 15, 1, 1, 1⟩,
   ⟨2, 15, 1, 2, 2⟩, ⟨2, 15, 1, 3, 1⟩, ⟨2, 15, 1, 4, 2⟩, ⟨2, 15, 1, 5, 1⟩, ⟨2, 15, 1, 6, 2⟩,
   ⟨2, 15, 1, 7, 1⟩, ⟨2, 15, 1, 8, 2⟩, ⟨2, 18, 1, 0, 1⟩, ⟨2, 18, 1, 1, 1⟩, ⟨2, 18, 1, 9, 1⟩,
   ⟨2, 18, 1, 10, 1⟩, ⟨3, 3, 3, 0, 1⟩, ⟨3, 3, 3, 1, 2⟩, ⟨3, 3, 3, 2, 1⟩, ⟨3, 6, 3, 0, 2⟩,
   ⟨3, 6, 3, 1, 2⟩, ⟨3, 6, 3, 3, 2⟩, ⟨3, 6, 3, 4, 2⟩, ⟨3, 12, 2, 0, 2⟩, ⟨3, 12, 2, 3, 1⟩,
   ⟨3, 12, 2, 6, 2⟩, ⟨3, 15, 2, 0, 1⟩, ⟨3, 15, 2, 1, 2⟩, ⟨3, 15, 2, 2, 1⟩, ⟨3, 15, 2, 3, 2⟩,
   ⟨3, 15, 2, 4, 1⟩, ⟨3, 15, 2, 5, 2⟩, ⟨3, 15, 2, 6, 1⟩, ⟨3, 15, 2, 7, 2⟩, ⟨3, 15, 2, 8, 1⟩,
   ⟨3, 18, 2, 0, 2⟩, ⟨3, 18, 2, 1, 2⟩, ⟨3, 18, 2, 9, 2⟩, ⟨3, 18, 2, 10, 2⟩, ⟨5, 6, 6, 0, 1⟩,
   ⟨5, 6, 6, 3, 1⟩, ⟨5, 9, 6, 0, 1⟩, ⟨5, 9, 6, 1, 2⟩, ⟨5, 9, 6, 2, 1⟩, ⟨5, 9, 6, 3, 1⟩,
   ⟨5, 9, 6, 4, 2⟩, ⟨5, 9, 6, 5, 1⟩, ⟨5, 12, 4, 0, 2⟩, ⟨5, 12, 4, 3, 1⟩, ⟨5, 12, 4, 6, 2⟩,
   ⟨5, 15, 4, 0, 1⟩, ⟨5, 15, 4, 1, 2⟩, ⟨5, 15, 4, 2, 1⟩, ⟨5, 15, 4, 3, 2⟩, ⟨5, 15, 4, 4, 1⟩,
   ⟨5, 15, 4, 5, 2⟩, ⟨5, 15, 4, 6, 1⟩, ⟨5, 15, 4, 7, 2⟩, ⟨5, 15, 4, 8, 1⟩, ⟨5, 15, 6, 0, 1⟩,
   ⟨5, 15, 6, 9, 1⟩, ⟨5, 18, 4, 0, 2⟩, ⟨5, 18, 4, 1, 2⟩, ⟨5, 18, 4, 9, 2⟩, ⟨5, 18, 4, 10, 2⟩,
   ⟨5, 18, 6, 0, 1⟩, ⟨5, 18, 6, 1, 2⟩, ⟨5, 18, 6, 2, 1⟩, ⟨5, 18, 6, 9, 1⟩, ⟨5, 18, 6, 10, 2⟩,
   ⟨5, 18, 6, 11, 1⟩, ⟨6, 6, 6, 0, 1⟩, ⟨6, 6, 6, 1, 1⟩, ⟨6, 6, 6, 3, 1⟩, ⟨6, 6, 6, 4, 1⟩,
   ⟨6, 9, 6, 0, 1⟩, ⟨6, 9, 6, 3, 2⟩, ⟨6, 9, 6, 6, 1⟩, ⟨6, 9, 7, 0, 2⟩, ⟨6, 9, 7, 1, 1⟩,
   ⟨6, 9, 7, 2, 2⟩, ⟨6, 9, 7, 3, 2⟩, ⟨6, 9, 7, 4, 1⟩, ⟨6, 9, 7, 5, 2⟩, ⟨6, 10, 4, 2, 1⟩,
   ⟨6, 10, 4, 3, 2⟩, ⟨6, 10, 4, 4, 1⟩, ⟨6, 10, 4, 5, 1⟩, ⟨6, 10, 4, 6, 2⟩, ⟨6, 10, 4, 7, 1⟩,
   ⟨6, 12, 5, 0, 1⟩, ⟨6, 12, 5, 3, 2⟩, ⟨6, 12, 5, 6, 1⟩, ⟨6, 12, 6, 0, 1⟩, ⟨6, 12, 6, 1, 2⟩,
   ⟨6, 12, 6, 2, 1⟩, ⟨6, 12, 6, 3, 2⟩, ⟨6, 12, 6, 4, 1⟩, ⟨6, 12, 6, 5, 2⟩, ⟨6, 12, 6, 6, 1⟩,
   ⟨6, 12, 6, 7, 2⟩, ⟨6, 12, 6, 8, 1⟩, ⟨6, 13, 4, 2, 1⟩, ⟨6, 13, 4, 3, 1⟩, ⟨6, 13, 4, 5, 2⟩,
   ⟨6, 13, 4, 6, 2⟩, ⟨6, 13, 4, 8, 1⟩, ⟨6, 13, 4, 9, 1⟩, ⟨6, 15, 5, 0, 2⟩, ⟨6, 15, 5, 1, 1⟩,
   ⟨6, 15, 5, 2, 2⟩, ⟨6, 15, 5, 3, 1⟩, ⟨6, 15, 5, 4, 2⟩, ⟨6, 15, 5, 5, 1⟩, ⟨6, 15, 5, 6, 2⟩,
   ⟨6, 15, 5, 7, 1⟩, ⟨6, 15, 5, 8, 2⟩, ⟨6, 18, 5, 0, 1⟩, ⟨6, 18, 5, 1, 1⟩, ⟨6, 18, 5, 9, 1⟩,
   ⟨6, 18, 5, 10, 1⟩, ⟨6, 18, 7, 0, 2⟩, ⟨6, 18, 7, 1, 1⟩, ⟨6, 18, 7, 2, 2⟩, ⟨6, 18, 7, 9, 2⟩,
   ⟨6, 18, 7, 10, 1⟩, ⟨6, 18, 7, 11, 2⟩, ⟨6, 19, 4, 2, 1⟩, ⟨6, 19, 4, 3, 2⟩, ⟨6, 19, 4, 4, 1⟩,
   ⟨6, 19, 4, 11, 1⟩, ⟨6, 19, 4, 12, 2⟩, ⟨6, 19, 4, 13, 1⟩, ⟨6, 22, 4, 2, 1⟩, ⟨6, 22, 4, 3, 1⟩,
   ⟨6, 22, 4, 5, 1⟩, ⟨6, 22, 4, 6, 1⟩, ⟨6, 22, 4, 11, 1⟩, ⟨6, 22, 4, 12, 1⟩, ⟨6, 22, 4, 14, 1⟩,
   ⟨6, 22, 4, 15, 1⟩]

theorem wellFormed_termsN₃z : wellFormed termsN₃z = true := by
  decide +kernel

/-- The 218 terms of the strict transform at `N_3` over `𝔽_3`. -/
def termsN₃ : List Term :=
  [⟨2, 12, 1, 0, 1⟩, ⟨2, 12, 1, 3, 2⟩, ⟨2, 12, 1, 6, 1⟩, ⟨2, 15, 1, 0, 2⟩, ⟨2, 15, 1, 1, 1⟩,
   ⟨2, 15, 1, 2, 2⟩, ⟨2, 15, 1, 3, 1⟩, ⟨2, 15, 1, 4, 2⟩, ⟨2, 15, 1, 5, 1⟩, ⟨2, 15, 1, 6, 2⟩,
   ⟨2, 15, 1, 7, 1⟩, ⟨2, 15, 1, 8, 2⟩, ⟨2, 18, 1, 0, 1⟩, ⟨2, 18, 1, 1, 1⟩, ⟨2, 18, 1, 9, 1⟩,
   ⟨2, 18, 1, 10, 1⟩, ⟨3, 3, 3, 1, 2⟩, ⟨3, 3, 3, 2, 1⟩, ⟨3, 6, 3, 0, 2⟩, ⟨3, 6, 3, 1, 2⟩,
   ⟨3, 6, 3, 3, 2⟩, ⟨3, 6, 3, 4, 2⟩, ⟨3, 12, 2, 0, 2⟩, ⟨3, 12, 2, 3, 1⟩, ⟨3, 12, 2, 6, 2⟩,
   ⟨3, 13, 2, 0, 1⟩, ⟨3, 13, 2, 3, 2⟩, ⟨3, 13, 2, 6, 1⟩, ⟨3, 15, 2, 0, 1⟩, ⟨3, 15, 2, 1, 2⟩,
   ⟨3, 15, 2, 2, 1⟩, ⟨3, 15, 2, 3, 2⟩, ⟨3, 15, 2, 4, 1⟩, ⟨3, 15, 2, 5, 2⟩, ⟨3, 15, 2, 6, 1⟩,
   ⟨3, 15, 2, 7, 2⟩, ⟨3, 15, 2, 8, 1⟩, ⟨3, 16, 2, 0, 2⟩, ⟨3, 16, 2, 1, 1⟩, ⟨3, 16, 2, 2, 2⟩,
   ⟨3, 16, 2, 3, 1⟩, ⟨3, 16, 2, 4, 2⟩, ⟨3, 16, 2, 5, 1⟩, ⟨3, 16, 2, 6, 2⟩, ⟨3, 16, 2, 7, 1⟩,
   ⟨3, 16, 2, 8, 2⟩, ⟨3, 18, 2, 0, 2⟩, ⟨3, 18, 2, 1, 2⟩, ⟨3, 18, 2, 9, 2⟩, ⟨3, 18, 2, 10, 2⟩,
   ⟨3, 19, 2, 0, 1⟩, ⟨3, 19, 2, 1, 1⟩, ⟨3, 19, 2, 9, 1⟩, ⟨3, 19, 2, 10, 1⟩, ⟨5, 6, 6, 0, 1⟩,
   ⟨5, 6, 6, 3, 1⟩, ⟨5, 9, 6, 0, 1⟩, ⟨5, 9, 6, 1, 2⟩, ⟨5, 9, 6, 2, 1⟩, ⟨5, 9, 6, 3, 1⟩,
   ⟨5, 9, 6, 4, 2⟩, ⟨5, 9, 6, 5, 1⟩, ⟨5, 12, 4, 0, 2⟩, ⟨5, 12, 4, 3, 1⟩, ⟨5, 12, 4, 6, 2⟩,
   ⟨5, 15, 4, 0, 2⟩, ⟨5, 15, 4, 1, 2⟩, ⟨5, 15, 4, 2, 1⟩, ⟨5, 15, 4, 3, 1⟩, ⟨5, 15, 4, 4, 1⟩,
   ⟨5, 15, 4, 5, 2⟩, ⟨5, 15, 4, 6, 2⟩, ⟨5, 15, 4, 7, 2⟩, ⟨5, 15, 4, 8, 1⟩, ⟨5, 15, 6, 0, 1⟩,
   ⟨5, 15, 6, 9, 1⟩, ⟨5, 18, 4, 0, 1⟩, ⟨5, 18, 4, 2, 2⟩, ⟨5, 18, 4, 3, 1⟩, ⟨5, 18, 4, 4, 2⟩,
   ⟨5, 18, 4, 5, 1⟩, ⟨5, 18, 4, 6, 2⟩, ⟨5, 18, 4, 7, 1⟩, ⟨5, 18, 4, 8, 2⟩, ⟨5, 18, 4, 9, 2⟩,
   ⟨5, 18, 4, 10, 2⟩, ⟨5, 18, 6, 0, 1⟩, ⟨5, 18, 6, 1, 2⟩, ⟨5, 18, 6, 2, 1⟩, ⟨5, 18, 6, 9, 1⟩,
   ⟨5, 18, 6, 10, 2⟩, ⟨5, 18, 6, 11, 1⟩, ⟨5, 21, 4, 0, 1⟩, ⟨5, 21, 4, 1, 1⟩, ⟨5, 21, 4, 9, 1⟩,
   ⟨5, 21, 4, 10, 1⟩, ⟨6, 6, 6, 2, 1⟩, ⟨6, 6, 6, 3, 1⟩, ⟨6, 6, 6, 4, 1⟩, ⟨6, 7, 7, 0, 1⟩,
   ⟨6, 7, 7, 3, 1⟩, ⟨6, 9, 6, 1, 2⟩, ⟨6, 9, 6, 3, 1⟩, ⟨6, 9, 6, 4, 2⟩, ⟨6, 9, 6, 6, 1⟩,
   ⟨6, 9, 7, 0, 2⟩, ⟨6, 9, 7, 1, 1⟩, ⟨6, 9, 7, 2, 2⟩, ⟨6, 9, 7, 3, 2⟩, ⟨6, 9, 7, 4, 1⟩,
   ⟨6, 9, 7, 5, 2⟩, ⟨6, 10, 4, 2, 1⟩, ⟨6, 10, 4, 3, 2⟩, ⟨6, 10, 4, 4, 1⟩, ⟨6, 10, 4, 5, 1⟩,
   ⟨6, 10, 4, 6, 2⟩, ⟨6, 10, 4, 7, 1⟩, ⟨6, 10, 7, 0, 1⟩, ⟨6, 10, 7, 1, 2⟩, ⟨6, 10, 7, 2, 1⟩,
   ⟨6, 10, 7, 3, 1⟩, ⟨6, 10, 7, 4, 2⟩, ⟨6, 10, 7, 5, 1⟩, ⟨6, 12, 5, 0, 1⟩, ⟨6, 12, 5, 3, 2⟩,
   ⟨6, 12, 5, 6, 1⟩, ⟨6, 12, 6, 0, 1⟩, ⟨6, 12, 6, 1, 2⟩, ⟨6, 12, 6, 2, 1⟩, ⟨6, 12, 6, 3, 2⟩,
   ⟨6, 12, 6, 4, 1⟩, ⟨6, 12, 6, 5, 2⟩, ⟨6, 12, 6, 6, 1⟩, ⟨6, 12, 6, 7, 2⟩, ⟨6, 12, 6, 8, 1⟩,
   ⟨6, 13, 4, 2, 1⟩, ⟨6, 13, 4, 3, 1⟩, ⟨6, 13, 4, 5, 2⟩, ⟨6, 13, 4, 6, 2⟩, ⟨6, 13, 4, 8, 1⟩,
   ⟨6, 13, 4, 9, 1⟩, ⟨6, 13, 5, 0, 2⟩, ⟨6, 13, 5, 3, 1⟩, ⟨6, 13, 5, 6, 2⟩, ⟨6, 15, 5, 0, 1⟩,
   ⟨6, 15, 5, 1, 1⟩, ⟨6, 15, 5, 2, 2⟩, ⟨6, 15, 5, 3, 2⟩, ⟨6, 15, 5, 4, 2⟩, ⟨6, 15, 5, 5, 1⟩,
   ⟨6, 15, 5, 6, 1⟩, ⟨6, 15, 5, 7, 1⟩, ⟨6, 15, 5, 8, 2⟩, ⟨6, 16, 5, 0, 2⟩, ⟨6, 16, 5, 1, 2⟩,
   ⟨6, 16, 5, 2, 1⟩, ⟨6, 16, 5, 3, 1⟩, ⟨6, 16, 5, 4, 1⟩, ⟨6, 16, 5, 5, 2⟩, ⟨6, 16, 5, 6, 2⟩,
   ⟨6, 16, 5, 7, 2⟩, ⟨6, 16, 5, 8, 1⟩, ⟨6, 16, 7, 0, 1⟩, ⟨6, 16, 7, 9, 1⟩, ⟨6, 18, 5, 0, 2⟩,
   ⟨6, 18, 5, 2, 1⟩, ⟨6, 18, 5, 3, 2⟩, ⟨6, 18, 5, 4, 1⟩, ⟨6, 18, 5, 5, 2⟩, ⟨6, 18, 5, 6, 1⟩,
   ⟨6, 18, 5, 7, 2⟩, ⟨6, 18, 5, 8, 1⟩, ⟨6, 18, 5, 9, 1⟩, ⟨6, 18, 5, 10, 1⟩, ⟨6, 18, 7, 0, 2⟩,
   ⟨6, 18, 7, 1, 1⟩, ⟨6, 18, 7, 2, 2⟩, ⟨6, 18, 7, 9, 2⟩, ⟨6, 18, 7, 10, 1⟩, ⟨6, 18, 7, 11, 2⟩,
   ⟨6, 19, 4, 2, 1⟩, ⟨6, 19, 4, 3, 2⟩, ⟨6, 19, 4, 4, 1⟩, ⟨6, 19, 4, 11, 1⟩, ⟨6, 19, 4, 12, 2⟩,
   ⟨6, 19, 4, 13, 1⟩, ⟨6, 19, 5, 0, 1⟩, ⟨6, 19, 5, 2, 2⟩, ⟨6, 19, 5, 3, 1⟩, ⟨6, 19, 5, 4, 2⟩,
   ⟨6, 19, 5, 5, 1⟩, ⟨6, 19, 5, 6, 2⟩, ⟨6, 19, 5, 7, 1⟩, ⟨6, 19, 5, 8, 2⟩, ⟨6, 19, 5, 9, 2⟩,
   ⟨6, 19, 5, 10, 2⟩, ⟨6, 19, 7, 0, 1⟩, ⟨6, 19, 7, 1, 2⟩, ⟨6, 19, 7, 2, 1⟩, ⟨6, 19, 7, 9, 1⟩,
   ⟨6, 19, 7, 10, 2⟩, ⟨6, 19, 7, 11, 1⟩, ⟨6, 21, 5, 0, 2⟩, ⟨6, 21, 5, 1, 2⟩, ⟨6, 21, 5, 9, 2⟩,
   ⟨6, 21, 5, 10, 2⟩, ⟨6, 22, 4, 2, 1⟩, ⟨6, 22, 4, 3, 1⟩, ⟨6, 22, 4, 5, 1⟩, ⟨6, 22, 4, 6, 1⟩,
   ⟨6, 22, 4, 11, 1⟩, ⟨6, 22, 4, 12, 1⟩, ⟨6, 22, 4, 14, 1⟩, ⟨6, 22, 4, 15, 1⟩, ⟨6, 22, 5, 0, 1⟩,
   ⟨6, 22, 5, 1, 1⟩, ⟨6, 22, 5, 9, 1⟩, ⟨6, 22, 5, 10, 1⟩]

theorem wellFormed_termsN₃ : wellFormed termsN₃ = true := by
  decide +kernel

/-- The 218 terms of the strict transform at `N_4` over `𝔽_3`. -/
def termsN₄ : List Term :=
  [⟨2, 10, 1, 0, 1⟩, ⟨2, 10, 1, 3, 2⟩, ⟨2, 10, 1, 6, 1⟩, ⟨2, 13, 1, 0, 2⟩, ⟨2, 13, 1, 1, 1⟩,
   ⟨2, 13, 1, 2, 2⟩, ⟨2, 13, 1, 3, 1⟩, ⟨2, 13, 1, 4, 2⟩, ⟨2, 13, 1, 5, 1⟩, ⟨2, 13, 1, 6, 2⟩,
   ⟨2, 13, 1, 7, 1⟩, ⟨2, 13, 1, 8, 2⟩, ⟨2, 16, 1, 0, 1⟩, ⟨2, 16, 1, 1, 1⟩, ⟨2, 16, 1, 9, 1⟩,
   ⟨2, 16, 1, 10, 1⟩, ⟨3, 0, 3, 1, 2⟩, ⟨3, 0, 3, 2, 1⟩, ⟨3, 3, 3, 0, 2⟩, ⟨3, 3, 3, 1, 2⟩,
   ⟨3, 3, 3, 3, 2⟩, ⟨3, 3, 3, 4, 2⟩, ⟨3, 9, 2, 0, 2⟩, ⟨3, 9, 2, 3, 1⟩, ⟨3, 9, 2, 6, 2⟩,
   ⟨3, 10, 2, 0, 1⟩, ⟨3, 10, 2, 3, 2⟩, ⟨3, 10, 2, 6, 1⟩, ⟨3, 12, 2, 0, 1⟩, ⟨3, 12, 2, 1, 2⟩,
   ⟨3, 12, 2, 2, 1⟩, ⟨3, 12, 2, 3, 2⟩, ⟨3, 12, 2, 4, 1⟩, ⟨3, 12, 2, 5, 2⟩, ⟨3, 12, 2, 6, 1⟩,
   ⟨3, 12, 2, 7, 2⟩, ⟨3, 12, 2, 8, 1⟩, ⟨3, 13, 2, 0, 2⟩, ⟨3, 13, 2, 1, 1⟩, ⟨3, 13, 2, 2, 2⟩,
   ⟨3, 13, 2, 3, 1⟩, ⟨3, 13, 2, 4, 2⟩, ⟨3, 13, 2, 5, 1⟩, ⟨3, 13, 2, 6, 2⟩, ⟨3, 13, 2, 7, 1⟩,
   ⟨3, 13, 2, 8, 2⟩, ⟨3, 15, 2, 0, 2⟩, ⟨3, 15, 2, 1, 2⟩, ⟨3, 15, 2, 9, 2⟩, ⟨3, 15, 2, 10, 2⟩,
   ⟨3, 16, 2, 0, 1⟩, ⟨3, 16, 2, 1, 1⟩, ⟨3, 16, 2, 9, 1⟩, ⟨3, 16, 2, 10, 1⟩, ⟨5, 1, 6, 0, 1⟩,
   ⟨5, 1, 6, 3, 1⟩, ⟨5, 4, 6, 0, 1⟩, ⟨5, 4, 6, 1, 2⟩, ⟨5, 4, 6, 2, 1⟩, ⟨5, 4, 6, 3, 1⟩,
   ⟨5, 4, 6, 4, 2⟩, ⟨5, 4, 6, 5, 1⟩, ⟨5, 7, 4, 0, 2⟩, ⟨5, 7, 4, 3, 1⟩, ⟨5, 7, 4, 6, 2⟩,
   ⟨5, 10, 4, 0, 2⟩, ⟨5, 10, 4, 1, 2⟩, ⟨5, 10, 4, 2, 1⟩, ⟨5, 10, 4, 3, 1⟩, ⟨5, 10, 4, 4, 1⟩,
   ⟨5, 10, 4, 5, 2⟩, ⟨5, 10, 4, 6, 2⟩, ⟨5, 10, 4, 7, 2⟩, ⟨5, 10, 4, 8, 1⟩, ⟨5, 10, 6, 0, 1⟩,
   ⟨5, 10, 6, 9, 1⟩, ⟨5, 13, 4, 0, 1⟩, ⟨5, 13, 4, 2, 2⟩, ⟨5, 13, 4, 3, 1⟩, ⟨5, 13, 4, 4, 2⟩,
   ⟨5, 13, 4, 5, 1⟩, ⟨5, 13, 4, 6, 2⟩, ⟨5, 13, 4, 7, 1⟩, ⟨5, 13, 4, 8, 2⟩, ⟨5, 13, 4, 9, 2⟩,
   ⟨5, 13, 4, 10, 2⟩, ⟨5, 13, 6, 0, 1⟩, ⟨5, 13, 6, 1, 2⟩, ⟨5, 13, 6, 2, 1⟩, ⟨5, 13, 6, 9, 1⟩,
   ⟨5, 13, 6, 10, 2⟩, ⟨5, 13, 6, 11, 1⟩, ⟨5, 16, 4, 0, 1⟩, ⟨5, 16, 4, 1, 1⟩, ⟨5, 16, 4, 9, 1⟩,
   ⟨5, 16, 4, 10, 1⟩, ⟨6, 0, 6, 2, 1⟩, ⟨6, 0, 6, 3, 1⟩, ⟨6, 0, 6, 4, 1⟩, ⟨6, 1, 7, 0, 1⟩,
   ⟨6, 1, 7, 3, 1⟩, ⟨6, 3, 6, 1, 2⟩, ⟨6, 3, 6, 3, 1⟩, ⟨6, 3, 6, 4, 2⟩, ⟨6, 3, 6, 6, 1⟩,
   ⟨6, 3, 7, 0, 2⟩, ⟨6, 3, 7, 1, 1⟩, ⟨6, 3, 7, 2, 2⟩, ⟨6, 3, 7, 3, 2⟩, ⟨6, 3, 7, 4, 1⟩,
   ⟨6, 3, 7, 5, 2⟩, ⟨6, 4, 4, 2, 1⟩, ⟨6, 4, 4, 3, 2⟩, ⟨6, 4, 4, 4, 1⟩, ⟨6, 4, 4, 5, 1⟩,
   ⟨6, 4, 4, 6, 2⟩, ⟨6, 4, 4, 7, 1⟩, ⟨6, 4, 7, 0, 1⟩, ⟨6, 4, 7, 1, 2⟩, ⟨6, 4, 7, 2, 1⟩,
   ⟨6, 4, 7, 3, 1⟩, ⟨6, 4, 7, 4, 2⟩, ⟨6, 4, 7, 5, 1⟩, ⟨6, 6, 5, 0, 1⟩, ⟨6, 6, 5, 3, 2⟩,
   ⟨6, 6, 5, 6, 1⟩, ⟨6, 6, 6, 0, 1⟩, ⟨6, 6, 6, 1, 2⟩, ⟨6, 6, 6, 2, 1⟩, ⟨6, 6, 6, 3, 2⟩,
   ⟨6, 6, 6, 4, 1⟩, ⟨6, 6, 6, 5, 2⟩, ⟨6, 6, 6, 6, 1⟩, ⟨6, 6, 6, 7, 2⟩, ⟨6, 6, 6, 8, 1⟩,
   ⟨6, 7, 4, 2, 1⟩, ⟨6, 7, 4, 3, 1⟩, ⟨6, 7, 4, 5, 2⟩, ⟨6, 7, 4, 6, 2⟩, ⟨6, 7, 4, 8, 1⟩,
   ⟨6, 7, 4, 9, 1⟩, ⟨6, 7, 5, 0, 2⟩, ⟨6, 7, 5, 3, 1⟩, ⟨6, 7, 5, 6, 2⟩, ⟨6, 9, 5, 0, 1⟩,
   ⟨6, 9, 5, 1, 1⟩, ⟨6, 9, 5, 2, 2⟩, ⟨6, 9, 5, 3, 2⟩, ⟨6, 9, 5, 4, 2⟩, ⟨6, 9, 5, 5, 1⟩,
   ⟨6, 9, 5, 6, 1⟩, ⟨6, 9, 5, 7, 1⟩, ⟨6, 9, 5, 8, 2⟩, ⟨6, 10, 5, 0, 2⟩, ⟨6, 10, 5, 1, 2⟩,
   ⟨6, 10, 5, 2, 1⟩, ⟨6, 10, 5, 3, 1⟩, ⟨6, 10, 5, 4, 1⟩, ⟨6, 10, 5, 5, 2⟩, ⟨6, 10, 5, 6, 2⟩,
   ⟨6, 10, 5, 7, 2⟩, ⟨6, 10, 5, 8, 1⟩, ⟨6, 10, 7, 0, 1⟩, ⟨6, 10, 7, 9, 1⟩, ⟨6, 12, 5, 0, 2⟩,
   ⟨6, 12, 5, 2, 1⟩, ⟨6, 12, 5, 3, 2⟩, ⟨6, 12, 5, 4, 1⟩, ⟨6, 12, 5, 5, 2⟩, ⟨6, 12, 5, 6, 1⟩,
   ⟨6, 12, 5, 7, 2⟩, ⟨6, 12, 5, 8, 1⟩, ⟨6, 12, 5, 9, 1⟩, ⟨6, 12, 5, 10, 1⟩, ⟨6, 12, 7, 0, 2⟩,
   ⟨6, 12, 7, 1, 1⟩, ⟨6, 12, 7, 2, 2⟩, ⟨6, 12, 7, 9, 2⟩, ⟨6, 12, 7, 10, 1⟩, ⟨6, 12, 7, 11, 2⟩,
   ⟨6, 13, 4, 2, 1⟩, ⟨6, 13, 4, 3, 2⟩, ⟨6, 13, 4, 4, 1⟩, ⟨6, 13, 4, 11, 1⟩, ⟨6, 13, 4, 12, 2⟩,
   ⟨6, 13, 4, 13, 1⟩, ⟨6, 13, 5, 0, 1⟩, ⟨6, 13, 5, 2, 2⟩, ⟨6, 13, 5, 3, 1⟩, ⟨6, 13, 5, 4, 2⟩,
   ⟨6, 13, 5, 5, 1⟩, ⟨6, 13, 5, 6, 2⟩, ⟨6, 13, 5, 7, 1⟩, ⟨6, 13, 5, 8, 2⟩, ⟨6, 13, 5, 9, 2⟩,
   ⟨6, 13, 5, 10, 2⟩, ⟨6, 13, 7, 0, 1⟩, ⟨6, 13, 7, 1, 2⟩, ⟨6, 13, 7, 2, 1⟩, ⟨6, 13, 7, 9, 1⟩,
   ⟨6, 13, 7, 10, 2⟩, ⟨6, 13, 7, 11, 1⟩, ⟨6, 15, 5, 0, 2⟩, ⟨6, 15, 5, 1, 2⟩, ⟨6, 15, 5, 9, 2⟩,
   ⟨6, 15, 5, 10, 2⟩, ⟨6, 16, 4, 2, 1⟩, ⟨6, 16, 4, 3, 1⟩, ⟨6, 16, 4, 5, 1⟩, ⟨6, 16, 4, 6, 1⟩,
   ⟨6, 16, 4, 11, 1⟩, ⟨6, 16, 4, 12, 1⟩, ⟨6, 16, 4, 14, 1⟩, ⟨6, 16, 4, 15, 1⟩, ⟨6, 16, 5, 0, 1⟩,
   ⟨6, 16, 5, 1, 1⟩, ⟨6, 16, 5, 9, 1⟩, ⟨6, 16, 5, 10, 1⟩]

theorem wellFormed_termsN₄ : wellFormed termsN₄ = true := by
  decide +kernel

/-- The 218 terms of the strict transform at `N_5` over `𝔽_3`. -/
def termsN₅ : List Term :=
  [⟨2, 9, 1, 0, 1⟩, ⟨2, 12, 1, 0, 2⟩, ⟨2, 12, 1, 3, 2⟩, ⟨2, 13, 1, 1, 1⟩, ⟨2, 14, 1, 2, 2⟩,
   ⟨2, 15, 1, 0, 1⟩, ⟨2, 15, 1, 3, 1⟩, ⟨2, 15, 1, 6, 1⟩, ⟨2, 16, 1, 1, 1⟩, ⟨2, 16, 1, 4, 2⟩,
   ⟨2, 17, 1, 5, 1⟩, ⟨2, 18, 1, 6, 2⟩, ⟨2, 19, 1, 7, 1⟩, ⟨2, 20, 1, 8, 2⟩, ⟨2, 24, 1, 9, 1⟩,
   ⟨2, 25, 1, 10, 1⟩, ⟨3, 1, 3, 1, 2⟩, ⟨3, 2, 3, 2, 1⟩, ⟨3, 3, 3, 0, 2⟩, ⟨3, 4, 3, 1, 2⟩,
   ⟨3, 6, 3, 3, 2⟩, ⟨3, 7, 3, 4, 2⟩, ⟨3, 8, 2, 0, 2⟩, ⟨3, 9, 2, 0, 1⟩, ⟨3, 11, 2, 0, 1⟩,
   ⟨3, 11, 2, 3, 1⟩, ⟨3, 12, 2, 0, 2⟩, ⟨3, 12, 2, 1, 2⟩, ⟨3, 12, 2, 3, 2⟩, ⟨3, 13, 2, 1, 1⟩,
   ⟨3, 13, 2, 2, 1⟩, ⟨3, 14, 2, 0, 2⟩, ⟨3, 14, 2, 2, 2⟩, ⟨3, 14, 2, 3, 2⟩, ⟨3, 14, 2, 6, 2⟩,
   ⟨3, 15, 2, 0, 1⟩, ⟨3, 15, 2, 1, 2⟩, ⟨3, 15, 2, 3, 1⟩, ⟨3, 15, 2, 4, 1⟩, ⟨3, 15, 2, 6, 1⟩,
   ⟨3, 16, 2, 1, 1⟩, ⟨3, 16, 2, 4, 2⟩, ⟨3, 16, 2, 5, 2⟩, ⟨3, 17, 2, 5, 1⟩, ⟨3, 17, 2, 6, 1⟩,
   ⟨3, 18, 2, 6, 2⟩, ⟨3, 18, 2, 7, 2⟩, ⟨3, 19, 2, 7, 1⟩, ⟨3, 19, 2, 8, 1⟩, ⟨3, 20, 2, 8, 2⟩,
   ⟨3, 23, 2, 9, 2⟩, ⟨3, 24, 2, 9, 1⟩, ⟨3, 24, 2, 10, 2⟩, ⟨3, 25, 2, 10, 1⟩, ⟨5, 2, 6, 0, 1⟩,
   ⟨5, 5, 6, 0, 1⟩, ⟨5, 5, 6, 3, 1⟩, ⟨5, 6, 4, 0, 2⟩, ⟨5, 6, 6, 1, 2⟩, ⟨5, 7, 6, 2, 1⟩,
   ⟨5, 8, 6, 3, 1⟩, ⟨5, 9, 4, 0, 2⟩, ⟨5, 9, 4, 3, 1⟩, ⟨5, 9, 6, 4, 2⟩, ⟨5, 10, 4, 1, 2⟩,
   ⟨5, 10, 6, 5, 1⟩, ⟨5, 11, 4, 2, 1⟩, ⟨5, 11, 6, 0, 1⟩, ⟨5, 12, 4, 0, 1⟩, ⟨5, 12, 4, 3, 1⟩,
   ⟨5, 12, 4, 6, 2⟩, ⟨5, 13, 4, 4, 1⟩, ⟨5, 14, 4, 2, 2⟩, ⟨5, 14, 4, 5, 2⟩, ⟨5, 14, 6, 0, 1⟩,
   ⟨5, 15, 4, 0, 1⟩, ⟨5, 15, 4, 3, 1⟩, ⟨5, 15, 4, 6, 2⟩, ⟨5, 15, 6, 1, 2⟩, ⟨5, 16, 4, 1, 1⟩,
   ⟨5, 16, 4, 4, 2⟩, ⟨5, 16, 4, 7, 2⟩, ⟨5, 16, 6, 2, 1⟩, ⟨5, 17, 4, 5, 1⟩, ⟨5, 17, 4, 8, 1⟩,
   ⟨5, 18, 4, 6, 2⟩, ⟨5, 19, 4, 7, 1⟩, ⟨5, 20, 4, 8, 2⟩, ⟨5, 20, 6, 9, 1⟩, ⟨5, 21, 4, 9, 2⟩,
   ⟨5, 22, 4, 10, 2⟩, ⟨5, 23, 6, 9, 1⟩, ⟨5, 24, 4, 9, 1⟩, ⟨5, 24, 6, 10, 2⟩, ⟨5, 25, 4, 10, 1⟩,
   ⟨5, 25, 6, 11, 1⟩, ⟨6, 2, 6, 2, 1⟩, ⟨6, 2, 7, 0, 1⟩, ⟨6, 3, 6, 3, 1⟩, ⟨6, 4, 4, 2, 1⟩,
   ⟨6, 4, 6, 1, 2⟩, ⟨6, 4, 6, 4, 1⟩, ⟨6, 4, 7, 0, 2⟩, ⟨6, 5, 4, 3, 2⟩, ⟨6, 5, 5, 0, 1⟩,
   ⟨6, 5, 7, 0, 1⟩, ⟨6, 5, 7, 1, 1⟩, ⟨6, 5, 7, 3, 1⟩, ⟨6, 6, 4, 4, 1⟩, ⟨6, 6, 5, 0, 2⟩,
   ⟨6, 6, 6, 0, 1⟩, ⟨6, 6, 6, 3, 1⟩, ⟨6, 6, 7, 1, 2⟩, ⟨6, 6, 7, 2, 2⟩, ⟨6, 7, 4, 2, 1⟩,
   ⟨6, 7, 4, 5, 1⟩, ⟨6, 7, 6, 1, 2⟩, ⟨6, 7, 6, 4, 2⟩, ⟨6, 7, 7, 2, 1⟩, ⟨6, 7, 7, 3, 2⟩,
   ⟨6, 8, 4, 3, 1⟩, ⟨6, 8, 4, 6, 2⟩, ⟨6, 8, 5, 0, 1⟩, ⟨6, 8, 5, 3, 2⟩, ⟨6, 8, 6, 2, 1⟩,
   ⟨6, 8, 7, 3, 1⟩, ⟨6, 8, 7, 4, 1⟩, ⟨6, 9, 4, 7, 1⟩, ⟨6, 9, 5, 0, 2⟩, ⟨6, 9, 5, 1, 1⟩,
   ⟨6, 9, 5, 3, 1⟩, ⟨6, 9, 6, 3, 2⟩, ⟨6, 9, 6, 6, 1⟩, ⟨6, 9, 7, 4, 2⟩, ⟨6, 9, 7, 5, 2⟩,
   ⟨6, 10, 4, 5, 2⟩, ⟨6, 10, 5, 1, 2⟩, ⟨6, 10, 5, 2, 2⟩, ⟨6, 10, 6, 4, 1⟩, ⟨6, 10, 7, 5, 1⟩,
   ⟨6, 11, 4, 6, 2⟩, ⟨6, 11, 5, 0, 2⟩, ⟨6, 11, 5, 2, 1⟩, ⟨6, 11, 5, 3, 2⟩, ⟨6, 11, 5, 6, 1⟩,
   ⟨6, 11, 6, 5, 2⟩, ⟨6, 11, 7, 0, 1⟩, ⟨6, 12, 5, 0, 1⟩, ⟨6, 12, 5, 3, 1⟩, ⟨6, 12, 5, 4, 2⟩,
   ⟨6, 12, 5, 6, 2⟩, ⟨6, 12, 6, 6, 1⟩, ⟨6, 13, 4, 2, 1⟩, ⟨6, 13, 4, 8, 1⟩, ⟨6, 13, 5, 2, 1⟩,
   ⟨6, 13, 5, 4, 1⟩, ⟨6, 13, 5, 5, 1⟩, ⟨6, 13, 6, 7, 2⟩, ⟨6, 13, 7, 0, 2⟩, ⟨6, 14, 4, 3, 2⟩,
   ⟨6, 14, 4, 9, 1⟩, ⟨6, 14, 5, 0, 2⟩, ⟨6, 14, 5, 2, 2⟩, ⟨6, 14, 5, 3, 2⟩, ⟨6, 14, 5, 5, 2⟩,
   ⟨6, 14, 5, 6, 1⟩, ⟨6, 14, 6, 8, 1⟩, ⟨6, 14, 7, 0, 1⟩, ⟨6, 14, 7, 1, 1⟩, ⟨6, 15, 4, 4, 1⟩,
   ⟨6, 15, 5, 0, 1⟩, ⟨6, 15, 5, 1, 2⟩, ⟨6, 15, 5, 3, 1⟩, ⟨6, 15, 5, 4, 1⟩, ⟨6, 15, 5, 6, 2⟩,
   ⟨6, 15, 5, 7, 1⟩, ⟨6, 15, 7, 1, 2⟩, ⟨6, 15, 7, 2, 2⟩, ⟨6, 16, 4, 2, 1⟩, ⟨6, 16, 5, 1, 1⟩,
   ⟨6, 16, 5, 4, 2⟩, ⟨6, 16, 5, 5, 2⟩, ⟨6, 16, 5, 7, 2⟩, ⟨6, 16, 5, 8, 2⟩, ⟨6, 16, 7, 2, 1⟩,
   ⟨6, 17, 4, 3, 1⟩, ⟨6, 17, 5, 5, 1⟩, ⟨6, 17, 5, 6, 1⟩, ⟨6, 17, 5, 8, 1⟩, ⟨6, 18, 5, 6, 2⟩,
   ⟨6, 18, 5, 7, 2⟩, ⟨6, 19, 4, 5, 1⟩, ⟨6, 19, 5, 7, 1⟩, ⟨6, 19, 5, 8, 1⟩, ⟨6, 20, 4, 6, 1⟩,
   ⟨6, 20, 5, 8, 2⟩, ⟨6, 20, 5, 9, 1⟩, ⟨6, 20, 7, 9, 1⟩, ⟨6, 21, 5, 9, 2⟩, ⟨6, 21, 5, 10, 1⟩,
   ⟨6, 22, 4, 11, 1⟩, ⟨6, 22, 5, 10, 2⟩, ⟨6, 22, 7, 9, 2⟩, ⟨6, 23, 4, 12, 2⟩, ⟨6, 23, 5, 9, 2⟩,
   ⟨6, 23, 7, 9, 1⟩, ⟨6, 23, 7, 10, 1⟩, ⟨6, 24, 4, 13, 1⟩, ⟨6, 24, 5, 9, 1⟩, ⟨6, 24, 5, 10, 2⟩,
   ⟨6, 24, 7, 10, 2⟩, ⟨6, 24, 7, 11, 2⟩, ⟨6, 25, 4, 11, 1⟩, ⟨6, 25, 5, 10, 1⟩, ⟨6, 25, 7, 11, 1⟩,
   ⟨6, 26, 4, 12, 1⟩, ⟨6, 28, 4, 14, 1⟩, ⟨6, 29, 4, 15, 1⟩]

theorem wellFormed_termsN₅ : wellFormed termsN₅ = true := by
  decide +kernel

/-- The 218 terms of the strict transform at `R` over `𝔽_3`. -/
def termsR : List Term :=
  [⟨2, 9, 1, 8, 1⟩, ⟨2, 12, 1, 11, 2⟩, ⟨2, 12, 1, 14, 2⟩, ⟨2, 13, 1, 13, 1⟩, ⟨2, 14, 1, 15, 2⟩,
   ⟨2, 15, 1, 14, 1⟩, ⟨2, 15, 1, 17, 1⟩, ⟨2, 15, 1, 20, 1⟩, ⟨2, 16, 1, 16, 1⟩, ⟨2, 16, 1, 19, 2⟩,
   ⟨2, 17, 1, 21, 1⟩, ⟨2, 18, 1, 23, 2⟩, ⟨2, 19, 1, 25, 1⟩, ⟨2, 20, 1, 27, 2⟩, ⟨2, 24, 1, 32, 1⟩,
   ⟨2, 25, 1, 34, 1⟩, ⟨3, 1, 3, 2, 2⟩, ⟨3, 2, 3, 4, 1⟩, ⟨3, 3, 3, 3, 2⟩, ⟨3, 4, 3, 5, 2⟩,
   ⟨3, 6, 3, 9, 2⟩, ⟨3, 7, 3, 11, 2⟩, ⟨3, 8, 2, 7, 2⟩, ⟨3, 9, 2, 8, 1⟩, ⟨3, 11, 2, 10, 1⟩,
   ⟨3, 11, 2, 13, 1⟩, ⟨3, 12, 2, 11, 2⟩, ⟨3, 12, 2, 12, 2⟩, ⟨3, 12, 2, 14, 2⟩, ⟨3, 13, 2, 13, 1⟩,
   ⟨3, 13, 2, 14, 1⟩, ⟨3, 14, 2, 13, 2⟩, ⟨3, 14, 2, 15, 2⟩, ⟨3, 14, 2, 16, 2⟩, ⟨3, 14, 2, 19, 2⟩,
   ⟨3, 15, 2, 14, 1⟩, ⟨3, 15, 2, 15, 2⟩, ⟨3, 15, 2, 17, 1⟩, ⟨3, 15, 2, 18, 1⟩, ⟨3, 15, 2, 20, 1⟩,
   ⟨3, 16, 2, 16, 1⟩, ⟨3, 16, 2, 19, 2⟩, ⟨3, 16, 2, 20, 2⟩, ⟨3, 17, 2, 21, 1⟩, ⟨3, 17, 2, 22, 1⟩,
   ⟨3, 18, 2, 23, 2⟩, ⟨3, 18, 2, 24, 2⟩, ⟨3, 19, 2, 25, 1⟩, ⟨3, 19, 2, 26, 1⟩, ⟨3, 20, 2, 27, 2⟩,
   ⟨3, 23, 2, 31, 2⟩, ⟨3, 24, 2, 32, 1⟩, ⟨3, 24, 2, 33, 2⟩, ⟨3, 25, 2, 34, 1⟩, ⟨5, 2, 6, 3, 1⟩,
   ⟨5, 5, 6, 6, 1⟩, ⟨5, 5, 6, 9, 1⟩, ⟨5, 6, 4, 5, 2⟩, ⟨5, 6, 6, 8, 2⟩, ⟨5, 7, 6, 10, 1⟩,
   ⟨5, 8, 6, 12, 1⟩, ⟨5, 9, 4, 8, 2⟩, ⟨5, 9, 4, 11, 1⟩, ⟨5, 9, 6, 14, 2⟩, ⟨5, 10, 4, 10, 2⟩,
   ⟨5, 10, 6, 16, 1⟩, ⟨5, 11, 4, 12, 1⟩, ⟨5, 11, 6, 12, 1⟩, ⟨5, 12, 4, 11, 1⟩, ⟨5, 12, 4, 14, 1⟩,
   ⟨5, 12, 4, 17, 2⟩, ⟨5, 13, 4, 16, 1⟩, ⟨5, 14, 4, 15, 2⟩, ⟨5, 14, 4, 18, 2⟩, ⟨5, 14, 6, 15, 1⟩,
   ⟨5, 15, 4, 14, 1⟩, ⟨5, 15, 4, 17, 1⟩, ⟨5, 15, 4, 20, 2⟩, ⟨5, 15, 6, 17, 2⟩, ⟨5, 16, 4, 16, 1⟩,
   ⟨5, 16, 4, 19, 2⟩, ⟨5, 16, 4, 22, 2⟩, ⟨5, 16, 6, 19, 1⟩, ⟨5, 17, 4, 21, 1⟩, ⟨5, 17, 4, 24, 1⟩,
   ⟨5, 18, 4, 23, 2⟩, ⟨5, 19, 4, 25, 1⟩, ⟨5, 20, 4, 27, 2⟩, ⟨5, 20, 6, 30, 1⟩, ⟨5, 21, 4, 29, 2⟩,
   ⟨5, 22, 4, 31, 2⟩, ⟨5, 23, 6, 33, 1⟩, ⟨5, 24, 4, 32, 1⟩, ⟨5, 24, 6, 35, 2⟩, ⟨5, 25, 4, 34, 1⟩,
   ⟨5, 25, 6, 37, 1⟩, ⟨6, 2, 6, 4, 1⟩, ⟨6, 2, 7, 3, 1⟩, ⟨6, 3, 6, 6, 1⟩, ⟨6, 4, 4, 4, 1⟩,
   ⟨6, 4, 6, 5, 2⟩, ⟨6, 4, 6, 8, 1⟩, ⟨6, 4, 7, 5, 2⟩, ⟨6, 5, 4, 6, 2⟩, ⟨6, 5, 5, 4, 1⟩,
   ⟨6, 5, 7, 6, 1⟩, ⟨6, 5, 7, 7, 1⟩, ⟨6, 5, 7, 9, 1⟩, ⟨6, 6, 4, 8, 1⟩, ⟨6, 6, 5, 5, 2⟩,
   ⟨6, 6, 6, 6, 1⟩, ⟨6, 6, 6, 9, 1⟩, ⟨6, 6, 7, 8, 2⟩, ⟨6, 6, 7, 9, 2⟩, ⟨6, 7, 4, 7, 1⟩,
   ⟨6, 7, 4, 10, 1⟩, ⟨6, 7, 6, 8, 2⟩, ⟨6, 7, 6, 11, 2⟩, ⟨6, 7, 7, 10, 1⟩, ⟨6, 7, 7, 11, 2⟩,
   ⟨6, 8, 4, 9, 1⟩, ⟨6, 8, 4, 12, 2⟩, ⟨6, 8, 5, 7, 1⟩, ⟨6, 8, 5, 10, 2⟩, ⟨6, 8, 6, 10, 1⟩,
   ⟨6, 8, 7, 12, 1⟩, ⟨6, 8, 7, 13, 1⟩, ⟨6, 9, 4, 14, 1⟩, ⟨6, 9, 5, 8, 2⟩, ⟨6, 9, 5, 9, 1⟩,
   ⟨6, 9, 5, 11, 1⟩, ⟨6, 9, 6, 12, 2⟩, ⟨6, 9, 6, 15, 1⟩, ⟨6, 9, 7, 14, 2⟩, ⟨6, 9, 7, 15, 2⟩,
   ⟨6, 10, 4, 13, 2⟩, ⟨6, 10, 5, 10, 2⟩, ⟨6, 10, 5, 11, 2⟩, ⟨6, 10, 6, 14, 1⟩, ⟨6, 10, 7, 16, 1⟩,
   ⟨6, 11, 4, 15, 2⟩, ⟨6, 11, 5, 10, 2⟩, ⟨6, 11, 5, 12, 1⟩, ⟨6, 11, 5, 13, 2⟩, ⟨6, 11, 5, 16, 1⟩,
   ⟨6, 11, 6, 16, 2⟩, ⟨6, 11, 7, 12, 1⟩, ⟨6, 12, 5, 11, 1⟩, ⟨6, 12, 5, 14, 1⟩, ⟨6, 12, 5, 15, 2⟩,
   ⟨6, 12, 5, 17, 2⟩, ⟨6, 12, 6, 18, 1⟩, ⟨6, 13, 4, 13, 1⟩, ⟨6, 13, 4, 19, 1⟩, ⟨6, 13, 5, 14, 1⟩,
   ⟨6, 13, 5, 16, 1⟩, ⟨6, 13, 5, 17, 1⟩, ⟨6, 13, 6, 20, 2⟩, ⟨6, 13, 7, 14, 2⟩, ⟨6, 14, 4, 15, 2⟩,
   ⟨6, 14, 4, 21, 1⟩, ⟨6, 14, 5, 13, 2⟩, ⟨6, 14, 5, 15, 2⟩, ⟨6, 14, 5, 16, 2⟩, ⟨6, 14, 5, 18, 2⟩,
   ⟨6, 14, 5, 19, 1⟩, ⟨6, 14, 6, 22, 1⟩, ⟨6, 14, 7, 15, 1⟩, ⟨6, 14, 7, 16, 1⟩, ⟨6, 15, 4, 17, 1⟩,
   ⟨6, 15, 5, 14, 1⟩, ⟨6, 15, 5, 15, 2⟩, ⟨6, 15, 5, 17, 1⟩, ⟨6, 15, 5, 18, 1⟩, ⟨6, 15, 5, 20, 2⟩,
   ⟨6, 15, 5, 21, 1⟩, ⟨6, 15, 7, 17, 2⟩, ⟨6, 15, 7, 18, 2⟩, ⟨6, 16, 4, 16, 1⟩, ⟨6, 16, 5, 16, 1⟩,
   ⟨6, 16, 5, 19, 2⟩, ⟨6, 16, 5, 20, 2⟩, ⟨6, 16, 5, 22, 2⟩, ⟨6, 16, 5, 23, 2⟩, ⟨6, 16, 7, 19, 1⟩,
   ⟨6, 17, 4, 18, 1⟩, ⟨6, 17, 5, 21, 1⟩, ⟨6, 17, 5, 22, 1⟩, ⟨6, 17, 5, 24, 1⟩, ⟨6, 18, 5, 23, 2⟩,
   ⟨6, 18, 5, 24, 2⟩, ⟨6, 19, 4, 22, 1⟩, ⟨6, 19, 5, 25, 1⟩, ⟨6, 19, 5, 26, 1⟩, ⟨6, 20, 4, 24, 1⟩,
   ⟨6, 20, 5, 27, 2⟩, ⟨6, 20, 5, 28, 1⟩, ⟨6, 20, 7, 30, 1⟩, ⟨6, 21, 5, 29, 2⟩, ⟨6, 21, 5, 30, 1⟩,
   ⟨6, 22, 4, 31, 1⟩, ⟨6, 22, 5, 31, 2⟩, ⟨6, 22, 7, 32, 2⟩, ⟨6, 23, 4, 33, 2⟩, ⟨6, 23, 5, 31, 2⟩,
   ⟨6, 23, 7, 33, 1⟩, ⟨6, 23, 7, 34, 1⟩, ⟨6, 24, 4, 35, 1⟩, ⟨6, 24, 5, 32, 1⟩, ⟨6, 24, 5, 33, 2⟩,
   ⟨6, 24, 7, 35, 2⟩, ⟨6, 24, 7, 36, 2⟩, ⟨6, 25, 4, 34, 1⟩, ⟨6, 25, 5, 34, 1⟩, ⟨6, 25, 7, 37, 1⟩,
   ⟨6, 26, 4, 36, 1⟩, ⟨6, 28, 4, 40, 1⟩, ⟨6, 29, 4, 42, 1⟩]

theorem wellFormed_termsR : wellFormed termsR = true := by
  decide +kernel

end Lists

/-! ### The germ and its strict transforms -/

section Germ

variable {R : Type*} [CommRing R]

/-- The factor `Q = (x_2 - x_0)^2 - x_0^5` of note 114. -/
def germQ (x₀ x₂ : R) : R :=
  (x₂ - x₀) ^ 2 - x₀ ^ 5

/-- The germ `W_9 = (z^3 + F)^2 + x_0^9 x_1 x_2^2 z^4 + x_0 x_1^6 x_2^4 z + x_0^3 x_1^7 x_2^3` of
note 114, with `F = x_0 x_1^3 x_2^2`. -/
def germW₉ (x₀ x₁ x₂ z : R) : R :=
  (z ^ 3 + germF x₀ x₁ x₂) ^ 2 + x₀ ^ 9 * x₁ * x₂ ^ 2 * z ^ 4 + x₀ * x₁ ^ 6 * x₂ ^ 4 * z +
    x₀ ^ 3 * x₁ ^ 7 * x₂ ^ 3

/-- The germ `V = W_9 + x_0^3 x_1^4 x_2^4 Q^2` of Theorem 114.9 of note 114, at the point `ξ_0`. -/
def germV (x₀ x₁ x₂ z : R) : R :=
  germW₉ x₀ x₁ x₂ z + x₀ ^ 3 * x₁ ^ 4 * x₂ ^ 4 * germQ x₀ x₂ ^ 2

/-- The strict transform of `V` in the chart of step (a), before the translation. -/
def germNz (y₀ y₁ y₂ z : R) : R :=
  evalTerms termsNz y₀ y₁ y₂ z

/-- The strict transform at `N`. -/
def germN (y₀ y₁ y₂ Z : R) : R :=
  evalTerms termsN y₀ y₁ y₂ Z

/-- The strict transform at `N_0`. -/
def germN₀ (y₀ y₁ y₂ z : R) : R :=
  evalTerms termsN₀ y₀ y₁ y₂ z

/-- The strict transform at `N_1`. -/
def germN₁ (y₀ y₁ y₂ z : R) : R :=
  evalTerms termsN₁ y₀ y₁ y₂ z

/-- The strict transform at `N_2`. -/
def germN₂ (y₀ y₁ y₂ z : R) : R :=
  evalTerms termsN₂ y₀ y₁ y₂ z

/-- The strict transform over `N_2` in the chart of step (a), before the translation. -/
def germN₃z (y₀ y₁ y₂ z : R) : R :=
  evalTerms termsN₃z y₀ y₁ y₂ z

/-- The strict transform at `N_3`. -/
def germN₃ (y₀ y₁ y₂ Z : R) : R :=
  evalTerms termsN₃ y₀ y₁ y₂ Z

/-- The strict transform at `N_4`. -/
def germN₄ (y₀ y₁ y₂ z : R) : R :=
  evalTerms termsN₄ y₀ y₁ y₂ z

/-- The strict transform at `N_5`. -/
def germN₅ (y₀ y₁ y₂ z : R) : R :=
  evalTerms termsN₅ y₀ y₁ y₂ z

/-- The strict transform at `R`. -/
def germR (y₀ y₁ y₂ z : R) : R :=
  evalTerms termsR y₀ y₁ y₂ z

/-- The step `N → N_0`, step (b): the divisorial step `Z = y_0 z`. -/
theorem germN_divisorial (y₀ y₁ y₂ z : R) :
    germN y₀ y₁ y₂ (y₀ * z) = y₀ ^ 6 * germN₀ y₀ y₁ y₂ z := by
  simp only [germN, germN₀, evalTerms, sumTerms, Term.eval, termsN, termsN₀]
  push_cast
  ring

/-- The step `N_0 → N_1`, step (c): the origin of the chart of `y_0`. -/
theorem germN₀_chart (y₀ y₁ y₂ z : R) :
    germN₀ y₀ (y₀ * y₁) (y₀ * y₂) (y₀ * z) = y₀ ^ 6 * germN₁ y₀ y₁ y₂ z := by
  simp only [germN₀, germN₁, evalTerms, sumTerms, Term.eval, termsN₀, termsN₁]
  push_cast
  ring

/-- The step `N_1 → N_2`, step (d): the origin of the chart of `y_2`. -/
theorem germN₁_chart (y₀ y₁ y₂ z : R) :
    germN₁ (y₂ * y₀) (y₂ * y₁) y₂ (y₂ * z) = y₂ ^ 6 * germN₂ y₀ y₁ y₂ z := by
  simp only [germN₁, germN₂, evalTerms, sumTerms, Term.eval, termsN₁, termsN₂]
  push_cast
  ring

set_option maxRecDepth 20000 in
/-- The step `N_3 → N_4`, step (b): the divisorial step `Z = y_0 z`. -/
theorem germN₃_divisorial (y₀ y₁ y₂ z : R) :
    germN₃ y₀ y₁ y₂ (y₀ * z) = y₀ ^ 6 * germN₄ y₀ y₁ y₂ z := by
  simp only [germN₃, germN₄, evalTerms, sumTerms, Term.eval, termsN₃, termsN₄]
  push_cast
  ring

set_option maxRecDepth 20000 in
/-- The step `N_4 → N_5`, step (c): the origin of the chart of `y_0`. -/
theorem germN₄_chart (y₀ y₁ y₂ z : R) :
    germN₄ y₀ (y₀ * y₁) (y₀ * y₂) (y₀ * z) = y₀ ^ 6 * germN₅ y₀ y₁ y₂ z := by
  simp only [germN₄, germN₅, evalTerms, sumTerms, Term.eval, termsN₄, termsN₅]
  push_cast
  ring

set_option maxRecDepth 20000 in
/-- The step `N_5 → R`, step (d): the origin of the chart of `y_2`. -/
theorem germN₅_chart (y₀ y₁ y₂ z : R) :
    germN₅ (y₂ * y₀) (y₂ * y₁) y₂ (y₂ * z) = y₂ ^ 6 * germR y₀ y₁ y₂ z := by
  simp only [germN₅, germR, evalTerms, sumTerms, Term.eval, termsN₅, termsR]
  push_cast
  ring

end Germ

/-! ### The identities in characteristic `3` -/

section CharThree

variable {R : Type*} [CommRing R] [CharP R 3]

/-- The expansion of the germ `V` at `ξ_0` in characteristic `3`, with 13 terms. -/
theorem germV_eq_termsξ₀ (x₀ x₁ x₂ z : R) :
    germV x₀ x₁ x₂ z = evalTerms termsξ₀ x₀ x₁ x₂ z := by
  simp only [germV, germW₉, germQ, germF, evalTerms, sumTerms, Term.eval, termsξ₀]
  push_cast
  linear_combination (-x₀ ^ 10 * x₁ ^ 4 * x₂ ^ 4 + x₀ ^ 9 * x₁ ^ 4 * x₂ ^ 5 -
    x₀ ^ 8 * x₁ ^ 4 * x₂ ^ 6 - 2 * x₀ ^ 6 * x₁ ^ 4 * x₂ ^ 5 + 2 * x₀ ^ 5 * x₁ ^ 4 * x₂ ^ 6 -
    2 * x₀ ^ 4 * x₁ ^ 4 * x₂ ^ 7) *
    (OneRise.three_eq_zero (R := R))

/-- The chart of step (a) over `ξ_0`, before the translation: `x_1 = y_0 y_1`, `x_2 = y_0 (1 + y_2)`
and `z = y_0 z'`. -/
theorem germV_chart_pre (y₀ y₁ y₂ z : R) :
    germV y₀ (y₀ * y₁) (y₀ * (1 + y₂)) (y₀ * z) = y₀ ^ 6 * germNz y₀ y₁ y₂ z := by
  simp only [germV, germW₉, germQ, germF, germNz, evalTerms, sumTerms, Term.eval, termsNz]
  push_cast
  linear_combination (y₀ ^ 21 * y₁ ^ 4 * y₂ ^ 3 - y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 6 +
    2 * y₀ ^ 21 * y₁ ^ 4 * y₂ ^ 2 - 3 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 5 + y₀ ^ 21 * y₁ ^ 4 * y₂ -
    4 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 4 + y₀ ^ 15 * y₁ ^ 4 * y₂ ^ 7 - 3 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 3 +
    2 * y₀ ^ 15 * y₁ ^ 4 * y₂ ^ 6 - y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 2 + y₀ ^ 15 * y₁ ^ 4 * y₂ ^ 5 +
    y₀ ^ 13 * y₁ ^ 7 * y₂ ^ 2 + y₀ ^ 12 * y₁ ^ 6 * y₂ ^ 3 * z + y₀ ^ 13 * y₁ ^ 7 * y₂ +
    y₀ ^ 12 * y₁ ^ 6 * y₂ ^ 3 + 2 * y₀ ^ 12 * y₁ ^ 6 * y₂ ^ 2 * z + 2 * y₀ ^ 12 * y₁ ^ 6 * y₂ ^ 2 +
    y₀ ^ 12 * y₁ ^ 6 * y₂ * z + y₀ ^ 12 * y₁ ^ 6 * y₂ + y₀ ^ 9 * y₁ ^ 3 * y₂ * z ^ 3) *
    (OneRise.three_eq_zero (R := R))

/-- The translation `z' = Z - y_0 y_1` at `N`, that is, `c = 1`. -/
theorem germNz_translate (y₀ y₁ y₂ Z : R) :
    germNz y₀ y₁ y₂ (Z - y₀ * y₁) = germN y₀ y₁ y₂ Z := by
  simp only [germNz, germN, evalTerms, sumTerms, Term.eval, termsNz, termsN]
  push_cast
  linear_combination (-2 * y₀ ^ 13 * y₁ ^ 4 * y₂ ^ 2 * Z - 3 * y₀ ^ 13 * y₁ ^ 4 * y₂ * Z +
    2 * y₀ ^ 12 * y₁ ^ 3 * y₂ ^ 2 * Z ^ 2 - 2 * y₀ ^ 13 * y₁ ^ 4 * Z +
    4 * y₀ ^ 12 * y₁ ^ 3 * y₂ * Z ^ 2 - 2 * y₀ ^ 11 * y₁ ^ 2 * y₂ ^ 2 * Z ^ 3 -
    y₀ ^ 7 * y₁ ^ 7 * y₂ ^ 4 + 2 * y₀ ^ 12 * y₁ ^ 3 * Z ^ 2 - 3 * y₀ ^ 11 * y₁ ^ 2 * y₂ * Z ^ 3 -
    2 * y₀ ^ 11 * y₁ ^ 2 * Z ^ 3 - y₀ ^ 7 * y₁ ^ 7 * y₂ - y₀ ^ 6 * y₁ ^ 6 * y₂ ^ 2 +
    2 * y₀ ^ 5 * y₁ ^ 5 * y₂ ^ 2 * Z + y₀ ^ 5 * y₁ ^ 5 * y₂ * Z -
    2 * y₀ ^ 4 * y₁ ^ 4 * y₂ ^ 2 * Z ^ 2 - y₀ ^ 4 * y₁ ^ 4 * y₂ * Z ^ 2 +
    3 * y₀ ^ 4 * y₁ ^ 4 * Z ^ 2 - 6 * y₀ ^ 3 * y₁ ^ 3 * Z ^ 3 + 5 * y₀ ^ 2 * y₁ ^ 2 * Z ^ 4 -
    2 * y₀ * y₁ * Z ^ 5) *
    (OneRise.three_eq_zero (R := R))

/-- The step `ξ_0 → N` of Theorem 114.9, step (a) with `c = 1`: the chart of `x_0` at `x_1' = 0`,
`x_2' = 1`, with `x_1 = y_0 y_1`, `x_2 = y_0 (1 + y_2)` and `z = y_0 (Z - y_0 y_1)`. -/
theorem germV_chart_N (y₀ y₁ y₂ Z : R) :
    germV y₀ (y₀ * y₁) (y₀ * (1 + y₂)) (y₀ * (Z - y₀ * y₁)) = y₀ ^ 6 * germN y₀ y₁ y₂ Z := by
  rw [germV_chart_pre, germNz_translate]

set_option maxRecDepth 20000 in
/-- The chart of step (a) over `N_2`, before the translation: `y_1 ↦ y_0 y_1`, `y_2 ↦ y_0 (1 + y_2)`
and `z ↦ y_0 z`. -/
theorem germN₂_chart_pre (y₀ y₁ y₂ z : R) :
    germN₂ y₀ (y₀ * y₁) (y₀ * (1 + y₂)) (y₀ * z) = y₀ ^ 6 * germN₃z y₀ y₁ y₂ z := by
  simp only [germN₂, germN₃z, evalTerms, sumTerms, Term.eval, termsN₂, termsN₃z]
  push_cast
  linear_combination (5 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 14 + 40 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 13 +
    186 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 12 + 602 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 11 +
    1430 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 10 + 2574 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 9 +
    4 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 12 + 7 * y₀ ^ 24 * y₁ ^ 7 * y₂ ^ 10 +
    3 * y₀ ^ 24 * y₁ ^ 6 * y₂ ^ 10 * z + 3575 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 8 +
    30 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 11 + 36 * y₀ ^ 24 * y₁ ^ 7 * y₂ ^ 9 +
    18 * y₀ ^ 24 * y₁ ^ 6 * y₂ ^ 9 * z + 3861 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 7 +
    121 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 10 + 110 * y₀ ^ 24 * y₁ ^ 7 * y₂ ^ 8 +
    55 * y₀ ^ 24 * y₁ ^ 6 * y₂ ^ 8 * z + 3241 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 6 +
    330 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 9 + 220 * y₀ ^ 24 * y₁ ^ 7 * y₂ ^ 7 +
    110 * y₀ ^ 24 * y₁ ^ 6 * y₂ ^ 7 * z + 3 * y₀ ^ 24 * y₁ ^ 5 * y₂ ^ 9 +
    6 * y₀ ^ 24 * y₁ ^ 4 * y₂ ^ 9 * z + 6 * y₀ ^ 24 * y₁ ^ 2 * y₂ ^ 9 * z ^ 3 +
    3 * y₀ ^ 24 * y₁ * y₂ ^ 9 * z ^ 4 + 2097 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 5 +
    649 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 8 + 308 * y₀ ^ 24 * y₁ ^ 7 * y₂ ^ 6 +
    154 * y₀ ^ 24 * y₁ ^ 6 * y₂ ^ 6 * z + 15 * y₀ ^ 24 * y₁ ^ 5 * y₂ ^ 8 +
    30 * y₀ ^ 24 * y₁ ^ 4 * y₂ ^ 8 * z + 30 * y₀ ^ 24 * y₁ ^ 2 * y₂ ^ 8 * z ^ 3 +
    15 * y₀ ^ 24 * y₁ * y₂ ^ 8 * z ^ 4 + 1027 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 4 +
    946 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 7 + 308 * y₀ ^ 24 * y₁ ^ 7 * y₂ ^ 5 +
    154 * y₀ ^ 24 * y₁ ^ 6 * y₂ ^ 5 * z + 40 * y₀ ^ 24 * y₁ ^ 5 * y₂ ^ 7 +
    80 * y₀ ^ 24 * y₁ ^ 4 * y₂ ^ 7 * z + 80 * y₀ ^ 24 * y₁ ^ 2 * y₂ ^ 7 * z ^ 3 +
    40 * y₀ ^ 24 * y₁ * y₂ ^ 7 * z ^ 4 + 3 * y₀ ^ 21 * y₁ ^ 6 * y₂ ^ 8 * z +
    368 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 3 + 1034 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 6 +
    220 * y₀ ^ 24 * y₁ ^ 7 * y₂ ^ 4 + 110 * y₀ ^ 24 * y₁ ^ 6 * y₂ ^ 4 * z +
    70 * y₀ ^ 24 * y₁ ^ 5 * y₂ ^ 6 + 140 * y₀ ^ 24 * y₁ ^ 4 * y₂ ^ 6 * z +
    140 * y₀ ^ 24 * y₁ ^ 2 * y₂ ^ 6 * z ^ 3 + 70 * y₀ ^ 24 * y₁ * y₂ ^ 6 * z ^ 4 +
    12 * y₀ ^ 21 * y₁ ^ 6 * y₂ ^ 7 * z + 91 * y₀ ^ 28 * y₁ ^ 4 * y₂ ^ 2 +
    847 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 5 + 110 * y₀ ^ 24 * y₁ ^ 7 * y₂ ^ 3 +
    55 * y₀ ^ 24 * y₁ ^ 6 * y₂ ^ 3 * z + 84 * y₀ ^ 24 * y₁ ^ 5 * y₂ ^ 5 +
    168 * y₀ ^ 24 * y₁ ^ 4 * y₂ ^ 5 * z + 168 * y₀ ^ 24 * y₁ ^ 2 * y₂ ^ 5 * z ^ 3 +
    84 * y₀ ^ 24 * y₁ * y₂ ^ 5 * z ^ 4 + 28 * y₀ ^ 21 * y₁ ^ 6 * y₂ ^ 6 * z +
    14 * y₀ ^ 28 * y₁ ^ 4 * y₂ + 513 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 4 + 36 * y₀ ^ 24 * y₁ ^ 7 * y₂ ^ 2 +
    18 * y₀ ^ 24 * y₁ ^ 6 * y₂ ^ 2 * z + 70 * y₀ ^ 24 * y₁ ^ 5 * y₂ ^ 4 +
    140 * y₀ ^ 24 * y₁ ^ 4 * y₂ ^ 4 * z + 140 * y₀ ^ 24 * y₁ ^ 2 * y₂ ^ 4 * z ^ 3 +
    70 * y₀ ^ 24 * y₁ * y₂ ^ 4 * z ^ 4 + 42 * y₀ ^ 21 * y₁ ^ 6 * y₂ ^ 5 * z +
    5 * y₀ ^ 21 * y₁ ^ 5 * y₂ ^ 7 + 2 * y₀ ^ 21 * y₁ ^ 4 * y₂ ^ 7 * z +
    2 * y₀ ^ 21 * y₁ ^ 2 * y₂ ^ 7 * z ^ 3 + 5 * y₀ ^ 21 * y₁ * y₂ ^ 7 * z ^ 4 + y₀ ^ 28 * y₁ ^ 4 +
    223 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 3 + 7 * y₀ ^ 24 * y₁ ^ 7 * y₂ + 3 * y₀ ^ 24 * y₁ ^ 6 * y₂ * z +
    40 * y₀ ^ 24 * y₁ ^ 5 * y₂ ^ 3 + 80 * y₀ ^ 24 * y₁ ^ 4 * y₂ ^ 3 * z +
    80 * y₀ ^ 24 * y₁ ^ 2 * y₂ ^ 3 * z ^ 3 + 40 * y₀ ^ 24 * y₁ * y₂ ^ 3 * z ^ 4 +
    42 * y₀ ^ 21 * y₁ ^ 6 * y₂ ^ 4 * z + 18 * y₀ ^ 21 * y₁ ^ 5 * y₂ ^ 6 +
    9 * y₀ ^ 21 * y₁ ^ 4 * y₂ ^ 6 * z + 9 * y₀ ^ 21 * y₁ ^ 2 * y₂ ^ 6 * z ^ 3 +
    18 * y₀ ^ 21 * y₁ * y₂ ^ 6 * z ^ 4 + 66 * y₀ ^ 25 * y₁ ^ 4 * y₂ ^ 2 +
    15 * y₀ ^ 24 * y₁ ^ 5 * y₂ ^ 2 + 30 * y₀ ^ 24 * y₁ ^ 4 * y₂ ^ 2 * z +
    30 * y₀ ^ 24 * y₁ ^ 2 * y₂ ^ 2 * z ^ 3 + 15 * y₀ ^ 24 * y₁ * y₂ ^ 2 * z ^ 4 +
    28 * y₀ ^ 21 * y₁ ^ 6 * y₂ ^ 3 * z + 37 * y₀ ^ 21 * y₁ ^ 5 * y₂ ^ 5 +
    18 * y₀ ^ 21 * y₁ ^ 4 * y₂ ^ 5 * z + 18 * y₀ ^ 21 * y₁ ^ 2 * y₂ ^ 5 * z ^ 3 +
    37 * y₀ ^ 21 * y₁ * y₂ ^ 5 * z ^ 4 + 3 * y₀ ^ 19 * y₁ ^ 4 * y₂ ^ 8 +
    2 * y₀ ^ 18 * y₁ ^ 6 * y₂ ^ 7 + 12 * y₀ ^ 25 * y₁ ^ 4 * y₂ + 3 * y₀ ^ 24 * y₁ ^ 5 * y₂ +
    6 * y₀ ^ 24 * y₁ ^ 4 * y₂ * z + 6 * y₀ ^ 24 * y₁ ^ 2 * y₂ * z ^ 3 +
    3 * y₀ ^ 24 * y₁ * y₂ * z ^ 4 + 12 * y₀ ^ 21 * y₁ ^ 6 * y₂ ^ 2 * z +
    46 * y₀ ^ 21 * y₁ ^ 5 * y₂ ^ 4 + 23 * y₀ ^ 21 * y₁ ^ 4 * y₂ ^ 4 * z +
    23 * y₀ ^ 21 * y₁ ^ 2 * y₂ ^ 4 * z ^ 3 + 46 * y₀ ^ 21 * y₁ * y₂ ^ 4 * z ^ 4 +
    15 * y₀ ^ 19 * y₁ ^ 4 * y₂ ^ 7 + 9 * y₀ ^ 18 * y₁ ^ 6 * y₂ ^ 6 + y₀ ^ 25 * y₁ ^ 4 +
    3 * y₀ ^ 21 * y₁ ^ 6 * y₂ * z + 37 * y₀ ^ 21 * y₁ ^ 5 * y₂ ^ 3 +
    18 * y₀ ^ 21 * y₁ ^ 4 * y₂ ^ 3 * z + 18 * y₀ ^ 21 * y₁ ^ 2 * y₂ ^ 3 * z ^ 3 +
    37 * y₀ ^ 21 * y₁ * y₂ ^ 3 * z ^ 4 + 39 * y₀ ^ 19 * y₁ ^ 4 * y₂ ^ 6 +
    18 * y₀ ^ 18 * y₁ ^ 6 * y₂ ^ 5 + 18 * y₀ ^ 21 * y₁ ^ 5 * y₂ ^ 2 +
    9 * y₀ ^ 21 * y₁ ^ 4 * y₂ ^ 2 * z + 9 * y₀ ^ 21 * y₁ ^ 2 * y₂ ^ 2 * z ^ 3 +
    18 * y₀ ^ 21 * y₁ * y₂ ^ 2 * z ^ 4 + 67 * y₀ ^ 19 * y₁ ^ 4 * y₂ ^ 5 +
    23 * y₀ ^ 18 * y₁ ^ 6 * y₂ ^ 4 + 2 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 5 +
    4 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 5 * z + 4 * y₀ ^ 18 * y₁ ^ 2 * y₂ ^ 5 * z ^ 3 +
    2 * y₀ ^ 18 * y₁ * y₂ ^ 5 * z ^ 4 + 5 * y₀ ^ 21 * y₁ ^ 5 * y₂ + 2 * y₀ ^ 21 * y₁ ^ 4 * y₂ * z +
    2 * y₀ ^ 21 * y₁ ^ 2 * y₂ * z ^ 3 + 5 * y₀ ^ 21 * y₁ * y₂ * z ^ 4 +
    77 * y₀ ^ 19 * y₁ ^ 4 * y₂ ^ 4 + 18 * y₀ ^ 18 * y₁ ^ 6 * y₂ ^ 3 +
    5 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 4 + 10 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 4 * z +
    10 * y₀ ^ 18 * y₁ ^ 2 * y₂ ^ 4 * z ^ 3 + 5 * y₀ ^ 18 * y₁ * y₂ ^ 4 * z ^ 4 +
    58 * y₀ ^ 19 * y₁ ^ 4 * y₂ ^ 3 + 9 * y₀ ^ 18 * y₁ ^ 6 * y₂ ^ 2 +
    6 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 3 + 13 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 3 * z +
    13 * y₀ ^ 18 * y₁ ^ 2 * y₂ ^ 3 * z ^ 3 + 6 * y₀ ^ 18 * y₁ * y₂ ^ 3 * z ^ 4 +
    2 * y₀ ^ 16 * y₁ ^ 4 * y₂ ^ 6 + 3 * y₀ ^ 15 * y₁ ^ 7 * y₂ ^ 4 + 2 * y₀ ^ 15 * y₁ ^ 6 * y₂ ^ 5 +
    y₀ ^ 15 * y₁ ^ 6 * y₂ ^ 4 * z + 28 * y₀ ^ 19 * y₁ ^ 4 * y₂ ^ 2 + 2 * y₀ ^ 18 * y₁ ^ 6 * y₂ +
    5 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 2 + 10 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 2 * z +
    10 * y₀ ^ 18 * y₁ ^ 2 * y₂ ^ 2 * z ^ 3 + 5 * y₀ ^ 18 * y₁ * y₂ ^ 2 * z ^ 4 +
    9 * y₀ ^ 16 * y₁ ^ 4 * y₂ ^ 5 + 6 * y₀ ^ 15 * y₁ ^ 7 * y₂ ^ 3 + 5 * y₀ ^ 15 * y₁ ^ 6 * y₂ ^ 4 +
    3 * y₀ ^ 15 * y₁ ^ 6 * y₂ ^ 3 * z + 8 * y₀ ^ 19 * y₁ ^ 4 * y₂ + 2 * y₀ ^ 18 * y₁ ^ 5 * y₂ +
    4 * y₀ ^ 18 * y₁ ^ 4 * y₂ * z + 4 * y₀ ^ 18 * y₁ ^ 2 * y₂ * z ^ 3 +
    2 * y₀ ^ 18 * y₁ * y₂ * z ^ 4 + 18 * y₀ ^ 16 * y₁ ^ 4 * y₂ ^ 4 +
    6 * y₀ ^ 15 * y₁ ^ 7 * y₂ ^ 2 + 6 * y₀ ^ 15 * y₁ ^ 6 * y₂ ^ 3 +
    3 * y₀ ^ 15 * y₁ ^ 6 * y₂ ^ 2 * z + y₀ ^ 19 * y₁ ^ 4 + 21 * y₀ ^ 16 * y₁ ^ 4 * y₂ ^ 3 +
    3 * y₀ ^ 15 * y₁ ^ 7 * y₂ + 5 * y₀ ^ 15 * y₁ ^ 6 * y₂ ^ 2 + y₀ ^ 15 * y₁ ^ 6 * y₂ * z +
    15 * y₀ ^ 16 * y₁ ^ 4 * y₂ ^ 2 + 2 * y₀ ^ 15 * y₁ ^ 6 * y₂ + 6 * y₀ ^ 16 * y₁ ^ 4 * y₂ +
    y₀ ^ 12 * y₁ ^ 6 * y₂ ^ 3 + y₀ ^ 12 * y₁ ^ 6 * y₂ ^ 2 * z +
    2 * y₀ ^ 12 * y₁ ^ 3 * y₂ ^ 3 * z ^ 3 + y₀ ^ 16 * y₁ ^ 4 + 2 * y₀ ^ 12 * y₁ ^ 6 * y₂ ^ 2 +
    y₀ ^ 12 * y₁ ^ 6 * y₂ * z + 4 * y₀ ^ 12 * y₁ ^ 3 * y₂ ^ 2 * z ^ 3 + y₀ ^ 12 * y₁ ^ 6 * y₂ +
    2 * y₀ ^ 12 * y₁ ^ 3 * y₂ * z ^ 3) *
    (OneRise.three_eq_zero (R := R))

set_option maxRecDepth 20000 in
/-- The translation `z' = Z - 2 y_0 y_1` at `N_3`, that is, `c = 2`. -/
theorem germN₃z_translate (y₀ y₁ y₂ Z : R) :
    germN₃z y₀ y₁ y₂ (Z - 2 * y₀ * y₁) = germN₃ y₀ y₁ y₂ Z := by
  simp only [germN₃z, germN₃, evalTerms, sumTerms, Term.eval, termsN₃z, termsN₃]
  push_cast
  linear_combination (5 * y₀ ^ 22 * y₁ ^ 5 * y₂ ^ 10 - y₀ ^ 19 * y₁ ^ 7 * y₂ ^ 11 +
    5 * y₀ ^ 22 * y₁ ^ 5 * y₂ ^ 9 - 6 * y₀ ^ 21 * y₁ ^ 5 * y₂ ^ 10 -
    11 * y₀ ^ 21 * y₁ ^ 4 * y₂ ^ 10 * Z - 2 * y₀ ^ 19 * y₁ ^ 7 * y₂ ^ 10 -
    6 * y₀ ^ 21 * y₁ ^ 5 * y₂ ^ 9 - 11 * y₀ ^ 21 * y₁ ^ 4 * y₂ ^ 9 * Z +
    8 * y₀ ^ 20 * y₁ ^ 4 * y₂ ^ 10 * Z + 8 * y₀ ^ 20 * y₁ ^ 3 * y₂ ^ 10 * Z ^ 2 -
    y₀ ^ 19 * y₁ ^ 7 * y₂ ^ 9 + 8 * y₀ ^ 20 * y₁ ^ 4 * y₂ ^ 9 * Z +
    8 * y₀ ^ 20 * y₁ ^ 3 * y₂ ^ 9 * Z ^ 2 - 2 * y₀ ^ 19 * y₁ ^ 5 * y₂ ^ 10 -
    4 * y₀ ^ 19 * y₁ ^ 3 * y₂ ^ 10 * Z ^ 2 - 3 * y₀ ^ 19 * y₁ ^ 2 * y₂ ^ 10 * Z ^ 3 -
    2 * y₀ ^ 19 * y₁ ^ 5 * y₂ ^ 9 - 4 * y₀ ^ 19 * y₁ ^ 3 * y₂ ^ 9 * Z ^ 2 -
    3 * y₀ ^ 19 * y₁ ^ 2 * y₂ ^ 9 * Z ^ 3 + 10 * y₀ ^ 19 * y₁ ^ 5 * y₂ ^ 8 -
    y₀ ^ 16 * y₁ ^ 7 * y₂ ^ 9 + 5 * y₀ ^ 19 * y₁ ^ 5 * y₂ ^ 7 - 3 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 8 -
    22 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 8 * Z + 10 * y₀ ^ 19 * y₁ ^ 5 * y₂ ^ 6 -
    6 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 7 - 11 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 7 * Z +
    4 * y₀ ^ 17 * y₁ ^ 4 * y₂ ^ 8 * Z + 16 * y₀ ^ 17 * y₁ ^ 3 * y₂ ^ 8 * Z ^ 2 +
    5 * y₀ ^ 19 * y₁ ^ 5 * y₂ ^ 5 - 3 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 6 -
    22 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 6 * Z + 8 * y₀ ^ 17 * y₁ ^ 4 * y₂ ^ 7 * Z +
    8 * y₀ ^ 17 * y₁ ^ 3 * y₂ ^ 7 * Z ^ 2 - y₀ ^ 16 * y₁ ^ 5 * y₂ ^ 8 -
    2 * y₀ ^ 16 * y₁ ^ 3 * y₂ ^ 8 * Z ^ 2 - 6 * y₀ ^ 16 * y₁ ^ 2 * y₂ ^ 8 * Z ^ 3 +
    5 * y₀ ^ 22 * y₁ ^ 5 * y₂ - y₀ ^ 19 * y₁ ^ 7 * y₂ ^ 2 + 10 * y₀ ^ 19 * y₁ ^ 5 * y₂ ^ 4 -
    6 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 5 - 11 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 5 * Z +
    4 * y₀ ^ 17 * y₁ ^ 4 * y₂ ^ 6 * Z + 16 * y₀ ^ 17 * y₁ ^ 3 * y₂ ^ 6 * Z ^ 2 -
    2 * y₀ ^ 16 * y₁ ^ 5 * y₂ ^ 7 - 4 * y₀ ^ 16 * y₁ ^ 3 * y₂ ^ 7 * Z ^ 2 -
    3 * y₀ ^ 16 * y₁ ^ 2 * y₂ ^ 7 * Z ^ 3 + 5 * y₀ ^ 22 * y₁ ^ 5 - 6 * y₀ ^ 21 * y₁ ^ 5 * y₂ -
    11 * y₀ ^ 21 * y₁ ^ 4 * y₂ * Z - 2 * y₀ ^ 19 * y₁ ^ 7 * y₂ + 5 * y₀ ^ 19 * y₁ ^ 5 * y₂ ^ 3 -
    3 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 4 - 22 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 4 * Z +
    8 * y₀ ^ 17 * y₁ ^ 4 * y₂ ^ 5 * Z + 8 * y₀ ^ 17 * y₁ ^ 3 * y₂ ^ 5 * Z ^ 2 +
    4 * y₀ ^ 16 * y₁ ^ 5 * y₂ ^ 6 - 2 * y₀ ^ 16 * y₁ ^ 3 * y₂ ^ 6 * Z ^ 2 -
    6 * y₀ ^ 16 * y₁ ^ 2 * y₂ ^ 6 * Z ^ 3 - 6 * y₀ ^ 21 * y₁ ^ 5 - 11 * y₀ ^ 21 * y₁ ^ 4 * Z +
    8 * y₀ ^ 20 * y₁ ^ 4 * y₂ * Z + 8 * y₀ ^ 20 * y₁ ^ 3 * y₂ * Z ^ 2 - y₀ ^ 19 * y₁ ^ 7 +
    10 * y₀ ^ 19 * y₁ ^ 5 * y₂ ^ 2 - 6 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 3 -
    11 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 3 * Z + 4 * y₀ ^ 17 * y₁ ^ 4 * y₂ ^ 4 * Z +
    16 * y₀ ^ 17 * y₁ ^ 3 * y₂ ^ 4 * Z ^ 2 - 2 * y₀ ^ 16 * y₁ ^ 5 * y₂ ^ 5 -
    4 * y₀ ^ 16 * y₁ ^ 3 * y₂ ^ 5 * Z ^ 2 - 3 * y₀ ^ 16 * y₁ ^ 2 * y₂ ^ 5 * Z ^ 3 -
    5 * y₀ ^ 15 * y₁ ^ 5 * y₂ ^ 6 - 11 * y₀ ^ 15 * y₁ ^ 4 * y₂ ^ 6 * Z + 8 * y₀ ^ 20 * y₁ ^ 4 * Z +
    8 * y₀ ^ 20 * y₁ ^ 3 * Z ^ 2 + 4 * y₀ ^ 19 * y₁ ^ 5 * y₂ - 4 * y₀ ^ 19 * y₁ ^ 3 * y₂ * Z ^ 2 -
    3 * y₀ ^ 19 * y₁ ^ 2 * y₂ * Z ^ 3 - 3 * y₀ ^ 18 * y₁ ^ 5 * y₂ ^ 2 -
    22 * y₀ ^ 18 * y₁ ^ 4 * y₂ ^ 2 * Z + 8 * y₀ ^ 17 * y₁ ^ 4 * y₂ ^ 3 * Z +
    8 * y₀ ^ 17 * y₁ ^ 3 * y₂ ^ 3 * Z ^ 2 - y₀ ^ 16 * y₁ ^ 5 * y₂ ^ 4 -
    2 * y₀ ^ 16 * y₁ ^ 3 * y₂ ^ 4 * Z ^ 2 - 6 * y₀ ^ 16 * y₁ ^ 2 * y₂ ^ 4 * Z ^ 3 +
    8 * y₀ ^ 14 * y₁ ^ 4 * y₂ ^ 6 * Z + 8 * y₀ ^ 14 * y₁ ^ 3 * y₂ ^ 6 * Z ^ 2 +
    9 * y₀ ^ 19 * y₁ ^ 5 - 4 * y₀ ^ 19 * y₁ ^ 3 * Z ^ 2 - 3 * y₀ ^ 19 * y₁ ^ 2 * Z ^ 3 -
    5 * y₀ ^ 18 * y₁ ^ 5 * y₂ - 10 * y₀ ^ 18 * y₁ ^ 4 * y₂ * Z +
    4 * y₀ ^ 17 * y₁ ^ 4 * y₂ ^ 2 * Z + 16 * y₀ ^ 17 * y₁ ^ 3 * y₂ ^ 2 * Z ^ 2 +
    9 * y₀ ^ 16 * y₁ ^ 5 * y₂ ^ 3 - 4 * y₀ ^ 16 * y₁ ^ 3 * y₂ ^ 3 * Z ^ 2 -
    3 * y₀ ^ 16 * y₁ ^ 2 * y₂ ^ 3 * Z ^ 3 - 2 * y₀ ^ 13 * y₁ ^ 5 * y₂ ^ 6 -
    4 * y₀ ^ 13 * y₁ ^ 3 * y₂ ^ 6 * Z ^ 2 - 3 * y₀ ^ 13 * y₁ ^ 2 * y₂ ^ 6 * Z ^ 3 -
    3 * y₀ ^ 18 * y₁ ^ 5 - 21 * y₀ ^ 18 * y₁ ^ 4 * Z + 8 * y₀ ^ 17 * y₁ ^ 4 * y₂ * Z +
    8 * y₀ ^ 17 * y₁ ^ 3 * y₂ * Z ^ 2 - y₀ ^ 16 * y₁ ^ 7 - y₀ ^ 16 * y₁ ^ 5 * y₂ ^ 2 -
    2 * y₀ ^ 16 * y₁ ^ 3 * y₂ ^ 2 * Z ^ 2 - 6 * y₀ ^ 16 * y₁ ^ 2 * y₂ ^ 2 * Z ^ 3 -
    3 * y₀ ^ 15 * y₁ ^ 5 * y₂ ^ 3 - 21 * y₀ ^ 15 * y₁ ^ 4 * y₂ ^ 3 * Z + 4 * y₀ ^ 17 * y₁ ^ 4 * Z +
    16 * y₀ ^ 17 * y₁ ^ 3 * Z ^ 2 - 2 * y₀ ^ 16 * y₁ ^ 5 * y₂ - 4 * y₀ ^ 16 * y₁ ^ 3 * y₂ * Z ^ 2 -
    3 * y₀ ^ 16 * y₁ ^ 2 * y₂ * Z ^ 3 + 4 * y₀ ^ 14 * y₁ ^ 4 * y₂ ^ 3 * Z +
    16 * y₀ ^ 14 * y₁ ^ 3 * y₂ ^ 3 * Z ^ 2 - y₀ ^ 10 * y₁ ^ 7 * y₂ ^ 5 + 4 * y₀ ^ 16 * y₁ ^ 5 -
    2 * y₀ ^ 16 * y₁ ^ 3 * Z ^ 2 - 6 * y₀ ^ 16 * y₁ ^ 2 * Z ^ 3 - y₀ ^ 13 * y₁ ^ 5 * y₂ ^ 3 -
    2 * y₀ ^ 13 * y₁ ^ 3 * y₂ ^ 3 * Z ^ 2 - 6 * y₀ ^ 13 * y₁ ^ 2 * y₂ ^ 3 * Z ^ 3 -
    2 * y₀ ^ 10 * y₁ ^ 7 * y₂ ^ 4 - 5 * y₀ ^ 15 * y₁ ^ 5 - 11 * y₀ ^ 15 * y₁ ^ 4 * Z -
    y₀ ^ 10 * y₁ ^ 7 * y₂ ^ 3 + 8 * y₀ ^ 14 * y₁ ^ 4 * Z + 8 * y₀ ^ 14 * y₁ ^ 3 * Z ^ 2 -
    y₀ ^ 10 * y₁ ^ 7 * y₂ ^ 2 - 6 * y₀ ^ 9 * y₁ ^ 6 * y₂ ^ 4 - 2 * y₀ ^ 13 * y₁ ^ 5 -
    4 * y₀ ^ 13 * y₁ ^ 3 * Z ^ 2 - 3 * y₀ ^ 13 * y₁ ^ 2 * Z ^ 3 - 2 * y₀ ^ 10 * y₁ ^ 7 * y₂ -
    5 * y₀ ^ 9 * y₁ ^ 6 * y₂ ^ 3 + 8 * y₀ ^ 8 * y₁ ^ 5 * y₂ ^ 4 * Z - y₀ ^ 10 * y₁ ^ 7 +
    8 * y₀ ^ 8 * y₁ ^ 5 * y₂ ^ 3 * Z - y₀ ^ 7 * y₁ ^ 7 * y₂ ^ 3 -
    4 * y₀ ^ 7 * y₁ ^ 4 * y₂ ^ 4 * Z ^ 2 - 6 * y₀ ^ 9 * y₁ ^ 6 * y₂ -
    4 * y₀ ^ 7 * y₁ ^ 4 * y₂ ^ 3 * Z ^ 2 - 5 * y₀ ^ 9 * y₁ ^ 6 + 8 * y₀ ^ 8 * y₁ ^ 5 * y₂ * Z +
    8 * y₀ ^ 8 * y₁ ^ 5 * Z - y₀ ^ 7 * y₁ ^ 7 - 4 * y₀ ^ 7 * y₁ ^ 4 * y₂ * Z ^ 2 -
    3 * y₀ ^ 6 * y₁ ^ 6 * y₂ ^ 2 - 4 * y₀ ^ 7 * y₁ ^ 4 * Z ^ 2 - 5 * y₀ ^ 6 * y₁ ^ 6 * y₂ +
    4 * y₀ ^ 5 * y₁ ^ 5 * y₂ ^ 2 * Z + 19 * y₀ ^ 6 * y₁ ^ 6 + 8 * y₀ ^ 5 * y₁ ^ 5 * y₂ * Z -
    2 * y₀ ^ 4 * y₁ ^ 4 * y₂ ^ 2 * Z ^ 2 - 60 * y₀ ^ 5 * y₁ ^ 5 * Z -
    4 * y₀ ^ 4 * y₁ ^ 4 * y₂ * Z ^ 2 + 78 * y₀ ^ 4 * y₁ ^ 4 * Z ^ 2 -
    53 * y₀ ^ 3 * y₁ ^ 3 * Z ^ 3 + 20 * y₀ ^ 2 * y₁ ^ 2 * Z ^ 4 - 4 * y₀ * y₁ * Z ^ 5) *
    (OneRise.three_eq_zero (R := R))

/-- The step `N_2 → N_3` of Theorem 114.9, step (a) with `c = 2`: `y_1 ↦ y_0 y_1`,
`y_2 ↦ y_0 (1 + y_2)` and `z ↦ y_0 (Z - 2 y_0 y_1)`. -/
theorem germN₂_chart (y₀ y₁ y₂ Z : R) :
    germN₂ y₀ (y₀ * y₁) (y₀ * (1 + y₂)) (y₀ * (Z - 2 * y₀ * y₁)) =
      y₀ ^ 6 * germN₃ y₀ y₁ y₂ Z := by
  rw [germN₂_chart_pre, germN₃z_translate]

end CharThree

/-! ### Coefficients of the sextic of a list -/

section Coefficients

theorem coeff_sumTerms : ∀ (L : List Term), (∀ m ∈ L, m.i ≤ 6) → keysDistinct L = true →
    ∀ m ∈ L, (sumTerms (X 0 : Poly) (X 1) (X 2) (X 3) L).coeff m.exp = (m.n : ZMod 3)
  | [], _, _, m, hm => by simp at hm
  | m' :: L, hi, hd, m, hm => by
    simp only [keysDistinct, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hd
    have hi' : ∀ m'' ∈ L, m''.i ≤ 6 := fun m'' hm'' => hi m'' (List.mem_cons_of_mem _ hm'')
    rw [sumTerms, Term.eval_X, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
    rcases List.mem_cons.mp hm with he | hmL
    · rw [he]
      have h0 : m'.exp ∉ (sumTerms (X 0 : Poly) (X 1) (X 2) (X 3) L).support := by
        rw [support_sumTerms L hi' hd.2]
        intro h
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
        obtain ⟨m'', ⟨hm'', -⟩, he'⟩ := h
        exact hd.1 m'' hm'' (Term.key_eq_of_exp_eq (hi m' (by simp)) (hi' m'' hm'') he'.symm)
      rw [ite_eq_left rfl, notMem_support_iff.mp h0, add_zero]
    · rw [ite_eq_right fun he => hd.1 m hmL
        (Term.key_eq_of_exp_eq (hi m' (by simp)) (hi' m hmL) he), zero_add]
      exact coeff_sumTerms L hi' hd.2 m hmL

/-- The coefficient of the monomial of a term of a well formed list in its sextic over `ZMod 3` is
the coefficient of the term. -/
theorem coeff_toPoly {L : List Term} (hL : wellFormed L = true) {m : Term} (hm : m ∈ L) :
    (toPoly L).coeff m.exp = (m.n : ZMod 3) := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  rw [toPoly, evalTerms, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, X_pow_eq_monomial,
    coeff_monomial, ite_eq_right, zero_add]
  · exact coeff_sumTerms L (fun m' hm' => (hL.1 m' hm').2) hL.2 m hm
  · intro h
    have h3 := DFunLike.congr_fun h 3
    rw [Finsupp.single_eq_same, Term.exp_apply_three] at h3
    have := (hL.1 m hm).1
    omega

/-- If the key of `m` is not the key of a live term of a well formed list, then the coefficient of
the monomial of `m` in the sextic of the list over `ZMod 3` is `0`. -/
theorem coeff_toPoly_eq_zero {L : List Term} (hL : wellFormed L = true) {m : Term}
    (hm : 1 ≤ m.i ∧ m.i ≤ 6)
    (h : (L.filter Term.live).all (fun m' => m'.key != m.key) = true) :
    (toPoly L).coeff m.exp = 0 := by
  rw [← notMem_support_iff, support_toPoly hL]
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
  refine ⟨fun he => ?_, fun m' hm' he => h m' hm' ?_⟩
  · have h3 := DFunLike.congr_fun he 3
    rw [Finsupp.single_eq_same, Term.exp_apply_three] at h3
    omega
  · exact Term.key_eq_of_exp_eq (hL.1 m' (List.mem_filter.mp hm').1).2 hm.2 he

end Coefficients

/-! ### The supports of the strict transforms -/

section Points

/-- The germ `V` at `ξ_0` over `ZMod 3`. -/
noncomputable def polyV : Poly := germV (X 0) (X 1) (X 2) (X 3)

/-- The strict transform in the chart of step (a) over `ξ_0`, before the translation, over `ZMod 3`.
-/
noncomputable def polyNz : Poly := germNz (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N` over `ZMod 3`. -/
noncomputable def polyN : Poly := germN (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_0` over `ZMod 3`. -/
noncomputable def polyN₀ : Poly := germN₀ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_1` over `ZMod 3`. -/
noncomputable def polyN₁ : Poly := germN₁ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_2` over `ZMod 3`. -/
noncomputable def polyN₂ : Poly := germN₂ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform in the chart of step (a) over `N_2`, before the translation, over `ZMod 3`.
-/
noncomputable def polyN₃z : Poly := germN₃z (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_3` over `ZMod 3`. -/
noncomputable def polyN₃ : Poly := germN₃ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_4` over `ZMod 3`. -/
noncomputable def polyN₄ : Poly := germN₄ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_5` over `ZMod 3`. -/
noncomputable def polyN₅ : Poly := germN₅ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `R` over `ZMod 3`. -/
noncomputable def polyR : Poly := germR (X 0) (X 1) (X 2) (X 3)

theorem polyV_eq : polyV = toPoly termsξ₀ := by
  rw [polyV, germV_eq_termsξ₀, toPoly]

theorem ptsOf_polyV : ptsOf polyV = suppOf termsξ₀ := by
  rw [polyV_eq]
  exact ptsOf_toPoly wellFormed_termsξ₀

theorem ptsOf_polyNz : ptsOf polyNz = suppOf termsNz :=
  ptsOf_toPoly wellFormed_termsNz

theorem ptsOf_polyN : ptsOf polyN = suppOf termsN :=
  ptsOf_toPoly wellFormed_termsN

theorem ptsOf_polyN₀ : ptsOf polyN₀ = suppOf termsN₀ :=
  ptsOf_toPoly wellFormed_termsN₀

theorem ptsOf_polyN₁ : ptsOf polyN₁ = suppOf termsN₁ :=
  ptsOf_toPoly wellFormed_termsN₁

theorem ptsOf_polyN₂ : ptsOf polyN₂ = suppOf termsN₂ :=
  ptsOf_toPoly wellFormed_termsN₂

theorem ptsOf_polyN₃z : ptsOf polyN₃z = suppOf termsN₃z :=
  ptsOf_toPoly wellFormed_termsN₃z

theorem ptsOf_polyN₃ : ptsOf polyN₃ = suppOf termsN₃ :=
  ptsOf_toPoly wellFormed_termsN₃

theorem ptsOf_polyN₄ : ptsOf polyN₄ = suppOf termsN₄ :=
  ptsOf_toPoly wellFormed_termsN₄

theorem ptsOf_polyN₅ : ptsOf polyN₅ = suppOf termsN₅ :=
  ptsOf_toPoly wellFormed_termsN₅

theorem ptsOf_polyR : ptsOf polyR = suppOf termsR :=
  ptsOf_toPoly wellFormed_termsR

end Points

/-! ### The solvable vertices -/

section Vertices

variable {R : Type*} [CommRing R] [CharP R 3]

/-- The slope for `(1, 1, 1)` over `ξ_0` in the chart of step (a), before the translation, is `2`.
-/
theorem phi_Nz : phi (ptsOf polyNz) 1 = 2 := by
  rw [ptsOf_polyNz, ← toW_one]
  exact phi_suppOf wellFormed_termsNz (p := 2) (q := 1) (by decide +kernel) (by norm_num)

/-- The first solvable vertex. The part of level `2` for `(1, 1, 1)` before the translation at `N`
is `z^6 + 2 y_0^3 y_1^3 z^3 + y_0^6 y_1^6 = (z + y_0 y_1)^6` in characteristic `3`. -/
theorem vertex_Nz (y₀ y₁ y₂ z : R) :
    evalTerms (level termsNz 2 1) y₀ y₁ y₂ z = (z + y₀ * y₁) ^ 6 := by
  rw [show level termsNz 2 1 = [⟨3, 3, 3, 0, 2⟩, ⟨6, 6, 6, 0, 1⟩] by decide +kernel]
  simp only [evalTerms, sumTerms, Term.eval]
  push_cast
  linear_combination (-2 * y₀ ^ 5 * y₁ ^ 5 * z - 5 * y₀ ^ 4 * y₁ ^ 4 * z ^ 2 -
    6 * y₀ ^ 3 * y₁ ^ 3 * z ^ 3 - 5 * y₀ ^ 2 * y₁ ^ 2 * z ^ 4 - 2 * y₀ * y₁ * z ^ 5) *
    (OneRise.three_eq_zero (R := R))

/-- The slope for `(1, 1, 1)` over `N_2` in the chart of step (a), before the translation, is `2`.
-/
theorem phi_N₃z : phi (ptsOf polyN₃z) 1 = 2 := by
  rw [ptsOf_polyN₃z, ← toW_one]
  exact phi_suppOf wellFormed_termsN₃z (p := 2) (q := 1) (by decide +kernel) (by norm_num)

/-- The second solvable vertex. The part of level `2` for `(1, 1, 1)` before the translation at
`N_3` is `z^6 + y_0^3 y_1^3 z^3 + y_0^6 y_1^6 = (z + 2 y_0 y_1)^6` in characteristic `3`. -/
theorem vertex_N₃z (y₀ y₁ y₂ z : R) :
    evalTerms (level termsN₃z 2 1) y₀ y₁ y₂ z = (z + 2 * y₀ * y₁) ^ 6 := by
  rw [show level termsN₃z 2 1 = [⟨3, 3, 3, 0, 1⟩, ⟨6, 6, 6, 0, 1⟩] by decide +kernel]
  simp only [evalTerms, sumTerms, Term.eval]
  push_cast
  linear_combination (-21 * y₀ ^ 6 * y₁ ^ 6 - 64 * y₀ ^ 5 * y₁ ^ 5 * z -
    80 * y₀ ^ 4 * y₁ ^ 4 * z ^ 2 - 53 * y₀ ^ 3 * y₁ ^ 3 * z ^ 3 - 20 * y₀ ^ 2 * y₁ ^ 2 * z ^ 4 -
    4 * y₀ * y₁ * z ^ 5) *
    (OneRise.three_eq_zero (R := R))

end Vertices

/-! ### The slope data in the coordinates of the note -/

section Data

/-- The slopes at `ξ_0` in the coordinate `z`: `δ = 2` and `μ = (1/5, 1/2, 1/2)`. -/
theorem zData_ξ₀ : zData (ptsOf polyV) {0, 2} = ⟨2, ![1 / 5, 1 / 2, 1 / 2], {0, 2}⟩ := by
  rw [ptsOf_polyV]
  exact zData_suppOf wellFormed_termsξ₀ _ (p := 2) (q := 1) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 5) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 1) (q₂ := 2) (by decide +kernel) (by norm_num)

/-- The slopes at `N` in the coordinate `Z`: `δ = 7/3` and `μ = (1, 1/2, 0)`. -/
theorem zData_N : zData (ptsOf polyN) {0} = ⟨7 / 3, ![1, 1 / 2, 0], {0}⟩ := by
  rw [ptsOf_polyN]
  exact zData_suppOf wellFormed_termsN _ (p := 7) (q := 3) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 1) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

/-- The slopes at `N_0` in the coordinate `z`: `δ = 4/3` and `μ = (0, 1/2, 0)`. -/
theorem zData_N₀ : zData (ptsOf polyN₀) {0} = ⟨4 / 3, ![0, 1 / 2, 0], {0}⟩ := by
  rw [ptsOf_polyN₀]
  exact zData_suppOf wellFormed_termsN₀ _ (p := 4) (q := 3) (by decide +kernel) (by norm_num)
    (p₀ := 0) (q₀ := 1) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

/-- The slopes at `N_1` in the coordinate `z`: `δ = 8/5` and `μ = (1/3, 1/2, 0)`. -/
theorem zData_N₁ : zData (ptsOf polyN₁) {0} = ⟨8 / 5, ![1 / 3, 1 / 2, 0], {0}⟩ := by
  rw [ptsOf_polyN₁]
  exact zData_suppOf wellFormed_termsN₁ _ (p := 8) (q := 5) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 3) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

/-- The slopes at `N_2` in the coordinate `z`: `δ = 2` and `μ = (1/3, 1/2, 3/5)`. -/
theorem zData_N₂ : zData (ptsOf polyN₂) {0, 2} = ⟨2, ![1 / 3, 1 / 2, 3 / 5], {0, 2}⟩ := by
  rw [ptsOf_polyN₂]
  exact zData_suppOf wellFormed_termsN₂ _ (p := 2) (q := 1) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 3) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 3) (q₂ := 5) (by decide +kernel) (by norm_num)

/-- The slopes at `N_3` in the coordinate `Z`: `δ = 7/3` and `μ = (1, 1/2, 0)`. -/
theorem zData_N₃ : zData (ptsOf polyN₃) {0} = ⟨7 / 3, ![1, 1 / 2, 0], {0}⟩ := by
  rw [ptsOf_polyN₃]
  exact zData_suppOf wellFormed_termsN₃ _ (p := 7) (q := 3) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 1) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

/-- The slopes at `N_4` in the coordinate `z`: `δ = 4/3` and `μ = (0, 1/2, 0)`. -/
theorem zData_N₄ : zData (ptsOf polyN₄) {0} = ⟨4 / 3, ![0, 1 / 2, 0], {0}⟩ := by
  rw [ptsOf_polyN₄]
  exact zData_suppOf wellFormed_termsN₄ _ (p := 4) (q := 3) (by decide +kernel) (by norm_num)
    (p₀ := 0) (q₀ := 1) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

/-- The slopes at `N_5` in the coordinate `z`: `δ = 3/2` and `μ = (1/3, 1/2, 0)`. -/
theorem zData_N₅ : zData (ptsOf polyN₅) {0} = ⟨3 / 2, ![1 / 3, 1 / 2, 0], {0}⟩ := by
  rw [ptsOf_polyN₅]
  exact zData_suppOf wellFormed_termsN₅ _ (p := 3) (q := 2) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 3) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

/-- The slopes at `R` in the coordinate `z`: `δ = 2` and `μ = (1/3, 1/2, 1/2)`. -/
theorem zData_R : zData (ptsOf polyR) {0, 2} = ⟨2, ![1 / 3, 1 / 2, 1 / 2], {0, 2}⟩ := by
  rw [ptsOf_polyR]
  exact zData_suppOf wellFormed_termsR _ (p := 2) (q := 1) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 3) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 1) (q₂ := 2) (by decide +kernel) (by norm_num)

/-- The data at `N_0` are the divisorial step at the index `0` of the data at `N`, as Lemma 3.42.3
of the handbook gives. -/
theorem zData_N₀_eq_divStep :
    zData (ptsOf polyN₀) {0} = (zData (ptsOf polyN) {0}).divStep 0 := by
  rw [zData_N₀, zData_N]
  simp only [Data.divStep, Data.mk.injEq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
    and_true]
  refine ⟨by norm_num, funext fun l => ?_⟩
  fin_cases l <;> simp [Function.update]

/-- The data at `N_4` are the divisorial step at the index `0` of the data at `N_3`. -/
theorem zData_N₄_eq_divStep :
    zData (ptsOf polyN₄) {0} = (zData (ptsOf polyN₃) {0}).divStep 0 := by
  rw [zData_N₄, zData_N₃]
  simp only [Data.divStep, Data.mk.injEq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
    and_true]
  refine ⟨by norm_num, funext fun l => ?_⟩
  fin_cases l <;> simp [Function.update]

theorem ω_ξ₀ : (zData (ptsOf polyV) {0, 2}).ω = 13 / 10 := by
  rw [zData_ξ₀]
  simp [Data.ω]
  norm_num

theorem ω_N : (zData (ptsOf polyN) {0}).ω = 4 / 3 := by
  rw [zData_N]
  simp [Data.ω]
  norm_num

theorem ω_N₀ : (zData (ptsOf polyN₀) {0}).ω = 4 / 3 := by
  rw [zData_N₀]
  simp [Data.ω]

theorem ω_N₁ : (zData (ptsOf polyN₁) {0}).ω = 19 / 15 := by
  rw [zData_N₁]
  simp [Data.ω]
  norm_num

theorem ω_N₂ : (zData (ptsOf polyN₂) {0, 2}).ω = 16 / 15 := by
  rw [zData_N₂]
  simp [Data.ω]
  norm_num

theorem ω_N₃ : (zData (ptsOf polyN₃) {0}).ω = 4 / 3 := by
  rw [zData_N₃]
  simp [Data.ω]
  norm_num

theorem ω_N₄ : (zData (ptsOf polyN₄) {0}).ω = 4 / 3 := by
  rw [zData_N₄]
  simp [Data.ω]

theorem ω_N₅ : (zData (ptsOf polyN₅) {0}).ω = 7 / 6 := by
  rw [zData_N₅]
  simp [Data.ω]
  norm_num

theorem ω_R : (zData (ptsOf polyR) {0, 2}).ω = 7 / 6 := by
  rw [zData_R]
  simp [Data.ω]
  norm_num

/-- The slope data of the branch `ξ_0, N, N_0, N_1, N_2, N_3, N_4, N_5, R` of Theorem 114.9, each in
the coordinate of the note. The value after `R` is not used. -/
noncomputable def branchData : ℕ → Data (Fin 3)
  | 0 => zData (ptsOf polyV) {0, 2}
  | 1 => zData (ptsOf polyN) {0}
  | 2 => zData (ptsOf polyN₀) {0}
  | 3 => zData (ptsOf polyN₁) {0}
  | 4 => zData (ptsOf polyN₂) {0, 2}
  | 5 => zData (ptsOf polyN₃) {0}
  | 6 => zData (ptsOf polyN₄) {0}
  | 7 => zData (ptsOf polyN₅) {0}
  | _ => zData (ptsOf polyR) {0, 2}

/-- The rise `ω(ξ_0) = 13/10 < 4/3 = ω(N)` in the coordinates of the note. -/
theorem rise_ξ₀_N : (zData (ptsOf polyV) {0, 2}).ω < (zData (ptsOf polyN) {0}).ω := by
  rw [ω_ξ₀, ω_N]
  norm_num

/-- The rise `ω(N_2) = 16/15 < 4/3 = ω(N_3)` in the coordinates of the note. -/
theorem rise_N₂_N₃ : (zData (ptsOf polyN₂) {0, 2}).ω < (zData (ptsOf polyN₃) {0}).ω := by
  rw [ω_N₂, ω_N₃]
  norm_num

/-- The values of `ω` on the branch, in the coordinates of the note:
`13/10, 4/3, 4/3, 19/15, 16/15, 4/3, 4/3, 7/6, 7/6`. The steps `ξ_0 → N` and `N_2 → N_3` are rises,
and the other six steps are not rises. -/
theorem branchData_two_rises :
    IsRise branchData 0 ∧ ¬ IsRise branchData 1 ∧ ¬ IsRise branchData 2 ∧
      ¬ IsRise branchData 3 ∧ IsRise branchData 4 ∧ ¬ IsRise branchData 5 ∧
      ¬ IsRise branchData 6 ∧ ¬ IsRise branchData 7 := by
  simp only [IsRise, branchData, ω_ξ₀, ω_N, ω_N₀, ω_N₁, ω_N₂, ω_N₃, ω_N₄, ω_N₅, ω_R]
  norm_num

end Data

/-! ### The shadow and the gap -/

section Shadow

/-- The terms with `c = 0`, that is, the terms that stay after the restriction to `y_2 = 0`. -/
def shadowTerms (L : List Term) : List Term :=
  L.filter fun m => m.c == 0

theorem sumTerms_shadow {R : Type*} [CommRing R] (y₀ y₁ y₂ z : R) :
    ∀ L : List Term, sumTerms y₀ y₁ 0 z L = sumTerms y₀ y₁ y₂ z (shadowTerms L)
  | [] => rfl
  | m :: L => by
    have ih := sumTerms_shadow y₀ y₁ y₂ z L
    unfold shadowTerms at ih ⊢
    by_cases h : m.c = 0
    · rw [List.filter_cons_of_pos (by simp [h])]
      simp only [sumTerms, ih, Term.eval, h, pow_zero, mul_one]
    · rw [List.filter_cons_of_neg (by simp [h])]
      simp only [sumTerms, ih, Term.eval, zero_pow h, mul_zero, zero_mul, zero_add]

/-- The restriction of the sextic of a list to `y_2 = 0` is the sextic of its terms with `c = 0`. -/
theorem evalTerms_shadow {R : Type*} [CommRing R] (L : List Term) (y₀ y₁ y₂ z : R) :
    evalTerms L y₀ y₁ 0 z = evalTerms (shadowTerms L) y₀ y₁ y₂ z := by
  unfold evalTerms
  rw [sumTerms_shadow y₀ y₁ y₂ z]

/-- The shadow of the strict transform at `N`: its restriction to `y_2 = 0`, over `ZMod 3`. -/
noncomputable def shadowN : Poly := germN (X 0) (X 1) 0 (X 3)

/-- The shadow of the strict transform at `N_3`: its restriction to `y_2 = 0`, over `ZMod 3`. -/
noncomputable def shadowN₃ : Poly := germN₃ (X 0) (X 1) 0 (X 3)

theorem shadowN_eq : shadowN = toPoly (shadowTerms termsN) :=
  evalTerms_shadow termsN (X 0) (X 1) (X 2) (X 3)

theorem shadowN₃_eq : shadowN₃ = toPoly (shadowTerms termsN₃) :=
  evalTerms_shadow termsN₃ (X 0) (X 1) (X 2) (X 3)

theorem wellFormed_shadowN : wellFormed (shadowTerms termsN) = true := by
  decide +kernel

theorem wellFormed_shadowN₃ : wellFormed (shadowTerms termsN₃) = true := by
  decide +kernel

/-- The slope of the shadow at `N` for `(1, 1, 1)` in the coordinate `Z`: `σ_z(N) = 12/5`. The
minimum is at the term `y_0^6 y_1^6` of `a_5`. -/
theorem sigma_N : phi (ptsOf shadowN) 1 = 12 / 5 := by
  rw [shadowN_eq, ptsOf_toPoly wellFormed_shadowN, ← toW_one]
  exact phi_suppOf wellFormed_shadowN (p := 12) (q := 5) (by decide +kernel) (by norm_num)

/-- The slope of the shadow at `N_3` for `(1, 1, 1)` in the coordinate `Z`: `σ_z(N_3) = 7/3`. The
minimum is at the term `y_0^7 y_1^7` of `a_6`, the echo of `P`. -/
theorem sigma_N₃ : phi (ptsOf shadowN₃) 1 = 7 / 3 := by
  rw [shadowN₃_eq, ptsOf_toPoly wellFormed_shadowN₃, ← toW_one]
  exact phi_suppOf wellFormed_shadowN₃ (p := 7) (q := 3) (by decide +kernel) (by norm_num)

/-- The value `τ = ω(ξ) + ∑_(l ∈ E') μ_l(ξ')` of a step `ξ → ξ'` (handbook, Definition 3.44.3 (4)).
-/
noncomputable def tau (D D' : Data (Fin 3)) : ℝ :=
  D.ω + ∑ l ∈ D'.E, D'.μ l

/-- A step is a rise if and only if `τ < δ(ξ')`. -/
theorem lt_ω_iff_tau_lt (D D' : Data (Fin 3)) : D.ω < D'.ω ↔ tau D D' < D'.δ := by
  simp only [tau, Data.ω]
  constructor <;> intro h <;> linarith

/-- The value `τ = 13/10 + 1 = 23/10` of the step `ξ_0 → N`. -/
theorem tau_ξ₀_N : tau (zData (ptsOf polyV) {0, 2}) (zData (ptsOf polyN) {0}) = 23 / 10 := by
  rw [tau, ω_ξ₀, zData_N]
  norm_num

/-- The value `τ = 16/15 + 1 = 31/15` of the step `N_2 → N_3`. -/
theorem tau_N₂_N₃ : tau (zData (ptsOf polyN₂) {0, 2}) (zData (ptsOf polyN₃) {0}) = 31 / 15 := by
  rw [tau, ω_N₂, zData_N₃]
  norm_num

/-- The gap `σ_z - τ = 12/5 - 23/10 = 1/10` of the first rise. -/
theorem gap_N :
    phi (ptsOf shadowN) 1 - tau (zData (ptsOf polyV) {0, 2}) (zData (ptsOf polyN) {0}) =
      1 / 10 := by
  rw [sigma_N, tau_ξ₀_N]
  norm_num

/-- The gap `σ_z - τ = 7/3 - 31/15 = 4/15` of the second rise. -/
theorem gap_N₃ :
    phi (ptsOf shadowN₃) 1 - tau (zData (ptsOf polyN₂) {0, 2}) (zData (ptsOf polyN₃) {0}) =
      4 / 15 := by
  rw [sigma_N₃, tau_N₂_N₃]
  norm_num

/-- At `N_3` the slope `δ = 7/3` in the coordinate `Z` is equal to the slope `σ_z` of the shadow. -/
theorem delta_N₃_eq_sigma : (zData (ptsOf polyN₃) {0}).δ = phi (ptsOf shadowN₃) 1 := by
  simp only [zData_N₃, sigma_N₃]

end Shadow

/-! ### The breaker at `N_2` -/

section Breaker

/-- The slope at `N_2` for the weight `(0, 1, 1)` in the coordinate `z`: `δ(1_12) = 3/2`. -/
theorem delta₁₂_N₂ : phi (ptsOf polyN₂) (toW (0, 1, 1)) = 3 / 2 := by
  rw [ptsOf_polyN₂]
  exact phi_suppOf wellFormed_termsN₂ (p := 3) (q := 2) (by decide +kernel) (by norm_num)

/-- The only live term at `N_2` with `(b + c) / i < 5/3` is the term `y_0^7 y_1^4 y_2^5` of `a_6`,
the breaker of note 114. -/
theorem breaker_N₂ :
    termsN₂.filter (fun m => m.live && decide (3 * (m.b + m.c) < 5 * m.i)) =
      [⟨6, 7, 4, 5, 1⟩] := by
  decide +kernel

/-- The coefficient of the breaker `y_0^7 y_1^4 y_2^5` in `a_6` at `N_2` is `1`. -/
theorem coeff_N₂_breaker : polyN₂.coeff (⟨6, 7, 4, 5, 1⟩ : Term).exp = 1 := by
  rw [show polyN₂ = toPoly termsN₂ from rfl,
    coeff_toPoly (m := ⟨6, 7, 4, 5, 1⟩) wellFormed_termsN₂ (by decide +kernel)]
  simp

end Breaker

/-! ### The echo of `P` -/

section Echo

/-- Before the translation at `N_3`, the coefficient of `y_0^7 y_1^7` in `a_6` is `0`. -/
theorem coeff_N₃z_a₆ : polyN₃z.coeff (⟨6, 7, 7, 0, 0⟩ : Term).exp = 0 := by
  rw [show polyN₃z = toPoly termsN₃z from rfl]
  exact coeff_toPoly_eq_zero (m := ⟨6, 7, 7, 0, 0⟩) wellFormed_termsN₃z (by decide)
    (by decide +kernel)

/-- Before the translation at `N_3`, the coefficient of `y_0^6 y_1^6` in `a_5` is `1`. -/
theorem coeff_N₃z_a₅ : polyN₃z.coeff (⟨5, 6, 6, 0, 1⟩ : Term).exp = 1 := by
  rw [show polyN₃z = toPoly termsN₃z from rfl,
    coeff_toPoly (m := ⟨5, 6, 6, 0, 1⟩) wellFormed_termsN₃z (by decide +kernel)]
  simp

/-- After the translation at `N_3`, the coefficient of `y_0^7 y_1^7` in `a_6` is `1`. -/
theorem coeff_N₃_a₆ : polyN₃.coeff (⟨6, 7, 7, 0, 1⟩ : Term).exp = 1 := by
  rw [show polyN₃ = toPoly termsN₃ from rfl,
    coeff_toPoly (m := ⟨6, 7, 7, 0, 1⟩) wellFormed_termsN₃ (by decide +kernel)]
  simp

/-- At `R`, the coefficient of the echo `y_0^2 y_1^7 y_2^3` in `a_6` is `1`. -/
theorem coeff_R_a₆ : polyR.coeff (⟨6, 2, 7, 3, 1⟩ : Term).exp = 1 := by
  rw [show polyR = toPoly termsR from rfl,
    coeff_toPoly (m := ⟨6, 2, 7, 3, 1⟩) wellFormed_termsR (by decide +kernel)]
  simp

/-- At `R`, the coefficient of `y_0^2 y_1^6 y_2^3` in `a_5` is `1`. -/
theorem coeff_R_a₅ : polyR.coeff (⟨5, 2, 6, 3, 1⟩ : Term).exp = 1 := by
  rw [show polyR = toPoly termsR from rfl,
    coeff_toPoly (m := ⟨5, 2, 6, 3, 1⟩) wellFormed_termsR (by decide +kernel)]
  simp

end Echo

/-! ### The link to `δ` under preparedness -/

section Prepared

/-- The first rise of Theorem 114.9, for the slope data `dataOf` of the handbook, under the
hypothesis that the coordinates of the note at `ξ_0` and at `N` are prepared for `(1, 1, 1)` and the
`e_l`. The preparedness is not proved here. -/
theorem rise_ξ₀_of_isPrepared {Γ Γ' : Type*} {supp : Γ → Finset (Pt (Fin 3))}
    {supp' : Γ' → Finset (Pt (Fin 3))} {z : Γ} {z' : Γ'} (h : IsPrepared supp dataWeights z)
    (h' : IsPrepared supp' dataWeights z') (hz : supp z = ptsOf polyV)
    (hz' : supp' z' = ptsOf polyN) : (dataOf supp {0, 2}).ω < (dataOf supp' {0}).ω := by
  rw [dataOf_eq_zData h, dataOf_eq_zData h', hz, hz']
  exact rise_ξ₀_N

/-- The second rise of Theorem 114.9, for the slope data `dataOf` of the handbook, under the
hypothesis that the coordinates of the note at `N_2` and at `N_3` are prepared. The preparedness is
not proved here. -/
theorem rise_N₂_of_isPrepared {Γ Γ' : Type*} {supp : Γ → Finset (Pt (Fin 3))}
    {supp' : Γ' → Finset (Pt (Fin 3))} {z : Γ} {z' : Γ'} (h : IsPrepared supp dataWeights z)
    (h' : IsPrepared supp' dataWeights z') (hz : supp z = ptsOf polyN₂)
    (hz' : supp' z' = ptsOf polyN₃) : (dataOf supp {0, 2}).ω < (dataOf supp' {0}).ω := by
  rw [dataOf_eq_zData h, dataOf_eq_zData h', hz, hz']
  exact rise_N₂_N₃

/-- The slope `δ(N_3) = 7/3` of the handbook after the second rise, under the hypothesis that the
coordinate of the note at `N_3` is prepared. The preparedness is not proved here. -/
theorem delta_N₃_of_isPrepared {Γ : Type*} {supp : Γ → Finset (Pt (Fin 3))} {z : Γ}
    (h : IsPrepared supp dataWeights z) (hz : supp z = ptsOf polyN₃) :
    (dataOf supp {0}).δ = 7 / 3 := by
  simp only [dataOf_eq_zData h, hz, zData_N₃]

end Prepared

end Singularity.GermVRises
