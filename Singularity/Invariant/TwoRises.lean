/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.SlopeData
import Mathlib.Data.ZMod.Basic

/-!
# Two rises on one branch: the algebra of the counterexample

This file proves the algebraic part of Theorem 3.44.6 of Volume 9 of the handbook. The theorem
gives a germ `W` for `p = 3` and a branch `ξ_0 → N → N_0 → N_1 → N_2 → N_3` with two rises of
the residual slope `ω`, at `ξ_0 → N` and at `N_2 → N_3`. So Conjecture 3.34.12 is false for
`p = 3`. This file does not prove the full theorem. It proves the identities of polynomials of the
proof, and it computes the slopes in the coordinates of the proof.

## The germ

Let `F = x_0 x_1^3 x_2^2` and
`W = (z^3 + F)^2 + x_0^7 x_1 x_2^2 z^4 + x_0 x_1^6 x_2^4 z + x_0^3 x_1^7 x_2^3`, with `E = {0, 2}`.
Each strict transform is a sextic `z^6 + a_2 z^4 + a_3 z^3 + a_5 z + a_6` (`sextic`).

## What is proved

1. **The charts.** In each commutative ring of characteristic `3`, the germ or the previous strict
   transform, in the chart and after the translation of `z`, is the power of the exceptional
   variable times the next strict transform. These are `germW_chart_N` (the step to `N`),
   `germN_divisorial` (the step to `N_0`), `germN₀_chart` (to `N_1`), `germN₁_chart` (to `N_2`)
   and `germN₂_chart` (to `N_3`). The translations of `z` are `germNz_translate` and
   `germN₃z_translate`, and the formula (T) of the handbook is `sextic_translate`. The chart of
   `x_0` with a general `x_2 = y_0 u` is `germW_chart`. Its coefficient `a_6` has the term
   `y_0^7 y_1^7 u^3 (1 - u)`. At the point `u = λ + y_2` the monomial `y_0^7 y_1^7` of this term
   has the coefficient `λ^3 (1 - λ)`, so it cancels only for `λ = 1` (Remark 3.44.9).
2. **The two solvable vertices.** The parts of level `2` for the weight `(1, 1, 1)` before the
   two translations are `(Z + y_0 y_1)^6` (`vertex_Nz`) and `(Z + 2 y_0 w_1)^6` for
   `λ' = 1, 2` (`vertex_N₃z_one`, `vertex_N₃z_two`).
3. **The supports.** Over `ZMod 3`, the support of each strict transform is computed from a list
   of terms (`support_toPoly`, `ptsOf_toPoly`). The proof expands the polynomial over `ℤ` by
   `ring` and then removes the terms with a coefficient divisible by `3`.
4. **The slopes in the given coordinate.** From these supports the file computes
   `φ_z(w) = min_{(i, α)} w(α) / i` for `w = (1, 1, 1)` and the three `e_l`, at each of the six
   points (`zData_ξ₀`, ..., `zData_N₃_one`, `zData_N₃_two`). It computes `ω` and shows the two
   rises `13/10 < 4/3` and `16/15 < 7/6` (`branchData_two_rises`). It also shows that the data at
   `N_0` are the divisorial step of the data at `N` (`zData_N₀_eq_divStep`), as Lemma 3.42.3
   gives. With the slopes before the translations it shows that both vertices have the slope
   `2` (`phi_Nz`, `phi_N₃z_one`, `phi_N₃z_two`).
5. **The link to `δ`.** The slope data of the handbook use `δ(w) = sup_c φ_c(w)` over all the
   coordinates `c`. If the coordinate of the proof is prepared for the four weights, then the
   data are those of item 4 (`dataOf_eq_zData`), and the two steps are rises
   (`rise_ξ₀_of_isPrepared`, `rise_N₂_of_isPrepared`). Preparedness is a hypothesis.

## What is not proved

* Lemma 3.44.1 (the vertex criterion) and Corollary 3.44.2 (prepared coordinates). So the file
  does not prove that the coordinates of the proof are prepared, and it does not prove that the
  values of item 4 are the values `δ(w)` of the handbook. Item 5 takes preparedness as a
  hypothesis.
* The three curve weights `1_01`, `1_02`, `1_12`, the values `ω(η)` of the surfaces and curves,
  and the choice of the center by Rule 61.9' at each point. So the file does not prove that the
  sequence of points is a branch of the rule, and it does not prove Theorem 3.44.6.
* That the points have multiplicity `6` and are the only points of multiplicity `6` that the rule
  can reach, and the boundary `E` at each point. The file takes `E` from the handbook.
* Proposition 3.44.4, Corollary 3.44.5, Propositions 3.44.7, 3.44.8, 3.44.10 and 3.44.11, the
  second program of Remark 3.44.9, and the computations of Proposition 3.44.14.

## References

* The handbook, Volume 9, Section 3.44, Theorem 3.44.6 and Remark 3.44.9.
-/

namespace Singularity.TwoRises

open MvPolynomial Singularity.SlopeData

/-! ### The germ and its strict transforms -/

section Germ

variable {R : Type*} [CommRing R]

/-- The monic sextic `z^6 + a_2 z^4 + a_3 z^3 + a_5 z + a_6` with `a_1 = a_4 = 0`. -/
def sextic (a₂ a₃ a₅ a₆ z : R) : R :=
  z ^ 6 + a₂ * z ^ 4 + a₃ * z ^ 3 + a₅ * z + a₆

/-- The form `F = x_0 x_1^3 x_2^2` of Theorem 3.44.6 of the handbook. -/
def germF (x₀ x₁ x₂ : R) : R :=
  x₀ * x₁ ^ 3 * x₂ ^ 2

/-- The germ `W = (z^3 + F)^2 + x_0^7 x_1 x_2^2 z^4 + x_0 x_1^6 x_2^4 z + x_0^3 x_1^7 x_2^3` of
Theorem 3.44.6 of the handbook, at the point `ξ_0`. -/
def germW (x₀ x₁ x₂ z : R) : R :=
  (z ^ 3 + germF x₀ x₁ x₂) ^ 2 + x₀ ^ 7 * x₁ * x₂ ^ 2 * z ^ 4 + x₀ * x₁ ^ 6 * x₂ ^ 4 * z +
    x₀ ^ 3 * x₁ ^ 7 * x₂ ^ 3

/-- The strict transform `z^6 + b_2 z^4 + b_3 z^3 + b_5 z + b_6` of `W` in the chart of `x_0`, with
`x_1 = y_0 y_1`, `x_2 = y_0 u` and `z = y_0 z_1`, before the translation of `z_1`. -/
def germNz (y₀ y₁ u z : R) : R :=
  sextic (y₀ ^ 8 * y₁ * u ^ 2) (2 * y₀ ^ 3 * y₁ ^ 3 * u ^ 2) (y₀ ^ 6 * y₁ ^ 6 * u ^ 4)
    (y₀ ^ 6 * y₁ ^ 6 * u ^ 4 + y₀ ^ 7 * y₁ ^ 7 * u ^ 3) z

/-- The strict transform of `W` in the chart of `x_0` after the translation `z_1 = Z - y_0 y_1`,
for a general `u`. Here `F_N = y_0^3 y_1^3 (u^2 - 1)`. -/
def germNu (y₀ y₁ u Z : R) : R :=
  sextic (y₀ ^ 8 * y₁ * u ^ 2) (2 * (y₀ ^ 3 * y₁ ^ 3 * (u ^ 2 - 1)) - y₀ ^ 9 * y₁ ^ 2 * u ^ 2)
    (y₀ ^ 6 * y₁ ^ 6 * u ^ 4 - y₀ ^ 11 * y₁ ^ 4 * u ^ 2)
    ((y₀ ^ 3 * y₁ ^ 3 * (u ^ 2 - 1)) ^ 2 + y₀ ^ 12 * y₁ ^ 5 * u ^ 2 +
      y₀ ^ 7 * y₁ ^ 7 * u ^ 3 * (1 - u)) Z

/-- The strict transform at the point `N`, with `u = 1 + y_2` and
`F_N = y_0^3 y_1^3 (2 y_2 + y_2^2)`. -/
def germN (y₀ y₁ y₂ Z : R) : R :=
  sextic (y₀ ^ 8 * y₁ * (1 + y₂) ^ 2)
    (2 * (y₀ ^ 3 * y₁ ^ 3 * (2 * y₂ + y₂ ^ 2)) - y₀ ^ 9 * y₁ ^ 2 * (1 + y₂) ^ 2)
    (y₀ ^ 6 * y₁ ^ 6 * (1 + y₂) ^ 4 - y₀ ^ 11 * y₁ ^ 4 * (1 + y₂) ^ 2)
    ((y₀ ^ 3 * y₁ ^ 3 * (2 * y₂ + y₂ ^ 2)) ^ 2 + y₀ ^ 12 * y₁ ^ 5 * (1 + y₂) ^ 2 -
      y₀ ^ 7 * y₁ ^ 7 * y₂ * (1 + y₂) ^ 3) Z

/-- The strict transform at the point `N_0`, with `u = 1 + y_2`. -/
def germN₀ (y₀ y₁ y₂ z : R) : R :=
  sextic (y₀ ^ 6 * y₁ * (1 + y₂) ^ 2)
    (y₁ ^ 3 * y₂ + 2 * y₁ ^ 3 * y₂ ^ 2 - y₀ ^ 6 * y₁ ^ 2 * (1 + y₂) ^ 2)
    (y₀ * y₁ ^ 6 * (1 + y₂) ^ 4 - y₀ ^ 6 * y₁ ^ 4 * (1 + y₂) ^ 2)
    (y₁ ^ 6 * (2 * y₂ + y₂ ^ 2) ^ 2 + y₀ ^ 6 * y₁ ^ 5 * (1 + y₂) ^ 2 -
      y₀ * y₁ ^ 7 * y₂ * (1 + y₂) ^ 3) z

/-- The strict transform at the point `N_1`, with `U = 1 + y_0 y_2`. -/
def germN₁ (y₀ y₁ y₂ z : R) : R :=
  sextic (y₀ ^ 5 * y₁ * (1 + y₀ * y₂) ^ 2)
    (y₀ * y₁ ^ 3 * y₂ + 2 * y₀ ^ 2 * y₁ ^ 3 * y₂ ^ 2 + 2 * y₀ ^ 5 * y₁ ^ 2 * (1 + y₀ * y₂) ^ 2)
    (y₀ ^ 2 * y₁ ^ 6 * (1 + y₀ * y₂) ^ 4 - y₀ ^ 5 * y₁ ^ 4 * (1 + y₀ * y₂) ^ 2)
    (y₀ ^ 2 * y₁ ^ 6 * y₂ ^ 2 * (1 + y₀ * y₂ + y₀ ^ 2 * y₂ ^ 2) +
      y₀ ^ 5 * y₁ ^ 5 * (1 + y₀ * y₂) ^ 2 - y₀ ^ 3 * y₁ ^ 7 * y₂ * (1 + y₀ * y₂) ^ 3) z

/-- The strict transform at the point `N_2`, with `V = 1 + y_0 y_2^2`. -/
def germN₂ (y₀ y₁ y₂ z : R) : R :=
  sextic (y₀ ^ 5 * y₁ * y₂ ^ 4 * (1 + y₀ * y₂ ^ 2) ^ 2)
    (y₀ * y₁ ^ 3 * y₂ ^ 2 + 2 * y₀ ^ 2 * y₁ ^ 3 * y₂ ^ 4 +
      2 * y₀ ^ 5 * y₁ ^ 2 * y₂ ^ 4 * (1 + y₀ * y₂ ^ 2) ^ 2)
    (y₀ ^ 2 * y₁ ^ 6 * y₂ ^ 3 * (1 + y₀ * y₂ ^ 2) ^ 4 -
      y₀ ^ 5 * y₁ ^ 4 * y₂ ^ 4 * (1 + y₀ * y₂ ^ 2) ^ 2)
    (y₀ ^ 2 * y₁ ^ 6 * y₂ ^ 4 * (1 + y₀ * y₂ ^ 2 + y₀ ^ 2 * y₂ ^ 4) +
      y₀ ^ 5 * y₁ ^ 5 * y₂ ^ 4 * (1 + y₀ * y₂ ^ 2) ^ 2 -
      y₀ ^ 3 * y₁ ^ 7 * y₂ ^ 5 * (1 + y₀ * y₂ ^ 2) ^ 3) z

/-- The strict transform of the germ at `N_2` in the chart of `y_0`, with `y_1 = y_0 w_1`,
`y_2 = y_0 v` and `z = y_0 z'`, before the translation of `z'`. Here `U_3 = 1 + y_0^3 v^2`. -/
def germN₃z (y₀ w₁ v z : R) : R :=
  sextic (y₀ ^ 8 * w₁ * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2)
    (y₀ ^ 3 * w₁ ^ 3 * v ^ 2 + 2 * y₀ ^ 6 * w₁ ^ 3 * v ^ 4 +
      2 * y₀ ^ 8 * w₁ ^ 2 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2)
    (y₀ ^ 6 * w₁ ^ 6 * v ^ 3 * (1 + y₀ ^ 3 * v ^ 2) ^ 4 -
      y₀ ^ 8 * w₁ ^ 4 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2)
    (y₀ ^ 6 * w₁ ^ 6 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2 + y₀ ^ 6 * v ^ 4) +
      y₀ ^ 8 * w₁ ^ 5 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2 -
      y₀ ^ 9 * w₁ ^ 7 * v ^ 5 * (1 + y₀ ^ 3 * v ^ 2) ^ 3) z

/-- The term `R_6` of the coefficient `a_6` at `N_3` in the proof of Theorem 3.44.6 of the
handbook, with `U_3 = 1 + y_0^3 v^2`. -/
def germR₆ (y₀ w₁ v : R) : R :=
  -(y₀ ^ 9 * w₁ ^ 7 * v ^ 5 * (1 + y₀ ^ 3 * v ^ 2) ^ 3) +
    y₀ ^ 7 * w₁ ^ 7 * v ^ 3 * (1 + y₀ ^ 3 * v ^ 2) ^ 4 -
    y₀ ^ 9 * w₁ ^ 5 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2 +
    2 * y₀ ^ 11 * w₁ ^ 5 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2 +
    y₀ ^ 12 * w₁ ^ 5 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2

/-- The strict transform at the point `N_3`, after the translation `z' = Z - 2 y_0 w_1`. The point
is `v = λ'` with `λ' ∈ {1, 2}`. -/
def germN₃ (y₀ w₁ v Z : R) : R :=
  sextic (y₀ ^ 8 * w₁ * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2)
    (y₀ ^ 3 * w₁ ^ 3 * (v ^ 2 - 1) + 2 * y₀ ^ 6 * w₁ ^ 3 * v ^ 4 +
      2 * y₀ ^ 8 * w₁ ^ 2 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2 +
      y₀ ^ 9 * w₁ ^ 2 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2)
    (y₀ ^ 6 * w₁ ^ 6 * v ^ 3 * (1 + y₀ ^ 3 * v ^ 2) ^ 4 -
      y₀ ^ 8 * w₁ ^ 4 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2 +
      y₀ ^ 11 * w₁ ^ 4 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2)
    (y₀ ^ 6 * w₁ ^ 6 * (v ^ 2 - 1) ^ 2 + y₀ ^ 9 * w₁ ^ 6 * v ^ 4 * (v ^ 2 - 1) +
      y₀ ^ 12 * w₁ ^ 6 * v ^ 8 + y₀ ^ 8 * w₁ ^ 5 * v ^ 4 * (1 + y₀ ^ 3 * v ^ 2) ^ 2 +
      germR₆ y₀ w₁ v) Z

/-- The chart `z = t z'` of a sextic: `f(t z') = t^6 g(z')`, where `g` has the coefficients
`a_i / t^i`. -/
theorem sextic_chart (t a₂ a₃ a₅ a₆ z : R) :
    sextic (t ^ 2 * a₂) (t ^ 3 * a₃) (t ^ 5 * a₅) (t ^ 6 * a₆) (t * z) =
      t ^ 6 * sextic a₂ a₃ a₅ a₆ z := by
  unfold sextic
  ring

/-- The chart of `x_0` at `x_1' = 0` with a general `x_2 = y_0 u`, before the translation:
`W(y_0, y_0 y_1, y_0 u, y_0 z_1) = y_0^6 g(z_1)`. -/
theorem germW_chart_pre (y₀ y₁ u z : R) :
    germW y₀ (y₀ * y₁) (y₀ * u) (y₀ * z) = y₀ ^ 6 * germNz y₀ y₁ u z := by
  unfold germW germF germNz sextic
  ring

/-- The strict transform for a general `u` at `u = 1 + y_2` is the strict transform at `N`. -/
theorem germNu_one_add (y₀ y₁ y₂ Z : R) :
    germNu y₀ y₁ (1 + y₂) Z = germN y₀ y₁ y₂ Z := by
  unfold germNu germN sextic
  ring

/-- The step `N_1 → N_2`, the origin of the chart of `y_2`:
`y_0 ↦ y_2 y_0`, `y_1 ↦ y_2 y_1`, `z ↦ y_2 z`. -/
theorem germN₁_chart (y₀ y₁ y₂ z : R) :
    germN₁ (y₂ * y₀) (y₂ * y₁) y₂ (y₂ * z) = y₂ ^ 6 * germN₂ y₀ y₁ y₂ z := by
  unfold germN₁ germN₂ sextic
  ring

/-- The chart of `y_0` over `N_2`, before the translation: `y_1 = y_0 w_1`, `y_2 = y_0 v` and
`z = y_0 z'`. -/
theorem germN₂_chart_pre (y₀ w₁ v z : R) :
    germN₂ y₀ (y₀ * w₁) (y₀ * v) (y₀ * z) = y₀ ^ 6 * germN₃z y₀ w₁ v z := by
  unfold germN₂ germN₃z sextic
  ring

/-- At `v = λ' + w_2` with `λ'^2 = 1`, the factor `v^2 - 1` is `2 λ' w_2 + w_2^2`, with a term
`w_2` of nonzero coefficient. -/
theorem sq_sub_one_of_sq_eq_one {l : R} (hl : l ^ 2 = 1) (w₂ : R) :
    (l + w₂) ^ 2 - 1 = 2 * l * w₂ + w₂ ^ 2 := by
  linear_combination hl

end Germ

/-! ### The identities in characteristic `3` -/

section CharThree

variable {R : Type*} [CommRing R] [CharP R 3]

/-- The formula (T) of Section 3.44 of the handbook. For `p = 3` and `a_1 = a_4 = 0`, the
translation `z = Z + c` gives `a_2^(c) = a_2`, `a_3^(c) = a_3 + a_2 c + 2c^3`,
`a_5^(c) = a_5 + a_2 c^3` and `a_6^(c) = a_6 + a_5 c + a_3 c^3 + a_2 c^4 + c^6`, and the
coefficients of `Z^5`, `Z^2` stay `0`. -/
theorem sextic_translate (a₂ a₃ a₅ a₆ c Z : R) :
    sextic a₂ a₃ a₅ a₆ (Z + c) =
      sextic a₂ (a₃ + a₂ * c + 2 * c ^ 3) (a₅ + a₂ * c ^ 3)
        (a₆ + a₅ * c + a₃ * c ^ 3 + a₂ * c ^ 4 + c ^ 6) Z := by
  unfold sextic
  linear_combination (2 * c * Z ^ 5 + 5 * c ^ 2 * Z ^ 4 + 6 * c ^ 3 * Z ^ 3 + 5 * c ^ 4 * Z ^ 2 +
    2 * c ^ 5 * Z + a₂ * (c * Z ^ 3 + 2 * c ^ 2 * Z ^ 2 + c ^ 3 * Z) +
    a₃ * (c * Z ^ 2 + c ^ 2 * Z)) * (OneRise.three_eq_zero (R := R))

/-- The translation `z_1 = Z - y_0 y_1` over `ξ_0`, that is, (T) with `c = -y_0 y_1`. -/
theorem germNz_translate (y₀ y₁ u Z : R) :
    germNz y₀ y₁ u (Z - y₀ * y₁) = germNu y₀ y₁ u Z := by
  unfold germNz germNu sextic
  linear_combination (-y₀ ^ 11 * y₁ ^ 4 * u ^ 2 * Z + 2 * y₀ ^ 10 * y₁ ^ 3 * u ^ 2 * Z ^ 2 -
    y₀ ^ 9 * y₁ ^ 2 * u ^ 2 * Z ^ 3 + 2 * y₀ ^ 5 * y₁ ^ 5 * u ^ 2 * Z - 2 * y₀ ^ 5 * y₁ ^ 5 * Z -
    2 * y₀ ^ 4 * y₁ ^ 4 * u ^ 2 * Z ^ 2 + 5 * y₀ ^ 4 * y₁ ^ 4 * Z ^ 2 -
    6 * y₀ ^ 3 * y₁ ^ 3 * Z ^ 3 + 5 * y₀ ^ 2 * y₁ ^ 2 * Z ^ 4 - 2 * y₀ * y₁ * Z ^ 5) *
    (OneRise.three_eq_zero (R := R))

/-- The chart of `x_0` at `x_1' = 0` with a general `x_2 = y_0 u`, and the translation
`z = y_0 (Z - y_0 y_1)`. The coefficient `a_6` of the result has the term
`y_0^7 y_1^7 u^3 (1 - u)`. At `u = λ + y_2` its monomial `y_0^7 y_1^7` has the coefficient
`λ^3 (1 - λ)`, which is `0` only for `λ = 1` (Remark 3.44.9 of the handbook). -/
theorem germW_chart (y₀ y₁ u Z : R) :
    germW y₀ (y₀ * y₁) (y₀ * u) (y₀ * (Z - y₀ * y₁)) = y₀ ^ 6 * germNu y₀ y₁ u Z := by
  rw [germW_chart_pre, germNz_translate]

/-- The step `ξ_0 → N` of Theorem 3.44.6 of the handbook: the chart of `x_0` at `x_1' = 0`,
`x_2' = 1`, with `x_1 = y_0 y_1`, `x_2 = y_0 (1 + y_2)` and `z = y_0 (Z - y_0 y_1)`. -/
theorem germW_chart_N (y₀ y₁ y₂ Z : R) :
    germW y₀ (y₀ * y₁) (y₀ * (1 + y₂)) (y₀ * (Z - y₀ * y₁)) = y₀ ^ 6 * germN y₀ y₁ y₂ Z := by
  rw [germW_chart, germNu_one_add]

/-- The step `N → N_0` of Theorem 3.44.6 of the handbook: the divisorial step at `V(Z, y_0)`,
with `Z = y_0 z`. -/
theorem germN_divisorial (y₀ y₁ y₂ z : R) :
    germN y₀ y₁ y₂ (y₀ * z) = y₀ ^ 6 * germN₀ y₀ y₁ y₂ z := by
  unfold germN germN₀ sextic
  linear_combination (y₀ ^ 6 * y₁ ^ 3 * y₂ * z ^ 3) * (OneRise.three_eq_zero (R := R))

/-- The step `N_0 → N_1` of Theorem 3.44.6 of the handbook: the origin of the chart of `y_0`,
with `y_1 ↦ y_0 y_1`, `y_2 ↦ y_0 y_2` and `z ↦ y_0 z`. -/
theorem germN₀_chart (y₀ y₁ y₂ z : R) :
    germN₀ y₀ (y₀ * y₁) (y₀ * y₂) (y₀ * z) = y₀ ^ 6 * germN₁ y₀ y₁ y₂ z := by
  unfold germN₀ germN₁ sextic
  linear_combination (-y₀ ^ 13 * y₁ ^ 2 * y₂ ^ 2 * z ^ 3 - 2 * y₀ ^ 12 * y₁ ^ 2 * y₂ * z ^ 3 -
    y₀ ^ 11 * y₁ ^ 2 * z ^ 3 + y₀ ^ 9 * y₁ ^ 6 * y₂ ^ 3 + y₀ ^ 8 * y₁ ^ 6 * y₂ ^ 2) *
    (OneRise.three_eq_zero (R := R))

/-- The translation `z' = Z - 2 y_0 w_1` over `N_2`, that is, (T) with `c = y_0 w_1`. -/
theorem germN₃z_translate (y₀ w₁ v Z : R) :
    germN₃z y₀ w₁ v (Z - 2 * y₀ * w₁) = germN₃ y₀ w₁ v Z := by
  unfold germN₃z germN₃ germR₆ sextic
  linear_combination (-y₀ ^ 19 * w₁ ^ 7 * v ^ 11 + 5 * y₀ ^ 18 * w₁ ^ 5 * v ^ 8 -
    6 * y₀ ^ 17 * w₁ ^ 5 * v ^ 8 - 11 * y₀ ^ 17 * w₁ ^ 4 * v ^ 8 * Z -
    4 * y₀ ^ 16 * w₁ ^ 7 * v ^ 9 + 8 * y₀ ^ 16 * w₁ ^ 4 * v ^ 8 * Z +
    8 * y₀ ^ 16 * w₁ ^ 3 * v ^ 8 * Z ^ 2 + y₀ ^ 15 * w₁ ^ 5 * v ^ 8 +
    10 * y₀ ^ 15 * w₁ ^ 5 * v ^ 6 - 4 * y₀ ^ 15 * w₁ ^ 3 * v ^ 8 * Z ^ 2 -
    3 * y₀ ^ 15 * w₁ ^ 2 * v ^ 8 * Z ^ 3 - 12 * y₀ ^ 14 * w₁ ^ 5 * v ^ 6 -
    22 * y₀ ^ 14 * w₁ ^ 4 * v ^ 6 * Z - 6 * y₀ ^ 13 * w₁ ^ 7 * v ^ 7 +
    16 * y₀ ^ 13 * w₁ ^ 4 * v ^ 6 * Z + 16 * y₀ ^ 13 * w₁ ^ 3 * v ^ 6 * Z ^ 2 +
    2 * y₀ ^ 12 * w₁ ^ 5 * v ^ 6 + 5 * y₀ ^ 12 * w₁ ^ 5 * v ^ 4 -
    8 * y₀ ^ 12 * w₁ ^ 3 * v ^ 6 * Z ^ 2 - 6 * y₀ ^ 12 * w₁ ^ 2 * v ^ 6 * Z ^ 3 -
    6 * y₀ ^ 11 * w₁ ^ 5 * v ^ 4 - 11 * y₀ ^ 11 * w₁ ^ 4 * v ^ 4 * Z -
    4 * y₀ ^ 10 * w₁ ^ 7 * v ^ 5 + 8 * y₀ ^ 10 * w₁ ^ 4 * v ^ 4 * Z +
    8 * y₀ ^ 10 * w₁ ^ 3 * v ^ 4 * Z ^ 2 - 5 * y₀ ^ 9 * w₁ ^ 6 * v ^ 4 + y₀ ^ 9 * w₁ ^ 5 * v ^ 4 -
    4 * y₀ ^ 9 * w₁ ^ 3 * v ^ 4 * Z ^ 2 - 3 * y₀ ^ 9 * w₁ ^ 2 * v ^ 4 * Z ^ 3 +
    8 * y₀ ^ 8 * w₁ ^ 5 * v ^ 4 * Z - y₀ ^ 7 * w₁ ^ 7 * v ^ 3 -
    4 * y₀ ^ 7 * w₁ ^ 4 * v ^ 4 * Z ^ 2 - 2 * y₀ ^ 6 * w₁ ^ 6 * v ^ 2 + 21 * y₀ ^ 6 * w₁ ^ 6 +
    4 * y₀ ^ 5 * w₁ ^ 5 * v ^ 2 * Z - 64 * y₀ ^ 5 * w₁ ^ 5 * Z -
    2 * y₀ ^ 4 * w₁ ^ 4 * v ^ 2 * Z ^ 2 + 80 * y₀ ^ 4 * w₁ ^ 4 * Z ^ 2 -
    53 * y₀ ^ 3 * w₁ ^ 3 * Z ^ 3 + 20 * y₀ ^ 2 * w₁ ^ 2 * Z ^ 4 - 4 * y₀ * w₁ * Z ^ 5) *
    (OneRise.three_eq_zero (R := R))

/-- The step `N_2 → N_3` of Theorem 3.44.6 of the handbook: the chart of `y_0`, with
`y_1 = y_0 w_1`, `y_2 = y_0 v` and `z = y_0 (Z - 2 y_0 w_1)`. The point `N_3` is `w_1 = 0`,
`v = λ'`, `Z = 0`. -/
theorem germN₂_chart (y₀ w₁ v Z : R) :
    germN₂ y₀ (y₀ * w₁) (y₀ * v) (y₀ * (Z - 2 * y₀ * w₁)) = y₀ ^ 6 * germN₃ y₀ w₁ v Z := by
  rw [germN₂_chart_pre, germN₃z_translate]

end CharThree

/-! ### Lists of terms -/

section Terms

/-- A term `n y_0^a y_1^b y_2^c z^(6 - i)` of a monic sextic in `z`. It is the monomial
`(a, b, c)` of the coefficient `a_i`, with the integer coefficient `n`. -/
structure Term where
  /-- The index `i` of the coefficient `a_i`. -/
  i : ℕ
  /-- The exponent of `y_0`. -/
  a : ℕ
  /-- The exponent of `y_1`. -/
  b : ℕ
  /-- The exponent of `y_2`. -/
  c : ℕ
  /-- The coefficient. -/
  n : ℤ
  deriving DecidableEq

variable {R : Type*} [CommRing R]

/-- The value `n y_0^a y_1^b y_2^c z^(6 - i)` of a term. -/
def Term.eval (m : Term) (y₀ y₁ y₂ z : R) : R :=
  (m.n : R) * y₀ ^ m.a * y₁ ^ m.b * y₂ ^ m.c * z ^ (6 - m.i)

/-- The sum of the values of a list of terms. -/
def sumTerms (y₀ y₁ y₂ z : R) : List Term → R
  | [] => 0
  | m :: L => m.eval y₀ y₁ y₂ z + sumTerms y₀ y₁ y₂ z L

/-- The monic sextic `z^6 + ∑ n y_0^a y_1^b y_2^c z^(6 - i)` of a list of terms. -/
def evalTerms (L : List Term) (y₀ y₁ y₂ z : R) : R :=
  z ^ 6 + sumTerms y₀ y₁ y₂ z L

/-- The key `(i, a, b, c)` of a term. -/
def Term.key (m : Term) : ℕ × ℕ × ℕ × ℕ :=
  (m.i, m.a, m.b, m.c)

/-- A term is live if its coefficient is not divisible by `3`. -/
def Term.live (m : Term) : Bool :=
  m.n % 3 != 0

/-- The weight `w_0 a + w_1 b + w_2 c` of the exponent of a term. -/
def Term.wdot (m : Term) (w : ℕ × ℕ × ℕ) : ℕ :=
  w.1 * m.a + w.2.1 * m.b + w.2.2 * m.c

/-- The keys of a list of terms are pairwise distinct. -/
def keysDistinct : List Term → Bool
  | [] => true
  | m :: L => L.all (fun m' => m.key != m'.key) && keysDistinct L

/-- A list of terms is well formed if its keys are distinct and `1 ≤ i ≤ 6` for each term. -/
def wellFormed (L : List Term) : Bool :=
  L.all (fun m => 1 ≤ m.i && m.i ≤ 6) && keysDistinct L

/-- The check that `min w(α) / i = p / q` over the live terms of `L`: `q > 0`, some live term
has `q w(α) = p i`, and each live term has `p i ≤ q w(α)`. -/
def phiCheck (L : List Term) (w : ℕ × ℕ × ℕ) (p q : ℕ) : Bool :=
  0 < q && (L.filter Term.live).any (fun m => q * m.wdot w == p * m.i) &&
    (L.filter Term.live).all (fun m => p * m.i ≤ q * m.wdot w)

/-- The terms of slope `p / q` for the weight `(1, 1, 1)`: the terms with `q (a + b + c) = p i`.
With `z^6`, they give the part of level `p / q` of the sextic. -/
def level (L : List Term) (p q : ℕ) : List Term :=
  L.filter fun m => q * m.wdot (1, 1, 1) == p * m.i

theorem Term.live_iff (m : Term) : m.live = true ↔ (m.n : ZMod 3) ≠ 0 := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  simp [Term.live]

end Terms

/-! ### The supports over `ZMod 3` -/

section Support

/-- The polynomials in `y_0, y_1, y_2, z` over `ZMod 3`. The variable `X 3` is `z`. -/
abbrev Poly := MvPolynomial (Fin 4) (ZMod 3)

/-- The sextic of a list of terms, as a polynomial over `ZMod 3`. -/
noncomputable def toPoly (L : List Term) : Poly :=
  evalTerms L (X 0) (X 1) (X 2) (X 3)

/-- The exponent of the monomial `y_0^a y_1^b y_2^c z^(6 - i)` of a term. -/
noncomputable def Term.exp (m : Term) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 m.a + Finsupp.single 1 m.b + Finsupp.single 2 m.c +
    Finsupp.single 3 (6 - m.i)

/-- The point `(i, (a, b, c))` of a term. -/
noncomputable def Term.pt (m : Term) : Pt (Fin 3) :=
  (m.i, Finsupp.equivFunOnFinite.symm ![m.a, m.b, m.c])

/-- The point `(i, α)` of a monomial `y^α z^(6 - i)` of a sextic. -/
noncomputable def ptOfExp (β : Fin 4 →₀ ℕ) : Pt (Fin 3) :=
  (6 - β 3, Finsupp.equivFunOnFinite.symm fun l => β l.castSucc)

/-- The support of a sextic `f = z^6 + ∑_i a_i z^(6 - i)` in the sense of Section 3.38 of the
handbook: the points `(i, α)` of the monomials `y^α z^(6 - i)` of `f` with `i ≥ 1`. -/
noncomputable def ptsOf (f : Poly) : Finset (Pt (Fin 3)) :=
  (f.support.filter fun β => β 3 < 6).image ptOfExp

/-- The points of the live terms of a list. -/
noncomputable def suppOf (L : List Term) : Finset (Pt (Fin 3)) :=
  ((L.filter Term.live).map Term.pt).toFinset

theorem Term.eval_X (m : Term) :
    m.eval (X 0 : Poly) (X 1) (X 2) (X 3) = monomial m.exp (m.n : ZMod 3) := by
  rw [Term.eval, ← map_intCast (C : ZMod 3 →+* Poly)]
  simp only [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mul_one, Term.exp]

theorem Term.exp_apply_three (m : Term) : m.exp 3 = 6 - m.i := by
  simp [Term.exp]

theorem Term.key_eq_of_exp_eq {m m' : Term} (hm : m.i ≤ 6) (hm' : m'.i ≤ 6)
    (h : m.exp = m'.exp) : m.key = m'.key := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  have h3 := DFunLike.congr_fun h 3
  simp [Term.exp] at h0 h1 h2 h3
  simp only [Term.key, Prod.mk.injEq]
  omega

theorem support_monomial_add {e : Fin 4 →₀ ℕ} {c : ZMod 3} {p : Poly} (he : e ∉ p.support) :
    (monomial e c + p).support = if c = 0 then p.support else insert e p.support := by
  rw [mem_support_iff, not_not] at he
  ext β
  by_cases hβ : e = β
  · subst hβ
    split_ifs with hc <;> simp [mem_support_iff, coeff_monomial, he, hc]
  · split_ifs <;> simp [mem_support_iff, coeff_monomial, hβ, Ne.symm hβ]

theorem support_sumTerms : ∀ (L : List Term), (∀ m ∈ L, m.i ≤ 6) → keysDistinct L = true →
    (sumTerms (X 0 : Poly) (X 1) (X 2) (X 3) L).support =
      ((L.filter Term.live).map Term.exp).toFinset
  | [], _, _ => by simp [sumTerms]
  | m :: L, hi, hd => by
    simp only [keysDistinct, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hd
    have ih := support_sumTerms L (fun m' hm' => hi m' (List.mem_cons_of_mem _ hm')) hd.2
    have hm : m.exp ∉ (sumTerms (X 0 : Poly) (X 1) (X 2) (X 3) L).support := by
      rw [ih]
      intro h
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
      obtain ⟨m', ⟨hm', -⟩, he⟩ := h
      exact hd.1 m' hm' (Term.key_eq_of_exp_eq (hi m (by simp))
        (hi m' (List.mem_cons_of_mem _ hm')) he.symm)
    rw [sumTerms, Term.eval_X, support_monomial_add hm, ih]
    by_cases hl : m.live = true
    · rw [ite_eq_right ((Term.live_iff m).mp hl), List.filter_cons_of_pos hl, List.map_cons,
        List.toFinset_cons]
    · rw [Term.live_iff, not_not] at hl
      rw [ite_eq_left hl, List.filter_cons_of_neg (by rw [Term.live_iff, not_not]; exact hl)]

/-- The support of the sextic of a well formed list over `ZMod 3`: the monomial `z^6` and the
monomials of the live terms. -/
theorem support_toPoly {L : List Term} (hL : wellFormed L = true) :
    (toPoly L).support =
      insert (Finsupp.single 3 6) ((L.filter Term.live).map Term.exp).toFinset := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  have hi : ∀ m ∈ L, m.i ≤ 6 := fun m hm => (hL.1 m hm).2
  have hs := support_sumTerms L hi hL.2
  have h6 : Finsupp.single (3 : Fin 4) 6 ∉ (sumTerms (X 0 : Poly) (X 1) (X 2) (X 3) L).support := by
    rw [hs]
    intro h
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
    obtain ⟨m, ⟨hm, -⟩, he⟩ := h
    have := m.exp_apply_three
    rw [he, Finsupp.single_eq_same] at this
    have := (hL.1 m hm).1
    omega
  rw [toPoly, evalTerms, X_pow_eq_monomial, support_monomial_add h6, ite_eq_right one_ne_zero, hs]

theorem ptOfExp_exp {m : Term} (hm : m.i ≤ 6) : ptOfExp m.exp = m.pt := by
  refine Prod.ext ?_ ?_
  · simp only [ptOfExp, Term.pt, Term.exp_apply_three]
    omega
  · ext l
    fin_cases l <;> simp [ptOfExp, Term.pt, Term.exp, Finsupp.single_apply]

/-- The support of the sextic of a well formed list over `ZMod 3` is the set of points of its live
terms. -/
theorem ptsOf_toPoly {L : List Term} (hL : wellFormed L = true) : ptsOf (toPoly L) = suppOf L := by
  rw [ptsOf, support_toPoly hL]
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  ext u
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset,
    List.mem_map, List.mem_filter, suppOf]
  constructor
  · rintro ⟨β, ⟨hβ | ⟨m, hm, rfl⟩, h6⟩, rfl⟩
    · rw [hβ, Finsupp.single_eq_same] at h6
      exact absurd h6 (lt_irrefl 6)
    · exact ⟨m, hm, (ptOfExp_exp (hL.1 m hm.1).2).symm⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m.exp, ⟨Or.inr ⟨m, hm, rfl⟩, ?_⟩, ptOfExp_exp (hL.1 m hm.1).2⟩
    rw [Term.exp_apply_three]
    have := (hL.1 m hm.1).1
    omega

end Support

/-! ### The slopes in a given coordinate -/

section Slopes

/-- The weight `(w_0, w_1, w_2)` as a function on `Fin 3`. -/
noncomputable def toW (w : ℕ × ℕ × ℕ) : Fin 3 → ℝ :=
  ![(w.1 : ℝ), (w.2.1 : ℝ), (w.2.2 : ℝ)]

theorem toW_one : toW (1, 1, 1) = 1 := by
  funext l
  fin_cases l <;> simp [toW]

theorem toW_e₀ : toW (1, 0, 0) = Pi.single 0 1 := by
  funext l
  fin_cases l <;> simp [toW]

theorem toW_e₁ : toW (0, 1, 0) = Pi.single 1 1 := by
  funext l
  fin_cases l <;> simp [toW]

theorem toW_e₂ : toW (0, 0, 1) = Pi.single 2 1 := by
  funext l
  fin_cases l <;> simp [toW]

theorem slope_pt (w : ℕ × ℕ × ℕ) (m : Term) : slope (toW w) m.pt = (m.wdot w : ℝ) / m.i := by
  simp only [slope, wt, Term.pt, Term.wdot]
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_three, toW]

/-- If `phiCheck L w p q` holds, then `φ(w) = p / q` on the support of the live terms of `L`. -/
theorem phi_suppOf {L : List Term} (hL : wellFormed L = true) {w : ℕ × ℕ × ℕ} {p q : ℕ}
    {t : ℝ} (h : phiCheck L w p q = true) (ht : (p : ℝ) / q = t) :
    phi (suppOf L) (toW w) = t := by
  subst ht
  simp only [phiCheck, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨hq, m, hm, hmeq⟩, hall⟩ := h
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  have hpos : ∀ m' ∈ L.filter Term.live, (0 : ℝ) < m'.i := fun m' hm' => by
    have := (hL.1 m' (List.mem_filter.mp hm').1).1
    exact_mod_cast this
  have hmem : m.pt ∈ suppOf L := by
    simp only [suppOf, List.mem_toFinset, List.mem_map]
    exact ⟨m, hm, rfl⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_antisymm
  · refine (phi_le hmem _).trans_eq ?_
    rw [slope_pt, div_eq_div_iff (hpos m hm).ne' hqR.ne']
    have : (q : ℝ) * m.wdot w = p * m.i := by exact_mod_cast hmeq
    linarith
  · rw [le_phi_iff ⟨_, hmem⟩]
    intro u hu
    simp only [suppOf, List.mem_toFinset, List.mem_map] at hu
    obtain ⟨m', hm', rfl⟩ := hu
    rw [slope_pt, div_le_div_iff₀ hqR (hpos m' hm')]
    have : (p : ℝ) * m'.i ≤ q * m'.wdot w := by exact_mod_cast hall m' hm'
    linarith

/-- The slope data `(φ_z(1, 1, 1), (φ_z(e_l))_l, E)` of a point in one coordinate `z`, with the
support `S` of the sextic in `z`. If `z` is prepared, these are the slope data `dataOf` of the
point (`dataOf_eq_zData`). -/
noncomputable def zData (S : Finset (Pt (Fin 3))) (E : Finset (Fin 3)) : Data (Fin 3) :=
  ⟨phi S 1, fun l => phi S (Pi.single l 1), E⟩

theorem zData_suppOf {L : List Term} (hL : wellFormed L = true) (E : Finset (Fin 3))
    {p q p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {δ μ₀ μ₁ μ₂ : ℝ}
    (h : phiCheck L (1, 1, 1) p q = true) (ht : (p : ℝ) / q = δ)
    (h₀ : phiCheck L (1, 0, 0) p₀ q₀ = true) (ht₀ : (p₀ : ℝ) / q₀ = μ₀)
    (h₁ : phiCheck L (0, 1, 0) p₁ q₁ = true) (ht₁ : (p₁ : ℝ) / q₁ = μ₁)
    (h₂ : phiCheck L (0, 0, 1) p₂ q₂ = true) (ht₂ : (p₂ : ℝ) / q₂ = μ₂) :
    zData (suppOf L) E = ⟨δ, ![μ₀, μ₁, μ₂], E⟩ := by
  simp only [zData, Data.mk.injEq, and_true]
  refine ⟨by rw [← toW_one]; exact phi_suppOf hL h ht, funext fun l => ?_⟩
  fin_cases l
  · exact (congrArg (phi (suppOf L)) toW_e₀).symm.trans (phi_suppOf hL h₀ ht₀)
  · exact (congrArg (phi (suppOf L)) toW_e₁).symm.trans (phi_suppOf hL h₁ ht₁)
  · exact (congrArg (phi (suppOf L)) toW_e₂).symm.trans (phi_suppOf hL h₂ ht₂)

/-- The weights `(1, 1, 1)` and `e_l` of the slope data. -/
def dataWeights : Set (Fin 3 → ℝ) :=
  insert 1 (Set.range fun l => Pi.single l 1)

/-- If the coordinate `z` is prepared for `(1, 1, 1)` and the `e_l`, then the slope data of the
point are the data `zData` of the support in `z`. -/
theorem dataOf_eq_zData {Γ : Type*} {supp : Γ → Finset (Pt (Fin 3))} {z : Γ}
    (h : IsPrepared supp dataWeights z) (E : Finset (Fin 3)) :
    dataOf supp E = zData (supp z) E := by
  simp only [dataOf, zData, Data.mk.injEq, and_true]
  exact ⟨delta_eq_of_isPrepared h (Set.mem_insert _ _), funext fun l =>
    delta_eq_of_isPrepared h (Set.mem_insert_of_mem _ ⟨l, rfl⟩)⟩

end Slopes

/-! ### The terms of the strict transforms -/

section Lists

/-- The terms of the germ `W` at `ξ_0`, with integer coefficients. -/
def termsξ₀ : List Term :=
  [⟨2, 7, 1, 2, 1⟩, ⟨3, 1, 3, 2, 2⟩, ⟨5, 1, 6, 4, 1⟩, ⟨6, 2, 6, 4, 1⟩, ⟨6, 3, 7, 3, 1⟩]

theorem wellFormed_termsξ₀ : wellFormed termsξ₀ = true := by
  decide +kernel

/-- The terms of the strict transform `germNz` at `u = 1 + y_2`, before the translation, with
integer coefficients. -/
def termsNz : List Term :=
  [⟨2, 8, 1, 0, 1⟩, ⟨2, 8, 1, 1, 2⟩, ⟨2, 8, 1, 2, 1⟩, ⟨3, 3, 3, 0, 2⟩, ⟨3, 3, 3, 1, 4⟩,
   ⟨3, 3, 3, 2, 2⟩, ⟨5, 6, 6, 0, 1⟩, ⟨5, 6, 6, 1, 4⟩, ⟨5, 6, 6, 2, 6⟩, ⟨5, 6, 6, 3, 4⟩,
   ⟨5, 6, 6, 4, 1⟩, ⟨6, 6, 6, 0, 1⟩, ⟨6, 6, 6, 1, 4⟩, ⟨6, 6, 6, 2, 6⟩, ⟨6, 6, 6, 3, 4⟩,
   ⟨6, 6, 6, 4, 1⟩, ⟨6, 7, 7, 0, 1⟩, ⟨6, 7, 7, 1, 3⟩, ⟨6, 7, 7, 2, 3⟩, ⟨6, 7, 7, 3, 1⟩]

theorem wellFormed_termsNz : wellFormed termsNz = true := by
  decide +kernel

/-- The terms of the strict transform at `N`, with integer coefficients. -/
def termsN : List Term :=
  [⟨2, 8, 1, 0, 1⟩, ⟨2, 8, 1, 1, 2⟩, ⟨2, 8, 1, 2, 1⟩, ⟨3, 3, 3, 1, 4⟩, ⟨3, 3, 3, 2, 2⟩,
   ⟨3, 9, 2, 0, -1⟩, ⟨3, 9, 2, 1, -2⟩, ⟨3, 9, 2, 2, -1⟩, ⟨5, 6, 6, 0, 1⟩, ⟨5, 6, 6, 1, 4⟩,
   ⟨5, 6, 6, 2, 6⟩, ⟨5, 6, 6, 3, 4⟩, ⟨5, 6, 6, 4, 1⟩, ⟨5, 11, 4, 0, -1⟩, ⟨5, 11, 4, 1, -2⟩,
   ⟨5, 11, 4, 2, -1⟩, ⟨6, 6, 6, 2, 4⟩, ⟨6, 6, 6, 3, 4⟩, ⟨6, 6, 6, 4, 1⟩, ⟨6, 7, 7, 1, -1⟩,
   ⟨6, 7, 7, 2, -3⟩, ⟨6, 7, 7, 3, -3⟩, ⟨6, 7, 7, 4, -1⟩, ⟨6, 12, 5, 0, 1⟩, ⟨6, 12, 5, 1, 2⟩,
   ⟨6, 12, 5, 2, 1⟩]

theorem wellFormed_termsN : wellFormed termsN = true := by
  decide +kernel

/-- The terms of the strict transform at `N_0`, with integer coefficients. -/
def termsN₀ : List Term :=
  [⟨2, 6, 1, 0, 1⟩, ⟨2, 6, 1, 1, 2⟩, ⟨2, 6, 1, 2, 1⟩, ⟨3, 0, 3, 1, 1⟩, ⟨3, 0, 3, 2, 2⟩,
   ⟨3, 6, 2, 0, -1⟩, ⟨3, 6, 2, 1, -2⟩, ⟨3, 6, 2, 2, -1⟩, ⟨5, 1, 6, 0, 1⟩, ⟨5, 1, 6, 1, 4⟩,
   ⟨5, 1, 6, 2, 6⟩, ⟨5, 1, 6, 3, 4⟩, ⟨5, 1, 6, 4, 1⟩, ⟨5, 6, 4, 0, -1⟩, ⟨5, 6, 4, 1, -2⟩,
   ⟨5, 6, 4, 2, -1⟩, ⟨6, 0, 6, 2, 4⟩, ⟨6, 0, 6, 3, 4⟩, ⟨6, 0, 6, 4, 1⟩, ⟨6, 1, 7, 1, -1⟩,
   ⟨6, 1, 7, 2, -3⟩, ⟨6, 1, 7, 3, -3⟩, ⟨6, 1, 7, 4, -1⟩, ⟨6, 6, 5, 0, 1⟩, ⟨6, 6, 5, 1, 2⟩,
   ⟨6, 6, 5, 2, 1⟩]

theorem wellFormed_termsN₀ : wellFormed termsN₀ = true := by
  decide +kernel

/-- The terms of the strict transform at `N_1`, with integer coefficients. -/
def termsN₁ : List Term :=
  [⟨2, 5, 1, 0, 1⟩, ⟨2, 6, 1, 1, 2⟩, ⟨2, 7, 1, 2, 1⟩, ⟨3, 1, 3, 1, 1⟩, ⟨3, 2, 3, 2, 2⟩,
   ⟨3, 5, 2, 0, 2⟩, ⟨3, 6, 2, 1, 4⟩, ⟨3, 7, 2, 2, 2⟩, ⟨5, 2, 6, 0, 1⟩, ⟨5, 3, 6, 1, 4⟩,
   ⟨5, 4, 6, 2, 6⟩, ⟨5, 5, 4, 0, -1⟩, ⟨5, 5, 6, 3, 4⟩, ⟨5, 6, 4, 1, -2⟩, ⟨5, 6, 6, 4, 1⟩,
   ⟨5, 7, 4, 2, -1⟩, ⟨6, 2, 6, 2, 1⟩, ⟨6, 3, 6, 3, 1⟩, ⟨6, 3, 7, 1, -1⟩, ⟨6, 4, 6, 4, 1⟩,
   ⟨6, 4, 7, 2, -3⟩, ⟨6, 5, 5, 0, 1⟩, ⟨6, 5, 7, 3, -3⟩, ⟨6, 6, 5, 1, 2⟩, ⟨6, 6, 7, 4, -1⟩,
   ⟨6, 7, 5, 2, 1⟩]

theorem wellFormed_termsN₁ : wellFormed termsN₁ = true := by
  decide +kernel

/-- The terms of the strict transform at `N_2`, with integer coefficients. -/
def termsN₂ : List Term :=
  [⟨2, 5, 1, 4, 1⟩, ⟨2, 6, 1, 6, 2⟩, ⟨2, 7, 1, 8, 1⟩, ⟨3, 1, 3, 2, 1⟩, ⟨3, 2, 3, 4, 2⟩,
   ⟨3, 5, 2, 4, 2⟩, ⟨3, 6, 2, 6, 4⟩, ⟨3, 7, 2, 8, 2⟩, ⟨5, 2, 6, 3, 1⟩, ⟨5, 3, 6, 5, 4⟩,
   ⟨5, 4, 6, 7, 6⟩, ⟨5, 5, 4, 4, -1⟩, ⟨5, 5, 6, 9, 4⟩, ⟨5, 6, 4, 6, -2⟩, ⟨5, 6, 6, 11, 1⟩,
   ⟨5, 7, 4, 8, -1⟩, ⟨6, 2, 6, 4, 1⟩, ⟨6, 3, 6, 6, 1⟩, ⟨6, 3, 7, 5, -1⟩, ⟨6, 4, 6, 8, 1⟩,
   ⟨6, 4, 7, 7, -3⟩, ⟨6, 5, 5, 4, 1⟩, ⟨6, 5, 7, 9, -3⟩, ⟨6, 6, 5, 6, 2⟩, ⟨6, 6, 7, 11, -1⟩,
   ⟨6, 7, 5, 8, 1⟩]

theorem wellFormed_termsN₂ : wellFormed termsN₂ = true := by
  decide +kernel

/-- The terms of the strict transform `germN₃z` at `v = 1 + w_2`, before the translation, with
integer coefficients. -/
def termsN₃zOne : List Term :=
  [⟨2, 8, 1, 0, 1⟩, ⟨2, 8, 1, 1, 4⟩, ⟨2, 8, 1, 2, 6⟩, ⟨2, 8, 1, 3, 4⟩, ⟨2, 8, 1, 4, 1⟩,
   ⟨2, 11, 1, 0, 2⟩, ⟨2, 11, 1, 1, 12⟩, ⟨2, 11, 1, 2, 30⟩, ⟨2, 11, 1, 3, 40⟩, ⟨2, 11, 1, 4, 30⟩,
   ⟨2, 11, 1, 5, 12⟩, ⟨2, 11, 1, 6, 2⟩, ⟨2, 14, 1, 0, 1⟩, ⟨2, 14, 1, 1, 8⟩, ⟨2, 14, 1, 2, 28⟩,
   ⟨2, 14, 1, 3, 56⟩, ⟨2, 14, 1, 4, 70⟩, ⟨2, 14, 1, 5, 56⟩, ⟨2, 14, 1, 6, 28⟩, ⟨2, 14, 1, 7, 8⟩,
   ⟨2, 14, 1, 8, 1⟩, ⟨3, 3, 3, 0, 1⟩, ⟨3, 3, 3, 1, 2⟩, ⟨3, 3, 3, 2, 1⟩, ⟨3, 6, 3, 0, 2⟩,
   ⟨3, 6, 3, 1, 8⟩, ⟨3, 6, 3, 2, 12⟩, ⟨3, 6, 3, 3, 8⟩, ⟨3, 6, 3, 4, 2⟩, ⟨3, 8, 2, 0, 2⟩,
   ⟨3, 8, 2, 1, 8⟩, ⟨3, 8, 2, 2, 12⟩, ⟨3, 8, 2, 3, 8⟩, ⟨3, 8, 2, 4, 2⟩, ⟨3, 11, 2, 0, 4⟩,
   ⟨3, 11, 2, 1, 24⟩, ⟨3, 11, 2, 2, 60⟩, ⟨3, 11, 2, 3, 80⟩, ⟨3, 11, 2, 4, 60⟩, ⟨3, 11, 2, 5, 24⟩,
   ⟨3, 11, 2, 6, 4⟩, ⟨3, 14, 2, 0, 2⟩, ⟨3, 14, 2, 1, 16⟩, ⟨3, 14, 2, 2, 56⟩, ⟨3, 14, 2, 3, 112⟩,
   ⟨3, 14, 2, 4, 140⟩, ⟨3, 14, 2, 5, 112⟩, ⟨3, 14, 2, 6, 56⟩, ⟨3, 14, 2, 7, 16⟩, ⟨3, 14, 2, 8, 2⟩,
   ⟨5, 6, 6, 0, 1⟩, ⟨5, 6, 6, 1, 3⟩, ⟨5, 6, 6, 2, 3⟩, ⟨5, 6, 6, 3, 1⟩, ⟨5, 8, 4, 0, -1⟩,
   ⟨5, 8, 4, 1, -4⟩, ⟨5, 8, 4, 2, -6⟩, ⟨5, 8, 4, 3, -4⟩, ⟨5, 8, 4, 4, -1⟩, ⟨5, 9, 6, 0, 4⟩,
   ⟨5, 9, 6, 1, 20⟩, ⟨5, 9, 6, 2, 40⟩, ⟨5, 9, 6, 3, 40⟩, ⟨5, 9, 6, 4, 20⟩, ⟨5, 9, 6, 5, 4⟩,
   ⟨5, 11, 4, 0, -2⟩, ⟨5, 11, 4, 1, -12⟩, ⟨5, 11, 4, 2, -30⟩, ⟨5, 11, 4, 3, -40⟩,
   ⟨5, 11, 4, 4, -30⟩, ⟨5, 11, 4, 5, -12⟩, ⟨5, 11, 4, 6, -2⟩, ⟨5, 12, 6, 0, 6⟩, ⟨5, 12, 6, 1, 42⟩,
   ⟨5, 12, 6, 2, 126⟩, ⟨5, 12, 6, 3, 210⟩, ⟨5, 12, 6, 4, 210⟩, ⟨5, 12, 6, 5, 126⟩,
   ⟨5, 12, 6, 6, 42⟩, ⟨5, 12, 6, 7, 6⟩, ⟨5, 14, 4, 0, -1⟩, ⟨5, 14, 4, 1, -8⟩, ⟨5, 14, 4, 2, -28⟩,
   ⟨5, 14, 4, 3, -56⟩, ⟨5, 14, 4, 4, -70⟩, ⟨5, 14, 4, 5, -56⟩, ⟨5, 14, 4, 6, -28⟩,
   ⟨5, 14, 4, 7, -8⟩, ⟨5, 14, 4, 8, -1⟩, ⟨5, 15, 6, 0, 4⟩, ⟨5, 15, 6, 1, 36⟩, ⟨5, 15, 6, 2, 144⟩,
   ⟨5, 15, 6, 3, 336⟩, ⟨5, 15, 6, 4, 504⟩, ⟨5, 15, 6, 5, 504⟩, ⟨5, 15, 6, 6, 336⟩,
   ⟨5, 15, 6, 7, 144⟩, ⟨5, 15, 6, 8, 36⟩, ⟨5, 15, 6, 9, 4⟩, ⟨5, 18, 6, 0, 1⟩, ⟨5, 18, 6, 1, 11⟩,
   ⟨5, 18, 6, 2, 55⟩, ⟨5, 18, 6, 3, 165⟩, ⟨5, 18, 6, 4, 330⟩, ⟨5, 18, 6, 5, 462⟩,
   ⟨5, 18, 6, 6, 462⟩, ⟨5, 18, 6, 7, 330⟩, ⟨5, 18, 6, 8, 165⟩, ⟨5, 18, 6, 9, 55⟩,
   ⟨5, 18, 6, 10, 11⟩, ⟨5, 18, 6, 11, 1⟩, ⟨6, 6, 6, 0, 1⟩, ⟨6, 6, 6, 1, 4⟩, ⟨6, 6, 6, 2, 6⟩,
   ⟨6, 6, 6, 3, 4⟩, ⟨6, 6, 6, 4, 1⟩, ⟨6, 8, 5, 0, 1⟩, ⟨6, 8, 5, 1, 4⟩, ⟨6, 8, 5, 2, 6⟩,
   ⟨6, 8, 5, 3, 4⟩, ⟨6, 8, 5, 4, 1⟩, ⟨6, 9, 6, 0, 1⟩, ⟨6, 9, 6, 1, 6⟩, ⟨6, 9, 6, 2, 15⟩,
   ⟨6, 9, 6, 3, 20⟩, ⟨6, 9, 6, 4, 15⟩, ⟨6, 9, 6, 5, 6⟩, ⟨6, 9, 6, 6, 1⟩, ⟨6, 9, 7, 0, -1⟩,
   ⟨6, 9, 7, 1, -5⟩, ⟨6, 9, 7, 2, -10⟩, ⟨6, 9, 7, 3, -10⟩, ⟨6, 9, 7, 4, -5⟩, ⟨6, 9, 7, 5, -1⟩,
   ⟨6, 11, 5, 0, 2⟩, ⟨6, 11, 5, 1, 12⟩, ⟨6, 11, 5, 2, 30⟩, ⟨6, 11, 5, 3, 40⟩, ⟨6, 11, 5, 4, 30⟩,
   ⟨6, 11, 5, 5, 12⟩, ⟨6, 11, 5, 6, 2⟩, ⟨6, 12, 6, 0, 1⟩, ⟨6, 12, 6, 1, 8⟩, ⟨6, 12, 6, 2, 28⟩,
   ⟨6, 12, 6, 3, 56⟩, ⟨6, 12, 6, 4, 70⟩, ⟨6, 12, 6, 5, 56⟩, ⟨6, 12, 6, 6, 28⟩, ⟨6, 12, 6, 7, 8⟩,
   ⟨6, 12, 6, 8, 1⟩, ⟨6, 12, 7, 0, -3⟩, ⟨6, 12, 7, 1, -21⟩, ⟨6, 12, 7, 2, -63⟩, ⟨6, 12, 7, 3, -105⟩,
   ⟨6, 12, 7, 4, -105⟩, ⟨6, 12, 7, 5, -63⟩, ⟨6, 12, 7, 6, -21⟩, ⟨6, 12, 7, 7, -3⟩, ⟨6, 14, 5, 0, 1⟩,
   ⟨6, 14, 5, 1, 8⟩, ⟨6, 14, 5, 2, 28⟩, ⟨6, 14, 5, 3, 56⟩, ⟨6, 14, 5, 4, 70⟩, ⟨6, 14, 5, 5, 56⟩,
   ⟨6, 14, 5, 6, 28⟩, ⟨6, 14, 5, 7, 8⟩, ⟨6, 14, 5, 8, 1⟩, ⟨6, 15, 7, 0, -3⟩, ⟨6, 15, 7, 1, -27⟩,
   ⟨6, 15, 7, 2, -108⟩, ⟨6, 15, 7, 3, -252⟩, ⟨6, 15, 7, 4, -378⟩, ⟨6, 15, 7, 5, -378⟩,
   ⟨6, 15, 7, 6, -252⟩, ⟨6, 15, 7, 7, -108⟩, ⟨6, 15, 7, 8, -27⟩, ⟨6, 15, 7, 9, -3⟩,
   ⟨6, 18, 7, 0, -1⟩, ⟨6, 18, 7, 1, -11⟩, ⟨6, 18, 7, 2, -55⟩, ⟨6, 18, 7, 3, -165⟩,
   ⟨6, 18, 7, 4, -330⟩, ⟨6, 18, 7, 5, -462⟩, ⟨6, 18, 7, 6, -462⟩, ⟨6, 18, 7, 7, -330⟩,
   ⟨6, 18, 7, 8, -165⟩, ⟨6, 18, 7, 9, -55⟩, ⟨6, 18, 7, 10, -11⟩, ⟨6, 18, 7, 11, -1⟩]

theorem wellFormed_termsN₃zOne : wellFormed termsN₃zOne = true := by
  decide +kernel

/-- The terms of the strict transform `germN₃z` at `v = 2 + w_2`, before the translation, with
integer coefficients. -/
def termsN₃zTwo : List Term :=
  [⟨2, 8, 1, 0, 16⟩, ⟨2, 8, 1, 1, 32⟩, ⟨2, 8, 1, 2, 24⟩, ⟨2, 8, 1, 3, 8⟩, ⟨2, 8, 1, 4, 1⟩,
   ⟨2, 11, 1, 0, 128⟩, ⟨2, 11, 1, 1, 384⟩, ⟨2, 11, 1, 2, 480⟩, ⟨2, 11, 1, 3, 320⟩,
   ⟨2, 11, 1, 4, 120⟩, ⟨2, 11, 1, 5, 24⟩, ⟨2, 11, 1, 6, 2⟩, ⟨2, 14, 1, 0, 256⟩, ⟨2, 14, 1, 1, 1024⟩,
   ⟨2, 14, 1, 2, 1792⟩, ⟨2, 14, 1, 3, 1792⟩, ⟨2, 14, 1, 4, 1120⟩, ⟨2, 14, 1, 5, 448⟩,
   ⟨2, 14, 1, 6, 112⟩, ⟨2, 14, 1, 7, 16⟩, ⟨2, 14, 1, 8, 1⟩, ⟨3, 3, 3, 0, 4⟩, ⟨3, 3, 3, 1, 4⟩,
   ⟨3, 3, 3, 2, 1⟩, ⟨3, 6, 3, 0, 32⟩, ⟨3, 6, 3, 1, 64⟩, ⟨3, 6, 3, 2, 48⟩, ⟨3, 6, 3, 3, 16⟩,
   ⟨3, 6, 3, 4, 2⟩, ⟨3, 8, 2, 0, 32⟩, ⟨3, 8, 2, 1, 64⟩, ⟨3, 8, 2, 2, 48⟩, ⟨3, 8, 2, 3, 16⟩,
   ⟨3, 8, 2, 4, 2⟩, ⟨3, 11, 2, 0, 256⟩, ⟨3, 11, 2, 1, 768⟩, ⟨3, 11, 2, 2, 960⟩, ⟨3, 11, 2, 3, 640⟩,
   ⟨3, 11, 2, 4, 240⟩, ⟨3, 11, 2, 5, 48⟩, ⟨3, 11, 2, 6, 4⟩, ⟨3, 14, 2, 0, 512⟩, ⟨3, 14, 2, 1, 2048⟩,
   ⟨3, 14, 2, 2, 3584⟩, ⟨3, 14, 2, 3, 3584⟩, ⟨3, 14, 2, 4, 2240⟩, ⟨3, 14, 2, 5, 896⟩,
   ⟨3, 14, 2, 6, 224⟩, ⟨3, 14, 2, 7, 32⟩, ⟨3, 14, 2, 8, 2⟩, ⟨5, 6, 6, 0, 8⟩, ⟨5, 6, 6, 1, 12⟩,
   ⟨5, 6, 6, 2, 6⟩, ⟨5, 6, 6, 3, 1⟩, ⟨5, 8, 4, 0, -16⟩, ⟨5, 8, 4, 1, -32⟩, ⟨5, 8, 4, 2, -24⟩,
   ⟨5, 8, 4, 3, -8⟩, ⟨5, 8, 4, 4, -1⟩, ⟨5, 9, 6, 0, 128⟩, ⟨5, 9, 6, 1, 320⟩, ⟨5, 9, 6, 2, 320⟩,
   ⟨5, 9, 6, 3, 160⟩, ⟨5, 9, 6, 4, 40⟩, ⟨5, 9, 6, 5, 4⟩, ⟨5, 11, 4, 0, -128⟩, ⟨5, 11, 4, 1, -384⟩,
   ⟨5, 11, 4, 2, -480⟩, ⟨5, 11, 4, 3, -320⟩, ⟨5, 11, 4, 4, -120⟩, ⟨5, 11, 4, 5, -24⟩,
   ⟨5, 11, 4, 6, -2⟩, ⟨5, 12, 6, 0, 768⟩, ⟨5, 12, 6, 1, 2688⟩, ⟨5, 12, 6, 2, 4032⟩,
   ⟨5, 12, 6, 3, 3360⟩, ⟨5, 12, 6, 4, 1680⟩, ⟨5, 12, 6, 5, 504⟩, ⟨5, 12, 6, 6, 84⟩,
   ⟨5, 12, 6, 7, 6⟩, ⟨5, 14, 4, 0, -256⟩, ⟨5, 14, 4, 1, -1024⟩, ⟨5, 14, 4, 2, -1792⟩,
   ⟨5, 14, 4, 3, -1792⟩, ⟨5, 14, 4, 4, -1120⟩, ⟨5, 14, 4, 5, -448⟩, ⟨5, 14, 4, 6, -112⟩,
   ⟨5, 14, 4, 7, -16⟩, ⟨5, 14, 4, 8, -1⟩, ⟨5, 15, 6, 0, 2048⟩, ⟨5, 15, 6, 1, 9216⟩,
   ⟨5, 15, 6, 2, 18432⟩, ⟨5, 15, 6, 3, 21504⟩, ⟨5, 15, 6, 4, 16128⟩, ⟨5, 15, 6, 5, 8064⟩,
   ⟨5, 15, 6, 6, 2688⟩, ⟨5, 15, 6, 7, 576⟩, ⟨5, 15, 6, 8, 72⟩, ⟨5, 15, 6, 9, 4⟩,
   ⟨5, 18, 6, 0, 2048⟩, ⟨5, 18, 6, 1, 11264⟩, ⟨5, 18, 6, 2, 28160⟩, ⟨5, 18, 6, 3, 42240⟩,
   ⟨5, 18, 6, 4, 42240⟩, ⟨5, 18, 6, 5, 29568⟩, ⟨5, 18, 6, 6, 14784⟩, ⟨5, 18, 6, 7, 5280⟩,
   ⟨5, 18, 6, 8, 1320⟩, ⟨5, 18, 6, 9, 220⟩, ⟨5, 18, 6, 10, 22⟩, ⟨5, 18, 6, 11, 1⟩, ⟨6, 6, 6, 0, 16⟩,
   ⟨6, 6, 6, 1, 32⟩, ⟨6, 6, 6, 2, 24⟩, ⟨6, 6, 6, 3, 8⟩, ⟨6, 6, 6, 4, 1⟩, ⟨6, 8, 5, 0, 16⟩,
   ⟨6, 8, 5, 1, 32⟩, ⟨6, 8, 5, 2, 24⟩, ⟨6, 8, 5, 3, 8⟩, ⟨6, 8, 5, 4, 1⟩, ⟨6, 9, 6, 0, 64⟩,
   ⟨6, 9, 6, 1, 192⟩, ⟨6, 9, 6, 2, 240⟩, ⟨6, 9, 6, 3, 160⟩, ⟨6, 9, 6, 4, 60⟩, ⟨6, 9, 6, 5, 12⟩,
   ⟨6, 9, 6, 6, 1⟩, ⟨6, 9, 7, 0, -32⟩, ⟨6, 9, 7, 1, -80⟩, ⟨6, 9, 7, 2, -80⟩, ⟨6, 9, 7, 3, -40⟩,
   ⟨6, 9, 7, 4, -10⟩, ⟨6, 9, 7, 5, -1⟩, ⟨6, 11, 5, 0, 128⟩, ⟨6, 11, 5, 1, 384⟩, ⟨6, 11, 5, 2, 480⟩,
   ⟨6, 11, 5, 3, 320⟩, ⟨6, 11, 5, 4, 120⟩, ⟨6, 11, 5, 5, 24⟩, ⟨6, 11, 5, 6, 2⟩, ⟨6, 12, 6, 0, 256⟩,
   ⟨6, 12, 6, 1, 1024⟩, ⟨6, 12, 6, 2, 1792⟩, ⟨6, 12, 6, 3, 1792⟩, ⟨6, 12, 6, 4, 1120⟩,
   ⟨6, 12, 6, 5, 448⟩, ⟨6, 12, 6, 6, 112⟩, ⟨6, 12, 6, 7, 16⟩, ⟨6, 12, 6, 8, 1⟩, ⟨6, 12, 7, 0, -384⟩,
   ⟨6, 12, 7, 1, -1344⟩, ⟨6, 12, 7, 2, -2016⟩, ⟨6, 12, 7, 3, -1680⟩, ⟨6, 12, 7, 4, -840⟩,
   ⟨6, 12, 7, 5, -252⟩, ⟨6, 12, 7, 6, -42⟩, ⟨6, 12, 7, 7, -3⟩, ⟨6, 14, 5, 0, 256⟩,
   ⟨6, 14, 5, 1, 1024⟩, ⟨6, 14, 5, 2, 1792⟩, ⟨6, 14, 5, 3, 1792⟩, ⟨6, 14, 5, 4, 1120⟩,
   ⟨6, 14, 5, 5, 448⟩, ⟨6, 14, 5, 6, 112⟩, ⟨6, 14, 5, 7, 16⟩, ⟨6, 14, 5, 8, 1⟩,
   ⟨6, 15, 7, 0, -1536⟩, ⟨6, 15, 7, 1, -6912⟩, ⟨6, 15, 7, 2, -13824⟩, ⟨6, 15, 7, 3, -16128⟩,
   ⟨6, 15, 7, 4, -12096⟩, ⟨6, 15, 7, 5, -6048⟩, ⟨6, 15, 7, 6, -2016⟩, ⟨6, 15, 7, 7, -432⟩,
   ⟨6, 15, 7, 8, -54⟩, ⟨6, 15, 7, 9, -3⟩, ⟨6, 18, 7, 0, -2048⟩, ⟨6, 18, 7, 1, -11264⟩,
   ⟨6, 18, 7, 2, -28160⟩, ⟨6, 18, 7, 3, -42240⟩, ⟨6, 18, 7, 4, -42240⟩, ⟨6, 18, 7, 5, -29568⟩,
   ⟨6, 18, 7, 6, -14784⟩, ⟨6, 18, 7, 7, -5280⟩, ⟨6, 18, 7, 8, -1320⟩, ⟨6, 18, 7, 9, -220⟩,
   ⟨6, 18, 7, 10, -22⟩, ⟨6, 18, 7, 11, -1⟩]

theorem wellFormed_termsN₃zTwo : wellFormed termsN₃zTwo = true := by
  decide +kernel

/-- The terms of the strict transform at `N_3` for `λ' = 1`, that is, `v = 1 + w_2`, with integer
coefficients. -/
def termsN₃One : List Term :=
  [⟨2, 8, 1, 0, 1⟩, ⟨2, 8, 1, 1, 4⟩, ⟨2, 8, 1, 2, 6⟩, ⟨2, 8, 1, 3, 4⟩, ⟨2, 8, 1, 4, 1⟩,
   ⟨2, 11, 1, 0, 2⟩, ⟨2, 11, 1, 1, 12⟩, ⟨2, 11, 1, 2, 30⟩, ⟨2, 11, 1, 3, 40⟩, ⟨2, 11, 1, 4, 30⟩,
   ⟨2, 11, 1, 5, 12⟩, ⟨2, 11, 1, 6, 2⟩, ⟨2, 14, 1, 0, 1⟩, ⟨2, 14, 1, 1, 8⟩, ⟨2, 14, 1, 2, 28⟩,
   ⟨2, 14, 1, 3, 56⟩, ⟨2, 14, 1, 4, 70⟩, ⟨2, 14, 1, 5, 56⟩, ⟨2, 14, 1, 6, 28⟩, ⟨2, 14, 1, 7, 8⟩,
   ⟨2, 14, 1, 8, 1⟩, ⟨3, 3, 3, 1, 2⟩, ⟨3, 3, 3, 2, 1⟩, ⟨3, 6, 3, 0, 2⟩, ⟨3, 6, 3, 1, 8⟩,
   ⟨3, 6, 3, 2, 12⟩, ⟨3, 6, 3, 3, 8⟩, ⟨3, 6, 3, 4, 2⟩, ⟨3, 8, 2, 0, 2⟩, ⟨3, 8, 2, 1, 8⟩,
   ⟨3, 8, 2, 2, 12⟩, ⟨3, 8, 2, 3, 8⟩, ⟨3, 8, 2, 4, 2⟩, ⟨3, 9, 2, 0, 1⟩, ⟨3, 9, 2, 1, 4⟩,
   ⟨3, 9, 2, 2, 6⟩, ⟨3, 9, 2, 3, 4⟩, ⟨3, 9, 2, 4, 1⟩, ⟨3, 11, 2, 0, 4⟩, ⟨3, 11, 2, 1, 24⟩,
   ⟨3, 11, 2, 2, 60⟩, ⟨3, 11, 2, 3, 80⟩, ⟨3, 11, 2, 4, 60⟩, ⟨3, 11, 2, 5, 24⟩, ⟨3, 11, 2, 6, 4⟩,
   ⟨3, 12, 2, 0, 2⟩, ⟨3, 12, 2, 1, 12⟩, ⟨3, 12, 2, 2, 30⟩, ⟨3, 12, 2, 3, 40⟩, ⟨3, 12, 2, 4, 30⟩,
   ⟨3, 12, 2, 5, 12⟩, ⟨3, 12, 2, 6, 2⟩, ⟨3, 14, 2, 0, 2⟩, ⟨3, 14, 2, 1, 16⟩, ⟨3, 14, 2, 2, 56⟩,
   ⟨3, 14, 2, 3, 112⟩, ⟨3, 14, 2, 4, 140⟩, ⟨3, 14, 2, 5, 112⟩, ⟨3, 14, 2, 6, 56⟩, ⟨3, 14, 2, 7, 16⟩,
   ⟨3, 14, 2, 8, 2⟩, ⟨3, 15, 2, 0, 1⟩, ⟨3, 15, 2, 1, 8⟩, ⟨3, 15, 2, 2, 28⟩, ⟨3, 15, 2, 3, 56⟩,
   ⟨3, 15, 2, 4, 70⟩, ⟨3, 15, 2, 5, 56⟩, ⟨3, 15, 2, 6, 28⟩, ⟨3, 15, 2, 7, 8⟩, ⟨3, 15, 2, 8, 1⟩,
   ⟨5, 6, 6, 0, 1⟩, ⟨5, 6, 6, 1, 3⟩, ⟨5, 6, 6, 2, 3⟩, ⟨5, 6, 6, 3, 1⟩, ⟨5, 8, 4, 0, -1⟩,
   ⟨5, 8, 4, 1, -4⟩, ⟨5, 8, 4, 2, -6⟩, ⟨5, 8, 4, 3, -4⟩, ⟨5, 8, 4, 4, -1⟩, ⟨5, 9, 6, 0, 4⟩,
   ⟨5, 9, 6, 1, 20⟩, ⟨5, 9, 6, 2, 40⟩, ⟨5, 9, 6, 3, 40⟩, ⟨5, 9, 6, 4, 20⟩, ⟨5, 9, 6, 5, 4⟩,
   ⟨5, 11, 4, 0, -1⟩, ⟨5, 11, 4, 1, -8⟩, ⟨5, 11, 4, 2, -24⟩, ⟨5, 11, 4, 3, -36⟩, ⟨5, 11, 4, 4, -29⟩,
   ⟨5, 11, 4, 5, -12⟩, ⟨5, 11, 4, 6, -2⟩, ⟨5, 12, 6, 0, 6⟩, ⟨5, 12, 6, 1, 42⟩, ⟨5, 12, 6, 2, 126⟩,
   ⟨5, 12, 6, 3, 210⟩, ⟨5, 12, 6, 4, 210⟩, ⟨5, 12, 6, 5, 126⟩, ⟨5, 12, 6, 6, 42⟩, ⟨5, 12, 6, 7, 6⟩,
   ⟨5, 14, 4, 0, 1⟩, ⟨5, 14, 4, 1, 4⟩, ⟨5, 14, 4, 2, 2⟩, ⟨5, 14, 4, 3, -16⟩, ⟨5, 14, 4, 4, -40⟩,
   ⟨5, 14, 4, 5, -44⟩, ⟨5, 14, 4, 6, -26⟩, ⟨5, 14, 4, 7, -8⟩, ⟨5, 14, 4, 8, -1⟩, ⟨5, 15, 6, 0, 4⟩,
   ⟨5, 15, 6, 1, 36⟩, ⟨5, 15, 6, 2, 144⟩, ⟨5, 15, 6, 3, 336⟩, ⟨5, 15, 6, 4, 504⟩,
   ⟨5, 15, 6, 5, 504⟩, ⟨5, 15, 6, 6, 336⟩, ⟨5, 15, 6, 7, 144⟩, ⟨5, 15, 6, 8, 36⟩, ⟨5, 15, 6, 9, 4⟩,
   ⟨5, 17, 4, 0, 1⟩, ⟨5, 17, 4, 1, 8⟩, ⟨5, 17, 4, 2, 28⟩, ⟨5, 17, 4, 3, 56⟩, ⟨5, 17, 4, 4, 70⟩,
   ⟨5, 17, 4, 5, 56⟩, ⟨5, 17, 4, 6, 28⟩, ⟨5, 17, 4, 7, 8⟩, ⟨5, 17, 4, 8, 1⟩, ⟨5, 18, 6, 0, 1⟩,
   ⟨5, 18, 6, 1, 11⟩, ⟨5, 18, 6, 2, 55⟩, ⟨5, 18, 6, 3, 165⟩, ⟨5, 18, 6, 4, 330⟩, ⟨5, 18, 6, 5, 462⟩,
   ⟨5, 18, 6, 6, 462⟩, ⟨5, 18, 6, 7, 330⟩, ⟨5, 18, 6, 8, 165⟩, ⟨5, 18, 6, 9, 55⟩,
   ⟨5, 18, 6, 10, 11⟩, ⟨5, 18, 6, 11, 1⟩, ⟨6, 6, 6, 2, 4⟩, ⟨6, 6, 6, 3, 4⟩, ⟨6, 6, 6, 4, 1⟩,
   ⟨6, 7, 7, 0, 1⟩, ⟨6, 7, 7, 1, 3⟩, ⟨6, 7, 7, 2, 3⟩, ⟨6, 7, 7, 3, 1⟩, ⟨6, 8, 5, 0, 1⟩,
   ⟨6, 8, 5, 1, 4⟩, ⟨6, 8, 5, 2, 6⟩, ⟨6, 8, 5, 3, 4⟩, ⟨6, 8, 5, 4, 1⟩, ⟨6, 9, 5, 0, -1⟩,
   ⟨6, 9, 5, 1, -4⟩, ⟨6, 9, 5, 2, -6⟩, ⟨6, 9, 5, 3, -4⟩, ⟨6, 9, 5, 4, -1⟩, ⟨6, 9, 6, 1, 2⟩,
   ⟨6, 9, 6, 2, 9⟩, ⟨6, 9, 6, 3, 16⟩, ⟨6, 9, 6, 4, 14⟩, ⟨6, 9, 6, 5, 6⟩, ⟨6, 9, 6, 6, 1⟩,
   ⟨6, 9, 7, 0, -1⟩, ⟨6, 9, 7, 1, -5⟩, ⟨6, 9, 7, 2, -10⟩, ⟨6, 9, 7, 3, -10⟩, ⟨6, 9, 7, 4, -5⟩,
   ⟨6, 9, 7, 5, -1⟩, ⟨6, 10, 7, 0, 4⟩, ⟨6, 10, 7, 1, 20⟩, ⟨6, 10, 7, 2, 40⟩, ⟨6, 10, 7, 3, 40⟩,
   ⟨6, 10, 7, 4, 20⟩, ⟨6, 10, 7, 5, 4⟩, ⟨6, 11, 5, 0, 4⟩, ⟨6, 11, 5, 1, 20⟩, ⟨6, 11, 5, 2, 42⟩,
   ⟨6, 11, 5, 3, 48⟩, ⟨6, 11, 5, 4, 32⟩, ⟨6, 11, 5, 5, 12⟩, ⟨6, 11, 5, 6, 2⟩, ⟨6, 12, 5, 0, -1⟩,
   ⟨6, 12, 5, 1, -8⟩, ⟨6, 12, 5, 2, -24⟩, ⟨6, 12, 5, 3, -36⟩, ⟨6, 12, 5, 4, -29⟩,
   ⟨6, 12, 5, 5, -12⟩, ⟨6, 12, 5, 6, -2⟩, ⟨6, 12, 6, 0, 1⟩, ⟨6, 12, 6, 1, 8⟩, ⟨6, 12, 6, 2, 28⟩,
   ⟨6, 12, 6, 3, 56⟩, ⟨6, 12, 6, 4, 70⟩, ⟨6, 12, 6, 5, 56⟩, ⟨6, 12, 6, 6, 28⟩, ⟨6, 12, 6, 7, 8⟩,
   ⟨6, 12, 6, 8, 1⟩, ⟨6, 12, 7, 0, -3⟩, ⟨6, 12, 7, 1, -21⟩, ⟨6, 12, 7, 2, -63⟩, ⟨6, 12, 7, 3, -105⟩,
   ⟨6, 12, 7, 4, -105⟩, ⟨6, 12, 7, 5, -63⟩, ⟨6, 12, 7, 6, -21⟩, ⟨6, 12, 7, 7, -3⟩, ⟨6, 13, 7, 0, 6⟩,
   ⟨6, 13, 7, 1, 42⟩, ⟨6, 13, 7, 2, 126⟩, ⟨6, 13, 7, 3, 210⟩, ⟨6, 13, 7, 4, 210⟩,
   ⟨6, 13, 7, 5, 126⟩, ⟨6, 13, 7, 6, 42⟩, ⟨6, 13, 7, 7, 6⟩, ⟨6, 14, 5, 0, 5⟩, ⟨6, 14, 5, 1, 32⟩,
   ⟨6, 14, 5, 2, 88⟩, ⟨6, 14, 5, 3, 136⟩, ⟨6, 14, 5, 4, 130⟩, ⟨6, 14, 5, 5, 80⟩, ⟨6, 14, 5, 6, 32⟩,
   ⟨6, 14, 5, 7, 8⟩, ⟨6, 14, 5, 8, 1⟩, ⟨6, 15, 5, 0, 1⟩, ⟨6, 15, 5, 1, 4⟩, ⟨6, 15, 5, 2, 2⟩,
   ⟨6, 15, 5, 3, -16⟩, ⟨6, 15, 5, 4, -40⟩, ⟨6, 15, 5, 5, -44⟩, ⟨6, 15, 5, 6, -26⟩,
   ⟨6, 15, 5, 7, -8⟩, ⟨6, 15, 5, 8, -1⟩, ⟨6, 15, 7, 0, -3⟩, ⟨6, 15, 7, 1, -27⟩, ⟨6, 15, 7, 2, -108⟩,
   ⟨6, 15, 7, 3, -252⟩, ⟨6, 15, 7, 4, -378⟩, ⟨6, 15, 7, 5, -378⟩, ⟨6, 15, 7, 6, -252⟩,
   ⟨6, 15, 7, 7, -108⟩, ⟨6, 15, 7, 8, -27⟩, ⟨6, 15, 7, 9, -3⟩, ⟨6, 16, 7, 0, 4⟩, ⟨6, 16, 7, 1, 36⟩,
   ⟨6, 16, 7, 2, 144⟩, ⟨6, 16, 7, 3, 336⟩, ⟨6, 16, 7, 4, 504⟩, ⟨6, 16, 7, 5, 504⟩,
   ⟨6, 16, 7, 6, 336⟩, ⟨6, 16, 7, 7, 144⟩, ⟨6, 16, 7, 8, 36⟩, ⟨6, 16, 7, 9, 4⟩, ⟨6, 17, 5, 0, 2⟩,
   ⟨6, 17, 5, 1, 16⟩, ⟨6, 17, 5, 2, 56⟩, ⟨6, 17, 5, 3, 112⟩, ⟨6, 17, 5, 4, 140⟩, ⟨6, 17, 5, 5, 112⟩,
   ⟨6, 17, 5, 6, 56⟩, ⟨6, 17, 5, 7, 16⟩, ⟨6, 17, 5, 8, 2⟩, ⟨6, 18, 5, 0, 1⟩, ⟨6, 18, 5, 1, 8⟩,
   ⟨6, 18, 5, 2, 28⟩, ⟨6, 18, 5, 3, 56⟩, ⟨6, 18, 5, 4, 70⟩, ⟨6, 18, 5, 5, 56⟩, ⟨6, 18, 5, 6, 28⟩,
   ⟨6, 18, 5, 7, 8⟩, ⟨6, 18, 5, 8, 1⟩, ⟨6, 18, 7, 0, -1⟩, ⟨6, 18, 7, 1, -11⟩, ⟨6, 18, 7, 2, -55⟩,
   ⟨6, 18, 7, 3, -165⟩, ⟨6, 18, 7, 4, -330⟩, ⟨6, 18, 7, 5, -462⟩, ⟨6, 18, 7, 6, -462⟩,
   ⟨6, 18, 7, 7, -330⟩, ⟨6, 18, 7, 8, -165⟩, ⟨6, 18, 7, 9, -55⟩, ⟨6, 18, 7, 10, -11⟩,
   ⟨6, 18, 7, 11, -1⟩, ⟨6, 19, 7, 0, 1⟩, ⟨6, 19, 7, 1, 11⟩, ⟨6, 19, 7, 2, 55⟩, ⟨6, 19, 7, 3, 165⟩,
   ⟨6, 19, 7, 4, 330⟩, ⟨6, 19, 7, 5, 462⟩, ⟨6, 19, 7, 6, 462⟩, ⟨6, 19, 7, 7, 330⟩,
   ⟨6, 19, 7, 8, 165⟩, ⟨6, 19, 7, 9, 55⟩, ⟨6, 19, 7, 10, 11⟩, ⟨6, 19, 7, 11, 1⟩]

theorem wellFormed_termsN₃One : wellFormed termsN₃One = true := by
  decide +kernel

/-- The terms of the strict transform at `N_3` for `λ' = 2`, that is, `v = 2 + w_2`, with integer
coefficients. -/
def termsN₃Two : List Term :=
  [⟨2, 8, 1, 0, 16⟩, ⟨2, 8, 1, 1, 32⟩, ⟨2, 8, 1, 2, 24⟩, ⟨2, 8, 1, 3, 8⟩, ⟨2, 8, 1, 4, 1⟩,
   ⟨2, 11, 1, 0, 128⟩, ⟨2, 11, 1, 1, 384⟩, ⟨2, 11, 1, 2, 480⟩, ⟨2, 11, 1, 3, 320⟩,
   ⟨2, 11, 1, 4, 120⟩, ⟨2, 11, 1, 5, 24⟩, ⟨2, 11, 1, 6, 2⟩, ⟨2, 14, 1, 0, 256⟩, ⟨2, 14, 1, 1, 1024⟩,
   ⟨2, 14, 1, 2, 1792⟩, ⟨2, 14, 1, 3, 1792⟩, ⟨2, 14, 1, 4, 1120⟩, ⟨2, 14, 1, 5, 448⟩,
   ⟨2, 14, 1, 6, 112⟩, ⟨2, 14, 1, 7, 16⟩, ⟨2, 14, 1, 8, 1⟩, ⟨3, 3, 3, 0, 3⟩, ⟨3, 3, 3, 1, 4⟩,
   ⟨3, 3, 3, 2, 1⟩, ⟨3, 6, 3, 0, 32⟩, ⟨3, 6, 3, 1, 64⟩, ⟨3, 6, 3, 2, 48⟩, ⟨3, 6, 3, 3, 16⟩,
   ⟨3, 6, 3, 4, 2⟩, ⟨3, 8, 2, 0, 32⟩, ⟨3, 8, 2, 1, 64⟩, ⟨3, 8, 2, 2, 48⟩, ⟨3, 8, 2, 3, 16⟩,
   ⟨3, 8, 2, 4, 2⟩, ⟨3, 9, 2, 0, 16⟩, ⟨3, 9, 2, 1, 32⟩, ⟨3, 9, 2, 2, 24⟩, ⟨3, 9, 2, 3, 8⟩,
   ⟨3, 9, 2, 4, 1⟩, ⟨3, 11, 2, 0, 256⟩, ⟨3, 11, 2, 1, 768⟩, ⟨3, 11, 2, 2, 960⟩, ⟨3, 11, 2, 3, 640⟩,
   ⟨3, 11, 2, 4, 240⟩, ⟨3, 11, 2, 5, 48⟩, ⟨3, 11, 2, 6, 4⟩, ⟨3, 12, 2, 0, 128⟩, ⟨3, 12, 2, 1, 384⟩,
   ⟨3, 12, 2, 2, 480⟩, ⟨3, 12, 2, 3, 320⟩, ⟨3, 12, 2, 4, 120⟩, ⟨3, 12, 2, 5, 24⟩, ⟨3, 12, 2, 6, 2⟩,
   ⟨3, 14, 2, 0, 512⟩, ⟨3, 14, 2, 1, 2048⟩, ⟨3, 14, 2, 2, 3584⟩, ⟨3, 14, 2, 3, 3584⟩,
   ⟨3, 14, 2, 4, 2240⟩, ⟨3, 14, 2, 5, 896⟩, ⟨3, 14, 2, 6, 224⟩, ⟨3, 14, 2, 7, 32⟩, ⟨3, 14, 2, 8, 2⟩,
   ⟨3, 15, 2, 0, 256⟩, ⟨3, 15, 2, 1, 1024⟩, ⟨3, 15, 2, 2, 1792⟩, ⟨3, 15, 2, 3, 1792⟩,
   ⟨3, 15, 2, 4, 1120⟩, ⟨3, 15, 2, 5, 448⟩, ⟨3, 15, 2, 6, 112⟩, ⟨3, 15, 2, 7, 16⟩, ⟨3, 15, 2, 8, 1⟩,
   ⟨5, 6, 6, 0, 8⟩, ⟨5, 6, 6, 1, 12⟩, ⟨5, 6, 6, 2, 6⟩, ⟨5, 6, 6, 3, 1⟩, ⟨5, 8, 4, 0, -16⟩,
   ⟨5, 8, 4, 1, -32⟩, ⟨5, 8, 4, 2, -24⟩, ⟨5, 8, 4, 3, -8⟩, ⟨5, 8, 4, 4, -1⟩, ⟨5, 9, 6, 0, 128⟩,
   ⟨5, 9, 6, 1, 320⟩, ⟨5, 9, 6, 2, 320⟩, ⟨5, 9, 6, 3, 160⟩, ⟨5, 9, 6, 4, 40⟩, ⟨5, 9, 6, 5, 4⟩,
   ⟨5, 11, 4, 0, -112⟩, ⟨5, 11, 4, 1, -352⟩, ⟨5, 11, 4, 2, -456⟩, ⟨5, 11, 4, 3, -312⟩,
   ⟨5, 11, 4, 4, -119⟩, ⟨5, 11, 4, 5, -24⟩, ⟨5, 11, 4, 6, -2⟩, ⟨5, 12, 6, 0, 768⟩,
   ⟨5, 12, 6, 1, 2688⟩, ⟨5, 12, 6, 2, 4032⟩, ⟨5, 12, 6, 3, 3360⟩, ⟨5, 12, 6, 4, 1680⟩,
   ⟨5, 12, 6, 5, 504⟩, ⟨5, 12, 6, 6, 84⟩, ⟨5, 12, 6, 7, 6⟩, ⟨5, 14, 4, 0, -128⟩,
   ⟨5, 14, 4, 1, -640⟩, ⟨5, 14, 4, 2, -1312⟩, ⟨5, 14, 4, 3, -1472⟩, ⟨5, 14, 4, 4, -1000⟩,
   ⟨5, 14, 4, 5, -424⟩, ⟨5, 14, 4, 6, -110⟩, ⟨5, 14, 4, 7, -16⟩, ⟨5, 14, 4, 8, -1⟩,
   ⟨5, 15, 6, 0, 2048⟩, ⟨5, 15, 6, 1, 9216⟩, ⟨5, 15, 6, 2, 18432⟩, ⟨5, 15, 6, 3, 21504⟩,
   ⟨5, 15, 6, 4, 16128⟩, ⟨5, 15, 6, 5, 8064⟩, ⟨5, 15, 6, 6, 2688⟩, ⟨5, 15, 6, 7, 576⟩,
   ⟨5, 15, 6, 8, 72⟩, ⟨5, 15, 6, 9, 4⟩, ⟨5, 17, 4, 0, 256⟩, ⟨5, 17, 4, 1, 1024⟩,
   ⟨5, 17, 4, 2, 1792⟩, ⟨5, 17, 4, 3, 1792⟩, ⟨5, 17, 4, 4, 1120⟩, ⟨5, 17, 4, 5, 448⟩,
   ⟨5, 17, 4, 6, 112⟩, ⟨5, 17, 4, 7, 16⟩, ⟨5, 17, 4, 8, 1⟩, ⟨5, 18, 6, 0, 2048⟩,
   ⟨5, 18, 6, 1, 11264⟩, ⟨5, 18, 6, 2, 28160⟩, ⟨5, 18, 6, 3, 42240⟩, ⟨5, 18, 6, 4, 42240⟩,
   ⟨5, 18, 6, 5, 29568⟩, ⟨5, 18, 6, 6, 14784⟩, ⟨5, 18, 6, 7, 5280⟩, ⟨5, 18, 6, 8, 1320⟩,
   ⟨5, 18, 6, 9, 220⟩, ⟨5, 18, 6, 10, 22⟩, ⟨5, 18, 6, 11, 1⟩, ⟨6, 6, 6, 0, 9⟩, ⟨6, 6, 6, 1, 24⟩,
   ⟨6, 6, 6, 2, 22⟩, ⟨6, 6, 6, 3, 8⟩, ⟨6, 6, 6, 4, 1⟩, ⟨6, 7, 7, 0, 8⟩, ⟨6, 7, 7, 1, 12⟩,
   ⟨6, 7, 7, 2, 6⟩, ⟨6, 7, 7, 3, 1⟩, ⟨6, 8, 5, 0, 16⟩, ⟨6, 8, 5, 1, 32⟩, ⟨6, 8, 5, 2, 24⟩,
   ⟨6, 8, 5, 3, 8⟩, ⟨6, 8, 5, 4, 1⟩, ⟨6, 9, 5, 0, -16⟩, ⟨6, 9, 5, 1, -32⟩, ⟨6, 9, 5, 2, -24⟩,
   ⟨6, 9, 5, 3, -8⟩, ⟨6, 9, 5, 4, -1⟩, ⟨6, 9, 6, 0, 48⟩, ⟨6, 9, 6, 1, 160⟩, ⟨6, 9, 6, 2, 216⟩,
   ⟨6, 9, 6, 3, 152⟩, ⟨6, 9, 6, 4, 59⟩, ⟨6, 9, 6, 5, 12⟩, ⟨6, 9, 6, 6, 1⟩, ⟨6, 9, 7, 0, -32⟩,
   ⟨6, 9, 7, 1, -80⟩, ⟨6, 9, 7, 2, -80⟩, ⟨6, 9, 7, 3, -40⟩, ⟨6, 9, 7, 4, -10⟩, ⟨6, 9, 7, 5, -1⟩,
   ⟨6, 10, 7, 0, 128⟩, ⟨6, 10, 7, 1, 320⟩, ⟨6, 10, 7, 2, 320⟩, ⟨6, 10, 7, 3, 160⟩,
   ⟨6, 10, 7, 4, 40⟩, ⟨6, 10, 7, 5, 4⟩, ⟨6, 11, 5, 0, 160⟩, ⟨6, 11, 5, 1, 448⟩, ⟨6, 11, 5, 2, 528⟩,
   ⟨6, 11, 5, 3, 336⟩, ⟨6, 11, 5, 4, 122⟩, ⟨6, 11, 5, 5, 24⟩, ⟨6, 11, 5, 6, 2⟩, ⟨6, 12, 5, 0, -112⟩,
   ⟨6, 12, 5, 1, -352⟩, ⟨6, 12, 5, 2, -456⟩, ⟨6, 12, 5, 3, -312⟩, ⟨6, 12, 5, 4, -119⟩,
   ⟨6, 12, 5, 5, -24⟩, ⟨6, 12, 5, 6, -2⟩, ⟨6, 12, 6, 0, 256⟩, ⟨6, 12, 6, 1, 1024⟩,
   ⟨6, 12, 6, 2, 1792⟩, ⟨6, 12, 6, 3, 1792⟩, ⟨6, 12, 6, 4, 1120⟩, ⟨6, 12, 6, 5, 448⟩,
   ⟨6, 12, 6, 6, 112⟩, ⟨6, 12, 6, 7, 16⟩, ⟨6, 12, 6, 8, 1⟩, ⟨6, 12, 7, 0, -384⟩,
   ⟨6, 12, 7, 1, -1344⟩, ⟨6, 12, 7, 2, -2016⟩, ⟨6, 12, 7, 3, -1680⟩, ⟨6, 12, 7, 4, -840⟩,
   ⟨6, 12, 7, 5, -252⟩, ⟨6, 12, 7, 6, -42⟩, ⟨6, 12, 7, 7, -3⟩, ⟨6, 13, 7, 0, 768⟩,
   ⟨6, 13, 7, 1, 2688⟩, ⟨6, 13, 7, 2, 4032⟩, ⟨6, 13, 7, 3, 3360⟩, ⟨6, 13, 7, 4, 1680⟩,
   ⟨6, 13, 7, 5, 504⟩, ⟨6, 13, 7, 6, 84⟩, ⟨6, 13, 7, 7, 6⟩, ⟨6, 14, 5, 0, 512⟩, ⟨6, 14, 5, 1, 1792⟩,
   ⟨6, 14, 5, 2, 2752⟩, ⟨6, 14, 5, 3, 2432⟩, ⟨6, 14, 5, 4, 1360⟩, ⟨6, 14, 5, 5, 496⟩,
   ⟨6, 14, 5, 6, 116⟩, ⟨6, 14, 5, 7, 16⟩, ⟨6, 14, 5, 8, 1⟩, ⟨6, 15, 5, 0, -128⟩,
   ⟨6, 15, 5, 1, -640⟩, ⟨6, 15, 5, 2, -1312⟩, ⟨6, 15, 5, 3, -1472⟩, ⟨6, 15, 5, 4, -1000⟩,
   ⟨6, 15, 5, 5, -424⟩, ⟨6, 15, 5, 6, -110⟩, ⟨6, 15, 5, 7, -16⟩, ⟨6, 15, 5, 8, -1⟩,
   ⟨6, 15, 7, 0, -1536⟩, ⟨6, 15, 7, 1, -6912⟩, ⟨6, 15, 7, 2, -13824⟩, ⟨6, 15, 7, 3, -16128⟩,
   ⟨6, 15, 7, 4, -12096⟩, ⟨6, 15, 7, 5, -6048⟩, ⟨6, 15, 7, 6, -2016⟩, ⟨6, 15, 7, 7, -432⟩,
   ⟨6, 15, 7, 8, -54⟩, ⟨6, 15, 7, 9, -3⟩, ⟨6, 16, 7, 0, 2048⟩, ⟨6, 16, 7, 1, 9216⟩,
   ⟨6, 16, 7, 2, 18432⟩, ⟨6, 16, 7, 3, 21504⟩, ⟨6, 16, 7, 4, 16128⟩, ⟨6, 16, 7, 5, 8064⟩,
   ⟨6, 16, 7, 6, 2688⟩, ⟨6, 16, 7, 7, 576⟩, ⟨6, 16, 7, 8, 72⟩, ⟨6, 16, 7, 9, 4⟩, ⟨6, 17, 5, 0, 512⟩,
   ⟨6, 17, 5, 1, 2048⟩, ⟨6, 17, 5, 2, 3584⟩, ⟨6, 17, 5, 3, 3584⟩, ⟨6, 17, 5, 4, 2240⟩,
   ⟨6, 17, 5, 5, 896⟩, ⟨6, 17, 5, 6, 224⟩, ⟨6, 17, 5, 7, 32⟩, ⟨6, 17, 5, 8, 2⟩, ⟨6, 18, 5, 0, 256⟩,
   ⟨6, 18, 5, 1, 1024⟩, ⟨6, 18, 5, 2, 1792⟩, ⟨6, 18, 5, 3, 1792⟩, ⟨6, 18, 5, 4, 1120⟩,
   ⟨6, 18, 5, 5, 448⟩, ⟨6, 18, 5, 6, 112⟩, ⟨6, 18, 5, 7, 16⟩, ⟨6, 18, 5, 8, 1⟩,
   ⟨6, 18, 7, 0, -2048⟩, ⟨6, 18, 7, 1, -11264⟩, ⟨6, 18, 7, 2, -28160⟩, ⟨6, 18, 7, 3, -42240⟩,
   ⟨6, 18, 7, 4, -42240⟩, ⟨6, 18, 7, 5, -29568⟩, ⟨6, 18, 7, 6, -14784⟩, ⟨6, 18, 7, 7, -5280⟩,
   ⟨6, 18, 7, 8, -1320⟩, ⟨6, 18, 7, 9, -220⟩, ⟨6, 18, 7, 10, -22⟩, ⟨6, 18, 7, 11, -1⟩,
   ⟨6, 19, 7, 0, 2048⟩, ⟨6, 19, 7, 1, 11264⟩, ⟨6, 19, 7, 2, 28160⟩, ⟨6, 19, 7, 3, 42240⟩,
   ⟨6, 19, 7, 4, 42240⟩, ⟨6, 19, 7, 5, 29568⟩, ⟨6, 19, 7, 6, 14784⟩, ⟨6, 19, 7, 7, 5280⟩,
   ⟨6, 19, 7, 8, 1320⟩, ⟨6, 19, 7, 9, 220⟩, ⟨6, 19, 7, 10, 22⟩, ⟨6, 19, 7, 11, 1⟩]

theorem wellFormed_termsN₃Two : wellFormed termsN₃Two = true := by
  decide +kernel

variable {R : Type*} [CommRing R]

/-- The expansion of the germ `W` at `ξ_0`, with `5` terms. -/
theorem germW_eq_termsξ₀ (x₀ x₁ x₂ z : R) :
    germW x₀ x₁ x₂ z = evalTerms termsξ₀ x₀ x₁ x₂ z := by
  simp only [germW, germF, evalTerms, sumTerms, Term.eval, termsξ₀]
  push_cast
  ring

/-- The expansion of the strict transform `germNz` at `u = 1 + y_2`, before the translation, with
`20` terms. -/
theorem germNz_eq_termsNz (y₀ y₁ y₂ z : R) :
    germNz y₀ y₁ (1 + y₂) z = evalTerms termsNz y₀ y₁ y₂ z := by
  simp only [germNz, sextic, evalTerms, sumTerms, Term.eval, termsNz]
  push_cast
  ring

/-- The expansion of the strict transform at `N`, with `26` terms. -/
theorem germN_eq_termsN (y₀ y₁ y₂ Z : R) :
    germN y₀ y₁ y₂ Z = evalTerms termsN y₀ y₁ y₂ Z := by
  simp only [germN, sextic, evalTerms, sumTerms, Term.eval, termsN]
  push_cast
  ring

/-- The expansion of the strict transform at `N_0`, with `26` terms. -/
theorem germN₀_eq_termsN₀ (y₀ y₁ y₂ z : R) :
    germN₀ y₀ y₁ y₂ z = evalTerms termsN₀ y₀ y₁ y₂ z := by
  simp only [germN₀, sextic, evalTerms, sumTerms, Term.eval, termsN₀]
  push_cast
  ring

/-- The expansion of the strict transform at `N_1`, with `26` terms. -/
theorem germN₁_eq_termsN₁ (y₀ y₁ y₂ z : R) :
    germN₁ y₀ y₁ y₂ z = evalTerms termsN₁ y₀ y₁ y₂ z := by
  simp only [germN₁, sextic, evalTerms, sumTerms, Term.eval, termsN₁]
  push_cast
  ring

/-- The expansion of the strict transform at `N_2`, with `26` terms. -/
theorem germN₂_eq_termsN₂ (y₀ y₁ y₂ z : R) :
    germN₂ y₀ y₁ y₂ z = evalTerms termsN₂ y₀ y₁ y₂ z := by
  simp only [germN₂, sextic, evalTerms, sumTerms, Term.eval, termsN₂]
  push_cast
  ring

set_option maxRecDepth 20000 in
/-- The expansion of the strict transform `germN₃z` at `v = 1 + w_2`, before the translation, with
`189` terms. -/
theorem germN₃z_eq_termsN₃zOne (y₀ w₁ w₂ z : R) :
    germN₃z y₀ w₁ (1 + w₂) z = evalTerms termsN₃zOne y₀ w₁ w₂ z := by
  simp only [germN₃z, sextic, evalTerms, sumTerms, Term.eval, termsN₃zOne]
  push_cast
  ring

set_option maxRecDepth 20000 in
/-- The expansion of the strict transform `germN₃z` at `v = 2 + w_2`, before the translation, with
`189` terms. -/
theorem germN₃z_eq_termsN₃zTwo (y₀ w₁ w₂ z : R) :
    germN₃z y₀ w₁ (2 + w₂) z = evalTerms termsN₃zTwo y₀ w₁ w₂ z := by
  simp only [germN₃z, sextic, evalTerms, sumTerms, Term.eval, termsN₃zTwo]
  push_cast
  ring

set_option maxRecDepth 20000 in
/-- The expansion of the strict transform at `N_3` for `λ' = 1`, that is, `v = 1 + w_2`, with `294`
terms. -/
theorem germN₃_eq_termsN₃One (y₀ w₁ w₂ Z : R) :
    germN₃ y₀ w₁ (1 + w₂) Z = evalTerms termsN₃One y₀ w₁ w₂ Z := by
  simp only [germN₃, germR₆, sextic, evalTerms, sumTerms, Term.eval, termsN₃One]
  push_cast
  ring

set_option maxRecDepth 20000 in
/-- The expansion of the strict transform at `N_3` for `λ' = 2`, that is, `v = 2 + w_2`, with `298`
terms. -/
theorem germN₃_eq_termsN₃Two (y₀ w₁ w₂ Z : R) :
    germN₃ y₀ w₁ (2 + w₂) Z = evalTerms termsN₃Two y₀ w₁ w₂ Z := by
  simp only [germN₃, germR₆, sextic, evalTerms, sumTerms, Term.eval, termsN₃Two]
  push_cast
  ring

end Lists

/-! ### The supports of the strict transforms -/

section Points

/-- The germ `W` at `ξ_0` over `ZMod 3`. -/
noncomputable def polyW : Poly := germW (X 0) (X 1) (X 2) (X 3)

/-- The strict transform over `ξ_0` at `N`, before the translation, over `ZMod 3`. -/
noncomputable def polyNz : Poly := germNz (X 0) (X 1) (1 + X 2) (X 3)

/-- The strict transform at `N` over `ZMod 3`. -/
noncomputable def polyN : Poly := germN (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_0` over `ZMod 3`. -/
noncomputable def polyN₀ : Poly := germN₀ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_1` over `ZMod 3`. -/
noncomputable def polyN₁ : Poly := germN₁ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_2` over `ZMod 3`. -/
noncomputable def polyN₂ : Poly := germN₂ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform over `N_2` at the point `v = λ'`, before the translation, over
`ZMod 3`. -/
noncomputable def polyN₃z (l : ZMod 3) : Poly := germN₃z (X 0) (X 1) (C l + X 2) (X 3)

/-- The strict transform at the point `N_3` with `v = λ'`, over `ZMod 3`. -/
noncomputable def polyN₃ (l : ZMod 3) : Poly := germN₃ (X 0) (X 1) (C l + X 2) (X 3)

theorem ptsOf_polyW : ptsOf polyW = suppOf termsξ₀ := by
  rw [polyW, germW_eq_termsξ₀]
  exact ptsOf_toPoly wellFormed_termsξ₀

theorem ptsOf_polyNz : ptsOf polyNz = suppOf termsNz := by
  rw [polyNz, germNz_eq_termsNz]
  exact ptsOf_toPoly wellFormed_termsNz

theorem ptsOf_polyN : ptsOf polyN = suppOf termsN := by
  rw [polyN, germN_eq_termsN]
  exact ptsOf_toPoly wellFormed_termsN

theorem ptsOf_polyN₀ : ptsOf polyN₀ = suppOf termsN₀ := by
  rw [polyN₀, germN₀_eq_termsN₀]
  exact ptsOf_toPoly wellFormed_termsN₀

theorem ptsOf_polyN₁ : ptsOf polyN₁ = suppOf termsN₁ := by
  rw [polyN₁, germN₁_eq_termsN₁]
  exact ptsOf_toPoly wellFormed_termsN₁

theorem ptsOf_polyN₂ : ptsOf polyN₂ = suppOf termsN₂ := by
  rw [polyN₂, germN₂_eq_termsN₂]
  exact ptsOf_toPoly wellFormed_termsN₂

theorem ptsOf_polyN₃z_one : ptsOf (polyN₃z 1) = suppOf termsN₃zOne := by
  rw [polyN₃z, map_one, germN₃z_eq_termsN₃zOne]
  exact ptsOf_toPoly wellFormed_termsN₃zOne

theorem ptsOf_polyN₃z_two : ptsOf (polyN₃z 2) = suppOf termsN₃zTwo := by
  rw [polyN₃z, map_ofNat C 2, germN₃z_eq_termsN₃zTwo]
  exact ptsOf_toPoly wellFormed_termsN₃zTwo

theorem ptsOf_polyN₃_one : ptsOf (polyN₃ 1) = suppOf termsN₃One := by
  rw [polyN₃, map_one, germN₃_eq_termsN₃One]
  exact ptsOf_toPoly wellFormed_termsN₃One

theorem ptsOf_polyN₃_two : ptsOf (polyN₃ 2) = suppOf termsN₃Two := by
  rw [polyN₃, map_ofNat C 2, germN₃_eq_termsN₃Two]
  exact ptsOf_toPoly wellFormed_termsN₃Two

end Points

/-! ### The solvable vertices -/

section Vertices

variable {R : Type*} [CommRing R] [CharP R 3]

/-- The slope of `z_1` over `ξ_0` for `(1, 1, 1)`, before the translation, is `2`. -/
theorem phi_Nz : phi (ptsOf polyNz) 1 = 2 := by
  rw [ptsOf_polyNz, ← toW_one]
  exact phi_suppOf wellFormed_termsNz (p := 2) (q := 1) (by decide +kernel) (by norm_num)

/-- The first solvable vertex of Theorem 3.44.6 of the handbook. The part of level `2` of `z_1`
for `(1, 1, 1)` is `z_1^6 + 2 y_0^3 y_1^3 z_1^3 + y_0^6 y_1^6 = (z_1 + y_0 y_1)^6` in
characteristic `3`. -/
theorem vertex_Nz (y₀ y₁ y₂ z : R) :
    evalTerms (level termsNz 2 1) y₀ y₁ y₂ z = (z + y₀ * y₁) ^ 6 := by
  rw [show level termsNz 2 1 =
      [⟨3, 3, 3, 0, 2⟩, ⟨6, 6, 6, 0, 1⟩] by decide +kernel]
  simp only [evalTerms, sumTerms, Term.eval]
  push_cast
  linear_combination (-2 * y₀ ^ 5 * y₁ ^ 5 * z - 5 * y₀ ^ 4 * y₁ ^ 4 * z ^ 2 -
    6 * y₀ ^ 3 * y₁ ^ 3 * z ^ 3 - 5 * y₀ ^ 2 * y₁ ^ 2 * z ^ 4 - 2 * y₀ * y₁ * z ^ 5) *
    (OneRise.three_eq_zero (R := R))

/-- The slope of `z'` over `N_2` at `v = 1` for `(1, 1, 1)`, before the translation, is `2`. -/
theorem phi_N₃z_one : phi (ptsOf (polyN₃z 1)) 1 = 2 := by
  rw [ptsOf_polyN₃z_one, ← toW_one]
  exact phi_suppOf wellFormed_termsN₃zOne (p := 2) (q := 1) (by decide +kernel) (by norm_num)

/-- The slope of `z'` over `N_2` at `v = 2` for `(1, 1, 1)`, before the translation, is `2`. -/
theorem phi_N₃z_two : phi (ptsOf (polyN₃z 2)) 1 = 2 := by
  rw [ptsOf_polyN₃z_two, ← toW_one]
  exact phi_suppOf wellFormed_termsN₃zTwo (p := 2) (q := 1) (by decide +kernel) (by norm_num)

/-- The second solvable vertex of Theorem 3.44.6 of the handbook, at `λ' = 1`. The part of level
`2` of `z'` for `(1, 1, 1)` is `z'^6 + y_0^3 w_1^3 z'^3 + y_0^6 w_1^6 = (z' + 2 y_0 w_1)^6` in
characteristic `3`. -/
theorem vertex_N₃z_one (y₀ w₁ w₂ z : R) :
    evalTerms (level termsN₃zOne 2 1) y₀ w₁ w₂ z = (z + 2 * y₀ * w₁) ^ 6 := by
  rw [show level termsN₃zOne 2 1 =
      [⟨3, 3, 3, 0, 1⟩, ⟨6, 6, 6, 0, 1⟩] by decide +kernel]
  simp only [evalTerms, sumTerms, Term.eval]
  push_cast
  linear_combination (-21 * y₀ ^ 6 * w₁ ^ 6 - 64 * y₀ ^ 5 * w₁ ^ 5 * z -
    80 * y₀ ^ 4 * w₁ ^ 4 * z ^ 2 - 53 * y₀ ^ 3 * w₁ ^ 3 * z ^ 3 - 20 * y₀ ^ 2 * w₁ ^ 2 * z ^ 4 -
    4 * y₀ * w₁ * z ^ 5) * (OneRise.three_eq_zero (R := R))

/-- The second solvable vertex of Theorem 3.44.6 of the handbook, at `λ' = 2`. Over `ℤ` the part
of level `2` is `z'^6 + 4 y_0^3 w_1^3 z'^3 + 16 y_0^6 w_1^6`, which is `(z' + 2 y_0 w_1)^6` in
characteristic `3`. -/
theorem vertex_N₃z_two (y₀ w₁ w₂ z : R) :
    evalTerms (level termsN₃zTwo 2 1) y₀ w₁ w₂ z = (z + 2 * y₀ * w₁) ^ 6 := by
  rw [show level termsN₃zTwo 2 1 =
      [⟨3, 3, 3, 0, 4⟩, ⟨6, 6, 6, 0, 16⟩] by decide +kernel]
  simp only [evalTerms, sumTerms, Term.eval]
  push_cast
  linear_combination (-16 * y₀ ^ 6 * w₁ ^ 6 - 64 * y₀ ^ 5 * w₁ ^ 5 * z -
    80 * y₀ ^ 4 * w₁ ^ 4 * z ^ 2 - 52 * y₀ ^ 3 * w₁ ^ 3 * z ^ 3 - 20 * y₀ ^ 2 * w₁ ^ 2 * z ^ 4 -
    4 * y₀ * w₁ * z ^ 5) * (OneRise.three_eq_zero (R := R))

end Vertices

/-! ### The slope data in the coordinates of the proof -/

section Data

/-- The slopes at `ξ_0` in the coordinate `z`: `δ = 2` and `μ = (1/5, 1/2, 1/2)`. -/
theorem zData_ξ₀ : zData (ptsOf polyW) {0, 2} = ⟨2, ![1 / 5, 1 / 2, 1 / 2], {0, 2}⟩ := by
  rw [ptsOf_polyW]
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

/-- The slopes at `N_3` for `λ' = 1` in the coordinate `Z`: `δ = 13/6` and `μ = (1, 1/2, 0)`. -/
theorem zData_N₃_one : zData (ptsOf (polyN₃ 1)) {0} = ⟨13 / 6, ![1, 1 / 2, 0], {0}⟩ := by
  rw [ptsOf_polyN₃_one]
  exact zData_suppOf wellFormed_termsN₃One _ (p := 13) (q := 6) (by decide +kernel)
    (by norm_num)
    (p₀ := 1) (q₀ := 1) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

/-- The slopes at `N_3` for `λ' = 2` in the coordinate `Z`: `δ = 13/6` and `μ = (1, 1/2, 0)`. -/
theorem zData_N₃_two : zData (ptsOf (polyN₃ 2)) {0} = ⟨13 / 6, ![1, 1 / 2, 0], {0}⟩ := by
  rw [ptsOf_polyN₃_two]
  exact zData_suppOf wellFormed_termsN₃Two _ (p := 13) (q := 6) (by decide +kernel)
    (by norm_num)
    (p₀ := 1) (q₀ := 1) (by decide +kernel) (by norm_num)
    (p₁ := 1) (q₁ := 2) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

theorem zData_N₃ {l : ZMod 3} (hl : l ≠ 0) :
    zData (ptsOf (polyN₃ l)) {0} = ⟨13 / 6, ![1, 1 / 2, 0], {0}⟩ := by
  obtain rfl | rfl : l = 1 ∨ l = 2 := by revert l; decide
  · exact zData_N₃_one
  · exact zData_N₃_two

/-- The data at `N_0` are the divisorial step at the index `0` of the data at `N`, as
Lemma 3.42.3 of the handbook gives. -/
theorem zData_N₀_eq_divStep :
    zData (ptsOf polyN₀) {0} = (zData (ptsOf polyN) {0}).divStep 0 := by
  rw [zData_N₀, zData_N]
  simp only [Data.divStep, Data.mk.injEq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
    and_true]
  refine ⟨by norm_num, funext fun l => ?_⟩
  fin_cases l <;> simp [Function.update]

theorem ω_ξ₀ : (zData (ptsOf polyW) {0, 2}).ω = 13 / 10 := by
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

theorem ω_N₃ {l : ZMod 3} (hl : l ≠ 0) : (zData (ptsOf (polyN₃ l)) {0}).ω = 7 / 6 := by
  rw [zData_N₃ hl]
  simp [Data.ω]
  norm_num

/-- The slope data of the branch `ξ_0, N, N_0, N_1, N_2, N_3` of Theorem 3.44.6 of the handbook,
each in the coordinate of the proof, with `λ' = 1` at `N_3`. The value after `N_3` is not used. -/
noncomputable def branchData : ℕ → Data (Fin 3)
  | 0 => zData (ptsOf polyW) {0, 2}
  | 1 => zData (ptsOf polyN) {0}
  | 2 => zData (ptsOf polyN₀) {0}
  | 3 => zData (ptsOf polyN₁) {0}
  | 4 => zData (ptsOf polyN₂) {0, 2}
  | _ => zData (ptsOf (polyN₃ 1)) {0}

/-- The rise `ω(ξ_0) = 13/10 < 4/3 = ω(N)` in the coordinates of the proof. -/
theorem rise_ξ₀_N : (zData (ptsOf polyW) {0, 2}).ω < (zData (ptsOf polyN) {0}).ω := by
  rw [ω_ξ₀, ω_N]
  norm_num

/-- The rise `ω(N_2) = 16/15 < 7/6 = ω(N_3)` in the coordinates of the proof, for `λ' = 1, 2`. -/
theorem rise_N₂_N₃ {l : ZMod 3} (hl : l ≠ 0) :
    (zData (ptsOf polyN₂) {0, 2}).ω < (zData (ptsOf (polyN₃ l)) {0}).ω := by
  rw [ω_N₂, ω_N₃ hl]
  norm_num

/-- The values of `ω` on the branch, in the coordinates of the proof: `13/10, 4/3, 4/3, 19/15,
16/15, 7/6`. The steps `ξ_0 → N` and `N_2 → N_3` are rises, and the other three steps are not. -/
theorem branchData_two_rises :
    IsRise branchData 0 ∧ ¬ IsRise branchData 1 ∧ ¬ IsRise branchData 2 ∧
      ¬ IsRise branchData 3 ∧ IsRise branchData 4 := by
  have h3 : (zData (ptsOf (polyN₃ 1)) {0}).ω = 7 / 6 := ω_N₃ one_ne_zero
  simp only [IsRise, branchData, ω_ξ₀, ω_N, ω_N₀, ω_N₁, ω_N₂, h3]
  norm_num

/-- The first rise of Theorem 3.44.6 of the handbook, for the slope data `dataOf` of the
handbook, under the hypothesis that the coordinates of the proof are prepared. Let `supp` and
`supp'` be the supports in the coordinates at `ξ_0` and at `N`. If `z` and `z'` are prepared for
`(1, 1, 1)` and the `e_l`, and their supports are those of `W` and of the strict transform at
`N`, then `ω(ξ_0) < ω(N)`. The preparedness is Corollary 3.44.2 (1) of the handbook. It is not
proved here. -/
theorem rise_ξ₀_of_isPrepared {Γ Γ' : Type*} {supp : Γ → Finset (Pt (Fin 3))}
    {supp' : Γ' → Finset (Pt (Fin 3))} {z : Γ} {z' : Γ'} (h : IsPrepared supp dataWeights z)
    (h' : IsPrepared supp' dataWeights z') (hz : supp z = ptsOf polyW)
    (hz' : supp' z' = ptsOf polyN) : (dataOf supp {0, 2}).ω < (dataOf supp' {0}).ω := by
  rw [dataOf_eq_zData h, dataOf_eq_zData h', hz, hz']
  exact rise_ξ₀_N

/-- The second rise of Theorem 3.44.6 of the handbook, for the slope data `dataOf` of the
handbook, under the hypothesis that the coordinates of the proof at `N_2` and at `N_3` are
prepared, for `λ' = 1, 2`. The preparedness is not proved here. -/
theorem rise_N₂_of_isPrepared {Γ Γ' : Type*} {supp : Γ → Finset (Pt (Fin 3))}
    {supp' : Γ' → Finset (Pt (Fin 3))} {z : Γ} {z' : Γ'} {l : ZMod 3} (hl : l ≠ 0)
    (h : IsPrepared supp dataWeights z) (h' : IsPrepared supp' dataWeights z')
    (hz : supp z = ptsOf polyN₂) (hz' : supp' z' = ptsOf (polyN₃ l)) :
    (dataOf supp {0, 2}).ω < (dataOf supp' {0}).ω := by
  rw [dataOf_eq_zData h, dataOf_eq_zData h', hz, hz']
  exact rise_N₂_N₃ hl

end Data

end Singularity.TwoRises
