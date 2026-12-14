/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G5DegreeP.Statements
import Singularity.General.G5DegreeP.TraceLemma
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum.Prime

/-!
# A type (4) point that is not flag adapted

This file formalizes the degree 2 obstruction to a flag at a type (4) point (note 51, Lemma 3.1; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Lemma 5.9.17 (the degree 2 obstruction)) and the point `D₇` of note 51, Example 3.4 (the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Example 5.9.18 (the point D₇)).

The setting is the formal setting of `TraceLemma.lean`. The ring `k[[z₁, z₂, z₃, z₄]]` is `MvPowerSeries (Fin 4) k`, the parameter `z_i` of the note is `X (i - 1)`, and the field `D` is given by its values `F i = D(z_{i+1})`. Here `fieldDerivation F = ∑ i, F i ∂_i` is the field as a derivation.

`IsFlagAdapted F a` of `TraceLemma.lean` asks for the flag in the coordinates `X`. A flag of note 37, Definition 2.1, can use any regular system of parameters. `IsFlagIn F z a` is this condition in the parameters `z`, and `isFlagIn_X_iff` shows that it is `IsFlagAdapted F a` for `z = X`. A formal regular system of parameters `z` is a family of 4 power series with constant coefficient `0` and an invertible matrix of linear coefficients. An algebraic flag gives a formal flag, so "no formal flag" includes "no algebraic flag".

A type (4) point in companion parameters has `D = z₂ ∂₁ + z₃ ∂₂ + z₄ ∂₃ + φ ∂₄` with `φ ∈ 𝔪²` (note 51, Section 3.1). The quotient `Q = Sym² V / (z₄ V + L̄ Sym² V)` of Lemma 3.1 has the basis `[z₁²], [z₁ z₃]`, and the class of the quadratic part `∑ c_ij z_i z_j` of `φ` is `c₁₁ [z₁²] + (c₁₃ - c₂₂) [z₁ z₃]`. `degTwoObstruction φ` is the pair of coordinates `(c₁₁, c₁₃ - c₂₂)` of this class. Lemma 3.1 says that the class is `0` at a flag adapted point. Here the proof needs less than a flag: a smooth formal hypersurface `V(y)` through the point with `D(y) ∈ (y)` is enough (`degTwoObstruction_eq_zero_of_invariant`). The last parameter of a flag gives such a `y`.

* Target: G5.2 (sub-target of G5).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 5.9, the class B points (Lemma 5.9.17, Example 5.9.18).
* Status: proved. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 51, Section 3.1, Lemma 3.1 and Example 3.4; referee report 51a; tracking issue #1236.

## Main definitions

* `fieldDerivation F`: the derivation `∑ i, F i ∂_i` of `k[[z]]`.
* `IsFlagIn F z a`: the field is flag adapted of type (4) in the parameters `z`, with the coefficients `a`.
* `degTwoObstruction φ`: the coordinates `(c₁₁, c₁₃ - c₂₂)` of the degree 2 obstruction.
* `phiSeven`, `fieldSeven`, `derivSeven`: the point `D₇ = z₂ ∂₁ + z₃ ∂₂ + z₄ ∂₃ + (z₁ z₃ + 4 z₂² + 2 z₁³) ∂₄`.

## Main results

* `isFlagIn_X_iff`: `IsFlagIn F X a` is `IsFlagAdapted F a`.
* `degTwoObstruction_eq_zero_of_invariant`: Lemma 3.1 in a stronger form. If `D = z₂ ∂₁ + z₃ ∂₂ + z₄ ∂₃ + φ ∂₄` with `φ ∈ 𝔪²` has a smooth invariant formal hypersurface `V(y)` through the point, then the obstruction of `φ` is `0`.
* `degTwoObstruction_eq_zero_of_isFlagIn`: Lemma 3.1. A flag in any regular system of parameters makes the obstruction `0`.
* `degTwoObstruction_phiSeven`: the obstruction of `D₇` is `-3 [z₁ z₃]`.
* `not_isFlagIn_fieldSeven`, `not_isFlagAdapted_fieldSeven`, `not_invariant_fieldSeven`: if `3 ≠ 0` in `k` (for example in characteristic 7), `D₇` has no flag in any regular system of parameters, formal or algebraic, and no smooth invariant formal hypersurface through the point.
* `iterate_derivSeven_eq_zero`, `isPClosedDerivation_derivSeven`: in characteristic 7, `D₇ ^ 7 = 0` on `k[[z]]`, so `D₇` is `7`-closed.

## Open parts

* Saturation of `D₇` and `Sing(D₇) = {0}` (note 51, Example 3.4) are not formalized.
* The two blowups of note 51, Proposition 3.5, and the point `Q` are not formalized.
* That the obstruction is the class in `Q`: this file uses its coordinates in the basis `[z₁²], [z₁ z₃]` and does not define `Q`.

## References

* Note 51, Sections 3.1 and 3.3, Lemma 3.1 and Example 3.4; referee report 51a; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 5.9 (the class B points).
-/

namespace Singularity.General.G5DegreeP

open MvPowerSeries Finsupp

variable {k : Type*} [Field k]

/-! ### The field as a derivation -/

/-- The derivation `∑ i, F i ∂_i` of `k[[z₁, ..., z₄]]`, with `D(z_{i+1}) = F i`. -/
noncomputable def fieldDerivation (F : Fin 4 → MvPowerSeries (Fin 4) k) :
    Derivation k (MvPowerSeries (Fin 4) k) (MvPowerSeries (Fin 4) k) :=
  ∑ i, F i • pderiv i

theorem fieldDerivation_apply (F : Fin 4 → MvPowerSeries (Fin 4) k)
    (g : MvPowerSeries (Fin 4) k) :
    fieldDerivation F g = ∑ i, F i * pderiv i g := by
  simp only [fieldDerivation, Fin.sum_univ_four, Derivation.coe_add, Pi.add_apply,
    Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]

theorem fieldDerivation_X (F : Fin 4 → MvPowerSeries (Fin 4) k) (i : Fin 4) :
    fieldDerivation F (X i) = F i := by
  rw [fieldDerivation_apply, Fin.sum_univ_four]
  fin_cases i <;> simp [pderiv_X_self, pderiv_X_of_ne]

/-! ### Flags in any regular system of parameters -/

/-- The matrix of the linear coefficients of `z`: the entry `(i, j)` is the coefficient of `z_{j+1}` in `z i`. -/
noncomputable def linearCoeffMatrix (z : Fin 4 → MvPowerSeries (Fin 4) k) :
    Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j => coeff (single j 1) (z i)

/-- The field `D` with `D(z_{i+1}) = F i` is flag adapted of type (4) in the parameters `z`, with the coefficients `a` (note 37, Definition 2.1; note 48, Section 1.3). The family `z` is a formal regular system of parameters: `z i (0) = 0`, and the matrix of linear coefficients is invertible. Then `D(z_i) = ∑_{j ≥ i} a_ij z_j`, `a_(i,i+1)(0) ≠ 0` and `a_ii(0) = 0`. For `z = X` this is `IsFlagAdapted F a` (`isFlagIn_X_iff`). -/
structure IsFlagIn (F : Fin 4 → MvPowerSeries (Fin 4) k) (z : Fin 4 → MvPowerSeries (Fin 4) k)
    (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) : Prop where
  constantCoeff_eq : ∀ i, constantCoeff (z i) = 0
  det_ne_zero : (linearCoeffMatrix z).det ≠ 0
  eq_zero : fieldDerivation F (z 0) = a 0 0 * z 0 + a 0 1 * z 1 + a 0 2 * z 2 + a 0 3 * z 3
  eq_one : fieldDerivation F (z 1) = a 1 1 * z 1 + a 1 2 * z 2 + a 1 3 * z 3
  eq_two : fieldDerivation F (z 2) = a 2 2 * z 2 + a 2 3 * z 3
  eq_three : fieldDerivation F (z 3) = a 3 3 * z 3
  unit_zero_one : constantCoeff (a 0 1) ≠ 0
  unit_one_two : constantCoeff (a 1 2) ≠ 0
  unit_two_three : constantCoeff (a 2 3) ≠ 0
  nilpotent : ∀ i, constantCoeff (a i i) = 0

theorem linearCoeffMatrix_X : linearCoeffMatrix (X : Fin 4 → MvPowerSeries (Fin 4) k) = 1 := by
  ext i j
  rw [linearCoeffMatrix, Matrix.of_apply, coeff_X, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h, Finsupp.single_left_inj]

/-- In the coordinates `X`, `IsFlagIn` is `IsFlagAdapted` of `TraceLemma.lean`. -/
theorem isFlagIn_X_iff {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} : IsFlagIn F X a ↔ IsFlagAdapted F a := by
  constructor
  · intro h
    exact ⟨by simpa only [fieldDerivation_X] using h.eq_zero,
      by simpa only [fieldDerivation_X] using h.eq_one,
      by simpa only [fieldDerivation_X] using h.eq_two,
      by simpa only [fieldDerivation_X] using h.eq_three, h.unit_zero_one, h.unit_one_two,
      h.unit_two_three, h.nilpotent⟩
  · intro h
    exact ⟨fun i => constantCoeff_X i, by simp [linearCoeffMatrix_X],
      by simpa only [fieldDerivation_X] using h.eq_zero,
      by simpa only [fieldDerivation_X] using h.eq_one,
      by simpa only [fieldDerivation_X] using h.eq_two,
      by simpa only [fieldDerivation_X] using h.eq_three, h.unit_zero_one, h.unit_one_two,
      h.unit_two_three, h.nilpotent⟩

/-! ### Coefficients -/

private theorem coeff_X_mul_add (i : Fin 4) (e : Fin 4 →₀ ℕ) (g : MvPowerSeries (Fin 4) k) :
    coeff (single i 1 + e) (X i * g) = coeff e g := by
  rw [X_def, coeff_add_monomial_mul, one_mul]

private theorem coeff_X_mul_of_eq_zero {i : Fin 4} {e : Fin 4 →₀ ℕ} (he : e i = 0)
    (g : MvPowerSeries (Fin 4) k) : coeff e (X i * g) = 0 :=
  X_dvd_iff.mp (dvd_mul_right _ _) e he

/-- If `ord f ≥ 2` and `e` has degree `2`, then `[e] (f g) = [e] f · g(0)`. -/
private theorem coeff_mul_of_degree_eq_two {f : MvPowerSeries (Fin 4) k} (hf : 2 ≤ f.order)
    {e : Fin 4 →₀ ℕ} (he : e.degree = 2) (g : MvPowerSeries (Fin 4) k) :
    coeff e (f * g) = coeff e f * constantCoeff g := by
  have hg : g = C (constantCoeff g) + (g - C (constantCoeff g)) := by ring
  have h1 : 1 ≤ (g - C (constantCoeff g)).order := by
    rw [one_le_order_iff_constCoeff_eq_zero, map_sub, constantCoeff_C, sub_self]
  have h3 : ((3 : ℕ) : ℕ∞) ≤ (f * (g - C (constantCoeff g))).order :=
    le_trans (by norm_num) (le_trans (add_le_add hf h1) le_order_mul)
  conv_lhs => rw [hg, mul_add, map_add, coeff_mul_C]
  rw [coeff_of_lt_order (lt_of_lt_of_le (by rw [he]; norm_num) h3), add_zero]

/-- If `ord f ≥ 2` and `e` has degree `1`, then `[e] (f g) = 0`. -/
private theorem coeff_mul_of_degree_eq_one {f : MvPowerSeries (Fin 4) k} (hf : 2 ≤ f.order)
    {e : Fin 4 →₀ ℕ} (he : e.degree = 1) (g : MvPowerSeries (Fin 4) k) :
    coeff e (f * g) = 0 := by
  refine coeff_of_lt_order (lt_of_lt_of_le ?_ (le_trans (le_trans hf le_self_add) le_order_mul))
  rw [he]
  norm_num

/-- A monomial of degree less than `2` is `0` or some `z_i`. -/
private theorem eq_zero_or_eq_single_of_degree_lt_two {d : Fin 4 →₀ ℕ} (hd : d.degree < 2) :
    d = 0 ∨ ∃ i, d = single i 1 := by
  rw [degree_eq_sum, Fin.sum_univ_four] at hd
  by_cases hz : d = 0
  · exact Or.inl hz
  right
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz (Finsupp.ext hc)
  refine ⟨i, ?_⟩
  ext j
  fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega

/-! ### The degree 2 obstruction -/

/-- **The degree 2 obstruction** (note 51, Lemma 3.1; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Lemma 5.9.17 (the degree 2 obstruction)). For `D = z₂ ∂₁ + z₃ ∂₂ + z₄ ∂₃ + φ ∂₄` with `φ ∈ 𝔪²` and quadratic part `∑ c_ij z_i z_j` of `φ`, the class of the quadratic part in `Q = Sym² V / (z₄ V + L̄ Sym² V)` is `c₁₁ [z₁²] + (c₁₃ - c₂₂) [z₁ z₃]`. This is the pair of its coordinates `(c₁₁, c₁₃ - c₂₂)` in the basis `[z₁²], [z₁ z₃]`. -/
noncomputable def degTwoObstruction (φ : MvPowerSeries (Fin 4) k) : k × k :=
  (coeff (single 0 2) φ, coeff (single 0 1 + single 2 1) φ - coeff (single 1 2) φ)

/-- **Lemma 3.1 of note 51, in a stronger form.** Let `D = z₂ ∂₁ + z₃ ∂₂ + z₄ ∂₃ + φ ∂₄` with `φ ∈ 𝔪²` (`ord φ ≥ 2`). If `y ∈ 𝔪` has a non zero linear part and `D(y) = a y`, that is if `V(y)` is a smooth invariant formal hypersurface through the point, then the degree 2 obstruction of `φ` is `0`. -/
theorem degTwoObstruction_eq_zero_of_invariant {φ y a : MvPowerSeries (Fin 4) k}
    (hφ : 2 ≤ φ.order) (hy0 : constantCoeff y = 0) (hlin : ∃ j, coeff (single j 1) y ≠ 0)
    (hy : fieldDerivation ![X 1, X 2, X 3, φ] y = a * y) : degTwoObstruction φ = 0 := by
  have hD : fieldDerivation ![X 1, X 2, X 3, φ] y =
      X 1 * pderiv 0 y + X 2 * pderiv 1 y + X 3 * pderiv 2 y + φ * pderiv 3 y := by
    rw [fieldDerivation_apply, Fin.sum_univ_four]
    rfl
  rw [hD] at hy
  set a₀ := constantCoeff a with ha₀
  set ℓ : Fin 4 → k := fun j => coeff (single j 1) y with hℓ
  -- the linear coefficients of `a y`
  have hay1 : ∀ j, coeff (single j 1) (a * y) = a₀ * ℓ j := by
    intro j
    have h2 : (2 : ℕ∞) ≤ ((a - C a₀) * y).order := by
      refine le_trans ?_ le_order_mul
      have h1 : 1 ≤ (a - C a₀).order := by
        rw [one_le_order_iff_constCoeff_eq_zero, map_sub, constantCoeff_C, sub_self]
      have h1' : 1 ≤ y.order := by rw [one_le_order_iff_constCoeff_eq_zero]; exact hy0
      exact le_trans (by norm_num) (add_le_add h1 h1')
    have : a * y = C a₀ * y + (a - C a₀) * y := by ring
    rw [this, map_add, coeff_C_mul, coeff_of_lt_order (lt_of_lt_of_le (by simp) h2), add_zero]
  -- the linear coefficients of `D y`
  have hX : ∀ j : Fin 4, single j 1 = single j 1 + (0 : Fin 4 →₀ ℕ) := fun j =>
    (add_zero _).symm
  have hd1 : ∀ j : Fin 4, (single j 1 : Fin 4 →₀ ℕ).degree = 1 := fun j => degree_single _ _
  have l0 : coeff (single 0 1) (X 1 * pderiv 0 y + X 2 * pderiv 1 y + X 3 * pderiv 2 y +
      φ * pderiv 3 y) = 0 := by
    simp only [map_add, coeff_mul_of_degree_eq_one hφ (hd1 0)]
    rw [coeff_X_mul_of_eq_zero (by simp), coeff_X_mul_of_eq_zero (by simp),
      coeff_X_mul_of_eq_zero (by simp)]
    simp
  have l1 : coeff (single 1 1) (X 1 * pderiv 0 y + X 2 * pderiv 1 y + X 3 * pderiv 2 y +
      φ * pderiv 3 y) = ℓ 0 := by
    simp only [map_add, coeff_mul_of_degree_eq_one hφ (hd1 1)]
    rw [coeff_X_mul_of_eq_zero (i := 2) (by simp), coeff_X_mul_of_eq_zero (i := 3) (by simp),
      hX 1, coeff_X_mul_add, coeff_pderiv]
    simp [hℓ]
  have l2 : coeff (single 2 1) (X 1 * pderiv 0 y + X 2 * pderiv 1 y + X 3 * pderiv 2 y +
      φ * pderiv 3 y) = ℓ 1 := by
    simp only [map_add, coeff_mul_of_degree_eq_one hφ (hd1 2)]
    rw [coeff_X_mul_of_eq_zero (i := 1) (by simp), coeff_X_mul_of_eq_zero (i := 3) (by simp),
      hX 2, coeff_X_mul_add, coeff_pderiv]
    simp [hℓ]
  have l3 : coeff (single 3 1) (X 1 * pderiv 0 y + X 2 * pderiv 1 y + X 3 * pderiv 2 y +
      φ * pderiv 3 y) = ℓ 2 := by
    simp only [map_add, coeff_mul_of_degree_eq_one hφ (hd1 3)]
    rw [coeff_X_mul_of_eq_zero (i := 1) (by simp), coeff_X_mul_of_eq_zero (i := 2) (by simp),
      hX 3, coeff_X_mul_add, coeff_pderiv]
    simp [hℓ]
  have e0 : 0 = a₀ * ℓ 0 := by rw [← l0, hy, hay1]
  have e1 : ℓ 0 = a₀ * ℓ 1 := by rw [← l1, hy, hay1]
  have e2 : ℓ 1 = a₀ * ℓ 2 := by rw [← l2, hy, hay1]
  have e3 : ℓ 2 = a₀ * ℓ 3 := by rw [← l3, hy, hay1]
  -- `a(0) = 0`, and the linear part of `y` is `ℓ₃ z₄`
  obtain ⟨j, hj⟩ := hlin
  have ha0 : a₀ = 0 := by
    by_contra h
    have h0 : ℓ 0 = 0 := (mul_eq_zero.mp e0.symm).resolve_left h
    have h1 : ℓ 1 = 0 := (mul_eq_zero.mp (e1 ▸ h0)).resolve_left h
    have h2 : ℓ 2 = 0 := (mul_eq_zero.mp (e2 ▸ h1)).resolve_left h
    have h3 : ℓ 3 = 0 := (mul_eq_zero.mp (e3 ▸ h2)).resolve_left h
    fin_cases j
    · exact hj h0
    · exact hj h1
    · exact hj h2
    · exact hj h3
  rw [ha0, zero_mul] at e1 e2 e3
  have hℓ3 : ℓ 3 ≠ 0 := by
    fin_cases j
    · exact absurd e1 hj
    · exact absurd e2 hj
    · exact absurd e3 hj
    · exact hj
  -- the degree 2 coefficients of `a y` vanish at monomials without `z₄`
  have hy2 : 2 ≤ (y - C (ℓ 3) * X 3).order := by
    refine le_order fun d hd => ?_
    rcases eq_zero_or_eq_single_of_degree_lt_two (by exact_mod_cast hd) with rfl | ⟨i, rfl⟩
    · simp [hy0]
    · rw [map_sub, coeff_C_mul, coeff_X]
      fin_cases i
      · simp [Finsupp.single_left_inj, hℓ] at e1 ⊢; exact e1
      · simp [Finsupp.single_left_inj, hℓ] at e2 ⊢; exact e2
      · simp [Finsupp.single_left_inj, hℓ] at e3 ⊢; exact e3
      · simp [hℓ]
  have hay2 : ∀ e : Fin 4 →₀ ℕ, e.degree = 2 → e 3 = 0 → coeff e (a * y) = 0 := by
    intro e he he3
    have h1 : 1 ≤ a.order := by rw [one_le_order_iff_constCoeff_eq_zero]; exact ha0
    have h3 : ((3 : ℕ) : ℕ∞) ≤ (a * (y - C (ℓ 3) * X 3)).order :=
      le_trans (by norm_num) (le_trans (add_le_add h1 hy2) le_order_mul)
    have : a * y = C (ℓ 3) * (X 3 * a) + a * (y - C (ℓ 3) * X 3) := by ring
    rw [this, map_add, coeff_C_mul, coeff_X_mul_of_eq_zero he3,
      coeff_of_lt_order (lt_of_lt_of_le (by rw [he]; norm_num) h3)]
    simp
  have hc3 : constantCoeff (pderiv 3 y) = ℓ 3 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp [hℓ]
  -- the three degree 2 coefficients
  have q11 : coeff (single 0 2) φ * ℓ 3 = 0 := by
    have h := congrArg (coeff (single 0 2)) hy
    rw [hay2 _ (degree_single _ _) (by simp)] at h
    simp only [map_add, coeff_mul_of_degree_eq_two hφ (degree_single _ _)] at h
    rw [coeff_X_mul_of_eq_zero (i := 1) (by simp), coeff_X_mul_of_eq_zero (i := 2) (by simp),
      coeff_X_mul_of_eq_zero (i := 3) (by simp), hc3] at h
    simpa using h
  have hdeg13 : (single 0 1 + single 2 1 : Fin 4 →₀ ℕ).degree = 2 := by
    simp [degree_single]
  have q13 :
      coeff (single 0 1 + single 1 1) y + coeff (single 0 1 + single 2 1) φ * ℓ 3 = 0 := by
    have h := congrArg (coeff (single 0 1 + single 2 1)) hy
    rw [hay2 _ hdeg13 (by simp)] at h
    simp only [map_add, coeff_mul_of_degree_eq_two hφ hdeg13] at h
    rw [coeff_X_mul_of_eq_zero (i := 1) (by simp), coeff_X_mul_of_eq_zero (i := 3) (by simp),
      add_comm (single 0 1), coeff_X_mul_add, coeff_pderiv, hc3, add_comm (single 2 1)] at h
    simpa using h
  have q22 : coeff (single 0 1 + single 1 1) y + coeff (single 1 2) φ * ℓ 3 = 0 := by
    have h := congrArg (coeff (single 1 2)) hy
    rw [hay2 _ (degree_single _ _) (by simp)] at h
    simp only [map_add, coeff_mul_of_degree_eq_two hφ (degree_single _ _)] at h
    have hs : (single 1 2 : Fin 4 →₀ ℕ) = single 1 1 + single 1 1 := by
      rw [← single_add]
    rw [coeff_X_mul_of_eq_zero (i := 2) (by simp), coeff_X_mul_of_eq_zero (i := 3) (by simp),
      hs, coeff_X_mul_add, coeff_pderiv, hc3, ← hs, add_comm (single 1 1)] at h
    simpa using h
  ext
  · exact (mul_eq_zero.mp q11).resolve_right hℓ3
  · have : (coeff (single 0 1 + single 2 1) φ - coeff (single 1 2) φ) * ℓ 3 = 0 := by
      linear_combination q13 - q22
    exact (mul_eq_zero.mp this).resolve_right hℓ3

/-- A row of an invertible matrix is not zero. -/
private theorem exists_ne_zero_of_det_ne_zero {M : Matrix (Fin 4) (Fin 4) k} (h : M.det ≠ 0)
    (i : Fin 4) : ∃ j, M i j ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (Matrix.det_eq_zero_of_row_eq_zero i hc)

/-- **Lemma 3.1 of note 51** (the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Lemma 5.9.17 (the degree 2 obstruction)). If `D = z₂ ∂₁ + z₃ ∂₂ + z₄ ∂₃ + φ ∂₄` with `φ ∈ 𝔪²` is flag adapted of type (4) in some formal regular system of parameters `z`, then the degree 2 obstruction of `φ` is `0`. -/
theorem degTwoObstruction_eq_zero_of_isFlagIn {φ : MvPowerSeries (Fin 4) k}
    {z : Fin 4 → MvPowerSeries (Fin 4) k} {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k}
    (hφ : 2 ≤ φ.order) (h : IsFlagIn ![X 1, X 2, X 3, φ] z a) : degTwoObstruction φ = 0 :=
  degTwoObstruction_eq_zero_of_invariant hφ (h.constantCoeff_eq 3)
    (exists_ne_zero_of_det_ne_zero h.det_ne_zero 3) h.eq_three

/-! ### The point `D₇` of note 51, Example 3.4 -/

/-- `φ₇ = z₁ z₃ + 4 z₂² + 2 z₁³` (note 51, Example 3.4). -/
noncomputable def phiSeven : MvPowerSeries (Fin 4) k :=
  X 0 * X 2 + 4 * X 1 ^ 2 + 2 * X 0 ^ 3

/-- The components of `D₇ = z₂ ∂₁ + z₃ ∂₂ + z₄ ∂₃ + (z₁ z₃ + 4 z₂² + 2 z₁³) ∂₄`. -/
noncomputable def fieldSeven : Fin 4 → MvPowerSeries (Fin 4) k :=
  ![X 1, X 2, X 3, phiSeven]

/-- The derivation `D₇` of `k[[z₁, ..., z₄]]` (note 51, Example 3.4; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Example 5.9.18 (the point D₇)). -/
noncomputable def derivSeven : Derivation k (MvPowerSeries (Fin 4) k) (MvPowerSeries (Fin 4) k) :=
  fieldDerivation fieldSeven

private theorem one_le_order_X (i : Fin 4) : 1 ≤ (X i : MvPowerSeries (Fin 4) k).order :=
  one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X i)

theorem two_le_order_phiSeven : 2 ≤ (phiSeven : MvPowerSeries (Fin 4) k).order := by
  have h02 : 2 ≤ (X 0 * X 2 : MvPowerSeries (Fin 4) k).order :=
    le_trans (by norm_num) (le_trans (add_le_add (one_le_order_X 0) (one_le_order_X 2))
      le_order_mul)
  have hX1 := constantCoeff_X (R := k) (σ := Fin 4) 1
  have h11 : 2 ≤ (4 * X 1 ^ 2 : MvPowerSeries (Fin 4) k).order :=
    le_trans (by simpa using le_order_pow_of_constantCoeff_eq_zero 2 hX1)
      (le_trans le_add_self le_order_mul)
  have h00 : 2 ≤ (2 * X 0 ^ 3 : MvPowerSeries (Fin 4) k).order :=
    le_trans (le_trans (by norm_num)
      (le_order_pow_of_constantCoeff_eq_zero 3 (constantCoeff_X (R := k) (σ := Fin 4) 0)))
      (le_trans le_add_self le_order_mul)
  exact le_trans (le_min (le_trans (le_min h02 h11) min_order_le_add) h00) min_order_le_add

private theorem phiSeven_eq : (phiSeven : MvPowerSeries (Fin 4) k) =
    X 0 * X 2 + C 4 * (X 1 * X 1) + C 2 * X 0 ^ 3 := by
  rw [phiSeven, map_ofNat C 4, map_ofNat C 2]
  ring

/-- The coefficient of a monomial of degree `2` in `2 z₁³` is `0`. -/
private theorem coeff_cube {e : Fin 4 →₀ ℕ} (he : e.degree = 2) :
    coeff e (C 2 * X 0 ^ 3 : MvPowerSeries (Fin 4) k) = 0 := by
  rw [coeff_C_mul]
  have h3 := le_order_pow_of_constantCoeff_eq_zero 3 (constantCoeff_X (R := k) (σ := Fin 4) 0)
  rw [coeff_of_lt_order (lt_of_lt_of_le (by rw [he]; norm_num) h3), mul_zero]

/-- **The obstruction of `D₇`** (note 51, Example 3.4): `c₁₁ = 0` and `c₁₃ - c₂₂ = 1 - 4 = -3`, so the obstruction is `-3 [z₁ z₃]`. -/
theorem degTwoObstruction_phiSeven :
    degTwoObstruction (phiSeven : MvPowerSeries (Fin 4) k) = (0, -3) := by
  have hs1 : (single 1 2 : Fin 4 →₀ ℕ) = single 1 1 + single 1 1 := by rw [← single_add]
  have hs0 : (single 0 2 : Fin 4 →₀ ℕ) = single 0 1 + single 0 1 := by rw [← single_add]
  have hd13 : (single 0 1 + single 2 1 : Fin 4 →₀ ℕ).degree = 2 := by simp [degree_single]
  simp only [degTwoObstruction, phiSeven_eq, map_add, coeff_cube (degree_single _ _),
    coeff_cube hd13, coeff_C_mul, add_zero]
  ext
  · simp only
    rw [mul_comm (X 0), coeff_X_mul_of_eq_zero (i := 2) (by simp),
      coeff_X_mul_of_eq_zero (i := 1) (by simp)]
    simp
  · simp only
    rw [coeff_X_mul_add, coeff_index_single_self_X, coeff_X_mul_of_eq_zero (i := 1) (by simp),
      coeff_X_mul_of_eq_zero (i := 0) (by simp), hs1, coeff_X_mul_add, coeff_index_single_self_X]
    norm_num

/-- **`D₇` has no smooth invariant formal hypersurface through the point** if `3 ≠ 0` in `k`: there is no `y ∈ 𝔪` with a non zero linear part and `D₇(y) ∈ (y)`. -/
theorem not_invariant_fieldSeven (h3 : (3 : k) ≠ 0) {y a : MvPowerSeries (Fin 4) k}
    (hy0 : constantCoeff y = 0) (hlin : ∃ j, coeff (single j 1) y ≠ 0) :
    derivSeven y ≠ a * y := by
  intro h
  have := congrArg Prod.snd
    (degTwoObstruction_eq_zero_of_invariant two_le_order_phiSeven hy0 hlin h)
  rw [degTwoObstruction_phiSeven] at this
  exact h3 (neg_eq_zero.mp this)

/-- **`D₇` is not flag adapted** (note 51, Example 3.4; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Example 5.9.18 (the point D₇)): if `3 ≠ 0` in `k`, there is no flag of type (4) in any formal regular system of parameters. An algebraic flag is a formal one, so there is no algebraic flag either. -/
theorem not_isFlagIn_fieldSeven (h3 : (3 : k) ≠ 0) (z : Fin 4 → MvPowerSeries (Fin 4) k)
    (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) : ¬IsFlagIn fieldSeven z a := by
  intro h
  have := congrArg Prod.snd (degTwoObstruction_eq_zero_of_isFlagIn two_le_order_phiSeven h)
  rw [degTwoObstruction_phiSeven] at this
  exact h3 (neg_eq_zero.mp this)

/-- `D₇` is not flag adapted in the sense of `IsFlagAdapted`, for any coefficients, if `3 ≠ 0` in `k`. -/
theorem not_isFlagAdapted_fieldSeven (h3 : (3 : k) ≠ 0)
    (a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k) : ¬IsFlagAdapted fieldSeven a :=
  fun h => not_isFlagIn_fieldSeven h3 X a (isFlagIn_X_iff.mpr h)

/-- In characteristic 7, `3 ≠ 0`. -/
theorem three_ne_zero_of_charP_seven [CharP k 7] : (3 : k) ≠ 0 := by
  intro h
  have := (CharP.cast_eq_zero_iff k 7 3).mp (by exact_mod_cast h)
  norm_num at this

/-! ### The general Leibniz rule and `p`-th powers -/

section Leibniz

variable {A : Type*} [CommRing A] [Algebra k A]

private theorem iterate_add (D : Derivation k A A) (n : ℕ) (x y : A) :
    (⇑D)^[n] (x + y) = (⇑D)^[n] x + (⇑D)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private theorem iterate_zero (D : Derivation k A A) (n : ℕ) : (⇑D)^[n] 0 = 0 :=
  Function.iterate_fixed (map_zero D) n

/-- **The general Leibniz rule** for a derivation: `D ^ n (a b) = ∑_{i + j = n} C(n, i) D ^ i a D ^ j b`. -/
theorem iterate_derivation_mul (D : Derivation k A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a * b) =
      ∑ ij ∈ Finset.antidiagonal n,
        (n.choose ij.1 : A) * ((⇑D)^[ij.1] a * (⇑D)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n,
      Function.iterate_succ_apply', ih, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [n.choose_symm_of_eq_add (Finset.mem_antidiagonal.1 hij).symm, Derivation.leibniz,
      Derivation.map_natCast, smul_zero, add_zero, Derivation.leibniz,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [smul_eq_mul]
    ring

/-- **In characteristic `p`, `D ^ p` satisfies the Leibniz rule.** -/
theorem iterate_derivation_mul_charP (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (D : Derivation k A A) (a b : A) :
    (⇑D)^[p] (a * b) = (⇑D)^[p] a * b + a * (⇑D)^[p] b := by
  rw [iterate_derivation_mul, Finset.sum_eq_add_of_mem (p, 0) (0, p) (by simp) (by simp)
    (by simp [hp.out.ne_zero])]
  · simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi0 : i ≠ 0 := fun h => hne.2 (by simp [h, ← hij])
    have hip : i < p := by
      rcases Nat.lt_or_ge i p with h | h
      · exact h
      · exact absurd (by simp; omega : (i, j) = (p, 0)) hne.1
    have hc : (p.choose i : A) = 0 := by
      obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp.out hi0 hip
      rw [hc, Nat.cast_mul, ← map_natCast (algebraMap k A) p, CharP.cast_eq_zero, map_zero,
        zero_mul]
    simp [hc]

end Leibniz

/-! ### `D₇ ^ 7 = 0` in characteristic 7 -/

section PClosed

private theorem derivSeven_X0 : derivSeven (X 0 : MvPowerSeries (Fin 4) k) = X 1 :=
  fieldDerivation_X _ 0

private theorem derivSeven_X1 : derivSeven (X 1 : MvPowerSeries (Fin 4) k) = X 2 :=
  fieldDerivation_X _ 1

private theorem derivSeven_X2 : derivSeven (X 2 : MvPowerSeries (Fin 4) k) = X 3 :=
  fieldDerivation_X _ 2

private theorem derivSeven_X3 : derivSeven (X 3 : MvPowerSeries (Fin 4) k) = phiSeven :=
  fieldDerivation_X _ 3

private theorem derivSeven_apply (g : MvPowerSeries (Fin 4) k) :
    derivSeven g = X 1 * pderiv 0 g + X 2 * pderiv 1 g + X 3 * pderiv 2 g +
      phiSeven * pderiv 3 g := by
  rw [derivSeven, fieldDerivation_apply, Fin.sum_univ_four]
  rfl

/-- `D₇ φ₇ = 9 z₂ z₃ + z₁ z₄ + 6 z₁² z₂`. -/
private theorem derivSeven_phi :
    derivSeven (phiSeven : MvPowerSeries (Fin 4) k) =
      9 * (X 1 * X 2) + X 0 * X 3 + 6 * (X 0 ^ 2 * X 1) := by
  have h0 := derivSeven_X0 (k := k)
  have h1 := derivSeven_X1 (k := k)
  have h2 := derivSeven_X2 (k := k)
  have h4 : derivSeven (4 : MvPowerSeries (Fin 4) k) = 0 := derivSeven.map_natCast 4
  have h2' : derivSeven (2 : MvPowerSeries (Fin 4) k) = 0 := derivSeven.map_natCast 2
  simp only [phiSeven, map_add, Derivation.leibniz, Derivation.leibniz_pow, h0, h1, h2, h4, h2',
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- `D₇² φ₇ = 9 z₃² + 10 z₂ z₄ + 16 z₁ z₂² + 7 z₁² z₃ + 2 z₁⁴`. -/
private theorem derivSeven_phi_two :
    derivSeven (9 * (X 1 * X 2) + X 0 * X 3 + 6 * (X 0 ^ 2 * X 1) : MvPowerSeries (Fin 4) k) =
      9 * X 2 ^ 2 + 10 * (X 1 * X 3) + 16 * (X 0 * X 1 ^ 2) + 7 * (X 0 ^ 2 * X 2) +
        2 * X 0 ^ 4 := by
  have h0 := derivSeven_X0 (k := k)
  have h1 := derivSeven_X1 (k := k)
  have h2 := derivSeven_X2 (k := k)
  have h3 := derivSeven_X3 (k := k)
  have h9 : derivSeven (9 : MvPowerSeries (Fin 4) k) = 0 := derivSeven.map_natCast 9
  have h6 : derivSeven (6 : MvPowerSeries (Fin 4) k) = 0 := derivSeven.map_natCast 6
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, h0, h1, h2, h3, h9, h6,
    smul_eq_mul, nsmul_eq_mul, phiSeven]
  push_cast
  ring

/-- `D₇³ φ₇ = 7 (4 z₃ z₄ + 8 z₂³ + 8 z₁ z₂ z₃ + z₁² z₄ + 4 z₁³ z₂)`. -/
private theorem derivSeven_phi_three :
    derivSeven (9 * X 2 ^ 2 + 10 * (X 1 * X 3) + 16 * (X 0 * X 1 ^ 2) + 7 * (X 0 ^ 2 * X 2) +
        2 * X 0 ^ 4 : MvPowerSeries (Fin 4) k) =
      7 * (4 * (X 2 * X 3) + 8 * X 1 ^ 3 + 8 * (X 0 * X 1 * X 2) + X 0 ^ 2 * X 3 +
        4 * (X 0 ^ 3 * X 1)) := by
  have h0 := derivSeven_X0 (k := k)
  have h1 := derivSeven_X1 (k := k)
  have h2 := derivSeven_X2 (k := k)
  have h3 := derivSeven_X3 (k := k)
  have hn : ∀ n : ℕ, derivSeven ((n : ℕ) : MvPowerSeries (Fin 4) k) = 0 :=
    fun n => derivSeven.map_natCast n
  have h9 : derivSeven (9 : MvPowerSeries (Fin 4) k) = 0 := hn 9
  have h10 : derivSeven (10 : MvPowerSeries (Fin 4) k) = 0 := hn 10
  have h16 : derivSeven (16 : MvPowerSeries (Fin 4) k) = 0 := hn 16
  have h7 : derivSeven (7 : MvPowerSeries (Fin 4) k) = 0 := hn 7
  have h2' : derivSeven (2 : MvPowerSeries (Fin 4) k) = 0 := hn 2
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, h0, h1, h2, h3, h9, h10, h16,
    h7, h2', smul_eq_mul, nsmul_eq_mul, phiSeven]
  push_cast
  ring

variable [CharP k 7]

private theorem seven_eq_zero : (7 : MvPowerSeries (Fin 4) k) = 0 := by
  rw [← map_ofNat C 7, show (7 : k) = ((7 : ℕ) : k) by norm_cast, CharP.cast_eq_zero, map_zero]

/-- `D₇⁷ z_i = 0` in characteristic 7. -/
private theorem iterate_derivSeven_X (i : Fin 4) :
    (⇑derivSeven)^[7] (X i : MvPowerSeries (Fin 4) k) = 0 := by
  have h0 := derivSeven_X0 (k := k)
  have h1 := derivSeven_X1 (k := k)
  have h2 := derivSeven_X2 (k := k)
  have h3 := derivSeven_X3 (k := k)
  have h7 : derivSeven (9 * X 2 ^ 2 + 10 * (X 1 * X 3) + 16 * (X 0 * X 1 ^ 2) +
      7 * (X 0 ^ 2 * X 2) + 2 * X 0 ^ 4 : MvPowerSeries (Fin 4) k) = 0 := by
    rw [derivSeven_phi_three, seven_eq_zero, zero_mul]
  fin_cases i <;>
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h0, h1, h2, h3,
      derivSeven_phi, derivSeven_phi_two, h7, map_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]

/-- `D₇⁷ = 0` on the polynomials, in characteristic 7. -/
private theorem iterate_derivSeven_coe (P : MvPolynomial (Fin 4) k) :
    (⇑derivSeven)^[7] (P : MvPowerSeries (Fin 4) k) = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.coe_C, c_eq_algebraMap, Function.iterate_succ_apply,
      Derivation.map_algebraMap, iterate_zero]
  | add P Q hP hQ => rw [MvPolynomial.coe_add, iterate_add, hP, hQ, add_zero]
  | mul_X P i hP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, iterate_derivation_mul_charP 7, hP,
      iterate_derivSeven_X, zero_mul, mul_zero, add_zero]

end PClosed

/-! ### Weights -/

/-- The weight of `z^m` for the weights `2, 3, 4, 5` of `z₁, ..., z₄` (note 51, Lemma 3.2). `D₇` raises the weight by `1`. -/
private def wt (m : Fin 4 →₀ ℕ) : ℕ := 2 * m 0 + 3 * m 1 + 4 * m 2 + 5 * m 3

private theorem wt_add (m n : Fin 4 →₀ ℕ) : wt (m + n) = wt m + wt n := by
  simp only [wt, Finsupp.add_apply]
  ring

/-- The coefficients of `g` of weight less than `N` are `0`. -/
private def VanishBelow (N : ℕ) (g : MvPowerSeries (Fin 4) k) : Prop :=
  ∀ m, wt m < N → coeff m g = 0

private theorem VanishBelow.mono {N N' : ℕ} {g : MvPowerSeries (Fin 4) k} (h : VanishBelow N' g)
    (hN : N ≤ N') : VanishBelow N g :=
  fun m hm => h m (lt_of_lt_of_le hm hN)

private theorem VanishBelow.add {N : ℕ} {f g : MvPowerSeries (Fin 4) k} (hf : VanishBelow N f)
    (hg : VanishBelow N g) : VanishBelow N (f + g) :=
  fun m hm => by rw [map_add, hf m hm, hg m hm, add_zero]

private theorem vanishBelow_zero (g : MvPowerSeries (Fin 4) k) : VanishBelow 0 g :=
  fun _ hm => absurd hm (Nat.not_lt_zero _)

private theorem VanishBelow.mul {N M : ℕ} {f g : MvPowerSeries (Fin 4) k} (hf : VanishBelow N f)
    (hg : VanishBelow M g) : VanishBelow (N + M) (f * g) := by
  intro m hm
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun uv huv => ?_
  rw [Finset.mem_antidiagonal] at huv
  have hw : wt uv.1 + wt uv.2 = wt m := by rw [← wt_add, huv]
  by_cases hu : wt uv.1 < N
  · rw [hf _ hu, zero_mul]
  · rw [hg _ (by omega), mul_zero]

private theorem vanishBelow_X (i : Fin 4) :
    VanishBelow (wt (single i 1)) (X i : MvPowerSeries (Fin 4) k) := by
  intro m hm
  rw [coeff_X]
  split_ifs with h
  · rw [h] at hm
    exact absurd hm (lt_irrefl _)
  · rfl

private theorem vanishBelow_pderiv {N : ℕ} {g : MvPowerSeries (Fin 4) k} (h : VanishBelow N g)
    (i : Fin 4) : VanishBelow (N - wt (single i 1)) (pderiv i g) := by
  intro m hm
  rw [coeff_pderiv, h _ (by rw [wt_add]; omega), zero_mul]

private theorem vanishBelow_phiSeven : VanishBelow 6 (phiSeven : MvPowerSeries (Fin 4) k) := by
  have hw : ∀ i : Fin 4, wt (single i 1) = 2 + i.val := by
    intro i
    fin_cases i <;> simp [wt]
  have hX : ∀ i : Fin 4, VanishBelow (2 + i.val) (X i : MvPowerSeries (Fin 4) k) := fun i =>
    hw i ▸ vanishBelow_X i
  rw [phiSeven, pow_two, pow_three]
  refine (((hX 0).mul (hX 2)).mono (by simp)).add (((vanishBelow_zero _).mul
    ((hX 1).mul (hX 1))).mono (by simp)) |>.add (((vanishBelow_zero _).mul
    ((hX 0).mul ((hX 0).mul (hX 0)))).mono (by simp))

/-- `D₇` raises the weight by `1`. -/
private theorem vanishBelow_derivSeven {N : ℕ} {g : MvPowerSeries (Fin 4) k}
    (h : VanishBelow N g) : VanishBelow (N + 1) (derivSeven g) := by
  have hw : ∀ i : Fin 4, wt (single i 1) = 2 + i.val := by
    intro i
    fin_cases i <;> simp [wt]
  have hX : ∀ i : Fin 4, VanishBelow (2 + i.val) (X i : MvPowerSeries (Fin 4) k) := fun i =>
    hw i ▸ vanishBelow_X i
  have hd : ∀ i : Fin 4, VanishBelow (N - (2 + i.val)) (pderiv i g) := fun i =>
    hw i ▸ vanishBelow_pderiv h i
  rw [derivSeven_apply]
  refine ((((hX 1).mul (hd 0)).mono ?_).add (((hX 2).mul (hd 1)).mono ?_) |>.add
    (((hX 3).mul (hd 2)).mono ?_)).add ((vanishBelow_phiSeven.mul (hd 3)).mono ?_) <;>
    simp <;> omega

private theorem vanishBelow_iterate_derivSeven {N : ℕ} {g : MvPowerSeries (Fin 4) k}
    (h : VanishBelow N g) (n : ℕ) : VanishBelow (N + n) ((⇑derivSeven)^[n] g) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact vanishBelow_derivSeven ih

/-- Each power series is a polynomial up to terms of weight at least `B`. -/
private theorem exists_vanishBelow_sub_coe (f : MvPowerSeries (Fin 4) k) (B : ℕ) :
    ∃ P : MvPolynomial (Fin 4) k, VanishBelow B (f - (P : MvPowerSeries (Fin 4) k)) := by
  let n : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => B
  refine ⟨trunc k n f, fun m hm => ?_⟩
  have hlt : m < n := by
    have hle : ∀ i, m i < B := by
      intro i
      simp only [wt] at hm
      fin_cases i <;> simp <;> omega
    refine lt_of_le_of_ne (fun i => (hle i).le) fun he => ?_
    have := hle 0
    rw [he] at this
    simp [n] at this
  rw [map_sub, MvPolynomial.coeff_coe, coeff_trunc]
  simp [hlt]

variable [CharP k 7]

/-- **`D₇⁷ = 0` in characteristic 7** (note 51, Example 3.4; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Example 5.9.18 (the point D₇)). -/
theorem iterate_derivSeven_eq_zero (f : MvPowerSeries (Fin 4) k) :
    (⇑derivSeven)^[7] f = 0 := by
  ext m
  obtain ⟨P, hP⟩ := exists_vanishBelow_sub_coe f (wt m + 1)
  have hf : f = (f - (P : MvPowerSeries (Fin 4) k)) + P := by ring
  rw [hf, iterate_add, iterate_derivSeven_coe, add_zero, map_zero,
    vanishBelow_iterate_derivSeven hP 7 m (by omega)]

/-- **`D₇` is `7`-closed in characteristic 7**: `D₇⁷ = 0 · D₇`. -/
theorem isPClosedDerivation_derivSeven :
    IsPClosedDerivation 7 (derivSeven : Derivation k (MvPowerSeries (Fin 4) k) _) :=
  ⟨0, fun f => by rw [iterate_derivSeven_eq_zero, zero_mul]⟩

end Singularity.General.G5DegreeP
