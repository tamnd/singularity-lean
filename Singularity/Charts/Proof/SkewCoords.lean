/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PolyFamily
import Singularity.Charts.Proof.SkewDegree

/-!
# Coordinates on matrices over the twisted polynomial ring

Item P3 of Lemma AB (Statement C, issue #1435) runs the absorbing word argument in the monoid of
`e × e` matrices over `κ{τ}`, the skew polynomial ring with `τ c = c^p τ`. This file puts the
coordinates of `PolyFamily` on that monoid: the coordinate `(j, (i, l))` of a matrix `X` is the
coefficient of `τ^j` in the entry `X i l`. With the Frobenius twist, a coefficient of a product is
a polynomial over the prime field in the coefficients of the factors,
`(X Y)_{i₁ i₂, j} = Σ_l Σ_{j₁ + j₂ = j} X_{i₁ l, j₁} Y_{l i₂, j₂}^{p^{j₁}}`,
and the degree in these coordinates is the largest `τ`-degree of an entry, which is subadditive.

## Main results

* `AbsorbingWord.matCoords`: the coordinates on `Mat_e(κ{τ})`.
* `AbsorbingWord.matCoords_coord`: the coordinate `(j, (i, l))` is the coefficient of `τ^j` in
  the entry `(i, l)`.
* `AbsorbingWord.matCoords_degLE_iff`: degree at most `D` in coordinates means every entry has
  `τ`-degree at most `D`.
* `AbsorbingWord.matCoords_degMul`: the degree is subadditive.
-/

namespace Singularity.Charts.AbsorbingWord

open Singularity.SkewDegree

section Helpers

variable {κ : Type*} [Field κ] [MulSemiringAction (Multiplicative ℕ) κ]

omit [MulSemiringAction (Multiplicative ℕ) κ] in
/-- The coefficient of a finite sum of skew polynomials is the sum of the coefficients. -/
theorem skewCoeff_finset_sum {α : Type*} (s : Finset α) (f : α → SkewPolynomial κ) (n : ℕ) :
    (∑ a ∈ s, f a).coeff n = ∑ a ∈ s, (f a).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SkewPolynomial.coeff_add, ih]

/-- When the generator of `Multiplicative ℕ` acts as the `p`-th power, the `n`-th iterate of the
twist is the `p^n`-th power. -/
theorem iterate_φ_eq_pow {p : ℕ}
    (hp : ∀ a : κ, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) (n : ℕ) (a : κ) :
    (SkewPolynomial.φ : κ →+* κ)^[n] a = a ^ p ^ n := by
  rw [SkewPolynomial.φ_iterate_apply]
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [ofAdd_add, mul_smul, hp, ih, ← pow_mul, ← pow_succ']

end Helpers

variable (K₀ κ : Type*) [Field K₀] [Field κ] [Algebra K₀ κ]
  [MulSemiringAction (Multiplicative ℕ) κ]

/-- The coordinate `(j, (i₁, i₂))` of a product of `e × e` matrices over `κ{τ}`, as a polynomial
over `K₀` in the coordinates of the factors: `Σ_l Σ_{j₁ + j₂ = j} X_{j₁,(i₁,l)} Y_{j₂,(l,i₂)}^{p^{j₁}}`,
with `X` the left summand and `Y` the right one. -/
noncomputable def matMulPoly (p e : ℕ) (c : ℕ × Fin e × Fin e) :
    MvPolynomial ((ℕ × Fin e × Fin e) ⊕ (ℕ × Fin e × Fin e)) K₀ :=
  ∑ l : Fin e, ∑ x ∈ Finset.antidiagonal c.1,
    MvPolynomial.X (Sum.inl (x.1, c.2.1, l)) * MvPolynomial.X (Sum.inr (x.2, l, c.2.2)) ^ p ^ x.1

/-- **G0-1.** The coordinates on `e × e` matrices over `κ{τ}`, for a twist acting as the `p`-th
power: `coord X (j, (i, l))` is the coefficient of `τ^j` in `X i l`. -/
noncomputable def matCoords (p : ℕ)
    (hp : ∀ a : κ, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) (e : ℕ) :
    Coords K₀ κ (Matrix (Fin e) (Fin e) (SkewPolynomial κ)) (Fin e × Fin e) where
  coord X c := (X c.2.1 c.2.2).coeff c.1
  coord_injective X Y h := by
    ext i l n
    exact congrFun h (n, i, l)
  mulPoly := matMulPoly K₀ p e
  coord_mul X Y c := by
    obtain ⟨j, i₁, i₂⟩ := c
    simp only [matMulPoly, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, Sum.elim_inl,
      Sum.elim_inr, Matrix.mul_apply, skewCoeff_finset_sum, SkewDegree.coeff_mul,
      iterate_φ_eq_pow hp]
  one c := if c.1 = 0 ∧ c.2.1 = c.2.2 then 1 else 0
  coord_one c := by
    obtain ⟨j, i, l⟩ := c
    by_cases hil : i = l
    · subst hil
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · simp [SkewPolynomial.coeff_one, hj.ne', hj.ne]
    · simp [hil]
  coord_one_of_pos c hc := by
    obtain ⟨j, i, l⟩ := c
    dsimp only at hc ⊢
    by_cases hil : i = l
    · subst hil
      simp [SkewPolynomial.coeff_one, hc.ne]
    · simp [hil]

variable {K₀ κ}

/-- The coordinate `(j, (i, l))` of a matrix is the coefficient of `τ^j` in its entry `(i, l)`. -/
@[simp] theorem matCoords_coord {p : ℕ} {hp} {e : ℕ}
    (X : Matrix (Fin e) (Fin e) (SkewPolynomial κ)) (j : ℕ) (i l : Fin e) :
    (matCoords K₀ κ p hp e).coord X (j, i, l) = (X i l).coeff j :=
  rfl

/-- **G0-2.** Degree at most `D` in the coordinates means that every entry has `τ`-degree at
most `D`. -/
theorem matCoords_degLE_iff {p : ℕ} {hp} {e : ℕ}
    {X : Matrix (Fin e) (Fin e) (SkewPolynomial κ)} {D : ℕ} :
    (matCoords K₀ κ p hp e).DegLE X D ↔ ∀ i l, SkewDegree.deg (X i l) ≤ D := by
  refine ⟨fun h i l => deg_le_iff.2 fun m hm => ?_, fun h c hc => ?_⟩
  · exact h (m, i, l) (by exact_mod_cast hm)
  · obtain ⟨m, i, l⟩ := c
    exact deg_le_iff.1 (h i l) m (by exact_mod_cast hc)

/-- **G0-3.** The degree in the coordinates is subadditive. -/
theorem matCoords_degMul {p : ℕ} {hp} {e : ℕ} : (matCoords K₀ κ p hp e).DegMul := by
  intro X Y D D' hX hY
  rw [matCoords_degLE_iff] at hX hY ⊢
  intro i l
  rw [Matrix.mul_apply]
  refine (deg_sum_le _ _).trans (Finset.sup_le fun k _ => (deg_mul_le _ _).trans ?_)
  push_cast
  exact add_le_add (hX i k) (hY k l)

end Singularity.Charts.AbsorbingWord
