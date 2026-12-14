/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.WeierstrassFunctionFieldTranslation
import Singularity.AllFields.WeierstrassPlaces

/-!
# Translations move the place at a point to the place at infinity

This file is for Proposition 23.3.5 of the handbook (Volume 10, Section 23.3), on the route of
Steps 3 and 4 that does not use Appendix A.6.9. Let `E` be an elliptic curve over an
algebraically closed field `F`, with function field `F(E)`, and `P = (x₀, y₀)` an affine point of
`E`. The translation `τ_{-P}` of `F(E)` sends `x` to the `x`-coordinate of `G - P`, for `G` the
generic point, and this function has a pole at `P`. So the place at infinity, pulled back along
the inverse of `τ_{-P}`, is the place at `P`.

The pole: `x(G - P) = λ² + a₁ λ - a₂ - x - x₀` with `λ = (y - y₁) / (x - x₀)` and
`y₁ = -y₀ - a₁ x₀ - a₃`. If it lay in the local ring at `P`, so would `λ`, and then
`(y - y₁) b = (x - x₀) a` in the coordinate ring with `b(P) ≠ 0`. Evaluating at `P` gives
`y₀ = y₁`, and dividing `(y - y₀)(y + y₀ + a₁ x + a₃) = (x - x₀) H` by `x - x₀` gives
`H(P) = 0`. The two equations say that `P` is a singular point.

## Main results

* `Singularity.translateFunctionField_some_functionFieldX`: the formula for `τ_Q x` at an affine
  point `Q`.
* `Singularity.translateFunctionField_functionFieldX_notMem_placeAt`: `τ_{-P} x` is not in the
  place at `P`.
* `Singularity.comap_placeAt_eq_placeAtInfinity`: the place at `P`, pulled back along
  `τ_{-P}`, is the place at infinity.
* `Singularity.exists_algEquiv_placeAt`: some automorphism `τ` of `F(E)` over `F` carries the
  place at `P` onto the place at infinity, `τ f ∈ O_∞ ↔ f ∈ O_P`.
-/

universe u

namespace Singularity

open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open scoped Polynomial.Bivariate Classical

variable {F : Type u} [Field F] {E : WeierstrassCurve F} {x₀ y₀ : F}

lemma coordinateRing_mk_C_C (a : F) :
    mk E.toAffine (C (C a)) = algebraMap F E.toAffine.CoordinateRing a := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, AdjoinRoot.of, RingHom.comp_apply,
    Polynomial.algebraMap_eq]

/-- The Weierstrass equation for the classes of `X` and `Y` in the coordinate ring. -/
lemma equation_coordinateRing_mk (E : WeierstrassCurve F) :
    mk E.toAffine Y ^ 2 + algebraMap F _ E.a₁ * mk E.toAffine (C X) * mk E.toAffine Y +
        algebraMap F _ E.a₃ * mk E.toAffine Y =
      mk E.toAffine (C X) ^ 3 + algebraMap F _ E.a₂ * mk E.toAffine (C X) ^ 2 +
        algebraMap F _ E.a₄ * mk E.toAffine (C X) + algebraMap F _ E.a₆ := by
  have h0 : mk E.toAffine (Y ^ 2 + C (C E.a₁ * X + C E.a₃) * Y -
      C (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆)) = 0 := AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, coordinateRing_mk_C_C] at h0
  linear_combination h0

/-- No relation `(y - y₁) b = (x - x₀) a` in the coordinate ring with `b(P) ≠ 0` holds, for
`P = (x₀, y₀)` nonsingular and `y₁ = -y₀ - a₁ x₀ - a₃`. -/
lemma false_of_mul_eq_negY (h : E.toAffine.Nonsingular x₀ y₀) {a b : E.toAffine.CoordinateRing}
    (hb : b ∉ affinePointIdeal h)
    (hab : (mk E.toAffine Y - algebraMap F _ (E.toAffine.negY x₀ y₀)) * b =
      (mk E.toAffine (C X) - algebraMap F _ x₀) * a) : False := by
  have hb' : evalAt h b ≠ 0 := fun h0 => hb (RingHom.mem_ker.mpr h0)
  have e1 := congrArg (evalAt h) hab
  simp only [map_mul, map_sub, evalAt_mk_C_X, evalAt_mk_Y, evalAt_algebraMap, sub_self,
    zero_mul] at e1
  have hy : y₀ = E.toAffine.negY x₀ y₀ :=
    sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hb')
  have hy2 : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0 := by
    rw [negY] at hy
    linear_combination hy
  rw [← hy] at hab
  have E1 := equation_coordinateRing_mk E
  have h₀ := congrArg (algebraMap F E.toAffine.CoordinateRing) ((equation_iff x₀ y₀).mp h.1)
  simp only [map_add, map_mul, map_pow] at h₀
  set X' := mk E.toAffine (C X)
  set Y' := mk E.toAffine Y
  set c := algebraMap F E.toAffine.CoordinateRing
  have hid : (Y' - c y₀) * (Y' + c y₀ + c E.a₁ * X' + c E.a₃) =
      (X' - c x₀) * (X' ^ 2 + X' * c x₀ + c x₀ ^ 2 + c E.a₂ * (X' + c x₀) + c E.a₄ -
        c E.a₁ * c y₀) := by
    linear_combination E1 - h₀
  have hX0 : X' - c x₀ ≠ 0 := by
    intro h0
    apply XClass_ne_zero (W' := E.toAffine) x₀
    simp only [XClass, map_sub, coordinateRing_mk_C_C]
    exact h0
  have hc := mul_left_cancel₀ hX0 (show (X' - c x₀) *
      ((X' ^ 2 + X' * c x₀ + c x₀ ^ 2 + c E.a₂ * (X' + c x₀) + c E.a₄ - c E.a₁ * c y₀) * b) =
      (X' - c x₀) * (a * (Y' + c y₀ + c E.a₁ * X' + c E.a₃)) by
    linear_combination (Y' + c y₀ + c E.a₁ * X' + c E.a₃) * hab - b * hid)
  have e2 := congrArg (evalAt h) hc
  simp only [map_mul, map_add, map_sub, map_pow, X', Y', c, evalAt_mk_C_X, evalAt_mk_Y,
    evalAt_algebraMap] at e2
  have hH : (E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)) * evalAt h b = 0 := by
    linear_combination -e2 - evalAt h a * hy2
  rcases ((nonsingular_iff' x₀ y₀).mp h).2 with h' | h'
  · exact h' ((mul_eq_zero.mp hH).resolve_right hb')
  · exact h' hy2

lemma toAffine_baseChange_self (E : WeierstrassCurve F) : E.toAffine⁄F = E.toAffine := by
  show WeierstrassCurve.map E (algebraMap F F) = E
  rw [Algebra.algebraMap_self, WeierstrassCurve.map_id]

lemma algebraMap_X_eq_functionFieldX :
    algebraMap F[X] E.toAffine.FunctionField X = functionFieldX E.toAffine := by
  rw [IsScalarTower.algebraMap_apply F[X] E.toAffine.CoordinateRing, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.of, RingHom.comp_apply]
  rfl

/-- The point `-P = (x₀, -y₀ - a₁ x₀ - a₃)`, as a nonsingular point of `E` over `F`. -/
lemma nonsingular_baseChange_negY (h : E.toAffine.Nonsingular x₀ y₀) :
    (E.toAffine⁄F).Nonsingular x₀ (E.toAffine.negY x₀ y₀) := by
  rw [toAffine_baseChange_self]
  exact (nonsingular_neg x₀ y₀).mpr h

/-- If the pullback of `A` along `T` is `B`, then `T⁻¹ f ∈ B` if and only if `f ∈ A`. -/
lemma symm_mem_iff_of_comap_eq {K : Type*} [Field K] [Algebra F K] (T : K ≃ₐ[F] K)
    {A B : ValuationSubring K} (hT : A.comap (T : K →+* K) = B) (f : K) :
    T.symm f ∈ B ↔ f ∈ A := by
  rw [← hT, ValuationSubring.mem_comap]
  show T (T.symm f) ∈ A ↔ f ∈ A
  rw [AlgEquiv.apply_symm_apply]

variable [IsAlgClosed F] [E.IsElliptic]

/-- The image of `x` under the translation `τ_Q` at an affine point `Q = (x₁, y₁)`: the
`x`-coordinate `λ² + a₁ λ - a₂ - x - x₁` of `G + Q`, with `λ = (y - y₁) / (x - x₁)`. -/
theorem translateFunctionField_some_functionFieldX {x₁ y₁ : F}
    (h₁ : (E.toAffine⁄F).Nonsingular x₁ y₁) :
    translateFunctionField E.toAffine (.some _ _ h₁) (functionFieldX E.toAffine) =
      ((functionFieldY E.toAffine - algebraMap F _ y₁) /
          (functionFieldX E.toAffine - algebraMap F _ x₁)) ^ 2 +
        algebraMap F _ E.a₁ * ((functionFieldY E.toAffine - algebraMap F _ y₁) /
          (functionFieldX E.toAffine - algebraMap F _ x₁)) -
        algebraMap F _ E.a₂ - functionFieldX E.toAffine - algebraMap F _ x₁ := by
  have hx : functionFieldX E.toAffine ≠ algebraMap F _ x₁ := fun e =>
    functionFieldX_not_mem_range E.toAffine ⟨x₁, e.symm⟩
  rw [translateFunctionField_functionFieldX, translatePoint, genericPoint, Point.map_some,
    Point.add_some]
  · show (E.toAffine⁄E.toAffine.FunctionField).addX (functionFieldX E.toAffine)
      (algebraMap F _ x₁) ((E.toAffine⁄E.toAffine.FunctionField).slope (functionFieldX E.toAffine)
        (algebraMap F _ x₁) (functionFieldY E.toAffine) (algebraMap F _ y₁)) = _
    rw [slope_of_X_ne hx, addX]
    rfl
  · exact fun hxy => hx hxy.1

/-- **The translate of `x` has a pole at `P`.** For the affine point `-P = (x₀, y₁)`, with
`y₁ = -y₀ - a₁ x₀ - a₃`, the function `τ_{-P} x = x(G - P)` is not in the place at `P`. -/
theorem translateFunctionField_functionFieldX_notMem_placeAt (h : E.toAffine.Nonsingular x₀ y₀)
    (hQ : (E.toAffine⁄F).Nonsingular x₀ (E.toAffine.negY x₀ y₀)) :
    translateFunctionField E.toAffine (.some _ _ hQ) (functionFieldX E.toAffine) ∉ placeAt h := by
  have hconst (a : F) : algebraMap F E.toAffine.FunctionField a ∈ placeAt h := by
    rw [IsScalarTower.algebraMap_apply F E.toAffine.CoordinateRing]
    exact algebraMap_mem_placeAt h _
  have hxP : functionFieldX E.toAffine ∈ placeAt h := algebraMap_mem_placeAt h _
  have hx : functionFieldX E.toAffine - algebraMap F _ x₀ ≠ 0 := fun e =>
    functionFieldX_not_mem_range E.toAffine ⟨x₀, (sub_eq_zero.mp e).symm⟩
  rw [translateFunctionField_some_functionFieldX]
  set ℓ := (functionFieldY E.toAffine - algebraMap F _ (E.toAffine.negY x₀ y₀)) /
    (functionFieldX E.toAffine - algebraMap F _ x₀) with hℓdef
  intro ht
  have hs : ℓ ^ 2 + algebraMap F _ E.a₁ * ℓ ∈ placeAt h := by
    have := add_mem (add_mem (add_mem ht (hconst E.a₂)) hxP) (hconst x₀)
    convert this using 1
    ring
  have hℓ : ℓ ∈ placeAt h := by
    by_contra hℓ
    have hinv := ((placeAt h).mem_or_inv_mem ℓ).resolve_left hℓ
    have hℓ0 : ℓ ≠ 0 := by rintro h0; exact hℓ (h0 ▸ zero_mem _)
    have h1 : ℓ * ℓ⁻¹ = 1 := mul_inv_cancel₀ hℓ0
    apply hℓ
    have := sub_mem (mul_mem hs hinv) (hconst E.a₁)
    convert this using 1
    linear_combination (-ℓ - algebraMap F _ E.a₁) * h1
  obtain ⟨a, b, hb, hab⟩ := (mem_placeAt_iff h ℓ).mp hℓ
  have hℓx : ℓ * (functionFieldX E.toAffine - algebraMap F _ x₀) =
      functionFieldY E.toAffine - algebraMap F _ (E.toAffine.negY x₀ y₀) := div_mul_cancel₀ _ hx
  have e : algebraMap _ E.toAffine.FunctionField
        ((mk E.toAffine Y - algebraMap F _ (E.toAffine.negY x₀ y₀)) * b) =
      algebraMap _ E.toAffine.FunctionField ((mk E.toAffine (C X) - algebraMap F _ x₀) * a) := by
    simp only [map_mul, map_sub, ← IsScalarTower.algebraMap_apply]
    change (functionFieldY E.toAffine - _) * _ = (functionFieldX E.toAffine - _) * _
    linear_combination (functionFieldX E.toAffine - algebraMap F _ x₀) * hab -
      algebraMap _ E.toAffine.FunctionField b * hℓx
  exact false_of_mul_eq_negY h hb (IsFractionRing.injective _ _ e)

/-- The place at `P`, pulled back along `τ_{-P}`, is the place at infinity. -/
theorem comap_placeAt_eq_placeAtInfinity (h : E.toAffine.Nonsingular x₀ y₀)
    (hQ : (E.toAffine⁄F).Nonsingular x₀ (E.toAffine.negY x₀ y₀)) :
    (placeAt h).comap (translateFunctionField E.toAffine (.some _ _ hQ) :
      E.toAffine.FunctionField →+* E.toAffine.FunctionField) = placeAtInfinity E := by
  refine eq_placeAtInfinity_of_notMem _ (fun c => ?_) ?_
  · change translateFunctionField E.toAffine (.some _ _ hQ) (algebraMap F _ c) ∈ placeAt h
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply F E.toAffine.CoordinateRing]
    exact algebraMap_mem_placeAt h _
  · change translateFunctionField E.toAffine (.some _ _ hQ) (algebraMap F[X] _ X) ∉ placeAt h
    rw [algebraMap_X_eq_functionFieldX]
    exact translateFunctionField_functionFieldX_notMem_placeAt h hQ

/-- **Translations move the place at a point to the place at infinity.** For an affine point `P`
of an elliptic curve `E` over an algebraically closed field `F`, some automorphism `τ` of `F(E)`
over `F` carries the place at `P` onto the place at infinity. -/
theorem exists_algEquiv_placeAt (h : E.toAffine.Nonsingular x₀ y₀) :
    ∃ τ : E.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField,
      ∀ f, τ f ∈ placeAtInfinity E ↔ f ∈ placeAt h := by
  exact ⟨_, symm_mem_iff_of_comap_eq _
    (comap_placeAt_eq_placeAtInfinity h (nonsingular_baseChange_negY h))⟩

end Singularity
