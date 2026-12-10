/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Singularity.AllFields.AutFixedField

/-!
# Translations of the function field of an elliptic curve

For Proposition 23.3.5 of Volume 10 of the handbook (map node SG0V10230H). Let `W` be an elliptic curve over an algebraically closed field `F`, with function field `F(W)`. The class `(x, y)` of `(X, Y)` is a point `G` of `W` over `F(W)`, the generic point. For a point `P` of `W` over `F`, the sum `G + P` in the group law of Mathlib has coordinates `(u, v)` in `F(W)`, and `X ↦ u`, `Y ↦ v` defines an endomorphism `τ_P` of `F(W)` over `F`: the pullback of functions along the translation by `P`. The translation by `-P` gives its inverse, so `τ_P` is an automorphism of `F(W)` over `F`. The proof of the proposition uses it in place of the translations of Appendix A.6.9(f), which are automorphisms of the projective curve.

The endomorphism `X ↦ u`, `Y ↦ v` of the coordinate ring `F[W]` is injective, since `u` is transcendental over `F`: its kernel meets `F[X]` in zero, and `F[W]` is finite over `F[X]`.

## Main definitions

* `functionFieldX`, `functionFieldY`: the classes of `X` and `Y` in `F(W)`.
* `genericPoint`: the point `(x, y)` of `W` over `F(W)`.
* `translateFunctionField P`: the automorphism `τ_P` of `F(W)` over `F`.

## Main results

* `translateFunctionField_functionFieldX`, `translateFunctionField_functionFieldY`: `τ_P` sends `x` and `y` to the coordinates of `G + P`.
* `map_translateFunctionField_genericPoint`: `τ_P` carries the generic point `G` to `G + P`.
-/

open Polynomial WeierstrassCurve.Affine

noncomputable section

open scoped Classical

namespace Singularity

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- The class of `X` in the function field `F(W)`. -/
def functionFieldX : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C X))

/-- The class of `Y` in the function field `F(W)`. -/
def functionFieldY : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W X)

theorem algebraMap_mk_C_C (a : F) :
    algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W (C (C a))) =
      algebraMap F W.FunctionField a := by
  rw [IsScalarTower.algebraMap_apply F W.CoordinateRing W.FunctionField]
  rfl

/-- The point `(x, y)` of `W` over `F(W)` satisfies the Weierstrass equation. -/
theorem equation_functionFieldXY :
    (W⁄W.FunctionField).Equation (functionFieldX W) (functionFieldY W) := by
  have h : algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W
      (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X - C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆))) =
      0 := by
    rw [← map_zero (algebraMap W.CoordinateRing W.FunctionField)]
    exact congrArg _ AdjoinRoot.mk_self
  simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, map_sub,
    map_add, map_mul, map_pow, algebraMap_mk_C_C] at h
  rw [equation_iff]
  simp only [functionFieldX, functionFieldY, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆]
  linear_combination h

/-- The class of `X` is not a constant. -/
theorem functionFieldX_not_mem_range :
    functionFieldX W ∉ Set.range (algebraMap F W.FunctionField) := by
  rintro ⟨c, hc⟩
  apply CoordinateRing.XClass_ne_zero (W' := W) c
  apply IsFractionRing.injective W.CoordinateRing W.FunctionField
  simp only [CoordinateRing.XClass, Polynomial.C_sub, map_sub, map_zero, algebraMap_mk_C_C]
  rw [← functionFieldX, hc, sub_self]

/-- An elliptic curve stays elliptic after a base change. -/
instance isElliptic_baseChange [W.IsElliptic] (L : Type*) [Field L] [Algebra F L] :
    (W⁄L).IsElliptic :=
  inferInstanceAs (WeierstrassCurve.map W (algebraMap F L)).IsElliptic

/-- Over an algebraically closed field every `x` is the `x`-coordinate of a point. -/
theorem exists_equation [IsAlgClosed F] (c : F) : ∃ d, (W⁄F).Equation c d := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 2 + C ((W⁄F).a₁ * c + (W⁄F).a₃) * X +
      C (-(c ^ 3 + (W⁄F).a₂ * c ^ 2 + (W⁄F).a₄ * c + (W⁄F).a₆)))
    (by rw [degree_quadratic one_ne_zero]; norm_num)
  refine ⟨d, (equation_iff _ _).mpr ?_⟩
  simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hd
  linear_combination hd

/-- The homomorphism `F[W] → L` over `F` that sends `X` and `Y` to a solution `(u, v)` of the
Weierstrass equation over `L`. -/
def evalAlgHom {L : Type*} [Field L] [Algebra F L] {u v : L} (h : (W⁄L).Equation u v) :
    W.CoordinateRing →ₐ[F] L :=
  AdjoinRoot.liftAlgHom W.polynomial (Polynomial.aeval u) v (by
    rw [equation_iff] at h
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
    simp only [WeierstrassCurve.Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow,
      eval₂_X, eval₂_C, RingHom.coe_coe, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination h)

section EvalAlgHom

variable {L : Type*} [Field L] [Algebra F L] {u v : L} (h : (W⁄L).Equation u v)

theorem evalAlgHom_mk_C_X : evalAlgHom W h (CoordinateRing.mk W (C X)) = u := by
  simp [evalAlgHom]

theorem evalAlgHom_mk_X : evalAlgHom W h (CoordinateRing.mk W X) = v := by
  simp [evalAlgHom]

/-- If `u` is transcendental over `F`, then `X ↦ u`, `Y ↦ v` is injective on `F[W]`: its kernel
meets `F[X]` in zero, and `F[W]` is finite over `F[X]`. -/
theorem evalAlgHom_injective (hu : Transcendental F u) : Function.Injective (evalAlgHom W h) := by
  have : Module.Finite F[X] W.CoordinateRing := .of_basis (CoordinateRing.basis W)
  have hk : (RingHom.ker (evalAlgHom W h)).under F[X] = ⊥ := by
    refine eq_bot_iff.mpr fun p hp ↦ ?_
    have hp' : aeval u p = 0 := by
      simpa [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, AdjoinRoot.algebraMap_eq,
        evalAlgHom] using hp
    exact (Ideal.mem_bot).mpr ((transcendental_iff_injective.mp hu).eq_iff' (map_zero _) |>.mp hp')
  have hb := Ideal.eq_bot_of_under_eq_bot hk
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
  have : a ∈ RingHom.ker (evalAlgHom W h) := RingHom.mem_ker.mpr ha
  rwa [hb, Ideal.mem_bot] at this

end EvalAlgHom

/-- Two endomorphisms of `F(W)` over `F` that agree on `x` and `y` are equal. -/
theorem algHom_ext_functionField {φ ψ : W.FunctionField →ₐ[F] W.FunctionField}
    (hx : φ (functionFieldX W) = ψ (functionFieldX W))
    (hy : φ (functionFieldY W) = ψ (functionFieldY W)) : φ = ψ := by
  have h : φ.comp (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField) =
      ψ.comp (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField) := by
    refine AdjoinRoot.algHom_ext' (Polynomial.algHom_ext ?_) hy
    exact hx
  exact AlgHom.toRingHom_injective
    (IsFractionRing.ringHom_ext (A := W.CoordinateRing) fun a ↦ congr($h a))

variable [W.IsElliptic]

/-- The generic point `(x, y)` of `W` over `F(W)`. -/
def genericPoint : (W⁄W.FunctionField).Point :=
  .some _ _ (equation_iff_nonsingular.mp (equation_functionFieldXY W))

/-- The generic point is not the base change of a point over `F`. -/
theorem genericPoint_ne_baseChange (Q : (W⁄F).Point) :
    genericPoint W ≠ Point.baseChange (W' := W) F W.FunctionField Q := by
  cases Q with
  | zero => exact Point.some_ne_zero _
  | some a b h =>
    intro hG
    rw [genericPoint, Point.map_some, Point.some.injEq] at hG
    exact functionFieldX_not_mem_range W ⟨a, hG.1.symm⟩

section Coordinates

variable {L : Type*} [Field L] {V : WeierstrassCurve.Affine L}

/-- The `x`-coordinate of a point, taken to be `0` at the point at infinity. -/
def pointX : V.Point → L
  | .zero => 0
  | .some x _ _ => x

/-- The `y`-coordinate of a point, taken to be `0` at the point at infinity. -/
def pointY : V.Point → L
  | .zero => 0
  | .some _ y _ => y

theorem nonsingular_pointX {P : V.Point} (hP : P ≠ 0) : V.Nonsingular (pointX P) (pointY P) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact h

theorem eq_some_pointX {P : V.Point} (hP : P ≠ 0) : P = .some _ _ (nonsingular_pointX hP) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => rfl

end Coordinates

/-- The sum `G + P` of the generic point and the base change of a point `P` over `F`. -/
def translatePoint (P : (W⁄F).Point) : (W⁄W.FunctionField).Point :=
  genericPoint W + Point.baseChange (W' := W) F W.FunctionField P

theorem translatePoint_ne_zero (P : (W⁄F).Point) : translatePoint W P ≠ 0 := by
  intro h
  apply genericPoint_ne_baseChange W (-P)
  rw [map_neg]
  exact add_eq_zero_iff_eq_neg.mp h

/-- The `x`-coordinate of `G + P` is not a constant. -/
theorem pointX_translatePoint_not_mem_range [IsAlgClosed F] (P : (W⁄F).Point) :
    pointX (translatePoint W P) ∉ Set.range (algebraMap F W.FunctionField) := by
  rintro ⟨c, hc⟩
  obtain ⟨d, hd⟩ := exists_equation W c
  let Q : (W⁄F).Point := .some c d (equation_iff_nonsingular.mp hd)
  have hx : (translatePoint W P).xRep = (Point.baseChange (W' := W) F W.FunctionField Q).xRep := by
    rw [eq_some_pointX (translatePoint_ne_zero W P)]
    simp [Q, Point.map_some, hc]
  have hG (R : (W⁄F).Point) (hR : translatePoint W P = Point.baseChange (W' := W) F _ R) :
      genericPoint W = Point.baseChange (W' := W) F W.FunctionField (R - P) := by
    rw [map_sub, ← hR, translatePoint, add_sub_cancel_right]
  rcases Point.xRep_eq_xRep_iff.mp hx with h | h
  · exact genericPoint_ne_baseChange W _ (hG Q h)
  · exact genericPoint_ne_baseChange W _ (hG (-Q) (by rw [h, map_neg]))

theorem equation_translatePoint (P : (W⁄F).Point) :
    (W⁄W.FunctionField).Equation (pointX (translatePoint W P)) (pointY (translatePoint W P)) :=
  (nonsingular_pointX (translatePoint_ne_zero W P)).1

variable [IsAlgClosed F]

/-- The endomorphism `X ↦ u`, `Y ↦ v` of `F(W)` over `F`, for `(u, v)` the coordinates of
`G + P`. -/
def translateAlgHom (P : (W⁄F).Point) : W.FunctionField →ₐ[F] W.FunctionField :=
  IsFractionRing.liftAlgHom (evalAlgHom_injective W (equation_translatePoint W P)
    (transcendental_of_not_mem_range (pointX_translatePoint_not_mem_range W P)))

theorem translateAlgHom_algebraMap (P : (W⁄F).Point) (a : W.CoordinateRing) :
    translateAlgHom W P (algebraMap W.CoordinateRing W.FunctionField a) =
      evalAlgHom W (equation_translatePoint W P) a := by
  simp [translateAlgHom]

theorem translateAlgHom_functionFieldX (P : (W⁄F).Point) :
    translateAlgHom W P (functionFieldX W) = pointX (translatePoint W P) := by
  rw [functionFieldX, translateAlgHom_algebraMap, evalAlgHom_mk_C_X]

theorem translateAlgHom_functionFieldY (P : (W⁄F).Point) :
    translateAlgHom W P (functionFieldY W) = pointY (translatePoint W P) := by
  rw [functionFieldY, translateAlgHom_algebraMap, evalAlgHom_mk_X]

theorem map_translateAlgHom_genericPoint (P : (W⁄F).Point) :
    Point.map (W' := W) (translateAlgHom W P) (genericPoint W) = translatePoint W P := by
  rw [genericPoint, Point.map_some, eq_some_pointX (translatePoint_ne_zero W P)]
  simp only [translateAlgHom_functionFieldX, translateAlgHom_functionFieldY]

/-- The translation by `-P` undoes the translation by `P`. -/
theorem translateAlgHom_neg_comp (P : (W⁄F).Point) :
    (translateAlgHom W (-P)).comp (translateAlgHom W P) = AlgHom.id F W.FunctionField := by
  have hG : Point.map (W' := W) ((translateAlgHom W (-P)).comp (translateAlgHom W P))
      (genericPoint W) = genericPoint W := by
    rw [← Point.map_map, map_translateAlgHom_genericPoint, translatePoint, map_add,
      map_translateAlgHom_genericPoint, Point.map_baseChange, translatePoint, map_neg,
      neg_add_cancel_right]
  rw [genericPoint, Point.map_some, Point.some.injEq] at hG
  exact algHom_ext_functionField W hG.1 hG.2

/-- The automorphism `τ_P` of `F(W)` over `F`: the pullback of functions along the translation
`Q ↦ Q + P`. -/
def translateFunctionField (P : (W⁄F).Point) : W.FunctionField ≃ₐ[F] W.FunctionField :=
  AlgEquiv.ofAlgHom (translateAlgHom W P) (translateAlgHom W (-P))
    (by simpa only [neg_neg] using translateAlgHom_neg_comp W (-P))
    (translateAlgHom_neg_comp W P)

theorem translateFunctionField_functionFieldX (P : (W⁄F).Point) :
    translateFunctionField W P (functionFieldX W) = pointX (translatePoint W P) :=
  translateAlgHom_functionFieldX W P

theorem translateFunctionField_functionFieldY (P : (W⁄F).Point) :
    translateFunctionField W P (functionFieldY W) = pointY (translatePoint W P) :=
  translateAlgHom_functionFieldY W P

/-- `τ_P` carries the generic point `G` to `G + P`. -/
theorem map_translateFunctionField_genericPoint (P : (W⁄F).Point) :
    Point.map (W' := W) (translateFunctionField W P : W.FunctionField →ₐ[F] W.FunctionField)
      (genericPoint W) = translatePoint W P :=
  map_translateAlgHom_genericPoint W P

end Singularity
