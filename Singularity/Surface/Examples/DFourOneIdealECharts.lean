/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Examples.DFourOneIdealFCharts

/-!
# The two charts `s` of `W` along `Ẽ` in Proposition 2.5.2

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2(c).

Let `w : W ⟶ Spec A` be the blowup of Proposition 2.5.2. It has a chart `s = Spec k[Y, R]` in the
orientation `(x, y)`, with `x ↦ -(1 + Y^3) R^2` and `y ↦ -(1 + Y^3) R^2 Y`, and a chart
`s' = Spec k[Y', R']` in the orientation `(y, x)`. On `Y ≠ 0` they are related by `Y' = 1/Y` and
`R' = Y^2 R` (`swapHom`). The reduced exceptional curve `Ẽ` meets both charts in the line
`R = 0` (`IsSChart.swap_apply_primeE_eq`). This file restricts the comparison of the two charts
to these two lines, in the form needed to glue them to a morphism from the projective line.

Parametrize the line `R = 0` of the chart `s` by `Y = t` and the line `R' = 0` of the chart `s'`
by `Y' = u`. The two parametrized lines agree on `Spec k[t, t⁻¹]`, the first through the
inclusion `k[t] → k[t, t⁻¹]` and the second through `u ↦ t⁻¹`.

## Main results

* `Singularity.DFourOneIdeal.eLine`: the parametrization `k[Y, R] → k[t]` of the line `R = 0`.
* `Singularity.DFourOneIdeal.IsSChart.away_comp_eq`: the charts `s` and `s'` agree on
  `Spec k[Y, R]_Y`.
* `Singularity.DFourOneIdeal.IsSChart.eLine_comp_eq`: the two parametrized lines of `Ẽ` agree on
  `Spec k[t, t⁻¹]`.

## Implementation notes

As for `F_j` (`Singularity.DFourOneIdeal.IsXChart.fLine_comp_eq`), the universal property of the
blowup cannot compare the two lines directly, since the pullback of the blown up ideal to `Ẽ` is
zero. The comparison is made for the open charts on `Spec k[Y, R]_Y` with
`Singularity.DFourOneIdeal.away_comp_eq_of_isBlowup`, and is then composed with the map
`eLineLoc : k[Y, R]_Y → k[t, t⁻¹]` that restricts it to the line.
-/

open AlgebraicGeometry CategoryTheory Ideal MvPolynomial Singularity.Algebra

universe u

namespace Singularity.DFourOneIdeal

/-! ### The line `R = 0` of the chart `s` -/

section Line

variable (k : Type u) [Field k]

/-- The line `R = 0` of the chart `s`, parametrized by `Y = t`: the map `k[Y, R] → k[t]` with
`Y ↦ t` and `R ↦ 0`. -/
noncomputable def eLine : MvPolynomial (Fin 2) k →+* Polynomial k :=
  eval₂Hom Polynomial.C ![Polynomial.X, 0]

theorem eLine_X_zero : eLine k (X 0) = Polynomial.X := by
  simp [eLine]

/-- The restriction `k[Y, R]_Y → k[t, t⁻¹]` of `eLine` to the open set `Y ≠ 0`. -/
noncomputable def eLineLoc : LocY k →+* LocT k :=
  IsLocalization.Away.lift (X 0 : MvPolynomial (Fin 2) k)
    (g := (algebraMap (Polynomial k) (LocT k)).comp (eLine k)) (by
      rw [RingHom.comp_apply, eLine_X_zero]
      exact IsLocalization.Away.algebraMap_isUnit _)

variable {k}

theorem eLineLoc_algebraMap (a : MvPolynomial (Fin 2) k) :
    eLineLoc k (algebraMap _ (LocY k) a) = algebraMap _ (LocT k) (eLine k a) :=
  IsLocalization.Away.lift_eq _ _ a

variable (k) in
theorem eLineLoc_comp_algebraMap :
    (eLineLoc k).comp (algebraMap _ (LocY k)) = (algebraMap _ (LocT k)).comp (eLine k) :=
  IsLocalization.Away.lift_comp _ _

theorem eLineLoc_invSelf :
    eLineLoc k (IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 2) k)) =
      IsLocalization.Away.invSelf (S := LocT k) (Polynomial.X : Polynomial k) := by
  have h1 := congrArg (eLineLoc k)
    (IsLocalization.Away.mul_invSelf (S := LocY k) (X 0 : MvPolynomial (Fin 2) k))
  rw [map_mul, map_one, eLineLoc_algebraMap, eLine_X_zero] at h1
  have h2 := IsLocalization.Away.mul_invSelf (S := LocT k) (Polynomial.X : Polynomial k)
  linear_combination IsLocalization.Away.invSelf (S := LocT k) (Polynomial.X : Polynomial k) * h1 -
    eLineLoc k (IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 2) k)) * h2

variable (k) in
/-- On `Y ≠ 0` the parametrized line of the chart `s`, followed by `swapHom`, is the parametrized
line of the chart `s'` followed by `u ↦ t⁻¹`. -/
theorem eLineLoc_comp_swapHom :
    (eLineLoc k).comp (swapHom k) =
      (Polynomial.aeval (IsLocalization.Away.invSelf (S := LocT k)
        (Polynomial.X : Polynomial k))).toRingHom.comp (eLine k) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp [swapHom, eLineLoc_algebraMap, eLine, algebraMap_C_eq]
  · fin_cases i
    · simp [swapHom, eLineLoc_invSelf, eLine]
    · simp [swapHom, eLineLoc_algebraMap, eLine]

end Line

/-! ### The two lines of `Ẽ` agree on the overlap -/

section Glue

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {D : (Spec (CommRingCat.of A)).IdealSheafData}
  {js js' : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
  {ψ ψ' : A →+* MvPolynomial (Fin 2) k}

/-- **The charts `s` and `s'` agree on `Y ≠ 0`.** The chart `s` in the orientation `(x, y)`
restricted to `Spec k[Y, R]_Y` is the chart `s'` in the orientation `(y, x)` composed with `Spec`
of `swapHom`, as morphisms to `W`. -/
theorem IsSChart.away_comp_eq (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') :
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) (LocY k))) ≫ js =
      Spec.map (CommRingCat.ofHom (swapHom k)) ≫ js' := by
  have := h.isOpenImmersion
  exact away_comp_eq_of_isBlowup hw h.comp_eq h'.comp_eq (X 0) (swapHom k)
    (h.comp_swapHom hP h')

/-- **The two lines of `Ẽ` agree on the overlap.** The line `R = 0` of the chart `s`,
parametrized by `Y = t`, and the line `R' = 0` of the chart `s'`, parametrized by `Y' = u`, agree
on `Spec k[t, t⁻¹]`, the first through `k[t] → k[t, t⁻¹]` and the second through `u ↦ t⁻¹`. -/
theorem IsSChart.eLine_comp_eq (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') :
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (LocT k))) ≫
        Spec.map (CommRingCat.ofHom (eLine k)) ≫ js =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (IsLocalization.Away.invSelf (S := LocT k)
          (Polynomial.X : Polynomial k))).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (eLine k)) ≫ js' := by
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← eLineLoc_comp_algebraMap, ← eLineLoc_comp_swapHom,
    CommRingCat.ofHom_comp (algebraMap _ (LocY k)) (eLineLoc k),
    CommRingCat.ofHom_comp (swapHom k) (eLineLoc k), Spec.map_comp_assoc,
    Spec.map_comp_assoc, h.away_comp_eq hw hP h']

end Glue

end Singularity.DFourOneIdeal
