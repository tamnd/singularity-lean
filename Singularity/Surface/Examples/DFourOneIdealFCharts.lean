/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Examples.DFourOneIdealComponents

/-!
# The charts `s` and `x` of `W` along `F_j` in Proposition 2.5.2

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2(d).

Let `w : W ⟶ Spec A` be the blowup of Proposition 2.5.2, with the chart `s = Spec k[Y, R]` and
the chart `x = Spec k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)`. The component `F_j` meets the
chart `s` in the line `1 + ω^j Y = 0`, that is `Y = -ω^{2j}`, and the chart `x` in the line
`X_0 = 1 + ω^j X_1 = 0`, that is `X_0 = 0` and `X_1 = -ω^{2j}`. This file compares the two charts
on an open subset of `W` and restricts the comparison to these two lines, in the form needed to
glue them to a morphism from the projective line.

The open set `R ≠ 0` of the chart `s` maps to the chart `x` by `X_0 ↦ -(1 + Y^3) R^2`,
`X_1 ↦ Y` and `X_2 ↦ -1/R` (`chartOneHom`), and the two open immersions agree there as
morphisms, not only on points. Parametrize the line of the chart `s` by `R = t` and the line of
the chart `x` by `X_2 = -s`. Then the two parametrized lines agree on `Spec k[t, t⁻¹]`, the first
through the inclusion `k[t] → k[t, t⁻¹]` and the second through `s ↦ t⁻¹`.

## Main results

* `Singularity.DFourOneIdeal.away_comp_eq_of_isBlowup`: two charts of a blowup of `Spec A`
  compared by a ring map `θ : C₂ → (C₁)_r` over `A` agree as morphisms on `Spec (C₁)_r`.
* `Singularity.DFourOneIdeal.IsXChart.away_comp_eq`: the charts `s` and `x` agree on
  `Spec k[Y, R]_R`.
* `Singularity.DFourOneIdeal.fLineS`, `Singularity.DFourOneIdeal.fLineX`: the parametrizations
  `k[Y, R] → k[t]` and `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3) → k[s]` of the two lines of
  `F_j`.
* `Singularity.DFourOneIdeal.IsXChart.fLine_comp_eq`: the two parametrized lines agree on
  `Spec k[t, t⁻¹]`.

## Implementation notes

The universal property of the blowup cannot compare the two lines directly, since the pullback
of the blown up ideal to a line inside the exceptional divisor is zero and so is not invertible.
The comparison is made for the open charts, where `Spec k[Y, R]_R ⟶ Spec k[Y, R]` is flat, and is
then composed with the map `fLineLoc : k[Y, R]_R → k[t, t⁻¹]` that restricts it to the line.
-/

open AlgebraicGeometry CategoryTheory Ideal MvPolynomial Singularity.Algebra

universe u

namespace Singularity.DFourOneIdeal

/-! ### Comparing two charts of a blowup as morphisms -/

section Compare

variable {A : Type u} [CommRing A] {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {D : (Spec (CommRingCat.of A)).IdealSheafData}

/-- **Two charts of a blowup agree on an open set.** Let `j₁ : Spec C₁ ⟶ W` be an open chart of
the blowup `w` with `C₁` Noetherian and `j₁ ≫ w = Spec ψ₁`, and let `j₂ : Spec C₂ ⟶ W` be a
chart with `j₂ ≫ w = Spec ψ₂`. If `θ : C₂ → (C₁)_r` satisfies `θ ∘ ψ₂ = ψ₁`, then `j₁` and `j₂`
agree on `Spec (C₁)_r`, since the morphism `Spec (C₁)_r ⟶ W` through `j₁` is flat and so pulls
back the blown up ideal to an invertible ideal. -/
theorem away_comp_eq_of_isBlowup (hw : IsBlowup w D) {C₁ C₂ : Type u} [CommRing C₁]
    [IsNoetherianRing C₁] [CommRing C₂] {j₁ : Spec (CommRingCat.of C₁) ⟶ W} [IsOpenImmersion j₁]
    {j₂ : Spec (CommRingCat.of C₂) ⟶ W} {ψ₁ : A →+* C₁} {ψ₂ : A →+* C₂}
    (hj₁ : j₁ ≫ w = Spec.map (CommRingCat.ofHom ψ₁))
    (hj₂ : j₂ ≫ w = Spec.map (CommRingCat.ofHom ψ₂)) (r : C₁)
    (θ : C₂ →+* Localization.Away r)
    (hθ : (algebraMap C₁ (Localization.Away r)).comp ψ₁ = θ.comp ψ₂) :
    Spec.map (CommRingCat.ofHom (algebraMap C₁ (Localization.Away r))) ≫ j₁ =
      Spec.map (CommRingCat.ofHom θ) ≫ j₂ := by
  have : IsNoetherianRing (Localization.Away r) :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) _ inferInstance
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap C₁ (Localization.Away r)))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  refine hw.hom_ext
    (h₁ := Spec.map (CommRingCat.ofHom (algebraMap C₁ (Localization.Away r))) ≫ j₁)
    (h₂ := Spec.map (CommRingCat.ofHom θ) ≫ j₂) (hw.invertible.comp_of_flat _) ?_
  rw [Category.assoc, Category.assoc, hj₁, hj₂, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hθ]

end Compare

/-! ### The lines of `F_j` on the charts `s` and `x` -/

section Lines

variable {k : Type u} [Field k] (ω : k)

local notation "mk₁" => Ideal.Quotient.mk (span {chartOnePoly k})

variable (k) in
/-- The ring `k[t, t⁻¹]`, the localization of `k[t]` at `t`. -/
abbrev LocT : Type u := Localization.Away (Polynomial.X : Polynomial k)

/-- The line `Y = -ω^{2j}` of the chart `s`, parametrized by `R = t`: the map `k[Y, R] → k[t]`
with `Y ↦ -ω^{2j}` and `R ↦ t`. -/
noncomputable def fLineS (j : Fin 3) : MvPolynomial (Fin 2) k →+* Polynomial k :=
  eval₂Hom Polynomial.C ![Polynomial.C (-ω ^ (2 * (j : ℕ))), Polynomial.X]

variable {ω}

/-- The line `X_0 = 0`, `X_1 = -ω^{2j}` of the chart `x`, parametrized by `X_2 = -s`: the map
`k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3) → k[s]` with `X_0 ↦ 0`, `X_1 ↦ -ω^{2j}` and
`X_2 ↦ -s`. -/
noncomputable def fLineX (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3) : ChartOne k →+* Polynomial k :=
  (Polynomial.aeval (-Polynomial.X : Polynomial k)).toRingHom.comp
    (chartOneRoot k _ (neg_omega_pow_cube hω j))

theorem algebraMap_C_eq (c : k) :
    algebraMap (Polynomial k) (LocT k) (Polynomial.C c) = algebraMap k (LocT k) c :=
  (IsScalarTower.algebraMap_apply k (Polynomial k) (LocT k) c).symm

theorem fLineS_X_one (j : Fin 3) : fLineS ω j (X 1) = Polynomial.X := by
  simp [fLineS]

variable (ω) in
/-- The restriction `k[Y, R]_R → k[t, t⁻¹]` of `fLineS` to the open set `R ≠ 0`. -/
noncomputable def fLineLoc (j : Fin 3) : LocR k →+* LocT k :=
  IsLocalization.Away.lift (X 1 : MvPolynomial (Fin 2) k)
    (g := (algebraMap (Polynomial k) (LocT k)).comp (fLineS ω j)) (by
      rw [RingHom.comp_apply, fLineS_X_one]
      exact IsLocalization.Away.algebraMap_isUnit _)

theorem fLineLoc_algebraMap (j : Fin 3) (a : MvPolynomial (Fin 2) k) :
    fLineLoc ω j (algebraMap _ (LocR k) a) = algebraMap _ (LocT k) (fLineS ω j a) :=
  IsLocalization.Away.lift_eq _ _ a

theorem fLineLoc_comp_algebraMap (j : Fin 3) :
    (fLineLoc ω j).comp (algebraMap _ (LocR k)) = (algebraMap _ (LocT k)).comp (fLineS ω j) :=
  IsLocalization.Away.lift_comp _ _

theorem fLineLoc_invSelf (j : Fin 3) :
    fLineLoc ω j (IsLocalization.Away.invSelf (X 1 : MvPolynomial (Fin 2) k)) =
      IsLocalization.Away.invSelf (S := LocT k) (Polynomial.X : Polynomial k) := by
  have h1 := congrArg (fLineLoc ω j)
    (IsLocalization.Away.mul_invSelf (S := LocR k) (X 1 : MvPolynomial (Fin 2) k))
  rw [map_mul, map_one, fLineLoc_algebraMap, fLineS_X_one] at h1
  have h2 := IsLocalization.Away.mul_invSelf (S := LocT k) (Polynomial.X : Polynomial k)
  linear_combination IsLocalization.Away.invSelf (S := LocT k) (Polynomial.X : Polynomial k) * h1 -
    fLineLoc ω j (IsLocalization.Away.invSelf (X 1 : MvPolynomial (Fin 2) k)) * h2

/-- On `R ≠ 0` the parametrized line of the chart `s`, followed by `chartOneHom`, is the
parametrized line of the chart `x` followed by `s ↦ t⁻¹`. -/
theorem fLineLoc_comp_chartOneHom (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3) :
    (fLineLoc ω j).comp (chartOneHom k) =
      (Polynomial.aeval (IsLocalization.Away.invSelf (S := LocT k)
        (Polynomial.X : Polynomial k))).toRingHom.comp (fLineX hω j) := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_))
  · simp [chartOneHom, chartOneEval, fLineLoc_algebraMap, fLineS, fLineX, chartOneRoot,
      algebraMap_C_eq]
  · fin_cases i
    · have hc : (-Polynomial.C ω ^ (2 * (j : ℕ))) ^ 3 = -1 := by
        rw [← map_pow, ← Polynomial.C_neg, ← map_pow, neg_omega_pow_cube hω j, Polynomial.C_neg,
          Polynomial.C_1]
      have e : fLineS ω j (sX k) = 0 := by
        simp only [fLineS, sX, map_neg, map_mul, map_add, map_one, map_pow, eval₂Hom_X',
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (-(Polynomial.X ^ 2 : Polynomial k)) * hc
      change fLineLoc ω j (chartOneHom k (mk₁ (X 0))) =
        Polynomial.aeval _ (fLineX hω j (mk₁ (X 0)))
      rw [chartOneHom_X_zero, fLineLoc_algebraMap, e, map_zero]
      simp [fLineX, chartOneRoot]
    · simp [chartOneHom, chartOneEval, fLineLoc_algebraMap, fLineS, fLineX, chartOneRoot,
        algebraMap_C_eq]
    · simp [chartOneHom, chartOneEval, fLineLoc_invSelf, fLineX, chartOneRoot]

end Lines

/-! ### The two lines of `F_j` agree on the overlap -/

section Glue

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {D : (Spec (CommRingCat.of A)).IdealSheafData}
  {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W} {ψ : A →+* MvPolynomial (Fin 2) k}
  {j' : Spec (CommRingCat.of (ChartOne k)) ⟶ W} {ψ' : A →+* ChartOne k}

/-- **The charts `s` and `x` agree on `R ≠ 0`.** The chart `s` restricted to `Spec k[Y, R]_R` is
the chart `x` composed with `Spec` of `chartOneHom`, as morphisms to `W`. -/
theorem IsXChart.away_comp_eq (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (h' : IsXChart w x y z j' ψ') (h : IsSChart w x y z js ψ) :
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) (LocR k))) ≫ js =
      Spec.map (CommRingCat.ofHom (chartOneHom k)) ≫ j' := by
  have := h.isOpenImmersion
  exact away_comp_eq_of_isBlowup hw h.comp_eq h'.comp_eq (X 1) (chartOneHom k)
    (h'.comp_chartOneHom hP h)

/-- **The two lines of `F_j` agree on the overlap.** The line `Y = -ω^{2j}` of the chart `s`,
parametrized by `R = t`, and the line `X_0 = 0`, `X_1 = -ω^{2j}` of the chart `x`, parametrized
by `X_2 = -s`, agree on `Spec k[t, t⁻¹]`, the first through `k[t] → k[t, t⁻¹]` and the second
through `s ↦ t⁻¹`. -/
theorem IsXChart.fLine_comp_eq (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h' : IsXChart w x y z j' ψ') (h : IsSChart w x y z js ψ)
    (j : Fin 3) :
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (LocT k))) ≫
        Spec.map (CommRingCat.ofHom (fLineS ω j)) ≫ js =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (IsLocalization.Away.invSelf (S := LocT k)
          (Polynomial.X : Polynomial k))).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (fLineX hω j)) ≫ j' := by
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← fLineLoc_comp_algebraMap, ← fLineLoc_comp_chartOneHom hω,
    CommRingCat.ofHom_comp (algebraMap _ (LocR k)) (fLineLoc ω j),
    CommRingCat.ofHom_comp (chartOneHom k) (fLineLoc ω j), Spec.map_comp_assoc,
    Spec.map_comp_assoc, h'.away_comp_eq hw hP h]

end Glue

end Singularity.DFourOneIdeal
