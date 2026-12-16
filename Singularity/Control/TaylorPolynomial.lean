/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.Refinement

/-!
# Taylor coefficients on a local ring of a polynomial ring

Let `R` be a local ring with a log chart `C` and a log Taylor map `τ`, and let `R'` be the localization of `R[X_v : v ∈ n]` at a prime. Suppose `R'` has a log chart `C'` with the lifting property, a log Taylor map `τ'`, and monomials that are the images of the products `e^c G` of a monomial `e^c` of `C` and a monomial `G` in the `X_v` (as for the chart of `LogChart.exists_logChart_localization_mvPolynomial`). This file shows that `x G ∈ J` gives `τ(x)_m G ∈ Tc_{R'}(J)` for every coefficient `τ(x)_m`, for `x ∈ R`, a monomial `G` and an ideal `J` of `R'` (`coeff_mul_mem_taylorCoeffIdeal`). This is the Taylor coefficient part of (C) in the plan of the control form of P2 (#1432): for `Ξ = ∑_i Ξ_i 𝒪 t^i`, `Tc(Ξ_i) t^i ⊆ Tc(Ξ)`.

## The proof

The map `R[X] → R'[[N]]` that applies `τ` to the coefficients and keeps the `X_v` extends to `R'`, since a series whose constant coefficient is a unit is a unit (`taylorPolyExt`). It sends `e^c G` to `e^c G ∏ (1 + X_i)^(c_i)`, so by the lifting property of `R'` its coefficients at an element of `J` lie in `Tc_{R'}(J)` (`coeff_mem_map_taylorCoeffIdeal`, as in `map_taylorCoeffIdeal_le`).

## Main definitions

* `polyTaylor τ R'`: the map `R[X] → R'[[N]]`, `x ↦ τ(x)` on `R` and `X_v ↦ X_v`.
* `taylorPolyExt n R' hτ`: its extension to `R'`.

## Main results

* `taylorCoeffIdeal_mul_le`, `taylorCoeffIdeal_pow_le`: `Tc(I J) ⊆ Tc(I) Tc(J)` and `Tc(J^n) ⊆ Tc(J)^n`.
* `coeff_mul_mem_taylorCoeffIdeal`: `x G ∈ J` gives `τ(x)_m G ∈ Tc_{R'}(J)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries IsLocalRing

universe u

namespace Singularity

section Mul

open scoped Pointwise

variable {R σ : Type*} [CommRing R] (τ : R →+* MvPowerSeries σ R)

/-- `Tc(I J) ⊆ Tc(I) Tc(J)`: a coefficient of `τ(f g)` is a sum of products of coefficients of `τ(f)` and `τ(g)`. -/
theorem taylorCoeffIdeal_mul_le (I J : Ideal R) :
    taylorCoeffIdeal τ (I * J) ≤ taylorCoeffIdeal τ I * taylorCoeffIdeal τ J := by
  classical
  have h : I * J = Ideal.span ((I : Set R) * (J : Set R)) := Submodule.mul_eq_span_mul_set I J
  rw [h, taylorCoeffIdeal_eq_span_generators, Ideal.span_le]
  rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, n, rfl⟩
  rw [map_mul, coeff_mul]
  exact Ideal.sum_mem _ fun d _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨f, hf, d.1, rfl⟩)
    (Ideal.subset_span ⟨g, hg, d.2, rfl⟩)

/-- `Tc(J^n) ⊆ Tc(J)^n`. -/
theorem taylorCoeffIdeal_pow_le (J : Ideal R) (n : ℕ) :
    taylorCoeffIdeal τ (J ^ n) ≤ taylorCoeffIdeal τ J ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top]; exact le_top
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (taylorCoeffIdeal_mul_le τ _ _).trans (Ideal.mul_mono ih le_rfl)

end Mul

variable {R : Type u} [CommRing R] [IsLocalRing R] {P : Ideal R} {C : LogChart R P} {s : ℕ}
  {b : Fin s → R} (τ : R →+* MvPowerSeries (C.TaylorVars s) R) {n : Type*}
  (R' : Type u) [CommRing R'] [Algebra (MvPolynomial n R) R']

/-- The map `R[X] → R'[[N]]` that applies `τ` to the coefficients and keeps the variables `X_v`. -/
noncomputable def polyTaylor : MvPolynomial n R →+* MvPowerSeries (C.TaylorVars s) R' :=
  MvPolynomial.eval₂Hom
    ((MvPowerSeries.map ((algebraMap (MvPolynomial n R) R').comp MvPolynomial.C)).comp τ)
    fun j => MvPowerSeries.C (algebraMap (MvPolynomial n R) R' (MvPolynomial.X j))

variable {τ R'}

theorem polyTaylor_C (x : R) :
    polyTaylor τ R' (MvPolynomial.C x : MvPolynomial n R) =
      MvPowerSeries.map ((algebraMap (MvPolynomial n R) R').comp MvPolynomial.C) (τ x) :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- The map fixes the monomials in the variables. -/
theorem polyTaylor_of_mem_closure {G : MvPolynomial n R}
    (hG : G ∈ Submonoid.closure (Set.range MvPolynomial.X)) :
    polyTaylor τ R' G = MvPowerSeries.C (algebraMap (MvPolynomial n R) R' G) := by
  induction hG using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    exact MvPolynomial.eval₂Hom_X' _ _ _
  | one => rw [map_one, map_one, map_one]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, map_mul, hx, hy]

theorem polyTaylor_C_mul (x : R) {G : MvPolynomial n R}
    (hG : G ∈ Submonoid.closure (Set.range MvPolynomial.X)) :
    polyTaylor τ R' (MvPolynomial.C x * G) =
      MvPowerSeries.map ((algebraMap (MvPolynomial n R) R').comp MvPolynomial.C) (τ x) *
        MvPowerSeries.C (algebraMap (MvPolynomial n R) R' G) := by
  rw [map_mul, polyTaylor_C, polyTaylor_of_mem_closure hG]

variable (hτ : IsLogTaylorMap C b τ)
include hτ

theorem constantCoeff_polyTaylor (F : MvPolynomial n R) :
    constantCoeff (polyTaylor τ R' F) = algebraMap (MvPolynomial n R) R' F := by
  have h : (constantCoeff.comp (polyTaylor τ R')) = algebraMap (MvPolynomial n R) R' :=
    MvPolynomial.ringHom_ext (fun x => by
      rw [RingHom.comp_apply, polyTaylor_C, constantCoeff_map, hτ.constantCoeff_eq]
      rfl) fun j => by
      rw [RingHom.comp_apply]
      exact (congrArg constantCoeff (MvPolynomial.eval₂Hom_X' _ _ j)).trans (constantCoeff_C _)
  exact DFunLike.congr_fun h F

/-- The map on monomials: `e^c G ↦ e^c G ∏ (1 + X_i)^(c_i)`. -/
theorem polyTaylor_mono (c : C.monoid) {G : MvPolynomial n R}
    (hG : G ∈ Submonoid.closure (Set.range MvPolynomial.X)) :
    polyTaylor τ R' (MvPolynomial.C (C.mono c) * G) =
      MvPowerSeries.C (algebraMap (MvPolynomial n R) R' (MvPolynomial.C (C.mono c) * G)) *
        ((monoUnit Sum.inl (c : Fin C.rank → ℤ) : (MvPowerSeries (C.TaylorVars s) R')ˣ) :
          MvPowerSeries (C.TaylorVars s) R') := by
  rw [polyTaylor_C_mul _ hG, hτ.map_mono_eq, map_mul, map_C, map_monoUnit, map_mul, map_mul]
  rw [RingHom.comp_apply]
  ring

variable [IsLocalRing R']
  [IsLocalization.AtPrime R' ((maximalIdeal R').comap (algebraMap (MvPolynomial n R) R'))]

variable (n R') in
/-- The extension `R' → R'[[N]]` of `polyTaylor τ R'` to the localization `R'` of `R[X]`. -/
noncomputable def taylorPolyExt : R' →+* MvPowerSeries (C.TaylorVars s) R' :=
  IsLocalization.lift
    (M := ((maximalIdeal R').comap (algebraMap (MvPolynomial n R) R')).primeCompl)
    (g := polyTaylor τ R') fun y => isUnit_of_isUnit_constantCoeff (by
      rw [constantCoeff_polyTaylor hτ]
      exact IsLocalization.map_units R' y)

theorem taylorPolyExt_algebraMap (F : MvPolynomial n R) :
    taylorPolyExt n R' hτ (algebraMap (MvPolynomial n R) R' F) = polyTaylor τ R' F :=
  IsLocalization.lift_eq _ F

theorem constantCoeff_taylorPolyExt (y : R') : constantCoeff (taylorPolyExt n R' hτ y) = y := by
  have h : (constantCoeff.comp (taylorPolyExt n R' hτ)).comp (algebraMap (MvPolynomial n R) R') =
      algebraMap (MvPolynomial n R) R' := by
    refine RingHom.ext fun F => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, taylorPolyExt_algebraMap,
      constantCoeff_polyTaylor hτ]
  have := IsLocalization.ringHom_ext
    ((maximalIdeal R').comap (algebraMap (MvPolynomial n R) R')).primeCompl
    (j := constantCoeff.comp (taylorPolyExt n R' hτ)) (k := RingHom.id R')
    (h.trans (RingHom.id_comp _).symm)
  exact DFunLike.congr_fun this y

variable {p : ℕ} {P' : Ideal R'} {C' : LogChart R' P'} {s' : ℕ} {b' : Fin s' → R'}
  {τ' : R' →+* MvPowerSeries (C'.TaylorVars s') R'}

/-- **Taylor coefficients of the coefficients.** Let `R'` be the localization of `R[X]` at a prime, with a log chart `C'` with the lifting property and a log Taylor map `τ'`, whose monomials are the images of products `e^c G` of a monomial `e^c` of `C` and a monomial `G` in the variables. If `x G ∈ J` for `x ∈ R` and a monomial `G`, then `τ(x)_m G ∈ Tc_{R'}(J)` for every coefficient `τ(x)_m`. -/
theorem coeff_mul_mem_taylorCoeffIdeal (hL' : C'.HasLogLifting p b') (hp' : (p : R') = 0)
    (hτ' : IsLogTaylorMap C' b' τ')
    (hmono : ∀ a' : C'.monoid, ∃ (c : C.monoid) (G : MvPolynomial n R),
      G ∈ Submonoid.closure (Set.range MvPolynomial.X) ∧
        C'.mono a' = algebraMap (MvPolynomial n R) R' (MvPolynomial.C (C.mono c) * G))
    {J : Ideal R'} {x : R} {G : MvPolynomial n R}
    (hG : G ∈ Submonoid.closure (Set.range MvPolynomial.X))
    (hx : algebraMap (MvPolynomial n R) R' (MvPolynomial.C x * G) ∈ J)
    (m : C.TaylorVars s →₀ ℕ) :
    algebraMap (MvPolynomial n R) R' (MvPolynomial.C (coeff m (τ x)) * G) ∈
      taylorCoeffIdeal τ' J := by
  have key : ∀ a' : C'.monoid, ∃ V : oneUnits (C.TaylorVars s) R',
      taylorPolyExt n R' hτ (C'.mono a') = MvPowerSeries.C (C'.mono a') *
        (((V : oneUnits (C.TaylorVars s) R') : (MvPowerSeries (C.TaylorVars s) R')ˣ) :
          MvPowerSeries (C.TaylorVars s) R') := by
    intro a'
    obtain ⟨c, G', hG', h⟩ := hmono a'
    refine ⟨⟨_, monoUnit_mem_oneUnits Sum.inl (c : Fin C.rank → ℤ)⟩, ?_⟩
    rw [h, taylorPolyExt_algebraMap, polyTaylor_mono hτ c hG']
  choose V hV using key
  have hmul : ∀ a a', V (a + a') = V a * V a' := by
    intro a a'
    apply Subtype.ext
    apply Units.ext
    apply C_mul_cancel (C'.mono_mem (a + a'))
    rw [← hV, C'.mono_add, map_mul, map_mul, hV, hV, Subgroup.coe_mul, Units.val_mul]
    ring
  have hV0 : V 0 = 1 := by
    apply Subtype.ext
    apply Units.ext
    have h := hV 0
    rw [C'.mono_zero, map_one, map_one, one_mul] at h
    exact h.symm
  have h := coeff_mem_map_taylorCoeffIdeal hL' hp' hτ' (RingHom.id R') (taylorPolyExt n R' hτ)
    (constantCoeff_taylorPolyExt hτ) V hV hV0 hmul hx m
  rw [Ideal.map_id, taylorPolyExt_algebraMap, polyTaylor_C_mul _ hG, coeff_mul_C, coeff_map]
    at h
  rw [map_mul]
  exact h

end Singularity
