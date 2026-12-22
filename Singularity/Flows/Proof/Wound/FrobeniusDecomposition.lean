/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Model.LinearInverse
import Singularity.Flows.Proof.Level.Isometric.TaylorMap

/-!
# Ring maps into series that agree on coordinates

This file is the algebraic part of the Taylor map in base coordinates, imported by items F25 and
F34 of the plan for Statement F (issue #1434).

Let `K` be a ring of characteristic `p` with `K = K^p[x]` for elements `x_1, …, x_j`, and let
`H : K → K[[Y]]` be a ring map with constant terms the identity and `H(x_m) = x_m + Y_m`, for
instance the map of divided derivatives. A ring map `K → K[[Y]]` is then fixed by its constant
terms and its values on any elements `β_1, …, β_j` whose divided derivatives of order one form a
matrix with unit determinant.

## Main results

* `Singularity.Model.eq_of_subst_eq_of_isUnit_det`: substitution after a tuple `E` without
  constant terms and with linear part of unit determinant can be cancelled: `E(d) = E(d')` gives
  `d = d'`.
* `Singularity.Model.ringHom_eq_subst_comp_map`: a ring map `Φ : K → K[[Y]]` is `H` followed by
  the constant terms `ψ` of `Φ` on coefficients and the substitution of `Φ(x_m) - ψ(x_m)`.
* `Singularity.Model.ringHom_mvPowerSeries_ext_of_coords`: two ring maps `K → K[[Y]]` with the
  same constant terms that agree on `β` are equal.

## Proof

For the cancellation, the formal inverse function theorem
(`Singularity.Polydisc.inverseLinear_spec`) gives `G` with `E(G) = X` and `G(E) = X`. Then
`d = d(E(G)) = (E(d))(G)`, and the same for `d'`.

For the factorisation, both sides are ring maps `K → K[[Y]]` with the same constant terms and the
same values `ψ(x_m) + (Φ(x_m) - ψ(x_m))` on `x`, so they are equal by
`Singularity.ringHom_mvPowerSeries_ext_of_mem`.

For two maps `Φ, Φ'` with the same constant terms `ψ`, write `Φ = d ∘ ψ ∘ H` and `Φ' = d' ∘ ψ ∘ H`.
Let `E_m = ψ(H(β_m)) - ψ(β_m)`. Its linear terms are the images under `ψ` of those of `H(β_m)`,
so their determinant is a unit. From `Φ(β_m) = Φ'(β_m)` one gets `E_m(d) = E_m(d')`, so `d = d'`
and `Φ = Φ'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity.Model

open Polydisc

section Cancel

variable {K : Type*} [CommRing K] {j : ℕ}

/-- Substitution after a tuple `E` without constant terms whose linear terms form a matrix with
unit determinant can be cancelled: if `E(d) = E(d')` for tuples `d, d'` without constant terms,
then `d = d'`. -/
theorem eq_of_subst_eq_of_isUnit_det {E d d' : Fin j → MvPowerSeries (Fin j) K}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hdet : IsUnit (seriesLinearPart E).det)
    (hd0 : ∀ m, constantCoeff (d m) = 0) (hd0' : ∀ m, constantCoeff (d' m) = 0)
    (h : ∀ m, subst d (E m) = subst d' (E m)) : d = d' := by
  have hGE := (inverseLinear_spec (Matrix.mul_nonsing_inv _ hdet)
    (Matrix.nonsing_inv_mul _ hdet) (hasLinearPart_seriesLinearPart hE0)).2.2
  have key : ∀ e : Fin j → MvPowerSeries (Fin j) K, (∀ m, constantCoeff (e m) = 0) → ∀ m,
      e m = subst (fun i => subst e (E i)) (inverseLinear (seriesLinearPart E)⁻¹ E m) := by
    intro e he m
    have hs := hasSubst_of_constantCoeff_zero he
    rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hE0) hs, hGE, subst_X hs]
  funext m
  rw [key d hd0 m, key d' hd0' m]
  simp only [h]

end Cancel

section Coords

variable {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p] {j : ℕ} {x : Fin j → K}
  {H : K →+* MvPowerSeries (Fin j) K}

/-- Let `K = K^p[x]` and let `H : K → K[[Y]]` have constant terms the identity and
`H(x_m) = x_m + Y_m`. A ring map `Φ : K → K[[Y]]` is `H` followed by the constant terms `ψ` of
`Φ` on coefficients and the substitution of `Φ(x_m) - ψ(x_m)`. -/
theorem ringHom_eq_subst_comp_map (hx : ∀ g, g ∈ frobeniusAdjoin p x)
    (hH0 : ∀ g, constantCoeff (H g) = g) (hHx : ∀ m, H (x m) = C (x m) + X m)
    (Φ : K →+* MvPowerSeries (Fin j) K) (g : K) :
    Φ g = subst (fun m => Φ (x m) - C (constantCoeff (Φ (x m))))
      (MvPowerSeries.map (RingHom.comp constantCoeff Φ) (H g)) := by
  have hc : ∀ m, constantCoeff (Φ (x m) - C (constantCoeff (Φ (x m)))) = 0 := fun m => by
    rw [map_sub, constantCoeff_C, sub_self]
  have ha := hasSubst_of_constantCoeff_zero hc
  have h : Φ = (substAlgHom ha).toRingHom.comp
      ((MvPowerSeries.map (RingHom.comp constantCoeff Φ)).comp H) := by
    refine ringHom_mvPowerSeries_ext_of_mem hx (fun g => ?_) fun m => ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        substAlgHom_apply, constantCoeff_subst_of_constantCoeff_zero ha hc, constantCoeff_map, hH0]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        substAlgHom_apply, hHx, map_add, map_C, map_X, subst_C, subst_X ha,
        add_sub_cancel]
  have hg := congrArg (fun F : K →+* MvPowerSeries (Fin j) K => F g) h
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substAlgHom_apply] using hg

/-- **Ring maps that agree on coordinates.** Let `K = K^p[x]`, let `H : K → K[[Y]]` have constant
terms the identity and `H(x_m) = x_m + Y_m`, and let the linear terms of the series `H(β_a)` form
a matrix with unit determinant. Two ring maps `K → K[[Y]]` with the same constant terms that agree
on `β` are equal. -/
theorem ringHom_mvPowerSeries_ext_of_coords (hx : ∀ g, g ∈ frobeniusAdjoin p x)
    (hH0 : ∀ g, constantCoeff (H g) = g) (hHx : ∀ m, H (x m) = C (x m) + X m) {β : Fin j → K}
    (hdet : IsUnit (seriesLinearPart fun a => H (β a)).det)
    {Φ Φ' : K →+* MvPowerSeries (Fin j) K}
    (h0 : ∀ g, constantCoeff (Φ g) = constantCoeff (Φ' g)) (hβ : ∀ m, Φ (β m) = Φ' (β m)) :
    Φ = Φ' := by
  obtain ⟨ψ, hψ, hψ'⟩ : ∃ ψ : K →+* K, RingHom.comp constantCoeff Φ = ψ ∧
      RingHom.comp constantCoeff Φ' = ψ :=
    ⟨_, rfl, RingHom.ext fun g => (h0 g).symm⟩
  have hΦ := ringHom_eq_subst_comp_map hx hH0 hHx Φ
  have hΦ' := ringHom_eq_subst_comp_map hx hH0 hHx Φ'
  rw [hψ] at hΦ
  rw [hψ'] at hΦ'
  have hc : ∀ (F : K →+* MvPowerSeries (Fin j) K) m,
      constantCoeff (F (x m) - C (constantCoeff (F (x m)))) = 0 := fun F m => by
    rw [map_sub, constantCoeff_C, sub_self]
  have hE0 : ∀ m, constantCoeff (MvPowerSeries.map ψ (H (β m)) - C (ψ (β m))) = 0 := fun m => by
    rw [map_sub, constantCoeff_map, hH0, constantCoeff_C, sub_self]
  have hlin : seriesLinearPart (fun m => MvPowerSeries.map ψ (H (β m)) - C (ψ (β m))) =
      (seriesLinearPart fun a => H (β a)).map ψ := by
    ext a b
    simp only [seriesLinearPart, Matrix.of_apply, Matrix.map_apply, map_sub, coeff_map, coeff_C,
      Finsupp.single_eq_zero, one_ne_zero, ite_false, sub_zero]
  have hdet' : IsUnit (seriesLinearPart
      (fun m => MvPowerSeries.map ψ (H (β m)) - C (ψ (β m)))).det := by
    have hu := hdet.map ψ
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, ← hlin] at hu
  have hsplit : ∀ e : Fin j → MvPowerSeries (Fin j) K, (∀ m, constantCoeff (e m) = 0) → ∀ m,
      subst e (MvPowerSeries.map ψ (H (β m))) =
        subst e (MvPowerSeries.map ψ (H (β m)) - C (ψ (β m))) + C (ψ (β m)) := by
    intro e he m
    conv_lhs => rw [← sub_add_cancel (MvPowerSeries.map ψ (H (β m))) (C (ψ (β m)))]
    rw [subst_add (hasSubst_of_constantCoeff_zero he), subst_C]
  have hdd := eq_of_subst_eq_of_isUnit_det (d := fun m => Φ (x m) - C (constantCoeff (Φ (x m))))
    (d' := fun m => Φ' (x m) - C (constantCoeff (Φ' (x m)))) hE0 hdet' (hc Φ) (hc Φ') fun m => by
      have h1 := hΦ (β m)
      have h2 := hΦ' (β m)
      rw [hsplit _ (hc Φ) m] at h1
      rw [hsplit _ (hc Φ') m] at h2
      exact add_right_cancel (h1.symm.trans ((hβ m).trans h2))
  refine RingHom.ext fun g => (hΦ g).trans ?_
  rw [hdd]
  exact (hΦ' g).symm

end Coords

end Singularity.Model
