/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Flow

/-!
# Hasse-Schmidt maps

This file states Definition 18.2.1 of Volume 10. A Hasse-Schmidt map of a ring `K` is a ring map `θ : K → K⟦T⟧`, `θ g = Σ θ_m(g) T^m`, whose constant term is the identity. Its coefficients `θ_m` are additive and satisfy the Leibniz formula `θ_m(gh) = Σ_{i+j=m} θ_i(g) θ_j(h)`. In particular `θ_1` is a derivation.

The flows of `Singularity/Statements/Flow.lean` are plain ring maps `K →+* K⟦X⟧` with the identity as constant term. An approximate flow gives a Hasse-Schmidt map (`Singularity.IsApproximateFlow.toHasseSchmidtMap`).

## Main definitions

* `Singularity.HasseSchmidtMap K`: Definition 18.2.1, a Hasse-Schmidt map of `K`.
* `Singularity.HasseSchmidtMap.coeff θ m`: the coefficient `θ_m`, an additive map `K → K`.
* `Singularity.HasseSchmidtMap.derivation θ`: the derivation `θ_1`.
* `Singularity.HasseSchmidtMap.refl K`: the identity `θ g = g`.

## Main results

* `Singularity.HasseSchmidtMap.coeff_mul`: the Leibniz formula for the coefficients.
* `Singularity.HasseSchmidtMap.injective`: a Hasse-Schmidt map is injective.
-/

open PowerSeries

noncomputable section

namespace Singularity

/-- Definition 18.2.1, a Hasse-Schmidt map of `K`: a ring map `θ : K → K⟦T⟧`, `θ g = Σ θ_m(g) T^m`, with `θ_0` the identity. -/
structure HasseSchmidtMap (K : Type*) [CommRing K] extends K →+* K⟦X⟧ where
  constantCoeff_apply' : ∀ g : K, constantCoeff (toRingHom g) = g

namespace HasseSchmidtMap

variable {K : Type*} [CommRing K] (θ : HasseSchmidtMap K)

/-- The coefficient `θ_m : K → K` of a Hasse-Schmidt map, `θ g = Σ θ_m(g) T^m`. -/
def coeff (m : ℕ) : K →+ K :=
  (PowerSeries.coeff m : K⟦X⟧ →ₗ[K] K).toAddMonoidHom.comp θ.toRingHom.toAddMonoidHom

@[simp]
theorem coeff_apply (m : ℕ) (g : K) : θ.coeff m g = PowerSeries.coeff m (θ.toRingHom g) := rfl

/-- The coefficient `θ_0` is the identity. -/
@[simp]
theorem coeff_zero_apply (g : K) : θ.coeff 0 g = g := by
  rw [coeff_apply, coeff_zero_eq_constantCoeff_apply, θ.constantCoeff_apply']

/-- The Leibniz formula `θ_m(gh) = Σ_{i+j=m} θ_i(g) θ_j(h)`. -/
theorem coeff_mul (m : ℕ) (g h : K) :
    θ.coeff m (g * h) = ∑ p ∈ Finset.antidiagonal m, θ.coeff p.1 g * θ.coeff p.2 h := by
  simp only [coeff_apply, map_mul, PowerSeries.coeff_mul]

/-- The coefficients of `θ 1 = 1`. -/
theorem coeff_one (m : ℕ) : θ.coeff m 1 = if m = 0 then 1 else 0 := by
  rw [coeff_apply, map_one, PowerSeries.coeff_one]

/-- A Hasse-Schmidt map is injective, because the constant term of `θ g` is `g`. -/
theorem injective : Function.Injective θ.toRingHom := fun g h e => by
  simpa only [θ.constantCoeff_apply'] using congrArg constantCoeff e

/-- The coefficient `θ_1` of a Hasse-Schmidt map is a derivation: the Leibniz formula for `m = 1` is the Leibniz rule. -/
def derivation : Derivation ℤ K K :=
  Derivation.mk' (θ.coeff 1).toIntLinearMap fun g h => by
    simp only [AddMonoidHom.coe_toIntLinearMap, coeff_mul, Finset.Nat.antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_cons, Finset.map_singleton, Finset.sum_singleton,
      Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map, coeff_zero_apply,
      Function.Embedding.refl_apply, smul_eq_mul, zero_add]
    ring

@[simp]
theorem derivation_apply (g : K) : θ.derivation g = θ.coeff 1 g := rfl

variable (K) in
/-- The identity Hasse-Schmidt map `θ g = g`, whose coefficients `θ_m` with `m ≥ 1` are `0`. -/
def refl : HasseSchmidtMap K where
  toRingHom := C
  constantCoeff_apply' g := constantCoeff_C g

theorem refl_coeff (m : ℕ) (g : K) : (refl K).coeff m g = if m = 0 then g else 0 :=
  PowerSeries.coeff_C m g

end HasseSchmidtMap

/-- An approximate flow is a Hasse-Schmidt map. -/
def IsApproximateFlow.toHasseSchmidtMap {K : Type*} [Field K] {v : Valuation K NNReal}
    {θ : K →+* K⟦X⟧} {Λ : NNReal} (h : IsApproximateFlow v θ Λ) : HasseSchmidtMap K where
  toRingHom := θ
  constantCoeff_apply' := h.constantCoeff_eq

end Singularity

end
