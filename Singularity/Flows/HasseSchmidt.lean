/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Taylor
import Singularity.Statements.Flow

/-!
# Hasse-Schmidt maps

This file states Definitions 18.2.1 and 18.2.2 of Volume 10 and proves Lemma 18.2.3. A Hasse-Schmidt map of a ring `K` is a ring map `θ : K → K⟦T⟧`, `θ g = Σ θ_m(g) T^m`, whose constant term is the identity. Its coefficients `θ_m` are additive and satisfy the Leibniz formula `θ_m(gh) = Σ_{i+j=m} θ_i(g) θ_j(h)`. In particular `θ_1` is a derivation.

The flows of `Singularity/Statements/Flow.lean` are plain ring maps `K →+* K⟦X⟧` with the identity as constant term. An approximate flow gives a Hasse-Schmidt map (`Singularity.IsApproximateFlow.toHasseSchmidtMap`).

## Main definitions

* `Singularity.HasseSchmidtMap K`: Definition 18.2.1, a Hasse-Schmidt map of `K`.
* `Singularity.HasseSchmidtMap.coeff θ m`: the coefficient `θ_m`, an additive map `K → K`.
* `Singularity.HasseSchmidtMap.derivation θ`: the derivation `θ_1`.
* `Singularity.HasseSchmidtMap.refl K`: the identity `θ g = g`.
* `Singularity.HasseSchmidtMap.IsIterative θ`: Definition 18.2.2, `θ_m ∘ θ_l = C(m + l, l) θ_{m + l}`.

## Main results

* `Singularity.HasseSchmidtMap.coeff_mul`: the Leibniz formula for the coefficients.
* `Singularity.HasseSchmidtMap.injective`: a Hasse-Schmidt map is injective.
* `Singularity.HasseSchmidtMap.IsIterative.coeff_comm`: the coefficients of an iterative map commute.
* `Singularity.HasseSchmidtMap.isIterative_refl`: the identity is iterative.
* `Singularity.HasseSchmidtMap.map_perfect`: Lemma 18.2.3, a Hasse-Schmidt map fixes every perfect subfield. It is Theorem 3.3.5(d) (`Singularity.map_eq_C_of_perfectRing`) in one variable; that theorem covers any number of variables.
* `Singularity.HasseSchmidtMap.map_algebraMap`, `Singularity.HasseSchmidtMap.map_smul_of_perfectRing`: a Hasse-Schmidt map of a field over a perfect field `k` fixes `k`, so it is `k`-linear.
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

/-- Definition 18.2.2: `θ` is iterative if `θ_m ∘ θ_l = C(m + l, l) θ_{m + l}` for all `m, l ≥ 0`. Comparing coefficients, this says `θ^{(s)} ∘ θ^{(t)} = θ^{(s + t)}`: `θ` is a coaction of the additive formal group. -/
def IsIterative : Prop :=
  ∀ (m l : ℕ) (g : K), θ.coeff m (θ.coeff l g) = ((m + l).choose l : K) * θ.coeff (m + l) g

/-- The coefficients of an iterative map commute, `θ_m θ_l = θ_l θ_m`, since `C(m + l, l)` is symmetric in `m` and `l`. -/
theorem IsIterative.coeff_comm {θ : HasseSchmidtMap K} (h : θ.IsIterative) (m l : ℕ) (g : K) :
    θ.coeff m (θ.coeff l g) = θ.coeff l (θ.coeff m g) := by
  rw [h m l, h l m, add_comm l m, Nat.choose_symm_add]

/-- The identity Hasse-Schmidt map is iterative. -/
theorem isIterative_refl : (refl K).IsIterative := fun m l g => by
  simp only [refl_coeff]
  by_cases hm : m = 0 <;> by_cases hl : l = 0 <;> simp [hm, hl]

end HasseSchmidtMap

/-- An approximate flow is a Hasse-Schmidt map. -/
def IsApproximateFlow.toHasseSchmidtMap {K : Type*} [Field K] {v : Valuation K NNReal}
    {θ : K →+* K⟦X⟧} {Λ : NNReal} (h : IsApproximateFlow v θ Λ) : HasseSchmidtMap K where
  toRingHom := θ
  constantCoeff_apply' := h.constantCoeff_eq

namespace HasseSchmidtMap

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (θ : HasseSchmidtMap K)

/-- Lemma 18.2.3: a Hasse-Schmidt map fixes every element of a perfect subfield `F`, `θ c = c`. This is Theorem 3.3.5(d), `Singularity.map_eq_C_of_perfectRing`, which treats any number of variables, for one variable. -/
theorem map_perfect (F : Subfield K) [PerfectRing F p] {c : K} (hc : c ∈ F) :
    θ.toRingHom c = C c :=
  map_eq_C_of_perfectRing (σ := Unit) θ.toRingHom θ.constantCoeff_apply' F hc

/-- Lemma 18.2.3 over a perfect field `k`: a Hasse-Schmidt map of a field `K` over `k` fixes the image of `k`. -/
theorem map_algebraMap {k : Type*} [Field k] [CharP k p] [Algebra k K] [PerfectRing k p]
    (c : k) :
    θ.toRingHom (algebraMap k K c) = C (algebraMap k K c) := by
  have : PerfectRing (algebraMap k K).fieldRange p :=
    PerfectRing.ofSurjective _ p fun ⟨_, a, rfl⟩ => by
      obtain ⟨b, rfl⟩ := surjective_frobenius k p a
      exact ⟨⟨algebraMap k K b, b, rfl⟩, Subtype.ext (by simp [frobenius_def])⟩
  exact θ.map_perfect p _ (RingHom.mem_fieldRange.mpr ⟨c, rfl⟩)

/-- A Hasse-Schmidt map of a field `K` over a perfect field `k` is `k`-linear, `θ (c g) = c θ(g)`. -/
theorem map_smul_of_perfectRing {k : Type*} [Field k] [CharP k p] [Algebra k K] [PerfectRing k p]
    (c : k) (g : K) :
    θ.toRingHom (c • g) = c • θ.toRingHom g := by
  rw [Algebra.smul_def, map_mul, θ.map_algebraMap p, Algebra.smul_def, PowerSeries.algebraMap_apply]

end HasseSchmidtMap

end Singularity

end
