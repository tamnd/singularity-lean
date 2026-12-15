/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ChartNormal
import Singularity.Charts.Proof.TranslationPoint

/-!
# The good radius of a coordinate: extension of injective maps

An injective `k`-algebra map of the ring `R` of a regular local chart of `K` extends to `K`, the fraction field of `R`. This is used for part (iii) of the good radius (part B3.1b of plan block R1 for Statement C, #1435).

## Main results

* `Charts.Letter.exists_algHom_extend_of_injective`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **Extension of an injective map.** An injective `k`-algebra map of the ring `R` of a regular local chart of `K` extends to `K`, the fraction field of `R`. -/
theorem exists_algHom_extend_of_injective (hR : IsRegularLocalChart K C)
    (Q₀ : C.ring →ₐ[k] HahnSeries ℝ κ) (hinj : Function.Injective Q₀) :
    ∃ Q : K →ₐ[k] HahnSeries ℝ κ, ∀ f : C.ring, Q (ofAmbient K f) = Q₀ f := by
  let ι := IsRegularLocalChart.ringToField hR
  let _ : Algebra C.ring K := ι.toRingHom.toAlgebra
  have : IsScalarTower k C.ring K := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have : IsFractionRing C.ring K := IsRegularLocalChart.isFractionRing hR
  let Q : K →ₐ[k] HahnSeries ℝ κ := IsFractionRing.liftAlgHom (K := K) hinj
  have hQ : ∀ g : C.ring, Q (algebraMap C.ring K g) = Q₀ g := fun g => by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  refine ⟨Q, fun f => ?_⟩
  rw [ofAmbient_of_mem (hR.model.localRing_subset f.2), ← hQ]
  rfl

end Singularity.Charts.Letter
