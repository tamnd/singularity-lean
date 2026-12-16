/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Models

/-!
# The valuative criterion over an open set

This file proves the first step of Step 4 of the proof of Corollary 22.2.5 of Volume 10 (local uniformization): a valuation ring `V ⊇ A` of the fraction field `K` of a domain `A` has a center on each modification of `Spec A`. Let `σ : W ⟶ Spec A` be universally closed and an isomorphism over a nonempty open set `U`. The generic point of `Spec A` lies in `U`, so `Spec K ⟶ Spec A` lifts to `W`, and the valuative criterion lifts `Spec V ⟶ Spec A` to `W`. The valuation may have any rank. The image of the closed point of `Spec V` is the center of `V` on `W`.

## Main results

* `Singularity.exists_valuationSubring_lift`: if `p : Y ⟶ X` is universally closed and an isomorphism over an open set `U`, then a morphism `Spec V ⟶ X` from a valuation ring `V` of a field `K` lifts to `Y` when `Spec K ⟶ Spec V ⟶ X` lands in `U`.
* `Singularity.exists_valuationSubring_lift_spec`: the case `X = Spec A`, for a valuation ring `V ⊇ A` of the fraction field of `A`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X Y : Scheme.{u}} {K : Type u} [Field K]

/-- **The valuative criterion over an open set.** Let `p : Y ⟶ X` be universally closed and an isomorphism over an open set `U`, and let `V` be a valuation ring of the field `K`. If `g : Spec V ⟶ X` maps the generic point into `U`, then `g` lifts to `Y`. -/
theorem exists_valuationSubring_lift (p : Y ⟶ X) [UniversallyClosed p] {U : X.Opens}
    [IsIso (p ∣_ U)] (V : ValuationSubring K) (g : Spec (.of V) ⟶ X)
    (hg : Set.range (Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ g) ⊆ U) :
    ∃ l : Spec (.of V) ⟶ Y, l ≫ p = g := by
  obtain ⟨i₁, hi₁⟩ := exists_lift_of_isIso_morphismRestrict p _ hg
  have hE : ValuativeCriterion.Existence p := by
    have h := ‹UniversallyClosed p›
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  obtain ⟨⟨l, -, hl⟩⟩ := (hE ⟨V, K, i₁, g, ⟨hi₁⟩⟩).exists_lift
  exact ⟨l, hl⟩

/-- **The center of a valuation on a modification of `Spec A`.** Let `A` be a domain with fraction field `K`, let `p : Y ⟶ Spec A` be universally closed and an isomorphism over a nonempty open set `U`, and let `V ⊇ A` be a valuation ring of `K` of any rank. Then `Spec V ⟶ Spec A` lifts to `Y`. -/
theorem exists_valuationSubring_lift_spec {A : Type u} [CommRing A] [IsDomain A] [Algebra A K]
    [IsFractionRing A K] (p : Y ⟶ Spec (.of A)) [UniversallyClosed p]
    {U : (Spec (.of A)).Opens} [IsIso (p ∣_ U)] (hU : (U : Set (Spec (.of A))).Nonempty)
    (V : ValuationSubring K) (hAV : ∀ a : A, algebraMap A K a ∈ V) :
    ∃ l : Spec (.of V) ⟶ Y,
      l ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap A K).codRestrict V hAV)) := by
  refine exists_valuationSubring_lift p (U := U) V _ ?_
  rintro _ ⟨x, rfl⟩
  have hx : x.asIdeal = ⊥ := (Ideal.eq_bot_or_top x.asIdeal).resolve_right x.isPrime.ne_top
  have hgen : genericPoint (Spec (.of A)) ∈ U :=
    ((genericPoint_spec (Spec (.of A))).mem_open_set_iff U.2).mpr (by simpa using hU)
  rw [genericPoint_eq_bot_of_affine] at hgen
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Spec.map_apply]
  refine (congrArg (· ∈ U) (PrimeSpectrum.ext ?_)).mpr hgen
  change Ideal.comap _ x.asIdeal = ⊥
  rw [hx, ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp fun a b h => IsFractionRing.injective A K h

end Singularity
