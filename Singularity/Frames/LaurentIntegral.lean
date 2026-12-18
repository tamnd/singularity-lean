/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Integral elements over the image of `A[X]` in `F[T;T⁻¹]`

This file proves a step of item 8e2b, (DS.4c) of the plan for P2. Let `A` be an integrally closed domain with fraction field `F`, and send `A[X]` to `F[T;T⁻¹]` by `X ↦ T`. A Laurent polynomial that is integral over the image of `A[X]` lies in that image (`WallQuotient.mem_range_of_isIntegral`).

## The proof

First, `F[T;T⁻¹]` is the localization of `F[X]` at the powers of `X`, so it embeds in the fraction field of `F[X]`. Since `F[X]` is integrally closed, every Laurent polynomial integral over `F[X]` is a polynomial (`WallQuotient.exists_toLaurent_eq_of_isIntegral`). So `z = p` with `p ∈ F[X]`, and `p` is integral over `A[X]` because `F[X]` embeds in `F[T;T⁻¹]`. The coefficients of a polynomial integral over `A[X]` are integral over `A`, so they lie in `A`, and `p` comes from `A[X]`.

## Hypotheses

Each hypothesis is needed. If `A` is not integrally closed, an element of `F` that is integral over `A` but not in `A` is a constant counterexample. If `F` is larger than the fraction field of `A`, an element of `F` outside the fraction field that is integral over `A` is again a constant counterexample. The map sends `X` to `T`, and `T⁻¹` is not integral over the image, since it is not in the image.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial
open scoped LaurentPolynomial

namespace Singularity.WallQuotient

/-- An element integral over the range of a ring map `f` is integral along `f`. -/
theorem isIntegralElem_of_isIntegral_range {R B : Type*} [CommRing R] [CommRing B] (f : R →+* B)
    {z : B} (hz : IsIntegral f.range z) : f.IsIntegralElem z := by
  obtain ⟨p, hp, hpz⟩ := hz
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic (f := f.rangeRestrict)
    ((lifts_iff_coeff_lifts (f := f.rangeRestrict) p).2 fun _ => f.rangeRestrict_surjective _) hp
  refine ⟨q, hqm, ?_⟩
  rw [← hq, eval₂_map] at hpz
  exact hpz

/-- Over a field `F`, a Laurent polynomial integral over `F[X]` is a polynomial. -/
theorem exists_toLaurent_eq_of_isIntegral {F : Type*} [Field F] {z : F[T;T⁻¹]}
    (hz : IsIntegral F[X] z) : ∃ p : F[X], toLaurent p = z := by
  let K := FractionRing F[X]
  have hu : ∀ y : Submonoid.powers (X : F[X]), IsUnit (algebraMap F[X] K y) := by
    rintro ⟨_, n, rfl⟩
    exact IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n X_ne_zero)))
  let ι : F[T;T⁻¹] →+* K := IsLocalization.lift (S := F[T;T⁻¹]) hu
  have hι : Function.Injective ι := (IsLocalization.lift_injective_iff hu).2 fun x y => by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.algebraMap_eq_toLaurent,
      toLaurent_inj, (IsFractionRing.injective F[X] K).eq_iff]
  have hz' := hz.map_of_comp_eq (RingHom.id F[X]) ι (IsLocalization.lift_comp hu).symm
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz'
  refine ⟨p, hι ?_⟩
  rw [← hp, ← LaurentPolynomial.algebraMap_eq_toLaurent, IsLocalization.lift_eq]

attribute [local instance] Polynomial.algebra in
/-- Let `A` be an integrally closed domain with fraction field `F`. A Laurent polynomial over `F`
that is integral over the image of `A[X]` under `X ↦ T` lies in that image. -/
theorem mem_range_of_isIntegral {A F : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Algebra A F] [IsFractionRing A F] {z : F[T;T⁻¹]}
    (hz : IsIntegral (Polynomial.toLaurent.comp (Polynomial.mapRingHom (algebraMap A F))).range z) :
    z ∈ (Polynomial.toLaurent.comp (Polynomial.mapRingHom (algebraMap A F))).range := by
  obtain ⟨q, hq, hqz⟩ := isIntegralElem_of_isIntegral_range _ hz
  have hz₀ : IsIntegral F[X] z := ⟨q.map (mapRingHom (algebraMap A F)), hq.map _, by
    rw [eval₂_map]
    exact hqz⟩
  obtain ⟨p, rfl⟩ := exists_toLaurent_eq_of_isIntegral hz₀
  have hp : IsIntegral A[X] p := ⟨q, hq, (map_eq_zero_iff _ toLaurent_injective).1 (by
    rw [hom_eval₂]
    exact hqz)⟩
  have hc : ∀ n, p.coeff n ∈ Set.range (algebraMap A F) := fun n =>
    IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_iff_isIntegral_coeff.1 hp n)
  obtain ⟨r, rfl⟩ := (mem_lifts p).1 ((lifts_iff_coeff_lifts (f := algebraMap A F) p).2 hc)
  exact ⟨r, rfl⟩

end Singularity.WallQuotient
