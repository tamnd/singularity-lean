/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GenericFormalFibre
import Singularity.Algebra.RegularLocus
import Mathlib.NumberTheory.NumberField.Basic

/-!
# A Dedekind domain of characteristic zero is a G-ring

This file proves the G-ring part of Volume 1, Theorem 5.2.8, part 1 of the handbook, for a Dedekind domain. Let `A` be a Dedekind domain whose field of fractions `K` has characteristic `0`. Then `A` is a G-ring. The file also proves that `A` is a regular ring and that `A` is J-1, for each Dedekind domain `A`.

The proof of the G-ring property follows the handbook. Let `p` be a prime of `A`. If `p = 0`, then `A_p = K` is a field, and it is complete for its maximal ideal `0`. If `p ≠ 0`, then `A_p` is a discrete valuation ring. Its completion `Â_p` is a discrete valuation ring and it is flat over `A_p`. The closed fibre `κ(p) ⊗ Â_p` is `κ(p)`, and the generic fibre `K ⊗ Â_p` is a field extension of `K`. Since `K` has characteristic `0`, this field is geometrically regular over `K`. These steps are in `Singularity.Algebra.isGRing_of_isDedekindDomain`, which has the hypothesis that `A` has characteristic `0`. This file changes the hypothesis to a hypothesis on the field of fractions. For a domain, the two hypotheses are equivalent, because `A → K` is injective.

The regular property is direct. Each local ring `A_p` is a field or a discrete valuation ring, so it is a local domain whose ideals are principal. Such a ring is a regular local ring. Thus the regular locus of `A` is all of `Spec A`, and it is open.

## Main results

* `Singularity.Algebra.isGRing_of_isDedekindDomain_of_isFractionRing`: let `A` be a Dedekind domain and let `K` be a field of fractions of `A` of characteristic `0`. Then `A` is a G-ring.
* `Singularity.Algebra.isGRing_of_isDedekindDomain_of_charZero_fractionRing`: the same result with `K = FractionRing A`.
* `Singularity.Algebra.isGRing_ringOfIntegers`: the ring of integers of a number field is a G-ring.
* `Singularity.Algebra.isRegularLocalRing_localization_of_isDedekindDomain`: each local ring `A_p` of a Dedekind domain `A` is a regular local ring.
* `Singularity.Algebra.isRegularRing_of_isDedekindDomain`: a Dedekind domain is a regular ring.
* `Singularity.Algebra.regularLocus_eq_univ_of_isDedekindDomain`: the regular locus of a Dedekind domain is all of `Spec A`.
* `Singularity.Algebra.isJ1_of_isDedekindDomain`: a Dedekind domain is J-1.

## What is not proved

* The J-2 property of a Dedekind domain of characteristic `0`. Thus the file does not prove that such a ring is quasi-excellent or excellent. The J-2 property asks that each finitely generated `A`-algebra is J-1, and the repository does not have this for a Dedekind domain.
* The universally catenary property of a Dedekind domain. The repository has only the catenary property, `Singularity.Algebra.isCatenary_of_isDedekindDomain`.

## References

* [Mat89] H. Matsumura, Commutative Ring Theory, Section 32.
* [EGA4] A. Grothendieck, J. Dieudonné, Éléments de géométrie algébrique IV, Section 7.8.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

universe u

namespace Singularity.Algebra

/-- Let `A` be a Dedekind domain and let `K` be a field of fractions of `A`. Assume that `K` has characteristic `0`. Then `A` is a G-ring. This is the G-ring part of Theorem 5.2.8, part 1, for a Dedekind domain. The map `A → K` is injective, so `A` has characteristic `0`. Then use Proposition 5.1.6. -/
theorem isGRing_of_isDedekindDomain_of_isFractionRing (A : Type u) [CommRing A]
    [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K] :
    IsGRing A := by
  have : CharZero A := (RingHom.charZero_iff (IsFractionRing.injective A K)).2 inferInstance
  exact isGRing_of_isDedekindDomain A

/-- Let `A` be a Dedekind domain whose field of fractions `FractionRing A` has characteristic `0`. Then `A` is a G-ring. -/
theorem isGRing_of_isDedekindDomain_of_charZero_fractionRing (A : Type u) [CommRing A]
    [IsDedekindDomain A] [CharZero (FractionRing A)] : IsGRing A :=
  isGRing_of_isDedekindDomain_of_isFractionRing A (FractionRing A)

/-- Let `K` be a number field. Then its ring of integers is a G-ring. The ring of integers is a Dedekind domain, and its field of fractions `K` has characteristic `0`. -/
theorem isGRing_ringOfIntegers (K : Type u) [Field K] [NumberField K] :
    IsGRing (NumberField.RingOfIntegers K) :=
  isGRing_of_isDedekindDomain_of_isFractionRing _ K

/-- Let `A` be a Dedekind domain and let `p` be a prime of `A`. Then `A_p` is a regular local ring. If `p = 0`, then `A_p` is a field. If `p ≠ 0`, then `A_p` is a discrete valuation ring. In the two cases, `A_p` is a local domain whose ideals are principal. -/
theorem isRegularLocalRing_localization_of_isDedekindDomain (A : Type u) [CommRing A]
    [IsDedekindDomain A] (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  by_cases hp : p = ⊥
  · subst hp
    have hm : maximalIdeal (Localization.AtPrime (⊥ : Ideal A)) = ⊥ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
    let := ((isField_iff_maximalIdeal_eq).2 hm).toField
    infer_instance
  · have : IsDiscreteValuationRing (Localization.AtPrime p) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp _
    infer_instance

/-- A Dedekind domain is a regular ring. It is Noetherian, and each local ring is a regular local ring. -/
theorem isRegularRing_of_isDedekindDomain (A : Type u) [CommRing A] [IsDedekindDomain A] :
    IsRegularRing A :=
  isRegularRing_iff.2 fun p _ => isRegularLocalRing_localization_of_isDedekindDomain A p

/-- The regular locus of a Dedekind domain `A` is all of `Spec A`. -/
theorem regularLocus_eq_univ_of_isDedekindDomain (A : Type u) [CommRing A] [IsDedekindDomain A] :
    regularLocus A = Set.univ :=
  Set.eq_univ_of_forall fun p => isRegularLocalRing_localization_of_isDedekindDomain A p.asIdeal

/-- A Dedekind domain is J-1: its regular locus is all of `Spec A`, so it is open. -/
theorem isJ1_of_isDedekindDomain (A : Type u) [CommRing A] [IsDedekindDomain A] : IsJ1 A := by
  unfold IsJ1
  rw [regularLocus_eq_univ_of_isDedekindDomain A]
  exact isOpen_univ

end Singularity.Algebra
