/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.ExcellentPermanence
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Reduction of Theorem 5.1.7, part 2, to a polynomial ring in one variable over a local ring

Theorem 5.1.7, part 2, says that a finitely generated algebra over a Noetherian G-ring is a
G-ring ([Mat89, Theorem 32.4], [EGA4, 7.4.4]). This file reduces it to one step: for a Noetherian
local G-ring `A`, the polynomial ring `A[X]` is a G-ring. This is step G6 of the plan for
Theorem 32.4.

The reduction is relative to a base ring `R`: the step is asked only for local `R`-algebras, and
the conclusion is drawn for finitely generated algebras over Noetherian `R`-algebras. With
`R = ℚ` this is the form needed in characteristic `0`.

The reduction has three parts.

* A ring `A` is a G-ring if every prime `Q` of `A` misses a submonoid `M` such that `M⁻¹A` is a
  G-ring. Indeed, the local ring of `M⁻¹A` at `Q M⁻¹A` is the local ring of `A` at `Q`.
* For a prime `Q` of `A[X]` with `p = Q ∩ A`, the ring `A_p[X]` is the localization of `A[X]` at
  the image of `A \ p`, and this submonoid misses `Q`. So `A[X]` is a G-ring if `A_p[X]` is a
  G-ring for every prime `p` of `A`. The ring `A_p` is a Noetherian local G-ring.
* By induction on `n`, with `A[X_0, ..., X_n] ≅ A[X_0, ..., X_(n-1)][X]`, the ring
  `A[X_1, ..., X_n]` is a G-ring. A finitely generated `A`-algebra is a quotient of such a ring,
  so it is a G-ring by Theorem 5.1.7, part 1, for quotients.

The theorem `Singularity.Algebra.isGRing_polynomial` covers the step only for a field of
characteristic `0`, through Dedekind domains. It does not give the step for a local ring.

## Main results

* `Singularity.Algebra.isGRing_of_forall_isLocalization`: a ring is a G-ring if each prime misses
  a submonoid at which the localization is a G-ring.
* `Singularity.Algebra.isGRing_polynomial_of_forall_localization`: `A[X]` is a G-ring if `A_p[X]`
  is a G-ring for every prime `p` of `A`.
* `Singularity.Algebra.isGRing_polynomial_of_isLocalRing`,
  `Singularity.Algebra.isGRing_mvPolynomial_of_isLocalRing`,
  `Singularity.Algebra.isGRing_of_finiteType_of_isLocalRing`: if `A[X]` is a G-ring for every
  Noetherian local G-ring `A` over `R`, then so is every finitely generated algebra over a
  Noetherian G-ring over `R`.
* `Singularity.Algebra.IsQuasiExcellent.of_finiteType_of_isLocalRing`,
  `Singularity.Algebra.IsExcellent.of_finiteType_of_isLocalRing`: the same step gives Theorem
  5.2.8, part 2, for finitely generated algebras, with no G-ring hypothesis on the algebra.

## What is not proved

The step itself, that `A[X]` is a G-ring for a Noetherian local G-ring `A`, is not proved here.
It is steps G1 to G5 of the plan for Theorem 32.4.

## References

* [EGA4] A. Grothendieck, J. Dieudonné, Éléments de géométrie algébrique IV, Section 7.4.
* [Mat89] H. Matsumura, Commutative Ring Theory, Section 32.
-/

universe u v

namespace Singularity.Algebra

open IsLocalRing Polynomial

/-- Let `A` be a ring. Suppose that each prime `Q` of `A` misses a submonoid `M` such that a
localization of `A` at `M` is a G-ring. Then `A` is a G-ring. The local ring of `M⁻¹A` at
`Q M⁻¹A` is a localization of `A` at `Q`. -/
theorem isGRing_of_forall_isLocalization {A : Type u} [CommRing A]
    (h : ∀ Q : Ideal A, Q.IsPrime → ∃ (M : Submonoid A) (S : Type u) (_ : CommRing S)
      (_ : Algebra A S), IsLocalization M S ∧ Disjoint (M : Set A) Q ∧ IsGRing S) :
    IsGRing A := by
  intro Q hQ
  obtain ⟨M, S, _, _, _, hd, hS⟩ := h Q hQ
  let P : Ideal S := Q.map (algebraMap A S)
  haveI hP : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S Q hQ hd
  haveI : IsScalarTower A S (Localization.AtPrime P) := IsScalarTower.of_algebraMap_eq' rfl
  have he : P.comap (algebraMap A S) = Q := IsLocalization.under_map_of_isPrime_disjoint M S hQ hd
  have hm : (P.comap (algebraMap A S)).primeCompl = Q.primeCompl :=
    Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, he]
  have hl : IsLocalization (P.comap (algebraMap A S)).primeCompl (Localization.AtPrime P) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime P) P
  rw [hm] at hl
  exact isRegularAlgebra_adicCompletion_of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime P)
      (Localization.AtPrime Q)).toRingEquiv (hS P)

/-- Let `A` be a ring. If `A_p[X]` is a G-ring for every prime `p` of `A`, then `A[X]` is a
G-ring. For a prime `Q` of `A[X]` with `p = Q ∩ A`, the ring `A_p[X]` is the localization of
`A[X]` at the image of `A \ p`, which misses `Q`. -/
theorem isGRing_polynomial_of_forall_localization {A : Type u} [CommRing A]
    (h : ∀ (p : Ideal A) [p.IsPrime], IsGRing (Localization.AtPrime p)[X]) : IsGRing A[X] := by
  refine isGRing_of_forall_isLocalization fun Q hQ => ?_
  let p : Ideal A := Q.comap (C : A →+* A[X])
  haveI : p.IsPrime := Ideal.IsPrime.comap _
  letI : Algebra A[X] (Localization.AtPrime p)[X] := Polynomial.algebra
  refine ⟨p.primeCompl.map (C : A →+* A[X]), (Localization.AtPrime p)[X], inferInstance,
    inferInstance, Polynomial.isLocalization p.primeCompl (Localization.AtPrime p), ?_, h p⟩
  refine Set.disjoint_left.mpr fun x hx hxQ => ?_
  obtain ⟨a, ha, rfl⟩ := hx
  exact ha hxQ

/-- Let `R` be a ring. Suppose that `A[X]` is a G-ring for every Noetherian local G-ring `A` over
`R`. Then `A[X]` is a G-ring for every Noetherian G-ring `A` over `R`. The ring `A_p` is a
Noetherian local G-ring over `R` for every prime `p` of `A`. -/
theorem isGRing_polynomial_of_isLocalRing (R : Type v) [CommRing R]
    (hpoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A],
      IsGRing A → IsGRing A[X])
    {A : Type u} [CommRing A] [IsNoetherianRing A] [Algebra R A] (hA : IsGRing A) :
    IsGRing A[X] :=
  isGRing_polynomial_of_forall_localization fun p _ =>
    hpoly (Localization.AtPrime p) (hA.localization p.primeCompl)

/-- Let `R` be a ring. Suppose that `A[X]` is a G-ring for every Noetherian local G-ring `A` over
`R`. Then `A[X_1, ..., X_n]` is a G-ring for every Noetherian G-ring `A` over `R`. -/
theorem isGRing_mvPolynomial_of_isLocalRing (R : Type v) [CommRing R]
    (hpoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A],
      IsGRing A → IsGRing A[X])
    {A : Type u} [CommRing A] [IsNoetherianRing A] [Algebra R A] (hA : IsGRing A) (n : ℕ) :
    IsGRing (MvPolynomial (Fin n) A) := by
  induction n with
  | zero => exact hA.of_ringEquiv (MvPolynomial.isEmptyRingEquiv (R := A) (Fin 0)).symm
  | succ n ih =>
    exact (isGRing_polynomial_of_isLocalRing R hpoly ih).of_ringEquiv
      (MvPolynomial.finSuccEquiv A n).toRingEquiv.symm

/-- Let `R` be a ring. Suppose that `A[X]` is a G-ring for every Noetherian local G-ring `A` over
`R`. Let `A` be a Noetherian G-ring over `R`, and let `B` be a finitely generated `A`-algebra.
Then `B` is a G-ring (Theorem 5.1.7, part 2, given the step). The ring `B` is a quotient of
`A[X_1, ..., X_n]`. -/
theorem isGRing_of_finiteType_of_isLocalRing (R : Type v) [CommRing R]
    (hpoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A],
      IsGRing A → IsGRing A[X])
    {A B : Type u} [CommRing A] [IsNoetherianRing A] [Algebra R A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (hA : IsGRing A) : IsGRing B := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType A B›
  exact (isGRing_mvPolynomial_of_isLocalRing R hpoly hA n).of_surjective f.toRingHom hf

/-- Let `R` be a ring. Suppose that `A[X]` is a G-ring for every Noetherian local G-ring `A` over
`R`. Let `A` be a quasi-excellent ring over `R`, and let `B` be a finitely generated `A`-algebra.
Then `B` is quasi-excellent (Theorem 5.2.8, part 2, given the step). -/
theorem IsQuasiExcellent.of_finiteType_of_isLocalRing (R : Type v) [CommRing R]
    (hpoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A],
      IsGRing A → IsGRing A[X])
    {A : Type u} [CommRing A] [Algebra R A] (h : IsQuasiExcellent A) (B : Type u) [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] : IsQuasiExcellent B :=
  haveI := h.isNoetherianRing
  h.of_finiteType B (isGRing_of_finiteType_of_isLocalRing R hpoly h.isGRing)

/-- Let `R` be a ring. Suppose that `A[X]` is a G-ring for every Noetherian local G-ring `A` over
`R`. Let `A` be an excellent ring over `R`, and let `B` be a finitely generated `A`-algebra. Then
`B` is excellent (Theorem 5.2.8, part 2, given the step). -/
theorem IsExcellent.of_finiteType_of_isLocalRing (R : Type v) [CommRing R]
    (hpoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A],
      IsGRing A → IsGRing A[X])
    {A : Type u} [CommRing A] [Algebra R A] (h : IsExcellent A) (B : Type u) [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] : IsExcellent B :=
  haveI := h.isQuasiExcellent.isNoetherianRing
  h.of_finiteType B (isGRing_of_finiteType_of_isLocalRing R hpoly h.isQuasiExcellent.isGRing)

end Singularity.Algebra
