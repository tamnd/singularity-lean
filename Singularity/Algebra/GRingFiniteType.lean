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
local G-ring `A` and a prime `Q` of `A[X]` over the maximal ideal of `A`, the map
`A[X]_Q → (A[X]_Q)^` is regular. This is step G6 of the plan for Theorem 32.4.

The reduction is relative to a base ring `R`: the step is asked only for local `R`-algebras, and
the conclusion is drawn for finitely generated algebras over Noetherian `R`-algebras. With
`R = ℚ` this is the form needed in characteristic `0`.

The reduction has three parts.

* A ring `A` is a G-ring if every prime `Q` of `A` misses a submonoid `M` such that `M⁻¹A` is a
  G-ring. Indeed, the local ring of `M⁻¹A` at `Q M⁻¹A` is the local ring of `A` at `Q`.
* For a prime `Q` of `A[X]` with `p = Q ∩ A`, the ring `A_p[X]` is the localization of `A[X]` at
  the image of `A \ p`, and this submonoid misses `Q`. The prime `Q A_p[X]` lies over the maximal
  ideal of `A_p`, and `A_p` is a Noetherian local G-ring.
* By induction on `n`, with `A[X_0, ..., X_n] ≅ A[X_0, ..., X_(n-1)][X]`, the ring
  `A[X_1, ..., X_n]` is a G-ring. A finitely generated `A`-algebra is a quotient of such a ring,
  so it is a G-ring by Theorem 5.1.7, part 1, for quotients.

The theorem `Singularity.Algebra.isGRing_polynomial` covers the step only for a field of
characteristic `0`, through Dedekind domains. It does not give the step for a local ring.

## Main results

* `Singularity.Algebra.isRegularAlgebra_adicCompletion_of_isLocalization`,
  `Singularity.Algebra.isGRing_of_forall_isLocalization`: the formal fibres at a prime `Q` are
  those of a localization at a submonoid missing `Q`.
* `Singularity.Algebra.isRegularAlgebra_adicCompletion_polynomial_of_localization`,
  `Singularity.Algebra.isGRing_polynomial_of_forall_localization`: the formal fibres of `A[X]` at
  `Q` are those of `A_p[X]` at a prime over the maximal ideal of `A_p`, with `p = Q ∩ A`.
* `Singularity.Algebra.isGRing_polynomial_of_isLocalRing`,
  `Singularity.Algebra.isGRing_mvPolynomial_of_isLocalRing`,
  `Singularity.Algebra.isGRing_of_finiteType_of_isLocalRing`: given the step for every Noetherian
  local G-ring over `R`, every finitely generated algebra over a Noetherian G-ring over `R` is a
  G-ring.
* `Singularity.Algebra.IsQuasiExcellent.of_finiteType_of_isLocalRing`,
  `Singularity.Algebra.IsExcellent.of_finiteType_of_isLocalRing`: the same step gives Theorem
  5.2.8, part 2, for finitely generated algebras, with no G-ring hypothesis on the algebra.

## What is not proved

The step itself is not proved here.
It is steps G1 to G5 of the plan for Theorem 32.4.

## References

* [EGA4] A. Grothendieck, J. Dieudonné, Éléments de géométrie algébrique IV, Section 7.4.
* [Mat89] H. Matsumura, Commutative Ring Theory, Section 32.
-/

universe u v

namespace Singularity.Algebra

open IsLocalRing Polynomial

/-- Let `S` be a localization of `A` at a submonoid `M`, let `P` be a prime of `S` and let `Q` be
the prime of `A` under `P`. If `S_P → (S_P)^` is regular, then `A_Q → (A_Q)^` is regular. The ring
`S_P` is a localization of `A` at `Q`. -/
theorem isRegularAlgebra_adicCompletion_of_isLocalization {A S : Type u} [CommRing A] [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] (P : Ideal S) [P.IsPrime] (Q : Ideal A)
    [Q.IsPrime] (hQ : P.comap (algebraMap A S) = Q)
    (h : IsRegularAlgebra (Localization.AtPrime P)
      (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P))) :
    IsRegularAlgebra (Localization.AtPrime Q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)) := by
  haveI : IsScalarTower A S (Localization.AtPrime P) := IsScalarTower.of_algebraMap_eq' rfl
  have hm : (P.comap (algebraMap A S)).primeCompl = Q.primeCompl :=
    Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hQ]
  have hl : IsLocalization (P.comap (algebraMap A S)).primeCompl (Localization.AtPrime P) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime P) P
  rw [hm] at hl
  exact isRegularAlgebra_adicCompletion_of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime P)
      (Localization.AtPrime Q)).toRingEquiv h

/-- Let `A` be a ring. Suppose that each prime `Q` of `A` misses a submonoid `M` such that a
localization of `A` at `M` is a G-ring. Then `A` is a G-ring. The local ring of `M⁻¹A` at
`Q M⁻¹A` is a localization of `A` at `Q`. -/
theorem isGRing_of_forall_isLocalization {A : Type u} [CommRing A]
    (h : ∀ Q : Ideal A, Q.IsPrime → ∃ (M : Submonoid A) (S : Type u) (_ : CommRing S)
      (_ : Algebra A S), IsLocalization M S ∧ Disjoint (M : Set A) Q ∧ IsGRing S) :
    IsGRing A := by
  intro Q hQ
  obtain ⟨M, S, _, _, _, hd, hS⟩ := h Q hQ
  haveI : (Q.map (algebraMap A S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M S Q hQ hd
  exact isRegularAlgebra_adicCompletion_of_isLocalization M (Q.map (algebraMap A S)) Q
    (IsLocalization.under_map_of_isPrime_disjoint M S hQ hd) (hS _)

/-- Let `A` be a ring, let `Q` be a prime of `A[X]` and let `p = Q ∩ A`. Suppose that for each
prime `Q'` of `A_p[X]` over the maximal ideal of `A_p`, the map `A_p[X]_Q' → (A_p[X]_Q')^` is
regular. Then `A[X]_Q → (A[X]_Q)^` is regular. The ring `A_p[X]` is the localization of `A[X]` at
the image of `A \ p`, which misses `Q`, and `Q A_p[X]` lies over the maximal ideal of `A_p`. -/
theorem isRegularAlgebra_adicCompletion_polynomial_of_localization {A : Type u} [CommRing A]
    (Q : Ideal A[X]) [Q.IsPrime]
    (h : ∀ (Q' : Ideal (Localization.AtPrime (Q.comap (C : A →+* A[X])))[X]) [Q'.IsPrime],
      Q'.comap C = maximalIdeal (Localization.AtPrime (Q.comap (C : A →+* A[X]))) →
      IsRegularAlgebra (Localization.AtPrime Q')
        (AdicCompletion (maximalIdeal (Localization.AtPrime Q')) (Localization.AtPrime Q'))) :
    IsRegularAlgebra (Localization.AtPrime Q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)) := by
  set p : Ideal A := Q.comap (C : A →+* A[X]) with hp
  let L := Localization.AtPrime p
  letI : Algebra A[X] L[X] := Polynomial.algebra A L
  haveI : IsLocalization (p.primeCompl.map (C : A →+* A[X])) L[X] :=
    Polynomial.isLocalization p.primeCompl L
  have hd : Disjoint ((p.primeCompl.map (C : A →+* A[X]) : Submonoid A[X]) : Set A[X]) Q := by
    refine Set.disjoint_left.mpr fun x hx hxQ => ?_
    obtain ⟨a, ha, rfl⟩ := hx
    exact (Ideal.mem_primeCompl_iff.mp ha) (Ideal.mem_comap.mpr hxQ)
  haveI hP : (Q.map (algebraMap A[X] L[X])).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ L[X] Q ‹_› hd
  have hQ : (Q.map (algebraMap A[X] L[X])).comap (algebraMap A[X] L[X]) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint _ L[X] ‹_› hd
  refine isRegularAlgebra_adicCompletion_of_isLocalization _ _ Q hQ (h _ ?_)
  have hsq : (C : L →+* L[X]).comp (algebraMap A L) = (algebraMap A[X] L[X]).comp C :=
    RingHom.ext fun a => by simp [Polynomial.algebraMap_def]
  have hc : ((Q.map (algebraMap A[X] L[X])).comap (C : L →+* L[X])).under A = p := by
    rw [Ideal.under_def, Ideal.comap_comap, hsq, ← Ideal.comap_comap, hQ]
  rw [← IsLocalization.map_under p.primeCompl L ((Q.map (algebraMap A[X] L[X])).comap C), hc,
    Localization.AtPrime.map_eq_maximalIdeal]

/-- Let `A` be a ring. If `A_p[X]_Q' → (A_p[X]_Q')^` is regular for every prime `p` of `A` and
every prime `Q'` of `A_p[X]` over the maximal ideal of `A_p`, then `A[X]` is a G-ring. -/
theorem isGRing_polynomial_of_forall_localization {A : Type u} [CommRing A]
    (h : ∀ (p : Ideal A) [p.IsPrime] (Q' : Ideal (Localization.AtPrime p)[X]) [Q'.IsPrime],
      Q'.comap C = maximalIdeal (Localization.AtPrime p) →
      IsRegularAlgebra (Localization.AtPrime Q')
        (AdicCompletion (maximalIdeal (Localization.AtPrime Q')) (Localization.AtPrime Q'))) :
    IsGRing A[X] := fun Q _ =>
  isRegularAlgebra_adicCompletion_polynomial_of_localization Q fun Q' _ hQ' => h _ Q' hQ'

/-- Let `R` be a ring. Suppose that for every Noetherian local G-ring `A` over `R` and every prime
`Q` of `A[X]` over the maximal ideal of `A`, the map `A[X]_Q → (A[X]_Q)^` is regular. Then `A[X]`
is a G-ring for every Noetherian G-ring `A` over `R`. The ring `A_p` is a Noetherian local G-ring
over `R` for every prime `p` of `A`. -/
theorem isGRing_polynomial_of_isLocalRing (R : Type v) [CommRing R]
    (hpoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A],
      IsGRing A → ∀ (Q : Ideal A[X]) [Q.IsPrime], Q.comap C = maximalIdeal A →
      IsRegularAlgebra (Localization.AtPrime Q)
        (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))
    {A : Type u} [CommRing A] [IsNoetherianRing A] [Algebra R A] (hA : IsGRing A) :
    IsGRing A[X] :=
  isGRing_polynomial_of_forall_localization fun p _ =>
    hpoly (Localization.AtPrime p) (hA.localization p.primeCompl)

/-- Let `R` be a ring. Suppose that for every Noetherian local G-ring `A` over `R` and every prime
`Q` of `A[X]` over the maximal ideal of `A`, the map `A[X]_Q → (A[X]_Q)^` is regular. Then
`A[X_1, ..., X_n]` is a G-ring for every Noetherian G-ring `A` over `R`. -/
theorem isGRing_mvPolynomial_of_isLocalRing (R : Type v) [CommRing R]
    (hpoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A],
      IsGRing A → ∀ (Q : Ideal A[X]) [Q.IsPrime], Q.comap C = maximalIdeal A →
      IsRegularAlgebra (Localization.AtPrime Q)
        (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))
    {A : Type u} [CommRing A] [IsNoetherianRing A] [Algebra R A] (hA : IsGRing A) (n : ℕ) :
    IsGRing (MvPolynomial (Fin n) A) := by
  induction n with
  | zero => exact hA.of_ringEquiv (MvPolynomial.isEmptyRingEquiv (R := A) (Fin 0)).symm
  | succ n ih =>
    exact (isGRing_polynomial_of_isLocalRing R hpoly ih).of_ringEquiv
      (MvPolynomial.finSuccEquiv A n).toRingEquiv.symm

/-- Let `R` be a ring. Suppose that for every Noetherian local G-ring `A` over `R` and every prime
`Q` of `A[X]` over the maximal ideal of `A`, the map `A[X]_Q → (A[X]_Q)^` is regular. Let `A` be
a Noetherian G-ring over `R`, and let `B` be a finitely generated `A`-algebra. Then `B` is a
G-ring (Theorem 5.1.7, part 2, given the step). The ring `B` is a quotient of
`A[X_1, ..., X_n]`. -/
theorem isGRing_of_finiteType_of_isLocalRing (R : Type v) [CommRing R]
    (hpoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A],
      IsGRing A → ∀ (Q : Ideal A[X]) [Q.IsPrime], Q.comap C = maximalIdeal A →
      IsRegularAlgebra (Localization.AtPrime Q)
        (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))
    {A B : Type u} [CommRing A] [IsNoetherianRing A] [Algebra R A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] (hA : IsGRing A) : IsGRing B := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType A B›
  exact (isGRing_mvPolynomial_of_isLocalRing R hpoly hA n).of_surjective f.toRingHom hf

/-- Let `R` be a ring. Suppose that for every Noetherian local G-ring `A` over `R` and every prime
`Q` of `A[X]` over the maximal ideal of `A`, the map `A[X]_Q → (A[X]_Q)^` is regular. Let `A` be
a quasi-excellent ring over `R`, and let `B` be a finitely generated `A`-algebra. Then `B` is
quasi-excellent (Theorem 5.2.8, part 2, given the step). -/
theorem IsQuasiExcellent.of_finiteType_of_isLocalRing (R : Type v) [CommRing R]
    (hpoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A],
      IsGRing A → ∀ (Q : Ideal A[X]) [Q.IsPrime], Q.comap C = maximalIdeal A →
      IsRegularAlgebra (Localization.AtPrime Q)
        (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))
    {A : Type u} [CommRing A] [Algebra R A] (h : IsQuasiExcellent A) (B : Type u) [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] : IsQuasiExcellent B :=
  haveI := h.isNoetherianRing
  h.of_finiteType B (isGRing_of_finiteType_of_isLocalRing R hpoly h.isGRing)

/-- Let `R` be a ring. Suppose that for every Noetherian local G-ring `A` over `R` and every prime
`Q` of `A[X]` over the maximal ideal of `A`, the map `A[X]_Q → (A[X]_Q)^` is regular. Let `A` be
an excellent ring over `R`, and let `B` be a finitely generated `A`-algebra. Then `B` is
excellent (Theorem 5.2.8, part 2, given the step). -/
theorem IsExcellent.of_finiteType_of_isLocalRing (R : Type v) [CommRing R]
    (hpoly : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A],
      IsGRing A → ∀ (Q : Ideal A[X]) [Q.IsPrime], Q.comap C = maximalIdeal A →
      IsRegularAlgebra (Localization.AtPrime Q)
        (AdicCompletion (maximalIdeal (Localization.AtPrime Q)) (Localization.AtPrime Q)))
    {A : Type u} [CommRing A] [Algebra R A] (h : IsExcellent A) (B : Type u) [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] : IsExcellent B :=
  haveI := h.isQuasiExcellent.isNoetherianRing
  h.of_finiteType B (isGRing_of_finiteType_of_isLocalRing R hpoly h.isQuasiExcellent.isGRing)

end Singularity.Algebra
