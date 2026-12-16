/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.JacobianSeveral
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Smooth algebras over a field are regular

This file proves the affine case of map node SG0000000F: a smooth algebra over a field is a regular ring. Let `k` be a field and let `P` be a submersive presentation of a `k`-algebra `S`. Then `S` is `k[X] / (F_0, ..., F_{r-1})` with the relations `F_i`, and the Jacobian of `P` is a unit in `S`. The Jacobian criterion for several equations (`Singularity.Algebra.regularLocus_quotient_of_jacobian`) shows that each prime of `S` is in the regular locus. A smooth algebra is standard smooth near each prime (`Algebra.IsSmoothAt.exists_notMem_isStandardSmooth`), and regularity at a prime is local, so a smooth algebra over a field is a regular ring.

## Main results

* `Singularity.Algebra.regularLocus_eq_univ_of_isRegularRing`: the regular locus of a regular ring is everything.
* `Singularity.Algebra.isRegularRing_of_submersivePresentation`: a `k`-algebra with a submersive presentation is a regular ring.
* `Singularity.Algebra.isRegularRing_of_isStandardSmooth`: a standard smooth algebra over a field is a regular ring.
* `Singularity.Algebra.isRegularLocalRing_of_isSmoothAt`: the local ring of a `k`-algebra of finite type at a prime where it is smooth over `k` is regular.
* `Singularity.Algebra.isRegularRing_of_smooth`: a smooth algebra over a field is a regular ring.
* `Singularity.Algebra.isRegularLocalRing_of_formallySmooth`: a local ring that is essentially of finite type and formally smooth over a field is regular.
* `Singularity.Algebra.regularLocus_eq_univ_of_smooth`: the regular locus of a smooth algebra over a field is everything.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Algebra

open Ideal

variable {k : Type*} [Field k] {S : Type*} [CommRing S] [Algebra k S]

/-- If `A` is a regular ring, then each prime of `A` is in the regular locus of `A`. -/
theorem regularLocus_eq_univ_of_isRegularRing (A : Type*) [CommRing A] [IsRegularRing A] :
    regularLocus A = Set.univ :=
  Set.eq_univ_of_forall fun p => IsRegularRing.isRegularLocalRing_localization p.asIdeal

/-- Let `k` be a field and let `P` be a submersive presentation of the `k`-algebra `S` with finitely many variables. Then `S` is a regular ring. The proof writes `S` as `k[X] / (F_0, ..., F_{r-1})` with the relations `F_i`. The Jacobian of `P` is a unit in `S`, so each prime is in the regular locus by the Jacobian criterion `regularLocus_quotient_of_jacobian`. -/
theorem isRegularRing_of_submersivePresentation {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.SubmersivePresentation k S ι σ) : IsRegularRing S := by
  classical
  have := Fintype.ofFinite σ
  set eσ := (Fintype.equivFin σ).symm
  set F : Fin (Fintype.card σ) → MvPolynomial ι k := fun i => P.relation (eσ i)
  set e : Fin (Fintype.card σ) → ι := fun i => P.map (eσ i)
  have hF : span (Set.range F) = P.ker := by
    rw [← P.span_range_relation_eq_ker]
    congr 1
    exact eσ.surjective.range_comp _
  have hdet : (jacobianMatrix F e).det = P.jacobiMatrix.det := by
    have hJ : jacobianMatrix F e = (P.jacobiMatrix.reindex eσ.symm eσ.symm).transpose := by
      ext i j
      simp only [jacobianMatrix, derivationMatrix, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, P.jacobiMatrix_apply, F, e]
    rw [hJ, Matrix.det_transpose, Matrix.det_reindex_self]
  let φ : (MvPolynomial ι k ⧸ span (Set.range F)) ≃+* S :=
    (Ideal.quotEquivOfEq hF).trans P.quotientEquiv.toRingEquiv
  have hφ : φ (Ideal.Quotient.mk _ (jacobianMatrix F e).det) = P.jacobian := by
    rw [P.jacobian_eq_jacobiMatrix_det, ← hdet]
    rfl
  have hunit : IsUnit (Ideal.Quotient.mk (span (Set.range F)) (jacobianMatrix F e).det) := by
    have h := P.jacobian_isUnit.map φ.symm
    rwa [← hφ, RingEquiv.symm_apply_apply] at h
  have : IsRegularRing (MvPolynomial ι k ⧸ span (Set.range F)) := by
    rw [isRegularRing_iff]
    intro p hp
    have hb : (⟨p, hp⟩ : PrimeSpectrum (MvPolynomial ι k ⧸ span (Set.range F))) ∈
        (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (span (Set.range F))
          (jacobianMatrix F e).det) : Set _) := by
      rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
      exact fun h => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h hunit)
    exact regularLocus_quotient_of_jacobian F e hb
  exact IsRegularRing.of_ringEquiv φ

/-- A standard smooth algebra over a field is a regular ring. -/
theorem isRegularRing_of_isStandardSmooth [Algebra.IsStandardSmooth k S] : IsRegularRing S := by
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := k) (S := S)
  exact isRegularRing_of_submersivePresentation P

/-- Let `S` be a `k`-algebra of finite type and let `p` be a prime of `S` at which `S` is smooth over `k`, that is, `S_p` is formally smooth over `k`. Then `S_p` is a regular local ring. There is `f ∉ p` such that `S_f` is standard smooth. Then `S_f` is a regular ring, and `S_p` is a localization of `S_f` at a prime. -/
theorem isRegularLocalRing_of_isSmoothAt [Algebra.FiniteType k S] (p : Ideal S) [p.IsPrime]
    [Algebra.IsSmoothAt k p] : IsRegularLocalRing (Localization.AtPrime p) := by
  have : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k p
  have hreg := isRegularRing_of_isStandardSmooth (k := k) (S := Localization.Away f)
  obtain ⟨Q, hQ⟩ : (⟨p, ‹_›⟩ : PrimeSpectrum S) ∈
      Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact hf
  have hQp : Q.asIdeal.comap (algebraMap S (Localization.Away f)) = p :=
    congrArg PrimeSpectrum.asIdeal hQ
  clear hQ
  subst hQp
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.powers f) (Localization.AtPrime Q.asIdeal) Q.asIdeal
  have := IsRegularRing.isRegularLocalRing_localization Q.asIdeal
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (Q.asIdeal.comap (algebraMap S (Localization.Away f))).primeCompl
      (Localization.AtPrime (Q.asIdeal.comap (algebraMap S (Localization.Away f))))
      (Localization.AtPrime Q.asIdeal)).toRingEquiv.symm

/-- A smooth algebra over a field is a regular ring. This is the affine case of map node SG0000000F. Each prime of `S` is in the smooth locus, so `isRegularLocalRing_of_isSmoothAt` applies. -/
theorem isRegularRing_of_smooth [Algebra.Smooth k S] : IsRegularRing S := by
  have := Algebra.FiniteType.isNoetherianRing k S
  rw [isRegularRing_iff]
  intro p hp
  have hsm : (⟨p, hp⟩ : PrimeSpectrum S) ∈ Algebra.smoothLocus k S := by
    rw [Algebra.smoothLocus_eq_univ]
    trivial
  have : Algebra.IsSmoothAt k p := hsm
  exact isRegularLocalRing_of_isSmoothAt (k := k) p

/-- **A formally smooth local ring is regular.** Let `R` be a local ring that is essentially of finite type and formally smooth over a field `k`. Then `R` is a regular local ring. The ring `R` is the localization of a `k`-algebra `S` of finite type at the prime `p` under the maximal ideal of `R`, so `S` is smooth over `k` at `p`, and `isRegularLocalRing_of_isSmoothAt` applies. -/
theorem isRegularLocalRing_of_formallySmooth {R : Type*} [CommRing R] [Algebra k R] [IsLocalRing R]
    [Algebra.EssFiniteType k R] [Algebra.FormallySmooth k R] : IsRegularLocalRing R := by
  set S₀ := Algebra.EssFiniteType.subalgebra k R
  set p : Ideal S₀ := (IsLocalRing.maximalIdeal R).comap (algebraMap S₀ R)
  have hM : Algebra.EssFiniteType.submonoid k R = p.primeCompl := by
    ext x
    simp only [Algebra.EssFiniteType.submonoid, Submonoid.mem_comap, IsUnit.mem_submonoid_iff,
      Ideal.primeCompl, p, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
      SetLike.mem_coe, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact Iff.rfl
  have : IsLocalization.AtPrime R p := by
    have h := Algebra.EssFiniteType.isLocalization k R
    rw [hM] at h
    exact h
  let e : Localization.AtPrime p ≃ₐ[S₀] R := IsLocalization.algEquiv p.primeCompl _ R
  have : Algebra.FormallySmooth k (Localization.AtPrime p) :=
    .of_equiv (e.restrictScalars k).symm
  have : Algebra.IsSmoothAt k p := this
  have := isRegularLocalRing_of_isSmoothAt (k := k) p
  exact .of_ringEquiv e.toRingEquiv

/-- Let `S` be a smooth algebra over a field. Then each prime of `S` is in the regular locus of `S`. -/
theorem regularLocus_eq_univ_of_smooth [Algebra.Smooth k S] : regularLocus S = Set.univ :=
  have := isRegularRing_of_smooth (k := k) (S := S)
  regularLocus_eq_univ_of_isRegularRing S

end Singularity.Algebra
