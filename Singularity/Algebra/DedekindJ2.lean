/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.RegularLocusJ2
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# A Dedekind domain of characteristic zero is J-2

This file proves Volume 1, Theorem 5.2.3 of the handbook for a Dedekind domain. Let `A` be a Dedekind domain whose field of fractions has characteristic `0`, for example `ℤ`. Then `A` is J-2: the regular locus of each finitely generated `A`-algebra is open.

By the criterion of Nagata, it is enough to show that each domain `D` of finite type over `A` is generically regular: there is `f ≠ 0` in `D` such that `D(f)` is in the regular locus of `D`. There are two cases.

* The map `A → D` is not injective. Then its kernel `p` is a nonzero prime of `A`, so `p` is maximal. The ring `D` is of finite type over the field `A / p`, and generic regularity over a field is `Singularity.Algebra.exists_ne_zero_basicOpen_subset_regularLocus_of_finiteType`.
* The map `A → D` is injective. Let `T` generate `D` over `A`. A subset `t` of `T` is a transcendence basis of `D` over `A`. Let `A₀ = A[t]`. It is isomorphic to a polynomial ring over `A` in finitely many variables, so it is a regular ring and it is integrally closed. The ring `D` is algebraic over `A₀`. Thus a nonzero `g` in `A₀` makes each element of `T` integral over `(A₀)_g`. Then `D_g` is finite over `(A₀)_g`. The field of fractions of `(A₀)_g` has characteristic `0`, so the extension of fields of fractions is separable. The result over a regular base, `Singularity.Algebra.exists_ne_zero_basicOpen_subset_regularLocus`, gives generic regularity of `D_g`, and thus of `D`.

The second case uses only that `A` is a regular domain of characteristic `0` that is integrally closed. The first case uses that each nonzero prime of `A` is maximal.

## Main results

* `Singularity.Algebra.isIntegrallyClosed_mvPolynomial`: a polynomial ring in finitely many variables over an integrally closed domain is integrally closed.
* `Singularity.Algebra.exists_ne_zero_basicOpen_subset_regularLocus_of_isAlgebraic`: generic regularity for a domain of finite type and algebraic over a regular integrally closed domain of characteristic `0`.
* `Singularity.Algebra.exists_ne_zero_basicOpen_subset_regularLocus_of_injective`: generic regularity for a domain of finite type over a regular integrally closed domain `R` of characteristic `0`, when the map from `R` is injective.
* `Singularity.Algebra.exists_ne_zero_basicOpen_subset_regularLocus_of_isDedekindDomain`: generic regularity for a domain of finite type over a Dedekind domain whose field of fractions has characteristic `0`.
* `Singularity.Algebra.isJ2_of_isDedekindDomain`: a Dedekind domain whose field of fractions has characteristic `0` is J-2. This is Theorem 5.2.3 for such a ring.
* `Singularity.Algebra.isJ2_int`: the ring `ℤ` is J-2.
* `Singularity.Algebra.isJ2_of_finiteType_isDedekindDomain`: a finitely generated algebra over such a Dedekind domain is J-2.
* `Singularity.Algebra.regularLocus_isOpen_of_isDedekindDomain`: the regular locus of a scheme locally of finite type over `Spec A` is open.

## What is not proved

Theorem 5.2.3 for a complete local ring and for a general quasi-excellent ring is not proved here. The case of a Dedekind domain of positive characteristic is not proved.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Section 24 and Section 32.
* [Stacks] The Stacks project, Tags 07P7 and 07PJ.
-/

open AlgebraicGeometry

open scoped nonZeroDivisors

universe u

namespace Singularity.Algebra

/-- A polynomial ring in `n` variables over an integrally closed domain is integrally closed. The proof is by induction on `n`, with the case of one variable from Mathlib. -/
theorem isIntegrallyClosed_mvPolynomial_fin (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | succ n ih =>
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv

/-- A polynomial ring in finitely many variables over an integrally closed domain is integrally closed. -/
theorem isIntegrallyClosed_mvPolynomial (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (σ : Type*) [Finite σ] : IsIntegrallyClosed (MvPolynomial σ R) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have := isIntegrallyClosed_mvPolynomial_fin R n
  exact IsIntegrallyClosed.of_equiv (MvPolynomial.renameEquiv R e).symm.toRingEquiv

/-- Generic regularity over a regular base, for an algebraic extension. Let `R` be a regular domain of characteristic `0` that is integrally closed. Let `D` be a domain of finite type over `R`, such that `R → D` is injective and `D` is algebraic over `R`. Then there is `f ≠ 0` in `D` such that `D(f)` is in the regular locus of `D`.

A nonzero `g` in `R` makes each generator of `D` integral over `R_g`. Then `D_g` is finite over `R_g`, and the result over a regular base applies. -/
theorem exists_ne_zero_basicOpen_subset_regularLocus_of_isAlgebraic {R D : Type u} [CommRing R]
    [IsDomain R] [IsRegularRing R] [IsIntegrallyClosed R] [CharZero R] [CommRing D] [IsDomain D]
    [Algebra R D] [Algebra.FiniteType R D] [Algebra.IsAlgebraic R D]
    (hinj : Function.Injective (algebraMap R D)) :
    ∃ f : D, f ≠ 0 ∧ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum D)) ⊆ regularLocus D := by
  classical
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := R) (A := D)
  obtain ⟨g, hg0, hgT⟩ := Algebra.IsAlgebraic.exists_integral_multiples (R := R) T
  have hφg : algebraMap R D g ≠ 0 := (map_ne_zero_iff _ hinj).mpr hg0
  let A := Localization.Away g
  let B := Localization (Algebra.algebraMapSubmonoid D (Submonoid.powers g))
  have hpow : Algebra.algebraMapSubmonoid D (Submonoid.powers g) =
      Submonoid.powers (algebraMap R D g) := Submonoid.map_powers _ _
  have hleA : Submonoid.powers g ≤ R⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors hg0
  have hleB : Algebra.algebraMapSubmonoid D (Submonoid.powers g) ≤ D⁰ := by
    rw [hpow]
    exact powers_le_nonZeroDivisors_of_noZeroDivisors hφg
  have : IsDomain A := IsLocalization.isDomain_localization hleA
  have : IsDomain B := IsLocalization.isDomain_localization hleB
  have : IsLocalization.Away (algebraMap R D g) B := by
    unfold IsLocalization.Away
    rw [← hpow]
    infer_instance
  -- The ring `B` is integral over `A`.
  have hT' : ∀ t ∈ T, IsIntegral A (algebraMap D B t) := by
    intro t ht
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := A) g
    refine IsIntegral.of_mul_unit (r := ↑u⁻¹) (y := algebraMap A B u) ?_ ?_
    · rw [← map_mul, Units.inv_mul, map_one]
    · rw [hu, ← IsScalarTower.algebraMap_apply R A B, IsScalarTower.algebraMap_apply R D B,
        ← map_mul, mul_comm, ← Algebra.smul_def]
      exact ((hgT t ht).map (IsScalarTower.toAlgHom R D B)).tower_top
  have hD : ∀ z : D, IsIntegral A (algebraMap D B z) := by
    intro z
    have hz : z ∈ Algebra.adjoin R (T : Set D) := hT ▸ Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | mem t ht => exact hT' t ht
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply R D B, IsScalarTower.algebraMap_apply R A B]
      exact isIntegral_algebraMap
    | add _ _ _ _ h1 h2 =>
      rw [map_add]
      exact h1.add h2
    | mul _ _ _ _ h1 h2 =>
      rw [map_mul]
      exact h1.mul h2
  have : Algebra.IsIntegral A B := by
    constructor
    intro z
    obtain ⟨⟨w, _, n, rfl⟩, hw⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R D g)) z
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := A) g).pow n
    refine IsIntegral.of_mul_unit (r := ↑u⁻¹) (y := algebraMap A B u) ?_ ?_
    · rw [← map_mul, Units.inv_mul, map_one]
    · rw [hu, ← map_pow, ← IsScalarTower.algebraMap_apply R A B,
        IsScalarTower.algebraMap_apply R D B, map_pow]
      have hw' : z * algebraMap D B (algebraMap R D g ^ n) = algebraMap D B w := hw
      rw [hw']
      exact hD w
  -- The ring `B` is finite over `A`.
  have : Algebra.FiniteType D B :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (algebraMap R D g)) B
  have : Algebra.FiniteType R B := Algebra.FiniteType.trans (S := D) inferInstance inferInstance
  have : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType R A B
  have : Module.Finite A B := Algebra.IsIntegral.finite
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (localizationAlgebra_injective (M := Submonoid.powers g) (S := D) (Rₘ := A) (Sₘ := B) hinj)
  -- The ring `A` is regular, integrally closed, and of characteristic `0`.
  have : IsRegularRing A := isRegularRing_of_isLocalization (Submonoid.powers g)
  have : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A (Submonoid.powers g) hleA
  have : CharZero (FractionRing A) := by
    have hi : Function.Injective ((algebraMap A (FractionRing A)).comp (algebraMap R A)) :=
      (IsFractionRing.injective A (FractionRing A)).comp (IsLocalization.injective A hleA)
    exact (RingHom.charZero_iff hi).mp inferInstance
  exact exists_ne_zero_basicOpen_subset_regularLocus_of_away (algebraMap R D g)
    (exists_ne_zero_basicOpen_subset_regularLocus (A := A) (B := B))

/-- Generic regularity over a regular base. Let `R` be a regular domain of characteristic `0` that is integrally closed. Let `D` be a domain of finite type over `R` such that `R → D` is injective. Then there is `f ≠ 0` in `D` such that `D(f)` is in the regular locus of `D`.

A subset `t` of a finite set of generators of `D` is a transcendence basis of `D` over `R`. The ring `R[t]` is a polynomial ring over `R`, so it is regular and integrally closed, and `D` is algebraic over it. -/
theorem exists_ne_zero_basicOpen_subset_regularLocus_of_injective {R D : Type u} [CommRing R]
    [IsDomain R] [IsRegularRing R] [IsIntegrallyClosed R] [CharZero R] [CommRing D] [IsDomain D]
    [Algebra R D] [Algebra.FiniteType R D] (hinj : Function.Injective (algebraMap R D)) :
    ∃ f : D, f ≠ 0 ∧ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum D)) ⊆ regularLocus D := by
  classical
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := R) (A := D)
  have : FaithfulSMul R D := (faithfulSMul_iff_algebraMap_injective R D).mpr hinj
  have : Algebra.IsAlgebraic (Algebra.adjoin R (T : Set D)) D := by
    constructor
    intro d
    have hd : d ∈ Algebra.adjoin R (T : Set D) := hT ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨d, hd⟩ : Algebra.adjoin R (T : Set D))
  obtain ⟨t, htT, ht⟩ := exists_isTranscendenceBasis_subset (R := R) (T : Set D)
  have : Finite t := (T.finite_toSet.subset htT).to_subtype
  let A₀ := Algebra.adjoin R (Set.range ((↑) : t → D))
  let e : MvPolynomial t R ≃ₐ[R] A₀ := ht.1.aevalEquiv
  have : IsRegularRing A₀ := IsRegularRing.of_ringEquiv e.toRingEquiv
  have : IsIntegrallyClosed (MvPolynomial t R) := isIntegrallyClosed_mvPolynomial R t
  have : IsIntegrallyClosed A₀ := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : CharZero A₀ := by
    have hi : Function.Injective (algebraMap R A₀) := fun a b h => hinj (congrArg Subtype.val h)
    exact (RingHom.charZero_iff hi).mp inferInstance
  have : Algebra.FiniteType A₀ D := Algebra.FiniteType.of_restrictScalars_finiteType R A₀ D
  have : Algebra.IsAlgebraic A₀ D := ht.isAlgebraic
  exact exists_ne_zero_basicOpen_subset_regularLocus_of_isAlgebraic (R := A₀)
    fun a b h => Subtype.ext h

/-- Generic regularity over a Dedekind domain. Let `A` be a Dedekind domain whose field of fractions has characteristic `0`, and let `D` be a domain of finite type over `A`. Then there is `f ≠ 0` in `D` such that `D(f)` is in the regular locus of `D`.

If `A → D` is injective, this is `exists_ne_zero_basicOpen_subset_regularLocus_of_injective`. If not, the kernel is a nonzero prime of `A`, so it is a maximal ideal `m`, and `D` is of finite type over the field `A / m`. -/
theorem exists_ne_zero_basicOpen_subset_regularLocus_of_isDedekindDomain (A : Type u)
    [CommRing A] [IsDedekindDomain A] [CharZero (FractionRing A)] (D : Type u) [CommRing D]
    [IsDomain D] [Algebra A D] [Algebra.FiniteType A D] :
    ∃ f : D, f ≠ 0 ∧ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum D)) ⊆ regularLocus D := by
  by_cases hinj : Function.Injective (algebraMap A D)
  · have : CharZero A :=
      (RingHom.charZero_iff (IsFractionRing.injective A (FractionRing A))).mpr inferInstance
    exact exists_ne_zero_basicOpen_subset_regularLocus_of_injective hinj
  · let p := RingHom.ker (algebraMap A D)
    have hp : p.IsPrime := RingHom.ker_isPrime _
    have hp0 : p ≠ ⊥ := fun h => hinj ((RingHom.injective_iff_ker_eq_bot _).mpr h)
    have : p.IsMaximal := hp.isMaximal hp0
    let k := A ⧸ p
    let _ : Field k := Ideal.Quotient.field p
    let _ : Algebra k D :=
      (Ideal.Quotient.lift p (algebraMap A D) fun a ha => RingHom.mem_ker.mp ha).toAlgebra
    have : IsScalarTower A k D := IsScalarTower.of_algebraMap_eq fun a => rfl
    have : Algebra.FiniteType k D := Algebra.FiniteType.of_restrictScalars_finiteType A k D
    exact exists_ne_zero_basicOpen_subset_regularLocus_of_finiteType k D

/-- A Dedekind domain whose field of fractions has characteristic `0` is J-2. This is Volume 1, Theorem 5.2.3 of the handbook for such a ring. The proof uses generic regularity and the criterion of Nagata. -/
theorem isJ2_of_isDedekindDomain (A : Type u) [CommRing A] [IsDedekindDomain A]
    [CharZero (FractionRing A)] : IsJ2 A := by
  intro B _ _ _
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  show IsOpen (regularLocus B)
  refine isOpen_regularLocus_of_exists_isOpen fun p _ => ?_
  obtain ⟨f, hf, hsub⟩ :=
    exists_ne_zero_basicOpen_subset_regularLocus_of_isDedekindDomain A (B ⧸ p.asIdeal)
  refine ⟨_, (PrimeSpectrum.basicOpen f).isOpen, ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩, hsub⟩
  simpa [PrimeSpectrum.mem_basicOpen] using hf

/-- The ring `ℤ` is J-2. -/
theorem isJ2_int : IsJ2 ℤ := by
  have : CharZero (FractionRing ℤ) :=
    (RingHom.charZero_iff (IsFractionRing.injective ℤ (FractionRing ℤ))).mp inferInstance
  exact isJ2_of_isDedekindDomain ℤ

/-- Let `A` be a Dedekind domain whose field of fractions has characteristic `0`. Then each finitely generated `A`-algebra is J-2. -/
theorem isJ2_of_finiteType_isDedekindDomain (A : Type u) [CommRing A] [IsDedekindDomain A]
    [CharZero (FractionRing A)] (B : Type u) [CommRing B] [Algebra A B] [Algebra.FiniteType A B] :
    IsJ2 B :=
  (isJ2_of_isDedekindDomain A).of_finiteType B

/-- Let `A` be a Dedekind domain whose field of fractions has characteristic `0`, and let `X` be a scheme locally of finite type over `Spec A`. Then the regular locus of `X` is open. This is Theorem 5.3.3 for such a ring. -/
theorem regularLocus_isOpen_of_isDedekindDomain (A : Type u) [CommRing A] [IsDedekindDomain A]
    [CharZero (FractionRing A)] (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType f] :
    IsOpen (Singularity.regularLocus X) :=
  Singularity.regularLocus_isOpen_of_isJ2 (isJ2_of_isDedekindDomain A) X f

end Singularity.Algebra
