/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.AdjoinRootRegular
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The dimension of an affine domain is its transcendence degree

This file proves the affine case of map node SG0000002Y: for a field `k` and a finitely
generated `k`-algebra `A` that is a domain, the Krull dimension of `A` equals the
transcendence degree of `A` over `k`.

The proof uses Noether normalization: there is an injective integral `k`-algebra map
`k[X_1, ..., X_s] → A`. An integral extension with injective structure map has the same Krull
dimension as the base (`Singularity.Algebra.ringKrullDim_eq_of_isIntegral`). The Krull dimension of
`k[X_1, ..., X_s]` is `s`. The transcendence degree of `A` is `s` by additivity of the
transcendence degree in towers, since `A` is algebraic over `k[X_1, ..., X_s]`.

## Main results

* `Singularity.exists_ringKrullDim_eq_and_trdeg_eq`: for a finitely generated domain `A` over a
  field `k` there is a natural number `n` with `dim A = n` and `trdeg_k A = n`.
* `Singularity.ringKrullDim_eq_toENat_trdeg`: for such `A`, `dim A` is the transcendence degree
  of `A` over `k`, seen in `WithBot ℕ∞`.
* `Singularity.ringKrullDim_localization_away_eq`: for a nonzero `f ∈ A`, `dim A_f = dim A`.
* `Singularity.krullDim_isOpen_eq`: each nonempty open subset of `Spec A` has the dimension of `A`.
* `Singularity.ringKrullDim_eq_toENat_trdeg_fractionRing`: `dim A` is the transcendence degree of the function field `Frac A` over `k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

universe u v

open Cardinal

section Affine

variable (k : Type u) (A : Type v) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- Let `A` be a finitely generated domain over a field `k`. Then there is a natural number
`n` such that the Krull dimension of `A` is `n` and the transcendence degree of `A` over `k`
is `n`. -/
theorem exists_ringKrullDim_eq_and_trdeg_eq :
    ∃ n : ℕ, ringKrullDim A = n ∧ Algebra.trdeg k A = n := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  refine ⟨s, ?_, ?_⟩
  · rw [Singularity.Algebra.ringKrullDim_eq_of_isIntegral (R := MvPolynomial (Fin s) k) (B := A),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
  · have h := lift_trdeg_add_eq k (MvPolynomial (Fin s) k) A
    rw [trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A), MvPolynomial.trdeg_of_isDomain] at h
    simpa using h.symm

/-- The Krull dimension of a finitely generated domain `A` over a field `k` equals the
transcendence degree of `A` over `k`, seen in `WithBot ℕ∞`. -/
theorem ringKrullDim_eq_toENat_trdeg :
    ringKrullDim A = ((Algebra.trdeg k A).toENat : WithBot ℕ∞) := by
  obtain ⟨n, h1, h2⟩ := exists_ringKrullDim_eq_and_trdeg_eq k A
  rw [h1, h2, Cardinal.toENat_nat]
  all_goals norm_cast

include k in
/-- Let `A` be a finitely generated domain over a field `k`, and let `f ∈ A` be nonzero. Then the localization `A_f` has the same Krull dimension as `A`. Thus each nonempty basic open subset of `Spec A` has the dimension of `Spec A`. -/
theorem ringKrullDim_localization_away_eq {f : A} (hf : f ≠ 0) :
    ringKrullDim (Localization.Away f) = ringKrullDim A := by
  have hM : Submonoid.powers f ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hf
  have : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hM
  have hA : Algebra.FiniteType A (Localization.Away f) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers f) _
  have : Algebra.FiniteType k (Localization.Away f) :=
    Algebra.FiniteType.trans (S := A) inferInstance hA
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : FaithfulSMul A (Localization.Away f) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsLocalization.injective _ hM)
  have : Algebra.IsAlgebraic A (Localization.Away f) :=
    IsLocalization.isAlgebraic (R := A) (S := Localization.Away f) (M := Submonoid.powers f)
  have h := lift_trdeg_add_eq k A (Localization.Away f)
  rw [trdeg_eq_zero (R := A) (A := Localization.Away f), Cardinal.lift_zero, add_zero,
    Cardinal.lift_inj] at h
  rw [ringKrullDim_eq_toENat_trdeg k (Localization.Away f), ringKrullDim_eq_toENat_trdeg k A, h]

include k in
/-- Let `A` be a finitely generated domain over a field `k`, and let `U` be a nonempty open subset of `Spec A`. Then `U`, with the order of `Spec A`, has the Krull dimension of `A`. This is the affine case of map node SG0000002Y for each nonempty open subset. -/
theorem krullDim_isOpen_eq {U : Set (PrimeSpectrum A)} (hU : IsOpen U) (hne : U.Nonempty) :
    Order.krullDim U = ringKrullDim A := by
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono Subtype.val fun _ _ h => h
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨_, ⟨f, rfl⟩, hxf, hfU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hU
    have hf : f ≠ 0 := by
      rintro rfl
      exact (PrimeSpectrum.mem_basicOpen 0 x).mp hxf x.asIdeal.zero_mem
    rw [← ringKrullDim_localization_away_eq k A hf]
    let g : PrimeSpectrum (Localization.Away f) → U := fun q =>
      ⟨PrimeSpectrum.comap (algebraMap A (Localization.Away f)) q, hfU (by
        show _ ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A))
        rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
        exact ⟨q, rfl⟩)⟩
    have hmono : Monotone g := fun p q h =>
      show (PrimeSpectrum.comap (algebraMap A (Localization.Away f)) p).asIdeal ≤
        (PrimeSpectrum.comap (algebraMap A (Localization.Away f)) q).asIdeal from Ideal.comap_mono h
    exact Order.krullDim_le_of_strictMono g (hmono.strictMono_of_injective fun p q h =>
      PrimeSpectrum.localization_comap_injective (S := Localization.Away f) (Submonoid.powers f)
        (congrArg Subtype.val h))

omit [Algebra.FiniteType k A] in
/-- Let `A` be a domain over a field `k`. Then the function field `Frac A` has the transcendence degree of `A` over `k`, because `Frac A` is algebraic over `A`. -/
theorem trdeg_fractionRing_eq : Algebra.trdeg k (FractionRing A) = Algebra.trdeg k A := by
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : FaithfulSMul A (FractionRing A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective A _)
  have : Algebra.IsAlgebraic A (FractionRing A) :=
    IsLocalization.isAlgebraic (R := A) (S := FractionRing A) (M := nonZeroDivisors A)
  have h := lift_trdeg_add_eq k A (FractionRing A)
  rw [trdeg_eq_zero (R := A) (A := FractionRing A), Cardinal.lift_zero, add_zero,
    Cardinal.lift_inj] at h
  exact h.symm

/-- Let `A` be a finitely generated domain over a field `k`. Then the Krull dimension of `A` is the transcendence degree of the function field `Frac A` over `k`. -/
theorem ringKrullDim_eq_toENat_trdeg_fractionRing :
    ringKrullDim A = ((Algebra.trdeg k (FractionRing A)).toENat : WithBot ℕ∞) := by
  rw [trdeg_fractionRing_eq, ringKrullDim_eq_toENat_trdeg k A]

end Affine

end Singularity
