/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Statements
import Singularity.Valuation.OstrowskiCases
import Singularity.Algebra.RegularLocusField

/-!
# The regular locus of a model of Zariski is open

Target T8, box B6 of milestone S16 (#686). Target T8 is Conjecture 2.9.7 of Volume 9 of the handbook (`Singularity.T8Statements.PatchFour`). Box B6 is the openness of the regular locus of a finitely generated algebra over a field (Volume 1, Theorem 5.3.3). This file proves it in the form that the models of Zariski of `Singularity/Valuation/T8Statements.lean` use, with no hypothesis. Then it removes the hypothesis of openness from `Singularity.exists_finset_affineModel_regularCenter`, the affine form of Volume 3, Proposition 4.1.2 (box C1).

## Main results

* `isOpen_regularLocus_of_fg`: let `A` be a finitely generated `k`-subalgebra of `K`. Then the regular locus of `A` is open in `Spec A`.
* `isOpen_regularLocus_of_isAffineModel`: the hypothesis `hopen` of `Singularity.exists_finset_affineModel_regularCenter`, in its exact form. The regular locus of each affine model of `K/k` is open.
* `exists_finset_affineModel_regularCenter_of_hasLocalUniformization`: Volume 3, Proposition 4.1.2, in the affine form, with local uniformization as the only hypothesis. If each valuation of `K/k` has local uniformization, then there are finitely many affine models of `K/k` such that each valuation of `K/k` has a regular center on one of them.
* `isOpen_regularCenterSet`: for a finitely generated `k`-subalgebra `A` of `K`, the set of the points of `ZR(K/k)` with a regular center on `Spec A` is open.
* `isOpen_setOf_hasRegularCenterOn`: for a model `M` of `K/k`, the set of the points of `ZR(K/k)` with a regular center on `M` is open.
* `isOpen_regularLocus_of_isModel`: the regular locus of each chart of a model is open.

## The choices

The library already proves the openness of the regular locus for an algebra `R` of finite type over a field `k`, in each characteristic and over each field, perfect or not (`Singularity.Algebra.isOpen_regularLocus_of_field`, Volume 1, Theorem 1.9.5). The proof uses the criterion of Nagata (Volume 1, Theorem 1.7.7) and generic regularity (Volume 1, Theorem 1.9.4). That theorem asks that `k` and `R` are in the same universe. In the models of Zariski, the field `k` and the function field `K` can be in different universes, and the chart `A` is in the universe of `K`. So this file replaces `k` by its image `k₀` in `K`, a subfield of `K`. The chart `A` contains `k₀`, and `A` is a finitely generated `k₀`-algebra, because the generators of `A` over `k` also generate `A` over `k₀` (`Algebra.FiniteType.of_restrictScalars_finiteType`). Then the theorem of the library applies to `k₀` and `A`.

The regular locus of `A` is `Singularity.Algebra.regularLocus A`, the set of the primes `P` of `A` such that `A_P` is a regular local ring. This is the set in the hypothesis `hopen` of `Singularity.exists_finset_affineModel_regularCenter`, with the same definition, so no translation is needed.

## References

* The handbook, Volume 1, Theorem 5.3.3 (the regular locus of a scheme locally of finite type over a quasi-excellent ring is open), Theorem 1.9.5 (the case of a field, proved in the library), Theorem 1.7.7 (the criterion of Nagata) and Theorem 1.9.4 (generic regularity).
* The handbook, Volume 3, Proposition 4.1.2, and Volume 9, Proposition 2.9.2, part 1 (the compactness step).
* [Mat] H. Matsumura, *Commutative ring theory*, Cambridge Studies in Advanced Mathematics 8, 1986, Section 24.
-/

namespace Singularity.T8RegularLocus

open T8Statements

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Box B6.** Let `A` be a finitely generated `k`-subalgebra of `K`. Then the regular locus of `A` is open in `Spec A` (Volume 1, Theorem 5.3.3). The docstring of the file explains the change of the base field from `k` to its image `k₀` in `K`. -/
theorem isOpen_regularLocus_of_fg (A : Subalgebra k K) (hA : A.FG) :
    IsOpen (Singularity.Algebra.regularLocus A) := by
  let k₀ : Subfield K := (algebraMap k K).fieldRange
  let : Algebra k k₀ := (algebraMap k K).rangeRestrictField.toAlgebra
  have hk₀ : ∀ x : k₀, (x : K) ∈ A := by
    rintro ⟨x, c, rfl⟩
    exact A.algebraMap_mem c
  let : Algebra k₀ A := (k₀.subtype.codRestrict A hk₀).toAlgebra
  have : IsScalarTower k k₀ A := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have : _root_.Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  have : _root_.Algebra.FiniteType k₀ A :=
    _root_.Algebra.FiniteType.of_restrictScalars_finiteType (R := k) (S := k₀) (A := A)
  exact Singularity.Algebra.isOpen_regularLocus_of_field k₀ A

/-- The hypothesis `hopen` of `Singularity.exists_finset_affineModel_regularCenter` holds: the regular locus of each affine model of `K/k` is open. -/
theorem isOpen_regularLocus_of_isAffineModel :
    ∀ A : Subalgebra k K, IsAffineModel A →
      IsOpen {P : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} :=
  fun A hA => isOpen_regularLocus_of_fg A hA.1

/-- Volume 3, Proposition 4.1.2, in the affine form, with no hypothesis of openness. Assume that each valuation of `K/k` has local uniformization. Then there are finitely many affine models `A_1, ..., A_m` of `K/k` such that each valuation of `K/k` has a regular center on some `Spec A_i`. -/
theorem exists_finset_affineModel_regularCenter_of_hasLocalUniformization
    (hLU : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
      HasLocalUniformization k V) :
    ∃ t : Finset (Subalgebra k K), (∀ A ∈ t, IsAffineModel A) ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
        ∃ A ∈ t, ∃ h : ∀ a : A, (a : K) ∈ V,
          IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h)) :=
  exists_finset_affineModel_regularCenter hLU isOpen_regularLocus_of_isAffineModel

/-- For a finitely generated `k`-subalgebra `A` of `K`, the set of the points of `ZR(K/k)` with a regular center on `Spec A` is open. -/
theorem isOpen_regularCenterSet (A : Subalgebra k K) (hA : A.FG) :
    IsOpen (regularCenterSet A) :=
  isOpen_setOf_regularCenter A hA (isOpen_regularLocus_of_fg A hA)

/-- The set of the points of `ZR(K/k)` with a regular center on `M` is the union, over the charts `A` of `M`, of the sets of the points with a regular center on `Spec A`. -/
theorem setOf_hasRegularCenterOn_eq (M : Set (Subalgebra k K)) :
    {w : ZariskiRiemann k K | HasRegularCenterOn w.toValuationSubring M} =
      ⋃ A ∈ M, regularCenterSet A := by
  ext w
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨A, hA, h, hreg⟩
    exact ⟨A, hA, h, hreg⟩
  · rintro ⟨A, hA, h, hreg⟩
    exact ⟨A, hA, h, hreg⟩

/-- Let `M` be a set of finitely generated `k`-subalgebras of `K`. Then the set of the points of `ZR(K/k)` with a regular center on `M` is open. -/
theorem isOpen_setOf_hasRegularCenterOn (M : Set (Subalgebra k K)) (hM : ∀ A ∈ M, A.FG) :
    IsOpen {w : ZariskiRiemann k K | HasRegularCenterOn w.toValuationSubring M} := by
  rw [setOf_hasRegularCenterOn_eq]
  exact isOpen_biUnion fun A hA => isOpen_regularCenterSet A (hM A hA)

/-- For a model `M` of `K/k`, the set of the points of `ZR(K/k)` with a regular center on `M` is open. This is the regular locus of `M`, seen in `ZR(K/k)`. -/
theorem isOpen_setOf_hasRegularCenterOn_of_isModel {M : Set (Subalgebra k K)}
    (hM : IsModel k M) :
    IsOpen {w : ZariskiRiemann k K | HasRegularCenterOn w.toValuationSubring M} :=
  isOpen_setOf_hasRegularCenterOn M fun A hA => (hM.2.2.1 A hA).1

/-- The regular locus of each chart of a model of `K/k` is open. -/
theorem isOpen_regularLocus_of_isModel {M : Set (Subalgebra k K)} (hM : IsModel k M)
    {A : Subalgebra k K} (hA : A ∈ M) : IsOpen (Singularity.Algebra.regularLocus A) :=
  isOpen_regularLocus_of_fg A (hM.2.2.1 A hA).1

end Singularity.T8RegularLocus
