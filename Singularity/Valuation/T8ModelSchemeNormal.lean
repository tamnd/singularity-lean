/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8ModelSchemeProper

/-!
# The scheme of a normal model is normal

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). The file `Singularity/Valuation/T8ModelSchemeData.lean` glues the charts of a model `M` to the scheme `modelScheme hM`, and it shows that this scheme is regular if and only if the model is regular. This file proves the normal case. The scheme of a model is normal if and only if the model is normal. This is the normal case of part 2 of Proposition 12.14.5 of Volume 9 of the handbook.

A scheme is normal if each of its local rings is an integrally closed domain. A model is normal if each of its charts is integrally closed. The proof mirrors the regular case. The stalk of `Spec A` at a prime `P` is the localization `A_P`. A localization of an integrally closed domain is integrally closed. Conversely, a domain is integrally closed if its localizations at the maximal ideals are integrally closed. So `Spec A` is normal if and only if `A` is integrally closed. The stalks of the scheme of a model are the stalks of its charts, so the scheme is normal if and only if each chart is integrally closed.

With the complete case of `Singularity/Valuation/T8ModelSchemeProper.lean`, this gives the scheme form of a complete normal model. A model is a complete normal model if and only if its scheme is proper over `k` and normal.

## Main definitions

* `IsNormalScheme X`: each local ring of the scheme `X` is an integrally closed domain.
* `IsNormalModel M`: each chart of the model `M` is integrally closed.

## Main results

* `isNormalScheme_spec_iff`: for a domain `R`, the scheme `Spec R` is normal if and only if `R` is integrally closed.
* `isNormalScheme_gluedScheme_iff`: the glued scheme of a family of charts is normal if and only if each chart is normal.
* `isNormalScheme_modelScheme_iff`: the scheme of a model is normal if and only if the model is normal.
* `isCompleteNormalModel_iff_isProper_and_isNormalScheme`: a model is a complete normal model if and only if its scheme is proper over `k` and normal.

## The choices

Mathlib has no notion of a normal scheme. So this file defines one, in the form of `Singularity.IsRegularScheme`: each stalk is an integrally closed domain. The domain condition is part of the definition. The stalks of the scheme of a model are subrings of `K`, so they are domains in any case.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977, Chapter II, Exercise 3.8.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 9, Proposition 12.14.5.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.T8ModelSchemeNormal

open T8Statements T8ModelSchemeData T8ModelScheme T8ModelSchemeSeparated T8ModelSchemeProper
  T8FundamentalLocus T8Reductions

/-- The scheme `X` is normal: each local ring of `X` is an integrally closed domain. -/
def IsNormalScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

/-- A ring that is isomorphic to an integrally closed domain is an integrally closed domain. -/
theorem isDomain_and_isIntegrallyClosed_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : IsDomain S ∧ IsIntegrallyClosed S) :
    IsDomain R ∧ IsIntegrallyClosed R := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨MulEquiv.isDomain S e.toMulEquiv, IsIntegrallyClosed.of_equiv e.symm⟩

/-! ### The normal affine schemes -/

section Spec

variable (R : CommRingCat.{u}) [IsDomain R]

/-- For a domain `R`, the stalk of `Spec R` at each prime is an integrally closed domain if and only if `R` is integrally closed. -/
theorem isNormalScheme_spec_iff : IsNormalScheme (Spec R) ↔ IsIntegrallyClosed R := by
  constructor
  · intro h
    refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
    have := (h ⟨p, hp.isPrime⟩).2
    exact IsIntegrallyClosed.of_equiv (stalkEquivLocalization R ⟨p, hp.isPrime⟩)
  · intro _ (x : PrimeSpectrum R)
    have : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
      isIntegrallyClosed_of_isLocalization _ x.asIdeal.primeCompl
        x.asIdeal.primeCompl_le_nonZeroDivisors
    exact isDomain_and_isIntegrallyClosed_of_ringEquiv (stalkEquivLocalization R x)
      ⟨inferInstance, this⟩

end Spec

/-! ### The glued scheme of a family of charts -/

section Glued

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {J : Type u} (A : J → Subalgebra k K) (hA : ∀ i, (A i).FG)

/-- **The glued scheme is normal if and only if each chart is normal.** -/
theorem isNormalScheme_gluedScheme_iff :
    IsNormalScheme (gluedScheme A hA) ↔ ∀ i, IsNormalScheme (Spec (CommRingCat.of (A i))) := by
  constructor
  · intro h i y
    exact isDomain_and_isIntegrallyClosed_of_ringEquiv (stalkChartEquiv A hA i y).symm
      (h (chartι A hA i y))
  · intro h x
    obtain ⟨i, y, rfl⟩ := exists_chartι_eq A hA x
    exact isDomain_and_isIntegrallyClosed_of_ringEquiv (stalkChartEquiv A hA i y) (h i y)

end Glued

/-! ### The scheme of a model -/

section Model

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The model `M` is normal: each chart of `M` is integrally closed. -/
def IsNormalModel (M : Set (Subalgebra k K)) : Prop :=
  ∀ A ∈ M, IsIntegrallyClosed A

variable {M : Set (Subalgebra k K)} (hM : IsModel k M)

/-- For a chart `A ⊆ K`, the scheme `Spec A` is normal if and only if `A` is integrally closed. -/
theorem isNormalScheme_spec_subalgebra_iff (A : Subalgebra k K) :
    IsNormalScheme (Spec (CommRingCat.of A)) ↔ IsIntegrallyClosed A :=
  haveI : IsDomain (CommRingCat.of A) := inferInstanceAs (IsDomain A)
  isNormalScheme_spec_iff (CommRingCat.of A)

/-- **The scheme of a model is normal if and only if the model is normal.** This is the normal case of part 2 of Proposition 12.14.5 of Volume 9 of the handbook. -/
theorem isNormalScheme_modelScheme_iff : IsNormalScheme (modelScheme hM) ↔ IsNormalModel M := by
  refine (isNormalScheme_gluedScheme_iff _ (fg_of_isModel hM)).trans ?_
  constructor
  · intro h A hA
    exact (isNormalScheme_spec_subalgebra_iff A).mp (h ⟨A, hA⟩)
  · intro h A
    exact (isNormalScheme_spec_subalgebra_iff (A : Subalgebra k K)).mpr (h A A.2)

/-- **A model is a complete normal model if and only if its scheme is proper over `k` and normal.** This is the scheme form of `Singularity.IsCompleteNormalModel`, from part 2 of Proposition 12.14.5 of Volume 9 of the handbook. -/
theorem isCompleteNormalModel_iff_isProper_and_isNormalScheme :
    IsCompleteNormalModel k M ↔ IsProper (modelToSpec hM) ∧ IsNormalScheme (modelScheme hM) := by
  rw [isProper_modelToSpec_iff, isNormalScheme_modelScheme_iff, isCompleteNormalModel_iff]
  constructor
  · rintro ⟨-, hN, hC⟩
    exact ⟨⟨hM, hC⟩, hN⟩
  · rintro ⟨⟨-, hC⟩, hN⟩
    exact ⟨hM, hN, hC⟩

end Model

end Singularity.T8ModelSchemeNormal
