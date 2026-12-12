/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ValueTransfer
import Singularity.Frames.LogRegularModel
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.NormalizedBlowupProduct

/-!
# A normalized blowup along a product factors through the first factor

Let `X` be a normal integral Noetherian scheme with universally finite normalizations locally, `I` and `J` ideal sheaves on `X` whose supports are nowhere dense, `ρ : Z ⟶ X` the normalized blowup along `I` and `ρ' : Z' ⟶ X` the normalized blowup along `I J`. This file proves that `ρ'` factors as `σ ≫ ρ` for a unique `σ : Z' ⟶ Z`, and that `σ` is the normalized blowup of `Z` along `J 𝒪_Z`. This is the factorization `Z' → Z → X_T` of step (DS) of the plan for Statement P(a), item DS.4c, at the scheme level.

The proof uses Proposition 6.2.5(3) of Volume 10. The scheme `Z` is Noetherian and integral, the support of `J 𝒪_Z` is nowhere dense, and `Z` has universally finite normalizations locally because `ρ` is proper, hence of finite type. So the normalized blowup `q : Z₂ ⟶ Z` along `J 𝒪_Z` exists (Theorem 6.2.4, `LocallyUniversallyFiniteNormalization.exists_isNormalizedBlowup`), and `q ≫ ρ` is isomorphic over `X` to `ρ'` (`IsNormalizedBlowup.exists_iso_comp`). The map `σ` is the inverse of this isomorphism followed by `q`. It is unique by the universal property of `ρ` (`IsNormalizedBlowup.hom_ext`), since the inverse image of `I` on `Z'` is invertible as a factor of the invertible inverse image of `I J` (`OneBlowup.isInvertibleInverseImage_mul_iff`).

A point of `Z'^beth` over a point `w` of `X^beth` along `σ ≫ ρ` restricts along `σ` to a point of `Z^beth` over `w` along `ρ` (`BethPoint.LiesOver.comap_of_comp`).

## Main results

* `Singularity.IsNormalizedBlowup.exists_factor_of_mul`: the factorization `ρ' = σ ≫ ρ`, with `σ` the normalized blowup along `J 𝒪_Z` and unique.
* `Singularity.LinkFrame.exists_factor_of_mul`: the same on the variety of a link frame, for ideal sheaves with support in the boundary.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- **Factorization of a normalized blowup along a product.** Let `X` be a normal integral Noetherian scheme with universally finite normalizations locally, `I` and `J` ideal sheaves on `X` whose supports are nowhere dense, `ρ : Z ⟶ X` the normalized blowup along `I` and `ρ' : Z' ⟶ X` the normalized blowup along `I J`. Then there is a unique `σ : Z' ⟶ Z` with `σ ≫ ρ = ρ'`, and `σ` is the normalized blowup of `Z` along `J 𝒪_Z`. -/
theorem IsNormalizedBlowup.exists_factor_of_mul [IsIntegral X] [IsNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hN : LocallyUniversallyFiniteNormalization X) {I J : X.IdealSheafData}
    (hI : IsNowhereDense (I.support : Set X)) (hJ : IsNowhereDense (J.support : Set X))
    {Z Z' : Scheme.{u}} {ρ : Z ⟶ X} {ρ' : Z' ⟶ X} (hρ : IsNormalizedBlowup ρ I)
    (hρ' : IsNormalizedBlowup ρ' (I * J)) :
    ∃ σ : Z' ⟶ Z, σ ≫ ρ = ρ' ∧ IsNormalizedBlowup σ (J.comap ρ) ∧
      ∀ σ' : Z' ⟶ Z, σ' ≫ ρ = ρ' → σ' = σ := by
  have := hρ.isProper
  have : IsNoetherian Z := hρ.isNoetherian
  have : IsIntegral Z := hρ.isIntegral hX hI
  have hNZ : LocallyUniversallyFiniteNormalization Z := .of_locallyOfFiniteType ρ hN
  obtain ⟨Z₂, q, hq⟩ :=
    hNZ.exists_isNormalizedBlowup (J.comap ρ) (hρ.isNowhereDense_support_comap hJ)
  obtain ⟨e, he⟩ := hρ.exists_iso_comp hI hJ hq hρ'
  have hσ : e.inv ≫ q ≫ ρ = ρ' := by rw [← he, Iso.inv_hom_id_assoc]
  refine ⟨e.inv ≫ q, by rw [Category.assoc]; exact hσ, hq.iso_hom_comp e.symm,
    fun σ' hσ' => ?_⟩
  -- Uniqueness: the inverse image of `I` on `Z'` is invertible and `ρ'` preserves generic points.
  have := hρ'.isLocallyNoetherian
  have : IsReduced Z' :=
    isReduced_of_isDomain_stalk fun z => (hρ'.isDomain_isIntegrallyClosed z).1
  have hIJ := hρ'.isInvertibleInverseImage (isNowhereDense_support_mul hI hJ)
  have hIZ' := ((OneBlowup.isInvertibleInverseImage_mul_iff ρ' (stalkIdeal_mul I J)).1 hIJ).1
  exact hρ.hom_ext hI hρ'.preservesGenericPoints hIZ' hσ' (by rw [Category.assoc]; exact hσ)

/-- **Factorization of a normalized blowup along a product, on a link frame.** Let `A` be a link frame over `k` and `I`, `J` ideal sheaves on `X` with support in the boundary `V(π)`, for instance stable ideals of `A`. If `ρ : Z ⟶ X` is the normalized blowup along `I` and `ρ' : Z' ⟶ X` the normalized blowup along `I J`, there is a unique `σ : Z' ⟶ Z` with `σ ≫ ρ = ρ'`, and `σ` is the normalized blowup of `Z` along `J 𝒪_Z`. -/
theorem LinkFrame.exists_factor_of_mul {k : Type u} [Field k] (A : LinkFrame.{u} k)
    {I J : A.X.IdealSheafData} (hI : (I.support : Set A.X) ⊆ A.boundary.support)
    (hJ : (J.support : Set A.X) ⊆ A.boundary.support) {Z Z' : Scheme.{u}} {ρ : Z ⟶ A.X}
    {ρ' : Z' ⟶ A.X} (hρ : IsNormalizedBlowup ρ I) (hρ' : IsNormalizedBlowup ρ' (I * J)) :
    ∃ σ : Z' ⟶ Z, σ ≫ ρ = ρ' ∧ IsNormalizedBlowup σ (J.comap ρ) ∧
      ∀ σ' : Z' ⟶ Z, σ' ≫ ρ = ρ' → σ' = σ := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsNoetherian A.X := Reduction.isNoetherian_of_isVariety A.toBase
  have hπ : IsNowhereDense (A.boundary.support : Set A.X) :=
    isNowhereDense_support_of_invertible A.boundary_invertible
  exact hρ.exists_factor_of_mul A.isIntegrallyClosed (.of_field A.toBase) (hπ.mono hI) (hπ.mono hJ)
    hρ'

end Singularity
