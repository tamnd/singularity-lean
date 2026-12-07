/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.NormalizedBlowupGeneric

/-!
# Proposition 6.2.5(2): uniqueness of the factorization through a normalized blowup

Let `X` be a locally Noetherian scheme, `J` an ideal sheaf on `X` whose support is nowhere dense, and `ρ : Y ⟶ X` the normalized blowup of `X` along `J`, the composite of a normalization `ν : Y ⟶ B` and the blowup `b : B ⟶ X`. Let `h : W ⟶ X` be a morphism from a reduced locally Noetherian scheme that preserves generic points and has an invertible inverse image of `J`. This file proves the uniqueness half of Proposition 6.2.5(2) of Volume 10: `h` factors through `ρ` in at most one way.

Let `k` and `k'` be two factorizations. Then `k ≫ ν` and `k' ≫ ν` are two factorizations of `h` through the blowup, so they are equal. Let `U` be a dense open set of `B` over which `ν` is an isomorphism. A generic point `η` of `W` maps to a generic point of `X` off the support of `J`, over which `b` is an isomorphism, so `k (ν η)` is a generic point of `B` and lies in `U`. So the preimage of `U` in `W` is dense, and `k` and `k'` agree on it because `ν` is an isomorphism over `U`. The normalization `ν` is finite, hence separated, and `W` is reduced, so `k = k'`.

## Main results

* `Singularity.closure_mem_irreducibleComponents_of_isOpenImmersion_of_image`: a point in an open set on which a morphism is an open immersion is a generic point if its image is.
* `Singularity.dense_of_forall_closure_mem_irreducibleComponents`: a set that holds the generic point of every irreducible component is dense.
* `Singularity.IsNormalizedBlowup.hom_ext`: the uniqueness in Proposition 6.2.5(2).
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

variable {X Y W : Scheme.{u}}

/-- Let `f : Y ⟶ X` restrict to an open immersion on the open set `O`, and let `y` be a point of `O` whose image is the generic point of an irreducible component of `X`. Then `y` is the generic point of an irreducible component of `Y`. -/
theorem closure_mem_irreducibleComponents_of_isOpenImmersion_of_image (f : Y ⟶ X) (O : Y.Opens)
    [IsOpenImmersion (O.ι ≫ f)] {y : Y} (hy : y ∈ O)
    (hg : closure ({f y} : Set X) ∈ irreducibleComponents X) :
    closure ({y} : Set Y) ∈ irreducibleComponents Y := by
  rw [closure_singleton_mem_irreducibleComponents_iff] at hg ⊢
  intro y' hy'
  have he := (O.ι ≫ f).isOpenEmbedding
  obtain ⟨w, rfl⟩ : y ∈ Set.range O.ι := by rw [Scheme.Opens.range_ι]; exact hy
  obtain ⟨w', rfl⟩ : y' ∈ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]; exact hy'.mem_open O.isOpen hy
  have h2 := hg _ (f.base.hom.map_specializes hy')
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, he.isInducing.specializes_iff] at h2
  exact O.ι.base.hom.map_specializes h2

/-- Let `f : Y ⟶ X` be an isomorphism over the open set `V`, and let `y` be a point over `V` whose image is the generic point of an irreducible component of `X`. Then `y` is the generic point of an irreducible component of `Y`. -/
theorem closure_mem_irreducibleComponents_of_isIso_restrict_of_image (f : Y ⟶ X) (V : X.Opens)
    [IsIso (f ∣_ V)] {y : Y} (hy : f y ∈ V)
    (hg : closure ({f y} : Set X) ∈ irreducibleComponents X) :
    closure ({y} : Set Y) ∈ irreducibleComponents Y := by
  have : IsOpenImmersion ((f ⁻¹ᵁ V).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  exact closure_mem_irreducibleComponents_of_isOpenImmersion_of_image f (f ⁻¹ᵁ V) hy hg

/-- A set of points of a scheme that holds the generic point of every irreducible component is dense. -/
theorem dense_of_forall_closure_mem_irreducibleComponents {O : Set W}
    (hO : ∀ η : W, closure ({η} : Set W) ∈ irreducibleComponents W → η ∈ O) : Dense O := by
  intro w
  obtain ⟨η, hηw, hη⟩ := exists_specializes_closure_mem_irreducibleComponents w
  exact closure_mono (Set.singleton_subset_iff.mpr (hO η hη)) (specializes_iff_mem_closure.mp hηw)

variable {ρ : Y ⟶ X} {J : X.IdealSheafData}

/-- Proposition 6.2.5(2) of Volume 10, uniqueness. Let `ρ : Y ⟶ X` be the normalized blowup of a locally Noetherian scheme along `J`, whose support is nowhere dense. Let `h : W ⟶ X` be a morphism from a reduced locally Noetherian scheme that preserves generic points and has an invertible inverse image of `J`. Then `h` factors through `ρ` in at most one way. -/
theorem IsNormalizedBlowup.hom_ext [IsLocallyNoetherian X] (hJ : IsNowhereDense (J.support : Set X))
    (hρ : IsNormalizedBlowup ρ J) [IsLocallyNoetherian W] [IsReduced W] {h : W ⟶ X}
    (hh : PreservesGenericPoints h) (hinv : IsInvertibleInverseImage h J) {k k' : W ⟶ Y}
    (hk : k ≫ ρ = h) (hk' : k' ≫ ρ = h) : k = k' := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hρ
  have := hb.locallyNoetherian
  have := hν.isFinite
  have := hb.isIso_restrict_supportCompl
  obtain ⟨U, hUd, -, hiso⟩ := hν.birational
  have e : k ≫ ν = k' ≫ ν :=
    (hb.universal W h hinv).unique (by rw [Category.assoc, hk]) (by rw [Category.assoc, hk'])
  have hgen : ∀ η : W, closure ({η} : Set W) ∈ irreducibleComponents W → (k ≫ ν) η ∈ U := by
    intro η hη
    have hX : closure ({b ((k ≫ ν) η)} : Set X) ∈ irreducibleComponents X := by
      rw [← Scheme.Hom.comp_apply, Category.assoc, hk]
      exact hh η hη
    have h1 : b ((k ≫ ν) η) ∈ supportCompl J :=
      notMem_of_isNowhereDense_of_closure_mem_irreducibleComponents hX J.support.isClosed hJ
    exact mem_of_dense_of_closure_mem_irreducibleComponents
      (closure_mem_irreducibleComponents_of_isIso_restrict_of_image b _ h1 hX) U.isOpen hUd
  let O : W.Opens := (k ≫ ν) ⁻¹ᵁ U
  have : IsDominant O.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact dense_of_forall_closure_mem_irreducibleComponents hgen⟩
  refine ext_of_isDominant_of_isSeparated ν e O.ι ?_
  have hr : ∀ k₀ : W ⟶ Y, k₀ ≫ ν = k ≫ ν →
      Set.range (O.ι ≫ k₀).base ⊆ Set.range (ν ⁻¹ᵁ U).ι.base := by
    intro k₀ hk₀
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show ν ((O.ι ≫ k₀) x) ∈ U
    rw [← Scheme.Hom.comp_apply, Category.assoc, hk₀]
    exact x.2
  rw [← IsOpenImmersion.lift_fac _ _ (hr k rfl), ← IsOpenImmersion.lift_fac _ _ (hr k' e.symm)]
  congr 1
  rw [← cancel_mono (ν ∣_ U), ← cancel_mono U.ι]
  simp only [Category.assoc, morphismRestrict_ι]
  rw [IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, Category.assoc,
    Category.assoc, e]

end Singularity
