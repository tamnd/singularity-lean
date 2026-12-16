/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.GenericBase
import Singularity.Monomialization.PBasis.DegreeCount

/-!
# A `p`-basis of a purely transcendental extension

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432 (piece R6 of item 4 over the region frame). Let `L` be generated over `K` by algebraically independent elements `t_1, ..., t_n`, so `L = K(t)`. If `x` is a finite `p`-basis of the ring `K`, then the family `(t, x)` is a `p`-basis of the ring `L` (`Singularity.IsRingPBasis.sumElim_of_algebraicIndependent`). The round frame of item 4 uses this for its function field, with `t` the cube coordinates and `x` a `p`-basis of the base.

The proof is Theorem 3.2.4(a) of the handbook (`Singularity.isPBasis_union_of_algebraicIndependent`), moved from finite sets to finite families. `L` is separable algebraic over `K(t) = L`, the images of `x` and of `t` are disjoint, and both families are injective, so the family `(t, x)` is injective with image the union.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime] [CharP K p]
  [CharP L p]

/-- **A `p`-basis of `K(t)`.** Let `t_1, ..., t_n` be algebraically independent over `K` and generate `L` over `K`. If `x` is a finite `p`-basis of the ring `K`, then the family `(t, x)` is a `p`-basis of the ring `L`. -/
theorem IsRingPBasis.sumElim_of_algebraicIndependent {r n : ℕ} {x : Fin r → K}
    (hx : IsRingPBasis p x) {t : Fin n → L} (ht : AlgebraicIndependent K t)
    (htop : IntermediateField.adjoin K (Set.range t) = ⊤) :
    IsRingPBasis p (Sum.elim t (algebraMap K L ∘ x)) := by
  classical
  haveI : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range t)) L := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin K (Set.range t) := htop ▸ IntermediateField.mem_top
    exact isSeparable_algebraMap (⟨y, hy⟩ : IntermediateField.adjoin K (Set.range t))
  have hB := (isAbsolutePBasis_iff_isPBasis_image hx.injective).mp hx.isAbsolutePBasis
  obtain ⟨hU, hdisj⟩ := isPBasis_union_of_algebraicIndependent ht hB
  have hinj : Function.Injective (Sum.elim t (algebraMap K L ∘ x)) := by
    refine ht.injective.sumElim ((algebraMap K L).injective.comp hx.injective) fun a b h => ?_
    have h2 : (algebraMap K L ∘ x) b ∈ Finset.univ.image t :=
      h ▸ Finset.mem_image_of_mem t (Finset.mem_univ a)
    exact Finset.disjoint_left.1 hdisj
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem x (Finset.mem_univ b))) h2
  have himg : Finset.univ.image (Sum.elim t (algebraMap K L ∘ x)) =
      (Finset.univ.image x).image (algebraMap K L) ∪ Finset.univ.image t := by
    ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a | b, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inl ⟨x b, ⟨b, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨Sum.inr b, rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
  refine IsAbsolutePBasis.isRingPBasis ((isAbsolutePBasis_iff_isPBasis_image hinj).mpr ?_)
  rw [himg]
  exact hU

end Singularity
