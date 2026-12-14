/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.AlgebraicHomogeneous
import Singularity.Charts.Letter.Additive.Defs

/-!
# Supports in the vector group

Statement C, issue #1435 (R1 block B3.3). The automorphisms of `κ` over `L` act on the vector
group `Multiplicative (ι → κ)` coordinate by coordinate, through the scoped instance
`Singularity.Charts.Letter.algEquivMultiplicativePi`. This file proves the first facts about the
supports of this action in the algebraic matroid of `κ` over `L`.

* `Singularity.Charts.Letter.toAdd_algEquiv_smul`: the action in coordinates.
* `Singularity.Charts.Letter.multiplicativePi_ext`: two vectors with the same coordinates are
  equal.
* `Singularity.Charts.Letter.supports_of_range_subset`: a set that holds every coordinate of a
  vector supports it.
* `Singularity.Charts.Letter.eRk_range_le_card`: in any matroid, the coordinates of a vector with
  finitely many indices have rank at most the number of indices.
* `Singularity.Charts.Letter.hasBoundedSupport_pi`: every vector is supported by a flat of rank at
  most the number of indices.
* `Singularity.Charts.Letter.leastSupport_pi_subset`: when `κ` is algebraically closed of
  infinite rank over `L`, the least support of a vector lies in the closure of its coordinates.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Matroid

universe u v w

section

variable {κ : Type v} {ι : Type w}

/-- Two vectors are equal when all their coordinates agree. -/
theorem multiplicativePi_ext {x y : Multiplicative (ι → κ)}
    (h : ∀ i, Multiplicative.toAdd x i = Multiplicative.toAdd y i) : x = y :=
  Multiplicative.toAdd.injective (funext h)

/-- In any matroid on `κ`, the range of a vector with finitely many indices has rank at most the
number of indices. -/
theorem eRk_range_le_card [Fintype ι] (M : Matroid κ) (x : ι → κ) :
    M.eRk (range x) ≤ Fintype.card ι := by
  calc M.eRk (range x) ≤ (range x).encard := M.eRk_le_encard _
    _ ≤ (univ : Set ι).encard := by
      rw [← image_univ]
      exact encard_image_le x univ
    _ = Fintype.card ι := by simp

variable {L : Type u} [Field L] [Field κ] [Algebra L κ]

/-- An automorphism acts on a vector through each coordinate. -/
@[simp] theorem toAdd_algEquiv_smul (σ : κ ≃ₐ[L] κ) (z : Multiplicative (ι → κ)) (i : ι) :
    Multiplicative.toAdd (σ • z) i = σ (Multiplicative.toAdd z i) :=
  rfl

/-- A set that holds all the coordinates of `z` supports `z`. -/
theorem supports_of_range_subset {S : Set κ} (z : Multiplicative (ι → κ))
    (hz : range (Multiplicative.toAdd z) ⊆ S) : MulAction.Supports (κ ≃ₐ[L] κ) S z := by
  intro σ hσ
  refine multiplicativePi_ext fun i => ?_
  rw [toAdd_algEquiv_smul]
  exact hσ (hz (mem_range_self i))

/-- The vector group has supports of rank at most the number of indices: the closure of the
coordinates is such a support. -/
theorem hasBoundedSupport_pi [Fintype ι] :
    Dimension.HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (Multiplicative (ι → κ)) (Fintype.card ι) := by
  intro z
  have hsub : range (Multiplicative.toAdd z) ⊆
      (AlgebraicIndependent.matroid L κ).closure (range (Multiplicative.toAdd z)) :=
    (AlgebraicIndependent.matroid L κ).subset_closure _ (subset_univ _)
  refine ⟨_, Matroid.isFlat_closure _, ?_, supports_of_range_subset z hsub⟩
  rw [Matroid.eRk_closure_eq]
  exact eRk_range_le_card _ _

/-- The least support of a vector lies in the closure of its coordinates. -/
theorem leastSupport_pi_subset [IsAlgClosed κ] [Fintype ι]
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (z : Multiplicative (ι → κ)) :
    Dimension.leastSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) z ⊆
      (AlgebraicIndependent.matroid L κ).closure (range (Multiplicative.toAdd z)) :=
  Dimension.leastSupport_subset_closure (Dimension.isHomogeneousAction_algebraicMatroid hinf)
    hasBoundedSupport_pi
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range _))
    (supports_of_range_subset z subset_rfl)

end

end Singularity.Charts.Letter
