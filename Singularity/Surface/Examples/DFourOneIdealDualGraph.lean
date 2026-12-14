/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Star
import Singularity.Link.SkeletonClosed
import Singularity.Surface.Examples.DFourOneIdealComponents

/-!
# The dual graph of the boundary in Proposition 2.5.2

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2.

Let `A = k[x, y, z]/(z^2 + x^3 + y^3)`, let `ω ∈ k` satisfy `ω^2 + ω + 1 = 0` with `3 ≠ 0` in
`k`, and let `w : W ⟶ X = Spec A` be the blowup along `𝔪 J`. The boundary of `W`, the support of
`𝔪 𝒪_W`, is `Ẽ ∪ F_0 ∪ F_1 ∪ F_2`, where `Ẽ` and `F_i` are the closures of the points `η_Ẽ` and
`η_{F_i}` (`Singularity.DFourOneIdeal.support_comap_maxIdeal`). No one of these four points
specializes to another, so the components of the boundary are exactly `Ẽ`, `F_0`, `F_1` and `F_2`,
and these are four different sets. The curve `Ẽ` meets each `F_i`, and the `F_i` are pairwise
disjoint, so the dual graph of the boundary is the star with center `Ẽ` and three leaves `F_i`. In
particular it is a tree.

## Main definitions

* `Singularity.DFourOneIdeal.componentE`, `Singularity.DFourOneIdeal.componentF`: the components
  `Ẽ` and `F_i` of the boundary of `W`.

## Main results

* `Singularity.DFourOneIdeal.boundaryComponents_comap_maxIdeal`: the components of the boundary
  are `Ẽ`, `F_0`, `F_1` and `F_2`.
* `Singularity.DFourOneIdeal.componentE_ne_componentF`,
  `Singularity.DFourOneIdeal.componentF_injective`: these four components are different.
* `Singularity.DFourOneIdeal.boundaryDualGraph_comap_maxIdeal`: the dual graph of the boundary is
  the star with center `Ẽ`.
* `Singularity.DFourOneIdeal.isTree_boundaryDualGraph_comap_maxIdeal`: the dual graph is a tree.
-/

open AlgebraicGeometry CategoryTheory Singularity.Algebra

universe u

namespace Singularity.DFourOneIdeal

section DualGraph

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A]
  [IsNoetherianRing A] {x y z : A} {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
  (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
  (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0)
include hP hf hw hω h3

/-- **The components of the boundary of `W`** are `Ẽ`, `F_0`, `F_1` and `F_2`: the support of
`𝔪 𝒪_W` is the union of the closures of `η_Ẽ` and `η_{F_i}`, and no one of these points
specializes to another. -/
theorem boundaryComponents_comap_maxIdeal :
    boundaryComponents ((specIdealSheaf (maxIdeal x y z)).comap w) =
      insert (closure {etaE hP hf hw}) (Set.range fun i => closure {etaF hP hf hw hω i}) := by
  rw [boundaryComponents_eq_image_closure (T := insert (etaE hP hf hw) (Set.range
    (etaF hP hf hw hω))) ((Set.finite_range _).insert _) ?_ (by
      rw [Set.biUnion_insert, Set.biUnion_range, support_comap_maxIdeal hP hf hw hω h3]),
    Set.image_insert_eq, ← Set.range_comp]
  · rfl
  rintro p (rfl | ⟨i, rfl⟩) q (rfl | ⟨j, rfl⟩) h
  · rfl
  · exact absurd h (not_etaE_specializes_etaF hP hf hw hω j)
  · exact absurd h (not_etaF_specializes_etaE hP hf hw hω i)
  · by_cases hij : i = j
    · rw [hij]
    · exact absurd h (not_etaF_specializes_etaF hP hf hw hω h3 hij)

/-- **The component `Ẽ`** of the boundary of `W`: the closure of `η_Ẽ`. -/
noncomputable def componentE (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) :
    boundaryComponents ((specIdealSheaf (maxIdeal x y z)).comap w) :=
  ⟨closure {etaE hP hf hw}, by
    rw [boundaryComponents_comap_maxIdeal hP hf hw hω h3]
    exact Set.mem_insert _ _⟩

/-- **The component `F_i`** of the boundary of `W`: the closure of `η_{F_i}`. -/
noncomputable def componentF (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) (i : Fin 3) :
    boundaryComponents ((specIdealSheaf (maxIdeal x y z)).comap w) :=
  ⟨closure {etaF hP hf hw hω i}, by
    rw [boundaryComponents_comap_maxIdeal hP hf hw hω h3]
    exact Set.mem_insert_of_mem _ ⟨i, rfl⟩⟩

@[simp]
theorem coe_componentE : (componentE hP hf hw hω h3 : Set W) = closure {etaE hP hf hw} :=
  rfl

@[simp]
theorem coe_componentF (i : Fin 3) :
    (componentF hP hf hw hω h3 i : Set W) = closure {etaF hP hf hw hω i} :=
  rfl

/-- Every component of the boundary of `W` is `Ẽ` or some `F_i`. -/
theorem eq_componentE_or_exists_eq_componentF
    (Z : boundaryComponents ((specIdealSheaf (maxIdeal x y z)).comap w)) :
    Z = componentE hP hf hw hω h3 ∨ ∃ i, Z = componentF hP hf hw hω h3 i := by
  obtain ⟨Z, hZ⟩ := Z
  rw [boundaryComponents_comap_maxIdeal hP hf hw hω h3] at hZ
  rcases hZ with rfl | ⟨i, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, rfl⟩

/-- **`Ẽ` is different from each `F_i`.** -/
theorem componentE_ne_componentF (i : Fin 3) :
    componentE hP hf hw hω h3 ≠ componentF hP hf hw hω h3 i := fun h =>
  not_etaE_specializes_etaF hP hf hw hω i
    (specializes_iff_closure_subset.2 (congrArg Subtype.val h).ge)

/-- **The curves `F_0`, `F_1` and `F_2` are different.** -/
theorem componentF_injective : Function.Injective (componentF hP hf hw hω h3) := fun i j h => by
  by_contra hij
  exact not_etaF_specializes_etaF hP hf hw hω h3 hij
    (specializes_iff_closure_subset.2 (congrArg Subtype.val h).ge)

/-- **The dual graph of the boundary of `W` is the star with center `Ẽ`**: `Ẽ` is joined to each
`F_i`, and there are no other edges, since the `F_i` are pairwise disjoint. -/
theorem boundaryDualGraph_comap_maxIdeal :
    boundaryDualGraph ((specIdealSheaf (maxIdeal x y z)).comap w) =
      SimpleGraph.starGraph (componentE hP hf hw hω h3) := by
  ext Z Z'
  rw [boundaryDualGraph_adj, SimpleGraph.starGraph_adj]
  refine and_congr_right fun hne => ?_
  rcases eq_componentE_or_exists_eq_componentF hP hf hw hω h3 Z with rfl | ⟨i, rfl⟩ <;>
    rcases eq_componentE_or_exists_eq_componentF hP hf hw hω h3 Z' with rfl | ⟨j, rfl⟩
  · exact absurd rfl hne
  · exact iff_of_true (closure_etaE_inter_closure_etaF_nonempty hP hf hw hω j) (Or.inl rfl)
  · exact iff_of_true (Set.inter_comm _ _ ▸ closure_etaE_inter_closure_etaF_nonempty hP hf hw hω i)
      (Or.inr rfl)
  · have hij : i ≠ j := fun h => hne (h ▸ rfl)
    refine iff_of_false ?_ ?_
    · rw [coe_componentF, coe_componentF, closure_etaF_inter_closure_etaF hP hf hw hω h3 hij]
      exact Set.not_nonempty_empty
    · rintro (h | h)
      · exact componentE_ne_componentF hP hf hw hω h3 i h.symm
      · exact componentE_ne_componentF hP hf hw hω h3 j h.symm

/-- **The dual graph of the boundary of `W` is a tree.** -/
theorem isTree_boundaryDualGraph_comap_maxIdeal :
    (boundaryDualGraph ((specIdealSheaf (maxIdeal x y z)).comap w)).IsTree := by
  rw [boundaryDualGraph_comap_maxIdeal hP hf hw hω h3]
  exact SimpleGraph.isTree_starGraph _

end DualGraph

end Singularity.DFourOneIdeal
