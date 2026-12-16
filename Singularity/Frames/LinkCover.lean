/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeLink
import Singularity.Link.Tubes

/-!
# Finite covers of a compact set of the link by tubes

Let `A` be a link frame. The tube `{w : centre of w ∈ U}` of an open set `U` of `X` is closed in the link (Proposition 7.3.8(2) of Volume 10 of the handbook, `Singularity.LinkPoint.isClosed_tube_of_isOpen`). Since `X` is a Noetherian space, every set of points of `X` is quasi-compact, so a cover of it by open sets has a finite subcover. A compact set `K` of the link whose centres are covered by open sets is then the union of finitely many compact pieces, each with its centres in one of the open sets. This is item PC.9c-2 of the plan for Statement P (issue #1432): the codimension drop of Question 11.4.6, step 3, is proved near each point of the boundary, and these pieces let a statement over a compact set `K₀` be assembled from the local ones.

## Main results

* `LinkFrame.isClosed_setOf_centre_mem`: the tube of an open set is closed in the link.
* `LinkFrame.exists_finite_subcover_of_mem`: a set of points of `X`, each in a given open set, is covered by finitely many of them.
* `LinkFrame.exists_compact_pieces`: a compact set of the link is a finite union of compact pieces, each centred in one of the given open sets.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry TopologicalSpace

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The variety of a link frame is a Noetherian topological space. -/
theorem noetherianSpace : NoetherianSpace A.X :=
  have : IsNoetherian A.X := {}
  inferInstance

/-- The link points whose centre lies in an open set `U` form a closed set of the link. -/
theorem isClosed_setOf_centre_mem (U : A.X.Opens) : IsClosed {w : A.Link | w.centre ∈ U} :=
  LinkPoint.isClosed_tube_of_isOpen U.isOpen

/-- A set `S` of points of `X`, each `z ∈ S` in the open set `U z`, is covered by finitely many of the `U z` with `z ∈ S`. -/
theorem exists_finite_subcover_of_mem {S : Set A.X} (U : A.X → A.X.Opens)
    (hU : ∀ z ∈ S, z ∈ U z) :
    ∃ T : Finset A.X, ↑T ⊆ S ∧ S ⊆ ⋃ z ∈ T, (U z : Set A.X) := by
  have := A.noetherianSpace
  obtain ⟨b, hbS, hb, hcov⟩ := (NoetherianSpace.isCompact S).elim_finite_subcover_image
    (b := S) (c := fun z => (U z : Set A.X)) (fun z _ => (U z).isOpen)
    (fun z hz => Set.mem_biUnion hz (hU z hz))
  refine ⟨hb.toFinset, by simpa using hbS, ?_⟩
  simpa using hcov

/-- A compact set `K` of the link, with the centre of each `w ∈ K` in the open set `U (centre of w)`, is the union of finitely many compact pieces `K ∩ {w : centre of w ∈ U z}`. -/
theorem exists_compact_pieces {K : Set A.Link} (hK : IsCompact K) (U : A.X → A.X.Opens)
    (hU : ∀ w ∈ K, w.centre ∈ U w.centre) :
    ∃ T : Finset A.X, K = (⋃ z ∈ T, K ∩ {w | w.centre ∈ U z}) ∧
      ∀ z ∈ T, IsCompact (K ∩ {w | w.centre ∈ U z}) := by
  obtain ⟨T, -, hT⟩ := A.exists_finite_subcover_of_mem (S := (fun w : A.Link => w.centre) '' K) U
    (by rintro _ ⟨w, hw, rfl⟩; exact hU w hw)
  refine ⟨T, ?_, fun z _ => hK.inter_right (A.isClosed_setOf_centre_mem (U z))⟩
  refine subset_antisymm (fun w hw => ?_) (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp (hT ⟨w, hw, rfl⟩)
  exact Set.mem_iUnion₂.mpr ⟨z, hz, hw, hwz⟩

end LinkFrame

end Singularity
