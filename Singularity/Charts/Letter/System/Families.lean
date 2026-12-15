/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.ModelLarge
import Singularity.Charts.Letter.GaussFamily
import Singularity.Charts.Letter.System.Bound
import Singularity.Charts.Letter.System.Moves
import Singularity.Charts.Letter.System.Nilpotent
import Singularity.Charts.Letter.System.Transitive

/-!
# The move system of Gauss families

Block B3.2b of round R1 of Statement C (issue #1435), item 2b-8: the exported statement
`ExistsSystemOfFamilies` and its proof.

Under the standing hypotheses with the cardinality bound, the model is large (`isLarge_model`).
For `K` essentially of finite type over `k` with `trdeg_k K ≤ n` and Gauss families `T i`, the
classes over `k`, with the grade, the defining fields, the residue map of the isometric
`k`-automorphisms, the graded-trivial subgroup and the moves `mv T`, form a move system, whose
fields come from items 2b-1 to 2b-6. It is attached to `T` by construction, and it has nilpotent
connected subgroups by item 2b-7, since `K` is generated over `k` by a finite set.

## Main definitions

* `ExistsSystemOfFamilies`: the move system attached to Gauss families exists and is connected
  nilpotent.

## Main results

* `existsSystemOfFamilies`: the statement `ExistsSystemOfFamilies` holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u x

namespace Singularity.Charts.Letter

/-- **B3.2b.** The Hahn move system. For `K` essentially of finite type of `trdeg ≤ n` and Gauss
families `T i` over subfields `E i` of `HahnSeries ℝ κ`, there is a move system with:
* group `isometricAut`, points the classes over `K`, grades the graded embeddings;
* grade map, defining fields (residue images) and `Gp = grTrivialAut` as in `IsAttachedSystem`;
* moves realised by the transformed embeddings of `T i`;
* connected and nilpotent. -/
def ExistsSystemOfFamilies : Prop := Bridge.StandingHypotheses₁.{u} fun k κ p =>
  ∀ (K : IntermediateField k (HahnSeries ℝ κ)) [Algebra.EssFiniteType k K] (n : ℕ),
    Algebra.trdeg k K ≤ n → ∀ (I : Type x) (N : ℕ) (E : I → IntermediateField k (HahnSeries ℝ κ))
      (T : ∀ i, GaussFamily (E i) K N),
    ∃ S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n,
      IsAttachedSystem T S ∧ S.ConnectedNilpotent

/-- **Item 2b-8.** The move system of the classes over `k` with the moves `mv T` is attached to
`T` and connected nilpotent. -/
theorem existsSystemOfFamilies : ExistsSystemOfFamilies.{u, x} := by
  intro k κ p _ _ _ _ _ _ _ h0 h1 K _ n hn I N E T
  have hL : IsLarge k κ := isLarge_model h0 h1
  obtain ⟨s, hs⟩ := IntermediateField.fg_top_iff.2 ‹Algebra.EssFiniteType k K›
  refine ⟨{
    grade := grade
    defField := defField
    res := isometricAut.res
    Gp := Gp k κ
    mv := mv T
    grade_smul := grade_smul
    trans := exists_isometricAut_smul_eq hL
    defField_fin := defField_fin
    defField_smul := fun g ξ _ ht => defField_smul g ξ ht
    res_fix := fun g ξ h _ ht => res_fix g ξ h ht
    lift := exists_smul_eq_self_and_res_eq h0
    Gp_normal := Gp_normal
    Gp_res := fun _ hg => Gp_res hg
    Gp_grade := fun _ hg ξ => Gp_grade hg ξ
    Gp_trans := Gp_trans h0
    mv_smul := fun g l _ _ hc => mv_smul hL g l hc
    legal_mv := fun l _ _ hc => legal_mv hL l hc
    defField_mv := fun l _ _ hc => defField_mv hL l hc
    mv_inv := fun i b _ _ hc => mv_inv hL i b hc
    bound := fun x₀ x Z _ hZ => bound h0 hn x₀ x Z hZ },
    ⟨grade_mkPointClassOver, coe_defField_mk, fun _ => Subgroup.mem_subgroupOf,
      fun g _ hz => isometricAut.res_residue g hz,
      fun i b P _ ha' hc => exists_isTransformedEmbedding_mv_eq hL i b P ha' hc⟩,
    connectedNilpotent h0 hs _ rfl rfl rfl⟩

end Singularity.Charts.Letter
