/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.Projective
import Singularity.Frames.Toric.ProjectiveTrans
import Singularity.Frames.Toric.Termination

/-!
# Regular projective subdivisions of simplicial fans

This file proves Theorem 6.5.3(3) of Volume 10 for fans of simplicial cones (`RegularSubdivisionExists.simplicial`): such a fan has a sequence of star subdivisions at primitive vectors in the relative interiors of cones that are not regular, ending in a regular fan, and along every such sequence each fan is a fan of simplicial cones that subdivides `F`, is projective over `F`, and keeps the regular cones of `F`.

## The proof

The existence of the sequence is `IsStarSequence.exists_isRegularFan`, and the claims other than projectivity are `IsStarSequence.simplicial`. For projectivity, `F` is projective over itself with support function `0`, since every face of a simplicial cone is cut out by a rational form (`isProjectiveOver_self`). Each star subdivision is projective over the fan before it (`StarSubdivisionProjective.simplicial`), and projectivity over a fan is transitive (`projectiveOverTrans`).

## Main results

* `Toric.isProjectiveOver_self`: a fan of simplicial cones is projective over itself.
* `RegularSubdivisionExists.simplicial`: Theorem 6.5.3(3) for fans of simplicial cones.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- A fan of simplicial cones is projective over itself, with support function `0`. -/
lemma isProjectiveOver_self {F : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsSimplicialFan F) :
    IsProjectiveOver F F := by
  refine ⟨fun _ => 0, fun _ _ => le_rfl, fun σ hσ σ' hσ' hle => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hF.2 σ hσ
  have hface : IsFace σ' (cone s) := by
    have := (hF.1.2.2.2 σ' hσ' _ hσ).2
    rwa [inf_eq_left.mpr hle] at this
  obtain ⟨t, hts, rfl⟩ := hface.exists_subset
  obtain ⟨m, hdual, -, hm⟩ := exists_face_functional hs hts
  exact ⟨m, fun u hu => ⟨mem_dual.mp hdual u hu, fun h => (hm u).mpr ⟨hu, h⟩,
    fun h => ((hm u).mp h).2⟩⟩

end Toric

open Toric

/-- Theorem 6.5.3(3) for fans of simplicial cones: a fan `F` of simplicial cones has a sequence of star subdivisions at primitive vectors in the relative interiors of cones that are not regular, ending in a regular fan. Along every such sequence each fan is a fan of simplicial cones that subdivides `F` and is projective over `F`, and every regular cone of `F` is a cone of it. -/
theorem RegularSubdivisionExists.simplicial {r : ℕ} {F : Set (PointedCone ℝ (Fin r → ℝ))}
    (hF : IsSimplicialFan F) :
    (∃ n Fs v, IsStarSequence F n Fs v ∧ IsRegularFan (Fs n)) ∧
      ∀ n Fs v, IsStarSequence F n Fs v → ∀ i ≤ n,
        IsSimplicialFan (Fs i) ∧ Subdivides (Fs i) F ∧ IsProjectiveOver (Fs i) F ∧
          ∀ σ ∈ F, Toric.IsRegular σ → σ ∈ Fs i := by
  refine ⟨IsStarSequence.exists_isRegularFan hF, fun n Fs v h i hi => ?_⟩
  have hproj : ∀ i ≤ n, IsProjectiveOver (Fs i) F := by
    intro i hi
    induction i with
    | zero =>
      rw [h.1]
      exact isProjectiveOver_self hF
    | succ i ih =>
      obtain ⟨hFi, hsubi, -⟩ := IsStarSequence.simplicial hF h i (by omega)
      obtain ⟨hFi1, -, -⟩ := IsStarSequence.simplicial hF h (i + 1) hi
      obtain ⟨hvi, ⟨τ, hτ, -, hvτ⟩, hnext⟩ := h.2 i (by omega)
      have hvF : toReal (v i) ∈ support (Fs i) :=
        Set.mem_iUnion₂.mpr ⟨τ, hτ, intrinsicInterior_subset hvτ⟩
      have hp := StarSubdivisionProjective.simplicial hFi hvi hvF
      have hs := (StarSubdivisionIsFan.simplicial hFi hvi hvF).2
      rw [← hnext] at hp hs
      exact projectiveOverTrans r F (Fs i) (Fs (i + 1)) hF.1 hFi.1 hFi1.1 hsubi hs
        (ih (by omega)) hp
  obtain ⟨hFi, hsub, hreg⟩ := IsStarSequence.simplicial hF h i hi
  exact ⟨hFi, hsub, hproj i hi, hreg⟩

end Singularity
