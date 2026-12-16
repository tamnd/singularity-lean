/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.ProjectiveFan
import Singularity.Frames.Toric.ProjectiveTrans
import Singularity.Frames.Toric.StarSequence

/-!
# Sequences of star subdivisions of fans

This file proves the second half of Theorem 6.5.3(3) of Volume 10 for all fans (`IsStarSequence.fan`): along a sequence `F = F_0, F_1, …, F_n` of star subdivisions at primitive vectors in the relative interiors of cones that are not regular, every `F_i` is a fan that subdivides `F`, is projective over `F`, and has every regular cone of `F` as a cone.

## The proof

The proof for simplicial fans (`IsStarSequence.simplicial`, `RegularSubdivisionExists.simplicial`) goes through with the general Theorems 6.4.5(1) and 6.5.3(1) (`starSubdivisionIsFan`, `starSubdivisionProjective`) in place of their simplicial cases. The one other change is that `F` is projective over itself with support function `0` (`isProjectiveOver_self_of_isFan`), because a face of a cone of `F` is cut out by a rational form (`exists_rat_face_functional`).

## Main results

* `Toric.isProjectiveOver_self_of_isFan`: a fan is projective over itself.
* `IsStarSequence.fan`: the fans of a star sequence of a fan.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- A fan is projective over itself, with support function `0`. -/
lemma isProjectiveOver_self_of_isFan {F : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsFan F) :
    IsProjectiveOver F F := by
  refine ⟨fun _ => 0, fun _ _ => le_rfl, fun σ hσ σ' hσ' hle => ?_⟩
  have hface : IsFace σ' σ := by
    have := (hF.2.2.2 σ hσ σ' hσ').1
    rwa [inf_eq_right.mpr hle] at this
  obtain ⟨m, hdual, hm⟩ := exists_rat_face_functional (hF.2.1 σ hσ).1 hface
  exact ⟨m, fun u hu => ⟨mem_dual.mp hdual u hu, fun h => (hm u).mpr ⟨hu, h⟩,
    fun h => ((hm u).mp h).2⟩⟩

end Toric

open Toric

/-- The second half of Theorem 6.5.3(3): along a star sequence of a fan `F`, every fan is a fan that subdivides `F` and is projective over `F`, and every regular cone of `F` stays a cone of it. -/
theorem IsStarSequence.fan {r : ℕ} {F : Set (PointedCone ℝ (Fin r → ℝ))} {n : ℕ}
    {Fs : ℕ → Set (PointedCone ℝ (Fin r → ℝ))} {v : ℕ → Fin r → ℤ} (hF : IsFan F)
    (h : IsStarSequence F n Fs v) :
    ∀ i ≤ n, IsFan (Fs i) ∧ Subdivides (Fs i) F ∧ IsProjectiveOver (Fs i) F ∧
      ∀ σ ∈ F, Toric.IsRegular σ → σ ∈ Fs i := by
  obtain ⟨h0, hstep⟩ := h
  intro i hi
  induction i with
  | zero =>
    rw [h0]
    exact ⟨hF, Subdivides.refl F, isProjectiveOver_self_of_isFan hF, fun σ hσ _ => hσ⟩
  | succ i ih =>
    obtain ⟨hFi, hsub, hproj, hreg⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨hvi, ⟨τ, hτ, hτreg, hvτ⟩, hnext⟩ := hstep i (Nat.lt_of_succ_le hi)
    have hvF : toReal (v i) ∈ support (Fs i) :=
      Set.mem_iUnion₂.mpr ⟨τ, hτ, intrinsicInterior_subset hvτ⟩
    obtain ⟨h1, h2⟩ := starSubdivisionIsFan r (Fs i) (v i) hFi hvi hvF
    have hp := starSubdivisionProjective r (Fs i) (v i) hFi hvi hvF
    rw [hnext]
    refine ⟨h1, h2.trans hsub, projectiveOverTrans r F (Fs i) _ hF hFi h1 hsub h2 hproj hp,
      fun σ hσ hσreg => Or.inl ⟨hreg σ hσ hσreg, fun hvσ => hτreg ?_⟩⟩
    have hσi := hreg σ hσ hσreg
    have heq := (hFi.2.2.2 σ hσi τ hτ).2.eq_of_mem_intrinsicInterior hvτ
      (Submodule.mem_inf.mpr ⟨hvσ, intrinsicInterior_subset hvτ⟩)
    have hfσ := (hFi.2.2.2 σ hσi τ hτ).1
    rw [heq] at hfσ
    exact hσreg.of_isFace hfσ

end Singularity
