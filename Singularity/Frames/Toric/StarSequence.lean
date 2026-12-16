/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.StarSubdivision

/-!
# Sequences of star subdivisions of simplicial fans

This file proves part of Theorem 6.5.3(3) of Volume 10 for simplicial fans (`IsStarSequence.simplicial`): along a sequence `F = F_0, F_1, …, F_n` of star subdivisions at primitive vectors in the relative interiors of cones that are not regular, every `F_i` is a fan of simplicial cones that subdivides `F`, and every regular cone of `F` is a cone of `F_i`.

## The proof

The first two claims follow from Theorem 6.4.5(1) for simplicial fans (`StarSubdivisionIsFan.simplicial`), since subdivision is transitive. For the third, let `σ ∈ F_i` be regular and `v_i` in the relative interior of a cone `τ ∈ F_i` that is not regular. If `v_i ∈ σ`, then `σ ∩ τ` is a face of `τ` that meets the relative interior of `τ`, so it is `τ` (`IsFace.eq_of_mem_intrinsicInterior`). Then `τ` is a face of the regular cone `σ`, hence regular (`IsRegular.of_isFace`), which is absurd. So `v_i ∉ σ` and `σ` stays a cone of `F_{i+1}`.

A point `x` in the relative interior of a cone `σ` can be moved a little away from any `u ∈ σ` inside `σ`: `x + t (x - u) ∈ σ` for some `t > 0` (`exists_add_smul_sub_mem`). A form `m ∈ σ^∨` with `m(x) = 0` then has `m(u) ≤ 0`, so it vanishes on `σ`.

## Main results

* `Toric.Subdivides.refl`, `Toric.Subdivides.trans`: subdivision is reflexive and transitive.
* `Toric.IsFace.eq_of_mem_intrinsicInterior`: a face that meets the relative interior is the whole cone.
* `Toric.IsRegular.of_isFace`: a face of a regular cone is regular.
* `IsStarSequence.simplicial`: the fans of a star sequence of a simplicial fan.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

lemma Subdivides.refl (F : Set (PointedCone ℝ (Fin r → ℝ))) : Subdivides F F :=
  ⟨fun σ hσ => ⟨σ, hσ, le_rfl⟩, rfl⟩

lemma Subdivides.trans {F F₁ F₂ : Set (PointedCone ℝ (Fin r → ℝ))} (h₂ : Subdivides F₂ F₁)
    (h₁ : Subdivides F₁ F) : Subdivides F₂ F := by
  refine ⟨fun σ₂ hσ₂ => ?_, h₂.2.trans h₁.2⟩
  obtain ⟨σ₁, hσ₁, hle₁⟩ := h₂.1 σ₂ hσ₂
  obtain ⟨σ, hσ, hle⟩ := h₁.1 σ₁ hσ₁
  exact ⟨σ, hσ, hle₁.trans hle⟩

/-- A point `x` in the relative interior of a cone `σ` can be moved a little away from any `u ∈ σ` inside `σ`. -/
lemma exists_add_smul_sub_mem {σ : PointedCone ℝ (Fin r → ℝ)} {x u : Fin r → ℝ}
    (hx : x ∈ intrinsicInterior ℝ (σ : Set (Fin r → ℝ))) (hu : u ∈ σ) :
    ∃ t : ℝ, 0 < t ∧ x + t • (x - u) ∈ σ := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hx
  have hmem : ∀ t : ℝ,
      (y : Fin r → ℝ) + t • ((y : Fin r → ℝ) - u) ∈ affineSpan ℝ (σ : Set (Fin r → ℝ)) := fun t => by
    have h1 : (y : Fin r → ℝ) - u ∈ (affineSpan ℝ (σ : Set (Fin r → ℝ))).direction :=
      AffineSubspace.vsub_mem_direction y.2 (mem_affineSpan ℝ (SetLike.mem_coe.mpr hu))
    have h2 := AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ (σ : Set (Fin r → ℝ))).direction.smul_mem t h1) y.2
    rwa [vadd_eq_add, add_comm] at h2
  let p : ℝ → affineSpan ℝ (σ : Set (Fin r → ℝ)) := fun t => ⟨_, hmem t⟩
  have hp : Continuous p := Continuous.subtype_mk (by fun_prop) hmem
  have hp0 : p 0 = y := Subtype.ext (by simp [p])
  have hnhds : p ⁻¹' interior (((↑) : affineSpan ℝ (σ : Set (Fin r → ℝ)) → Fin r → ℝ) ⁻¹'
      (σ : Set (Fin r → ℝ))) ∈ nhds (0 : ℝ) :=
    hp.continuousAt.preimage_mem_nhds (by rw [hp0]; exact isOpen_interior.mem_nhds hy)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hmemball : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have h := interior_subset (s := ((↑) : affineSpan ℝ (σ : Set (Fin r → ℝ)) → Fin r → ℝ) ⁻¹'
    (σ : Set (Fin r → ℝ))) (hball hmemball)
  exact ⟨ε / 2, half_pos hε, h⟩

/-- A face of a cone that meets its relative interior is the whole cone. -/
lemma IsFace.eq_of_mem_intrinsicInterior {τ σ : PointedCone ℝ (Fin r → ℝ)} (h : IsFace τ σ)
    {x : Fin r → ℝ} (hx : x ∈ intrinsicInterior ℝ (σ : Set (Fin r → ℝ))) (hxτ : x ∈ τ) : τ = σ := by
  obtain ⟨m, hm, hτ⟩ := h
  have hmx : m ⬝ᵥ x = 0 := ((hτ x).mp hxτ).2
  refine le_antisymm (fun u hu => ((hτ u).mp hu).1) fun u hu => ?_
  obtain ⟨t, ht, hmem⟩ := exists_add_smul_sub_mem hx hu
  have h1 := mem_dual.mp hm _ hmem
  have h2 := mem_dual.mp hm u hu
  rw [dotProduct_add, dotProduct_smul, dotProduct_sub, hmx, smul_eq_mul, zero_sub, mul_neg,
    zero_add] at h1
  have h3 : t * (m ⬝ᵥ u) = 0 := by linarith [mul_nonneg ht.le h2]
  exact (hτ u).mpr ⟨hu, (mul_eq_zero.mp h3).resolve_left ht.ne'⟩

/-- A face of a regular cone is regular. -/
lemma IsRegular.of_isFace {τ σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRegular σ) (h : IsFace τ σ) :
    IsRegular τ := by
  classical
  obtain ⟨b, t, rfl⟩ := hσ
  have hc : PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))) = cone (t.image b) := by
    rw [cone, Finset.coe_image]
  rw [hc] at h
  obtain ⟨u, hu, rfl⟩ := h.exists_subset
  have hu' : u = (t.filter fun i => b i ∈ u).image b := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hu hw)
      exact ⟨i, ⟨hi, hw⟩, rfl⟩
    · rintro ⟨i, ⟨-, hi⟩, rfl⟩
      exact hi
  refine ⟨b, t.filter fun i => b i ∈ u, ?_⟩
  rw [show cone u = cone ((t.filter fun i => b i ∈ u).image b) from congrArg cone hu', cone,
    Finset.coe_image]

end Toric

open Toric

/-- Part of Theorem 6.5.3(3) for simplicial fans: along a star sequence of a fan `F` of simplicial cones, every fan is a fan of simplicial cones that subdivides `F`, and every regular cone of `F` stays a cone of it. -/
theorem IsStarSequence.simplicial {r : ℕ} {F : Set (PointedCone ℝ (Fin r → ℝ))} {n : ℕ}
    {Fs : ℕ → Set (PointedCone ℝ (Fin r → ℝ))} {v : ℕ → Fin r → ℤ} (hF : IsSimplicialFan F)
    (h : IsStarSequence F n Fs v) :
    ∀ i ≤ n, IsSimplicialFan (Fs i) ∧ Subdivides (Fs i) F ∧ ∀ σ ∈ F, Toric.IsRegular σ → σ ∈ Fs i := by
  obtain ⟨h0, hstep⟩ := h
  intro i hi
  induction i with
  | zero =>
    rw [h0]
    exact ⟨hF, Subdivides.refl F, fun σ hσ _ => hσ⟩
  | succ i ih =>
    obtain ⟨hFi, hsub, hreg⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨hvi, ⟨τ, hτ, hτreg, hvτ⟩, hnext⟩ := hstep i (Nat.lt_of_succ_le hi)
    have hvF : toReal (v i) ∈ support (Fs i) :=
      Set.mem_iUnion₂.mpr ⟨τ, hτ, intrinsicInterior_subset hvτ⟩
    obtain ⟨h1, h2⟩ := StarSubdivisionIsFan.simplicial hFi hvi hvF
    rw [hnext]
    refine ⟨h1, h2.trans hsub, fun σ hσ hσreg => Or.inl ⟨hreg σ hσ hσreg, fun hvσ => hτreg ?_⟩⟩
    have hσi := hreg σ hσ hσreg
    have heq := (hFi.1.2.2.2 σ hσi τ hτ).2.eq_of_mem_intrinsicInterior hvτ
      (Submodule.mem_inf.mpr ⟨hvσ, intrinsicInterior_subset hvτ⟩)
    have hfσ := (hFi.1.2.2.2 σ hσi τ hτ).1
    rw [heq] at hfσ
    exact hσreg.of_isFace hfσ

end Singularity
