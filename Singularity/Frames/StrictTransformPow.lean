/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ValueTransfer
import Singularity.Frames.ClosureBadIdeal
import Singularity.Scheme.NormalizationConductorHypersurface
import Singularity.Scheme.NormalizedBlowupIso
import Singularity.Scheme.StalkIdeal

/-!
# The strict transform of the closure of a point under a normalized blowup

This file is part of row T3 of item L11 of the plan for Statement P (issue #1432), the threshold
form of the goodness hypothesis of Lemma L13c.

Let `X` be an integral locally Noetherian scheme with integrally closed local rings, `σ` an ideal
sheaf, `g : Y ⟶ X` a normalized blowup along `σ`, and `y` a point off the support of `σ`. Then `g`
is an isomorphism over the complement `U` of the support of `σ`, so `y` has a point `ξY` over it.
A point `z` of `Y` with `g z` in the closure of `y` and off the support of `σ` lies in the closure
of `ξY`: in `U` the point `y` specializes to `g z`, and the inverse of the isomorphism over `U`
keeps this specialization.

So the support of `I_y 𝒪_Y`, for `I_y` the ideal of the closure of `y`, lies in the union of the
supports of `σ 𝒪_Y` and of the ideal `T` of the closure of `ξY`. When `X` is quasi-compact, so is
`Y`, and a power of `σ 𝒪_Y · T` lies in `I_y 𝒪_Y`. This is the uniform form of the statement that
`T` times a power of `σ 𝒪_Y` lies in `I_y 𝒪_Y`, which T3 uses to place centres on the strict
transform.

## Main results

* `Singularity.IsNormalizedBlowup.exists_mem_closure_of_notMem_support`: the point `ξY` over `y`,
  and the points over the closure of `y` off the support of `σ` lie in the closure of `ξY`.
* `Singularity.IsNormalizedBlowup.exists_pow_le_comap_componentIdeal`: a power of `σ 𝒪_Y · T` lies
  in `I_y 𝒪_Y`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

/-- A point of the support of `I` lies in the support of `I * K`, since `I * K ≤ I`. -/
theorem mem_support_mul_left {I K : X.IdealSheafData} {x : X} (h : x ∈ I.support) :
    x ∈ (I * K).support := by
  rw [← stalkIdeal_ne_top_iff] at h ⊢
  rw [stalkIdeal_mul]
  exact ne_top_of_le_ne_top h Ideal.mul_le_left

/-- A point of the support of `K` lies in the support of `I * K`, since `I * K ≤ K`. -/
theorem mem_support_mul_right {I K : X.IdealSheafData} {x : X} (h : x ∈ K.support) :
    x ∈ (I * K).support := by
  rw [← stalkIdeal_ne_top_iff] at h ⊢
  rw [stalkIdeal_mul]
  exact ne_top_of_le_ne_top h Ideal.mul_le_right

/-- **The point over `y` and its closure.** Let `g : Y ⟶ X` be a normalized blowup along `σ`, with
`X` integral, locally Noetherian, with integrally closed local rings, and let `y` be off the support
of `σ`. Then some `ξY` lies over `y`, and every `z` with `g z` in the closure of `y` and off the
support of `σ` lies in the closure of `ξY`. The map `g` is an isomorphism over the complement `U`
of the support of `σ` (`IsNormalizedBlowup.isIso_restrict_supportCompl`), and its inverse keeps the
specialization from `y` to `g z` inside `U`. -/
theorem IsNormalizedBlowup.exists_mem_closure_of_notMem_support [IsLocallyNoetherian X]
    [IsIntegral X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {g : Y ⟶ X}
    {σ : X.IdealSheafData} (hg : IsNormalizedBlowup g σ) {y : X} (hy : y ∉ σ.support) :
    ∃ ξY : Y, g ξY = y ∧ ∀ z : Y, g z ∈ closure {y} → g z ∉ σ.support → z ∈ closure {ξY} := by
  have := hg.isIso_restrict_supportCompl hX
  set e := (g ∣_ supportCompl σ).homeomorph
  obtain ⟨a, ha⟩ := e.surjective ⟨y, hy⟩
  have ha' : g a.1 = y := by simpa [e] using congrArg Subtype.val ha
  refine ⟨a.1, ha', fun z hz hzσ => ?_⟩
  let b : (g ⁻¹ᵁ supportCompl σ : Scheme.{u}) := ⟨z, hzσ⟩
  have key : ∀ c, (e c).1 = g c.1 := fun c => morphismRestrict_base_coe g (supportCompl σ) c
  have hb : e b = ⟨g z, hzσ⟩ := Subtype.ext (key b)
  have h1 : e a ⤳ e b := by
    rw [ha, hb]
    exact (supportCompl σ).ι.isOpenEmbedding.isInducing.specializes_iff.mp
      (specializes_iff_mem_closure.mpr hz)
  have h2 : a ⤳ b := e.isInducing.specializes_iff.mp h1
  have h3 := specializes_iff_mem_closure.mp (h2.map (g ⁻¹ᵁ supportCompl σ).ι.continuous)
  exact h3

/-- **A power of `σ 𝒪_Y · T` lies in `I_y 𝒪_Y`.** With the hypotheses of
`IsNormalizedBlowup.exists_mem_closure_of_notMem_support` and `X` quasi-compact, let `ξY` be the
point over `y` and `T` the ideal of its closure. A point of the support of `I_y 𝒪_Y` maps into the
closure of `y`, so it lies in the support of `σ 𝒪_Y` or in the closure of `ξY`. The scheme `Y` is
proper over `X`, hence quasi-compact, and `exists_pow_le_of_support_subset` gives the power. -/
theorem IsNormalizedBlowup.exists_pow_le_comap_componentIdeal [IsLocallyNoetherian X]
    [IsIntegral X] [CompactSpace X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {g : Y ⟶ X} {σ : X.IdealSheafData} (hg : IsNormalizedBlowup g σ) {y : X}
    (hy : y ∉ σ.support) :
    ∃ ξY : Y, g ξY = y ∧ ∃ N : ℕ,
      (σ.comap g * componentIdeal {ξY}) ^ N ≤ (componentIdeal {y}).comap g := by
  obtain ⟨ξY, hξ, hcl⟩ := hg.exists_mem_closure_of_notMem_support hX hy
  have := hg.isProper
  have := hg.isLocallyNoetherian
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  refine ⟨ξY, hξ, exists_pow_le_of_support_subset fun z hz => ?_⟩
  rw [SetLike.mem_coe, mem_support_comap, ← SetLike.mem_coe,
    coe_support_componentIdeal_singleton] at hz
  by_cases hzσ : g z ∈ σ.support
  · exact mem_support_mul_left ((mem_support_comap g σ z).2 hzσ)
  · refine mem_support_mul_right ?_
    rw [← SetLike.mem_coe, coe_support_componentIdeal_singleton]
    exact hcl z hz hzσ

end Singularity
