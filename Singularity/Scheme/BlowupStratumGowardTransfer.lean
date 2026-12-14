/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.StratumBlowupComponents

/-!
# The blowup of a stratum away from the exceptional set

Let `(X, π)` be an snc pair with `X` locally Noetherian, `η` the generic point of a stratum `S` with at least two components of the boundary through it, and `ρ : W ⟶ X` the blowup of `X` along `S`, with exceptional set `E = ρ⁻¹(S)`. For a component `D` of the boundary of `X` write `D'` for its strict transform, the closure of `ρ⁻¹(D) \ E`. This file shows that at a point `ζ` of `W` outside `E` nothing changes: the components of the boundary of `ρ^* π` through `ζ` are the strict transforms of the components through `ρ ζ`, with the same number and the same multiplicities, and the local rings at `ζ` and `ρ ζ` have the same dimension. These are the steps off the exceptional divisor in the proof of Proposition 6.3.7(4) of Volume 10 (node SG0V10060S), Goward's theorem.

Away from `E` the blowup is an isomorphism onto `X \ S` (`IsBlowup.isIso_restrict_supportCompl`), so `ρ` is injective there and every point of `X \ S` has a preimage. For `ζ ∉ E` the point `ζ` lies in `D'` exactly when `ρ ζ` lies in `D`, since `D'` lies in `ρ⁻¹(D)`. Two components `D₁` and `D₂` with the same strict transform agree: `D₁ \ S` lies in `D₂`, and it is dense in `D₁` because `D₁` is irreducible and not inside `S`.

## Main results

* `Singularity.IsBlowup.injOn_compl_preimage_support`, `Singularity.IsBlowup.exists_base_eq_of_notMem`: a blowup along `J` is injective outside the inverse image of the support of `J`, and onto the complement of the support.
* `Singularity.IsBlowup.componentsThrough_comap_of_notMem`: the components of the boundary of `ρ^* π` through a point `ζ ∉ E` are the strict transforms of the components through `ρ ζ`.
* `Singularity.IsBlowup.injOn_closure_preimage_diff`, `Singularity.IsBlowup.ncard_componentsThrough_comap_of_notMem`: distinct components have distinct strict transforms, so the numbers of components through `ζ` and `ρ ζ` agree.
* `Singularity.IsBlowup.ringKrullDim_stalk_of_notMem`: the local rings at `ζ` and `ρ ζ` have the same dimension.
* `Singularity.IsBlowup.boundaryMultiplicity_closure_preimage_diff_of_notMem`, `Singularity.IsBlowup.boundaryMultiplicity_stratum_of_notMem`: the multiplicity of `ρ^* π` along `D'` at `ζ` is the multiplicity of `π` along `D` at `ρ ζ`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X W : Scheme.{u}} {ρ : W ⟶ X} {J : X.IdealSheafData}

/-- A blowup `ρ : W ⟶ X` along `J` of a locally Noetherian scheme is injective outside the inverse image of the support of `J`, since it is an isomorphism over the complement of the support. -/
theorem IsBlowup.injOn_compl_preimage_support [IsLocallyNoetherian X] (hρ : IsBlowup ρ J) :
    Set.InjOn ρ.base (ρ.base ⁻¹' (J.support : Set X))ᶜ := by
  have := hρ.isIso_restrict_supportCompl
  intro y₁ h₁ y₂ h₂ h
  have key : (ρ ∣_ supportCompl J).homeomorph ⟨y₁, h₁⟩ =
      (ρ ∣_ supportCompl J).homeomorph ⟨y₂, h₂⟩ :=
    Subtype.ext ((morphismRestrict_base_coe ρ (supportCompl J) ⟨y₁, h₁⟩).trans
      (h.trans (morphismRestrict_base_coe ρ (supportCompl J) ⟨y₂, h₂⟩).symm))
  exact congrArg Subtype.val ((ρ ∣_ supportCompl J).homeomorph.injective key)

/-- A blowup `ρ : W ⟶ X` along `J` of a locally Noetherian scheme takes every point outside the support of `J`, since it is an isomorphism over the complement of the support. -/
theorem IsBlowup.exists_base_eq_of_notMem [IsLocallyNoetherian X] (hρ : IsBlowup ρ J) {x : X}
    (hx : x ∉ (J.support : Set X)) : ∃ y, ρ.base y = x := by
  have := hρ.isIso_restrict_supportCompl
  obtain ⟨⟨z, hz⟩, hzx⟩ := (ρ ∣_ supportCompl J).homeomorph.surjective ⟨x, hx⟩
  exact ⟨z, (morphismRestrict_base_coe ρ (supportCompl J) ⟨z, hz⟩).symm.trans
    (congrArg Subtype.val hzx)⟩

/-- Let `D` be a closed set of `X` and `S` any set, and let `ζ` be a point of `W` with `ρ ζ ∉ S`. Then `ζ` lies in the closure of `ρ⁻¹(D) \ ρ⁻¹(S)` exactly when `ρ ζ` lies in `D`. -/
theorem mem_closure_preimage_diff_iff (ρ : W ⟶ X) {D S : Set X} (hD : IsClosed D) {ζ : W}
    (hζ : ρ.base ζ ∉ S) : ζ ∈ closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' S) ↔ ρ.base ζ ∈ D :=
  ⟨fun h => closure_minimal Set.sdiff_subset (hD.preimage ρ.base.hom.continuous) h,
    fun h => subset_closure ⟨h, hζ⟩⟩

variable {π : X.IdealSheafData}

/-- **The components through a point off the exceptional set.** Let `(X, π)` be an snc pair with `X` locally Noetherian, `η` the generic point of a stratum `S` with at least two components of the boundary through it, `ρ : W ⟶ X` the blowup of `X` along `S`, and `ζ` a point of `W` with `ρ ζ ∉ S`. Then the components of the boundary of `ρ^* π` through `ζ` are the strict transforms `D'`, the closures of `ρ⁻¹(D) \ ρ⁻¹(S)`, of the components `D` through `ρ ζ`. -/
theorem IsBlowup.componentsThrough_comap_of_notMem [IsLocallyNoetherian X] (hπ : IsSncPair π)
    {η : X} (hη : IsStratumPoint π η) (hη2 : 2 ≤ (componentsThrough π η).ncard)
    (hρ : IsBlowup ρ (componentIdeal {η})) {ζ : W} (hζ : ρ.base ζ ∉ closure {η}) :
    componentsThrough (π.comap ρ) ζ =
      (fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) ''
        componentsThrough π (ρ.base ζ) := by
  ext Z
  change Z ∈ boundaryComponents (π.comap ρ) ∧ ζ ∈ Z ↔ _
  rw [hρ.boundaryComponents_comap hπ hη hη2, Set.mem_insert_iff]
  constructor
  · rintro ⟨rfl | ⟨D, hD, rfl⟩, hζZ⟩
    · exact absurd hζZ hζ
    · exact ⟨D, ⟨hD, (mem_closure_preimage_diff_iff ρ (isClosed_of_mem_boundaryComponents hD)
        hζ).1 hζZ⟩, rfl⟩
  · rintro ⟨D, ⟨hD, hζD⟩, rfl⟩
    exact ⟨Or.inr ⟨D, hD, rfl⟩,
      (mem_closure_preimage_diff_iff ρ (isClosed_of_mem_boundaryComponents hD) hζ).2 hζD⟩

/-- **Distinct components have distinct strict transforms.** Let `η` be the generic point of a stratum `S` with at least two components of the boundary through it and `ρ : W ⟶ X` the blowup of `X` along `S`. Then `D ↦ D'`, the closure of `ρ⁻¹(D) \ ρ⁻¹(S)`, is injective on the components of the boundary. If `D₁' = D₂'`, then `D₁ \ S` lies in `D₂`, since `ρ` is onto `X \ S`, and `D₁ \ S` is dense in `D₁`, since `D₁` is irreducible and not inside `S`. So `D₁ ⊆ D₂`, and `D₁ = D₂` by maximality. -/
theorem IsBlowup.injOn_closure_preimage_diff [IsLocallyNoetherian X] {η : X}
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η})) :
    Set.InjOn (fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}))
      (boundaryComponents π) := by
  have hJ : ((componentIdeal {η}).support : Set X) = closure {η} := by
    rw [componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  intro D₁ hD₁ D₂ hD₂ h
  have h' : closure (ρ.base ⁻¹' D₁ \ ρ.base ⁻¹' closure {η}) =
      closure (ρ.base ⁻¹' D₂ \ ρ.base ⁻¹' closure {η}) := h
  have hM₁ : Maximal (fun Z : Set X => IsIrreducible Z ∧ Z ⊆ π.support) D₁ := hD₁
  have hM₂ : Maximal (fun Z : Set X => IsIrreducible Z ∧ Z ⊆ π.support) D₂ := hD₂
  have hcl₂ := isClosed_of_mem_boundaryComponents hD₂
  have hsub : D₁ ∩ (closure {η})ᶜ ⊆ D₂ := by
    rintro x ⟨hx, hxS⟩
    obtain ⟨y, rfl⟩ := hρ.exists_base_eq_of_notMem (x := x) (by rw [hJ]; exact hxS)
    have hy : y ∈ closure (ρ.base ⁻¹' D₂ \ ρ.base ⁻¹' closure {η}) := by
      rw [← h']
      exact subset_closure ⟨hx, hxS⟩
    exact (mem_closure_preimage_diff_iff ρ hcl₂ hxS).1 hy
  obtain ⟨x, hx, hxS⟩ := Set.not_subset.1 (not_subset_closure_of_mem_boundaryComponents hη2 hD₁)
  exact hM₁.eq_of_subset hM₂.prop ((subset_closure_inter_of_isPreirreducible_of_isOpen
    hM₁.prop.1.isPreirreducible isClosed_closure.isOpen_compl ⟨x, hx, hxS⟩).trans
      (closure_minimal hsub hcl₂))

/-- **The number of components through a point off the exceptional set.** Let `(X, π)` be an snc pair with `X` locally Noetherian, `η` the generic point of a stratum `S` with at least two components of the boundary through it, `ρ : W ⟶ X` the blowup of `X` along `S`, and `ζ` a point of `W` with `ρ ζ ∉ S`. Then as many components of the boundary of `ρ^* π` pass through `ζ` as components of the boundary of `π` through `ρ ζ`. -/
theorem IsBlowup.ncard_componentsThrough_comap_of_notMem [IsLocallyNoetherian X]
    (hπ : IsSncPair π) {η : X} (hη : IsStratumPoint π η)
    (hη2 : 2 ≤ (componentsThrough π η).ncard) (hρ : IsBlowup ρ (componentIdeal {η})) {ζ : W}
    (hζ : ρ.base ζ ∉ closure {η}) :
    (componentsThrough (π.comap ρ) ζ).ncard = (componentsThrough π (ρ.base ζ)).ncard := by
  rw [hρ.componentsThrough_comap_of_notMem hπ hη hη2 hζ]
  exact ((hρ.injOn_closure_preimage_diff hη2).mono fun D hD => hD.1).ncard_image

/-- Let `ρ : W ⟶ X` be the blowup of a locally Noetherian scheme along `J` and `y` a point of `W` with `ρ y` outside the support of `J`. Then the local rings of `W` at `y` and of `X` at `ρ y` have the same Krull dimension, since the stalk map is bijective (`IsBlowup.bijective_stalkMap_of_notMem`). -/
theorem IsBlowup.ringKrullDim_stalk_of_notMem [IsLocallyNoetherian X] (hρ : IsBlowup ρ J)
    {y : W} (hy : ρ.base y ∉ (J.support : Set X)) :
    ringKrullDim (W.presheaf.stalk y) = ringKrullDim (X.presheaf.stalk (ρ.base y)) :=
  (ringKrullDim_eq_of_ringEquiv
    (RingEquiv.ofBijective _ (hρ.bijective_stalkMap_of_notMem hy))).symm

/-- **The multiplicity along a strict transform off the exceptional set.** Let `p : Y ⟶ X` be the blowup of a locally Noetherian scheme along `J`, `π` an ideal sheaf on `X`, `D` a closed set of `X` with strict transform `D'`, the closure of `p⁻¹(D) \ p⁻¹(V(J))`, and `y` a point of `Y` with `p y ∉ V(J)`. Then the multiplicity of `p^* π` along `D'` at `y` is the multiplicity of `π` along `D` at `p y`. The stalk map at `y` is bijective (`IsBlowup.bijective_stalkMap_of_notMem`), and it carries the stalks of `π` and of the ideal of `D` to those of `p^* π` and of the ideal of `D'` (`stalkIdeal_vanishingIdeal_closure_preimage_diff`). -/
theorem IsBlowup.boundaryMultiplicity_closure_preimage_diff_of_notMem [IsLocallyNoetherian X]
    (hρ : IsBlowup ρ J) (π : X.IdealSheafData) {D : Set X} (hD : IsClosed D) {y : W}
    (hy : ρ.base y ∉ (J.support : Set X)) :
    boundaryMultiplicity (π.comap ρ) y (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' (J.support : Set X))) =
      boundaryMultiplicity π (ρ.base y) D := by
  have hbij := hρ.bijective_stalkMap_of_notMem hy
  -- the image of a radical ideal under the bijective stalk map is radical
  have hrad : (Ideal.map (ρ.stalkMap y).hom
      (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal ⟨D, hD⟩) (ρ y))).IsRadical := by
    intro x ⟨m, hm⟩
    obtain ⟨a, rfl⟩ := hbij.2 x
    rw [← map_pow] at hm
    have ha : a ^ m ∈ (Ideal.map (ρ.stalkMap y).hom
        (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal ⟨D, hD⟩) (ρ y))).comap
          (ρ.stalkMap y).hom := hm
    rw [Ideal.comap_map_of_bijective _ hbij] at ha
    exact Ideal.mem_map_of_mem _ (isRadical_stalkIdeal_vanishingIdeal _ _ ⟨m, ha⟩)
  unfold boundaryMultiplicity
  rw [componentIdeal, componentIdeal_eq_vanishingIdeal hD]
  simp only [closure_closure]
  rw [stalkIdeal_vanishingIdeal_closure_preimage_diff ρ hD J.support.isClosed hy, hrad.radical,
    stalkIdeal_comap, pullbackIdealAt]
  congr 1
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← Ideal.map_pow]
  exact ⟨fun h => (Ideal.map_le_iff_le_comap.mp h).trans (Ideal.comap_map_of_bijective _ hbij).le,
    Ideal.map_mono⟩

/-- **The multiplicities through a point off the exceptional set.** Let `η` be the generic point of a stratum `S`, `ρ : W ⟶ X` the blowup of a locally Noetherian scheme `X` along `S`, `π` an ideal sheaf on `X`, `D` a closed set of `X`, for instance a component of the boundary, and `ζ` a point of `W` with `ρ ζ ∉ S`. Then the multiplicity of `ρ^* π` at `ζ` along the strict transform `D'`, the closure of `ρ⁻¹(D) \ ρ⁻¹(S)`, is the multiplicity of `π` along `D` at `ρ ζ`. -/
theorem IsBlowup.boundaryMultiplicity_stratum_of_notMem [IsLocallyNoetherian X] {η : X}
    (hρ : IsBlowup ρ (componentIdeal {η})) (π : X.IdealSheafData) {D : Set X} (hD : IsClosed D)
    {ζ : W} (hζ : ρ.base ζ ∉ closure {η}) :
    boundaryMultiplicity (π.comap ρ) ζ (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) =
      boundaryMultiplicity π (ρ.base ζ) D := by
  have hJ : ((componentIdeal {η}).support : Set X) = closure {η} := by
    rw [componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have h := hρ.boundaryMultiplicity_closure_preimage_diff_of_notMem π hD (y := ζ)
    (by rw [hJ]; exact hζ)
  rw [hJ] at h
  exact h

end Singularity
