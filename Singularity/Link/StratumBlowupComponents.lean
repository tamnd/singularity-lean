/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.StratumBlowupIrreducible
import Singularity.Link.StratumBlowupStrict

/-!
# The components of the boundary on the blowup of a stratum

Let `(X, π)` be an snc pair, `η` the generic point of a stratum `S` with at least two components of the boundary through it, and `ρ : W ⟶ X` the blowup of `X` along `S`, with exceptional set `E = ρ⁻¹(S)`. This file shows that the components of the boundary of `ρ^* π` are `E` and the strict transforms `D'`, the closures of `ρ⁻¹(D) \ E`, of the components `D` of the boundary of `X`. With the earlier files this completes Proposition 7.6.5(1) of Volume 10 (node SG0V100712).

The argument is topological. Away from `E` the blowup is a homeomorphism onto `X \ S`. A component `Z` of `ρ⁻¹(V(π))` is either inside `E`, and then it is `E`, or it meets the open set `W \ E` in a dense irreducible subset, whose image lies in a component `D` of `V(π)`; then `Z` is the strict transform `D'`. Conversely `D'` is irreducible, since `D \ S` is a nonempty open subset of `D`, and it is maximal, since the image of any irreducible set through `D'` contains `D \ S`, which is dense in `D` (`setOf_maximal_isIrreducible_preimage`). No component `D` lies in `S`: otherwise `D` would contain, hence equal, every component through `η` (`not_subset_closure_of_mem_boundaryComponents`).

## Main results

* `Singularity.setOf_maximal_isIrreducible_preimage`: the maximal irreducible subsets of `f⁻¹(A)` for a map `f` that is a homeomorphism away from a closed set `S`.
* `Singularity.IsBlowup.boundaryComponents_comap`: the components of the boundary of `ρ^* π` are `E` and the strict transforms `D'`.
* `Singularity.IsBlowup.stratumBlowup_part_one`: Proposition 7.6.5(1) of Volume 10.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- **Maximal irreducible subsets of an inverse image.** Let `f : T → T'` be continuous, `S` a closed subset of `T'` with inverse image `E`, such that `f` restricts to a homeomorphism `T \ E ≃ T' \ S`, and `A` a closed subset of `T'`. Assume that `E` is a maximal irreducible subset of `f⁻¹(A)` and that no maximal irreducible subset of `A` lies in `S`. Then the maximal irreducible subsets of `f⁻¹(A)` are `E` and the closures of the sets `f⁻¹(D) \ E`, for `D` a maximal irreducible subset of `A`. -/
theorem setOf_maximal_isIrreducible_preimage {T T' : Type*} [TopologicalSpace T]
    [TopologicalSpace T'] {f : T → T'} (hf : Continuous f) {S A : Set T'} (hS : IsClosed S)
    (hA : IsClosed A) (e : ↥(f ⁻¹' Sᶜ) ≃ₜ ↥(Sᶜ : Set T')) (he : ∀ w, (e w : T') = f w)
    (hE : Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ f ⁻¹' A) (f ⁻¹' S))
    (hDS : ∀ D, Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ A) D → ¬ D ⊆ S) :
    {Z | Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ f ⁻¹' A) Z} =
      insert (f ⁻¹' S) ((fun D => closure (f ⁻¹' D \ f ⁻¹' S)) ''
        {D | Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ A) D}) := by
  have hEc : IsClosed (f ⁻¹' S) := hS.preimage hf
  -- `f` maps `T \ E` onto `T' \ S`
  have hsurj : ∀ x ∉ S, ∃ w ∉ f ⁻¹' S, f w = x := fun x hx =>
    ⟨(e.symm ⟨x, hx⟩).1, (e.symm ⟨x, hx⟩).2, by rw [← he, e.apply_symm_apply]⟩
  -- `f⁻¹(D) \ E` is irreducible when `D` is irreducible and not inside `S`
  have hirr : ∀ D, IsIrreducible D → ¬ D ⊆ S → IsIrreducible (f ⁻¹' D \ f ⁻¹' S) := by
    intro D hD hDS
    obtain ⟨x, hxD, hxS⟩ := Set.not_subset.1 hDS
    have h1 : IsIrreducible (Subtype.val ⁻¹' D : Set ↥(Sᶜ : Set T')) :=
      ⟨⟨⟨x, hxS⟩, hxD⟩, hD.2.preimage hS.isOpen_compl.isOpenEmbedding_subtypeVal⟩
    have h2 := h1.image (fun y => (e.symm y : T))
      (continuous_subtype_val.comp e.symm.continuous).continuousOn
    convert h2 using 1
    ext w
    refine ⟨fun hw => ⟨e ⟨w, hw.2⟩, by rw [Set.mem_preimage, he]; exact hw.1, by simp⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    refine ⟨?_, (e.symm y).2⟩
    rw [Set.mem_preimage, ← he, e.apply_symm_apply]
    exact hy
  -- an irreducible set not inside `E` is the closure of its part outside `E`
  have hdense : ∀ Z : Set T, IsIrreducible Z → ¬ Z ⊆ f ⁻¹' S → Z ⊆ closure (Z \ f ⁻¹' S) :=
    fun Z hZ hZE => subset_closure_inter_of_isPreirreducible_of_isOpen hZ.2 hEc.isOpen_compl
      (Set.not_subset.1 hZE)
  have hirrZ : ∀ Z : Set T, IsIrreducible Z → ¬ Z ⊆ f ⁻¹' S → IsIrreducible (Z \ f ⁻¹' S) := by
    intro Z hZ hZE
    rw [← isIrreducible_iff_closure]
    convert hZ.closure using 1
    exact le_antisymm (closure_mono Set.sdiff_subset)
      (closure_minimal (hdense Z hZ hZE) isClosed_closure)
  -- the image of an irreducible part of `f⁻¹(A)` lies in a closed irreducible part of `A`
  have himage : ∀ V : Set T, IsIrreducible V → V ⊆ f ⁻¹' A →
      IsIrreducible (closure (f '' V)) ∧ closure (f '' V) ⊆ A := fun V hV hVA =>
    ⟨(hV.image f hf.continuousOn).closure,
      closure_minimal (Set.image_subset_iff.mpr hVA) hA⟩
  -- the strict transform of a maximal `D` is irreducible and lies in `f⁻¹(A)`
  have hD' : ∀ D, Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ A) D →
      IsIrreducible (closure (f ⁻¹' D \ f ⁻¹' S)) ∧ closure (f ⁻¹' D \ f ⁻¹' S) ⊆ f ⁻¹' A :=
    fun D hD => ⟨(hirr D hD.prop.1 (hDS D hD)).closure,
      closure_minimal (fun w hw => hD.prop.2 hw.1) (hA.preimage hf)⟩
  ext Z
  refine ⟨fun hZ => ?_, ?_⟩
  · have hZ : Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ f ⁻¹' A) Z := hZ
    by_cases hZE : Z ⊆ f ⁻¹' S
    · exact Or.inl (hZ.eq_of_subset hE.prop hZE)
    refine Or.inr ?_
    have hV := hirrZ Z hZ.prop.1 hZE
    obtain ⟨hC, hCA⟩ := himage _ hV (Set.sdiff_subset.trans hZ.prop.2)
    obtain ⟨D, hCD, hD⟩ := exists_maximal_isIrreducible_subset hC hCA
    refine ⟨D, hD, (hZ.eq_of_subset (hD' D hD) ((hdense Z hZ.prop.1 hZE).trans
      (closure_mono fun w hw => ⟨hCD (subset_closure ⟨w, hw, rfl⟩), hw.2⟩))).symm⟩
  · rintro (rfl | ⟨D, hD, rfl⟩)
    · exact hE
    have hD : Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ A) D := hD
    refine ⟨hD' D hD, fun Y hY hDY => ?_⟩
    obtain ⟨x, hxD, hxS⟩ := Set.not_subset.1 (hDS D hD)
    obtain ⟨w, hwE, hwx⟩ := hsurj x hxS
    have hYE : ¬ Y ⊆ f ⁻¹' S := fun h =>
      hwE (h (hDY (subset_closure ⟨by rw [Set.mem_preimage, hwx]; exact hxD, hwE⟩)))
    have hV := hirrZ Y hY.1 hYE
    obtain ⟨hC, hCA⟩ := himage _ hV (Set.sdiff_subset.trans hY.2)
    -- the image of `Y \ E` contains `D \ S`, which is dense in `D`
    have hDC : D ⊆ closure (f '' (Y \ f ⁻¹' S)) := by
      refine (subset_closure_inter_of_isPreirreducible_of_isOpen hD.prop.1.2 hS.isOpen_compl
        ⟨x, hxD, hxS⟩).trans (closure_mono fun y hy => ?_)
      obtain ⟨v, hvE, hvy⟩ := hsurj y hy.2
      exact ⟨v, ⟨hDY (subset_closure ⟨by rw [Set.mem_preimage, hvy]; exact hy.1, hvE⟩), hvE⟩,
        hvy⟩
    have hCD := hD.eq_of_subset ⟨hC, hCA⟩ hDC
    exact (hdense Y hY.1 hYE).trans (closure_mono fun v hv =>
      ⟨show f v ∈ D from hCD ▸ subset_closure ⟨v, hv, rfl⟩, hv.2⟩)

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- No component of the boundary lies in the closure of the generic point `η` of a stratum with at least two components through it: such a component would contain, hence equal, every component through `η`. -/
theorem not_subset_closure_of_mem_boundaryComponents {η : X}
    (hη2 : 2 ≤ (componentsThrough π η).ncard) {D : Set X} (hD : D ∈ boundaryComponents π) :
    ¬ D ⊆ closure {η} := by
  intro hDη
  have hD : Maximal (fun Z : Set X => IsIrreducible Z ∧ Z ⊆ π.support) D := hD
  obtain ⟨D₁, D₂, h₁, h₂, hne⟩ := (Set.one_lt_ncard_iff
    (Set.finite_of_ncard_pos (by omega))).mp (by omega : 1 < (componentsThrough π η).ncard)
  have key : ∀ D' ∈ componentsThrough π η, D = D' := fun D' hD' =>
    hD.eq_of_subset hD'.1.1 (hDη.trans
      ((isClosed_of_mem_boundaryComponents hD'.1).closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr hD'.2)))
  exact hne ((key _ h₁).symm.trans (key _ h₂))

/-- **The components of the boundary on the blowup of a stratum** (Proposition 7.6.5(1) of Volume 10). Let `(X, π)` be an snc pair with `X` locally Noetherian, `η` the generic point of a stratum `S` with at least two components of the boundary through it, and `ρ : W ⟶ X` the blowup of `X` along `S`, with exceptional set `E = ρ⁻¹(S)`. Then the components of the boundary of `ρ^* π` are `E` and the strict transforms `D'`, the closures of `ρ⁻¹(D) \ E`, of the components `D` of the boundary of `X`. -/
theorem IsBlowup.boundaryComponents_comap [IsLocallyNoetherian X] (hπ : IsSncPair π) {η : X}
    (hη : IsStratumPoint π η) (hη2 : 2 ≤ (componentsThrough π η).ncard) {W : Scheme.{u}}
    {ρ : W ⟶ X} (hρ : IsBlowup ρ (componentIdeal {η})) :
    boundaryComponents (π.comap ρ) = insert (ρ.base ⁻¹' closure {η})
      ((fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) '' boundaryComponents π) := by
  have hE := hρ.preimage_closure_mem_boundaryComponents hπ hη
  have hsupp : ((π.comap ρ).support : Set W) = ρ.base ⁻¹' π.support := by
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
  have hJ : (((componentIdeal {η}).support : Set X)) = closure {η} := by
    rw [componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have := hρ.isIso_restrict_supportCompl
  have hE' : Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ ρ.base ⁻¹' π.support)
      (ρ.base ⁻¹' ((componentIdeal {η}).support : Set X)) := by
    rw [hJ, ← hsupp]
    exact hE
  have h := setOf_maximal_isIrreducible_preimage ρ.base.hom.continuous
    (componentIdeal {η}).support.isClosed π.support.isClosed
    (ρ ∣_ supportCompl (componentIdeal {η})).homeomorph
    (fun w => morphismRestrict_base_coe ρ (supportCompl (componentIdeal {η})) w) hE'
    (fun D hD => hJ ▸ not_subset_closure_of_mem_boundaryComponents hη2 hD)
  rw [hJ, ← hsupp] at h
  exact h

/-- **Proposition 7.6.5(1) of Volume 10.** Let `(X, π)` be an snc pair with `X` locally Noetherian, `η` the generic point of a stratum `S` with at least two components of the boundary through it, and `ρ : W ⟶ X` the blowup of `X` along `S`, with exceptional set `E = ρ⁻¹(S)`. Then `(W, ρ^* π)` is an snc pair, `E` is a component of its boundary, the other components are the strict transforms `D'` of the components `D` of the boundary of `X`, and at their generic points `m_E = ∑_{D ∋ η} m_D` and `m_{D'} = m_D`. -/
theorem IsBlowup.stratumBlowup_part_one [IsLocallyNoetherian X] (hπ : IsSncPair π) {η : X}
    (hη : IsStratumPoint π η) (hη2 : 2 ≤ (componentsThrough π η).ncard) {W : Scheme.{u}}
    {ρ : W ⟶ X} (hρ : IsBlowup ρ (componentIdeal {η})) :
    IsSncPair (π.comap ρ) ∧ ρ.base ⁻¹' closure {η} ∈ boundaryComponents (π.comap ρ) ∧
      boundaryComponents (π.comap ρ) = insert (ρ.base ⁻¹' closure {η})
        ((fun D => closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) '' boundaryComponents π) ∧
      (∀ ξ, IsGenericPoint ξ (ρ.base ⁻¹' closure {η}) →
        boundaryMultiplicity (π.comap ρ) ξ (ρ.base ⁻¹' closure {η}) =
          ∑ᶠ D ∈ componentsThrough π η, boundaryMultiplicity π η D) ∧
      ∀ D ∈ boundaryComponents π, ∀ ξ,
        IsGenericPoint ξ (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) →
        boundaryMultiplicity (π.comap ρ) ξ (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) =
          boundaryMultiplicity π (ρ.base ξ) D := by
  have hJ : (((componentIdeal {η}).support : Set X)) = closure {η} := by
    rw [componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨hρ.isSncPair_comap_of_isStratumPoint hπ hη,
    hρ.preimage_closure_mem_boundaryComponents hπ hη, hρ.boundaryComponents_comap hπ hη hη2,
    fun ξ hξ => hρ.boundaryMultiplicity_preimage_closure hπ hη hξ, fun D hD ξ hξ => ?_⟩
  have h := hρ.boundaryMultiplicity_closure_preimage_diff π
    (isClosed_of_mem_boundaryComponents hD) (y := ξ) (by rw [hJ]; exact hξ)
  rw [hJ] at h
  exact h

end Singularity
