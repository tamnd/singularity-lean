/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.StepRefinement

/-!
# Normalized blowups are local on the target

Let `X` be a locally Noetherian scheme, `I` an ideal sheaf on `X` and `f : Y ⟶ X` a morphism. This file proves that `f` is the normalized blowup along `I` as soon as its restriction over each open set `U i` of a cover of `X` is the normalized blowup of `U i` along the inverse image of `I`. This is the converse of `IsNormalizedBlowup.morphismRestrict`.

The proof uses the blowup `b : B ⟶ X` along `I` (`exists_isBlowup`).

1. The inverse image of `I` on a normalized blowup along `I` is invertible, with no condition on the support of `I` (`IsNormalizedBlowup.invertible`). Every point of the normalized blowup is a specialization of a generic point, the normalization is an isomorphism at the generic points, and the blowup maps generic points off the support of `I`.
2. So the inverse image of `I` on `Y` is invertible, since it is so over each `U i`, and `f` factors as `ν ≫ b`.
3. Over `U i`, the restriction of `b` is the blowup of `U i` (`IsBlowup.morphismRestrict`), so it is isomorphic to the blowup in the given normalized blowup over `U i`, and the uniqueness of lifts identifies the restriction of `ν` with the given normalization composed with this isomorphism.
4. Being a normalization is local on the target (`IsNormalization.of_iSup_eq_top`).

## Main results

* `Singularity.IsNormalizedBlowup.invertible`: the inverse image of `I` on a normalized blowup along `I` is invertible.
* `Singularity.IsNormalization.comp_iso_hom`: a normalization followed by an isomorphism is a normalization.
* `Singularity.IsNormalization.of_iSup_eq_top`: being a normalization is local on the target.
* `Singularity.isNormalizedBlowup_of_iSup_eq_top`: being the normalized blowup along `I` is local on the target.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

/-- The inverse image of `J` on the normalized blowup `ρ : Y ⟶ X` along `J` is invertible, with no condition on the support of `J`. A point `y` of `Y` is a specialization of the generic point `η` of an irreducible component. The normalization `ν` is an isomorphism over a dense open set, which contains `η`, so `ν η` is a generic point of the blowup `b`, and `b` maps it off the support of `J`. The inverse image of `J` is principal at `y`, since it is so on the blowup, and a principal ideal of a domain that becomes the unit ideal at a generization has a non-zero generator. -/
theorem IsNormalizedBlowup.invertible {ρ : Y ⟶ X} {J : X.IdealSheafData}
    (hρ : IsNormalizedBlowup ρ J) : IsInvertibleInverseImage ρ J := by
  have := hρ.isLocallyNoetherian
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hρ
  refine isInvertibleInverseImage_of_principal hν.isDomain (fun y => ?_) fun y => ?_
  · obtain ⟨η, hηy, hη⟩ := exists_specializes_closure_mem_irreducibleComponents y
    obtain ⟨U, -, hdense, hiso⟩ := hν.birational
    have hηU : η ∈ ν ⁻¹ᵁ U :=
      mem_of_dense_of_closure_mem_irreducibleComponents hη (ν ⁻¹ᵁ U).isOpen hdense
    exact ⟨η, hηy, hb.invertible.notMem_support
      (closure_mem_irreducibleComponents_of_isIso_restrict ν U hηU hη)⟩
  · obtain ⟨a, -, ha⟩ := hb.invertible (ν y)
    have hc : pullbackIdealAt (ν ≫ b) J y =
        (pullbackIdealAt b J (ν y)).map (ν.stalkMap y).hom := by
      rw [pullbackIdealAt, pullbackIdealAt, Ideal.map_map, Scheme.Hom.stalkMap_comp]
      rfl
    refine ⟨(ν.stalkMap y).hom a, ?_⟩
    rw [hc, show pullbackIdealAt b J (ν y) = Ideal.span {a} from ha, Ideal.map_span,
      Set.image_singleton]

/-- A normalization followed by an isomorphism of the target is a normalization. -/
theorem IsNormalization.comp_iso_hom {B B' : Scheme.{u}} {ν : Y ⟶ B} (h : IsNormalization ν)
    (e : B ≅ B') : IsNormalization (ν ≫ e.hom) where
  isDomain := h.isDomain
  isIntegrallyClosed := h.isIntegrallyClosed
  isFinite := by
    have := h.isFinite
    infer_instance
  birational := by
    obtain ⟨U, hU, hd, hiso⟩ := h.birational
    have hpre : e.hom ⁻¹ᵁ (e.inv ⁻¹ᵁ U) = U := by
      rw [← Scheme.Hom.comp_preimage, e.hom_inv_id, Scheme.Hom.id_preimage]
    refine ⟨e.inv ⁻¹ᵁ U, hU.preimage e.inv.isOpenEmbedding.isOpenMap, ?_, ?_⟩
    · rw [Scheme.Hom.comp_preimage, hpre]
      exact hd
    · rw [morphismRestrict_comp]
      have : IsIso (ν ∣_ e.hom ⁻¹ᵁ (e.inv ⁻¹ᵁ U)) :=
        ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
          (morphismRestrictEq ν hpre)).mpr hiso
      have he : IsIso (e.hom ∣_ e.inv ⁻¹ᵁ U) :=
        IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme)
          (show IsIso e.hom from inferInstance) _
      exact IsIso.comp_isIso' this he

/-- A set is dense as soon as its preimage under each map of a family of continuous maps whose ranges cover the space is dense. -/
theorem dense_of_forall_dense_preimage {α : Type*} [TopologicalSpace α] {ι : Type*}
    {β : ι → Type*} [∀ i, TopologicalSpace (β i)] (φ : ∀ i, β i → α)
    (hφ : ∀ i, Continuous (φ i)) (hcov : ∀ x, ∃ i y, φ i y = x) {S : Set α}
    (hS : ∀ i, Dense (φ i ⁻¹' S)) : Dense S := by
  refine dense_iff_inter_open.2 fun O hO ⟨x, hx⟩ => ?_
  obtain ⟨i, y, rfl⟩ := hcov x
  obtain ⟨z, hzO, hzS⟩ := (hS i).inter_open_nonempty (φ i ⁻¹' O) (hO.preimage (hφ i)) ⟨y, hx⟩
  exact ⟨φ i z, hzO, hzS⟩

/-- **Being a normalization is local on the target.** Let the open sets `V i` cover `B`. If the restriction `ν⁻¹(V i) ⟶ V i` of `ν : Y ⟶ B` is a normalization for every `i`, then so is `ν`. The local rings of `Y` are those of the open sets `ν⁻¹(V i)`, finiteness is local on the target, and if `ν⁻¹(V i) ⟶ V i` is an isomorphism over a dense open set `W i` of `V i` with dense preimage, then `ν` is an isomorphism over the union of the `W i`, which is dense in `B` with dense preimage. -/
theorem IsNormalization.of_iSup_eq_top {B : Scheme.{u}} (ν : Y ⟶ B) {ι : Type*}
    (V : ι → B.Opens) (hV : iSup V = ⊤) (h : ∀ i, IsNormalization (ν ∣_ V i)) :
    IsNormalization ν := by
  have hcovB : ∀ x : B, ∃ i, ∃ v : (V i).toScheme, (V i).ι v = x := fun x => by
    have hx : x ∈ iSup V := by
      rw [hV]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  have hcovY : ∀ y : Y, ∃ i, ∃ v : (ν ⁻¹ᵁ V i).toScheme, (ν ⁻¹ᵁ V i).ι v = y := fun y => by
    have hy : ν y ∈ iSup V := by
      rw [hV]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
    exact ⟨i, ⟨y, hi⟩, rfl⟩
  refine ⟨fun y => ?_, fun y => ?_, ?_, ?_⟩
  · obtain ⟨i, v, rfl⟩ := hcovY y
    have := (h i).isDomain v
    exact (asIso ((ν ⁻¹ᵁ V i).ι.stalkMap v)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  · obtain ⟨i, v, rfl⟩ := hcovY y
    have := (h i).isIntegrallyClosed v
    exact IsIntegrallyClosed.of_equiv
      (asIso ((ν ⁻¹ᵁ V i).ι.stalkMap v)).commRingCatIsoToRingEquiv.symm
  · set_option backward.isDefEq.respectTransparency.types false in
    exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) V hV fun i => (h i).isFinite
  · choose W hW hWd hWiso using fun i => (h i).birational
    let O : ι → B.Opens := fun i => (V i).ι ''ᵁ W i
    refine ⟨iSup O, ?_, ?_, ?_⟩
    · refine dense_of_forall_dense_preimage (fun i => (V i).ι) (fun i => (V i).ι.continuous)
        hcovB fun i => (hW i).mono fun w hw => ?_
      exact Opens.mem_iSup.2 ⟨i, w, hw, rfl⟩
    · refine dense_of_forall_dense_preimage (fun i => (ν ⁻¹ᵁ V i).ι)
        (fun i => (ν ⁻¹ᵁ V i).ι.continuous) hcovY fun i => (hWd i).mono fun w hw => ?_
      refine Opens.mem_iSup.2 ⟨i, (ν ∣_ V i) w, hw, ?_⟩
      change ((ν ∣_ V i) ≫ (V i).ι) w = ((ν ⁻¹ᵁ V i).ι ≫ ν) w
      rw [morphismRestrict_ι]
    · refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
        (fun i => (iSup O).ι ⁻¹ᵁ O i)
        (by rw [← Scheme.Hom.preimage_iSup, Scheme.Opens.ι_preimage_self]) fun i => ?_
      have e : (iSup O).ι ''ᵁ ((iSup O).ι ⁻¹ᵁ O i) = O i := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
        exact inf_eq_right.2 (le_iSup O i)
      have h₁ := (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
        (morphismRestrictRestrict ν (iSup O) ((iSup O).ι ⁻¹ᵁ O i))
      rw [e] at h₁
      exact h₁.mpr (((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
        (morphismRestrictRestrict ν (V i) (W i))).mp (hWiso i))

/-- **Normalized blowups are local on the target.** Let `X` be locally Noetherian, `I` an ideal sheaf on `X` and let the open sets `U i` cover `X`. If for every `i` the restriction `f⁻¹(U i) ⟶ U i` of `f : Y ⟶ X` is the normalized blowup of `U i` along the inverse image of `I`, then `f` is the normalized blowup of `X` along `I`. This is the converse of `IsNormalizedBlowup.morphismRestrict`.

The inverse image of `I` on `Y` is invertible, since it is so over each `U i` (`IsNormalizedBlowup.invertible`). So `f` factors as `ν ≫ b` through the blowup `b : B ⟶ X` along `I`. Over `U i`, the given normalized blowup is `νᵢ ≫ bᵢ` with `bᵢ` a blowup of `U i`, and the restriction of `b` is another one (`IsBlowup.morphismRestrict`), so there is an isomorphism `e` between them over `U i`. By the uniqueness of lifts through the restriction of `b`, the restriction of `ν` over `U i` is `νᵢ ≫ e`, a normalization. Being a normalization is local on the target (`IsNormalization.of_iSup_eq_top`). -/
theorem isNormalizedBlowup_of_iSup_eq_top [IsLocallyNoetherian X] {f : Y ⟶ X}
    {I : X.IdealSheafData} {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (h : ∀ i, IsNormalizedBlowup (f ∣_ U i) (I.comap (U i).ι)) : IsNormalizedBlowup f I := by
  have : IsLocallyNoetherian Y :=
    (isLocallyNoetherian_iff_openCover
      (Y.openCoverOfIsOpenCover _ (f.iSup_preimage_eq_top hU))).2
      fun i => (h i).isLocallyNoetherian
  have hinv : IsInvertibleInverseImage f I := fun y => by
    have hy : f y ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
    have hi' := isInvertibleInverseImage_comap_iff.1 (h i).invertible
    rw [morphismRestrict_ι] at hi'
    exact (isInvertibleInverseImageAt_comp_iff (f ⁻¹ᵁ U i).ι f I ⟨y, hi⟩).1 (hi' ⟨y, hi⟩)
  obtain ⟨B, b, hb⟩ := exists_isBlowup I
  obtain ⟨ν, rfl, -⟩ := hb.universal Y f hinv
  refine ⟨B, b, ν, hb, IsNormalization.of_iSup_eq_top ν (fun i => b ⁻¹ᵁ U i)
    (b.iSup_preimage_eq_top hU) fun i => ?_, rfl⟩
  obtain ⟨Bi, bi, νi, hbi, hνi, hfi⟩ := h i
  have hbU := hb.morphismRestrict (U i)
  obtain ⟨e, he⟩ := hbi.exists_iso hbU
  have hk : ν ∣_ b ⁻¹ᵁ U i = νi ≫ e.hom := by
    have hc : ν ∣_ b ⁻¹ᵁ U i ≫ b ∣_ U i = (ν ≫ b) ∣_ U i := (morphismRestrict_comp ν b (U i)).symm
    have he' : (νi ≫ e.hom) ≫ b ∣_ U i = (ν ≫ b) ∣_ U i := by
      rw [Category.assoc, he, hfi]
    exact hbU.hom_ext (by rw [hc]; exact (h i).invertible) (hc.trans he'.symm)
  rw [hk]
  exact hνi.comp_iso_hom e

end Singularity
