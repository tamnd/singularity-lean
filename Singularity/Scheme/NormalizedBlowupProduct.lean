/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupRestrict
import Singularity.Scheme.NormalIsoCriterion
import Singularity.Scheme.NormalizedBlowupLift

/-!
# Proposition 6.2.5(3): normalized blowups along a product

Let `X` be a locally Noetherian scheme, `I` and `J` ideal sheaves on `X` whose supports are nowhere dense, `p : X₁ ⟶ X` the normalized blowup along `I` and `q : X₂ ⟶ X₁` the normalized blowup along `J 𝒪_{X₁}`. This file proves Proposition 6.2.5(3) of Volume 10: the support of `J 𝒪_{X₁}` is nowhere dense, and `q ≫ p` is the normalized blowup of `X` along `I J`. If `X` is normal and `L` is invertible, the normalized blowup along `K` is also the normalized blowup along `L K`, and the identity of `X` is the normalized blowup along `L`. A normal locally Noetherian scheme is integral only locally, so the first of these goes through an integral open cover of `X` (`exists_isIntegral_open_of_isDomain`) and the blowup over each open set (`IsBlowup.isIntegral_preimage`).

The proof follows the book. Both `X₂` and the normalized blowup `Y` along `I J` are normal and map to `X` preserving generic points. On `X₂` the inverse images of `I` and `J` are invertible, hence so is that of `I J`, and part 2 of the proposition gives `α : X₂ ⟶ Y` over `X`. On `Y` the inverse image of `I J` is invertible, so both factors are (fact (b) of Proposition 6.1.6, `OneBlowup.isInvertibleInverseImage_mul_iff`), and part 2 gives `Y ⟶ X₁` and then `β : Y ⟶ X₂`. The composites are identities by the uniqueness in part 2 (`IsNormalizedBlowup.hom_ext`). The precise form of part 1, that a point of a normalized blowup over a generic point is a generic point, is what makes `Y ⟶ X₁` preserve generic points.

The isomorphism holds over every locally Noetherian scheme (`IsNormalizedBlowup.exists_iso_comp`). To say that `q ≫ p` is itself a normalized blowup along `I J` one needs a normalized blowup along `I J` to exist, which Theorem 6.2.4 gives for integral Noetherian schemes with universally finite normalizations locally, such as those locally of finite type over a field (`IsNormalizedBlowup.comp`). The statement on an invertible factor `L` needs no existence theorem: the blowup along `K` is the blowup along `L K` (Lemma 12.2.5, `IsBlowup.of_mul`).

## Main results

* `Singularity.IsNormalization.iso_hom_comp`, `Singularity.IsNormalizedBlowup.iso_hom_comp`: a normalization or a normalized blowup composed with an isomorphism is one.
* `Singularity.IsNormalizedBlowup.closure_mem_irreducibleComponents`: Proposition 6.2.5(1), the precise form: a point over a generic point is a generic point.
* `Singularity.PreservesGenericPoints.comp'`, `Singularity.IsNormalizedBlowup.preservesGenericPoints_of_comp`: composites and lifts of morphisms that preserve generic points.
* `Singularity.IsNormalizedBlowup.isNowhereDense_support_comap`: the first claim of Proposition 6.2.5(3).
* `Singularity.IsNormalizedBlowup.exists_iso_comp`: Proposition 6.2.5(3), `Bl^ν_{IJ} X ≅ Bl^ν_{J𝒪_{X₁}} X₁` over `X`.
* `Singularity.IsNormalizedBlowup.comp`: Proposition 6.2.5(3) for integral Noetherian schemes with universally finite normalizations locally: `q ≫ p` is the normalized blowup along `I J`.
* `Singularity.isNormalizedBlowup_id`: the identity of a normal scheme is the normalized blowup along an invertible ideal sheaf.
* `Singularity.IsBlowup.isDomain_stalk`: the local rings of a blowup of a normal scheme along an ideal sheaf with nowhere dense support are domains.
* `Singularity.IsNormalizedBlowup.mul_left`: Proposition 6.2.5(3), the normalized blowup along `K` of a normal scheme is the normalized blowup along `L K` for invertible `L`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

variable {X Y W : Scheme.{u}}

/-- A normalization composed with an isomorphism on the source is a normalization. -/
theorem IsNormalization.iso_hom_comp {Y' B : Scheme.{u}} (e : Y' ≅ Y) {ν : Y ⟶ B}
    (h : IsNormalization ν) : IsNormalization (e.hom ≫ ν) where
  isDomain y := by
    have := h.isDomain (e.hom y)
    exact (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  isIntegrallyClosed y := by
    have := h.isIntegrallyClosed (e.hom y)
    exact IsIntegrallyClosed.of_equiv (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
  isFinite := by
    have := h.isFinite
    infer_instance
  birational := by
    obtain ⟨U, hU, hd, hiso⟩ := h.birational
    refine ⟨U, hU, hd.preimage e.hom.isOpenEmbedding.isOpenMap, ?_⟩
    have : IsIso e.hom := inferInstance
    have he : IsIso (e.hom ∣_ ν ⁻¹ᵁ U) := by
      delta morphismRestrict
      infer_instance
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' he hiso

/-- A normalized blowup composed with an isomorphism on the source is a normalized blowup. -/
theorem IsNormalizedBlowup.iso_hom_comp {Y' : Scheme.{u}} (e : Y' ≅ Y) {ρ : Y ⟶ X}
    {J : X.IdealSheafData} (h : IsNormalizedBlowup ρ J) : IsNormalizedBlowup (e.hom ≫ ρ) J := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := h
  exact ⟨B, b, e.hom ≫ ν, hb, hν.iso_hom_comp e, Category.assoc _ _ _⟩

/-- A composite of morphisms that preserve generic points preserves generic points. -/
theorem PreservesGenericPoints.comp' {Z : Scheme.{u}} {f : W ⟶ Y} {g : Y ⟶ Z}
    (hf : PreservesGenericPoints f) (hg : PreservesGenericPoints g) :
    PreservesGenericPoints (f ≫ g) := fun w hw => by
  rw [Scheme.Hom.comp_apply]
  exact hg _ (hf w hw)

/-- If `h : W ⟶ X` preserves generic points and `X` is locally Noetherian, the inverse image of a closed nowhere dense subset of `X` is nowhere dense. An open set in the inverse image would hold the generic point of an irreducible component of `W`, which maps to a generic point of `X`, and a generic point lies in no closed nowhere dense set. -/
theorem PreservesGenericPoints.isNowhereDense_preimage_of_isClosed [IsLocallyNoetherian X]
    {h : W ⟶ X} (hh : PreservesGenericPoints h) {F : Set X} (hF : IsClosed F)
    (hFn : IsNowhereDense F) : IsNowhereDense (h ⁻¹' F) := by
  rw [(hF.preimage h.continuous).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨η, hηw, hη⟩ := exists_specializes_closure_mem_irreducibleComponents w
  exact notMem_of_isNowhereDense_of_closure_mem_irreducibleComponents (hh η hη) hF hFn
    (interior_subset (hηw.mem_open isOpen_interior hw) : η ∈ h ⁻¹' F)

variable {ρ : Y ⟶ X} {I J : X.IdealSheafData}

/-- Proposition 6.2.5(1) of Volume 10, the precise form. Let `ρ : Y ⟶ X` be the normalized blowup of a locally Noetherian scheme along `J`, whose support is nowhere dense. A point of `Y` that maps to the generic point of an irreducible component of `X` is the generic point of an irreducible component of `Y`. The point of the blowup below it lies off the support of `J`, over which the blowup is an isomorphism, so it is a generic point, and it lies in the dense open set over which the normalization is an isomorphism. -/
theorem IsNormalizedBlowup.closure_mem_irreducibleComponents [IsLocallyNoetherian X]
    (hρ : IsNormalizedBlowup ρ J) (hJ : IsNowhereDense (J.support : Set X)) {y : Y}
    (hy : closure ({ρ y} : Set X) ∈ irreducibleComponents X) :
    closure ({y} : Set Y) ∈ irreducibleComponents Y := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hρ
  have := hb.locallyNoetherian
  have := hb.isIso_restrict_supportCompl
  obtain ⟨U, hUd, -, hiso⟩ := hν.birational
  rw [Scheme.Hom.comp_apply] at hy
  have h1 : b (ν y) ∈ supportCompl J :=
    notMem_of_isNowhereDense_of_closure_mem_irreducibleComponents hy J.support.isClosed hJ
  have h2 := closure_mem_irreducibleComponents_of_isIso_restrict_of_image b _ h1 hy
  exact closure_mem_irreducibleComponents_of_isIso_restrict_of_image ν U
    (mem_of_dense_of_closure_mem_irreducibleComponents h2 U.isOpen hUd) h2

/-- Let `ρ` be a normalized blowup along `J`, whose support is nowhere dense. If `k ≫ ρ` preserves generic points, so does `k`. -/
theorem IsNormalizedBlowup.preservesGenericPoints_of_comp [IsLocallyNoetherian X]
    (hρ : IsNormalizedBlowup ρ J) (hJ : IsNowhereDense (J.support : Set X)) {k : W ⟶ Y}
    (hk : PreservesGenericPoints (k ≫ ρ)) : PreservesGenericPoints k := fun w hw =>
  hρ.closure_mem_irreducibleComponents hJ (by rw [← Scheme.Hom.comp_apply]; exact hk w hw)

/-- The local rings of a normalized blowup are integrally closed domains. -/
theorem IsNormalizedBlowup.isDomain_isIntegrallyClosed (hρ : IsNormalizedBlowup ρ J) (y : Y) :
    IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y) := by
  obtain ⟨B, b, ν, -, hν, -⟩ := hρ
  exact ⟨hν.isDomain y, hν.isIntegrallyClosed y⟩

/-- A scheme whose local rings are domains is reduced. -/
theorem isReduced_of_isDomain_stalk (hW : ∀ w : W, IsDomain (W.presheaf.stalk w)) :
    IsReduced W := by
  have : ∀ w : W, _root_.IsReduced (W.presheaf.stalk w) := fun w => by
    have := hW w
    infer_instance
  exact isReduced_of_isReduced_stalk W

/-- The support of a product of two ideal sheaves with nowhere dense supports is nowhere dense: it is the union of the two supports, since a product of two ideals of a local ring is the unit ideal only if both are. -/
theorem isNowhereDense_support_mul (hI : IsNowhereDense (I.support : Set X))
    (hJ : IsNowhereDense (J.support : Set X)) : IsNowhereDense ((I * J).support : Set X) := by
  refine (hI.union hJ).mono fun x hx => ?_
  have hx' : x ∈ (I * J).support := hx
  rw [← stalkIdeal_ne_top_iff, stalkIdeal_mul] at hx'
  by_contra hn
  simp only [Set.mem_union, SetLike.mem_coe, not_or] at hn
  rw [← stalkIdeal_ne_top_iff, ← stalkIdeal_ne_top_iff, not_not, not_not] at hn
  rw [hn.1, hn.2, Ideal.top_mul] at hx'
  exact hx' rfl

/-- Proposition 6.2.5(3) of Volume 10, the first claim. Let `p : X₁ ⟶ X` be a normalized blowup of a locally Noetherian scheme along `I`. If the support of `J` is nowhere dense, so is the support of `J 𝒪_{X₁}`: it is the inverse image of the support of `J`, and `p` preserves generic points. -/
theorem IsNormalizedBlowup.isNowhereDense_support_comap [IsLocallyNoetherian X]
    {X₁ : Scheme.{u}} {p : X₁ ⟶ X} (hp : IsNormalizedBlowup p I)
    (hJ : IsNowhereDense (J.support : Set X)) :
    IsNowhereDense ((J.comap p).support : Set X₁) := by
  rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
  exact hp.preservesGenericPoints.isNowhereDense_preimage_of_isClosed J.support.isClosed hJ

/-- **Proposition 6.2.5(3)** of Volume 10, the isomorphism `Bl^ν_{IJ} X ≅ Bl^ν_{J𝒪_{X₁}} X₁` over `X`. Let `X` be a locally Noetherian scheme, `I` and `J` ideal sheaves whose supports are nowhere dense, `p : X₁ ⟶ X` the normalized blowup along `I`, `q : X₂ ⟶ X₁` the normalized blowup along `J 𝒪_{X₁}` and `ρ : Y ⟶ X` the normalized blowup along `I J`. Then there is an isomorphism `e : X₂ ≅ Y` with `e.hom ≫ ρ = q ≫ p`. -/
theorem IsNormalizedBlowup.exists_iso_comp [IsLocallyNoetherian X]
    (hI : IsNowhereDense (I.support : Set X)) (hJ : IsNowhereDense (J.support : Set X))
    {X₁ X₂ : Scheme.{u}} {p : X₁ ⟶ X} {q : X₂ ⟶ X₁} (hp : IsNormalizedBlowup p I)
    (hq : IsNormalizedBlowup q (J.comap p)) (hρ : IsNormalizedBlowup ρ (I * J)) :
    ∃ e : X₂ ≅ Y, e.hom ≫ ρ = q ≫ p := by
  have := hp.isLocallyNoetherian
  have := hq.isLocallyNoetherian
  have := hρ.isLocallyNoetherian
  have hJ₁ := hp.isNowhereDense_support_comap hJ
  have hIJ := isNowhereDense_support_mul hI hJ
  have hN₂ := hq.isDomain_isIntegrallyClosed
  have hNY := hρ.isDomain_isIntegrallyClosed
  have : IsReduced X₂ := isReduced_of_isDomain_stalk fun w => (hN₂ w).1
  have : IsReduced Y := isReduced_of_isDomain_stalk fun w => (hNY w).1
  have hgq := hq.preservesGenericPoints
  have hgρ := hρ.preservesGenericPoints
  have hg₂ : PreservesGenericPoints (q ≫ p) := hgq.comp' hp.preservesGenericPoints
  -- The inverse image of `I J` on `X₂` is invertible, which gives `α : X₂ ⟶ Y`.
  have hJq := hq.isInvertibleInverseImage hJ₁
  have hI₂ : IsInvertibleInverseImage (q ≫ p) I :=
    hg₂.isInvertibleInverseImage_of_comp (fun w => (hN₂ w).1) hI (hp.isInvertibleInverseImage hI)
      q rfl
  have hIJ₂ : IsInvertibleInverseImage (q ≫ p) (I * J) :=
    (OneBlowup.isInvertibleInverseImage_mul_iff _ (stalkIdeal_mul I J)).2
      ⟨hI₂, isInvertibleInverseImage_comap_iff.1 hJq⟩
  obtain ⟨α, hα⟩ := hρ.exists_lift hIJ (fun w => (hN₂ w).1) (fun w => (hN₂ w).2) hg₂ hIJ₂
  -- On `Y` both factors are invertible, which gives `β₁ : Y ⟶ X₁` and `β : Y ⟶ X₂`.
  have hIJY := hρ.isInvertibleInverseImage hIJ
  obtain ⟨hIY, hJY⟩ := (OneBlowup.isInvertibleInverseImage_mul_iff ρ (stalkIdeal_mul I J)).1 hIJY
  obtain ⟨β₁, hβ₁⟩ := hp.exists_lift hI (fun w => (hNY w).1) (fun w => (hNY w).2) hgρ hIY
  have hgβ₁ : PreservesGenericPoints β₁ :=
    hp.preservesGenericPoints_of_comp hI (by rw [hβ₁]; exact hgρ)
  have hJβ₁ : IsInvertibleInverseImage β₁ (J.comap p) :=
    isInvertibleInverseImage_comap_iff.2 (by rw [hβ₁]; exact hJY)
  obtain ⟨β, hβ⟩ := hq.exists_lift hJ₁ (fun w => (hNY w).1) (fun w => (hNY w).2) hgβ₁ hJβ₁
  -- The composites are identities by uniqueness.
  have e₁ : α ≫ β₁ = q :=
    hp.hom_ext hI hg₂ hI₂ (by rw [Category.assoc, hβ₁, hα]) rfl
  have e₂ : α ≫ β = 𝟙 X₂ :=
    hq.hom_ext hJ₁ hgq hJq (h := q) (by rw [Category.assoc, hβ, e₁]) (Category.id_comp q)
  have e₃ : β ≫ α = 𝟙 Y :=
    hρ.hom_ext hIJ hgρ hIJY (h := ρ) (by rw [Category.assoc, hα, ← Category.assoc, hβ, hβ₁])
      (Category.id_comp ρ)
  exact ⟨⟨α, β, e₂, e₃⟩, hα⟩

/-- **Proposition 6.2.5(3)** of Volume 10 over an integral Noetherian scheme with universally finite normalizations locally, for instance one locally of finite type over a field. Let `I` and `J` be ideal sheaves whose supports are nowhere dense, `p : X₁ ⟶ X` the normalized blowup along `I` and `q : X₂ ⟶ X₁` the normalized blowup along `J 𝒪_{X₁}`. Then `q ≫ p` is the normalized blowup of `X` along `I J`. A normalized blowup along `I J` exists by Theorem 6.2.4 (`LocallyUniversallyFiniteNormalization.exists_isNormalizedBlowup`), and it is isomorphic to `q ≫ p` over `X` (`IsNormalizedBlowup.exists_iso_comp`). -/
theorem IsNormalizedBlowup.comp [IsIntegral X] [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X)
    (hI : IsNowhereDense (I.support : Set X)) (hJ : IsNowhereDense (J.support : Set X))
    {X₁ X₂ : Scheme.{u}} {p : X₁ ⟶ X} {q : X₂ ⟶ X₁} (hp : IsNormalizedBlowup p I)
    (hq : IsNormalizedBlowup q (J.comap p)) : IsNormalizedBlowup (q ≫ p) (I * J) := by
  obtain ⟨Y, ρ, hρ⟩ := hN.exists_isNormalizedBlowup (I * J) (isNowhereDense_support_mul hI hJ)
  obtain ⟨e, he⟩ := hp.exists_iso_comp hI hJ hq hρ
  rw [← he]
  exact hρ.iso_hom_comp e

/-- An invertible ideal sheaf has nowhere dense support: every point is a specialization of a point off the support (`IsInvertibleInverseImage.exists_specializes_notMem`), and an open set contains the generizations of its points. -/
theorem isNowhereDense_support_of_isInvertibleInverseImage_id {L : X.IdealSheafData}
    (hL : IsInvertibleInverseImage (𝟙 X) L) : IsNowhereDense (L.support : Set X) := by
  rw [L.support.isClosed.isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
  rintro ⟨x, hx⟩
  obtain ⟨s, hs, hsn⟩ := hL.exists_specializes_notMem x
  exact hsn (interior_subset (hs.mem_open isOpen_interior hx))

/-- The preimage of a nowhere dense closed set under the inclusion of an open set is nowhere dense. -/
theorem isNowhereDense_preimage_ι {Z : Set X} (hc : IsClosed Z) (hZ : IsNowhereDense Z)
    (V : X.Opens) : IsNowhereDense (V.ι ⁻¹' Z) := by
  rw [(hc.preimage V.ι.continuous).isNowhereDense_iff, ← Set.subset_empty_iff]
  rw [hc.isNowhereDense_iff] at hZ
  intro v hv
  have h : V.ι v ∈ interior Z :=
    interior_maximal (Set.image_subset_iff.2 interior_subset)
      (V.ι.isOpenEmbedding.isOpenMap _ isOpen_interior) ⟨v, hv, rfl⟩
  rw [hZ] at h
  exact h

/-- The local rings of a blowup of a locally Noetherian scheme whose local rings are domains, along an ideal sheaf with nowhere dense support, are domains. This holds for a normal scheme, as in Proposition 6.2.5(3) of Volume 10. The image point has an integral open neighbourhood `V` (`exists_isIntegral_open_of_isDomain`), and the preimage of `V` is integral (`IsBlowup.isIntegral_preimage`). -/
theorem IsBlowup.isDomain_stalk [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) {K : X.IdealSheafData} {b : W ⟶ X}
    (hb : IsBlowup b K) (hK : IsNowhereDense (K.support : Set X)) (w : W) :
    IsDomain (W.presheaf.stalk w) := by
  obtain ⟨V, hV, _⟩ := exists_isIntegral_open_of_isDomain hX (b w)
  have := hb.isIntegral_preimage V (isNowhereDense_preimage_ι K.support.isClosed hK V)
  let v : (b ⁻¹ᵁ V).toScheme := ⟨w, hV⟩
  have : IsDomain ((b ⁻¹ᵁ V).toScheme.presheaf.stalk v) := inferInstance
  exact ((b ⁻¹ᵁ V).stalkIso v).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _

/-- Proposition 6.2.5(3) of Volume 10, `Bl^ν_L X = X`: the identity of a locally Noetherian scheme whose local rings are integrally closed domains is the normalized blowup along an invertible ideal sheaf `L`. The identity is the blowup along `L` by the universal property, and it is a normalization. -/
theorem isNormalizedBlowup_id [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {L : X.IdealSheafData} (hL : IsInvertibleInverseImage (𝟙 X) L) :
    IsNormalizedBlowup (𝟙 X) L := by
  refine ⟨X, 𝟙 X, 𝟙 X, ⟨inferInstance, hL, fun T _ g _ => ?_, inferInstance⟩,
    ⟨fun x => (hX x).1, fun x => (hX x).2, inferInstance, ⟨⊤, ?_, ?_, ?_⟩⟩, Category.id_comp _⟩
  · exact ⟨g, Category.comp_id g, fun h hh => (Category.comp_id h).symm.trans hh⟩
  · simp
  · simp
  · infer_instance

/-- **Proposition 6.2.5(3)** of Volume 10, an invertible factor: `Bl^ν_{LK} X ≅ Bl^ν_K X`. Let `X` be a locally Noetherian scheme whose local rings are domains, for instance a normal one, `L` an invertible ideal sheaf and `K` an ideal sheaf whose support is nowhere dense. A normalized blowup along `K` is a normalized blowup along `L K`. The local rings of the blowup `b` along `K` are domains (`IsBlowup.isDomain_stalk`, from the local integrality of `X`) and `b` preserves generic points, so the inverse image of `L` on it is invertible, and then `b` is the blowup along `L K` (Lemma 12.2.5, `IsBlowup.of_mul`). -/
theorem IsNormalizedBlowup.mul_left [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    {L K : X.IdealSheafData} (hL : IsInvertibleInverseImage (𝟙 X) L)
    (hK : IsNowhereDense (K.support : Set X)) {f : Y ⟶ X} (hf : IsNormalizedBlowup f K) :
    IsNormalizedBlowup f (L * K) := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hf
  have := hb.locallyNoetherian
  have := hb.isIso_restrict_supportCompl
  have hgb : PreservesGenericPoints b := fun η hη =>
    closure_mem_irreducibleComponents_of_isIso_restrict b (supportCompl K)
      (hb.invertible.notMem_support hη) hη
  have hLb : IsInvertibleInverseImage b L :=
    hgb.isInvertibleInverseImage_of_comp (hb.isDomain_stalk hX hK)
      (isNowhereDense_support_of_isInvertibleInverseImage_id hL) hL b (Category.comp_id b)
  exact ⟨B, b, ν, hb.of_mul hLb (stalkIdeal_mul L K), hν, rfl⟩

end Singularity
