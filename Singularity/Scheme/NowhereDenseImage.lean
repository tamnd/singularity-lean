/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.NormalizedBlowupIso

/-!
# The center of a composite of normalized blowups is nowhere dense

Proposition 6.2.10 of Volume 10 composes the normalized blowup `g : Z ⟶ X` along `J` with a
normalized blowup of `Z` along `J'`, and the composite is a normalized blowup of `X` along an ideal
`J''` with `V(J'') ⊆ V(J) ∪ g(V(J'))`. Normalized blowups are only taken along ideals whose support
is nowhere dense, so this file shows that `V(J) ∪ g(V(J'))` is nowhere dense when `V(J)` and
`V(J')` are.

The argument is topological. Let `f : Z → X` be continuous and closed, `C` a closed nowhere dense
subset of `X`, and suppose that `f` is injective over the complement of `C` and has image containing
it. Let `S` be closed and nowhere dense in `Z`. If a nonempty open set `O` lies in `C ∪ f(S)`, it
meets the complement of `C`, and the inverse image of `O` minus `C` is a nonempty open subset of
`Z` that lies in `S` by injectivity, which is impossible. A normalized blowup of an integral normal
scheme is an isomorphism over the complement of the support of `J`, so it satisfies these
hypotheses.

## Main results

* `Singularity.isNowhereDense_union_image`: the topological statement.
* `Singularity.isNowhereDense_support_union_image`: the statement for a morphism of schemes that
  is closed and an isomorphism over the complement of the support of `J`.
* `Singularity.IsNormalizedBlowup.isNowhereDense_support_union_image`: the statement for a
  normalized blowup.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Let `f : Z → X` be continuous and closed, `C` a closed nowhere dense subset of `X`, and suppose
that `f` is injective over the complement of `C` and that its image contains the complement of `C`.
For a closed nowhere dense subset `S` of `Z`, the set `C ∪ f(S)` is nowhere dense. -/
theorem isNowhereDense_union_image {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    {f : Z → X} (hf : Continuous f) (hfc : IsClosedMap f) {C : Set X} (hC : IsClosed C)
    (hCn : IsNowhereDense C) (hinj : Set.InjOn f (f ⁻¹' Cᶜ)) (hsurj : Cᶜ ⊆ Set.range f)
    {S : Set Z} (hS : IsClosed S) (hSn : IsNowhereDense S) : IsNowhereDense (C ∪ f '' S) := by
  have hcl : IsClosed (C ∪ f '' S) := hC.union (hfc S hS)
  rw [hcl.isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
  rintro ⟨x₀, hx₀⟩
  rw [hC.isNowhereDense_iff] at hCn
  rw [hS.isNowhereDense_iff] at hSn
  obtain ⟨x, hxO, hxC⟩ : ∃ x ∈ interior (C ∪ f '' S), x ∉ C := by
    by_contra! h
    have hO : interior (C ∪ f '' S) ⊆ interior C := interior_maximal h isOpen_interior
    rw [hCn] at hO
    exact hO hx₀
  obtain ⟨z, rfl⟩ := hsurj hxC
  have hV : IsOpen (f ⁻¹' (interior (C ∪ f '' S) ∩ Cᶜ)) :=
    (isOpen_interior.inter hC.isOpen_compl).preimage hf
  have hVS : f ⁻¹' (interior (C ∪ f '' S) ∩ Cᶜ) ⊆ S := by
    rintro z' ⟨hz'O, hz'C⟩
    rcases interior_subset hz'O with h | ⟨s, hs, hsz⟩
    · exact absurd h hz'C
    · have hsC : s ∈ f ⁻¹' Cᶜ := by
        show f s ∈ Cᶜ
        rw [hsz]
        exact hz'C
      rw [hinj hsC hz'C hsz] at hs
      exact hs
  have hVi : f ⁻¹' (interior (C ∪ f '' S) ∩ Cᶜ) ⊆ interior S := interior_maximal hVS hV
  rw [hSn] at hVi
  exact hVi ⟨hxO, hxC⟩

variable {X Z : Scheme.{u}}

/-- Let `g : Z ⟶ X` be a closed morphism of schemes that is an isomorphism over the complement of
the support of `J`, whose support is nowhere dense. For a closed nowhere dense subset `S` of `Z`,
the set `V(J) ∪ g(S)` is nowhere dense. -/
theorem isNowhereDense_support_union_image {g : Z ⟶ X} {J : X.IdealSheafData}
    [IsIso (g ∣_ supportCompl J)] (hg : IsClosedMap g) (hJ : IsNowhereDense (J.support : Set X))
    {S : Set Z} (hS : IsClosed S) (hSn : IsNowhereDense S) :
    IsNowhereDense ((J.support : Set X) ∪ g '' S) := by
  have hbij := (g ∣_ supportCompl J).homeomorph.bijective
  refine isNowhereDense_union_image g.continuous hg J.support.isClosed hJ ?_ ?_ hS hSn
  · intro a ha b hb hab
    have e1 := morphismRestrict_base_coe g (supportCompl J) ⟨a, ha⟩
    have e2 := morphismRestrict_base_coe g (supportCompl J) ⟨b, hb⟩
    have h := hbij.1 (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Subtype.ext (e1.trans (hab.trans e2.symm)))
    exact congrArg Subtype.val h
  · intro x hx
    obtain ⟨⟨z, hz⟩, hzx⟩ := hbij.2 ⟨x, hx⟩
    exact ⟨z, (morphismRestrict_base_coe g (supportCompl J) ⟨z, hz⟩).symm.trans
      (congrArg Subtype.val hzx)⟩

/-- Let `g : Z ⟶ X` be the normalized blowup along `J` of an integral locally Noetherian scheme
with integrally closed local rings, where the support of `J` is nowhere dense. For a closed nowhere
dense subset `S` of `Z`, the set `V(J) ∪ g(S)` is nowhere dense. -/
theorem IsNormalizedBlowup.isNowhereDense_support_union_image [IsLocallyNoetherian X]
    [IsIntegral X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {g : Z ⟶ X}
    {J : X.IdealSheafData} (hg : IsNormalizedBlowup g J) (hJ : IsNowhereDense (J.support : Set X))
    {S : Set Z} (hS : IsClosed S) (hSn : IsNowhereDense S) :
    IsNowhereDense ((J.support : Set X) ∪ g '' S) := by
  have := hg.isIso_restrict_supportCompl hX
  have := hg.isProper
  exact Singularity.isNowhereDense_support_union_image g.isClosedMap hJ hS hSn

end Singularity
