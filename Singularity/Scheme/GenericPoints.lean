/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Noetherian
import Singularity.Scheme.StalkIdeal
import Singularity.Statements.Control

/-!
# Generic points and invertible inverse images

This file collects the facts about generic points of irreducible components that Proposition 6.2.5 of Volume 10 uses. A morphism preserves generic points if it maps the generic point of every irreducible component to the generic point of an irreducible component (`PreservesGenericPoints`).

On a locally Noetherian scheme every irreducible component contains a nonempty open set, because an affine open set is a Noetherian space with finitely many irreducible components. So a generic point of an irreducible component lies in every dense open set, and in no closed nowhere dense set.

The stalk of an ideal sheaf, and of its inverse image, at a generization is the image of the stalk under the specialization map. So if the local rings of `W` are domains and every point of `W` has a generization that `h : W ⟶ X` maps off the support of `J`, then the inverse image of `J` is invertible as soon as it is principal at each point: a generator `0` would make the inverse image `0` at the generization, where it is the unit ideal. This gives one direction of Proposition 6.2.5(2): a morphism from a normal scheme that preserves generic points and factors through a morphism with an invertible inverse image of `J` has an invertible inverse image of `J`.

## Main results

* `PreservesGenericPoints h`: `h` maps generic points of irreducible components to generic points of irreducible components.
* `Singularity.exists_isOpen_subset_of_mem_irreducibleComponents`: an irreducible component of a locally Noetherian scheme contains a nonempty open set.
* `Singularity.mem_of_dense_of_closure_mem_irreducibleComponents`: a generic point of an irreducible component of a locally Noetherian scheme lies in every dense open set.
* `Singularity.pullbackIdealAt_eq_map_stalkSpecializes`: the inverse image of an ideal sheaf at a generization is the image under the specialization map.
* `Singularity.isInvertibleInverseImage_of_principal`: a principal inverse image is invertible when the local rings are domains and every point has a generization off the inverse image of the support.
* `Singularity.PreservesGenericPoints.isInvertibleInverseImage_of_comp`: Proposition 6.2.5(2), the converse direction.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

variable {X Y W : Scheme.{u}}

/-- The morphism `h : W ⟶ X` preserves generic points (before Proposition 6.2.5 of Volume 10 of the handbook): it maps the generic point of every irreducible component of `W` to the generic point of an irreducible component of `X`. -/
def PreservesGenericPoints {W : Scheme.{u}} (h : W ⟶ X) : Prop :=
  ∀ x : W, closure ({x} : Set W) ∈ irreducibleComponents W →
    closure ({h x} : Set X) ∈ irreducibleComponents X

/-- An irreducible component of a locally Noetherian scheme contains a nonempty open set. Its
trace on an affine open set is an irreducible component of a Noetherian space, which has finitely
many irreducible components. -/
theorem exists_isOpen_subset_of_mem_irreducibleComponents [IsLocallyNoetherian X] {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) : ∃ o : Set X, IsOpen o ∧ o.Nonempty ∧ o ⊆ Z := by
  obtain ⟨z, hz⟩ := hZ.1.nonempty
  obtain ⟨U, hU⟩ := exists_affineOpens_mem z
  have := IsLocallyNoetherian.component_noetherian U
  have : NoetherianSpace U.1 := noetherianSpace_of_isAffineOpen U.1 U.2
  have hpre : (Subtype.val : U.1 → X) ⁻¹' Z ∈ irreducibleComponents U.1 :=
    preimage_mem_irreducibleComponents hZ U.1.isOpenEmbedding' ⟨z, hz, ⟨⟨z, hU⟩, rfl⟩⟩
  obtain ⟨o, ho, hne, hoZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hpre
  exact ⟨Subtype.val '' o, U.1.isOpenEmbedding'.isOpenMap o ho, hne.image _,
    by rintro _ ⟨x, hx, rfl⟩; exact hoZ hx⟩

/-- A generic point of an irreducible component of a locally Noetherian scheme lies in every dense
open set. -/
theorem mem_of_dense_of_closure_mem_irreducibleComponents [IsLocallyNoetherian X] {x : X}
    (hx : closure ({x} : Set X) ∈ irreducibleComponents X) {U : Set X} (hU : IsOpen U)
    (hd : Dense U) : x ∈ U := by
  obtain ⟨o, ho, hne, hoZ⟩ := exists_isOpen_subset_of_mem_irreducibleComponents hx
  obtain ⟨z, hzo, hzU⟩ := hd.inter_open_nonempty o ho hne
  exact (specializes_iff_mem_closure.mpr (hoZ hzo)).mem_open hU hzU

/-- A generic point of an irreducible component of a locally Noetherian scheme lies in no closed
nowhere dense set. -/
theorem notMem_of_isNowhereDense_of_closure_mem_irreducibleComponents [IsLocallyNoetherian X]
    {x : X} (hx : closure ({x} : Set X) ∈ irreducibleComponents X) {F : Set X} (hF : IsClosed F)
    (hFn : IsNowhereDense F) : x ∉ F :=
  mem_of_dense_of_closure_mem_irreducibleComponents hx hF.isOpen_compl
    (interior_eq_empty_iff_dense_compl.mp (hF.isNowhereDense_iff.mp hFn))

/-- Every point of a scheme is a specialization of the generic point of an irreducible
component. -/
theorem exists_specializes_closure_mem_irreducibleComponents (w : W) :
    ∃ η : W, η ⤳ w ∧ closure ({η} : Set W) ∈ irreducibleComponents W := by
  obtain ⟨C, hC, hwC⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {w} isIrreducible_singleton
  have hCi : IsIrreducible C := hC.1
  have hη : closure ({hCi.genericPoint} : Set W) = C :=
    hCi.closure_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
  exact ⟨hCi.genericPoint,
    specializes_iff_mem_closure.mpr (by rw [hη]; exact hwC (Set.mem_singleton w)),
    by rw [hη]; exact hC⟩

/-- If `h` preserves generic points and the support of `J` is nowhere dense, every point of the
source is a specialization of a point that `h` maps off the support of `J`. -/
theorem PreservesGenericPoints.exists_specializes_notMem [IsLocallyNoetherian X] {h : W ⟶ X}
    (hh : PreservesGenericPoints h) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) (w : W) :
    ∃ η : W, η ⤳ w ∧ h η ∉ J.support := by
  obtain ⟨η, hηw, hη⟩ := exists_specializes_closure_mem_irreducibleComponents w
  exact ⟨η, hηw,
    notMem_of_isNowhereDense_of_closure_mem_irreducibleComponents (hh η hη) J.support.isClosed hJ⟩

/-- The stalk of an ideal sheaf at a generization `x` of `x'` is the image of the stalk at `x'`
under the specialization map. -/
theorem stalkIdeal_eq_map_stalkSpecializes (D : X.IdealSheafData) {x x' : X} (h : x ⤳ x') :
    stalkIdeal D x = (stalkIdeal D x').map (X.presheaf.stalkSpecializes h).hom := by
  obtain ⟨U, hU⟩ := exists_affineOpens_mem x'
  have hxU : x ∈ U.1 := h.mem_open U.1.isOpen hU
  rw [stalkIdeal_eq_map_germ D U hxU, stalkIdeal_eq_map_germ D U hU, Ideal.map_map,
    ← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]

/-- The inverse image of an ideal sheaf at a generization `y` of `y'` is the image of the inverse
image at `y'` under the specialization map. -/
theorem pullbackIdealAt_eq_map_stalkSpecializes (f : Y ⟶ X) (J : X.IdealSheafData) {y y' : Y}
    (h : y ⤳ y') :
    pullbackIdealAt f J y = (pullbackIdealAt f J y').map (Y.presheaf.stalkSpecializes h).hom := by
  rw [pullbackIdealAt, pullbackIdealAt,
    stalkIdeal_eq_map_stalkSpecializes J (f.base.hom.map_specializes h), Ideal.map_map,
    Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    Scheme.Hom.stalkSpecializes_stalkMap]

/-- If the local rings of `W` are domains and every point of `W` is a specialization of a point
that `h` maps off the support of `J`, the inverse image of `J` along `h` is invertible as soon as
it is principal at every point. A generator `0` would make the inverse image `0` at the
generization, where it is the unit ideal. -/
theorem isInvertibleInverseImage_of_principal {h : W ⟶ X} {J : X.IdealSheafData}
    (hW : ∀ w : W, IsDomain (W.presheaf.stalk w))
    (hgen : ∀ w : W, ∃ η : W, η ⤳ w ∧ h η ∉ J.support)
    (hp : ∀ w : W, ∃ a, pullbackIdealAt h J w = Ideal.span {a}) :
    IsInvertibleInverseImage h J := by
  intro w
  have := hW w
  obtain ⟨a, ha⟩ := hp w
  refine ⟨a, mem_nonZeroDivisors_of_ne_zero fun h0 => ?_, ha⟩
  obtain ⟨η, hηw, hη⟩ := hgen w
  have htop : pullbackIdealAt h J η = ⊤ := by
    rw [pullbackIdealAt, not_not.mp (mt stalkIdeal_ne_top_iff.mp hη), Ideal.map_top]
  rw [pullbackIdealAt_eq_map_stalkSpecializes h J hηw, ha, h0,
    Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot] at htop
  exact bot_ne_top htop

/-- Proposition 6.2.5(2) of Volume 10, the converse direction. Let `X` be locally Noetherian, `J`
an ideal sheaf whose support is nowhere dense and `ρ : Y ⟶ X` a morphism along which the inverse
image of `J` is invertible. A morphism `h : W ⟶ X` from a scheme whose local rings are domains that
preserves generic points and factors through `ρ` has an invertible inverse image of `J`. -/
theorem PreservesGenericPoints.isInvertibleInverseImage_of_comp [IsLocallyNoetherian X]
    (hW : ∀ w : W, IsDomain (W.presheaf.stalk w)) {h : W ⟶ X} (hh : PreservesGenericPoints h)
    {J : X.IdealSheafData} (hJ : IsNowhereDense (J.support : Set X)) {ρ : Y ⟶ X}
    (hρ : IsInvertibleInverseImage ρ J) (k : W ⟶ Y) (hk : k ≫ ρ = h) :
    IsInvertibleInverseImage h J := by
  refine isInvertibleInverseImage_of_principal hW (hh.exists_specializes_notMem hJ) fun w => ?_
  subst hk
  obtain ⟨a, -, ha⟩ := hρ (k w)
  have hc : pullbackIdealAt (k ≫ ρ) J w =
      (pullbackIdealAt ρ J (k w)).map (k.stalkMap w).hom := by
    rw [pullbackIdealAt, pullbackIdealAt, Ideal.map_map, Scheme.Hom.stalkMap_comp]
    rfl
  refine ⟨(k.stalkMap w).hom a, ?_⟩
  rw [hc, show pullbackIdealAt ρ J (k w) = Ideal.span {a} from ha, Ideal.map_span,
    Set.image_singleton]

end Singularity
