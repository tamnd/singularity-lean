/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff

/-!
# Two connectedness criteria for compact sets

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. The tensor spectrum of a field over `C` is shown to be connected by passing to
finitely generated subfields and back, and the two steps use these facts about compact sets in a
Hausdorff space.

* A decreasing directed family of compact connected sets has a connected intersection. A
  neighbourhood of the intersection contains one member of the family, so a separation of the
  intersection by two disjoint open sets would separate that member.
* A compact set `X` is connected if its image `f '' X` under a continuous map is connected and
  each fibre `X ∩ f ⁻¹' {y}` over the image is preconnected. The map from `X` onto `f '' X` is a
  closed surjection, hence a quotient map, and a quotient map with connected fibres onto a
  connected space has a connected source.

## Main results

* `Singularity.Spectrum.isConnected_iInter_of_directed`: the directed intersection.
* `Singularity.Spectrum.isConnected_of_image_of_fibres`: the fibre criterion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set Topology

namespace Singularity.Spectrum

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Directed intersections of compact connected sets.** In a Hausdorff space, the intersection
of a nonempty family of compact connected sets, directed for `⊇`, is connected. -/
theorem isConnected_iInter_of_directed {ι : Type*} [Nonempty ι] {K : ι → Set X}
    (hdir : Directed (· ⊇ ·) K) (hcpt : ∀ i, IsCompact (K i)) (hconn : ∀ i, IsConnected (K i)) :
    IsConnected (⋂ i, K i) := by
  have hcl : IsClosed (⋂ i, K i) := isClosed_iInter fun i => (hcpt i).isClosed
  have hne : (⋂ i, K i).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir
      (fun i => (hconn i).nonempty) hcpt fun i => (hcpt i).isClosed
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hS : IsCompact (⋂ i, K i) := (hcpt i₀).of_isClosed_subset hcl (iInter_subset K i₀)
  refine ⟨hne, (isPreconnected_iff_subset_of_fully_disjoint_closed hcl).2 ?_⟩
  intro u v hu hv hcover huv
  obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hS.inter_right hu) (hS.inter_right hv)
      (huv.mono inter_subset_right inter_subset_right)
  have hsub : (⋂ i, K i) ⊆ U ∪ V := fun z hz =>
    (hcover hz).imp (fun h => huU ⟨hz, h⟩) fun h => hvV ⟨hz, h⟩
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact hdir hcpt ((hU.union hV).mem_nhdsSet.2 hsub)
  have hKi : (⋂ i, K i) ⊆ K i := iInter_subset K i
  rcases (hconn i).isPreconnected.subset_or_subset hU hV hUV hi with hiU | hiV
  · exact Or.inl fun z hz => (hcover hz).resolve_right fun hzv =>
      disjoint_left.1 hUV (hiU (hKi hz)) (hvV ⟨hz, hzv⟩)
  · exact Or.inr fun z hz => (hcover hz).resolve_left fun hzu =>
      disjoint_left.1 hUV (huU ⟨hz, hzu⟩) (hiV (hKi hz))

/-- **A fibre criterion for connectedness.** Let `f` be continuous with values in a Hausdorff
space and `X` compact. If `f '' X = Y` is connected and every fibre `X ∩ f ⁻¹' {y}` with `y ∈ Y`
is preconnected, then `X` is connected. -/
theorem isConnected_of_image_of_fibres {α : Type*} [TopologicalSpace α] {f : α → X}
    (hf : Continuous f) {S : Set α} {Y : Set X} (hS : IsCompact S) (himg : f '' S = Y)
    (hY : IsConnected Y) (hfib : ∀ y ∈ Y, IsPreconnected (S ∩ f ⁻¹' {y})) : IsConnected S := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 hY
  let g : S → Y := fun z => ⟨f z, himg ▸ mem_image_of_mem f z.2⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [← himg] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨⟨z, hz⟩, rfl⟩
  have hq : IsQuotientMap g := hg.isClosedMap.isQuotientMap hg hsurj
  have hfibre : ∀ y : Y, IsConnected (g ⁻¹' {y}) := by
    intro y
    obtain ⟨z, hz⟩ := hsurj y
    have hval : Subtype.val '' (g ⁻¹' {y}) = S ∩ f ⁻¹' {(y : X)} := by
      ext a
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b.2, congrArg Subtype.val hb⟩
      · rintro ⟨ha, hfa⟩
        exact ⟨⟨a, ha⟩, Subtype.ext hfa, rfl⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [← IsInducing.subtypeVal.isPreconnected_image, hval]
    exact hfib y y.2
  have huniv : IsConnected (g ⁻¹' univ) :=
    hq.isCoinducing.isConnected_preimage_of_isClosed hfibre isClosed_univ isConnected_univ
  rw [preimage_univ] at huniv
  exact isConnected_iff_connectedSpace.2 (connectedSpace_iff_univ.2 huniv)

end Singularity.Spectrum
