/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.WeakTopology

/-!
# Basic open sets of the link

This file formalizes Definition 7.4.4 of Volume 10 and proves Corollary 7.4.5. A basic open set of the normalized link `L(X, π)` is a set `{w : |J_i|_w ∈ (a_i, b_i), i = 1, ..., s}` for finitely many ideal sheaves `J_i` with `V(J_i) ⊆ V(π)` and open intervals `(a_i, b_i)`. We index the ideal sheaves by a finite set rather than a list. This gives the same sets, since two conditions on the same ideal sheaf combine into one: the intersection of two open intervals is an open interval. The book also allows unbounded intervals; since the values lie in `[0, 1]`, bounded intervals give the same sets.

By Corollary 7.4.3(2) the basic open sets form a basis of the topology of the link when `X` is quasi-compact and locally Noetherian. Corollary 7.4.5 follows as in the book: a point `w` of an open set `N` lies in a basic open set `{|J|_w ∈ (a_J, b_J)}` inside `N`, and shrinking the intervals around the values at `w` gives a compact set `{|J|_w ∈ [a'_J, b'_J]}` inside `N` whose interior contains `w`; finitely many of these interiors cover the compact link.

## Main results

* `Singularity.LinkPoint.IsBasicOpen`: Definition 7.4.4.
* `Singularity.LinkPoint.isTopologicalBasis_isBasicOpen`: the basic open sets form a basis of the topology.
* `Singularity.LinkPoint.IsBasicClosed`: the sets `{w : |J_i|_w ∈ [a_i, b_i], i = 1, ..., s}` of Corollary 7.4.5.
* `Singularity.LinkPoint.exists_finite_cover`: Corollary 7.4.5.
-/

open AlgebraicGeometry Topology TopologicalSpace Set

universe u

namespace Singularity

namespace LinkPoint

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- The set of points `w` of the normalized link with `|J|_w ∈ I J` for every `J ∈ s`, where `s`
is a finite set of ideal sheaves `J` with `V(J) ⊆ V(π)`. -/
def normSet (s : Finset {J : X.IdealSheafData // J.support ≤ π.support})
    (I : {J : X.IdealSheafData // J.support ≤ π.support} → Set ℝ) :
    Set (LinkPoint X π) :=
  {w | ∀ J ∈ s, w.idealNorm J.1 ∈ I J}

/-- `normSet s I` is the intersection of the preimages of the sets `I J` under `w ↦ |J|_w`. -/
theorem normSet_eq_biInter (s : Finset {J : X.IdealSheafData // J.support ≤ π.support})
    (I : _ → Set ℝ) :
    normSet s I = ⋂ J ∈ s, (fun w : LinkPoint X π => w.idealNorm J.1) ⁻¹' I J := by
  ext w
  simp [normSet]

/-- `normSet s I` is open if every `I J` is. -/
theorem isOpen_normSet {s : Finset {J : X.IdealSheafData // J.support ≤ π.support}}
    {I : _ → Set ℝ} (hI : ∀ J ∈ s, IsOpen (I J)) : IsOpen (normSet s I) := by
  rw [normSet_eq_biInter]
  exact isOpen_biInter_finset fun J hJ => (hI J hJ).preimage (continuous_idealNorm J.1)

/-- Definition 7.4.4: a basic open set of the normalized link `L(X, π)` is a set
`{w : |J|_w ∈ (a_J, b_J) for J ∈ s}` for a finite set `s` of ideal sheaves `J` with
`V(J) ⊆ V(π)`. -/
def IsBasicOpen (B : Set (LinkPoint X π)) : Prop :=
  ∃ (s : Finset {J : X.IdealSheafData // J.support ≤ π.support}) (a b : _ → ℝ),
    B = normSet s fun J => Ioo (a J) (b J)

/-- A basic open set is open. -/
theorem IsBasicOpen.isOpen {B : Set (LinkPoint X π)} (hB : IsBasicOpen B) : IsOpen B := by
  obtain ⟨s, a, b, rfl⟩ := hB
  exact isOpen_normSet fun _ _ => isOpen_Ioo

/-- Definition 7.4.4 and the remark after it: on a quasi-compact locally Noetherian scheme `X`,
the basic open sets form a basis of the topology of the normalized link `L(X, π)`. -/
theorem isTopologicalBasis_isBasicOpen [CompactSpace X] [IsLocallyNoetherian X] :
    IsTopologicalBasis {B : Set (LinkPoint X π) | IsBasicOpen B} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun B hB => hB.isOpen) fun w N hw hN => ?_
  obtain ⟨V, hV, rfl⟩ := isInducing_idealNorm_support_le.isOpen_iff.mp hN
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hV _ hw
  have key (J : {J : X.IdealSheafData // J.support ≤ π.support}) :
      ∃ l r : ℝ, J ∈ I → w.idealNorm J.1 ∈ Ioo l r ∧ Ioo l r ⊆ u J := by
    by_cases hJ : J ∈ I
    · obtain ⟨l, r, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((hu J hJ).1.mem_nhds (hu J hJ).2)
      exact ⟨l, r, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hJ⟩
  choose a b hab using key
  exact ⟨_, ⟨I, a, b, rfl⟩, fun J hJ => (hab J hJ).1,
    fun v hv => hsub fun J hJ => (hab J hJ).2 (hv J hJ)⟩

/-- `normSet s I` is closed if every `I J` is. -/
theorem isClosed_normSet {s : Finset {J : X.IdealSheafData // J.support ≤ π.support}}
    {I : _ → Set ℝ} (hI : ∀ J ∈ s, IsClosed (I J)) : IsClosed (normSet s I) := by
  rw [normSet_eq_biInter]
  exact isClosed_biInter fun J hJ => (hI J hJ).preimage (continuous_idealNorm J.1)

/-- `normSet s I` is monotone in `I`. -/
theorem normSet_mono {s : Finset {J : X.IdealSheafData // J.support ≤ π.support}}
    {I I' : _ → Set ℝ} (h : ∀ J ∈ s, I J ⊆ I' J) : normSet (π := π) s I ⊆ normSet s I' :=
  fun _ hw J hJ => h J hJ (hw J hJ)

/-- The sets of Corollary 7.4.5: `{w : |J|_w ∈ [a_J, b_J] for J ∈ s}` for a finite set `s` of
ideal sheaves `J` with `V(J) ⊆ V(π)` and real numbers `a_J < b_J`. -/
def IsBasicClosed (C : Set (LinkPoint X π)) : Prop :=
  ∃ (s : Finset {J : X.IdealSheafData // J.support ≤ π.support}) (a b : _ → ℝ),
    (∀ J ∈ s, a J < b J) ∧ C = normSet s fun J => Icc (a J) (b J)

/-- Corollary 7.4.5: on a quasi-compact locally Noetherian scheme `X`, every open cover `N` of
the normalized link has a finite refinement by compact sets of the form
`{w : |J|_w ∈ [a_J, b_J] for J ∈ s}`, each contained in some `N i`, whose interiors cover the
link. -/
theorem exists_finite_cover [CompactSpace X] [IsLocallyNoetherian X] {ι : Type*}
    {N : ι → Set (LinkPoint X π)} (hN : ∀ i, IsOpen (N i)) (hcov : ⋃ i, N i = univ) :
    ∃ 𝒞 : Set (Set (LinkPoint X π)), 𝒞.Finite ∧
      (∀ C ∈ 𝒞, IsBasicClosed C ∧ IsCompact C ∧ ∃ i, C ⊆ N i) ∧ ⋃ C ∈ 𝒞, interior C = univ := by
  have key (w : LinkPoint X π) : ∃ C : Set (LinkPoint X π),
      (IsBasicClosed C ∧ IsCompact C ∧ ∃ i, C ⊆ N i) ∧ w ∈ interior C := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ w)
    obtain ⟨_, ⟨s, a, b, rfl⟩, hw, hB⟩ :=
      (isTopologicalBasis_isBasicOpen (X := X) (π := π)).exists_subset_of_mem_open hi (hN i)
    have hlt (J) (hJ : J ∈ s) := hw J hJ
    simp only [mem_Ioo] at hlt
    set a' := fun J : {J : X.IdealSheafData // J.support ≤ π.support} =>
      (a J + w.idealNorm J.1) / 2
    set b' := fun J : {J : X.IdealSheafData // J.support ≤ π.support} =>
      (w.idealNorm J.1 + b J) / 2
    have ha (J) (hJ : J ∈ s) : a J < a' J ∧ a' J < w.idealNorm J.1 := by
      constructor <;> simp only [a'] <;> linarith [(hlt J hJ).1]
    have hb (J) (hJ : J ∈ s) : w.idealNorm J.1 < b' J ∧ b' J < b J := by
      constructor <;> simp only [b'] <;> linarith [(hlt J hJ).2]
    refine ⟨_, ⟨⟨s, a', b', fun J hJ => (ha J hJ).2.trans (hb J hJ).1, rfl⟩,
      (isClosed_normSet fun _ _ => isClosed_Icc).isCompact, i,
      (normSet_mono fun J hJ => Icc_subset_Ioo (ha J hJ).1 (hb J hJ).2).trans hB⟩, ?_⟩
    exact interior_maximal (normSet_mono fun _ _ => Ioo_subset_Icc_self)
      (isOpen_normSet fun _ _ => isOpen_Ioo) fun J hJ => ⟨(ha J hJ).2, (hb J hJ).1⟩
  choose C hC hwC using key
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun w => interior (C w))
    (fun _ => isOpen_interior) fun w _ => mem_iUnion.mpr ⟨w, hwC w⟩
  refine ⟨C '' t, t.finite_toSet.image C, ?_, ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact hC w
  · rw [biUnion_image]
    exact eq_univ_of_univ_subset ht

end LinkPoint

end Singularity
