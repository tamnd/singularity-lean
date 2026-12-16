/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.StarSequenceFan
import Singularity.Frames.Toric.Termination

/-!
# Regular projective subdivisions of fans

This file proves Theorem 6.5.3(3) of Volume 10 (`regularSubdivisionExists`): every fan has a sequence of star subdivisions at primitive vectors in the relative interiors of cones that are not regular, ending in a regular fan, and along every such sequence each fan is a fan that subdivides `F`, is projective over `F`, and keeps the regular cones of `F`.

## The proof

The claims along every sequence are `IsStarSequence.fan`. For the existence of a sequence, the first steps make the fan simplicial, and then the proof for fans of simplicial cones (`IsStarSequence.exists_isRegularFan`) finishes.

Let `τ` be a cone of `F` that is not simplicial, of least dimension `d` among such cones. A cone that is not simplicial is not regular (`IsRegular.isSimplicial`). The sum of the generators of `τ = ⟨s⟩` is not `0`, since `τ` contains no line, and every positive combination of `s` lies in the relative interior of `τ` (`sum_mem_intrinsicInterior_cone`). So its primitive part `v` is a valid center (`exists_primitive_mem_intrinsicInterior`). This holds because a surjective linear map of finite dimensional spaces is open, and it sends the open orthant onto a neighbourhood of `v` in the span of `τ`.

Passing to `F^*(v)` removes `τ`. The new cones are `⟨τ', v⟩` for a face `τ'` of a cone `σ₀ ∋ v` of `F` with `v ∉ τ'`. Then `v` is not in the span of `τ'` (`notMem_span_of_isFace`), so `⟨τ', v⟩` has dimension larger than `τ'` (`coneDim_lt_sup`), and it is simplicial if `τ'` is (`isSimplicial_sup_hull_of_notMem_span`). So a new cone that is not simplicial has dimension larger than `d`. Give a simplicial cone the key `0` and any other cone `σ` the key `r + 1 - dim σ`. Every new cone has key smaller than that of `τ`, so the multiset of keys drops in the Dershowitz-Manna order (`fanKey_lt`), which is well founded.

## Main results

* `Toric.sum_mem_intrinsicInterior_cone`: a positive combination of `s` lies in the relative interior of `⟨s⟩`.
* `Toric.IsRegular.isSimplicial`: a regular cone is simplicial.
* `Toric.fanKey_lt`: a star subdivision at a cone of least dimension among those that are not simplicial lowers the measure.
* `IsStarSequence.exists_isRegularFan_of_isFan`: a fan has a star sequence ending in a regular fan.
* `regularSubdivisionExists`: Theorem 6.5.3(3).
* `toric_resolution`: the combinatorial part of Theorem 24.3.1 of Volume 10. Every fan `F` has a regular fan that subdivides `F`, is projective over `F` and contains every regular cone of `F`. The rest of Theorem 24.3.1, on the toric varieties of the two fans, is not formalized: Mathlib has no toric varieties.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- The dimension of a cone, the dimension of its linear span. -/
noncomputable def coneDim (σ : PointedCone ℝ (Fin r → ℝ)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (σ : Set (Fin r → ℝ)))

lemma coneDim_le (σ : PointedCone ℝ (Fin r → ℝ)) : coneDim σ ≤ r := by
  unfold coneDim
  calc _ ≤ Module.finrank ℝ (Fin r → ℝ) := Submodule.finrank_le _
    _ = r := Module.finrank_fin_fun ℝ

/-- A positive combination of a finite set `s` of integer vectors lies in the relative interior of the cone `⟨s⟩`. -/
lemma sum_mem_intrinsicInterior_cone (s : Finset (Fin r → ℤ)) {γ : (Fin r → ℤ) → ℝ}
    (hγ : ∀ w ∈ s, 0 < γ w) :
    (∑ w ∈ s, γ w • toReal w) ∈ intrinsicInterior ℝ (cone s : Set (Fin r → ℝ)) := by
  classical
  set V := Submodule.span ℝ (toReal '' (s : Set (Fin r → ℤ)))
  let L : (s → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c => ⟨∑ w : s, c w • toReal (w : Fin r → ℤ),
        Submodule.sum_mem _ fun w _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, w.2, rfl⟩)⟩
      map_add' := fun c d => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun a c => Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
  have hL : Function.Surjective L := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ Submodule.span ℝ (Set.range fun w : s => toReal (w : Fin r → ℤ)) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨w, hw, rfl⟩
        exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩) hz
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz'
    exact ⟨c, Subtype.ext hc⟩
  let O : Set (s → ℝ) := {c | ∀ w, 0 < c w}
  have hO : IsOpen O := by
    have : O = ⋂ w, {c : s → ℝ | 0 < c w} := by
      ext c
      simp [O]
    rw [this]
    exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (continuous_apply w)
  have hLO : IsOpen (L '' O) := LinearMap.isOpenMap_of_finiteDimensional L hL O hO
  have himg : ∀ c ∈ O, ((L c : V) : Fin r → ℝ) ∈ cone s := by
    intro c hc
    refine mem_cone.mpr ⟨fun w => if h : w ∈ s then c ⟨w, h⟩ else 0, fun w hw => ?_, ?_⟩
    · simp only [dif_pos hw]
      exact (hc _).le
    · show ∑ w : s, c w • toReal (w : Fin r → ℤ) = _
      rw [← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun w _ => by simp [w.2]
  have hx : ((L fun w => γ w : V) : Fin r → ℝ) = ∑ w ∈ s, γ w • toReal w :=
    Finset.sum_coe_sort s fun w => γ w • toReal w
  have hγO : (fun w : s => γ w) ∈ O := fun w => hγ w w.2
  have hxc : (∑ w ∈ s, γ w • toReal w) ∈ cone s := hx ▸ himg _ hγO
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hLO
  have hspan : affineSpan ℝ (cone s : Set (Fin r → ℝ)) ≤ V.toAffineSubspace :=
    affineSpan_le.mpr fun p hp => mem_span_of_mem_cone hp
  let A := affineSpan ℝ (cone s : Set (Fin r → ℝ))
  refine mem_intrinsicInterior.mpr ⟨⟨_, mem_affineSpan ℝ (SetLike.mem_coe.mpr hxc)⟩,
    interior_maximal (t := ((↑) : A → Fin r → ℝ) ⁻¹' W) ?_ (hW.preimage continuous_subtype_val) ?_,
    rfl⟩
  · intro z hz
    have hzV : (z : Fin r → ℝ) ∈ V := Submodule.mem_toAffineSubspace.mp (hspan z.2)
    have hmem : (⟨z, hzV⟩ : V) ∈ L '' O := by
      rw [← hWV]
      exact hz
    obtain ⟨c, hc, hcz⟩ := hmem
    have := himg c hc
    rw [hcz] at this
    exact this
  · have hmem : (L fun w => γ w) ∈ ((↑) : V → Fin r → ℝ) ⁻¹' W := by
      rw [hWV]
      exact ⟨_, hγO, rfl⟩
    show (∑ w ∈ s, γ w • toReal w) ∈ W
    rw [← hx]
    exact hmem

/-- A regular cone is simplicial. -/
lemma IsRegular.isSimplicial {σ : PointedCone ℝ (Fin r → ℝ)} (h : IsRegular σ) :
    IsSimplicial σ := by
  classical
  obtain ⟨b, t, rfl⟩ := h
  have hstd : ∀ z : Fin r → ℤ, toReal z ∈ Submodule.span ℝ (Set.range (toReal ∘ b)) := fun z => by
    rw [← b.sum_repr z, toReal_sum']
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (toReal ∘ b)) := by
    rintro x -
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    convert hstd fun j => if i = j then 1 else 0 using 1
    funext j
    simp only [toReal]
    split_ifs <;> simp
  have hli : LinearIndependent ℝ (toReal ∘ b) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by
      rw [Fintype.card_fin, Module.finrank_fin_fun])
  refine ⟨t.image b, ?_, by rw [cone, Finset.coe_image]⟩
  show LinearIndepOn ℝ toReal ((t.image b : Finset (Fin r → ℤ)) : Set (Fin r → ℤ))
  rw [Finset.coe_image]
  exact (hli.linearIndepOn _).image_of_comp b toReal

/-- A cone `⟨s⟩` that contains no line and is not simplicial has a primitive vector in its relative interior. -/
lemma exists_primitive_mem_intrinsicInterior {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : IsToricCone τ)
    (hns : ¬IsSimplicial τ) :
    ∃ v : Fin r → ℤ, IsPrimitive v ∧ toReal v ∈ intrinsicInterior ℝ (τ : Set (Fin r → ℝ)) := by
  classical
  obtain ⟨⟨s, rfl⟩, hpt⟩ := hτ
  set w := ∑ x ∈ s, x with hw_def
  have hw : toReal w = ∑ x ∈ s, toReal x := by
    funext i
    simp [hw_def, toReal, Finset.sum_apply]
  have hw0 : w ≠ 0 := by
    intro h0
    have hz : ∀ x ∈ s, toReal x = 0 := fun x hx => by
      refine hpt _ (subset_cone hx) ?_
      have h1 : toReal x + ∑ y ∈ s.erase x, toReal y = 0 := by
        rw [Finset.add_sum_erase s _ hx, ← hw, h0]
        funext i
        simp [toReal]
      rw [neg_eq_iff_add_eq_zero.mpr h1]
      exact Submodule.sum_mem _ fun y hy => subset_cone (Finset.mem_of_mem_erase hy)
    have : IsEmpty ((∅ : Finset (Fin r → ℤ)) : Type _) := ⟨fun x => Finset.notMem_empty _ x.2⟩
    refine hns ⟨∅, linearIndependent_empty_type, le_antisymm (fun u hu => ?_) fun u hu => ?_⟩
    · obtain ⟨c, -, rfl⟩ := mem_cone.mp hu
      rw [Finset.sum_eq_zero fun x hx => by rw [hz x hx, smul_zero]]
      exact Submodule.zero_mem _
    · obtain ⟨c, -, rfl⟩ := mem_cone.mp hu
      rw [Finset.sum_empty]
      exact Submodule.zero_mem _
  refine ⟨prim w, isPrimitive_prim hw0, ?_⟩
  have := sum_mem_intrinsicInterior_cone s (γ := fun _ => (entryGcd w : ℝ)⁻¹)
    fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr (entryGcd_pos hw0))
  rwa [toReal_prim_eq hw0, hw, Finset.smul_sum]

/-- A point of a cone `σ` outside a face `τ` is outside the span of `τ`. -/
lemma notMem_span_of_isFace {τ σ : PointedCone ℝ (Fin r → ℝ)} (h : IsFace τ σ) {x : Fin r → ℝ}
    (hx : x ∈ σ) (hxτ : x ∉ τ) : x ∉ Submodule.span ℝ (τ : Set (Fin r → ℝ)) := by
  obtain ⟨m, -, hτ⟩ := h
  intro hspan
  have hle : Submodule.span ℝ (τ : Set (Fin r → ℝ)) ≤ LinearMap.ker (dotL m) :=
    Submodule.span_le.mpr fun u hu => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, dotL_apply]
      exact ((hτ u).mp hu).2
  have hm := hle hspan
  rw [LinearMap.mem_ker, dotL_apply] at hm
  exact hxτ ((hτ x).mpr ⟨hx, hm⟩)

/-- Adding a vector outside the span of a cone raises its dimension. -/
lemma coneDim_lt_sup {τ : PointedCone ℝ (Fin r → ℝ)} {x : Fin r → ℝ}
    (hx : x ∉ Submodule.span ℝ (τ : Set (Fin r → ℝ))) :
    coneDim τ < coneDim (τ ⊔ PointedCone.hull ℝ {x}) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (Submodule.span_mono fun u hu => Submodule.mem_sup_left hu) fun h => hx ?_
  rw [h]
  exact Submodule.subset_span (Submodule.mem_sup_right (mem_hull_singleton_self x))

/-- Adding to a simplicial cone a vector outside its span gives a simplicial cone. -/
lemma isSimplicial_sup_hull_of_notMem_span {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : IsSimplicial τ)
    {v : Fin r → ℤ} (hv : toReal v ∉ Submodule.span ℝ (τ : Set (Fin r → ℝ))) :
    IsSimplicial (τ ⊔ PointedCone.hull ℝ {toReal v}) := by
  classical
  obtain ⟨t, ht, rfl⟩ := hτ
  have hvt : v ∉ (t : Set (Fin r → ℤ)) := fun h => hv (Submodule.subset_span (subset_cone h))
  refine ⟨insert v t, ?_, (cone_insert v t).symm⟩
  show LinearIndepOn ℝ toReal ((insert v t : Finset (Fin r → ℤ)) : Set (Fin r → ℤ))
  rw [Finset.coe_insert, linearIndepOn_insert hvt]
  refine ⟨ht, fun hspan => hv ?_⟩
  exact Submodule.span_le.mpr (by
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.subset_span (subset_cone hw)) hspan

open Classical in
/-- The key of a cone: `0` for a simplicial cone, and `r + 1 - dim σ` otherwise. -/
noncomputable def nsKey (σ : PointedCone ℝ (Fin r → ℝ)) : ℕ :=
  if IsSimplicial σ then 0 else r + 1 - coneDim σ

open Classical in
/-- The multiset of the keys of the cones of a finite set of cones. -/
noncomputable def fanKey (F : Set (PointedCone ℝ (Fin r → ℝ))) : Multiset ℕ :=
  if h : F.Finite then h.toFinset.val.map nsKey else 0

variable {F : Set (PointedCone ℝ (Fin r → ℝ))}

/-- A new cone `⟨τ', v⟩` of the star subdivision has smaller key than a cone `τ` that is not simplicial, of least dimension among such cones. -/
lemma nsKey_sup_lt (hF : IsFan F) {τ : PointedCone ℝ (Fin r → ℝ)} (hτns : ¬IsSimplicial τ)
    (hmin : ∀ σ ∈ F, ¬IsSimplicial σ → coneDim τ ≤ coneDim σ) {v : Fin r → ℤ}
    {τ' σ₀ : PointedCone ℝ (Fin r → ℝ)} (hτ' : τ' ∈ F) (hvτ' : toReal v ∉ τ') (hσ₀ : σ₀ ∈ F)
    (hτσ₀ : τ' ≤ σ₀) (hvσ₀ : toReal v ∈ σ₀) :
    nsKey (τ' ⊔ PointedCone.hull ℝ {toReal v}) < nsKey τ := by
  have hface : IsFace τ' σ₀ := by
    have := (hF.2.2.2 τ' hτ' σ₀ hσ₀).2
    rwa [inf_eq_left.mpr hτσ₀] at this
  have hsp := notMem_span_of_isFace hface hvσ₀ hvτ'
  have hτd := coneDim_le τ
  unfold nsKey
  rw [if_neg hτns]
  split_ifs with hρ
  · omega
  · have hτ'ns : ¬IsSimplicial τ' := fun h => hρ (isSimplicial_sup_hull_of_notMem_span h hsp)
    have h1 := hmin τ' hτ' hτ'ns
    have h2 := coneDim_lt_sup hsp
    have h3 := coneDim_le (τ' ⊔ PointedCone.hull ℝ {toReal v})
    omega

/-- A star subdivision at a vector of a cone `τ` that is not simplicial, of least dimension among such cones, lowers the multiset of keys in the Dershowitz-Manna order. -/
lemma fanKey_lt (hF : IsFan F) {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F)
    (hτns : ¬IsSimplicial τ) (hmin : ∀ σ ∈ F, ¬IsSimplicial σ → coneDim τ ≤ coneDim σ)
    {v : Fin r → ℤ} (hvτ : toReal v ∈ τ) (hF' : (starSubdivision F v).Finite) :
    Multiset.IsDershowitzMannaLT (fanKey (starSubdivision F v)) (fanKey F) := by
  classical
  have hFf := hF.1
  rw [fanKey, dif_pos hF', fanKey, dif_pos hFf]
  have hX : hF'.toFinset.val.filter (fun σ => toReal v ∉ σ) =
      hFf.toFinset.val.filter (fun σ => toReal v ∉ σ) := by
    rw [← Finset.filter_val, ← Finset.filter_val]
    congr 1
    ext σ
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hσ | ⟨τ, -, -, -, rfl⟩, hvσ⟩
      · exact ⟨hσ.1, hvσ⟩
      · exact absurd (Submodule.mem_sup_right (mem_hull_singleton_self _)) hvσ
    · rintro ⟨hσ, hvσ⟩
      exact ⟨Or.inl ⟨hσ, hvσ⟩, hvσ⟩
  have e1 : hF'.toFinset.val = hF'.toFinset.val.filter (fun σ => toReal v ∉ σ) +
      hF'.toFinset.val.filter (fun σ => toReal v ∈ σ) := by
    rw [add_comm]
    exact (Multiset.filter_add_not _ _).symm
  have e2 : hFf.toFinset.val = hFf.toFinset.val.filter (fun σ => toReal v ∉ σ) +
      hFf.toFinset.val.filter (fun σ => toReal v ∈ σ) := by
    rw [add_comm]
    exact (Multiset.filter_add_not _ _).symm
  have hτX : nsKey τ ∈ (hFf.toFinset.val.filter (fun σ => toReal v ∈ σ)).map nsKey :=
    Multiset.mem_map_of_mem nsKey
      (Multiset.mem_filter.mpr ⟨Finset.mem_val.mpr (hFf.mem_toFinset.mpr hτ), hvτ⟩)
  refine ⟨(hFf.toFinset.val.filter (fun σ => toReal v ∉ σ)).map nsKey,
    (hF'.toFinset.val.filter (fun σ => toReal v ∈ σ)).map nsKey,
    (hFf.toFinset.val.filter (fun σ => toReal v ∈ σ)).map nsKey, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, Multiset.empty_eq_zero] at hτX
    exact Multiset.notMem_zero _ hτX
  · conv_lhs => rw [e1]
    rw [Multiset.map_add, hX]
  · conv_lhs => rw [e2]
    rw [Multiset.map_add]
  · intro y hy
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨hρF', hvρ⟩ := Multiset.mem_filter.mp hρ
    rw [Finset.mem_val, Set.Finite.mem_toFinset] at hρF'
    rcases hρF' with ⟨-, hvρ'⟩ | ⟨τ', hτ', hvτ', ⟨σ₀, hσ₀, hτσ₀, hvσ₀⟩, rfl⟩
    · exact absurd hvρ hvρ'
    · exact ⟨nsKey τ, hτX, nsKey_sup_lt hF hτns hmin hτ' hvτ' hσ₀ hτσ₀ hvσ₀⟩

end Toric

open Toric

/-- The existence part of Theorem 6.5.3(3): a fan `F` has a sequence of star subdivisions at primitive vectors in the relative interiors of cones that are not regular, ending in a regular fan. -/
theorem IsStarSequence.exists_isRegularFan_of_isFan {r : ℕ} {F : Set (PointedCone ℝ (Fin r → ℝ))}
    (hF : IsFan F) : ∃ n Fs v, IsStarSequence F n Fs v ∧ IsRegularFan (Fs n) := by
  classical
  have wf : WellFounded fun F' F : Set (PointedCone ℝ (Fin r → ℝ)) =>
      Multiset.IsDershowitzMannaLT (fanKey F') (fanKey F) :=
    InvImage.wf fanKey Multiset.wellFounded_isDershowitzMannaLT
  refine wf.induction (C := fun F => IsFan F →
    ∃ n Fs v, IsStarSequence F n Fs v ∧ IsRegularFan (Fs n)) F (fun F ih hF => ?_) hF
  by_cases hs : ∀ σ ∈ F, IsSimplicial σ
  · exact IsStarSequence.exists_isRegularFan ⟨hF, hs⟩
  have hex : ∃ d, ∃ σ ∈ F, ¬IsSimplicial σ ∧ coneDim σ = d := by
    obtain ⟨σ, hσ, hns⟩ : ∃ σ ∈ F, ¬IsSimplicial σ := by
      by_contra h
      exact hs fun σ hσ => by_contra fun h' => h ⟨σ, hσ, h'⟩
    exact ⟨_, σ, hσ, hns, rfl⟩
  obtain ⟨τ, hτ, hτns, hτd⟩ := Nat.find_spec hex
  have hmin : ∀ σ ∈ F, ¬IsSimplicial σ → coneDim τ ≤ coneDim σ := fun σ hσ hns => by
    rw [hτd]
    exact Nat.find_min' hex ⟨σ, hσ, hns, rfl⟩
  obtain ⟨v, hv, hvi⟩ := exists_primitive_mem_intrinsicInterior (hF.2.1 τ hτ) hτns
  have hvτ : toReal v ∈ τ := intrinsicInterior_subset hvi
  have hvF : toReal v ∈ support F := Set.mem_iUnion₂.mpr ⟨τ, hτ, hvτ⟩
  obtain ⟨hF', -⟩ := starSubdivisionIsFan r F v hF hv hvF
  obtain ⟨n, Fs, vs, ⟨h0, hstep⟩, hreg'⟩ := ih _ (fanKey_lt hF hτ hτns hmin hvτ hF'.1) hF'
  let Fs' : ℕ → Set (PointedCone ℝ (Fin r → ℝ)) := fun i => match i with
    | 0 => F
    | i + 1 => Fs i
  let vs' : ℕ → Fin r → ℤ := fun i => match i with
    | 0 => v
    | i + 1 => vs i
  refine ⟨n + 1, Fs', vs', ⟨rfl, fun i hi => ?_⟩, hreg'⟩
  cases i with
  | zero => exact ⟨hv, ⟨τ, hτ, fun h => hτns h.isSimplicial, hvi⟩, h0⟩
  | succ i => exact hstep i (by omega)

/-- Theorem 6.5.3(3) of Volume 10: a fan `F` has a sequence of star subdivisions at primitive vectors in the relative interiors of cones that are not regular, ending in a regular fan. Along every such sequence each fan is a fan that subdivides `F` and is projective over `F`, and every regular cone of `F` is a cone of it. -/
theorem regularSubdivisionExists : RegularSubdivisionExists := fun _ _ hF =>
  ⟨IsStarSequence.exists_isRegularFan_of_isFan hF, fun _ _ _ h => IsStarSequence.fan hF h⟩

/-- **Toric resolution, the combinatorial part** (Theorem 24.3.1 of Volume 10). Every fan `F` has a fan `F'` that subdivides `F`, is projective over `F`, consists of regular cones and contains every regular cone of `F`. The fan `F'` is the last fan of a star sequence of `F` that ends in a regular fan (`regularSubdivisionExists`). The statement on the toric varieties of `F` and `F'` is not formalized here. -/
theorem toric_resolution {r : ℕ} {F : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsFan F) :
    ∃ F' : Set (PointedCone ℝ (Fin r → ℝ)), IsFan F' ∧ IsRegularFan F' ∧ Subdivides F' F ∧
      IsProjectiveOver F' F ∧ ∀ σ ∈ F, Toric.IsRegular σ → σ ∈ F' := by
  obtain ⟨n, Fs, v, hs, hreg⟩ := IsStarSequence.exists_isRegularFan_of_isFan hF
  obtain ⟨h1, h2, h3, h4⟩ := IsStarSequence.fan hF hs n le_rfl
  exact ⟨Fs n, h1, hreg, h2, h3, h4⟩

end Singularity
