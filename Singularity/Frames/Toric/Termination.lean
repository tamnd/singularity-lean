/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Multiset.DershowitzManna
import Singularity.Frames.Toric.Multiplicity
import Singularity.Frames.Toric.StarSequence

/-!
# Star subdivisions of a simplicial fan end in a regular fan

This file proves the existence part of Theorem 6.5.3(3) of Volume 10 for simplicial fans (`IsStarSequence.exists_isRegularFan`): every fan of simplicial cones has a sequence of star subdivisions at primitive vectors in the relative interiors of cones that are not regular, ending in a regular fan.

## The proof

The multiplicity `mult σ` of a simplicial cone `σ` with primitive generators `s` is the number of lattice points of the half-open parallelepiped of `s`, so `σ` is regular exactly when `mult σ = 1` (`isRegular_cone_iff`). The measure of a fan is the multiset of the multiplicities of its cones (`fanMult`), ordered by the Dershowitz-Manna order, which is well founded.

If `F` is not regular, pick a cone `σ ∈ F` that is not regular and a lattice point `y ≠ 0` of its parallelepiped. Its primitive part `v` is again such a lattice point, `v = ∑_{w ∈ K} γ_w w` with `0 < γ_w < 1` on a nonempty set `K` of generators of `σ` (`exists_star_vector`). Then `v` lies in the relative interior of the face `cone K` (`sum_mem_intrinsicInterior`), which is not regular.

Passing to `F^*(v)` keeps the cones that do not contain `v` and replaces those that contain `v` by the cones `⟨τ', v⟩`. Each new cone `⟨τ', v⟩`, with `τ' = cone t` a face of `σ₀ ∈ F` and `v ∈ σ₀`, has strictly smaller multiplicity than the old cone `cone (t ∪ K)` of `F` that contains `v` (`latticePoints_ncard_lt`). The map `y ↦ y - ∑ ⌊y_w⌋ w`, reducing coordinates in `t ∪ K` modulo `1`, sends the lattice points of the parallelepiped of `t ∪ {v}` injectively into those of `t ∪ K`, and misses `v`. So the measure drops (`fanMult_lt`), and induction finishes the proof.

## Main results

* `Toric.latticePoints_ncard_lt`: the new cones have smaller multiplicity.
* `Toric.fanMult_lt`: one star subdivision lowers the measure of a simplicial fan.
* `IsStarSequence.exists_isRegularFan`: a simplicial fan has a star sequence ending in a regular fan.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- The multiplicity of a simplicial cone: the number of lattice points of the half-open parallelepiped of its primitive generators. -/
noncomputable def mult (σ : PointedCone ℝ (Fin r → ℝ)) : ℕ := (latticePoints (gens σ)).ncard

open Classical in
/-- The multiset of the multiplicities of the cones of a finite set of cones. -/
noncomputable def fanMult (F : Set (PointedCone ℝ (Fin r → ℝ))) : Multiset ℕ :=
  if h : F.Finite then h.toFinset.val.map mult else 0

/-- A positive combination of linearly independent integer vectors lies in the relative interior of their cone. -/
lemma sum_mem_intrinsicInterior {K : Finset (Fin r → ℤ)}
    (hK : LinearIndepOn ℝ toReal (K : Set (Fin r → ℤ))) {γ : (Fin r → ℤ) → ℝ}
    (hγ : ∀ w ∈ K, 0 < γ w) :
    (∑ w ∈ K, γ w • toReal w) ∈ intrinsicInterior ℝ (cone K : Set (Fin r → ℝ)) := by
  have hx : (∑ w ∈ K, γ w • toReal w) ∈ cone K := mem_cone.mpr ⟨γ, fun w hw => (hγ w hw).le, rfl⟩
  have hspan : affineSpan ℝ (cone K : Set (Fin r → ℝ)) ≤
      (Submodule.span ℝ (toReal '' (K : Set (Fin r → ℤ)))).toAffineSubspace :=
    affineSpan_le.mpr fun p hp => mem_span_of_mem_cone hp
  let A := affineSpan ℝ (cone K : Set (Fin r → ℝ))
  let U : Set A := ⋂ w ∈ K, {z | 0 < crd K w (z : Fin r → ℝ)}
  have hU : IsOpen U := isOpen_biInter_finset fun w _ =>
    isOpen_lt continuous_const
      ((LinearMap.continuous_of_finiteDimensional (dotL (ratToReal (coord K w)))).comp
        continuous_subtype_val)
  have hUc : U ⊆ ((↑) : A → Fin r → ℝ) ⁻¹' (cone K : Set (Fin r → ℝ)) := by
    intro z hz
    have hz' : ∀ w ∈ K, 0 < crd K w (z : Fin r → ℝ) := by
      simpa only [U, Set.mem_iInter₂, Set.mem_ofPred_eq] using hz
    have hzs : (z : Fin r → ℝ) ∈ Submodule.span ℝ (toReal '' (K : Set (Fin r → ℤ))) :=
      Submodule.mem_toAffineSubspace.mp (hspan z.2)
    rw [Set.mem_preimage, SetLike.mem_coe, eq_sum_crd hK hzs]
    exact mem_cone.mpr ⟨_, fun w hw => (hz' w hw).le, rfl⟩
  refine mem_intrinsicInterior.mpr
    ⟨⟨_, mem_affineSpan ℝ (SetLike.mem_coe.mpr hx)⟩, interior_maximal hUc hU ?_, rfl⟩
  simp only [U, Set.mem_iInter₂, Set.mem_ofPred_eq]
  intro w hw
  rw [crd_sum hK w subset_rfl, if_pos hw]
  exact hγ w hw

/-- The new cone `⟨t, v⟩` has fewer lattice points in its parallelepiped than the old cone `⟨t, K⟩`, when `v = ∑_{w ∈ K} γ_w w` with `0 < γ_w < 1` and `v ∉ cone t`. -/
lemma latticePoints_ncard_lt {t K : Finset (Fin r → ℤ)}
    (hu : LinearIndepOn ℝ toReal ((t ∪ K : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)))
    {v : Fin r → ℤ} {γ : (Fin r → ℤ) → ℝ} (hγ : ∀ w ∈ K, 0 < γ w ∧ γ w < 1)
    (hvK : toReal v = ∑ w ∈ K, γ w • toReal w) (hvt : toReal v ∉ cone t) :
    (latticePoints (insert v t)).ncard < (latticePoints (t ∪ K)).ncard := by
  classical
  set u := t ∪ K with hu_def
  have htu : t ⊆ u := Finset.subset_union_left
  have hKu : K ⊆ u := Finset.subset_union_right
  have hvt' : v ∉ t := fun h => hvt (subset_cone h)
  have hvKc : toReal v ∈ cone K := by
    rw [hvK]
    exact mem_cone.mpr ⟨γ, fun w hw => (hγ w hw).1.le, rfl⟩
  obtain ⟨w₀, hw₀K, hw₀t⟩ : ∃ w₀ ∈ K, w₀ ∉ t := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hvt (cone_mono (fun w hw => h w hw) hvKc)
  have hcv : ∀ w, crd u w (toReal v) = if w ∈ K then γ w else 0 := fun w => by
    rw [hvK, crd_sum hu w hKu]
  have hcy : ∀ (y : Fin r → ℤ) (a : (Fin r → ℤ) → ℝ),
      toReal y = ∑ w ∈ insert v t, a w • toReal w → ∀ w,
        crd u w (toReal y) = a v * (if w ∈ K then γ w else 0) + if w ∈ t then a w else 0 := by
    intro y a hy w
    rw [hy, Finset.sum_insert hvt', crd_add, crd_smul, hcv, crd_sum hu w htu]
  have hspan : ∀ y ∈ latticePoints (insert v t),
      toReal y ∈ Submodule.span ℝ (toReal '' (u : Set (Fin r → ℤ))) := by
    rintro y ⟨a, ha, hy⟩
    apply mem_span_of_mem_cone
    have hle : cone (insert v t) ≤ cone u := by
      rw [cone_insert]
      exact sup_le (cone_mono htu) (hull_singleton_le (cone_mono hKu hvKc))
    exact hle (mem_cone.mpr ⟨a, fun w hw => (ha w hw).1, hy⟩)
  let f : (Fin r → ℤ) → Fin r → ℤ := fun y => y - ∑ w ∈ u, ⌊crd u w (toReal y)⌋ • w
  have hf : ∀ y, toReal y ∈ Submodule.span ℝ (toReal '' (u : Set (Fin r → ℤ))) →
      toReal (f y) = ∑ w ∈ u, Int.fract (crd u w (toReal y)) • toReal w := by
    intro y hy
    simp only [f]
    rw [toReal_sub, toReal_sum u (fun w => ⌊crd u w (toReal y)⌋), sub_eq_iff_eq_add,
      ← Finset.sum_add_distrib]
    refine (eq_sum_crd hu hy).trans (Finset.sum_congr rfl fun w _ => ?_)
    rw [← add_smul, Int.fract_add_floor]
  have hcf : ∀ y, toReal y ∈ Submodule.span ℝ (toReal '' (u : Set (Fin r → ℤ))) → ∀ w ∈ u,
      crd u w (toReal (f y)) = Int.fract (crd u w (toReal y)) := fun y hy w hw => by
    rw [hf y hy]
    exact coeff_eq_crd hu hw (fun w' => Int.fract (crd u w' (toReal y)))
  have hmaps : ∀ y ∈ latticePoints (insert v t), f y ∈ latticePoints u := fun y hy =>
    ⟨fun w => Int.fract (crd u w (toReal y)), fun _ _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      hf y (hspan y hy)⟩
  have hfr0 : ∀ (y : Fin r → ℤ) (a : (Fin r → ℤ) → ℝ), (∀ w ∈ insert v t, 0 ≤ a w ∧ a w < 1) →
      toReal y = ∑ w ∈ insert v t, a w • toReal w →
        Int.fract (crd u w₀ (toReal y)) = a v * γ w₀ := by
    intro y a ha hy
    rw [hcy y a hy, if_pos hw₀K, if_neg hw₀t, add_zero]
    obtain ⟨ha1, ha2⟩ := ha v (Finset.mem_insert_self v t)
    obtain ⟨hg1, hg2⟩ := hγ w₀ hw₀K
    exact Int.fract_eq_self.mpr ⟨mul_nonneg ha1 hg1.le, by nlinarith⟩
  have hinj : Set.InjOn f (latticePoints (insert v t)) := by
    rintro y ⟨a, ha, hya⟩ y' ⟨a', ha', hya'⟩ hyy
    have hy := hspan y ⟨a, ha, hya⟩
    have hy' := hspan y' ⟨a', ha', hya'⟩
    have hfr : ∀ w ∈ u, Int.fract (crd u w (toReal y)) = Int.fract (crd u w (toReal y')) :=
      fun w hw => by rw [← hcf y hy w hw, ← hcf y' hy' w hw, hyy]
    have hav : a v = a' v := by
      have h := hfr w₀ (hKu hw₀K)
      rw [hfr0 y a ha hya, hfr0 y' a' ha' hya'] at h
      exact mul_right_cancel₀ (hγ w₀ hw₀K).1.ne' h
    apply toReal_injective
    rw [eq_sum_crd hu hy, eq_sum_crd hu hy']
    refine Finset.sum_congr rfl fun w hw => ?_
    congr 1
    rw [hcy y a hya, hcy y' a' hya', hav]
    by_cases hwt : w ∈ t
    · have h := hfr w hw
      rw [hcy y a hya, hcy y' a' hya', hav] at h
      simp only [if_pos hwt] at h ⊢
      obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp h
      have h1 := ha w (Finset.mem_insert_of_mem hwt)
      have h2 := ha' w (Finset.mem_insert_of_mem hwt)
      have hz1 : (z : ℝ) < 1 := by linarith
      have hz2 : (-1 : ℝ) < z := by linarith
      have hz0 : z = 0 := by
        have hz1' : z < 1 := by exact_mod_cast hz1
        have hz2' : -1 < z := by exact_mod_cast hz2
        omega
      rw [hz0, Int.cast_zero] at hz
      linarith
    · simp only [if_neg hwt]
  have hvu : toReal v ∈ Submodule.span ℝ (toReal '' (u : Set (Fin r → ℤ))) :=
    mem_span_of_mem_cone (cone_mono hKu hvKc)
  have hv_mem : v ∈ latticePoints u := by
    refine ⟨fun w => crd u w (toReal v), fun w _ => ?_, eq_sum_crd hu hvu⟩
    show 0 ≤ crd u w (toReal v) ∧ crd u w (toReal v) < 1
    rw [hcv w]
    split_ifs with h
    · exact ⟨(hγ w h).1.le, (hγ w h).2⟩
    · exact ⟨le_rfl, one_pos⟩
  have hv_not : v ∉ f '' latticePoints (insert v t) := by
    rintro ⟨y, ⟨a, ha, hya⟩, hfy⟩
    have h := hcf y (hspan y ⟨a, ha, hya⟩) w₀ (hKu hw₀K)
    rw [hfy, hcv, if_pos hw₀K, hfr0 y a ha hya] at h
    have := (ha v (Finset.mem_insert_self v t)).2
    have := (hγ w₀ hw₀K).1
    nlinarith
  have hsubset : f '' latticePoints (insert v t) ⊆ latticePoints u := Set.image_subset_iff.mpr hmaps
  have hsub : f '' latticePoints (insert v t) ⊂ latticePoints u :=
    (Set.ssubset_iff_of_subset hsubset).mpr ⟨v, hv_mem, hv_not⟩
  rw [← hinj.ncard_image]
  exact Set.ncard_lt_ncard hsub (latticePoints_finite u)

variable {F : Set (PointedCone ℝ (Fin r → ℝ))}

/-- A fan of simplicial cones that is not regular has a primitive vector `v = ∑_{w ∈ K} γ_w w` with `0 < γ_w < 1`, where `K` spans a cone of the fan. -/
lemma exists_star_vector (hF : IsSimplicialFan F) (hreg : ¬IsRegularFan F) :
    ∃ (v : Fin r → ℤ) (K : Finset (Fin r → ℤ)) (γ : (Fin r → ℤ) → ℝ), IsPrimitive v ∧
      cone K ∈ F ∧ IsPrimGens K (cone K) ∧ (∀ w ∈ K, 0 < γ w ∧ γ w < 1) ∧
        toReal v = ∑ w ∈ K, γ w • toReal w := by
  classical
  obtain ⟨σ, hσ, hσr⟩ : ∃ σ ∈ F, ¬IsRegular σ := by
    by_contra h
    exact hreg fun σ hσ => by_contra fun h' => h ⟨σ, hσ, h'⟩
  have hS := isPrimGens_gens (hF.2 σ hσ)
  set S := gens σ
  have hσS : σ = cone S := hS.2.2
  have hS' : IsPrimGens S (cone S) := hσS ▸ hS
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ latticePoints S, y ≠ 0 := by
    by_contra h
    refine hσr (hσS ▸ (isRegular_cone_iff hS').mpr
      (Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem_latticePoints S, fun y hy => ?_⟩))
    by_contra h0
    exact h ⟨y, hy, h0⟩
  obtain ⟨a, ha, hya⟩ := hy
  have hg : (1 : ℝ) ≤ entryGcd y := Nat.one_le_cast.mpr (entryGcd_pos hy0)
  let β : (Fin r → ℤ) → ℝ := fun w => a w / entryGcd y
  have hβ : ∀ w ∈ S, 0 ≤ β w ∧ β w < 1 := fun w hw =>
    ⟨div_nonneg (ha w hw).1 (by linarith), (div_le_self (ha w hw).1 hg).trans_lt (ha w hw).2⟩
  have hv : toReal (prim y) = ∑ w ∈ S, β w • toReal w := by
    rw [toReal_prim_eq hy0, hya, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_smul, inv_mul_eq_div]
  have hKS : S.filter (fun w => 0 < β w) ⊆ S := Finset.filter_subset _ _
  refine ⟨prim y, S.filter (fun w => 0 < β w), β, isPrimitive_prim hy0, ?_,
    ⟨fun w hw => hS.1 w (hKS hw), hS.2.1.mono (Finset.coe_subset.mpr hKS), rfl⟩,
    fun w hw => ⟨(Finset.mem_filter.mp hw).2, (hβ w (hKS hw)).2⟩, ?_⟩
  · exact hF.1.2.2.1 σ hσ _ (hσS ▸ isFace_cone_of_subset hS.2.1 hKS)
  · rw [hv, Finset.sum_filter_of_ne]
    intro w hw hne
    rcases (hβ w hw).1.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_smul] at hne
      exact absurd rfl hne

/-- The cone spanned by `K` is not regular when its parallelepiped has the lattice point `v ≠ 0`. -/
lemma not_isRegular_of_sum {K : Finset (Fin r → ℤ)} (hKg : IsPrimGens K (cone K)) {v : Fin r → ℤ}
    (hv : IsPrimitive v) {γ : (Fin r → ℤ) → ℝ} (hγ : ∀ w ∈ K, 0 < γ w ∧ γ w < 1)
    (hvK : toReal v = ∑ w ∈ K, γ w • toReal w) : ¬IsRegular (cone K) := by
  intro hr
  have hmem : v ∈ latticePoints K := ⟨γ, fun w hw => ⟨(hγ w hw).1.le, (hγ w hw).2⟩, hvK⟩
  rw [(isRegular_cone_iff hKg).mp hr, Set.mem_singleton_iff] at hmem
  exact toReal_ne_zero hv (by rw [hmem]; funext i; simp [toReal])

/-- A new cone `⟨τ', v⟩` of the star subdivision has smaller multiplicity than a cone of `F` that contains `v`. -/
lemma exists_mult_lt (hF : IsSimplicialFan F) {v : Fin r → ℤ} (hv : IsPrimitive v)
    {K : Finset (Fin r → ℤ)} (hK : cone K ∈ F) (hKg : IsPrimGens K (cone K))
    {γ : (Fin r → ℤ) → ℝ} (hγ : ∀ w ∈ K, 0 < γ w ∧ γ w < 1)
    (hvK : toReal v = ∑ w ∈ K, γ w • toReal w) {τ' σ₀ : PointedCone ℝ (Fin r → ℝ)}
    (hτ' : τ' ∈ F) (hvτ' : toReal v ∉ τ') (hσ₀ : σ₀ ∈ F) (hτσ₀ : τ' ≤ σ₀)
    (hvσ₀ : toReal v ∈ σ₀) :
    ∃ ζ ∈ F, toReal v ∈ ζ ∧ mult (τ' ⊔ PointedCone.hull ℝ {toReal v}) < mult ζ := by
  classical
  have hvi : toReal v ∈ intrinsicInterior ℝ (cone K : Set (Fin r → ℝ)) :=
    hvK ▸ sum_mem_intrinsicInterior hKg.2.1 fun w hw => (hγ w hw).1
  have hvKc : toReal v ∈ cone K := intrinsicInterior_subset hvi
  obtain ⟨s₀, hs₀p, hs₀i, rfl⟩ := (hF.2 σ₀ hσ₀).exists_isPrimGens
  have hKs₀ : K ⊆ s₀ := by
    have h1 := hF.1.2.2.2 (cone K) hK (cone s₀) hσ₀
    have heq : cone K ⊓ cone s₀ = cone K :=
      h1.1.eq_of_mem_intrinsicInterior hvi (Submodule.mem_inf.mpr ⟨hvKc, hvσ₀⟩)
    have h2 := h1.2
    rw [heq] at h2
    obtain ⟨K'', hK'', hKK''⟩ := h2.exists_subset
    have hK''g : IsPrimGens K'' (cone K) :=
      ⟨fun w hw => hs₀p w (hK'' hw), hs₀i.mono (Finset.coe_subset.mpr hK''), hKK''⟩
    rw [hKg.eq hK''g]
    exact hK''
  have hface : IsFace τ' (cone s₀) := by
    have := (hF.1.2.2.2 τ' hτ' _ hσ₀).2
    rwa [inf_eq_left.mpr hτσ₀] at this
  obtain ⟨t, hts, rfl⟩ := hface.exists_subset
  have hus : t ∪ K ⊆ s₀ := Finset.union_subset hts hKs₀
  refine ⟨cone (t ∪ K), hF.1.2.2.1 _ hσ₀ _ (isFace_cone_of_subset hs₀i hus),
    cone_mono Finset.subset_union_right hvKc, ?_⟩
  have hu : LinearIndepOn ℝ toReal ((t ∪ K : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) :=
    hs₀i.mono (Finset.coe_subset.mpr hus)
  have hins := linearIndepOn_insert_of_mem hs₀i hts hvσ₀ hvτ'
  have hinsp : ∀ w ∈ insert v t, IsPrimitive w := fun w hw =>
    (Finset.mem_insert.mp hw).elim (fun h => h ▸ hv) fun h => hs₀p w (hts h)
  rw [← cone_insert, mult, mult, gens_eq ⟨hinsp, hins, rfl⟩,
    gens_eq ⟨fun w hw => hs₀p w (hus hw), hu, rfl⟩]
  exact latticePoints_ncard_lt hu hγ hvK hvτ'

/-- One star subdivision of a simplicial fan at such a vector `v` lowers the multiset of multiplicities in the Dershowitz-Manna order. -/
lemma fanMult_lt (hF : IsSimplicialFan F) {v : Fin r → ℤ} (hv : IsPrimitive v)
    {K : Finset (Fin r → ℤ)} (hK : cone K ∈ F) (hKg : IsPrimGens K (cone K))
    {γ : (Fin r → ℤ) → ℝ} (hγ : ∀ w ∈ K, 0 < γ w ∧ γ w < 1)
    (hvK : toReal v = ∑ w ∈ K, γ w • toReal w) (hF' : (starSubdivision F v).Finite) :
    Multiset.IsDershowitzMannaLT (fanMult (starSubdivision F v)) (fanMult F) := by
  classical
  have hFf := hF.1.1
  have hvKc : toReal v ∈ cone K :=
    intrinsicInterior_subset (hvK ▸ sum_mem_intrinsicInterior hKg.2.1 fun w hw => (hγ w hw).1)
  rw [fanMult, dif_pos hF', fanMult, dif_pos hFf]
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
  refine ⟨(hFf.toFinset.val.filter (fun σ => toReal v ∉ σ)).map mult,
    (hF'.toFinset.val.filter (fun σ => toReal v ∈ σ)).map mult,
    (hFf.toFinset.val.filter (fun σ => toReal v ∈ σ)).map mult, ?_, ?_, ?_, ?_⟩
  · intro h
    have hmem : mult (cone K) ∈ (hFf.toFinset.val.filter (fun σ => toReal v ∈ σ)).map mult :=
      Multiset.mem_map_of_mem mult
        (Multiset.mem_filter.mpr ⟨Finset.mem_val.mpr (hFf.mem_toFinset.mpr hK), hvKc⟩)
    rw [h, Multiset.empty_eq_zero] at hmem
    exact Multiset.notMem_zero _ hmem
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
    · obtain ⟨ζ, hζ, hvζ, hlt⟩ := exists_mult_lt hF hv hK hKg hγ hvK hτ' hvτ' hσ₀ hτσ₀ hvσ₀
      exact ⟨mult ζ, Multiset.mem_map_of_mem mult
        (Multiset.mem_filter.mpr ⟨Finset.mem_val.mpr (hFf.mem_toFinset.mpr hζ), hvζ⟩), hlt⟩

end Toric

open Toric

/-- The existence part of Theorem 6.5.3(3) for simplicial fans: a fan `F` of simplicial cones has a sequence of star subdivisions at primitive vectors in the relative interiors of cones that are not regular, ending in a regular fan. -/
theorem IsStarSequence.exists_isRegularFan {r : ℕ} {F : Set (PointedCone ℝ (Fin r → ℝ))}
    (hF : IsSimplicialFan F) : ∃ n Fs v, IsStarSequence F n Fs v ∧ IsRegularFan (Fs n) := by
  classical
  have wf : WellFounded fun F' F : Set (PointedCone ℝ (Fin r → ℝ)) =>
      Multiset.IsDershowitzMannaLT (fanMult F') (fanMult F) :=
    InvImage.wf fanMult Multiset.wellFounded_isDershowitzMannaLT
  refine wf.induction (C := fun F => IsSimplicialFan F →
    ∃ n Fs v, IsStarSequence F n Fs v ∧ IsRegularFan (Fs n)) F (fun F ih hF => ?_) hF
  by_cases hreg : IsRegularFan F
  · exact ⟨0, fun _ => F, fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, hreg⟩
  obtain ⟨v, K, γ, hv, hK, hKg, hγ, hvK⟩ := exists_star_vector hF hreg
  have hvi : toReal v ∈ intrinsicInterior ℝ (cone K : Set (Fin r → ℝ)) :=
    hvK ▸ sum_mem_intrinsicInterior hKg.2.1 fun w hw => (hγ w hw).1
  have hvF : toReal v ∈ support F :=
    Set.mem_iUnion₂.mpr ⟨cone K, hK, intrinsicInterior_subset hvi⟩
  obtain ⟨hF', -⟩ := StarSubdivisionIsFan.simplicial hF hv hvF
  obtain ⟨n, Fs, vs, ⟨h0, hstep⟩, hreg'⟩ :=
    ih _ (fanMult_lt hF hv hK hKg hγ hvK hF'.1.1) hF'
  let Fs' : ℕ → Set (PointedCone ℝ (Fin r → ℝ)) := fun i => match i with
    | 0 => F
    | i + 1 => Fs i
  let vs' : ℕ → Fin r → ℤ := fun i => match i with
    | 0 => v
    | i + 1 => vs i
  refine ⟨n + 1, Fs', vs', ⟨rfl, fun i hi => ?_⟩, hreg'⟩
  cases i with
  | zero => exact ⟨hv, ⟨cone K, hK, not_isRegular_of_sum hKg hv hγ hvK, hvi⟩, h0⟩
  | succ i => exact hstep i (by omega)

end Singularity
