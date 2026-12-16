/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.SupportingFace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Star subdivisions of fans

This file proves Theorem 6.4.5(1) of Volume 10 (`starSubdivisionIsFan`): for a fan `F` and a primitive vector `v ∈ |F|`, the star subdivision `F^*(v)` is a fan that subdivides `F`.

## The proof

Write `x` for `v` as a real vector. The proof for fans of simplicial cones (`StarSubdivisionIsFan.simplicial`) uses the simplicial hypothesis in two places, and the rest of it only uses that `F` is a fan.

* A new cone `⟨τ, x⟩` with `τ = ⟨t⟩` is spanned by `t` and `v`, so it is rational polyhedral, and it lies in a cone of `F` that contains `x`, so it contains no line.
* The new cones cover the cones of `F` that contain `x`. For `u` in such a cone `σ = ⟨s⟩` take the largest `λ ≥ 0` with `y = u - λ x ∈ σ` (`exists_greatest_of_pointed`). Then `y - ε x ∉ σ` for every `ε > 0`, so a rational form `m ∈ σ^∨` vanishes at `y` and is positive at `x` (`polyhedralSupportingFace`). The face `τ = σ ∩ m^⊥` is a cone of `F` without `x`, and `u = y + λ x` lies in `⟨τ, x⟩` (`exists_mem_starSubdivision_of_isFan`).

The largest `λ` exists because `{λ ≥ 0 : u - λ x ∈ σ}` is closed and bounded. It is bounded since a rational form in `σ^∨` is positive at `x`, again by `polyhedralSupportingFace`, as `σ` contains no line. It is closed since `σ` is closed (`isClosed_cone`). A cone spanned by linearly independent vectors is the image of the closed orthant under an injective linear map, so it is closed, and by Carathéodory's theorem for cones every point of `⟨s⟩` lies in the cone of a linearly independent subset of `s` (`exists_linearIndepOn_mem_cone`).

## Main results

* `Toric.exists_linearIndepOn_mem_cone`: Carathéodory's theorem for cones.
* `Toric.isClosed_cone`: a cone spanned by finitely many integer vectors is closed.
* `Toric.exists_greatest_of_pointed`: the largest `λ ≥ 0` with `u - λ x` in a cone that contains no line.
* `Toric.faceOf`: the face `σ ∩ m^⊥` of a cone.
* `starSubdivisionIsFan`: Theorem 6.4.5(1).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- Carathéodory's theorem for cones: a point of the cone spanned by `s` lies in the cone spanned by a linearly independent subset of `s`. -/
lemma exists_linearIndepOn_mem_cone (s : Finset (Fin r → ℤ)) {u : Fin r → ℝ} (hu : u ∈ cone s) :
    ∃ t ⊆ s, LinearIndepOn ℝ toReal (t : Set (Fin r → ℤ)) ∧ u ∈ cone t := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ))
  · exact ⟨s, subset_rfl, hs, hu⟩
  obtain ⟨g₀, hg₀, w₁, hw₁, hgw₁⟩ := not_linearIndepOn_finset_iff.mp hs
  obtain ⟨g, hg, hgpos⟩ : ∃ g : (Fin r → ℤ) → ℝ, ∑ w ∈ s, g w • toReal w = 0 ∧ 0 < g w₁ := by
    rcases hgw₁.lt_or_gt with h | h
    · refine ⟨-g₀, ?_, by simpa using h⟩
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hg₀, neg_zero]
    · exact ⟨g₀, hg₀, h⟩
  obtain ⟨a, ha, rfl⟩ := mem_cone.mp hu
  set P := s.filter fun w => 0 < g w
  have hP : P.Nonempty := ⟨w₁, Finset.mem_filter.mpr ⟨hw₁, hgpos⟩⟩
  obtain ⟨w₀, hw₀P, hmin⟩ := Finset.exists_min_image P (fun w => a w / g w) hP
  obtain ⟨hw₀, hgw₀⟩ := Finset.mem_filter.mp hw₀P
  have hμ : 0 ≤ a w₀ / g w₀ := div_nonneg (ha w₀ hw₀) hgw₀.le
  have hb : ∀ w ∈ s, 0 ≤ a w - a w₀ / g w₀ * g w := by
    intro w hw
    rcases le_or_gt (g w) 0 with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos hμ h
      linarith [ha w hw]
    · have h1 := hmin w (Finset.mem_filter.mpr ⟨hw, h⟩)
      have h2 := (le_div_iff₀ h).mp h1
      linarith
  have hbw₀ : a w₀ - a w₀ / g w₀ * g w₀ = 0 := by
    rw [div_mul_cancel₀ _ hgw₀.ne', sub_self]
  have hsum : ∑ w ∈ s, a w • toReal w =
      ∑ w ∈ s.erase w₀, (a w - a w₀ / g w₀ * g w) • toReal w := by
    rw [Finset.sum_erase _ (by rw [hbw₀, zero_smul])]
    simp only [sub_smul, Finset.sum_sub_distrib, ← smul_smul, ← Finset.smul_sum, hg, smul_zero,
      sub_zero]
  have hmem : ∑ w ∈ s, a w • toReal w ∈ cone (s.erase w₀) := by
    rw [hsum]
    exact mem_cone.mpr ⟨_, fun w hw => hb w (Finset.mem_of_mem_erase hw), rfl⟩
  obtain ⟨t, hts, ht, hut⟩ := ih _ (Finset.erase_ssubset hw₀) hmem
  exact ⟨t, hts.trans (Finset.erase_subset _ _), ht, hut⟩

/-- The cone spanned by linearly independent integer vectors is closed: it is the image of the closed orthant under an injective linear map. -/
lemma isClosed_cone_of_linearIndepOn {t : Finset (Fin r → ℤ)}
    (ht : LinearIndepOn ℝ toReal (t : Set (Fin r → ℤ))) : IsClosed (cone t : Set (Fin r → ℝ)) := by
  classical
  let L : (t → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun g => ∑ i, g i • toReal (i : Fin r → ℤ)
      map_add' := fun g h => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c g => by simp [Finset.smul_sum, smul_smul] }
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    have hg' : ∑ i : t, g i • toReal (i : Fin r → ℤ) = 0 := hg
    funext i
    have key := linearIndepOn_finset_iff.mp ht (fun w => if h : w ∈ t then g ⟨w, h⟩ else 0) ?_ i i.2
    · simpa using key
    · rw [← Finset.sum_coe_sort t]
      simpa using hg'
  have hset : (cone t : Set (Fin r → ℝ)) = L '' {g | ∀ i, 0 ≤ g i} := by
    ext u
    constructor
    · intro hu
      obtain ⟨c, hc, rfl⟩ := mem_cone.mp hu
      refine ⟨fun i => c i, fun i => hc i i.2, ?_⟩
      show ∑ i : t, c i • toReal (i : Fin r → ℤ) = _
      exact Finset.sum_coe_sort t fun w => c w • toReal w
    · rintro ⟨g, hg, rfl⟩
      exact Submodule.sum_mem _ fun i _ => smul_mem_of_nonneg (hg i) (subset_cone i.2)
  rw [hset]
  refine (LinearMap.isClosedEmbedding_of_injective hker).isClosedMap _ ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

/-- The cone spanned by finitely many integer vectors is closed. -/
lemma isClosed_cone (s : Finset (Fin r → ℤ)) : IsClosed (cone s : Set (Fin r → ℝ)) := by
  have heq : (cone s : Set (Fin r → ℝ)) =
      ⋃ t ∈ {t : Finset (Fin r → ℤ) | t ⊆ s ∧ LinearIndepOn ℝ toReal (t : Set (Fin r → ℤ))},
        (cone t : Set (Fin r → ℝ)) := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe, exists_prop]
    constructor
    · intro hu
      obtain ⟨t, hts, ht, hut⟩ := exists_linearIndepOn_mem_cone s hu
      exact ⟨t, ⟨hts, ht⟩, hut⟩
    · rintro ⟨t, ⟨hts, -⟩, hut⟩
      exact cone_mono hts hut
  rw [heq]
  exact (s.powerset.finite_toSet.subset fun t ht => Finset.mem_powerset.mpr ht.1).isClosed_biUnion
    fun t ht => isClosed_cone_of_linearIndepOn ht.2

/-- In a cone `⟨s⟩` that contains no line and contains `x = v ≠ 0` and `u`, there is a largest `b ≥ 0` with `u - b x ∈ ⟨s⟩`. -/
lemma exists_greatest_of_pointed {s : Finset (Fin r → ℤ)}
    (hpt : ∀ u, u ∈ cone s → -u ∈ cone s → u = 0) {v : Fin r → ℤ} (hv : toReal v ≠ 0)
    (hx : toReal v ∈ cone s) {u : Fin r → ℝ} (hu : u ∈ cone s) :
    ∃ b : ℝ, 0 ≤ b ∧ u - b • toReal v ∈ cone s ∧
      ∀ a : ℝ, 0 ≤ a → u - a • toReal v ∈ cone s → a ≤ b := by
  obtain ⟨m, hm, -, hmv⟩ := polyhedralSupportingFace r s 0 v (zero_mem _) fun ε hε h => by
    apply hv
    have h1 : ε • toReal v ∈ cone s := smul_mem_of_nonneg hε.le hx
    have h2 : -(ε • toReal v) ∈ cone s := by rwa [zero_sub] at h
    exact (smul_eq_zero.mp (hpt _ h1 h2)).resolve_left hε.ne'
  set S := {a : ℝ | 0 ≤ a ∧ u - a • toReal v ∈ cone s}
  have hbdd : BddAbove S := by
    refine ⟨((fun i => (m i : ℝ)) ⬝ᵥ u) / ((fun i => (m i : ℝ)) ⬝ᵥ toReal v),
      fun a ⟨_, hmem⟩ => ?_⟩
    have := mem_dual.mp hm _ hmem
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
    rw [le_div_iff₀ hmv]
    linarith
  have hne : S.Nonempty := ⟨0, le_rfl, by simpa using hu⟩
  have hclosed : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter
      ((isClosed_cone s).preimage (continuous_const.sub (continuous_id.smul continuous_const)))
  obtain ⟨hb0, hbmem⟩ := hclosed.csSup_mem hne hbdd
  exact ⟨sSup S, hb0, hbmem, fun a ha hmem => le_csSup hbdd ⟨ha, hmem⟩⟩

/-- The face `σ ∩ m^⊥` of the cone `σ`. -/
def faceOf (σ : PointedCone ℝ (Fin r → ℝ)) (m : Fin r → ℝ) : PointedCone ℝ (Fin r → ℝ) where
  carrier := {u | u ∈ σ ∧ m ⬝ᵥ u = 0}
  add_mem' {a b} ha hb := ⟨σ.add_mem ha.1 hb.1, by rw [dotProduct_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨σ.zero_mem, dotProduct_zero m⟩
  smul_mem' c u hu := ⟨Submodule.smul_mem σ c hu.1, by
    change m ⬝ᵥ ((c : ℝ) • u) = 0
    rw [dotProduct_smul, hu.2, smul_zero]⟩

lemma mem_faceOf {σ : PointedCone ℝ (Fin r → ℝ)} {m u : Fin r → ℝ} :
    u ∈ faceOf σ m ↔ u ∈ σ ∧ m ⬝ᵥ u = 0 :=
  Iff.rfl

lemma isFace_faceOf {σ : PointedCone ℝ (Fin r → ℝ)} {m : Fin r → ℝ} (hm : m ∈ dual σ) :
    IsFace (faceOf σ m) σ :=
  ⟨m, hm, fun _ => mem_faceOf⟩

/-- In a fan, every point of a cone that contains `x = v ≠ 0` lies in a new cone `τ + ℝ≥0 x` of the star subdivision. -/
lemma exists_mem_starSubdivision_of_isFan {F : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsFan F)
    {v : Fin r → ℤ} (hv : toReal v ≠ 0) {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F)
    (hx : toReal v ∈ σ) {u : Fin r → ℝ} (hu : u ∈ σ) : ∃ ρ ∈ starSubdivision F v, u ∈ ρ := by
  obtain ⟨⟨s, rfl⟩, hpt⟩ := hF.2.1 σ hσ
  obtain ⟨b, hb, hbmem, hbmax⟩ := exists_greatest_of_pointed hpt hv hx hu
  have hexit : ∀ ε : ℝ, 0 < ε → (u - b • toReal v) - ε • toReal v ∉ cone s := fun ε hε h => by
    have := hbmax (b + ε) (by linarith) (by rwa [add_smul, ← sub_sub])
    linarith
  obtain ⟨m, hm, hmy, hmv⟩ := polyhedralSupportingFace r s _ v hbmem hexit
  have hτ : faceOf (cone s) (fun i => (m i : ℝ)) ∈ F := hF.2.2.1 _ hσ _ (isFace_faceOf hm)
  have hxτ : toReal v ∉ faceOf (cone s) (fun i => (m i : ℝ)) := fun h =>
    hmv.ne' (mem_faceOf.mp h).2
  exact ⟨_, Or.inr ⟨_, hτ, hxτ, ⟨cone s, hσ, (isFace_faceOf hm).le, hx⟩, rfl⟩,
    mem_sup_hull.mpr ⟨_, mem_faceOf.mpr ⟨hbmem, hmy⟩, b, hb, (sub_add_cancel u _).symm⟩⟩

end Toric

open Toric

/-- Theorem 6.4.5(1): for a fan `F` and a primitive vector `v ∈ |F|`, the star subdivision `F^*(v)` is a fan, and it subdivides `F`. -/
theorem starSubdivisionIsFan : StarSubdivisionIsFan := by
  intro r F v hF hv _hvF
  set x := toReal v with hx_def
  -- every cone of the star subdivision lies in a cone of `F`
  have hle : ∀ σ' ∈ starSubdivision F v, ∃ σ ∈ F, σ' ≤ σ := by
    rintro σ' (⟨hσ', -⟩ | ⟨τ, -, -, ⟨σ₀, hσ₀, hτσ₀, hx₀⟩, rfl⟩)
    · exact ⟨σ', hσ', le_rfl⟩
    · exact ⟨σ₀, hσ₀, sup_le hτσ₀ (hull_singleton_le hx₀)⟩
  -- a cone of `F` inside a cone of `F` is a face of it
  have hfaceF : ∀ τ ∈ F, ∀ σ ∈ F, τ ≤ σ → IsFace τ σ := fun τ hτ σ hσ h => by
    have := (hF.2.2.2 τ hτ σ hσ).2
    rwa [inf_eq_left.mpr h] at this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hle, ?_⟩
  · refine (hF.1.union (hF.1.image fun τ => τ ⊔ PointedCone.hull ℝ {x})).subset ?_
    rintro ρ (h | ⟨τ, hτ, -, -, rfl⟩)
    · exact Or.inl h.1
    · exact Or.inr ⟨τ, hτ, rfl⟩
  · rintro σ' (⟨hσ', -⟩ | ⟨τ, hτ, hxτ, ⟨σ₀, hσ₀, hτσ₀, hx₀⟩, rfl⟩)
    · exact hF.2.1 σ' hσ'
    · obtain ⟨⟨t, rfl⟩, -⟩ := hF.2.1 τ hτ
      refine ⟨⟨insert v t, (cone_insert v t).symm⟩, fun u hu hnu => (hF.2.1 σ₀ hσ₀).2 u ?_ ?_⟩
      · exact sup_le hτσ₀ (hull_singleton_le hx₀) hu
      · exact sup_le hτσ₀ (hull_singleton_le hx₀) hnu
  · rintro σ' (⟨hσ', hxσ'⟩ | ⟨τ, hτ, hxτ, ⟨σ₀, hσ₀, hτσ₀, hx₀⟩, rfl⟩) ρ hρ
    · exact Or.inl ⟨hF.2.2.1 σ' hσ' ρ hρ, fun h => hxσ' (hρ.le h)⟩
    · exact mem_starSubdivision_of_isFace hF hτ hσ₀ hτσ₀ hx₀ hxτ hρ
  · rintro σ₁ (⟨hσ₁, hxσ₁⟩ | ⟨τ, hτ, hxτ, ⟨σ₀, hσ₀, hτσ₀, hx₀⟩, rfl⟩)
      σ₂ (⟨hσ₂, hxσ₂⟩ | ⟨τ', hτ', hxτ', ⟨σ₀', hσ₀', hτσ₀', hx₀'⟩, rfl⟩)
    · exact hF.2.2.2 σ₁ hσ₁ σ₂ hσ₂
    · refine ⟨?_, isFace_inf_sup_hull hF hσ₁ hσ₀' hτσ₀' hx₀'⟩
      rw [inf_sup_hull_eq hF hσ₁ hσ₀' hτσ₀' hx₀' hxσ₁]
      exact (hF.2.2.2 σ₁ hσ₁ τ' hτ').1
    · rw [inf_comm]
      refine ⟨isFace_inf_sup_hull hF hσ₂ hσ₀ hτσ₀ hx₀, ?_⟩
      rw [inf_sup_hull_eq hF hσ₂ hσ₀ hτσ₀ hx₀ hxσ₂]
      exact (hF.2.2.2 σ₂ hσ₂ τ hτ).1
    · rw [sup_hull_inf_sup_hull hF hτ hτ' hσ₀ hσ₀' hτσ₀ hτσ₀' hx₀ hx₀' hxτ hxτ']
      exact ⟨isFace_sup_hull (hF.2.2.2 τ hτ τ' hτ').1 (hfaceF τ hτ σ₀ hσ₀ hτσ₀) hx₀ hxτ,
        isFace_sup_hull (hF.2.2.2 τ hτ τ' hτ').2 (hfaceF τ' hτ' σ₀' hσ₀' hτσ₀') hx₀' hxτ'⟩
  · apply Set.Subset.antisymm
    · intro u hu
      obtain ⟨σ', hσ', hu⟩ := Set.mem_iUnion₂.mp hu
      obtain ⟨σ, hσ, h⟩ := hle σ' hσ'
      exact Set.mem_iUnion₂.mpr ⟨σ, hσ, h hu⟩
    · intro u hu
      obtain ⟨σ, hσ, hu⟩ := Set.mem_iUnion₂.mp hu
      by_cases hxσ : x ∈ σ
      · obtain ⟨ρ, hρ, huρ⟩ := exists_mem_starSubdivision_of_isFan hF (toReal_ne_zero hv) hσ hxσ hu
        exact Set.mem_iUnion₂.mpr ⟨ρ, hρ, huρ⟩
      · exact Set.mem_iUnion₂.mpr ⟨σ, Or.inl ⟨hσ, hxσ⟩, hu⟩

end Singularity
