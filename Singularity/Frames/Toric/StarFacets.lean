/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.RegularFan
import Singularity.Frames.Toric.StarCones
import Singularity.Scheme.ToricNormalFan

/-!
# The facet form of Theorem 6.4.5(1)

Theorem 6.4.5(1) of Volume 10 (node SG0V10060Y) describes the cones of a star subdivision `F^*(v)` inside a cone `σ ∈ F` with `v ∈ σ` by the facets of `σ`: they are the faces of the cones `⟨G, v⟩`, `G` a facet of `σ` with `v ∉ G`, and on `⟨G, v⟩` the function `φ_v` is the linear form `n_G / n_G(v)`. The face form of Step 3 of the proof is in `Singularity/Frames/Toric/StarCones.lean`. This file defines facets and derives the facet form from the face form.

A facet of `σ` is a face whose dimension is `dim σ - 1` (`Toric.IsFacet`). The step from faces to facets is the part of (C3) used in the proof: a face `τ` of a rational polyhedral cone `σ` and a point `x ∈ σ \ τ` give a facet `G ⊇ τ` of `σ` with `x ∉ G` (`Toric.exists_isFacet_of_isFace`).

## The proof

Let `G = σ ∩ m^⊥` be a face with `x ∉ G` and `dim G ≤ dim σ - 2`. The span `W` of `G` and `x` has dimension at most `dim G + 1 < dim σ`, so there is a form `ℓ` that vanishes on `W` and is negative at some generator of `σ = ⟨s⟩`. Let `t ≥ 0` be the least of the ratios `m(w) / (-ℓ(w))` over the generators `w` with `ℓ(w) < 0`. Then `m + t ℓ` is nonnegative on `σ`, vanishes on `G`, equals `m(x) > 0` at `x`, and vanishes at a generator outside the span of `G`. So its face contains `G`, avoids `x` and has larger dimension (`Toric.exists_isFace_coneDim_lt`). Repeating this ends at a facet.

With this, a face `τ ∌ v` of `σ` lies in a facet `G ∌ v` and is a face of it, so `τ` and `⟨τ, v⟩` are faces of `⟨G, v⟩`. Conversely a face of `⟨G, v⟩` is a cone of `F^*(v)`, as `⟨G, v⟩` is one. On `⟨τ, v⟩` with `τ = σ ∩ n^⊥` and `u = f + a v`, `f ∈ τ`, we have `n(u) / n(v) = a`; `u - a v = f ∈ σ` gives `φ_v(u) ≥ a`, and `n ≥ 0` on `σ` gives `φ_v(u) ≤ a`.

The book also takes `n_G` integral. Here `n` is any real form in `σ^∨` that cuts out the face; a rational form with `g(v) = 1` that equals `φ_v` on `⟨τ, v⟩` is `Toric.exists_starHeight_eq_dotProduct`.

## Main results

* `Toric.IsFacet`: a facet of a cone.
* `Toric.exists_isFacet_of_isFace`: a face `τ` of a rational polyhedral cone and a point `x` of the cone outside `τ` give a facet that contains `τ` and not `x`.
* `Toric.setOf_starSubdivision_le_of_mem_eq_facets`: the cones of `F^*(v)` inside `σ ∋ v` are the faces of the cones `⟨G, v⟩` for the facets `G ∌ v` of `σ`.
* `Toric.starHeight_eq_div_of_isFace`: on `⟨τ, v⟩`, for `τ = σ ∩ n^⊥`, `φ_v = n / n(v)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- `G` is a facet of `σ`: a face of `σ` of dimension `dim σ - 1`. -/
def IsFacet (G σ : PointedCone ℝ (Fin r → ℝ)) : Prop :=
  IsFace G σ ∧ coneDim G + 1 = coneDim σ

/-- A face `τ` of `σ` that misses a point of `σ` has smaller dimension than `σ`. -/
lemma coneDim_lt_of_isFace {τ σ : PointedCone ℝ (Fin r → ℝ)} (h : IsFace τ σ) {x : Fin r → ℝ}
    (hx : x ∈ σ) (hxτ : x ∉ τ) : coneDim τ < coneDim σ := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (Submodule.span_mono fun u hu => h.le hu) fun heq =>
    notMem_span_of_isFace h hx hxτ ?_
  rw [heq]
  exact Submodule.subset_span hx

/-- A face `G` of `σ = ⟨s⟩` with `x ∈ σ \ G` and `dim G ≤ dim σ - 2` lies in a face of larger dimension that still misses `x`. -/
lemma exists_isFace_coneDim_lt {s : Finset (Fin r → ℤ)} {G : PointedCone ℝ (Fin r → ℝ)}
    (hG : IsFace G (cone s)) {x : Fin r → ℝ} (hx : x ∈ cone s) (hxG : x ∉ G)
    (hdim : coneDim G + 1 < coneDim (cone s)) :
    ∃ G', IsFace G' (cone s) ∧ G ≤ G' ∧ x ∉ G' ∧ coneDim G < coneDim G' := by
  classical
  obtain ⟨m, hm, hGm⟩ := hG
  set W := Submodule.span ℝ (G : Set (Fin r → ℝ)) ⊔ Submodule.span ℝ {x} with hW_def
  have hW : Module.finrank ℝ W ≤ coneDim G + 1 := by
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
    exact (finrank_span_le_card ({x} : Set (Fin r → ℝ))).trans (by simp)
  obtain ⟨u, hu, huW⟩ : ∃ u ∈ cone s, u ∉ W := by
    by_contra! h
    have hle := Submodule.finrank_mono
      (Submodule.span_le.mpr fun u hu => h u hu : Submodule.span ℝ (cone s : Set _) ≤ W)
    unfold coneDim at hdim hW
    omega
  obtain ⟨g, hg, hgu⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℝ] ℝ) huW (-1)
  set ℓ := vecOf g with hℓ_def
  have hℓW : ∀ y ∈ W, ℓ ⬝ᵥ y = 0 := fun y hy => by
    rw [← apply_eq_dotProduct]
    simpa using LinearMap.congr_fun hg ⟨y, hy⟩
  have hℓu : ℓ ⬝ᵥ u = -1 := by rw [← apply_eq_dotProduct, hgu]
  -- a generator where `ℓ` is negative
  obtain ⟨c, hc, rfl⟩ := mem_cone.mp hu
  set T := s.filter fun w => ℓ ⬝ᵥ toReal w < 0 with hT_def
  have hT : T.Nonempty := by
    by_contra hT
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hT
    have : 0 ≤ ℓ ⬝ᵥ ∑ w ∈ s, c w • toReal w := by
      rw [dotProduct_sum]
      exact Finset.sum_nonneg fun w hw => by
        rw [dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (hc w hw) (not_lt.mp (hT hw))
    linarith
  obtain ⟨w₀, hw₀, hmin⟩ := T.exists_min_image (fun w => m ⬝ᵥ toReal w / -(ℓ ⬝ᵥ toReal w)) hT
  obtain ⟨hw₀s, hℓw₀⟩ := Finset.mem_filter.mp hw₀
  set t := m ⬝ᵥ toReal w₀ / -(ℓ ⬝ᵥ toReal w₀) with ht_def
  have ht0 : 0 ≤ t := div_nonneg (mem_dual.mp hm _ (subset_cone hw₀s)) (by linarith)
  have hval : ∀ y, (m + t • ℓ) ⬝ᵥ y = m ⬝ᵥ y + t * ℓ ⬝ᵥ y := fun y => by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hm' : m + t • ℓ ∈ dual (cone s) := mem_dual_cone.mpr fun w hw => by
    rw [hval]
    have hmw := mem_dual.mp hm _ (subset_cone hw)
    by_cases hℓw : ℓ ⬝ᵥ toReal w < 0
    · have h1 := (le_div_iff₀ (neg_pos.mpr hℓw)).mp (hmin w (Finset.mem_filter.mpr ⟨hw, hℓw⟩))
      linarith
    · exact add_nonneg hmw (mul_nonneg ht0 (not_lt.mp hℓw))
  refine ⟨faceOf (cone s) (m + t • ℓ), isFace_faceOf hm', fun y hy => ?_, fun hxG' => ?_, ?_⟩
  · obtain ⟨hyσ, hmy⟩ := (hGm y).mp hy
    refine mem_faceOf.mpr ⟨hyσ, ?_⟩
    rw [hval, hmy, hℓW y (Submodule.mem_sup_left (Submodule.subset_span hy)), mul_zero, add_zero]
  · have h0 := (mem_faceOf.mp hxG').2
    rw [hval, hℓW x (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)), mul_zero,
      add_zero] at h0
    exact hxG ((hGm x).mpr ⟨hx, h0⟩)
  · have hw₀G' : toReal w₀ ∈ faceOf (cone s) (m + t • ℓ) := by
      refine mem_faceOf.mpr ⟨subset_cone hw₀s, ?_⟩
      rw [hval, ht_def, div_neg, neg_mul, div_mul_cancel₀ _ hℓw₀.ne, add_neg_cancel]
    have hw₀span : toReal w₀ ∉ Submodule.span ℝ (G : Set (Fin r → ℝ)) := fun h =>
      hℓw₀.ne (hℓW _ (Submodule.mem_sup_left h))
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono fun y hy => ?_) fun heq => hw₀span ?_
    · obtain ⟨hyσ, hmy⟩ := (hGm y).mp hy
      refine mem_faceOf.mpr ⟨hyσ, ?_⟩
      rw [hval, hmy, hℓW y (Submodule.mem_sup_left (Submodule.subset_span hy)), mul_zero,
        add_zero]
    · rw [heq]
      exact Submodule.subset_span hw₀G'

/-- Part of (C3): a face `τ` of a rational polyhedral cone `σ` and a point `x ∈ σ` with `x ∉ τ` give a facet `G` of `σ` with `τ ⊆ G` and `x ∉ G`. -/
theorem exists_isFacet_of_isFace {σ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ)
    (hτ : IsFace τ σ) {x : Fin r → ℝ} (hx : x ∈ σ) (hxτ : x ∉ τ) :
    ∃ G, IsFacet G σ ∧ τ ≤ G ∧ x ∉ G := by
  obtain ⟨s, rfl⟩ := hσ
  suffices H : ∀ n : ℕ, ∀ τ : PointedCone ℝ (Fin r → ℝ), IsFace τ (cone s) → x ∉ τ →
      coneDim (cone s) ≤ coneDim τ + n → ∃ G, IsFacet G (cone s) ∧ τ ≤ G ∧ x ∉ G from
    H r τ hτ hxτ (by have := coneDim_le (cone s); omega)
  intro n
  induction n with
  | zero =>
    intro τ hτ hxτ hn
    have := coneDim_lt_of_isFace hτ hx hxτ
    omega
  | succ n ih =>
    intro τ hτ hxτ hn
    by_cases he : coneDim τ + 1 = coneDim (cone s)
    · exact ⟨τ, ⟨hτ, he⟩, le_rfl, hxτ⟩
    have hlt := coneDim_lt_of_isFace hτ hx hxτ
    obtain ⟨G', hG', hτG', hxG', hdim⟩ := exists_isFace_coneDim_lt hτ hx hxτ (by omega)
    obtain ⟨G, hG, hG'G, hxG⟩ := ih G' hG' hxG' (by omega)
    exact ⟨G, hG, hτG'.trans hG'G, hxG⟩

variable {F : Set (PointedCone ℝ (Fin r → ℝ))}

/-- **Theorem 6.4.5(1)**, second claim, in the facet form of the book: for a cone `σ ∈ F` with `v ∈ σ`, the cones of `F^*(v)` contained in `σ` are the faces of the cones `⟨G, v⟩`, `G` a facet of `σ` with `v ∉ G`. -/
theorem setOf_starSubdivision_le_of_mem_eq_facets (hF : IsFan F) {v : Fin r → ℤ}
    {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hx : toReal v ∈ σ) :
    {ρ | ρ ∈ starSubdivision F v ∧ ρ ≤ σ} =
      {ρ | ∃ G, IsFacet G σ ∧ toReal v ∉ G ∧
        IsFace ρ (G ⊔ PointedCone.hull ℝ {toReal v})} := by
  ext ρ
  have key := Set.ext_iff.mp (setOf_starSubdivision_le_of_mem hF hσ hx) ρ
  constructor
  · intro h
    rcases key.mp h with ⟨hρ, hxρ⟩ | ⟨τ, hτ, hxτ, rfl⟩
    · obtain ⟨G, hG, hρG, hxG⟩ := exists_isFacet_of_isFace (hF.2.1 σ hσ).1 hρ hx hxρ
      exact ⟨G, hG, hxG, hρ.of_le (hρG.trans le_sup_left) (sup_le hG.1.le (hull_singleton_le hx))⟩
    · obtain ⟨G, hG, hτG, hxG⟩ := exists_isFacet_of_isFace (hF.2.1 σ hσ).1 hτ hx hxτ
      exact ⟨G, hG, hxG, isFace_sup_hull (hτ.of_le hτG hG.1.le) hG.1 hx hxG⟩
  · rintro ⟨G, hG, hxG, hρ⟩
    exact ⟨mem_starSubdivision_of_isFace hF (hF.2.2.1 σ hσ G hG.1) hσ hG.1.le hx hxG hρ,
      hρ.le.trans (sup_le hG.1.le (hull_singleton_le hx))⟩

/-- **Theorem 6.4.5(1)**, the support function: for a cone `σ ∈ F` with `v ∈ σ` and a face `τ = σ ∩ n^⊥` with `n ∈ σ^∨` and `v ∉ τ`, the function `φ_v = starHeight F v` is the linear form `n / n(v)` on `⟨τ, v⟩`. For a facet `G ∌ v` and its form `n_G` this is the form `m_G = n_G / n_G(v)` of the book. -/
theorem starHeight_eq_div_of_isFace (hF : IsFan F) {v : Fin r → ℤ}
    {σ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hx : toReal v ∈ σ) {n : Fin r → ℝ}
    (hn : n ∈ dual σ) (hτ : ∀ u, u ∈ τ ↔ u ∈ σ ∧ n ⬝ᵥ u = 0) (hxτ : toReal v ∉ τ)
    {u : Fin r → ℝ} (hu : u ∈ τ ⊔ PointedCone.hull ℝ {toReal v}) :
    starHeight F (toReal v) u = n ⬝ᵥ u / n ⬝ᵥ toReal v := by
  have hv : toReal v ≠ 0 := fun h => hxτ (by rw [h]; exact zero_mem τ)
  have hnv : 0 < n ⬝ᵥ toReal v :=
    lt_of_le_of_ne (mem_dual.mp hn _ hx) fun h => hxτ ((hτ _).mpr ⟨hx, h.symm⟩)
  obtain ⟨y, hy, a, ha, rfl⟩ := mem_sup_hull.mp hu
  obtain ⟨hyσ, hny⟩ := (hτ y).mp hy
  have hval : n ⬝ᵥ (y + a • toReal v) = a * n ⬝ᵥ toReal v := by
    rw [dotProduct_add, dotProduct_smul, hny, smul_eq_mul, zero_add]
  rw [hval, mul_div_cancel_right₀ _ hnv.ne']
  have huσ : y + a • toReal v ∈ σ := σ.add_mem hyσ (smul_mem_of_nonneg ha hx)
  obtain ⟨h1, h2⟩ := starHeight_spec_of_isFan hF hv hσ hx huσ
  refine le_antisymm ?_ (h2 a ha (by rw [add_sub_cancel_right]; exact hyσ))
  have h3 := mem_dual.mp hn _ h1
  rw [dotProduct_sub, hval, dotProduct_smul, smul_eq_mul] at h3
  nlinarith

end Toric

end Singularity
