/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.StarSubdivision

/-!
# Star subdivisions of simplicial fans are projective

This file proves Theorem 6.5.3(1) of Volume 10 for simplicial fans (`StarSubdivisionProjective.simplicial`): for a fan `F` whose cones are simplicial and a primitive vector `v ∈ |F|`, the star subdivision `F^*(v)` is projective over `F`.

## The proof

Write `x` for `v` as a real vector. The support function is the height `φ(u)`, the largest `λ ≥ 0` with `u - λ x` in a cone of `F` that contains `x` and `u` (`starHeight`). It is `0` on the cones of `F` that do not contain `x`.

* If `u` lies in two cones `σ` and `σ'` of `F`, `x ∈ σ'` and `u - λ x ∈ σ'` with `λ > 0`, then the form cutting `σ ∩ σ'` out of `σ'` vanishes at `x` and at `u - λ x`, so `x ∈ σ` and `u - λ x ∈ σ` (`sub_mem_of_fan`). So the height can be computed in any single cone `σ ∈ F` that contains `x` and `u`, and it is `0` when `x ∉ σ` (`starHeight_eq_zero`).
* In a simplicial cone `σ = ⟨s⟩` with `x = ∑ c_w w` and `u = ∑ a_w w`, the height is `min a_w / c_w` over `c_w > 0` (`exists_greatest`, `starHeight_spec`).
* For a face `⟨t⟩` of `σ ∋ x` with `x ∉ ⟨t⟩`, take the rational form `m` cutting `⟨t⟩` out of `σ`, scaled so that `m(x) = 1`. Then `m(u) - φ(u) = m(u - φ(u) x) ≥ 0` on `σ`, with equality exactly on `⟨t⟩ + ℝ≥0 x` (`exists_height_functional`). The form `2m` has `2m ≥ φ` on `σ` with equality exactly on `⟨t⟩`. On a cone `σ ∌ x` the height is `0`, and the form cutting out a face does the job.

## Main results

* `Toric.starHeight`: the support function of the star subdivision.
* `StarSubdivisionProjective.simplicial`: Theorem 6.5.3(1) for simplicial fans.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

lemma ratToReal_smul_dotProduct (c : ℚ) (m : Fin r → ℚ) (u : Fin r → ℝ) :
    ratToReal (c • m) ⬝ᵥ u = (c : ℝ) * (ratToReal m ⬝ᵥ u) := by
  simp only [ratToReal, dotProduct, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Finset.mul_sum,
    mul_assoc]

/-- The height of `u` over `x` in `F`: the largest `λ ≥ 0` such that `u - λ x` lies in a cone of `F` that contains `x` and `u`, and `0` if there is no such cone. -/
noncomputable def starHeight (F : Set (PointedCone ℝ (Fin r → ℝ))) (x u : Fin r → ℝ) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ ∃ σ ∈ F, x ∈ σ ∧ u ∈ σ ∧ u - a • x ∈ σ}

lemma starHeight_nonneg (F : Set (PointedCone ℝ (Fin r → ℝ))) (x u : Fin r → ℝ) :
    0 ≤ starHeight F x u :=
  Real.sSup_nonneg fun _ ha => ha.1

section Fan

variable {F : Set (PointedCone ℝ (Fin r → ℝ))}

/-- If `u ∈ σ ∩ σ'`, `x ∈ σ'` and `u - a x ∈ σ'` with `a ≥ 0`, then `a = 0`, or `x` and `u - a x` lie in `σ`. -/
lemma sub_mem_of_fan (hF : IsFan F) {σ σ' : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F)
    (hσ' : σ' ∈ F) {x u : Fin r → ℝ} (hu : u ∈ σ) (hu' : u ∈ σ') (hx' : x ∈ σ') {a : ℝ}
    (ha : 0 ≤ a) (h : u - a • x ∈ σ') : a = 0 ∨ (x ∈ σ ∧ u - a • x ∈ σ) := by
  obtain ⟨m, hm, hface⟩ := (hF.2.2.2 σ hσ σ' hσ').2
  have hmu : m ⬝ᵥ u = 0 := ((hface u).mp (Submodule.mem_inf.mpr ⟨hu, hu'⟩)).2
  have h1 := mem_dual.mp hm _ h
  have h2 := mem_dual.mp hm x hx'
  rw [dotProduct_sub, dotProduct_smul, hmu, smul_eq_mul] at h1
  have hax : a * (m ⬝ᵥ x) = 0 := by linarith [mul_nonneg ha h2]
  rcases mul_eq_zero.mp hax with h0 | hmx
  · exact Or.inl h0
  · right
    refine ⟨(Submodule.mem_inf.mp ((hface x).mpr ⟨hx', hmx⟩)).1,
      (Submodule.mem_inf.mp ((hface _).mpr ⟨h, ?_⟩)).1⟩
    rw [dotProduct_sub, dotProduct_smul, hmu, hmx, smul_zero, sub_zero]

/-- The height vanishes on the cones of `F` that do not contain `x`. -/
lemma starHeight_eq_zero (hF : IsFan F) {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F)
    {x : Fin r → ℝ} (hx : x ∉ σ) {u : Fin r → ℝ} (hu : u ∈ σ) : starHeight F x u = 0 := by
  refine le_antisymm (Real.sSup_nonpos fun a ha => ?_) (starHeight_nonneg F x u)
  obtain ⟨ha0, σ', hσ', hxσ', huσ', hmem⟩ := ha
  rcases sub_mem_of_fan hF hσ hσ' hu huσ' hxσ' ha0 hmem with h | ⟨h, -⟩
  · exact h.le
  · exact absurd h hx

end Fan

/-- In a simplicial cone `⟨s⟩` that contains `x ≠ 0` and `u`, there is a largest `b ≥ 0` with `u - b x ∈ ⟨s⟩`. -/
lemma exists_greatest {s : Finset (Fin r → ℤ)} (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ)))
    {x u : Fin r → ℝ} (hx0 : x ≠ 0) (hx : x ∈ cone s) (hu : u ∈ cone s) :
    ∃ b : ℝ, 0 ≤ b ∧ u - b • x ∈ cone s ∧ ∀ a : ℝ, 0 ≤ a → u - a • x ∈ cone s → a ≤ b := by
  classical
  obtain ⟨a, ha, rfl⟩ := mem_cone.mp hu
  obtain ⟨c, hc, hxc⟩ := mem_cone.mp hx
  set P := s.filter fun w => 0 < c w
  have hP : P.Nonempty := by
    by_contra hP
    rw [Finset.not_nonempty_iff_eq_empty] at hP
    apply hx0
    rw [hxc]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hcw : c w = 0 := by
      refine le_antisymm (not_lt.mp fun h => ?_) (hc w hw)
      have : w ∈ P := Finset.mem_filter.mpr ⟨hw, h⟩
      simp [hP] at this
    rw [hcw, zero_smul]
  obtain ⟨w₀, hw₀P, hmin⟩ := Finset.exists_min_image P (fun w => a w / c w) hP
  obtain ⟨hw₀, hcw₀⟩ := Finset.mem_filter.mp hw₀P
  refine ⟨a w₀ / c w₀, div_nonneg (ha w₀ hw₀) hcw₀.le, ?_, fun b hb hmem => ?_⟩
  · refine mem_cone.mpr ⟨fun w => a w - a w₀ / c w₀ * c w, fun w hw => ?_, ?_⟩
    · rcases (hc w hw).lt_or_eq with h | h
      · have h1 := hmin w (Finset.mem_filter.mpr ⟨hw, h⟩)
        have h2 := (le_div_iff₀ h).mp h1
        dsimp only
        linarith
      · simp only [← h, mul_zero, sub_zero]
        exact ha w hw
    · rw [hxc, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [sub_smul, smul_smul]
  · obtain ⟨m, hm, hval, -⟩ := exists_face_functional hs (Finset.erase_subset w₀ s)
    have hmw : ∀ d : (Fin r → ℤ) → ℝ, ratToReal m ⬝ᵥ ∑ w ∈ s, d w • toReal w = d w₀ := by
      intro d
      rw [dotProduct_sum, Finset.sum_eq_single w₀]
      · rw [dotProduct_smul, hval w₀ hw₀, if_neg (Finset.notMem_erase w₀ s), smul_eq_mul, mul_one]
      · intro w hw hne
        rw [dotProduct_smul, hval w hw, if_pos (Finset.mem_erase.mpr ⟨hne, hw⟩), smul_zero]
      · intro h
        exact absurd hw₀ h
    have h1 := mem_dual.mp hm _ hmem
    rw [dotProduct_sub, dotProduct_smul, hxc, hmw a, hmw c, smul_eq_mul] at h1
    rw [le_div_iff₀ hcw₀]
    linarith

section Simplicial

variable {F : Set (PointedCone ℝ (Fin r → ℝ))}

/-- In a simplicial fan, on a cone `σ` that contains `x ≠ 0` and `u`, the height is the largest `λ ≥ 0` with `u - λ x ∈ σ`. -/
lemma starHeight_spec (hF : IsSimplicialFan F) {x : Fin r → ℝ} (hx0 : x ≠ 0)
    {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hx : x ∈ σ) {u : Fin r → ℝ} (hu : u ∈ σ) :
    u - starHeight F x u • x ∈ σ ∧ ∀ a : ℝ, 0 ≤ a → u - a • x ∈ σ → a ≤ starHeight F x u := by
  obtain ⟨s, hs, rfl⟩ := hF.2 σ hσ
  obtain ⟨b, hb, hbmem, hbmax⟩ := exists_greatest hs hx0 hx hu
  have hgr : IsGreatest {a : ℝ | 0 ≤ a ∧ ∃ σ ∈ F, x ∈ σ ∧ u ∈ σ ∧ u - a • x ∈ σ} b := by
    refine ⟨⟨hb, _, hσ, hx, hu, hbmem⟩, ?_⟩
    rintro a ⟨ha, σ', hσ', hxσ', huσ', hmem⟩
    rcases sub_mem_of_fan hF.1 hσ hσ' hu huσ' hxσ' ha hmem with h | ⟨-, h⟩
    · rw [h]
      exact hb
    · exact hbmax a ha h
  have heq : starHeight F x u = b := hgr.csSup_eq
  rw [heq]
  exact ⟨hbmem, hbmax⟩

/-- For a face `⟨t⟩` of a cone `⟨s⟩ ∈ F` that contains `x` but `x ∉ ⟨t⟩`, a rational form `g ≥ φ` on `⟨s⟩` with equality exactly on `⟨t⟩ + ℝ≥0 x`, and vanishing exactly on `⟨t⟩`. -/
lemma exists_height_functional (hF : IsSimplicialFan F) {v : Fin r → ℤ} (hv : toReal v ≠ 0)
    {s t : Finset (Fin r → ℤ)} (hs : LinearIndepOn ℝ toReal (s : Set (Fin r → ℤ)))
    (hσ : cone s ∈ F) (hx : toReal v ∈ cone s) (hts : t ⊆ s) (hxt : toReal v ∉ cone t) :
    ∃ g : Fin r → ℚ, ∀ u ∈ cone s, starHeight F (toReal v) u ≤ ratToReal g ⬝ᵥ u ∧
      (ratToReal g ⬝ᵥ u = starHeight F (toReal v) u ↔
        u ∈ cone t ⊔ PointedCone.hull ℝ {toReal v}) ∧
      (ratToReal g ⬝ᵥ u = 0 ↔ u ∈ cone t) := by
  obtain ⟨f, hfd, -, hf⟩ := exists_face_functional hs hts
  set q : ℚ := f ⬝ᵥ toRat v
  have hq : ratToReal f ⬝ᵥ toReal v = q := ratToReal_dotProduct_toReal f v
  have hq0 : (0 : ℝ) < q := by
    rw [← hq]
    exact lt_of_le_of_ne (mem_dual.mp hfd _ hx) fun h => hxt ((hf _).mpr ⟨hx, h.symm⟩)
  have hg : ∀ u, ratToReal (q⁻¹ • f) ⬝ᵥ u = (q : ℝ)⁻¹ * (ratToReal f ⬝ᵥ u) := fun u => by
    rw [ratToReal_smul_dotProduct, Rat.cast_inv]
  have hgx : ratToReal (q⁻¹ • f) ⬝ᵥ toReal v = 1 := by
    rw [hg, hq, inv_mul_cancel₀ hq0.ne']
  have hg0 : ∀ u, ratToReal (q⁻¹ • f) ⬝ᵥ u = 0 ↔ ratToReal f ⬝ᵥ u = 0 := fun u => by
    rw [hg, mul_eq_zero, or_iff_right (inv_ne_zero hq0.ne')]
  have hgsub : ∀ u (a : ℝ), ratToReal (q⁻¹ • f) ⬝ᵥ (u - a • toReal v) =
      ratToReal (q⁻¹ • f) ⬝ᵥ u - a := fun u a => by
    rw [dotProduct_sub, dotProduct_smul, hgx, smul_eq_mul, mul_one]
  refine ⟨q⁻¹ • f, fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := starHeight_spec hF hv hσ hx hu
  have hle : starHeight F (toReal v) u ≤ ratToReal (q⁻¹ • f) ⬝ᵥ u := by
    have := mul_nonneg (inv_nonneg.mpr hq0.le) (mem_dual.mp hfd _ h1)
    rw [← hg, hgsub] at this
    linarith
  refine ⟨hle, ⟨fun heq => ?_, fun hmem => ?_⟩,
    (hg0 u).trans ⟨fun h => (hf u).mpr ⟨hu, h⟩, fun h => ((hf u).mp h).2⟩⟩
  · have hmem : u - starHeight F (toReal v) u • toReal v ∈ cone t :=
      (hf _).mpr ⟨h1, (hg0 _).mp (by rw [hgsub, heq, sub_self])⟩
    exact mem_sup_hull.mpr ⟨_, hmem, _, starHeight_nonneg F _ u, (sub_add_cancel _ _).symm⟩
  · obtain ⟨y, hy, a, ha, rfl⟩ := mem_sup_hull.mp hmem
    have hya : ratToReal (q⁻¹ • f) ⬝ᵥ (y + a • toReal v) = a := by
      rw [dotProduct_add, dotProduct_smul, hgx, (hg0 y).mpr ((hf y).mp hy).2, smul_eq_mul,
        mul_one, zero_add]
    have hale : a ≤ starHeight F (toReal v) (y + a • toReal v) :=
      h2 a ha (by rw [add_sub_cancel_right]; exact cone_mono hts hy)
    rw [hya] at hle ⊢
    linarith

end Simplicial

end Toric

open Toric

/-- Theorem 6.5.3(1) for simplicial fans: for a fan `F` of simplicial cones and a primitive vector `v ∈ |F|`, the star subdivision `F^*(v)` is projective over `F`. The support function is `starHeight F v`. -/
theorem StarSubdivisionProjective.simplicial {r : ℕ} {F : Set (PointedCone ℝ (Fin r → ℝ))}
    {v : Fin r → ℤ} (hF : IsSimplicialFan F) (hv : IsPrimitive v) (_hvF : toReal v ∈ support F) :
    IsProjectiveOver (starSubdivision F v) F := by
  have hx0 := toReal_ne_zero hv
  refine ⟨starHeight F (toReal v), fun u _ => starHeight_nonneg F _ u, ?_⟩
  intro σ hσ σ' hσ' hle
  obtain ⟨s, hs, rfl⟩ := hF.2 σ hσ
  have hfaceF : ∀ τ ∈ F, τ ≤ cone s → ∃ t ⊆ s, τ = cone t := fun τ hτ h => by
    have := (hF.1.2.2.2 τ hτ _ hσ).2
    rw [inf_eq_left.mpr h] at this
    exact this.exists_subset
  by_cases hx : toReal v ∈ cone s
  · rcases hσ' with ⟨hσ'F, hxσ'⟩ | ⟨τ, hτ, hxτ, -, rfl⟩
    · obtain ⟨t, hts, rfl⟩ := hfaceF σ' hσ'F hle
      obtain ⟨g, hg⟩ := exists_height_functional hF hx0 hs hσ hx hts hxσ'
      refine ⟨(2 : ℚ) • g, fun u hu => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hg u hu
      have h0 := starHeight_nonneg F (toReal v) u
      have e : ratToReal ((2 : ℚ) • g) ⬝ᵥ u = 2 * (ratToReal g ⬝ᵥ u) := by
        rw [ratToReal_smul_dotProduct]
        norm_num
      change starHeight F (toReal v) u ≤ ratToReal ((2 : ℚ) • g) ⬝ᵥ u ∧
        (ratToReal ((2 : ℚ) • g) ⬝ᵥ u = starHeight F (toReal v) u ↔ u ∈ cone t)
      rw [e]
      refine ⟨by linarith, fun h => h3.mp (by linarith), fun h => ?_⟩
      have h4 := h2.mpr (Submodule.mem_sup_left h)
      have h5 := h3.mpr h
      linarith
    · obtain ⟨t, hts, rfl⟩ := hfaceF τ hτ (le_trans le_sup_left hle)
      obtain ⟨g, hg⟩ := exists_height_functional hF hx0 hs hσ hx hts hxτ
      exact ⟨g, fun u hu => ⟨(hg u hu).1, (hg u hu).2.1⟩⟩
  · rcases hσ' with ⟨hσ'F, -⟩ | ⟨τ, -, -, -, rfl⟩
    · obtain ⟨t, hts, rfl⟩ := hfaceF σ' hσ'F hle
      obtain ⟨f, hfd, -, hf⟩ := exists_face_functional hs hts
      refine ⟨f, fun u hu => ?_⟩
      rw [starHeight_eq_zero hF.1 hσ hx hu]
      exact ⟨mem_dual.mp hfd u hu, ⟨fun h => (hf u).mpr ⟨hu, h⟩, fun h => ((hf u).mp h).2⟩⟩
    · exact absurd (hle (Submodule.mem_sup_right (mem_hull_singleton_self _))) hx

end Singularity
