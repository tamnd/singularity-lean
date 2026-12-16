/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.Projective
import Singularity.Frames.Toric.StarFan

/-!
# Star subdivisions of fans are projective

This file proves Theorem 6.5.3(1) of Volume 10 (`starSubdivisionProjective`): for a fan `F` and a primitive vector `v ∈ |F|`, the star subdivision `F^*(v)` is projective over `F`.

## The proof

The support function is the height `φ = starHeight F x` of the proof for fans of simplicial cones (`StarSubdivisionProjective.simplicial`), where `x` is `v` as a real vector. That proof uses the simplicial hypothesis in two places.

* On a cone `σ ∈ F` that contains `x` and `u`, the height is the largest `λ ≥ 0` with `u - λ x ∈ σ`. It exists for every cone of a fan, since a cone of a fan is closed and contains no line (`exists_greatest_of_pointed`, `starHeight_spec_of_isFan`).
* Every face `τ` of a rational polyhedral cone `σ = ⟨s⟩` is cut out by a rational form (`exists_rat_face_functional`). Let `m` be a real form that cuts out `τ` and `z` the sum of the vectors of `s` where `m` vanishes. For each other `w ∈ s`, `z - ε w` leaves `σ` for every `ε > 0`, so `polyhedralSupportingFace` gives a rational form `q_w ∈ σ^∨` that vanishes at `z` and is positive at `w`. The sum of the forms `q_w` vanishes on the same vectors of `s` as `m`, so it cuts out the same face.

With these two facts the rest of the proof for simplicial fans goes through unchanged. For a face `τ` of `σ ∋ x` with `x ∉ τ`, the rational form `g` cutting out `τ`, scaled so that `g(x) = 1`, has `g ≥ φ` on `σ`, with equality exactly on `τ + ℝ≥0 x` (`exists_height_functional_of_isFan`). The form `2 g` has equality exactly on `τ`. On a cone `σ ∌ x` the height is `0`, and the rational form cutting out a face does the job.

## Main results

* `Toric.exists_rat_face_functional`: a face of a rational polyhedral cone is cut out by a rational form.
* `starSubdivisionProjective`: Theorem 6.5.3(1).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

lemma ratToReal_sum_dotProduct {ι : Type*} (s : Finset ι) (q : ι → Fin r → ℚ) (u : Fin r → ℝ) :
    ratToReal (∑ w ∈ s, q w) ⬝ᵥ u = ∑ w ∈ s, ratToReal (q w) ⬝ᵥ u := by
  simp only [ratToReal, dotProduct, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- A face of a rational polyhedral cone is cut out by a rational form in the dual cone. -/
lemma exists_rat_face_functional {σ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsRationalPolyhedral σ)
    (hτ : IsFace τ σ) :
    ∃ m : Fin r → ℚ, ratToReal m ∈ dual σ ∧ ∀ u, u ∈ τ ↔ u ∈ σ ∧ ratToReal m ⬝ᵥ u = 0 := by
  classical
  obtain ⟨s, rfl⟩ := hσ
  obtain ⟨m, hm, hτ⟩ := hτ
  set t := s.filter fun w => m ⬝ᵥ toReal w = 0
  set z := ∑ w ∈ t, toReal w
  have hz : z ∈ cone s :=
    Submodule.sum_mem _ fun w hw => subset_cone (Finset.mem_filter.mp hw).1
  have hmz : m ⬝ᵥ z = 0 := by
    rw [dotProduct_sum]
    exact Finset.sum_eq_zero fun w hw => (Finset.mem_filter.mp hw).2
  have h : ∀ w, ∃ q : Fin r → ℚ, ratToReal q ∈ dual (cone s) ∧ ratToReal q ⬝ᵥ z = 0 ∧
      (w ∈ s → m ⬝ᵥ toReal w ≠ 0 → 0 < ratToReal q ⬝ᵥ toReal w) := by
    intro w
    by_cases hw : w ∈ s ∧ m ⬝ᵥ toReal w ≠ 0
    · have hexit : ∀ ε : ℝ, 0 < ε → z - ε • toReal w ∉ cone s := fun ε hε hmem => by
        have h1 := mem_dual.mp hm _ hmem
        have h2 : 0 < m ⬝ᵥ toReal w :=
          lt_of_le_of_ne (mem_dual.mp hm _ (subset_cone hw.1)) (Ne.symm hw.2)
        rw [dotProduct_sub, dotProduct_smul, hmz, smul_eq_mul] at h1
        nlinarith
      obtain ⟨q, hq, hqz, hqw⟩ := polyhedralSupportingFace r s z w hz hexit
      exact ⟨q, hq, hqz, fun _ _ => hqw⟩
    · have h0 : ratToReal (0 : Fin r → ℚ) = 0 := funext fun i => by
        show ((0 : Fin r → ℚ) i : ℝ) = 0
        simp
      refine ⟨0, mem_dual.mpr fun u _ => by rw [h0, zero_dotProduct], by rw [h0, zero_dotProduct],
        fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose q hq using h
  set m' := ∑ w ∈ s, q w
  have hdual : ratToReal m' ∈ dual (cone s) := mem_dual.mpr fun u hu => by
    rw [ratToReal_sum_dotProduct]
    exact Finset.sum_nonneg fun w _ => mem_dual.mp (hq w).1 u hu
  have hiff : ∀ w ∈ s, m ⬝ᵥ toReal w = 0 ↔ ratToReal m' ⬝ᵥ toReal w = 0 := by
    intro w hw
    rw [ratToReal_sum_dotProduct]
    constructor
    · intro h0
      have hwt : w ∈ t := Finset.mem_filter.mpr ⟨hw, h0⟩
      refine Finset.sum_eq_zero fun w' _ => ?_
      have h1 := (hq w').2.1
      rw [dotProduct_sum] at h1
      exact (Finset.sum_eq_zero_iff_of_nonneg fun w'' hw'' =>
        mem_dual.mp (hq w').1 _ (subset_cone (Finset.mem_filter.mp hw'').1)).mp h1 w hwt
    · intro h0
      by_contra hne
      have hpos := (hq w).2.2 hw hne
      have hle : ratToReal (q w) ⬝ᵥ toReal w ≤ ∑ w' ∈ s, ratToReal (q w') ⬝ᵥ toReal w :=
        Finset.single_le_sum (f := fun w' => ratToReal (q w') ⬝ᵥ toReal w)
          (fun w' _ => mem_dual.mp (hq w').1 _ (subset_cone hw)) hw
      linarith
  have hfilter : t = s.filter fun w => ratToReal m' ⬝ᵥ toReal w = 0 := Finset.filter_congr hiff
  refine ⟨m', hdual, fun u => ?_⟩
  rw [hτ u, ← mem_cone_filter hm, ← mem_cone_filter hdual]
  change u ∈ cone t ↔ _
  rw [hfilter]

section Fan

variable {F : Set (PointedCone ℝ (Fin r → ℝ))}

/-- In a fan, on a cone `σ` that contains `x = v ≠ 0` and `u`, the height is the largest `λ ≥ 0` with `u - λ x ∈ σ`. -/
lemma starHeight_spec_of_isFan (hF : IsFan F) {v : Fin r → ℤ} (hv : toReal v ≠ 0)
    {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hx : toReal v ∈ σ) {u : Fin r → ℝ}
    (hu : u ∈ σ) :
    u - starHeight F (toReal v) u • toReal v ∈ σ ∧
      ∀ a : ℝ, 0 ≤ a → u - a • toReal v ∈ σ → a ≤ starHeight F (toReal v) u := by
  obtain ⟨⟨s, rfl⟩, hpt⟩ := hF.2.1 σ hσ
  obtain ⟨b, hb, hbmem, hbmax⟩ := exists_greatest_of_pointed hpt hv hx hu
  have hgr : IsGreatest {a : ℝ | 0 ≤ a ∧ ∃ σ ∈ F, toReal v ∈ σ ∧ u ∈ σ ∧ u - a • toReal v ∈ σ}
      b := by
    refine ⟨⟨hb, _, hσ, hx, hu, hbmem⟩, ?_⟩
    rintro a ⟨ha, σ', hσ', hxσ', huσ', hmem⟩
    rcases sub_mem_of_fan hF hσ hσ' hu huσ' hxσ' ha hmem with h | ⟨-, h⟩
    · rw [h]
      exact hb
    · exact hbmax a ha h
  have heq : starHeight F (toReal v) u = b := hgr.csSup_eq
  rw [heq]
  exact ⟨hbmem, hbmax⟩

/-- For a face `τ` of a cone `σ ∈ F` that contains `x` but `x ∉ τ`, a rational form `g ≥ φ` on `σ` with equality exactly on `τ + ℝ≥0 x`, and vanishing exactly on `τ`. -/
lemma exists_height_functional_of_isFan (hF : IsFan F) {v : Fin r → ℤ} (hv : toReal v ≠ 0)
    {σ τ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F) (hx : toReal v ∈ σ) (hτ : IsFace τ σ)
    (hxτ : toReal v ∉ τ) :
    ∃ g : Fin r → ℚ, ∀ u ∈ σ, starHeight F (toReal v) u ≤ ratToReal g ⬝ᵥ u ∧
      (ratToReal g ⬝ᵥ u = starHeight F (toReal v) u ↔ u ∈ τ ⊔ PointedCone.hull ℝ {toReal v}) ∧
      (ratToReal g ⬝ᵥ u = 0 ↔ u ∈ τ) := by
  obtain ⟨f, hfd, hf⟩ := exists_rat_face_functional (hF.2.1 σ hσ).1 hτ
  set q : ℚ := f ⬝ᵥ toRat v
  have hq : ratToReal f ⬝ᵥ toReal v = q := ratToReal_dotProduct_toReal f v
  have hq0 : (0 : ℝ) < q := by
    rw [← hq]
    exact lt_of_le_of_ne (mem_dual.mp hfd _ hx) fun h => hxτ ((hf _).mpr ⟨hx, h.symm⟩)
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
  obtain ⟨h1, h2⟩ := starHeight_spec_of_isFan hF hv hσ hx hu
  have hle : starHeight F (toReal v) u ≤ ratToReal (q⁻¹ • f) ⬝ᵥ u := by
    have := mul_nonneg (inv_nonneg.mpr hq0.le) (mem_dual.mp hfd _ h1)
    rw [← hg, hgsub] at this
    linarith
  refine ⟨hle, ⟨fun heq => ?_, fun hmem => ?_⟩,
    (hg0 u).trans ⟨fun h => (hf u).mpr ⟨hu, h⟩, fun h => ((hf u).mp h).2⟩⟩
  · have hmem : u - starHeight F (toReal v) u • toReal v ∈ τ :=
      (hf _).mpr ⟨h1, (hg0 _).mp (by rw [hgsub, heq, sub_self])⟩
    exact mem_sup_hull.mpr ⟨_, hmem, _, starHeight_nonneg F _ u, (sub_add_cancel _ _).symm⟩
  · obtain ⟨y, hy, a, ha, rfl⟩ := mem_sup_hull.mp hmem
    have hya : ratToReal (q⁻¹ • f) ⬝ᵥ (y + a • toReal v) = a := by
      rw [dotProduct_add, dotProduct_smul, hgx, (hg0 y).mpr ((hf y).mp hy).2, smul_eq_mul,
        mul_one, zero_add]
    have hale : a ≤ starHeight F (toReal v) (y + a • toReal v) :=
      h2 a ha (by rw [add_sub_cancel_right]; exact hτ.le hy)
    rw [hya] at hle ⊢
    linarith

end Fan

end Toric

open Toric

/-- Theorem 6.5.3(1), with the support function: for a fan `F` and a primitive vector `v`, the height `starHeight F v` is a support function of the star subdivision `F^*(v)` over `F`. It vanishes on the cones of `F` that do not contain `v` (`Singularity.Toric.starHeight_eq_zero`). -/
theorem Toric.isSupportFunction_starHeight {r : ℕ} {F : Set (PointedCone ℝ (Fin r → ℝ))}
    {v : Fin r → ℤ} (hF : IsFan F) (hv : IsPrimitive v) :
    IsSupportFunction (starSubdivision F v) F (starHeight F (toReal v)) := by
  have hx0 := toReal_ne_zero hv
  refine ⟨fun u _ => starHeight_nonneg F _ u, ?_⟩
  intro σ hσ σ' hσ' hle
  have hfaceF : ∀ τ ∈ F, τ ≤ σ → IsFace τ σ := fun τ hτ h => by
    have := (hF.2.2.2 τ hτ σ hσ).2
    rwa [inf_eq_left.mpr h] at this
  by_cases hx : toReal v ∈ σ
  · rcases hσ' with ⟨hσ'F, hxσ'⟩ | ⟨τ, hτ, hxτ, -, rfl⟩
    · obtain ⟨g, hg⟩ := exists_height_functional_of_isFan hF hx0 hσ hx (hfaceF σ' hσ'F hle) hxσ'
      refine ⟨(2 : ℚ) • g, fun u hu => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hg u hu
      have h0 := starHeight_nonneg F (toReal v) u
      have e : ratToReal ((2 : ℚ) • g) ⬝ᵥ u = 2 * (ratToReal g ⬝ᵥ u) := by
        rw [ratToReal_smul_dotProduct]
        norm_num
      change starHeight F (toReal v) u ≤ ratToReal ((2 : ℚ) • g) ⬝ᵥ u ∧
        (ratToReal ((2 : ℚ) • g) ⬝ᵥ u = starHeight F (toReal v) u ↔ u ∈ σ')
      rw [e]
      refine ⟨by linarith, fun h => h3.mp (by linarith), fun h => ?_⟩
      have h4 := h2.mpr (Submodule.mem_sup_left h)
      have h5 := h3.mpr h
      linarith
    · obtain ⟨g, hg⟩ := exists_height_functional_of_isFan hF hx0 hσ hx
        (hfaceF τ hτ (le_trans le_sup_left hle)) hxτ
      exact ⟨g, fun u hu => ⟨(hg u hu).1, (hg u hu).2.1⟩⟩
  · rcases hσ' with ⟨hσ'F, -⟩ | ⟨τ, -, -, -, rfl⟩
    · obtain ⟨f, hfd, hf⟩ := exists_rat_face_functional (hF.2.1 σ hσ).1 (hfaceF σ' hσ'F hle)
      refine ⟨f, fun u hu => ?_⟩
      rw [starHeight_eq_zero hF hσ hx hu]
      exact ⟨mem_dual.mp hfd u hu, ⟨fun h => (hf u).mpr ⟨hu, h⟩, fun h => ((hf u).mp h).2⟩⟩
    · exact absurd (hle (Submodule.mem_sup_right (mem_hull_singleton_self _))) hx

/-- Theorem 6.5.3(1): for a fan `F` and a primitive vector `v ∈ |F|`, the star subdivision `F^*(v)` is projective over `F`. The support function is `starHeight F v` (`Singularity.Toric.isSupportFunction_starHeight`). -/
theorem starSubdivisionProjective : StarSubdivisionProjective := fun _ _ _ hF hv _ =>
  ⟨_, Toric.isSupportFunction_starHeight hF hv⟩

end Singularity
