/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.Valuation.Basic

/-!
# The Gauss norm of a power series is multiplicative

Definition 18.3.1 of Volume 10. Let `v` be a valuation of a field `K` with values in `ℝ≥0`, written multiplicatively as an absolute value. For `Λ > 0` and `h = Σ h_m t^m` in `K[[t]]`, the Gauss norm is `‖h‖_Λ = sup_m |h_m| Λ^m`. It is Mathlib's `PowerSeries.gaussNorm` for the function `a ↦ v a`, and the series with `‖h‖_Λ < ∞` are those with `PowerSeries.HasGaussNorm`.

## Main results

* `Singularity.PowerSeries.hasGaussNorm_mono`, `Singularity.PowerSeries.gaussNorm_mono`: a series with finite Gauss norm at `Λ` has finite Gauss norm at every `0 ≤ ρ ≤ Λ`, and `‖h‖_ρ ≤ ‖h‖_Λ`.
* `Singularity.PowerSeries.hasGaussNorm_mul`, `Singularity.PowerSeries.gaussNorm_mul_le`: property (i) of Definition 18.3.1, the series of finite Gauss norm are closed under products and the norm is submultiplicative.
* `Singularity.PowerSeries.exists_achieves`: for `0 < ρ < Λ` the supremum `‖h‖_ρ` of a nonzero `h` of finite norm at `Λ` is a maximum, reached at a least index.
* `Singularity.PowerSeries.gaussNorm_mul`: property (ii) of Definition 18.3.1, `‖h h'‖_Λ = ‖h‖_Λ ‖h'‖_Λ` for series of finite Gauss norm.

## The proof

The proof is the book's. For `0 < ρ < Λ` the terms `|h_m| ρ^m ≤ ‖h‖_Λ (ρ/Λ)^m` tend to `0`, so `‖h‖_ρ` is reached, at a least index `i₀`, and `‖h'‖_ρ` at a least index `j₀`. In the coefficient of `t^{i₀ + j₀}` in `h h'` the term `h_{i₀} h'_{j₀}` is strictly larger than every other term, so `‖h h'‖_ρ ≥ ‖h‖_ρ ‖h'‖_ρ`. Letting `ρ` tend to `Λ` term by term gives `‖h h'‖_Λ ≥ ‖h‖_Λ ‖h'‖_Λ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Filter Topology NNReal PowerSeries

namespace Singularity.PowerSeries

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

/-- If the terms `|f_m| Λ^m` are bounded, so are the terms `|f_m| ρ^m` for `0 ≤ ρ ≤ Λ`. -/
theorem hasGaussNorm_mono {Λ ρ : ℝ} {f : K⟦X⟧} (hf : HasGaussNorm (fun a => (v a : ℝ)) Λ f)
    (hρ : 0 ≤ ρ) (hle : ρ ≤ Λ) : HasGaussNorm (fun a => (v a : ℝ)) ρ f := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hle m) (NNReal.coe_nonneg _)).trans
    (hM ⟨m, rfl⟩)

/-- For `0 ≤ ρ ≤ Λ`, `‖f‖_ρ ≤ ‖f‖_Λ`. -/
theorem gaussNorm_mono {Λ ρ : ℝ} {f : K⟦X⟧} (hf : HasGaussNorm (fun a => (v a : ℝ)) Λ f)
    (hρ : 0 ≤ ρ) (hle : ρ ≤ Λ) :
    gaussNorm (fun a => (v a : ℝ)) ρ f ≤ gaussNorm (fun a => (v a : ℝ)) Λ f := by
  rw [gaussNorm_eq, gaussNorm_eq]
  exact ciSup_mono hf fun m =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hle m) (NNReal.coe_nonneg _)

/-- Each term `|(fg)_n| Λ^n` of a product is at most `‖f‖_Λ ‖g‖_Λ`. -/
theorem le_gaussNorm_mul_gaussNorm {Λ : ℝ} (hΛ : 0 ≤ Λ) {f g : K⟦X⟧}
    (hf : HasGaussNorm (fun a => (v a : ℝ)) Λ f) (hg : HasGaussNorm (fun a => (v a : ℝ)) Λ g)
    (n : ℕ) :
    (v (coeff n (f * g)) : ℝ) * Λ ^ n ≤
      gaussNorm (fun a => (v a : ℝ)) Λ f * gaussNorm (fun a => (v a : ℝ)) Λ g := by
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup (Finset.antidiagonal n) ⟨(0, n), by simp⟩
    fun p => v (coeff p.1 f * coeff p.2 g)
  have hle : v (coeff n (f * g)) ≤ v (coeff p.1 f) * v (coeff p.2 g) := by
    rw [coeff_mul, ← map_mul, ← hpmax]
    exact v.map_sum_le fun q hq => Finset.le_sup (f := fun p => v (coeff p.1 f * coeff p.2 g)) hq
  calc (v (coeff n (f * g)) : ℝ) * Λ ^ n
      = (v (coeff n (f * g)) : ℝ) * (Λ ^ p.1 * Λ ^ p.2) := by
        rw [← pow_add, Finset.mem_antidiagonal.1 hp]
    _ ≤ ((v (coeff p.1 f) : ℝ) * v (coeff p.2 g)) * (Λ ^ p.1 * Λ ^ p.2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
          (mul_nonneg (pow_nonneg hΛ _) (pow_nonneg hΛ _))
    _ = ((v (coeff p.1 f) : ℝ) * Λ ^ p.1) * ((v (coeff p.2 g) : ℝ) * Λ ^ p.2) := by ring
    _ ≤ _ := mul_le_mul (le_gaussNorm _ _ _ hf _) (le_gaussNorm _ _ _ hg _)
        (mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hΛ _))
        (gaussNorm_nonneg _ _ _ fun _ => NNReal.coe_nonneg _)

/-- Definition 18.3.1(i): the series of finite Gauss norm are closed under products. -/
theorem hasGaussNorm_mul {Λ : ℝ} (hΛ : 0 ≤ Λ) {f g : K⟦X⟧}
    (hf : HasGaussNorm (fun a => (v a : ℝ)) Λ f) (hg : HasGaussNorm (fun a => (v a : ℝ)) Λ g) :
    HasGaussNorm (fun a => (v a : ℝ)) Λ (f * g) := by
  refine ⟨gaussNorm (fun a => (v a : ℝ)) Λ f * gaussNorm (fun a => (v a : ℝ)) Λ g, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_gaussNorm_mul_gaussNorm v hΛ hf hg n

/-- Definition 18.3.1(i): the Gauss norm is submultiplicative, `‖fg‖_Λ ≤ ‖f‖_Λ ‖g‖_Λ`. -/
theorem gaussNorm_mul_le {Λ : ℝ} (hΛ : 0 ≤ Λ) {f g : K⟦X⟧}
    (hf : HasGaussNorm (fun a => (v a : ℝ)) Λ f) (hg : HasGaussNorm (fun a => (v a : ℝ)) Λ g) :
    gaussNorm (fun a => (v a : ℝ)) Λ (f * g) ≤
      gaussNorm (fun a => (v a : ℝ)) Λ f * gaussNorm (fun a => (v a : ℝ)) Λ g := by
  rw [gaussNorm_eq _ _ (f * g)]
  exact ciSup_le (le_gaussNorm_mul_gaussNorm v hΛ hf hg)

/-- For `0 < ρ < Λ` and a nonzero `f` of finite Gauss norm at `Λ`, the supremum `‖f‖_ρ` is reached, and there is a least index `i` reaching it. -/
theorem exists_achieves {Λ ρ : ℝ} {f : K⟦X⟧} (hf : HasGaussNorm (fun a => (v a : ℝ)) Λ f)
    (hf0 : f ≠ 0) (hρ : 0 < ρ) (hρΛ : ρ < Λ) :
    ∃ i, (v (coeff i f) : ℝ) * ρ ^ i = gaussNorm (fun a => (v a : ℝ)) ρ f ∧
      ∀ j < i, (v (coeff j f) : ℝ) * ρ ^ j < gaussNorm (fun a => (v a : ℝ)) ρ f := by
  classical
  set t : ℕ → ℝ := fun m => (v (coeff m f) : ℝ) * ρ ^ m with ht
  have hΛ : 0 < Λ := hρ.trans hρΛ
  have hbdρ := hasGaussNorm_mono v hf hρ.le hρΛ.le
  obtain ⟨n, hn⟩ : ∃ n, coeff n f ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (PowerSeries.ext fun n => by simp [h n])
  have ha : 0 < t n := mul_pos (NNReal.coe_pos.2 (v.pos_iff.2 hn)) (pow_pos hρ n)
  set M := gaussNorm (fun a => (v a : ℝ)) Λ f
  have hbound (m : ℕ) : t m ≤ M * (ρ / Λ) ^ m := by
    have hm := le_gaussNorm _ _ _ hf m
    calc t m = ((v (coeff m f) : ℝ) * Λ ^ m) * (ρ / Λ) ^ m := by
          simp only [t]
          rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m hΛ.ne')]
      _ ≤ M * (ρ / Λ) ^ m := mul_le_mul_of_nonneg_right hm (pow_nonneg (div_nonneg hρ.le hΛ.le) m)
  have htend : Tendsto (fun m : ℕ => M * (ρ / Λ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ.le hΛ.le)
      ((div_lt_one hΛ).2 hρΛ)).const_mul M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds ha))
  obtain ⟨k, -, hkmax⟩ := Finset.exists_max_image (Finset.range (max N (n + 1))) t
    ⟨n, by simp⟩
  have hall (m : ℕ) : t m ≤ t k := by
    by_cases hm : m < max N (n + 1)
    · exact hkmax m (Finset.mem_range.2 hm)
    · exact ((hbound m).trans (hN m (le_of_max_le_left (not_lt.1 hm))).le).trans
        (hkmax n (Finset.mem_range.2 (lt_max_of_lt_right n.lt_succ_self)))
  have hsup : gaussNorm (fun a => (v a : ℝ)) ρ f = t k := by
    rw [gaussNorm_eq]
    exact le_antisymm (ciSup_le hall) (le_ciSup hbdρ k)
  have hex : ∃ i, t i = t k := ⟨k, rfl⟩
  refine ⟨Nat.find hex, by rw [hsup]; exact Nat.find_spec hex, fun j hj => ?_⟩
  rw [hsup]
  exact (hall j).lt_of_ne (Nat.find_min hex hj)

/-- For `0 < ρ < Λ` and nonzero `f`, `g` of finite Gauss norm at `Λ`, `‖f‖_ρ ‖g‖_ρ ≤ ‖fg‖_ρ`: the product of the terms at the least indices reaching the norms dominates its coefficient. -/
theorem gaussNorm_mul_le_gaussNorm_of_lt {Λ ρ : ℝ} {f g : K⟦X⟧}
    (hf : HasGaussNorm (fun a => (v a : ℝ)) Λ f) (hg : HasGaussNorm (fun a => (v a : ℝ)) Λ g)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hρ : 0 < ρ) (hρΛ : ρ < Λ) :
    gaussNorm (fun a => (v a : ℝ)) ρ f * gaussNorm (fun a => (v a : ℝ)) ρ g ≤
      gaussNorm (fun a => (v a : ℝ)) ρ (f * g) := by
  classical
  obtain ⟨i, hi, hilt⟩ := exists_achieves v hf hf0 hρ hρΛ
  obtain ⟨j, hj, hjlt⟩ := exists_achieves v hg hg0 hρ hρΛ
  have hbf := hasGaussNorm_mono v hf hρ.le hρΛ.le
  have hbg := hasGaussNorm_mono v hg hρ.le hρΛ.le
  have hfg := hasGaussNorm_mul v hρ.le hbf hbg
  have hpos {h : K⟦X⟧} (hb : HasGaussNorm (fun a => (v a : ℝ)) ρ h) (h0 : h ≠ 0) :
      0 < gaussNorm (fun a => (v a : ℝ)) ρ h :=
    lt_of_le_of_ne (gaussNorm_nonneg _ _ _ fun _ => NNReal.coe_nonneg _) (Ne.symm
      ((gaussNorm_eq_zero_iff _ _ _ (by simp) (fun _ => NNReal.coe_nonneg _)
        (fun x hx => v.zero_iff.1 (NNReal.coe_eq_zero.1 hx)) hρ hb).not.2 h0))
  have hNf := hpos hbf hf0
  have hNg := hpos hbg hg0
  have hdom : ∀ q ∈ Finset.antidiagonal (i + j) \ {(i, j)},
      v (coeff q.1 f * coeff q.2 g) < v (coeff i f * coeff j g) := by
    intro q hq
    obtain ⟨hq, hne⟩ := Finset.mem_sdiff.1 hq
    rw [Finset.mem_singleton] at hne
    have hq' : q.1 + q.2 = i + j := Finset.mem_antidiagonal.1 hq
    have key : ((v (coeff q.1 f) : ℝ) * ρ ^ q.1) * ((v (coeff q.2 g) : ℝ) * ρ ^ q.2) <
        ((v (coeff i f) : ℝ) * ρ ^ i) * ((v (coeff j g) : ℝ) * ρ ^ j) := by
      rw [hi, hj]
      rcases lt_or_ge q.1 i with h1 | h1
      · rw [mul_comm, mul_comm (gaussNorm _ _ f)]
        exact mul_lt_mul' (le_gaussNorm _ _ _ hbg _) (hilt _ h1)
          (mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)) hNg
      · have h2 : q.2 < j := by
          by_contra h2
          exact hne (Prod.ext (show q.1 = i by omega) (show q.2 = j by omega))
        exact mul_lt_mul' (le_gaussNorm _ _ _ hbf _) (hjlt _ h2)
          (mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)) hNf
    have hlt : ((v (coeff q.1 f) : ℝ) * v (coeff q.2 g)) * ρ ^ (i + j) <
        ((v (coeff i f) : ℝ) * v (coeff j g)) * ρ ^ (i + j) :=
      calc ((v (coeff q.1 f) : ℝ) * v (coeff q.2 g)) * ρ ^ (i + j)
          = ((v (coeff q.1 f) : ℝ) * ρ ^ q.1) * ((v (coeff q.2 g) : ℝ) * ρ ^ q.2) := by
            rw [← hq', pow_add]
            ring
        _ < _ := key
        _ = _ := by
            rw [pow_add]
            ring
    rw [map_mul, map_mul]
    exact_mod_cast lt_of_mul_lt_mul_right hlt (pow_nonneg hρ.le _)
  have hval : v (coeff (i + j) (f * g)) = v (coeff i f * coeff j g) := by
    rw [coeff_mul]
    exact v.map_sum_eq_of_lt (f := fun q => coeff q.1 f * coeff q.2 g)
      (Finset.mem_antidiagonal.2 rfl) hdom
  calc gaussNorm (fun a => (v a : ℝ)) ρ f * gaussNorm (fun a => (v a : ℝ)) ρ g
      = ((v (coeff i f) : ℝ) * ρ ^ i) * ((v (coeff j g) : ℝ) * ρ ^ j) := by rw [hi, hj]
    _ = (v (coeff (i + j) (f * g)) : ℝ) * ρ ^ (i + j) := by
        rw [hval, map_mul, NNReal.coe_mul, pow_add]
        ring
    _ ≤ _ := le_gaussNorm _ _ _ hfg _

/-- **Definition 18.3.1(ii).** The Gauss norm is multiplicative on series of finite Gauss norm: `‖fg‖_Λ = ‖f‖_Λ ‖g‖_Λ`. -/
theorem gaussNorm_mul {Λ : ℝ} (hΛ : 0 < Λ) {f g : K⟦X⟧}
    (hf : HasGaussNorm (fun a => (v a : ℝ)) Λ f) (hg : HasGaussNorm (fun a => (v a : ℝ)) Λ g) :
    gaussNorm (fun a => (v a : ℝ)) Λ (f * g) =
      gaussNorm (fun a => (v a : ℝ)) Λ f * gaussNorm (fun a => (v a : ℝ)) Λ g := by
  refine le_antisymm (gaussNorm_mul_le v hΛ.le hf hg) ?_
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [zero_mul, gaussNorm_zero _ _ (by simp), zero_mul]
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [mul_zero, gaussNorm_zero _ _ (by simp), mul_zero]
  have hfg := hasGaussNorm_mul v hΛ.le hf hg
  have hnn (h : K⟦X⟧) (m : ℕ) : 0 ≤ (v (coeff m h) : ℝ) * Λ ^ m :=
    mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hΛ.le _)
  rw [gaussNorm_eq _ _ f, gaussNorm_eq _ _ g,
    Real.iSup_mul_of_nonneg (Real.iSup_nonneg fun m => hnn g m)]
  refine ciSup_le fun i => ?_
  rw [Real.mul_iSup_of_nonneg (hnn f i)]
  refine ciSup_le fun j => ?_
  have hle : ∀ ρ ∈ Set.Ioo 0 Λ, (v (coeff i f) : ℝ) * ρ ^ i * ((v (coeff j g) : ℝ) * ρ ^ j) ≤
      gaussNorm (fun a => (v a : ℝ)) Λ (f * g) := fun ρ ⟨hρ, hρΛ⟩ =>
    (mul_le_mul (le_gaussNorm _ _ _ (hasGaussNorm_mono v hf hρ.le hρΛ.le) i)
      (le_gaussNorm _ _ _ (hasGaussNorm_mono v hg hρ.le hρΛ.le) j)
      (mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _))
      (gaussNorm_nonneg _ _ _ fun _ => NNReal.coe_nonneg _)).trans
      ((gaussNorm_mul_le_gaussNorm_of_lt v hf hg hf0 hg0 hρ hρΛ).trans
        (gaussNorm_mono v hfg hρ.le hρΛ.le))
  have htend : Tendsto (fun ρ : ℝ => (v (coeff i f) : ℝ) * ρ ^ i * ((v (coeff j g) : ℝ) * ρ ^ j))
      (𝓝[<] Λ) (𝓝 ((v (coeff i f) : ℝ) * Λ ^ i * ((v (coeff j g) : ℝ) * Λ ^ j))) :=
    ((by fun_prop : Continuous fun ρ : ℝ =>
      (v (coeff i f) : ℝ) * ρ ^ i * ((v (coeff j g) : ℝ) * ρ ^ j)).tendsto Λ).mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto htend (Filter.mem_of_superset (Ioo_mem_nhdsLT hΛ) hle)

end Singularity.PowerSeries
