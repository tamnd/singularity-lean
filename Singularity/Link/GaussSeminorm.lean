/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Singularity.Link.IdealNormIntegral

/-!
# Gauss seminorms along a ring map to power series

This file is part 5 of item PC.4s.3c of the route change for Statement P on issue #1432. Let `v` be a multiplicative seminorm on a commutative ring `R` bounded by `1`, and let `Θ : R → R⟦T⟧` be a ring map. For `0 < r < 1`, the function `σ(x) = sup_m v(Θ_m(x)) r^m` is again a multiplicative seminorm bounded by `1` (`Singularity.flowGaussSeminorm`). This gives a test for the integral closure: if `Θ` sends `I` to series with coefficients in the integral closure `Ī` of `I`, and membership in `Ī` is tested by a family of seminorms `w ≤ 1`, then `Θ` sends `Ī` to series with coefficients in `Ī`.

## The proof

The Gauss norm is multiplicative (`Singularity.gaussNorm_mul_of_le_one`). Since `v ≤ 1` and `r < 1`, the terms `v(f_m) r^m` tend to `0`, so the supremum is attained, and there is a least index `i` where it is attained. If `i` and `j` are the least indices for `f` and `g`, then in the coefficient `∑_{a + b = i + j} f_a g_b` of `f g`, the term `f_i g_j` is strictly larger than the others, so the value of the coefficient is `v(f_i) v(g_j)`, since `v` is nonarchimedean.

For the test, let `x ∈ Ī` and `w` in the family. The seminorm `σ` built from `w` and `r` has `σ(x) ≤ |I|_σ` (Proposition 7.1.6(3) for `σ`), and `|I|_σ ≤ |I|_w` since every coefficient of `Θ(t)` for `t ∈ I` lies in `Ī`, where `w` is at most `|I|_w`. So `w(Θ_m(x)) r^m ≤ |I|_w` for all `r < 1`, hence `w(Θ_m(x)) ≤ |I|_w`, and `Θ_m(x) ∈ Ī` by the test.

## Main results

* `Singularity.gaussNorm_mul_of_le_one`: the Gauss norm of a multiplicative seminorm bounded by `1`, with radius `0 < r < 1`, is multiplicative.
* `Singularity.flowGaussSeminorm`: the seminorm `x ↦ sup_m v(Θ_m(x)) r^m`.
* `Singularity.coeff_mem_integralClosurePow_of_forall`: a ring map to power series that sends `I` into series with coefficients in `Ī` sends `Ī` into series with coefficients in `Ī`, if membership in `Ī` is tested by seminorms bounded by `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries

namespace Singularity

variable {R : Type*} [CommRing R] {v : MulRingSeminorm R} {r : ℝ}

/-- The terms of the Gauss norm of a seminorm bounded by `1`, with radius `0 ≤ r ≤ 1`, are bounded by `1`. -/
theorem hasGaussNorm_of_le_one (hv : ∀ x, v x ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : PowerSeries R) : HasGaussNorm v r f :=
  ⟨1, by rintro _ ⟨i, rfl⟩; exact (mul_le_of_le_one_left (pow_nonneg hr0 i) (hv _)).trans (pow_le_one₀ hr0 hr1)⟩

theorem gaussNorm_le_one (hv : ∀ x, v x ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : PowerSeries R) :
    gaussNorm v r f ≤ 1 := by
  rw [gaussNorm_eq]
  exact ciSup_le fun i =>
    (mul_le_of_le_one_left (pow_nonneg hr0 i) (hv _)).trans (pow_le_one₀ hr0 hr1)

/-- The Gauss norm of a seminorm bounded by `1`, with radius `0 ≤ r < 1`, is attained: the terms `v(f_i) r^i` are at most `r^i`, which tends to `0`. -/
theorem exists_eq_gaussNorm_of_le_one (hv : ∀ x, v x ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : PowerSeries R) : ∃ i, v (coeff i f) * r ^ i = gaussNorm v r f := by
  have hbd := hasGaussNorm_of_le_one hv hr0 hr1.le f
  have hS0 := gaussNorm_nonneg (v : R → ℝ) r f (apply_nonneg v)
  rcases hS0.eq_or_lt with hS | hS
  · exact ⟨0, le_antisymm (hS ▸ le_gaussNorm _ _ f hbd 0)
      (hS ▸ mul_nonneg (apply_nonneg v _) (pow_nonneg hr0 0))⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hS hr1
  obtain ⟨i, -, hi⟩ := (Finset.range (N + 1)).exists_mem_eq_sup' ⟨0, by simp⟩
    fun i => v (coeff i f) * r ^ i
  refine ⟨i, le_antisymm (le_gaussNorm _ _ f hbd i) ?_⟩
  by_contra hlt
  push Not at hlt
  have hle : gaussNorm v r f ≤ max (v (coeff i f) * r ^ i) (r ^ N) := by
    rw [gaussNorm_eq]
    refine ciSup_le fun m => ?_
    rcases le_or_gt m N with hm | hm
    · exact le_max_of_le_left (hi ▸ Finset.le_sup' (fun i => v (coeff i f) * r ^ i)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
    · exact le_max_of_le_right ((mul_le_of_le_one_left (pow_nonneg hr0 m) (hv _)).trans
        (pow_le_pow_of_le_one hr0 hr1.le hm.le))
  exact (max_lt hlt hN).not_ge hle

/-- The least index where the Gauss norm is attained: the terms before it are strictly smaller. -/
theorem exists_least_eq_gaussNorm_of_le_one (hv : ∀ x, v x ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : PowerSeries R) : ∃ i, v (coeff i f) * r ^ i = gaussNorm v r f ∧
      ∀ m < i, v (coeff m f) * r ^ m < gaussNorm v r f := by
  classical
  have h := exists_eq_gaussNorm_of_le_one hv hr0 hr1 f
  refine ⟨Nat.find h, Nat.find_spec h, fun m hm => ?_⟩
  exact (le_gaussNorm _ _ f (hasGaussNorm_of_le_one hv hr0 hr1.le f) m).lt_of_ne
    (Nat.find_min h hm)

/-- **The Gauss norm is multiplicative.** For a multiplicative seminorm `v` bounded by `1` and `0 < r < 1`, the Gauss norm of `f g` is the product of the Gauss norms. Let `i` and `j` be the least indices where the norms of `f` and `g` are attained. In the coefficient of `f g` of index `i + j`, the term `f_i g_j` has value larger than every other term, so it has the value of the coefficient. -/
theorem gaussNorm_mul_of_le_one (hv : ∀ x, v x ≤ 1) (hr0 : 0 < r) (hr1 : r < 1)
    (f g : PowerSeries R) :
    gaussNorm v r (f * g) = gaussNorm v r f * gaussNorm v r g := by
  have hna : IsNonarchimedean (v : R → ℝ) := seminorm_add_le_max v hv
  have hb := fun f => hasGaussNorm_of_le_one hv hr0.le hr1.le f
  refine le_antisymm (MvPowerSeries.gaussNorm_mul_le _ _ f g (fun _ => hr0.le) (apply_nonneg v)
    (fun a b => (map_mul v a b).le) hna (map_zero v) (hb f).hasMvGaussNorm
    (hb g).hasMvGaussNorm) ?_
  obtain ⟨i, hi, hi'⟩ := exists_least_eq_gaussNorm_of_le_one hv hr0.le hr1 f
  obtain ⟨j, hj, hj'⟩ := exists_least_eq_gaussNorm_of_le_one hv hr0.le hr1 g
  have ha := gaussNorm_nonneg (v : R → ℝ) r f (apply_nonneg v)
  have hb0 := gaussNorm_nonneg (v : R → ℝ) r g (apply_nonneg v)
  rcases ha.eq_or_lt with ha0 | ha0
  · rw [← ha0, zero_mul]
    exact gaussNorm_nonneg _ _ _ (apply_nonneg v)
  rcases hb0.eq_or_lt with hb00 | hb00
  · rw [← hb00, mul_zero]
    exact gaussNorm_nonneg _ _ _ (apply_nonneg v)
  have hrij : 0 < r ^ (i + j) := pow_pos hr0 _
  have hval : ∀ p ∈ Finset.antidiagonal (i + j),
      v (coeff p.1 f * coeff p.2 g) * r ^ (i + j) =
        (v (coeff p.1 f) * r ^ p.1) * (v (coeff p.2 g) * r ^ p.2) := by
    intro p hp
    rw [← Finset.mem_antidiagonal.1 hp, map_mul, pow_add]
    ring
  have hdom : ∀ p ∈ Finset.antidiagonal (i + j), p ≠ (i, j) →
      v (coeff p.1 f * coeff p.2 g) < v (coeff (i, j).1 f * coeff (i, j).2 g) := by
    intro p hp hne
    refine lt_of_mul_lt_mul_right ?_ hrij.le
    rw [hval p hp, hval (i, j) (Finset.mem_antidiagonal.2 rfl), hi, hj]
    have hp' := Finset.mem_antidiagonal.1 hp
    have hf1 := le_gaussNorm _ _ f (hb f) p.1
    have hg1 := le_gaussNorm _ _ g (hb g) p.2
    have hf0 := mul_nonneg (apply_nonneg v (coeff p.1 f)) (pow_nonneg hr0.le p.1)
    have hg0 := mul_nonneg (apply_nonneg v (coeff p.2 g)) (pow_nonneg hr0.le p.2)
    rcases lt_or_ge p.1 i with h1 | h1
    · exact (mul_le_mul_of_nonneg_left hg1 hf0).trans_lt (mul_lt_mul_of_pos_right (hi' _ h1) hb00)
    · have h2 : p.2 < j := by
        rcases h1.eq_or_lt with h | h
        · exact absurd (Prod.ext h.symm (by omega)) hne
        · omega
      exact (mul_le_mul_of_nonneg_right hf1 hg0).trans_lt (mul_lt_mul_of_pos_left (hj' _ h2) ha0)
  have hcoeff : v (coeff (i + j) (f * g)) = v (coeff i f * coeff j g) := by
    rw [coeff_mul]
    exact hna.apply_sum_eq_of_lt (fun p => coeff p.1 f * coeff p.2 g) (map_neg_eq_map v)
      (k := (i, j)) (Finset.mem_antidiagonal.2 rfl) hdom
  calc gaussNorm v r f * gaussNorm v r g = v (coeff (i + j) (f * g)) * r ^ (i + j) := by
        rw [hcoeff, hval (i, j) (Finset.mem_antidiagonal.2 rfl), hi, hj]
    _ ≤ gaussNorm v r (f * g) := le_gaussNorm _ _ _ (hb _) _

/-- The multiplicative seminorm `x ↦ sup_m v(Θ_m(x)) r^m` for a ring map `Θ : R → R⟦T⟧`, a multiplicative seminorm `v` bounded by `1` and `0 < r < 1`. -/
noncomputable def flowGaussSeminorm (v : MulRingSeminorm R) (hv : ∀ x, v x ≤ 1) (hr0 : 0 < r)
    (hr1 : r < 1) (Θ : R →+* PowerSeries R) : MulRingSeminorm R where
  toFun x := gaussNorm v r (Θ x)
  map_zero' := by rw [map_zero]; exact gaussNorm_zero _ _ (map_zero v)
  add_le' x y := by
    rw [map_add]
    exact (gaussNorm_add_le_max _ _ _ _ hr0.le (apply_nonneg v) (seminorm_add_le_max v hv)
      (hasGaussNorm_of_le_one hv hr0.le hr1.le _) (hasGaussNorm_of_le_one hv hr0.le hr1.le _)).trans
      (max_le_add_of_nonneg (gaussNorm_nonneg _ _ _ (apply_nonneg v))
        (gaussNorm_nonneg _ _ _ (apply_nonneg v)))
  neg' x := by
    rw [map_neg]
    exact MvPowerSeries.gaussNorm_neg _ _ (map_neg_eq_map v) _
  map_one' := by
    rw [map_one]
    refine le_antisymm (gaussNorm_le_one hv hr0.le hr1.le 1) ?_
    have h := le_gaussNorm (v : R → ℝ) r 1 (hasGaussNorm_of_le_one hv hr0.le hr1.le 1) 0
    rwa [coeff_zero_eq_constantCoeff_apply, map_one, map_one, pow_zero, mul_one] at h
  map_mul' x y := by
    rw [map_mul]
    exact gaussNorm_mul_of_le_one hv hr0 hr1 _ _

theorem flowGaussSeminorm_apply (hv : ∀ x, v x ≤ 1) (hr0 : 0 < r) (hr1 : r < 1)
    (Θ : R →+* PowerSeries R) (x : R) :
    flowGaussSeminorm v hv hr0 hr1 Θ x = gaussNorm v r (Θ x) :=
  rfl

theorem flowGaussSeminorm_le_one (hv : ∀ x, v x ≤ 1) (hr0 : 0 < r) (hr1 : r < 1)
    (Θ : R →+* PowerSeries R) (x : R) : flowGaussSeminorm v hv hr0 hr1 Θ x ≤ 1 :=
  gaussNorm_le_one hv hr0.le hr1.le _

/-- **Ring maps to power series preserve the integral closure** (item PC.4s.3c). Let `Θ : R → R⟦T⟧` be a ring map that sends every element of `I` to a series with coefficients in the integral closure `Ī` of `I`, and let `W` be a family of multiplicative seminorms bounded by `1` that tests membership in `Ī`: an element `y` with `w(y) ≤ |I|_w` for all `w ∈ W` lies in `Ī`. Then `Θ` sends every element of `Ī` to a series with coefficients in `Ī`. For `w ∈ W` and `0 < r < 1`, the seminorm `σ(x) = sup_m w(Θ_m(x)) r^m` has `σ(x) ≤ |I|_σ ≤ |I|_w`, so `w(Θ_m(x)) r^m ≤ |I|_w`; let `r` tend to `1`. -/
theorem coeff_mem_integralClosurePow_of_forall {Θ : R →+* PowerSeries R} {I : Ideal R}
    (W : Set (MulRingSeminorm R)) (hW : ∀ w ∈ W, ∀ x, w x ≤ 1)
    (htest : ∀ y, (∀ w ∈ W, w y ≤ seminormIdeal w I) → y ∈ Algebra.integralClosurePow I 1)
    (hI : ∀ t ∈ I, ∀ m, coeff m (Θ t) ∈ Algebra.integralClosurePow I 1)
    {x : R} (hx : x ∈ Algebra.integralClosurePow I 1) (m : ℕ) :
    coeff m (Θ x) ∈ Algebra.integralClosurePow I 1 := by
  refine htest _ fun w hw => ?_
  have hw1 := hW w hw
  have hlim : Filter.Tendsto (fun r : ℝ => w (coeff m (Θ x)) * r ^ m) (nhdsWithin 1 (Set.Iio 1))
      (nhds (w (coeff m (Θ x)))) := by
    have h : Filter.Tendsto (fun r : ℝ => w (coeff m (Θ x)) * r ^ m) (nhds 1)
        (nhds (w (coeff m (Θ x)) * 1 ^ m)) :=
      (continuous_const.mul (continuous_pow m)).tendsto 1
    rw [one_pow, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  let σ := flowGaussSeminorm w hw1 hr.1 hr.2 Θ
  have hσ1 : ∀ y, σ y ≤ 1 := flowGaussSeminorm_le_one hw1 hr.1 hr.2 Θ
  have hσx : σ x ≤ seminormIdeal σ I := by
    simpa using seminorm_le_seminormIdeal_pow_of_mem_integralClosurePow hσ1 hx
  have hσI : seminormIdeal σ I ≤ seminormIdeal w I := by
    refine seminormIdeal_le fun t ht => ?_
    rw [flowGaussSeminorm_apply, gaussNorm_eq]
    refine ciSup_le fun i => ?_
    have h := seminorm_le_seminormIdeal_pow_of_mem_integralClosurePow hw1 (hI t ht i)
    rw [pow_one] at h
    exact (mul_le_of_le_one_right (apply_nonneg w _) (pow_le_one₀ hr.1.le hr.2.le)).trans h
  exact (le_gaussNorm _ _ _ (hasGaussNorm_of_le_one hw1 hr.1.le hr.2.le _) m).trans
    (hσx.trans hσI)

end Singularity
