/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.IdealNorm
import Singularity.Surface.Examples.DFourOneIrreducible

/-!
# The link of `z^2 + x^3 + y^3 = 0` in characteristic 2

Handbook: Volume 10, Example 2.5.1, Steps 3 and 4.

Let `X = V(f)` with `f = z^2 + x^3 + y^3` over a field of characteristic 2 that contains a primitive cube root of unity `ω`, and let `𝔪 = (x, y, z)`. A point `w` of the link `L(X, 𝔪)` is a multiplicative seminorm bounded by `1` with `max(|x|_w, |y|_w, |z|_w) = e^{-1}`. This file proves the inequalities of Steps 3 and 4 for any such seminorm `v` on a commutative ring in which `2 = 0`, `ω^2 + ω + 1 = 0` and `z^2 = x^3 + y^3`, with the hypotheses written out.

Step 3 shows that `max(|x|, |y|) = e^{-1}` and `|z| ≤ e^{-3/2}`, and studies the sets `U_j = {w : |y + ω^j x|_w < e^{-1}}` for `j = 0, 1, 2`. On `U_j`, `|x| = |y| = e^{-1}`. The `U_j` are pairwise disjoint, since `ω^i - ω^j` is a unit for `i ≠ j`. The complement `C` of their union is `{w : |z|_w = e^{-3/2}}`, because `x^3 + y^3 = (y + x)(y + ω x)(y + ω^2 x)` and each factor has norm at most `e^{-1}`.

Step 4 looks at chart 1 of `X_1 = Bl_𝔪 X`, with `y = x y_1` and `z = x z_1`. At a point with `|x| = e^{-1}`, `|z_1| ≤ e^{-1/2}`, and the centre is `q_j = (0, ω^j, 0)` exactly when `|y_1 + ω^j| < 1`, that is, when `w ∈ U_j`.

## Main results

* `Singularity.DFourOneIdeal.max_eq_and_le_of_link`: Step 3, `max(|x|, |y|) = e^{-1}` and `|z| ≤ e^{-3/2}`.
* `Singularity.DFourOneIdeal.eq_of_lt_of_link`: Step 3, on `U_j`, `|x| = |y| = e^{-1}`.
* `Singularity.DFourOneIdeal.not_lt_and_lt_of_link`: Step 3, the sets `U_j` are pairwise disjoint.
* `Singularity.DFourOneIdeal.forall_not_lt_iff_of_link`: Step 3, the complement of `U_0 ∪ U_1 ∪ U_2` is `{|z| = e^{-3/2}}`, and `Singularity.DFourOneIdeal.seminorm_cube_add_cube_iff_of_link` says this is `{|x^3 + y^3| = e^{-3}}`.
* `Singularity.DFourOneIdeal.lt_one_iff_of_chart` and `Singularity.DFourOneIdeal.le_of_chart`: Step 4, on chart 1, `|y + ω^j x| < e^{-1}` if and only if `|y_1 + ω^j| < 1`, and `|z_1| ≤ e^{-1/2}`.

## What is not proved

The sets are formed in the link `L(X, π)` of the scheme `X = Spec A` in `Singularity.Surface.Examples.DFourOneLinkTopology`, which proves that `U_j` is open and `C` is closed. The centres `q_j` of Step 4 are formed on the scheme `X_1` in `Singularity.Surface.Examples.DFourOneLinkCentre`, which proves that the reduction of `w` on `X_1` is `q_j` exactly when `w ∈ U_j`.
-/

namespace Singularity.DFourOneIdeal

section Seminorm

variable {R : Type*} [CommRing R] {v : MulRingSeminorm R}

/-- The strict ultrametric inequality: `v(a + b) = v b` when `v a < v b`, for a multiplicative seminorm bounded by `1`. -/
theorem seminorm_add_eq_of_lt (hv : ∀ a, v a ≤ 1) {a b : R} (h : v a < v b) : v (a + b) = v b := by
  refine le_antisymm ((seminorm_add_le_max v hv a b).trans (max_le h.le le_rfl))
    (not_lt.1 fun hc => ?_)
  have h1 := seminorm_add_le_max v hv (a + b) (-a)
  rw [add_neg_cancel_comm, map_neg_eq_map] at h1
  exact lt_irrefl _ (h1.trans_lt (max_lt hc h))

/-- The ultrametric inequality for a difference. -/
theorem seminorm_sub_le_max (hv : ∀ a, v a ≤ 1) (a b : R) : v (a - b) ≤ max (v a) (v b) := by
  rw [sub_eq_add_neg, ← map_neg_eq_map v b]
  exact seminorm_add_le_max v hv a (-b)

/-- A multiplicative seminorm bounded by `1` has value `1` at an element with an inverse. -/
theorem seminorm_eq_one_of_mul_eq_one (hv : ∀ a, v a ≤ 1) {a b : R} (h : a * b = 1) : v a = 1 := by
  have h1 : v a * v b = 1 := by rw [← map_mul, h, map_one]
  refine le_antisymm (hv a) ?_
  calc 1 = v a * v b := h1.symm
    _ ≤ v a * 1 := mul_le_mul_of_nonneg_left (hv b) (apply_nonneg v a)
    _ = v a := mul_one _

/-- A cube root of unity has value `1`. -/
theorem seminorm_omega {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : v ω = 1 := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h := congrArg v h3
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_of_nonneg (apply_nonneg v ω) (by norm_num)).1 h

/-- In characteristic 2, the differences `ω^i - ω^j` of distinct cube roots of unity are units, so they have value `1`. -/
theorem seminorm_pow_sub_pow (hv : ∀ a, v a ≤ 1) (h2 : (2 : R) = 0) {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) {i j : Fin 3} (hij : i ≠ j) :
    v (ω ^ (i : ℕ) - ω ^ (j : ℕ)) = 1 := by
  have ha : v (1 - ω) = 1 :=
    seminorm_eq_one_of_mul_eq_one hv (b := 1 - ω ^ 2) (by linear_combination (ω - 2) * hω + h2)
  have hb : v (1 - ω ^ 2) = 1 :=
    seminorm_eq_one_of_mul_eq_one hv (b := 1 - ω) (by linear_combination (ω - 2) * hω + h2)
  have hc : v (ω - ω ^ 2) = 1 := by
    rw [show ω - ω ^ 2 = ω * (1 - ω) by ring, map_mul, seminorm_omega hω, ha, one_mul]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | simp only [pow_zero, pow_one]
  all_goals first
    | exact ha | exact hb | exact hc
    | (rw [map_sub_rev]; first | exact ha | exact hb | exact hc)

end Seminorm

section Link

variable {R : Type*} [CommRing R] {v : MulRingSeminorm R} {x y z ω : R}

theorem exp_neg_one_pow_three : Real.exp (-1) ^ 3 = Real.exp (-3) := by
  rw [← Real.exp_nat_mul]
  norm_num

theorem exp_neg_three_half_sq : Real.exp (-3 / 2) ^ 2 = Real.exp (-3) := by
  rw [← Real.exp_nat_mul]
  norm_num

/-- **Step 3 of Example 2.5.1** (Volume 10). At a point of the link, `max(|x|, |y|, |z|) = e^{-1}`. Since `|z|^2 = |x^3 + y^3| ≤ max(|x|, |y|)^3`, the maximum is reached at `x` or `y`, and `|z| ≤ e^{-3/2}`. -/
theorem max_eq_and_le_of_link (hv : ∀ a, v a ≤ 1) (hf : z ^ 2 = x ^ 3 + y ^ 3)
    (hm : max (max (v x) (v y)) (v z) = Real.exp (-1)) :
    max (v x) (v y) = Real.exp (-1) ∧ v z ≤ Real.exp (-3 / 2) := by
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hr0 : 0 ≤ max (v x) (v y) := le_max_of_le_left (apply_nonneg v x)
  have hz : v z ^ 2 ≤ max (v x) (v y) ^ 3 := by
    rw [← map_pow, hf]
    refine (seminorm_add_le_max v hv _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
    · exact pow_le_pow_left₀ (apply_nonneg v x) (le_max_left _ _) 3
    · exact pow_le_pow_left₀ (apply_nonneg v y) (le_max_right _ _) 3
  have hr : max (v x) (v y) = Real.exp (-1) := by
    refine le_antisymm ((le_max_left _ _).trans hm.le) (not_lt.1 fun hlt => ?_)
    have hze : v z = Real.exp (-1) := by
      rcases le_or_gt (max (v x) (v y)) (v z) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h.le] at hm
        exact absurd hm hlt.ne
    rw [hze] at hz
    have h3 : max (v x) (v y) ^ 3 < Real.exp (-1) ^ 3 := pow_lt_pow_left₀ hlt hr0 (by norm_num)
    have h4 : Real.exp (-1) ^ 3 ≤ Real.exp (-1) ^ 2 :=
      pow_le_pow_of_le_one he0.le he1.le (by norm_num)
    linarith
  refine ⟨hr, ?_⟩
  rw [hr, exp_neg_one_pow_three, ← exp_neg_three_half_sq] at hz
  exact (pow_le_pow_iff_left₀ (apply_nonneg v z) (Real.exp_pos _).le two_ne_zero).1 hz

/-- **Step 3 of Example 2.5.1**: each linear form `y + ω^j x` has norm at most `e^{-1}` on the link. -/
theorem seminorm_le_of_link (hv : ∀ a, v a ≤ 1) (hf : z ^ 2 = x ^ 3 + y ^ 3)
    (hω : ω ^ 2 + ω + 1 = 0) (hm : max (max (v x) (v y)) (v z) = Real.exp (-1)) (j : ℕ) :
    v (y + ω ^ j * x) ≤ Real.exp (-1) := by
  have hr := (max_eq_and_le_of_link hv hf hm).1
  have hωj : v (ω ^ j * x) = v x := by rw [map_mul, map_pow, seminorm_omega hω, one_pow, one_mul]
  refine (seminorm_add_le_max v hv _ _).trans (max_le ((le_max_right _ _).trans hr.le) ?_)
  rw [hωj]
  exact (le_max_left _ _).trans hr.le

/-- **Step 3 of Example 2.5.1**: on `U_j = {|y + ω^j x| < e^{-1}}`, `|x| = |y| = e^{-1}`. If `|x| < e^{-1}`, then `|y| = e^{-1}` and `|y + ω^j x| = e^{-1}`, and symmetrically. -/
theorem eq_of_lt_of_link (hv : ∀ a, v a ≤ 1) (hf : z ^ 2 = x ^ 3 + y ^ 3)
    (hω : ω ^ 2 + ω + 1 = 0) (hm : max (max (v x) (v y)) (v z) = Real.exp (-1)) (j : ℕ)
    (hj : v (y + ω ^ j * x) < Real.exp (-1)) : v x = Real.exp (-1) ∧ v y = Real.exp (-1) := by
  have hr := (max_eq_and_le_of_link hv hf hm).1
  have hωj : v (ω ^ j * x) = v x := by rw [map_mul, map_pow, seminorm_omega hω, one_pow, one_mul]
  have hx : v x ≤ Real.exp (-1) := (le_max_left _ _).trans hr.le
  have hy : v y ≤ Real.exp (-1) := (le_max_right _ _).trans hr.le
  refine ⟨le_antisymm hx (not_lt.1 fun hlt => ?_), le_antisymm hy (not_lt.1 fun hlt => ?_)⟩
  · have hy' : v y = Real.exp (-1) := by
      rcases le_total (v x) (v y) with h | h
      · rwa [max_eq_right h] at hr
      · rw [max_eq_left h] at hr
        exact absurd hr hlt.ne
    have h := seminorm_add_eq_of_lt hv (a := ω ^ j * x) (b := y) (by rw [hωj, hy']; exact hlt)
    rw [add_comm, hy'] at h
    exact hj.ne h
  · have hx' : v x = Real.exp (-1) := by
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h] at hr
        exact absurd hr hlt.ne
      · rwa [max_eq_left h] at hr
    have h := seminorm_add_eq_of_lt hv (a := y) (b := ω ^ j * x) (by rw [hωj, hx']; exact hlt)
    rw [hωj, hx'] at h
    exact hj.ne h

/-- **Step 3 of Example 2.5.1**: the sets `U_j = {|y + ω^j x| < e^{-1}}` are pairwise disjoint. On `U_i ∩ U_j` with `i ≠ j`, the difference `(ω^i - ω^j) x` would have norm less than `e^{-1}`, but `ω^i - ω^j` is a unit and `|x| = e^{-1}`. -/
theorem not_lt_and_lt_of_link (hv : ∀ a, v a ≤ 1) (h2 : (2 : R) = 0) (hf : z ^ 2 = x ^ 3 + y ^ 3)
    (hω : ω ^ 2 + ω + 1 = 0) (hm : max (max (v x) (v y)) (v z) = Real.exp (-1)) {i j : Fin 3}
    (hij : i ≠ j) :
    ¬ (v (y + ω ^ (i : ℕ) * x) < Real.exp (-1) ∧ v (y + ω ^ (j : ℕ) * x) < Real.exp (-1)) := by
  rintro ⟨hi, hj⟩
  have hx := (eq_of_lt_of_link hv hf hω hm i hi).1
  have hd : (y + ω ^ (i : ℕ) * x) - (y + ω ^ (j : ℕ) * x) = (ω ^ (i : ℕ) - ω ^ (j : ℕ)) * x := by
    ring
  have h1 := seminorm_sub_le_max hv (y + ω ^ (i : ℕ) * x) (y + ω ^ (j : ℕ) * x)
  rw [hd, map_mul, seminorm_pow_sub_pow hv h2 hω hij, one_mul, hx] at h1
  exact lt_irrefl _ (h1.trans_lt (max_lt hi hj))

/-- Three numbers in `[0, e]` have product `e^3` only if all three are `e`. -/
theorem mul_mul_eq_pow_three_iff {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 < e)
    (hae : a ≤ e) (hbe : b ≤ e) (hce : c ≤ e) : a * b * c = e ^ 3 ↔ a = e ∧ b = e ∧ c = e := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3]; ring⟩
  have hab : a * b ≤ e * e := mul_le_mul hae hbe hb he.le
  refine ⟨le_antisymm hae (not_lt.1 fun hlt => ?_), le_antisymm hbe (not_lt.1 fun hlt => ?_),
    le_antisymm hce (not_lt.1 fun hlt => ?_)⟩
  · have : a * b * c < e ^ 3 :=
      calc a * b * c ≤ a * e * e := by gcongr
        _ < e * e * e := by gcongr
        _ = e ^ 3 := by ring
    exact this.ne h
  · have : a * b * c < e ^ 3 :=
      calc a * b * c ≤ e * b * e := by gcongr
        _ < e * e * e := by gcongr
        _ = e ^ 3 := by ring
    exact this.ne h
  · have : a * b * c < e ^ 3 :=
      calc a * b * c < e * e * e := by
            calc a * b * c ≤ e * e * c := by gcongr
              _ < e * e * e := by gcongr
        _ = e ^ 3 := by ring
    exact this.ne h

/-- **Step 3 of Example 2.5.1**: on the link, `|x^3 + y^3| = e^{-3}` if and only if `|z| = e^{-3/2}`, since `z^2 = x^3 + y^3`. -/
theorem seminorm_cube_add_cube_iff_of_link (hf : z ^ 2 = x ^ 3 + y ^ 3) :
    v (x ^ 3 + y ^ 3) = Real.exp (-3) ↔ v z = Real.exp (-3 / 2) := by
  rw [← hf, map_pow, ← exp_neg_three_half_sq]
  exact pow_left_inj₀ (apply_nonneg v z) (Real.exp_pos _).le two_ne_zero

/-- **Step 3 of Example 2.5.1**: the complement `C` of `U_0 ∪ U_1 ∪ U_2` in the link is `{|z| = e^{-3/2}}`. Indeed `x^3 + y^3 = (y + x)(y + ω x)(y + ω^2 x)`, each factor has norm at most `e^{-1}`, and the product has norm `e^{-3}` exactly when every factor has norm `e^{-1}`. -/
theorem forall_not_lt_iff_of_link (hv : ∀ a, v a ≤ 1) (hf : z ^ 2 = x ^ 3 + y ^ 3)
    (hω : ω ^ 2 + ω + 1 = 0) (hm : max (max (v x) (v y)) (v z) = Real.exp (-1)) :
    (∀ j : Fin 3, ¬ v (y + ω ^ (j : ℕ) * x) < Real.exp (-1)) ↔ v z = Real.exp (-3 / 2) := by
  have hle := seminorm_le_of_link hv hf hω hm
  have hfac : x ^ 3 + y ^ 3 = (y + ω ^ 0 * x) * (y + ω ^ 1 * x) * (y + ω ^ 2 * x) := by
    rw [pow_zero, one_mul, pow_one, add_comm (x ^ 3)]
    exact cube_add_cube_eq hω y x
  have hiff : (∀ j : Fin 3, ¬ v (y + ω ^ (j : ℕ) * x) < Real.exp (-1)) ↔
      v (y + ω ^ 0 * x) = Real.exp (-1) ∧ v (y + ω ^ 1 * x) = Real.exp (-1) ∧
        v (y + ω ^ 2 * x) = Real.exp (-1) := by
    have key : ∀ n : ℕ, ¬ v (y + ω ^ n * x) < Real.exp (-1) ↔ v (y + ω ^ n * x) = Real.exp (-1) :=
      fun n => ⟨fun h => le_antisymm (hle n) (not_lt.1 h), fun h => h.not_lt⟩
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_succ, Fin.val_one, zero_add, Nat.reduceAdd]
    rw [key, key, key]
  rw [hiff, ← seminorm_cube_add_cube_iff_of_link hf, hfac, map_mul, map_mul,
    ← exp_neg_one_pow_three]
  exact (mul_mul_eq_pow_three_iff (apply_nonneg v _) (apply_nonneg v _) (apply_nonneg v _)
    (Real.exp_pos _) (hle 0) (hle 1) (hle 2)).symm

end Link

section Chart

variable {S : Type*} [CommRing S] {v : MulRingSeminorm S} {x : S}

/-- **Step 4 of Example 2.5.1**: on chart 1 of `Bl_𝔪 X`, with `y = x y_1`, a point with `|x| = e^{-1}` has `|y + ω^j x| < e^{-1}` exactly when `|y_1 + ω^j| < 1`, that is when its centre is `q_j`. Here `y + c x = x (y_1 + c)`. -/
theorem lt_one_iff_of_chart (hx : v x = Real.exp (-1)) (y₁ c : S) :
    v (x * y₁ + c * x) < Real.exp (-1) ↔ v (y₁ + c) < 1 := by
  rw [show x * y₁ + c * x = x * (y₁ + c) by ring, map_mul, hx]
  exact mul_lt_iff_lt_one_right (Real.exp_pos _)

/-- **Step 4 of Example 2.5.1**: on chart 1 of `Bl_𝔪 X`, with `z = x z_1`, a point of the link with `|x| = e^{-1}` has `|z_1| ≤ e^{-1/2}`, since `|z| ≤ e^{-3/2}`. -/
theorem le_of_chart (hx : v x = Real.exp (-1)) {z₁ : S} (hz : v (x * z₁) ≤ Real.exp (-3 / 2)) :
    v z₁ ≤ Real.exp (-1 / 2) := by
  rw [map_mul, hx, show Real.exp (-3 / 2) = Real.exp (-1) * Real.exp (-1 / 2) by
    rw [← Real.exp_add]; norm_num] at hz
  exact le_of_mul_le_mul_left hz (Real.exp_pos _)

end Chart

end Singularity.DFourOneIdeal
