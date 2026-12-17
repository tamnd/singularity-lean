/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Singularity.Flows.Proof.Tate.TaylorNewton

/-!
# Newton's method for restricted series on the closed unit polydisc

For the proof of Statement F (issue #1434), let `K` be a complete ultrametric normed field and
`F = (F_1, ..., F_j)` a family of restricted series in `j` variables with coefficients of norm at
most `M ≥ 1`, whose Jacobian determinant has norm at least `c > 0` on the closed unit polydisc. Put
`L = M^j / c`. If `‖F(a₀)‖ ≤ η` with `L η ≤ 1` and `M L² η ≤ 1/2`, the Newton iterates from `a₀`
converge to a common zero `b` of `F` with `‖b - a₀‖ ≤ L η`. Two common zeros at distance less than
`1 / (M L)` coincide.

## Main definitions

* `Singularity.Tate.NewtonBounds`: the standing hypotheses on `F`, `M` and `c`.

## Main results

* `Singularity.Tate.norm_le_mul_norm_mulVec`: `‖v‖ ≤ M^j / c ‖A v‖`.
* `Singularity.Tate.NewtonBounds.norm_valuesAt_sub_le`: `F` is `M`-Lipschitz on the polydisc.
* `Singularity.Tate.NewtonBounds.exists_zero_near`: the Newton limit is a common zero near `a₀`.
* `Singularity.Tate.NewtonBounds.eq_of_valuesAt_eq_zero`: nearby common zeros coincide.

## Proof

By induction the `n`-th iterate lies in the polydisc, has values of norm at most `η / 2^n` and stays
within `L η` of `a₀`: the next step has size at most `L η / 2^n ≤ 1`, so the quadratic estimate
gives values at most `M L² η² / 4^n ≤ η / 2^{n+1}`; the ultrametric inequality keeps the distances.
The steps shrink geometrically, so the iterates converge in the complete space `K^j`; the bounds
pass to the limit, and the Lipschitz bound forces the values there to vanish. For uniqueness, the
Taylor estimate at one zero gives `‖J (b - a)‖ ≤ M ‖b - a‖²`, hence `‖b - a‖ ≤ L M ‖b - a‖²`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Filter Topology

noncomputable section

namespace Singularity.Tate

open Polydisc

open scoped Matrix

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {j : ℕ}

/-- **Inverse bound.** If the entries of `A` have norm at most `M ≥ 1` and `‖det A‖ ≥ c > 0`, then
`‖v‖ ≤ M^j / c ‖A v‖` in the sup norm. -/
theorem norm_le_mul_norm_mulVec {A : Matrix (Fin j) (Fin j) K} {M c : ℝ} (hM1 : 1 ≤ M)
    (hA : ∀ i k, ‖A i k‖ ≤ M) (hc : 0 < c) (hdet : c ≤ ‖A.det‖) (v : Fin j → K) :
    ‖v‖ ≤ M ^ j / c * ‖A *ᵥ v‖ := by
  have hL : 0 ≤ M ^ j / c := div_nonneg (pow_nonneg (zero_le_one.trans hM1) j) hc.le
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 (norm_pos_iff.1 (hc.trans_le hdet))
  calc ‖v‖ = ‖A⁻¹ *ᵥ (A *ᵥ v)‖ := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    _ ≤ M ^ j / c * ‖A *ᵥ v‖ := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg _))).2 fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg hL (norm_nonneg _)) fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul (norm_inv_apply_le hM1 hA hc hdet i k) (norm_le_pi_norm (A *ᵥ v) k)
        (norm_nonneg _) hL

variable [CompleteSpace K]

/-- The **standing hypotheses for Newton's method**: every `F_i` is restricted with coefficients of
norm at most `M ≥ 1`, and the Jacobian determinant has norm at least `c > 0` at every point of the
closed unit polydisc. -/
structure NewtonBounds (F : Fin j → MvPowerSeries (Fin j) K) (M c : ℝ) : Prop where
  /-- Each component is a restricted series. -/
  restricted : ∀ i, IsRestrictedSeries (F i)
  /-- The coefficients have norm at most `M`. -/
  coeff_le : ∀ i u, ‖coeff u (F i)‖ ≤ M
  /-- The coefficient bound is at least `1`. -/
  one_le : 1 ≤ M
  /-- The determinant bound is positive. -/
  pos : 0 < c
  /-- The Jacobian determinant is at least `c` on the closed unit polydisc. -/
  le_det : ∀ a : Fin j → K, (∀ i, ‖a i‖ ≤ 1) → c ≤ ‖(jacobianAt F a).det‖

namespace NewtonBounds

variable {F : Fin j → MvPowerSeries (Fin j) K} {M c : ℝ}

omit [CompleteSpace K] in
/-- Two points of the closed unit polydisc are at distance at most `1`. -/
theorem norm_sub_le_one {a b : Fin j → K} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖b - a‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Pi.sub_apply, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hb i) ((norm_neg _).trans_le (ha i)))

/-- **Lipschitz bound.** On the closed unit polydisc, `‖F(b) - F(a)‖ ≤ M ‖b - a‖`. -/
theorem norm_valuesAt_sub_le (hN : NewtonBounds F M c) {a b : Fin j → K}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖valuesAt F b - valuesAt F a‖ ≤ M * ‖b - a‖ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hN.one_le
  have hd := norm_sub_le_one ha hb
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM0 (norm_nonneg _))).2 fun i => ?_
  have hT := norm_eval_add_sub_le (hN.restricted i) (hN.coeff_le i) ha hd
  rw [add_sub_cancel] at hT
  -- the linear part is at most `M ‖b - a‖`
  have hlin : ‖∑ k, eval a (pderiv k (F i)) * (b - a) k‖ ≤ M * ‖b - a‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hM0 (norm_nonneg _)) fun k _ => ?_
    have hJ := norm_jacobianAt_le hN.restricted hN.coeff_le ha i k
    rw [jacobianAt, Matrix.of_apply] at hJ
    rw [norm_mul]
    exact mul_le_mul hJ (norm_le_pi_norm _ k) (norm_nonneg _) hM0
  show ‖eval b (F i) - eval a (F i)‖ ≤ M * ‖b - a‖
  calc ‖eval b (F i) - eval a (F i)‖ = ‖(eval b (F i) - eval a (F i) -
        ∑ k, eval a (pderiv k (F i)) * (b - a) k) + ∑ k, eval a (pderiv k (F i)) * (b - a) k‖ := by
        rw [sub_add_cancel]
    _ ≤ M * ‖b - a‖ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hT.trans
        (mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hd two_ne_zero) hM0)) hlin)

/-- **Newton's method.** Let `L = M^j / c`, let `a₀` lie in the closed unit polydisc with
`‖F(a₀)‖ ≤ η`, `L η ≤ 1` and `M L² η ≤ 1/2`. Then `F` has a common zero `b` in the polydisc with
`‖b - a₀‖ ≤ L η`. -/
theorem exists_zero_near (hN : NewtonBounds F M c) {a₀ : Fin j → K} (ha₀ : ∀ i, ‖a₀ i‖ ≤ 1)
    {η : ℝ} (hη : ‖valuesAt F a₀‖ ≤ η) (hLη : M ^ j / c * η ≤ 1)
    (hq : M * (M ^ j / c) ^ 2 * η ≤ 1 / 2) :
    ∃ b : Fin j → K, (∀ i, ‖b i‖ ≤ 1) ∧ valuesAt F b = 0 ∧ ‖b - a₀‖ ≤ M ^ j / c * η := by
  set L := M ^ j / c with hL
  have hM0 : 0 ≤ M := zero_le_one.trans hN.one_le
  have hL0 : 0 ≤ L := div_nonneg (pow_nonneg hM0 j) hN.pos.le
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  -- one step from a point whose values are at most `e ≤ η` halves the values
  have step : ∀ x : Fin j → K, (∀ i, ‖x i‖ ≤ 1) → ∀ e, ‖valuesAt F x‖ ≤ e → e ≤ η →
      ‖newtonStep F x - x‖ ≤ L * e ∧ ‖valuesAt F (newtonStep F x)‖ ≤ e / 2 := by
    intro x hx e he heη
    have he0 : 0 ≤ e := (norm_nonneg _).trans he
    have hd : ‖newtonStep F x - x‖ ≤ L * e := (norm_newtonStep_sub_le hN.restricted hN.coeff_le
      hN.one_le hx hN.pos (hN.le_det x hx)).trans (mul_le_mul_of_nonneg_left he hL0)
    refine ⟨hd, (norm_valuesAt_newtonStep_le hN.restricted hN.coeff_le hN.one_le hx hN.pos
      (hN.le_det x hx) (hd.trans ((mul_le_mul_of_nonneg_left heη hL0).trans hLη))).trans ?_⟩
    calc M * ‖newtonStep F x - x‖ ^ 2 ≤ M * (L * e) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hM0
      _ = M * L ^ 2 * e * e := by ring
      _ ≤ 1 / 2 * e := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left heη (mul_nonneg hM0 (sq_nonneg L))).trans hq) he0
      _ = e / 2 := by ring
  let s : ℕ → Fin j → K := fun n => (newtonStep F)^[n] a₀
  have hs0 : s 0 = a₀ := rfl
  have hs : ∀ n, s (n + 1) = newtonStep F (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have hle : ∀ n : ℕ, η / 2 ^ n ≤ η := fun n => div_le_self hη0 (one_le_pow₀ one_le_two)
  -- the iterates stay in the polydisc, near `a₀`, with values at most `η / 2^n`
  have inv : ∀ n, (∀ i, ‖s n i‖ ≤ 1) ∧ ‖valuesAt F (s n)‖ ≤ η / 2 ^ n ∧ ‖s n - a₀‖ ≤ L * η := by
    intro n
    induction n with
    | zero =>
      refine ⟨ha₀, ?_, ?_⟩
      · rw [hs0, pow_zero, div_one]
        exact hη
      · rw [hs0, sub_self, norm_zero]
        exact mul_nonneg hL0 hη0
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨hd, hv⟩ := step (s n) h1 _ h2 (hle n)
      rw [← hs] at hd hv
      have hd' : ‖s (n + 1) - s n‖ ≤ L * η := hd.trans (mul_le_mul_of_nonneg_left (hle n) hL0)
      refine ⟨fun i => ?_, ?_, ?_⟩
      · calc ‖s (n + 1) i‖ = ‖(s (n + 1) - s n) i + s n i‖ := by rw [Pi.sub_apply, sub_add_cancel]
          _ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le ((norm_le_pi_norm _ i).trans (hd'.trans hLη)) (h1 i))
      · rw [pow_succ, ← div_div]
        exact hv
      · calc ‖s (n + 1) - a₀‖ = ‖(s (n + 1) - s n) + (s n - a₀)‖ := by rw [sub_add_sub_cancel]
          _ ≤ L * η := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd' h3)
  -- the steps shrink geometrically, so the iterates converge
  have hcau : CauchySeq s := by
    refine cauchySeq_of_le_geometric_two (C := 2 * (L * η)) fun n => ?_
    rw [dist_eq_norm, norm_sub_rev, hs]
    refine (step (s n) (inv n).1 _ (inv n).2.1 (hle n)).1.trans_eq ?_
    ring
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcau
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i =>
    le_of_tendsto' (tendsto_pi_nhds.1 hb i).norm fun n => (inv n).1 i
  refine ⟨b, hb1, ?_, le_of_tendsto' (hb.sub_const a₀).norm fun n => (inv n).2.2⟩
  -- the values at the limit are at most `M ‖b - s n‖ + η / 2^n` for every `n`
  rw [← norm_le_zero_iff]
  have t1 : Tendsto (fun n => ‖b - s n‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hb).congr fun n => norm_sub_rev _ _
  have t2 : Tendsto (fun n : ℕ => η / 2 ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul η
    rw [mul_zero] at this
    exact this.congr fun n => by rw [one_div, inv_pow, div_eq_mul_inv]
  have t3 := (t1.const_mul M).add t2
  rw [mul_zero, add_zero] at t3
  refine ge_of_tendsto' t3 fun n => ?_
  calc ‖valuesAt F b‖ = ‖(valuesAt F b - valuesAt F (s n)) + valuesAt F (s n)‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖valuesAt F b - valuesAt F (s n)‖ + ‖valuesAt F (s n)‖ := norm_add_le _ _
    _ ≤ M * ‖b - s n‖ + η / 2 ^ n :=
        add_le_add (hN.norm_valuesAt_sub_le (inv n).1 hb1) (inv n).2.1

/-- **Uniqueness.** Two common zeros `a`, `b` of `F` in the closed unit polydisc with
`M (M^j / c) ‖b - a‖ < 1` are equal. -/
theorem eq_of_valuesAt_eq_zero (hN : NewtonBounds F M c) {a b : Fin j → K}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hza : valuesAt F a = 0)
    (hzb : valuesAt F b = 0) (hab : M * (M ^ j / c) * ‖b - a‖ < 1) : a = b := by
  have hM0 : 0 ≤ M := zero_le_one.trans hN.one_le
  have hL0 : 0 ≤ M ^ j / c := div_nonneg (pow_nonneg hM0 j) hN.pos.le
  have hd := norm_sub_le_one ha hb
  -- at a zero, `J(a) (b - a)` is the Taylor remainder
  have hJ : ‖jacobianAt F a *ᵥ (b - a)‖ ≤ M * ‖b - a‖ ^ 2 := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM0 (sq_nonneg _))).2 fun i => ?_
    have hT := norm_eval_add_sub_le (hN.restricted i) (hN.coeff_le i) ha hd
    have hai : eval a (F i) = 0 := congrFun hza i
    have hbi : eval b (F i) = 0 := congrFun hzb i
    rw [add_sub_cancel, hai, hbi, sub_self, zero_sub, norm_neg] at hT
    simpa only [Matrix.mulVec, dotProduct, jacobianAt, Matrix.of_apply] using hT
  have hv := norm_le_mul_norm_mulVec hN.one_le (norm_jacobianAt_le hN.restricted hN.coeff_le ha)
    hN.pos (hN.le_det a ha) (b - a)
  by_contra hne
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have h1 : ‖b - a‖ ≤ M * (M ^ j / c) * ‖b - a‖ * ‖b - a‖ := by
    refine hv.trans ((mul_le_mul_of_nonneg_left hJ hL0).trans_eq ?_)
    ring
  have h2 := (le_mul_iff_one_le_left hpos).1 h1
  linarith

end NewtonBounds

end Singularity.Tate
