/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.OrderBlowup
import Singularity.Threefold.InseparableStep.Chart
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# The equation `z ^ p + g` at a rational point of the exceptional divisor, for power series

In Step 3 of the reduction of Cossart and Piltant (Volume 6, Proposition 2.2.1 of the handbook), a purely inseparable step is an equation `z ^ p + g` with `g` in the completion `k[[x, y, w]]` of a regular local ring. The file `Singularity.Threefold.InseparableStep.Chart` treats this equation after one blowup of the origin, at the origin of the `x_j`-chart. This file treats the other `k`-rational points of the exceptional divisor in the `x_j`-chart.

Let `t : σ → k`. The point of the `x_j`-chart with `x_j = 0` and `x_i / x_j = t_i` for `i ≠ j` is a `k`-rational point of the exceptional divisor. In coordinates centred at this point, the chart is the substitution `x_j ↦ x_j` and `x_i ↦ x_j (x_i + t_i)` for `i ≠ j`. The translation `x_i ↦ x_i + t_i` alone does not act on power series, because it sends `x_i ^ n` to a series with the constant term `t_i ^ n` for each `n`. But the image `x_j (x_i + t_i)` has no constant term. So the composite is a substitution of power series (`MvPowerSeries.substAlgHom`), and on polynomials it is the polynomial chart `Singularity.pointChart j t`. For `t = 0` it is the origin of the chart.

The chart sends `x ^ e` to `x_j ^ |e| ρ(x ^ e)`, with `ρ` the substitution `x_j ↦ 1` and `x_i ↦ x_i + t_i` (`Singularity.chartRest`). So the coefficient of the image of `g` at `d` depends only on the coefficients of `g` at exponents `e` with `|e| ≤ d_j`. If `ord g ≥ p`, the image of `g` is `x_j ^ p g'`, and `z = x_j z'` sends `z ^ p + g` to `x_j ^ p (z' ^ p + g')`.

The bound on the order. Let `ord g = m`. Let `q` be the polynomial truncation of `g` at total degree `2 m`. Then `ord q = m`, and the images of `g` and `q` have the same coefficients at all `d` with `d_j ≤ 2 m`. The polynomial case (`Singularity.ord_le_of_pointChart`) gives a nonzero coefficient of `q'` at some `d` with `|d| ≤ m`, so `d_j + m ≤ 2 m`, and the same coefficient of `g'` is nonzero. So `ord g' ≤ m` for the strict transform (`p = m`), and `ord g' ≤ 2 m - p` for `p ≤ m`. The order does not go up at a rational point of the exceptional divisor.

## Main definitions

* `Singularity.seriesPointChartVar j t`: the images of the variables under the `x_j`-chart, centred at the point `t`.
* `Singularity.seriesPointChart j t`: this chart on power series, as a substitution.
* `Singularity.seriesPointTransform p j t g`: the series `g'` with `seriesPointChart j t g = x_j ^ p g'` when `p ≤ ord g`.

## Main results

* `Singularity.seriesPointChart_coe`: on polynomials the chart is `Singularity.pointChart j t`.
* `Singularity.seriesPointChart_zero`, `Singularity.seriesPointTransform_zero`: for `t = 0` the chart and the transform are those of the origin of the chart.
* `Singularity.coeff_seriesPointChart_congr`: the coefficient of the image at `d` depends only on the coefficients of `g` of total degree at most `d_j`.
* `Singularity.seriesPointChart_eq_X_pow_mul`: if `p ≤ ord g`, then `seriesPointChart j t g = x_j ^ p g'`.
* `Singularity.seriesPointChart_X_pow_add_C_eq`: the equation `z ^ p + g` becomes `x_j ^ p (z' ^ p + g')` with `z = x_j z'`.
* `Singularity.order_seriesPointTransform_le`: if `ord g = m ≥ p`, then `ord g' ≤ 2 m - p`.
* `Singularity.order_seriesPointTransform_self_le`: if `ord g = m`, then the strict transform `x_j ^ (-m) g` at the point has order at most `m`.
* `Singularity.seriesPointTransform_coe`: for a polynomial `g`, the transform is the polynomial `Singularity.chartTransform j t p g`.

## What is not proved

The file treats only the `k`-rational points of the exceptional divisor. A closed point of the exceptional divisor whose residue field is a proper finite extension of `k` is not a translate of the origin by constants of `k`, and the bound at such a point is not proved. The reduction itself (Volume 6, Proposition 2.2.1) is not proved. The file does not prove that `g'` is clean when `g` is clean. The translation can create terms with exponents in `p ℕ ^ σ`, so a new cleaning step is necessary. The file `Singularity.Threefold.InseparableStep.PointClean` proves that one cleaning step gives a clean series with the same bound on the order, over a perfect field. The file also does not prove Theorem 1.2.6 of Volume 6, the choice of the regular local ring `S` and the passage to its completion, or that the multiplicity of the equation is the order.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
* [Hau03] H. Hauser, *The Hironaka theorem on resolution of singularities*, Bull. AMS 40 (2003), Proposition 6.
-/

open MvPowerSeries (coeff)

namespace Singularity

section PointChart

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

/-! ### The chart on power series -/

/-- The images of the variables under the `x_j`-chart centred at `t`: `x_j ↦ x_j` and `x_i ↦ x_j (x_i + t_i)` for `i ≠ j`. It is the image of the polynomial chart `pointChart j t`. -/
noncomputable def seriesPointChartVar (j : σ) (t : σ → k) (i : σ) : MvPowerSeries σ k :=
  ((pointChart j t (MvPolynomial.X i) : MvPolynomial σ k) : MvPowerSeries σ k)

omit [Fintype σ] in
theorem constantCoeff_seriesPointChartVar (j : σ) (t : σ → k) (i : σ) :
    MvPowerSeries.constantCoeff (seriesPointChartVar j t i) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, seriesPointChartVar, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, pointChart_X_eq, map_mul, MvPolynomial.constantCoeff_X,
    zero_mul]

theorem hasSubst_seriesPointChartVar (j : σ) (t : σ → k) :
    MvPowerSeries.HasSubst (seriesPointChartVar j t) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_seriesPointChartVar j t)

/-- The `x_j`-chart of the blowup of the origin, centred at the point `t` of the exceptional divisor, on power series. -/
noncomputable def seriesPointChart (j : σ) (t : σ → k) :
    MvPowerSeries σ k →ₐ[k] MvPowerSeries σ k :=
  MvPowerSeries.substAlgHom (hasSubst_seriesPointChartVar j t)

theorem seriesPointChart_apply (j : σ) (t : σ → k) (g : MvPowerSeries σ k) :
    seriesPointChart j t g = MvPowerSeries.subst (seriesPointChartVar j t) g :=
  MvPowerSeries.substAlgHom_apply _ g

omit [Fintype σ] in
theorem aeval_seriesPointChartVar (j : σ) (t : σ → k) (g : MvPolynomial σ k) :
    MvPolynomial.aeval (seriesPointChartVar j t) g =
      ((pointChart j t g : MvPolynomial σ k) : MvPowerSeries σ k) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.coe_C, ← MvPowerSeries.c_eq_algebraMap]
  | add f g hf hg => rw [map_add, map_add, hf, hg, MvPolynomial.coe_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.coe_mul]
    rfl

/-- On polynomials, the chart is the polynomial chart `pointChart j t`. -/
theorem seriesPointChart_coe (j : σ) (t : σ → k) (g : MvPolynomial σ k) :
    seriesPointChart j t (g : MvPowerSeries σ k) =
      ((pointChart j t g : MvPolynomial σ k) : MvPowerSeries σ k) := by
  rw [seriesPointChart, MvPowerSeries.substAlgHom_coe]
  exact aeval_seriesPointChartVar j t g

/-- For `t = 0`, the chart is the origin of the `x_j`-chart. -/
theorem seriesPointChart_zero (j : σ) : seriesPointChart (k := k) j 0 = seriesChart j :=
  rfl

omit [Fintype σ] in
/-- The chart sends the monomial `x ^ e` to `x_j ^ |e| ρ(x ^ e)`. -/
theorem finsuppProd_seriesPointChartVar (j : σ) (t : σ → k) (e : σ →₀ ℕ) :
    (e.prod fun s n => seriesPointChartVar j t s ^ n) =
      MvPowerSeries.X j ^ e.degree *
        ((chartRest j t (MvPolynomial.monomial e 1) : MvPolynomial σ k) : MvPowerSeries σ k) := by
  have h := aeval_seriesPointChartVar j t (MvPolynomial.monomial e (1 : k))
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, pointChart_monomial, MvPolynomial.coe_mul,
    MvPolynomial.coe_pow, MvPolynomial.coe_X] at h
  exact h

/-- The coefficients of the image of `g`. -/
theorem coeff_seriesPointChart (j : σ) (t : σ → k) (g : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    coeff d (seriesPointChart j t g) =
      finsum fun e : σ →₀ ℕ => coeff e g * coeff d (MvPowerSeries.X j ^ e.degree *
        ((chartRest j t (MvPolynomial.monomial e 1) : MvPolynomial σ k) : MvPowerSeries σ k)) := by
  rw [seriesPointChart_apply, MvPowerSeries.coeff_subst (hasSubst_seriesPointChartVar j t)]
  simp only [finsuppProd_seriesPointChartVar, smul_eq_mul]

omit [Fintype σ] [DecidableEq σ] in
/-- A multiple of `x_j ^ n` has no term at `d` with `d_j < n`. -/
theorem coeff_X_pow_mul_eq_zero_of_lt {j : σ} {n : ℕ} {d : σ →₀ ℕ} (hd : d j < n)
    (F : MvPowerSeries σ k) : coeff d (MvPowerSeries.X j ^ n * F) = 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, ite_eq_right_iff]
  intro h
  have h1 : n ≤ d j := Finsupp.single_le_iff.mp h
  exact absurd h1 (by omega)

/-- The coefficient of the image of `g` at `d` depends only on the coefficients of `g` of total degree at most `d_j`. -/
theorem coeff_seriesPointChart_congr (j : σ) (t : σ → k) {g₁ g₂ : MvPowerSeries σ k}
    {d : σ →₀ ℕ} (h : ∀ e : σ →₀ ℕ, e.degree ≤ d j → coeff e g₁ = coeff e g₂) :
    coeff d (seriesPointChart j t g₁) = coeff d (seriesPointChart j t g₂) := by
  rw [coeff_seriesPointChart, coeff_seriesPointChart]
  refine finsum_congr fun e => ?_
  by_cases he : e.degree ≤ d j
  · rw [h e he]
  · have hlt : d j < e.degree := by omega
    rw [coeff_X_pow_mul_eq_zero_of_lt hlt, mul_zero, mul_zero]

/-- If `ord g ≥ p`, the image of `g` has no term at `d` with `d_j < p`. -/
theorem coeff_seriesPointChart_eq_zero (j : σ) (t : σ → k) {p : ℕ} {g : MvPowerSeries σ k}
    (hg : (p : ℕ∞) ≤ g.order) {d : σ →₀ ℕ} (hd : d j < p) :
    coeff d (seriesPointChart j t g) = 0 := by
  rw [coeff_seriesPointChart]
  refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
  by_cases he : p ≤ e.degree
  · have hlt : d j < e.degree := by omega
    rw [coeff_X_pow_mul_eq_zero_of_lt hlt, mul_zero]
  · have hlt : ((e.degree : ℕ) : ℕ∞) < g.order :=
      lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (not_le.mp he)) hg
    rw [MvPowerSeries.coeff_of_lt_order hlt, zero_mul]

/-! ### The transform `g'` -/

/-- The series `g'` with `seriesPointChart j t g = x_j ^ p g'` when `p ≤ ord g`: its coefficient at `d` is the coefficient of the image of `g` at `d + p · x_j`. -/
noncomputable def seriesPointTransform (p : ℕ) (j : σ) (t : σ → k) (g : MvPowerSeries σ k) :
    MvPowerSeries σ k :=
  fun d => coeff (d + Finsupp.single j p) (seriesPointChart j t g)

theorem coeff_seriesPointTransform (p : ℕ) (j : σ) (t : σ → k) (g : MvPowerSeries σ k)
    (d : σ →₀ ℕ) :
    coeff d (seriesPointTransform p j t g) = coeff (d + Finsupp.single j p) (seriesPointChart j t g) :=
  rfl

/-- **The chart at a rational point.** If `p ≤ ord g`, the `x_j`-chart centred at `t` sends `g` to `x_j ^ p g'`. -/
theorem seriesPointChart_eq_X_pow_mul (p : ℕ) (j : σ) (t : σ → k) {g : MvPowerSeries σ k}
    (hg : (p : ℕ∞) ≤ g.order) :
    seriesPointChart j t g = MvPowerSeries.X j ^ p * seriesPointTransform p j t g := by
  ext d
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul]
  by_cases hle : Finsupp.single j p ≤ d
  · rw [ite_eq_left hle, coeff_seriesPointTransform, tsub_add_cancel_of_le hle]
  · rw [ite_eq_right hle]
    have hdj : d j < p := by
      by_contra hc
      exact hle (Finsupp.single_le_iff.mpr (not_lt.mp hc))
    exact coeff_seriesPointChart_eq_zero j t hg hdj

/-- **The equation in the chart.** With `z = x_j z'`, the equation `z ^ p + g` becomes `x_j ^ p (z' ^ p + g')`. -/
theorem seriesPointChart_X_pow_add_C_eq (j : σ) (t : σ → k) {p : ℕ} {g : MvPowerSeries σ k}
    (hg : (p : ℕ∞) ≤ g.order) :
    (Polynomial.C (MvPowerSeries.X j) * Polynomial.X) ^ p + Polynomial.C (seriesPointChart j t g) =
      Polynomial.C (MvPowerSeries.X j ^ p) *
        (Polynomial.X ^ p + Polynomial.C (seriesPointTransform p j t g)) := by
  rw [seriesPointChart_eq_X_pow_mul p j t hg, Polynomial.C_mul, Polynomial.C_pow]
  ring

/-- For `t = 0`, the transform is the transform at the origin of the chart. -/
theorem seriesPointTransform_zero (p : ℕ) (j : σ) {g : MvPowerSeries σ k}
    (hg : (p : ℕ∞) ≤ g.order) : seriesPointTransform p j 0 g = seriesOriginTransform p j g := by
  have h1 := seriesPointChart_eq_X_pow_mul p j 0 hg
  rw [seriesPointChart_zero, seriesChart_eq_X_pow_mul p j hg] at h1
  exact (eq_of_X_pow_mul_eq j h1).symm

/-- For a polynomial `g` with `p ≤ ord g`, the transform is the polynomial `chartTransform j t p g`. -/
theorem seriesPointTransform_coe (p : ℕ) (j : σ) (t : σ → k) {g : MvPolynomial σ k}
    (hg : (p : ℕ∞) ≤ ord g) :
    seriesPointTransform p j t (g : MvPowerSeries σ k) =
      ((chartTransform j t p g : MvPolynomial σ k) : MvPowerSeries σ k) := by
  have h1 := seriesPointChart_eq_X_pow_mul p j t (g := (g : MvPowerSeries σ k)) hg
  rw [seriesPointChart_coe, pointChart_eq_X_pow_mul_chartTransform j t hg, MvPolynomial.coe_mul,
    MvPolynomial.coe_pow, MvPolynomial.coe_X] at h1
  exact (eq_of_X_pow_mul_eq j h1).symm

/-! ### The order of `g'` -/

/-- If `ord g = m`, the image of `g` has a nonzero coefficient at `d + m · x_j` for some `d` with `|d| ≤ m`. The proof truncates `g` at total degree `2 m` and uses the polynomial case `ord_le_of_pointChart`. -/
theorem exists_coeff_seriesPointChart_ne_zero (j : σ) (t : σ → k) {m : ℕ}
    {g : MvPowerSeries σ k} (hg : g.order = m) :
    ∃ d : σ →₀ ℕ, d.degree ≤ m ∧ coeff (d + Finsupp.single j m) (seriesPointChart j t g) ≠ 0 := by
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial σ k, q = MvPowerSeries.truncTotal (2 * m + 1) g :=
    ⟨_, rfl⟩
  have hqg : ∀ e : σ →₀ ℕ, e.degree ≤ 2 * m → coeff e (q : MvPowerSeries σ k) = coeff e g := by
    intro e he
    have hlt : e.degree < 2 * m + 1 := by omega
    rw [MvPolynomial.coeff_coe, hq, MvPowerSeries.coeff_truncTotal g hlt]
  have hqord : ord q = (m : ℕ∞) := by
    rw [ord_def]
    apply le_antisymm
    · obtain ⟨e, hge, he⟩ :=
        MvPowerSeries.exists_coeff_ne_zero_and_order (f := g) (by rw [hg, ENat.toNat_natCast])
      rw [hg] at he
      have he' : e.degree = m := ENat.natCast_inj.mp he
      have hqe : coeff e (q : MvPowerSeries σ k) ≠ 0 := by
        rw [hqg e (by omega)]
        exact hge
      exact (MvPowerSeries.order_le hqe).trans (ENat.natCast_le_natCast.mpr he'.le)
    · refine MvPowerSeries.nat_le_order fun e he => ?_
      have he2 : e.degree ≤ 2 * m := by omega
      have hlt : ((e.degree : ℕ) : ℕ∞) < g.order := by
        rw [hg]
        exact ENat.natCast_lt_natCast.mpr he
      rw [hqg e he2]
      exact MvPowerSeries.coeff_of_lt_order hlt
  obtain ⟨f', hf'⟩ := exists_pointChart_eq_X_pow_mul (j := j) (t := t) hqord.ge
  have hf'o : ord f' ≤ m := ord_le_of_pointChart hqord hf'
  obtain ⟨d, hd0, hdm⟩ : ∃ d : σ →₀ ℕ, f'.coeff d ≠ 0 ∧ d.degree ≤ m := by
    by_contra hc
    have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ ord f' := le_ord_iff.mpr fun d hd => by
      by_contra hne
      exact hc ⟨d, hne, by omega⟩
    have h2 : m + 1 ≤ m := ENat.natCast_le_natCast.mp (h1.trans hf'o)
    omega
  have hpoly : (pointChart j t q).coeff (d + Finsupp.single j m) = f'.coeff d := by
    rw [hf', MvPolynomial.X_pow_eq_monomial, add_comm d (Finsupp.single j m),
      MvPolynomial.coeff_monomial_mul, one_mul]
  have hdj : (d + Finsupp.single j m) j ≤ 2 * m := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
    have := OriginRuns.apply_le_degree d j
    omega
  refine ⟨d, hdm, ?_⟩
  rw [coeff_seriesPointChart_congr j t (g₁ := g) (g₂ := (q : MvPowerSeries σ k))
      (d := d + Finsupp.single j m) (fun e he => (hqg e (he.trans hdj)).symm),
    seriesPointChart_coe, MvPolynomial.coeff_coe, hpoly]
  exact hd0

/-- **The bound on the order at a rational point.** If `ord g = m ≥ p`, then `ord g' ≤ 2 m - p`. -/
theorem order_seriesPointTransform_le (j : σ) (t : σ → k) {p m : ℕ} {g : MvPowerSeries σ k}
    (hg : g.order = m) (hp : p ≤ m) :
    (seriesPointTransform p j t g).order ≤ ((2 * m - p : ℕ) : ℕ∞) := by
  obtain ⟨d, hdm, hd⟩ := exists_coeff_seriesPointChart_ne_zero j t hg
  have hne : coeff (d + Finsupp.single j (m - p)) (seriesPointTransform p j t g) ≠ 0 := by
    rw [coeff_seriesPointTransform, add_assoc, ← Finsupp.single_add, Nat.sub_add_cancel hp]
    exact hd
  have hdeg : (d + Finsupp.single j (m - p)).degree = d.degree + (m - p) := by
    rw [map_add, Finsupp.degree_single]
  refine (MvPowerSeries.order_le hne).trans (ENat.natCast_le_natCast.mpr ?_)
  rw [hdeg]
  omega

/-- **The order does not go up at a rational point.** If `ord g = m`, then the strict transform `x_j ^ (-m) g` at the point `t` of the exceptional divisor has order at most `m`. -/
theorem order_seriesPointTransform_self_le (j : σ) (t : σ → k) {m : ℕ} {g : MvPowerSeries σ k}
    (hg : g.order = m) : (seriesPointTransform m j t g).order ≤ m := by
  have h := order_seriesPointTransform_le j t hg le_rfl
  rwa [show 2 * m - m = m by omega] at h

end PointChart

end Singularity
