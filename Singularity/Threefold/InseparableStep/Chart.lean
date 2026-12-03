/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.OriginRuns
import Singularity.Threefold.InseparableStep.Clean
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# The equation `z ^ p + g` in the origin of a chart, for power series

In Step 3 of the reduction of Cossart and Piltant (Volume 6, Proposition 2.2.1 of the handbook), a purely inseparable step is an equation `z ^ p + g` with `g` in the completion `k[[x, y, w]]` of a regular local ring. This file computes this equation after one blowup of the origin, at the origin of the `x_j`-chart, for power series in any finite set of variables. The chart is the substitution `x_j ↦ x_j` and `x_i ↦ x_j x_i` for `i ≠ j`. It sends the monomial `x ^ e` to `x ^ e'` with `e'_j = |e|` and `e'_i = e_i` for `i ≠ j`. The map `e ↦ e'` is injective, so no two terms cancel.

Let `ord g ≥ p`. Then the chart sends `g` to `x_j ^ p g'`, and `z = x_j z'` sends the equation `z ^ p + g` to `x_j ^ p (z' ^ p + g')`. The series `g'` has the coefficient of `x ^ e` in `g` at the exponent `e''` with `e''_j = |e| - p`. This is the step `Singularity.OriginRuns.expStep` of the polynomial case (Volume 6, Proposition 4.3.4). So `|e''| = 2 |e| - e_j - p`. For a term of `g` of degree `m = ord g` this gives `ord g' ≤ 2 m - p`. For `p = m`, `g'` is the strict transform `x_j ^ (-m) g(x)` of `g`, and `ord g' ≤ ord g`: the order does not go up at the origin of a chart. Also `ord g' ≥ m - p`, and `g'` is clean when `g` is clean.

## Main definitions

* `Singularity.seriesChartVar j`: the images of the variables under the origin of the `x_j`-chart.
* `Singularity.seriesChart j`: the origin of the `x_j`-chart on power series, as a substitution (`MvPowerSeries.substAlgHom`).
* `Singularity.seriesOriginTransform p j g`: the series `g'` with `seriesChart j g = x_j ^ p g'`.

## Main results

* `Singularity.seriesChart_coe`: on polynomials the chart is `Singularity.pointChart j 0`.
* `Singularity.coeff_seriesChart_expStep`, `Singularity.coeff_seriesChart_of_forall_ne`: the coefficients of the image of `g`.
* `Singularity.seriesChart_eq_X_pow_mul`: if `p ≤ ord g`, then `seriesChart j g = x_j ^ p g'`.
* `Singularity.chart_X_pow_add_C_eq`: the equation `z ^ p + g` becomes `x_j ^ p (z' ^ p + g')` with `z = x_j z'`.
* `Singularity.order_seriesOriginTransform_le`: if `ord g = m ≥ p`, then `ord g' ≤ 2 m - p`.
* `Singularity.order_seriesOriginTransform_self_le`: if `ord g = m`, then the strict transform `x_j ^ (-m) g(x)` has order at most `m`.
* `Singularity.le_order_seriesOriginTransform`: if `ord g ≥ m`, then `ord g' ≥ m - p`.
* `Singularity.isSeriesClean_seriesOriginTransform`: if `g` is clean, then `g'` is clean.
* `Singularity.seriesOriginTransform_coe`: for a polynomial `g`, `g'` is `Singularity.OriginRuns.originTransform p j g`.

## What is not proved

The reduction itself (Volume 6, Proposition 2.2.1) is not proved. This file treats only the origin of a chart. At the other points of the exceptional divisor the chart needs a translation `x_i ↦ x_i + t_i`, which does not act on power series in general. For polynomials this case is `Singularity.ord_le_of_pointChart`. This file does not prove Theorem 1.2.6 of Volume 6, the choice of the regular local ring `S` and the passage to its completion, or that the multiplicity of the equation is the order.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
* [Hau03] H. Hauser, *The Hironaka theorem on resolution of singularities*, Bull. AMS 40 (2003), Proposition 6.
-/

open MvPowerSeries (coeff)

namespace Singularity

section Chart

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

/-! ### The exponents -/

theorem expStep_zero_eq (j : σ) (e : σ →₀ ℕ) :
    OriginRuns.expStep 0 j e = e + Finsupp.single j (e.degree - e j) := by
  have hej := OriginRuns.apply_le_degree e j
  ext i
  by_cases hi : i = j
  · subst hi
    rw [OriginRuns.expStep_apply_self, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · rw [OriginRuns.expStep_apply_of_ne 0 hi, Finsupp.add_apply, Finsupp.single_apply,
      ite_eq_right (fun h => hi h.symm), add_zero]

omit [Fintype σ] in
/-- If `|e| ≥ p`, the full image `e'` of `e` is `e'' + p · x_j`, with `e'' = expStep p j e`. -/
theorem expStep_zero_eq_add (p : ℕ) (j : σ) {e : σ →₀ ℕ} (he : p ≤ e.degree) :
    OriginRuns.expStep 0 j e = OriginRuns.expStep p j e + Finsupp.single j p := by
  ext i
  by_cases hi : i = j
  · subst hi
    rw [Finsupp.add_apply, OriginRuns.expStep_apply_self, OriginRuns.expStep_apply_self,
      Finsupp.single_eq_same]
    omega
  · rw [Finsupp.add_apply, OriginRuns.expStep_apply_of_ne 0 hi, OriginRuns.expStep_apply_of_ne p hi,
      Finsupp.single_apply, ite_eq_right (fun h => hi h.symm), add_zero]

theorem expStep_zero_injective (j : σ) :
    Function.Injective (OriginRuns.expStep 0 j : (σ →₀ ℕ) → σ →₀ ℕ) := by
  intro e e' h
  exact OriginRuns.expStep_injOn 0 j (Nat.zero_le e.degree) (Nat.zero_le e'.degree) h

/-- The degree of `e'' = expStep p j e` is `2 |e| - e_j - p`. -/
theorem degree_expStep_add (j : σ) {p : ℕ} {e : σ →₀ ℕ} (he : p ≤ e.degree) :
    (OriginRuns.expStep p j e).degree + p + e j = 2 * e.degree := by
  have h1 : (OriginRuns.expStep 0 j e).degree = (OriginRuns.expStep p j e).degree + p := by
    rw [expStep_zero_eq_add p j he, map_add, Finsupp.degree_single]
  have h2 : (OriginRuns.expStep 0 j e).degree = e.degree + (e.degree - e j) := by
    rw [expStep_zero_eq j e, map_add, Finsupp.degree_single]
  have hej := OriginRuns.apply_le_degree e j
  omega

/-! ### The chart on power series -/

/-- The origin of the `x_j`-chart on the variables: `x_j ↦ x_j` and `x_i ↦ x_j x_i` for `i ≠ j`. It is the image of the polynomial chart `pointChart j 0`. -/
noncomputable def seriesChartVar (j : σ) (i : σ) : MvPowerSeries σ k :=
  ((pointChart j (0 : σ → k) (MvPolynomial.X i) : MvPolynomial σ k) : MvPowerSeries σ k)

omit [Fintype σ] in
theorem constantCoeff_seriesChartVar (j i : σ) :
    MvPowerSeries.constantCoeff (seriesChartVar (k := k) j i) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, seriesChartVar, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq]
  by_cases h : i = j
  · rw [h, pointChart_X_self, MvPolynomial.constantCoeff_X]
  · rw [pointChart_X_of_ne _ h, map_mul, MvPolynomial.constantCoeff_X, zero_mul]

theorem hasSubst_seriesChartVar (j : σ) : MvPowerSeries.HasSubst (seriesChartVar (k := k) j) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_seriesChartVar j)

/-- The origin of the `x_j`-chart of the blowup of the origin, on power series. -/
noncomputable def seriesChart (j : σ) : MvPowerSeries σ k →ₐ[k] MvPowerSeries σ k :=
  MvPowerSeries.substAlgHom (hasSubst_seriesChartVar j)

theorem seriesChart_apply (j : σ) (g : MvPowerSeries σ k) :
    seriesChart j g = MvPowerSeries.subst (seriesChartVar j) g :=
  MvPowerSeries.substAlgHom_apply _ g

theorem aeval_seriesChartVar (j : σ) (g : MvPolynomial σ k) :
    MvPolynomial.aeval (seriesChartVar j) g =
      ((pointChart j (0 : σ → k) g : MvPolynomial σ k) : MvPowerSeries σ k) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.coe_C, ← MvPowerSeries.c_eq_algebraMap]
  | add f g hf hg => rw [map_add, map_add, hf, hg, MvPolynomial.coe_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.coe_mul]
    rfl

/-- On polynomials, the chart is the polynomial chart `pointChart j 0`. -/
theorem seriesChart_coe (j : σ) (g : MvPolynomial σ k) :
    seriesChart j (g : MvPowerSeries σ k) =
      ((pointChart j (0 : σ → k) g : MvPolynomial σ k) : MvPowerSeries σ k) := by
  rw [seriesChart, MvPowerSeries.substAlgHom_coe]
  exact aeval_seriesChartVar j g

/-- The chart sends the monomial `x ^ e` to `x ^ e'`, with `e'_j = |e|`. -/
theorem finsuppProd_seriesChartVar (j : σ) (e : σ →₀ ℕ) :
    (e.prod fun s n => seriesChartVar (k := k) j s ^ n) =
      MvPowerSeries.monomial (OriginRuns.expStep 0 j e) 1 := by
  have h := aeval_seriesChartVar (k := k) j (MvPolynomial.monomial e 1)
  rw [MvPolynomial.aeval_monomial, map_one, one_mul,
    OriginRuns.pointChart_monomial 0 j (Nat.zero_le _), pow_zero, one_mul,
    MvPolynomial.coe_monomial] at h
  exact h

/-- The coefficient of the image of `g` at `e'` is the coefficient of `g` at `e`. -/
theorem coeff_seriesChart_expStep (j : σ) (g : MvPowerSeries σ k) (e : σ →₀ ℕ) :
    coeff (OriginRuns.expStep 0 j e) (seriesChart j g) = coeff e g := by
  rw [seriesChart_apply, MvPowerSeries.coeff_subst (hasSubst_seriesChartVar j)]
  simp only [finsuppProd_seriesChartVar]
  rw [finsum_eq_single _ e]
  · rw [MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    rw [MvPowerSeries.coeff_monomial_ne (fun h => hd (expStep_zero_injective j h).symm),
      smul_zero]

/-- The image of `g` has no term outside the image of the map `e ↦ e'`. -/
theorem coeff_seriesChart_of_forall_ne (j : σ) (g : MvPowerSeries σ k) {d : σ →₀ ℕ}
    (hd : ∀ e, OriginRuns.expStep 0 j e ≠ d) : coeff d (seriesChart j g) = 0 := by
  rw [seriesChart_apply, MvPowerSeries.coeff_subst (hasSubst_seriesChartVar j)]
  simp only [finsuppProd_seriesChartVar]
  exact finsum_eq_zero_of_forall_eq_zero fun e => by
    rw [MvPowerSeries.coeff_monomial_ne (hd e).symm, smul_zero]

/-! ### The transform `g'` -/

open Classical in
/-- The series `g'` with `seriesChart j g = x_j ^ p g'` when `p ≤ ord g`. Its coefficient at `expStep p j e` is the coefficient of `g` at `e`, for `|e| ≥ p`, and its other coefficients are zero. -/
noncomputable def seriesOriginTransform (p : ℕ) (j : σ) (g : MvPowerSeries σ k) :
    MvPowerSeries σ k :=
  fun d => if h : ∃ e : σ →₀ ℕ, p ≤ e.degree ∧ OriginRuns.expStep p j e = d then coeff h.choose g
    else 0

omit [Fintype σ] [DecidableEq σ] in
open Classical in
theorem coeff_seriesOriginTransform (p : ℕ) (j : σ) (g : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    coeff d (seriesOriginTransform p j g) =
      if h : ∃ e : σ →₀ ℕ, p ≤ e.degree ∧ OriginRuns.expStep p j e = d then coeff h.choose g
      else 0 :=
  rfl

theorem coeff_seriesOriginTransform_expStep (j : σ) {p : ℕ} {g : MvPowerSeries σ k}
    {e : σ →₀ ℕ} (he : p ≤ e.degree) :
    coeff (OriginRuns.expStep p j e) (seriesOriginTransform p j g) = coeff e g := by
  have hex : ∃ e' : σ →₀ ℕ, p ≤ e'.degree ∧ OriginRuns.expStep p j e' = OriginRuns.expStep p j e :=
    ⟨e, he, rfl⟩
  rw [coeff_seriesOriginTransform, dite_eq_left hex]
  have hc := hex.choose_spec
  rw [OriginRuns.expStep_injOn p j hc.1 he hc.2]

theorem coeff_seriesOriginTransform_of_not (j : σ) {p : ℕ} {g : MvPowerSeries σ k}
    {d : σ →₀ ℕ} (h : ¬∃ e : σ →₀ ℕ, p ≤ e.degree ∧ OriginRuns.expStep p j e = d) :
    coeff d (seriesOriginTransform p j g) = 0 := by
  rw [coeff_seriesOriginTransform, dite_eq_right h]

/-- **The chart at the origin.** If `p ≤ ord g`, the origin of the `x_j`-chart sends `g` to `x_j ^ p g'`. -/
theorem seriesChart_eq_X_pow_mul (p : ℕ) (j : σ) {g : MvPowerSeries σ k}
    (hg : (p : ℕ∞) ≤ g.order) :
    seriesChart j g = MvPowerSeries.X j ^ p * seriesOriginTransform p j g := by
  ext d
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul]
  by_cases hd : ∃ e, OriginRuns.expStep 0 j e = d
  · obtain ⟨e, rfl⟩ := hd
    rw [coeff_seriesChart_expStep]
    by_cases he : p ≤ e.degree
    · rw [expStep_zero_eq_add p j he, ite_eq_left le_add_self, add_tsub_cancel_right,
        coeff_seriesOriginTransform_expStep j he]
    · have hlt : ((e.degree : ℕ) : ℕ∞) < g.order :=
        lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (not_le.mp he)) hg
      rw [MvPowerSeries.coeff_of_lt_order hlt]
      by_cases hle : Finsupp.single j p ≤ OriginRuns.expStep 0 j e
      · rw [ite_eq_left hle, coeff_seriesOriginTransform_of_not j]
        rintro ⟨e', he', heq⟩
        apply he
        have h1 : OriginRuns.expStep 0 j e' = OriginRuns.expStep 0 j e := by
          rw [expStep_zero_eq_add p j he', heq, tsub_add_cancel_of_le hle]
        have h2 : e' = e := expStep_zero_injective j h1
        rw [← h2]
        exact he'
      · rw [ite_eq_right hle]
  · push Not at hd
    rw [coeff_seriesChart_of_forall_ne j g hd]
    by_cases hle : Finsupp.single j p ≤ d
    · rw [ite_eq_left hle, coeff_seriesOriginTransform_of_not j]
      rintro ⟨e', he', heq⟩
      apply hd e'
      rw [expStep_zero_eq_add p j he', heq, tsub_add_cancel_of_le hle]
    · rw [ite_eq_right hle]

omit [Fintype σ] [DecidableEq σ] in
/-- A factor `x_j ^ p` can be cancelled. -/
theorem eq_of_X_pow_mul_eq (j : σ) {p : ℕ} {A B : MvPowerSeries σ k}
    (h : MvPowerSeries.X j ^ p * A = MvPowerSeries.X j ^ p * B) : A = B := by
  ext d
  have h1 := congrArg (coeff (d + Finsupp.single j p)) h
  simp only [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, le_add_self, ↓reduceIte,
    add_tsub_cancel_right, one_mul] at h1
  exact h1

/-- **The equation in the chart.** With `z = x_j z'`, the equation `z ^ p + g` becomes `x_j ^ p (z' ^ p + g')`. -/
theorem chart_X_pow_add_C_eq (j : σ) {p : ℕ} {g : MvPowerSeries σ k}
    (hg : (p : ℕ∞) ≤ g.order) :
    (Polynomial.C (MvPowerSeries.X j) * Polynomial.X) ^ p + Polynomial.C (seriesChart j g) =
      Polynomial.C (MvPowerSeries.X j ^ p) *
        (Polynomial.X ^ p + Polynomial.C (seriesOriginTransform p j g)) := by
  rw [seriesChart_eq_X_pow_mul p j hg, Polynomial.C_mul, Polynomial.C_pow]
  ring

/-! ### The order of `g'` -/

/-- A term `c x ^ e` of `g` with `|e| ≥ p` bounds the order of `g'` by `2 |e| - e_j - p`. -/
theorem order_seriesOriginTransform_le_of_coeff_ne_zero (j : σ) {p : ℕ}
    {g : MvPowerSeries σ k} {e : σ →₀ ℕ} (hge : coeff e g ≠ 0) (he : p ≤ e.degree) :
    (seriesOriginTransform p j g).order ≤ ((2 * e.degree - e j - p : ℕ) : ℕ∞) := by
  have hne : coeff (OriginRuns.expStep p j e) (seriesOriginTransform p j g) ≠ 0 := by
    rw [coeff_seriesOriginTransform_expStep j he]
    exact hge
  have h := MvPowerSeries.order_le hne
  have hd := degree_expStep_add j he
  have hdeg : (OriginRuns.expStep p j e).degree = 2 * e.degree - e j - p := by omega
  rw [hdeg] at h
  exact h

/-- **The bound on the order.** If `ord g = m ≥ p`, then `ord g' ≤ 2 m - p`. -/
theorem order_seriesOriginTransform_le (j : σ) {p m : ℕ} {g : MvPowerSeries σ k}
    (hg : g.order = m) (hp : p ≤ m) :
    (seriesOriginTransform p j g).order ≤ ((2 * m - p : ℕ) : ℕ∞) := by
  obtain ⟨e, hge, he⟩ :=
    MvPowerSeries.exists_coeff_ne_zero_and_order (f := g) (by rw [hg, ENat.toNat_natCast])
  rw [hg] at he
  have he' : e.degree = m := ENat.natCast_inj.mp he
  refine (order_seriesOriginTransform_le_of_coeff_ne_zero j hge (by omega)).trans ?_
  exact ENat.natCast_le_natCast.mpr (by omega)

/-- **The strict transform.** If `ord g = m`, then `x_j ^ (-m) g(x)` in the origin of the `x_j`-chart has order at most `m`. -/
theorem order_seriesOriginTransform_self_le (j : σ) {m : ℕ} {g : MvPowerSeries σ k}
    (hg : g.order = m) : (seriesOriginTransform m j g).order ≤ m := by
  have h := order_seriesOriginTransform_le j hg le_rfl
  rwa [show 2 * m - m = m by omega] at h

/-- If `ord g ≥ m`, then `ord g' ≥ m - p`. -/
theorem le_order_seriesOriginTransform (j : σ) {p m : ℕ} {g : MvPowerSeries σ k}
    (hg : (m : ℕ∞) ≤ g.order) : ((m - p : ℕ) : ℕ∞) ≤ (seriesOriginTransform p j g).order := by
  refine MvPowerSeries.nat_le_order fun d hd => ?_
  by_cases hex : ∃ e : σ →₀ ℕ, p ≤ e.degree ∧ OriginRuns.expStep p j e = d
  · obtain ⟨e, he, rfl⟩ := hex
    rw [coeff_seriesOriginTransform_expStep j he]
    have h1 := degree_expStep_add j he
    have hej := OriginRuns.apply_le_degree e j
    apply MvPowerSeries.coeff_of_lt_order
    exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega)) hg
  · exact coeff_seriesOriginTransform_of_not j hex

theorem seriesOriginTransform_ne_zero (j : σ) {p : ℕ} {g : MvPowerSeries σ k} (hg0 : g ≠ 0)
    (hp : (p : ℕ∞) ≤ g.order) : seriesOriginTransform p j g ≠ 0 := by
  obtain ⟨d, hd⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero g).mp hg0
  have hle : p ≤ d.degree := ENat.natCast_le_natCast.mp (hp.trans (MvPowerSeries.order_le hd))
  intro h0
  apply hd
  rw [← coeff_seriesOriginTransform_expStep j hle, h0, MvPowerSeries.coeff_zero]

/-! ### Cleanness and polynomials -/

/-- **No cleaning is necessary.** If `g` is clean for `p`, then `g'` is clean for `p`. -/
theorem isSeriesClean_seriesOriginTransform (j : σ) {p : ℕ} {g : MvPowerSeries σ k}
    (hc : IsSeriesClean p g) : IsSeriesClean p (seriesOriginTransform p j g) := by
  intro d hd
  by_cases hex : ∃ e : σ →₀ ℕ, p ≤ e.degree ∧ OriginRuns.expStep p j e = d
  · obtain ⟨e, he, rfl⟩ := hex
    rw [coeff_seriesOriginTransform_expStep j he]
    refine hc e ?_
    by_contra hne
    exact OriginRuns.not_dvd_expStep j he hne hd
  · exact coeff_seriesOriginTransform_of_not j hex

/-- For a polynomial `g` with all its terms of degree at least `p`, the series `g'` is the polynomial `originTransform p j g` of Volume 6, Proposition 4.3.4. -/
theorem seriesOriginTransform_coe (p : ℕ) (j : σ) {g : MvPolynomial σ k}
    (h : OriginRuns.DegreeGe p g) :
    seriesOriginTransform p j (g : MvPowerSeries σ k) =
      ((OriginRuns.originTransform p j g : MvPolynomial σ k) : MvPowerSeries σ k) := by
  have hp : (p : ℕ∞) ≤ (g : MvPowerSeries σ k).order := OriginRuns.le_ord_of_degreeGe h
  have h1 := seriesChart_eq_X_pow_mul p j hp
  rw [seriesChart_coe, OriginRuns.pointChart_eq_X_pow_mul_originTransform j h,
    MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_X] at h1
  exact (eq_of_X_pow_mul_eq j h1).symm

end Chart

end Singularity
