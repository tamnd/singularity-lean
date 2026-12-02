/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.LogJacobianParameters
import Singularity.Invariant.LogJacobianPowerSeries
import Singularity.Invariant.LogJacobianBlowup
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# The log-Jacobian ideal in the completion `k[[x]]`

Let `k` be a field of characteristic `p`, and let `E = V(∏_{l ∈ Δ} x_l)`. This file proves two
results of research note 03 in the power series ring `k[[x]]`.

**Theorem 3.11.** Let `π` be the `x_j`-chart of the point blowup at the origin, with translations
`t_i ∈ k`: the substitution `x_j ↦ x_j` and `x_i ↦ x_j (x_i + t_i)` for `i ≠ j`
(`pointChartSeries`). In the new coordinates `y_i = x_i' - t_i` the point `t` of the exceptional
divisor is the origin, so `k[[x]]` is the completion of the local ring at this point. The new
divisor is `Δ' = blowupDivisor Δ j t`. For each power series `g` with `π(g) = x_j^p g'`, the
theorem `span_X_pow_mul_logJacobianSeries_eq_map` says `(x_j^p) Θ'(g') = π(Θ_C(g)) k[[x]]`. The
translated points (`t_i ≠ 0`) and the point at the origin of the chart (`t = 0`) are both covered.
The points that are not `k`-rational are not covered.

**Corollary 3.8.** A regular system of parameters of `k[[x]]` adapted to `E` is given by power
series `a_i` with these properties (`IsAdaptedParamsSeries`):

* `a_l = u_l x_l` for each `l ∈ Δ`, with `u_l(0) ≠ 0`, so `u_l` is a unit of `k[[x]]`,
* `a_i(0) = 0` for each `i`,
* the matrix of the linear part of the `a_i` (`seriesLinearPart`) is invertible.

For each power series `G`, the ideals `Θ(G(a))` and `Θ(G)` have the same order and the same
monomial factor. For a clean polynomial `g ≠ 0` and a polynomial `G` with `G(a) = g + h^p` for a
power series `h`, this gives `ρ(g) ≤ d(G) ≤ ρ(g) + 1`.

## Main results

* `pderiv_subst`: the chain rule `∂_i f(a) = ∑_l (∂_l f)(a) ∂_i a_l` for power series `a_l`
  without constant terms.
* `span_X_pow_mul_logJacobianSeries_eq_map`, `mem_logJacobianSeries_iff_X_pow_mul_mem`:
  Theorem 3.11 in `k[[x]]`.
* `order_subst_eq`: a change of parameters keeps the order of each power series.
* `monomial_dvd_of_dvd_subst`: if `x^s` divides `f(a)` and `s` is supported in `Δ`, then `x^s`
  divides `f`.
* `le_order_logJacobianSeries_subst_iff`, `logJacobianSeries_subst_le_span_monomial_iff`:
  `Θ(G(a))` and `Θ(G)` have the same order and the same monomial factor, for each power series
  `G`.
* `logJacobianOrder_le_residualOrderAlong_of_paramsSeries`,
  `residualOrderAlong_le_logJacobianOrder_add_one_of_paramsSeries`: Corollary 3.8 for the
  parameters that are power series and a polynomial `G`.
* `residualOrderMaxParamsSeries_eq_or`: the maximum `d^max` of the residual order over these
  parameters and these `G` is `ρ` or `ρ + 1`.
* `residualOrderMaxParams_le_residualOrderMaxParamsSeries`: this maximum is at least the maximum
  over the polynomial parameters of `LogJacobianParameters`.

## What is not proved

The residual order `d`, the clean part and `ρ` are defined in the library only for polynomials.
So the corollary needs a polynomial `G` with `G(a) = g + h^p`. If `G` is a power series and not a
polynomial, the bound needs Theorem 3.7 of the note for power series, which is not in the
library. The points of the exceptional divisor that are not `k`-rational are not covered.

## References

* Research note 03, Sections 3.4 and 3.5: Corollary 3.8 and Theorem 3.11.
* Volume 7, Sections 3.1 and 3.2 of the handbook.
-/

open MvPowerSeries
open scoped Matrix

namespace Singularity

/-! ### The chain rule for the substitution of power series -/

section Chain

variable {σ k : Type*} [CommRing k] [Fintype σ]

omit [Fintype σ] in
/-- If `f` has order at least `n + 1`, then `∂_i f` has order at least `n`. -/
theorem natCast_le_order_pderiv {n : ℕ} {f : MvPowerSeries σ k}
    (h : ((n + 1 : ℕ) : ℕ∞) ≤ f.order) (i : σ) : (n : ℕ∞) ≤ (pderiv i f).order := by
  refine nat_le_order fun d hd => ?_
  have hd' : (d + Finsupp.single i 1).degree < n + 1 := by
    rw [map_add, Finsupp.degree_single]
    omega
  rw [coeff_pderiv, coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd') h), zero_mul]

/-- A substitution of power series without constant terms does not lower the order. -/
theorem order_le_order_subst {a : σ → MvPowerSeries σ k} (ha : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries σ k) : f.order ≤ (subst a f).order := by
  have h1 : (1 : ℕ∞) ≤ ⨅ i, (a i).order :=
    le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.mpr (ha i)
  calc f.order = 1 * f.order := (one_mul _).symm
    _ ≤ (⨅ i, (a i).order) * f.order := mul_le_mul' h1 le_rfl
    _ ≤ (subst a f).order := le_order_subst (hasSubst_of_constantCoeff_zero ha) f

/-- The chain rule for the evaluation of a polynomial at power series:
`∂_i P(a) = ∑_l (∂_l P)(a) ∂_i a_l`. -/
theorem pderiv_aeval_series_eq_sum (a : σ → MvPowerSeries σ k) (i : σ) (P : MvPolynomial σ k) :
    pderiv i (MvPolynomial.aeval a P) =
      ∑ l, MvPolynomial.aeval a (MvPolynomial.pderiv l P) * pderiv i (a l) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [Derivation.map_algebraMap]
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P m hP =>
    have hX : ∑ l, MvPolynomial.aeval a
        (MvPolynomial.pderiv l (MvPolynomial.X m : MvPolynomial σ k)) * pderiv i (a l) =
          pderiv i (a m) := by
      rw [Finset.sum_eq_single m (fun (l : σ) _ (hl : l ≠ m) => by
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hl), map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ m) h), MvPolynomial.pderiv_X_self, map_one, one_mul]
    have e : ∀ l, MvPolynomial.aeval a (MvPolynomial.pderiv l (P * MvPolynomial.X m)) *
        pderiv i (a l) = MvPolynomial.aeval a (MvPolynomial.pderiv l P) * pderiv i (a l) * a m +
          MvPolynomial.aeval a P * (MvPolynomial.aeval a (MvPolynomial.pderiv l
            (MvPolynomial.X m : MvPolynomial σ k)) * pderiv i (a l)) := fun l => by
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hX, ← hP, map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul]
    ring

/-- **The chain rule in `k[[x]]`.** For power series `a_l` without constant terms,
`∂_i f(a) = ∑_l (∂_l f)(a) ∂_i a_l`. The proof compares the coefficients of degree `e`: the
truncation `P` of `f` at the degree `|e| + 2` is a polynomial, and the rest `f - P` does not
change these coefficients. -/
theorem pderiv_subst {a : σ → MvPowerSeries σ k} (ha : ∀ l, constantCoeff (a l) = 0) (i : σ)
    (f : MvPowerSeries σ k) :
    pderiv i (subst a f) = ∑ l, subst a (pderiv l f) * pderiv i (a l) := by
  have hS := hasSubst_of_constantCoeff_zero ha
  ext e
  set N := e.degree + 2 with hN
  set P : MvPolynomial σ k := truncTotal N f with hP
  have hr : ((N : ℕ) : ℕ∞) ≤ (f - (P : MvPowerSeries σ k)).order := nat_le_order fun d hd => by
    rw [map_sub, MvPolynomial.coeff_coe, hP, coeff_truncTotal _ hd, sub_self]
  have hpoly : pderiv i (subst a (P : MvPowerSeries σ k)) =
      ∑ l, subst a (pderiv l (P : MvPowerSeries σ k)) * pderiv i (a l) := by
    rw [subst_coe, pderiv_aeval_series_eq_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pderiv_coe, subst_coe]
  have h1 : coeff e (pderiv i (subst a (f - (P : MvPowerSeries σ k)))) = 0 := by
    rw [coeff_pderiv, coeff_of_lt_order, zero_mul]
    refine lt_of_lt_of_le ?_ (hr.trans (order_le_order_subst ha _))
    have : (e + Finsupp.single i 1).degree < N := by
      rw [map_add, Finsupp.degree_single]
      omega
    exact_mod_cast this
  have h2 : ∀ l, coeff e (subst a (pderiv l (f - (P : MvPowerSeries σ k))) * pderiv i (a l)) =
      0 := fun l => by
    apply coeff_of_lt_order
    have h3 : ((e.degree + 1 : ℕ) : ℕ∞) ≤
        (subst a (pderiv l (f - (P : MvPowerSeries σ k)))).order :=
      (natCast_le_order_pderiv hr l).trans (order_le_order_subst ha _)
    refine lt_of_lt_of_le ?_ (h3.trans (le_self_add.trans le_order_mul))
    exact_mod_cast Nat.lt_succ_self _
  have hlin : ∀ g h : MvPowerSeries σ k,
      pderiv i (subst a (g + h)) - ∑ l, subst a (pderiv l (g + h)) * pderiv i (a l) =
        (pderiv i (subst a g) - ∑ l, subst a (pderiv l g) * pderiv i (a l)) +
          (pderiv i (subst a h) - ∑ l, subst a (pderiv l h) * pderiv i (a l)) := by
    intro g h
    simp only [subst_add hS, map_add, add_mul, Finset.sum_add_distrib]
    ring
  rw [← sub_eq_zero, ← map_sub]
  have hf : f = (P : MvPowerSeries σ k) + (f - (P : MvPowerSeries σ k)) := (add_sub_cancel _ _).symm
  rw [hf, hlin, hpoly, sub_self, zero_add, map_sub, h1, map_sum,
    Finset.sum_eq_zero fun l _ => h2 l, sub_self]

end Chain

/-! ### The chart of the point blowup in `k[[x]]` -/

section ChartSeries

variable {σ k : Type*} [CommRing k] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
/-- The coercion of `k[x]` to `k[[x]]` commutes with the evaluation at polynomials. -/
theorem coe_aeval_eq (b : σ → MvPolynomial σ k) (P : MvPolynomial σ k) :
    ((MvPolynomial.aeval b P : MvPolynomial σ k) : MvPowerSeries σ k) =
      MvPolynomial.aeval (fun i => (b i : MvPowerSeries σ k)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coe_C]
    rfl
  | add P Q hP hQ => rw [map_add, map_add, MvPolynomial.coe_add, hP, hQ]
  | mul_X P m hP =>
    rw [map_mul, map_mul, MvPolynomial.coe_mul, hP, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

omit [Fintype σ] [DecidableEq σ] in
/-- The constant term of a polynomial in `k[[x]]`. -/
theorem constantCoeff_coe (P : MvPolynomial σ k) :
    constantCoeff (P : MvPowerSeries σ k) = MvPolynomial.constantCoeff P := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, MvPolynomial.constantCoeff_eq]

/-- The image `π(x_i)` of a variable under the chart of the point blowup, as a power series:
`x_j` for `i = j`, and `x_j (x_i + t_i)` for `i ≠ j`. -/
noncomputable def pointChartImage (j : σ) (t : σ → k) (i : σ) : MvPowerSeries σ k :=
  ((pointChart j t (MvPolynomial.X i) : MvPolynomial σ k) : MvPowerSeries σ k)

omit [Fintype σ] in
theorem constantCoeff_pointChartImage (j : σ) (t : σ → k) (i : σ) :
    constantCoeff (pointChartImage j t i) = 0 := by
  rw [pointChartImage, constantCoeff_coe]
  by_cases hij : i = j
  · subst hij
    rw [pointChart_X_self, MvPolynomial.constantCoeff_X]
  · rw [pointChart_X_of_ne t hij, map_mul, MvPolynomial.constantCoeff_X, zero_mul]

omit [Fintype σ] in
theorem pointChartImage_self (j : σ) (t : σ → k) : pointChartImage j t j = X j := by
  rw [pointChartImage, pointChart_X_self, MvPolynomial.coe_X]

omit [Fintype σ] in
theorem pointChartImage_of_ne {i j : σ} (t : σ → k) (hij : i ≠ j) :
    pointChartImage j t i = X j * (X i + C (t i)) := by
  rw [pointChartImage, pointChart_X_of_ne t hij, MvPolynomial.coe_mul, MvPolynomial.coe_add,
    MvPolynomial.coe_X, MvPolynomial.coe_X, MvPolynomial.coe_C]

/-- **The `x_j`-chart of the point blowup in `k[[x]]`** with translations `t`: the substitution
`x_j ↦ x_j` and `x_i ↦ x_j (x_i + t_i)` for `i ≠ j`. -/
noncomputable def pointChartSeries (j : σ) (t : σ → k) :
    MvPowerSeries σ k →ₐ[k] MvPowerSeries σ k :=
  substAlgHom (hasSubst_of_constantCoeff_zero (constantCoeff_pointChartImage j t))

theorem pointChartSeries_apply (j : σ) (t : σ → k) (f : MvPowerSeries σ k) :
    pointChartSeries j t f = subst (pointChartImage j t) f := by
  rw [pointChartSeries, substAlgHom_apply]

theorem pointChartSeries_X (j : σ) (t : σ → k) (l : σ) :
    pointChartSeries j t (X l) = pointChartImage j t l := by
  rw [pointChartSeries_apply, subst_X (hasSubst_of_constantCoeff_zero
    (constantCoeff_pointChartImage j t))]

/-- The chart of `k[[x]]` extends the chart of `k[x]`. -/
theorem pointChartSeries_coe (j : σ) (t : σ → k) (P : MvPolynomial σ k) :
    pointChartSeries j t (P : MvPowerSeries σ k) = (pointChart j t P : MvPowerSeries σ k) := by
  rw [pointChartSeries_apply, subst_coe, pointChart, coe_aeval_eq]
  refine congrArg (fun b => MvPolynomial.aeval b P) (funext fun i => ?_)
  rw [pointChartImage, pointChart, MvPolynomial.aeval_X]

omit [Fintype σ] in
theorem pderiv_pointChartImage_of_ne {i j : σ} (hij : i ≠ j) (t : σ → k) (l : σ) :
    pderiv i (pointChartImage j t l) = if l = i then X j else 0 := by
  rw [pointChartImage, pderiv_coe, pderiv_pointChart_of_ne hij]
  by_cases h : l = i
  · subst h
    rw [ite_eq_left rfl, MvPolynomial.pderiv_X_self, map_one, mul_one, MvPolynomial.coe_X]
  · rw [ite_eq_right h, MvPolynomial.pderiv_X_of_ne h, map_zero, mul_zero, MvPolynomial.coe_zero]

theorem X_mul_pderiv_pointChartImage (j : σ) (t : σ → k) (l : σ) :
    X j * pderiv j (pointChartImage j t l) = pointChartImage j t l := by
  have h := X_mul_pderiv_pointChart j t (MvPolynomial.X l)
  rw [sum_X_mul_pderiv_X] at h
  rw [pointChartImage, pderiv_coe, ← MvPolynomial.coe_X, ← MvPolynomial.coe_mul, h]

/-- **Chain rule in `k[[x]]`** (research note 03, proof of Theorem 3.11): for `i ≠ j`,
`∂_i π(f) = x_j π(∂_i f)`. -/
theorem pderiv_pointChartSeries_of_ne {i j : σ} (hij : i ≠ j) (t : σ → k)
    (f : MvPowerSeries σ k) :
    pderiv i (pointChartSeries j t f) = X j * pointChartSeries j t (pderiv i f) := by
  rw [pointChartSeries_apply, pointChartSeries_apply,
    pderiv_subst (constantCoeff_pointChartImage j t),
    Finset.sum_eq_single i (fun l _ hl => by rw [pderiv_pointChartImage_of_ne hij, ite_eq_right hl,
      mul_zero]) (fun h => absurd (Finset.mem_univ i) h),
    pderiv_pointChartImage_of_ne hij, ite_eq_left rfl, mul_comm]

/-- **Chain rule in `k[[x]]`** (research note 03, proof of Theorem 3.11):
`x_j ∂_j π(f) = π(∑_m x_m ∂_m f)`. -/
theorem X_mul_pderiv_pointChartSeries (j : σ) (t : σ → k) (f : MvPowerSeries σ k) :
    X j * pderiv j (pointChartSeries j t f) = pointChartSeries j t (∑ m, X m * pderiv m f) := by
  rw [pointChartSeries_apply j t f, pderiv_subst (constantCoeff_pointChartImage j t),
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, pointChartSeries_X, pointChartSeries_apply, mul_left_comm,
    X_mul_pderiv_pointChartImage, mul_comm]

end ChartSeries

/-! ### Theorem 3.11 in `k[[x]]` -/

section LawSeries

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

/-- The ideal `Θ_C(g)` of research note 03, Definition 3.10, in `k[[x]]`: the ideal generated
by `x_i ∂_i g` for `i ∈ Δ` and by `x_m ∂_l g` for `l ∉ Δ` and each `m`. -/
noncomputable def logJacobianTangentSeries (Δ : Finset σ) (g : MvPowerSeries σ k) :
    Ideal (MvPowerSeries σ k) :=
  Ideal.span ((fun i => X i * pderiv i g) '' (Δ : Set σ) ∪
    (fun a : σ × σ => X a.1 * pderiv a.2 g) '' {a | a.2 ∉ Δ})

omit [DecidableEq σ] in
theorem X_mul_pderiv_mem_logJacobianTangentSeries {Δ : Finset σ} {i : σ} (hi : i ∈ Δ)
    (g : MvPowerSeries σ k) : X i * pderiv i g ∈ logJacobianTangentSeries Δ g :=
  Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)

omit [DecidableEq σ] in
theorem X_mul_pderiv_mem_logJacobianTangentSeries_of_notMem {Δ : Finset σ} {l : σ} (hl : l ∉ Δ)
    (m : σ) (g : MvPowerSeries σ k) : X m * pderiv l g ∈ logJacobianTangentSeries Δ g :=
  Ideal.subset_span (Or.inr ⟨(m, l), hl, rfl⟩)

omit [DecidableEq σ] in
theorem X_mul_pderiv_mem_logJacobianTangentSeries' (Δ : Finset σ) (i : σ)
    (g : MvPowerSeries σ k) : X i * pderiv i g ∈ logJacobianTangentSeries Δ g := by
  by_cases hi : i ∈ Δ
  · exact X_mul_pderiv_mem_logJacobianTangentSeries hi g
  · exact X_mul_pderiv_mem_logJacobianTangentSeries_of_notMem hi i g

omit [DecidableEq σ] in
/-- `Θ_C(g) ⊆ Θ(g)` in `k[[x]]`. -/
theorem logJacobianTangentSeries_le (Δ : Finset σ) (g : MvPowerSeries σ k) :
    logJacobianTangentSeries Δ g ≤ logJacobianSeries Δ g := by
  refine Ideal.span_le.mpr ?_
  rintro s (⟨i, hi, rfl⟩ | ⟨⟨m, l⟩, hl, rfl⟩)
  · exact X_mul_pderiv_mem_logJacobianSeries hi g
  · exact Ideal.mul_mem_left _ _ (pderiv_mem_logJacobianSeries hl g)

variable [DecidableEq k] [Fintype σ]

omit [DecidableEq k] in
/-- For `m ≠ j`, `π(x_m ∂_m g) = (x_m + t_m) ∂_m π(g)` in `k[[x]]`. -/
theorem pointChartSeries_X_mul_pderiv_of_ne {m j : σ} (hmj : m ≠ j) (t : σ → k)
    (g : MvPowerSeries σ k) :
    pointChartSeries j t (X m * pderiv m g) =
      (X m + C (t m)) * pderiv m (pointChartSeries j t g) := by
  rw [map_mul, pointChartSeries_X, pointChartImage_of_ne t hmj, pderiv_pointChartSeries_of_ne hmj]
  ring

omit [DecidableEq k] in
/-- `x_j ∂_j π(g) = ∑_m π(x_m ∂_m g)` in `k[[x]]`. -/
theorem X_mul_pderiv_pointChartSeries_eq_sum (j : σ) (t : σ → k) (g : MvPowerSeries σ k) :
    X j * pderiv j (pointChartSeries j t g) = ∑ m, pointChartSeries j t (X m * pderiv m g) := by
  rw [X_mul_pderiv_pointChartSeries, map_sum]

/-- Each `π(x_m ∂_m g)` is in `Θ'(π(g))`. -/
theorem pointChartSeries_X_mul_pderiv_mem (Δ : Finset σ) (j : σ) (t : σ → k)
    (g : MvPowerSeries σ k) (m : σ) :
    pointChartSeries j t (X m * pderiv m g) ∈
      logJacobianSeries (blowupDivisor Δ j t) (pointChartSeries j t g) := by
  have hne : ∀ m, m ≠ j → pointChartSeries j t (X m * pderiv m g) ∈
      logJacobianSeries (blowupDivisor Δ j t) (pointChartSeries j t g) := by
    intro m hmj
    rw [pointChartSeries_X_mul_pderiv_of_ne hmj]
    by_cases hm : m ∈ blowupDivisor Δ j t
    · have htm : t m = 0 := by
        rcases mem_blowupDivisor.mp hm with h | ⟨-, -, h⟩
        · exact absurd h hmj
        · exact h
      rw [htm, map_zero, add_zero]
      exact X_mul_pderiv_mem_logJacobianSeries hm _
    · exact Ideal.mul_mem_left _ _ (pderiv_mem_logJacobianSeries hm _)
  by_cases hmj : m = j
  · subst hmj
    have hj : m ∈ blowupDivisor Δ m t := mem_blowupDivisor.mpr (Or.inl rfl)
    have hsum := X_mul_pderiv_pointChartSeries_eq_sum m t g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hsum
    rw [← add_sub_cancel_right (pointChartSeries m t (X m * pderiv m g))
      (∑ l ∈ Finset.univ.erase m, pointChartSeries m t (X l * pderiv l g)), ← hsum]
    refine Ideal.sub_mem _ (X_mul_pderiv_mem_logJacobianSeries hj _)
      (Ideal.sum_mem _ fun l hl => ?_)
    exact hne l (Finset.ne_of_mem_erase hl)
  · exact hne m hmj

/-- For `l ∉ Δ`, `x_j π(∂_l g)` is in `Θ'(π(g))`. -/
theorem X_mul_pointChartSeries_pderiv_mem {Δ : Finset σ} {l : σ} (hl : l ∉ Δ) (j : σ)
    (t : σ → k) (g : MvPowerSeries σ k) :
    X j * pointChartSeries j t (pderiv l g) ∈
      logJacobianSeries (blowupDivisor Δ j t) (pointChartSeries j t g) := by
  by_cases hlj : l = j
  · subst hlj
    have := pointChartSeries_X_mul_pderiv_mem Δ l t g l
    rwa [map_mul, pointChartSeries_X, pointChartImage_self] at this
  · have hl' : l ∉ blowupDivisor Δ j t := by
      rw [mem_blowupDivisor]
      rintro (h | ⟨h, -, -⟩)
      · exact hlj h
      · exact hl h
    rw [← pderiv_pointChartSeries_of_ne hlj]
    exact pderiv_mem_logJacobianSeries hl' _

omit [DecidableEq k] in
/-- The chart sends `x_m` to `x_j` times a power series. -/
theorem exists_pointChartSeries_X_eq_X_mul (j : σ) (t : σ → k) (m : σ) :
    ∃ c, pointChartSeries j t (X m) = X j * c := by
  by_cases hmj : m = j
  · subst hmj
    exact ⟨1, by rw [pointChartSeries_X, pointChartImage_self, mul_one]⟩
  · exact ⟨_, by rw [pointChartSeries_X, pointChartImage_of_ne t hmj]⟩

/-- **Theorem 3.11 in `k[[x]]`, first inclusion**: `π(Θ_C(g)) ⊆ Θ'(π(g))`, with `Θ'` the
log-Jacobian ideal for the new divisor `Δ' = blowupDivisor Δ j t`. -/
theorem map_pointChartSeries_logJacobianTangentSeries_le (Δ : Finset σ) (j : σ) (t : σ → k)
    (g : MvPowerSeries σ k) :
    Ideal.map (pointChartSeries j t) (logJacobianTangentSeries Δ g) ≤
      logJacobianSeries (blowupDivisor Δ j t) (pointChartSeries j t g) := by
  rw [logJacobianTangentSeries, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨s, (⟨i, -, rfl⟩ | ⟨⟨m, l⟩, hl, rfl⟩), rfl⟩
  · exact pointChartSeries_X_mul_pderiv_mem Δ j t g i
  · obtain ⟨c, hc⟩ := exists_pointChartSeries_X_eq_X_mul j t m
    show pointChartSeries j t (X m * pderiv l g) ∈ _
    rw [map_mul, hc, mul_assoc, mul_left_comm]
    exact Ideal.mul_mem_left _ _ (X_mul_pointChartSeries_pderiv_mem hl j t g)

/-- **Theorem 3.11 in `k[[x]]`, second inclusion**: `u Θ'(π(g)) ⊆ π(Θ_C(g))`, with
`u = blowupUnit Δ j t` seen in `k[[x]]`. -/
theorem span_mul_logJacobianSeries_pointChartSeries_le (Δ : Finset σ) (j : σ) (t : σ → k)
    (g : MvPowerSeries σ k) :
    Ideal.span {((blowupUnit Δ j t : MvPolynomial σ k) : MvPowerSeries σ k)} *
        logJacobianSeries (blowupDivisor Δ j t) (pointChartSeries j t g) ≤
      Ideal.map (pointChartSeries j t) (logJacobianTangentSeries Δ g) := by
  set M := Ideal.map (pointChartSeries j t) (logJacobianTangentSeries Δ g)
  set U : MvPowerSeries σ k := ((blowupUnit Δ j t : MvPolynomial σ k) : MvPowerSeries σ k)
  have hM : ∀ x ∈ logJacobianTangentSeries Δ g, pointChartSeries j t x ∈ M :=
    fun x hx => Ideal.mem_map_of_mem _ hx
  rw [logJacobianSeries, Ideal.span_singleton_mul_le_iff]
  intro z hz
  refine Submodule.span_induction (p := fun z _ => U * z ∈ M) ?_ ?_ ?_ ?_ hz
  · rintro s (⟨i, hi, rfl⟩ | ⟨l, hl, rfl⟩)
    · dsimp only
      refine Ideal.mul_mem_left _ _ ?_
      rcases mem_blowupDivisor.mp hi with rfl | ⟨hiΔ, hij, hti⟩
      · rw [X_mul_pderiv_pointChartSeries_eq_sum]
        exact Ideal.sum_mem _ fun m _ => hM _ (X_mul_pderiv_mem_logJacobianTangentSeries' Δ m g)
      · have := pointChartSeries_X_mul_pderiv_of_ne hij t g
        rw [hti, map_zero, add_zero] at this
        rw [← this]
        exact hM _ (X_mul_pderiv_mem_logJacobianTangentSeries hiΔ g)
    · dsimp only
      have hl' : l ∉ blowupDivisor Δ j t := hl
      have hlj : l ≠ j := fun h => hl' (mem_blowupDivisor.mpr (Or.inl h))
      by_cases hlΔ : l ∈ Δ
      · have htl : t l ≠ 0 := fun h => hl' (mem_blowupDivisor.mpr (Or.inr ⟨hlΔ, hlj, h⟩))
        have hmem : l ∈ Δ.filter (fun i => i ≠ j ∧ t i ≠ 0) :=
          Finset.mem_filter.mpr ⟨hlΔ, hlj, htl⟩
        have hU : U = (X l + C (t l)) *
            ((∏ i ∈ (Δ.filter (fun i => i ≠ j ∧ t i ≠ 0)).erase l,
              (MvPolynomial.X i + MvPolynomial.C (t i)) : MvPolynomial σ k) :
              MvPowerSeries σ k) := by
          rw [show U = ((blowupUnit Δ j t : MvPolynomial σ k) : MvPowerSeries σ k) from rfl,
            blowupUnit, ← Finset.mul_prod_erase _ _ hmem, MvPolynomial.coe_mul,
            MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_C]
        rw [hU, mul_comm (X l + C (t l)), mul_assoc, ← pointChartSeries_X_mul_pderiv_of_ne hlj]
        exact Ideal.mul_mem_left _ _ (hM _ (X_mul_pderiv_mem_logJacobianTangentSeries hlΔ g))
      · refine Ideal.mul_mem_left _ _ ?_
        rw [pderiv_pointChartSeries_of_ne hlj, ← pointChartImage_self j t, ← pointChartSeries_X,
          ← map_mul]
        exact hM _ (X_mul_pderiv_mem_logJacobianTangentSeries_of_notMem hlΔ j g)
  · rw [mul_zero]
    exact Ideal.zero_mem _
  · intro x y _ _ hx hy
    rw [mul_add]
    exact Ideal.add_mem _ hx hy
  · intro c x _ hx
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

end LawSeries

/-! ### Theorem 3.11 in `k[[x]]` over a field -/

section LawField

variable {σ k : Type*} [Field k] [DecidableEq σ] [DecidableEq k] [Fintype σ]

omit [Fintype σ] in
/-- The polynomial `u = blowupUnit Δ j t` is a unit of `k[[x]]`. -/
theorem isUnit_coe_blowupUnit (Δ : Finset σ) (j : σ) (t : σ → k) :
    IsUnit ((blowupUnit Δ j t : MvPolynomial σ k) : MvPowerSeries σ k) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe]
  exact isUnit_iff_ne_zero.mpr (constantCoeff_blowupUnit_ne_zero Δ j t)

/-- **Theorem 3.11 in `k[[x]]`, before the division by `x_j^p`**: `Θ'(π(g)) = π(Θ_C(g)) k[[x]]`
for each power series `g`. -/
theorem logJacobianSeries_pointChartSeries_eq (Δ : Finset σ) (j : σ) (t : σ → k)
    (g : MvPowerSeries σ k) :
    logJacobianSeries (blowupDivisor Δ j t) (pointChartSeries j t g) =
      Ideal.map (pointChartSeries j t) (logJacobianTangentSeries Δ g) := by
  refine le_antisymm ?_ (map_pointChartSeries_logJacobianTangentSeries_le Δ j t g)
  have h := span_mul_logJacobianSeries_pointChartSeries_le Δ j t g
  rwa [Ideal.span_singleton_eq_top.mpr (isUnit_coe_blowupUnit Δ j t), Ideal.top_mul] at h

variable (p : ℕ) [CharP k p] {Δ : Finset σ} {j : σ} {t : σ → k} {g g' : MvPowerSeries σ k}

/-- **Theorem 3.11 of research note 03 in `k[[x]]`.** Let `g` be a power series, and let
`π(g) = x_j^p g'` in the `x_j`-chart with translations `t`. Then
`(x_j^p) Θ'(g') = π(Θ_C(g)) k[[x]]`, with `Θ'` the log-Jacobian ideal for the new divisor
`Δ' = blowupDivisor Δ j t`. -/
theorem span_X_pow_mul_logJacobianSeries_eq_map (hg : pointChartSeries j t g = X j ^ p * g') :
    Ideal.span {X j ^ p} * logJacobianSeries (blowupDivisor Δ j t) g' =
      Ideal.map (pointChartSeries j t) (logJacobianTangentSeries Δ g) := by
  rw [← logJacobianSeries_pow_mul p, ← hg, logJacobianSeries_pointChartSeries_eq]

omit [DecidableEq k] [Fintype σ] in
/-- `x_j` is not a zero divisor of `k[[x]]`. -/
theorem X_pow_ne_zero_series (j : σ) (n : ℕ) : (X j : MvPowerSeries σ k) ^ n ≠ 0 := by
  refine pow_ne_zero n fun h => ?_
  have := congrArg (coeff (Finsupp.single j 1)) h
  simp [coeff_X] at this

/-- **Theorem 3.11 of research note 03 in `k[[x]]`, the form `Θ'(g') = x_j^(-p) π(Θ_C(g))`**:
a power series `f` is in `Θ'(g')` if and only if `x_j^p f` is in `π(Θ_C(g)) k[[x]]`. -/
theorem mem_logJacobianSeries_iff_X_pow_mul_mem (hg : pointChartSeries j t g = X j ^ p * g')
    (f : MvPowerSeries σ k) :
    f ∈ logJacobianSeries (blowupDivisor Δ j t) g' ↔
      X j ^ p * f ∈ Ideal.map (pointChartSeries j t) (logJacobianTangentSeries Δ g) := by
  rw [← span_X_pow_mul_logJacobianSeries_eq_map p hg, Ideal.mem_span_singleton_mul]
  constructor
  · intro hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨z, hz, hzf⟩
    rwa [← mul_left_cancel₀ (X_pow_ne_zero_series j p) hzf]

end LawField

/-! ### The order under a change of parameters in `k[[x]]` -/

section SeriesOrder

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- The matrix of the linear part of the power series `a_i`: the entry `(i, j)` is the
coefficient of `x_j` in `a_i`. -/
noncomputable def seriesLinearPart (a : σ → MvPowerSeries σ k) : Matrix σ σ k :=
  fun i j => coeff (Finsupp.single j 1) (a i)

omit [Fintype σ] [DecidableEq σ] in
/-- If `f` and `g` have the same coefficients in the degrees below `N`, and `g` has order
`m < N`, then `f` has order `m`. -/
theorem order_eq_of_coeff_eq {f g : MvPowerSeries σ k} {N m : ℕ} (hmN : m < N)
    (h : ∀ e : σ →₀ ℕ, e.degree < N → coeff e f = coeff e g) (hg : g.order = m) :
    f.order = m := by
  rw [order_eq_nat] at hg ⊢
  obtain ⟨⟨d, hd, hdm⟩, hlt⟩ := hg
  refine ⟨⟨d, by rwa [h d (by omega)], hdm⟩, fun e he => ?_⟩
  rw [h e (by omega), hlt e he]

/-- **A change of parameters keeps the order in `k[[x]]`.** Let `a_i` be power series without
constant terms, and let the linear part of the `a_i` be invertible. Then `f(a)` has the same
order as `f`. The proof truncates `f` and the `a_i` at the degree `ord(f) + 2` and uses
`ord_map_eq_of_linearPart` for the polynomials. -/
theorem order_subst_eq {a : σ → MvPowerSeries σ k} (ha : ∀ i, constantCoeff (a i) = 0)
    (hA : (seriesLinearPart a).det ≠ 0) (f : MvPowerSeries σ k) :
    (subst a f).order = f.order := by
  refine le_antisymm ?_ (order_le_order_subst ha f)
  rcases eq_or_ne f.order ⊤ with hf | hf
  · rw [hf]
    exact le_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hf
  have h0 : ∀ i, MvPolynomial.constantCoeff
      (MvPolynomial.aeval (fun i => truncTotal (m + 2) (a i))
        (MvPolynomial.X i : MvPolynomial σ k)) = 0 := fun i => by
    simp [constantCoeff_truncTotal_eq_ite, ha]
  have hlin : linearPart (MvPolynomial.aeval (fun i => truncTotal (m + 2) (a i))) =
      seriesLinearPart a := by
    ext i j
    simp only [linearPart, seriesLinearPart, MvPolynomial.aeval_X]
    exact coeff_truncTotal _ (by rw [Finsupp.degree_single]; omega)
  have hord : ord (MvPolynomial.aeval (fun i => truncTotal (m + 2) (a i))
      (truncTotal (m + 2) f)) = m := by
    rw [ord_map_eq_of_linearPart h0 (hlin ▸ hA), ord_def]
    refine order_eq_of_coeff_eq (N := m + 2) (by omega) (fun e he => ?_) hm.symm
    rw [MvPolynomial.coeff_coe, coeff_truncTotal _ he]
  have htr : truncTotal (m + 2) (subst a f) = truncTotal (m + 2)
      ((MvPolynomial.aeval (fun i => truncTotal (m + 2) (a i)) (truncTotal (m + 2) f) :
        MvPolynomial σ k) : MvPowerSeries σ k) := by
    rw [truncTotal_subst ha, subst_coe, coe_aeval_eq]
  rw [← hm]
  refine (order_eq_of_coeff_eq (N := m + 2) (by omega) (fun e he => ?_) hord).le
  rw [← coeff_truncTotal (subst a f) he, htr, coeff_truncTotal _ he]

/-- A change of parameters in `k[[x]]` is injective. -/
theorem eq_zero_of_subst_eq_zero {a : σ → MvPowerSeries σ k}
    (ha : ∀ i, constantCoeff (a i) = 0) (hA : (seriesLinearPart a).det ≠ 0)
    {f : MvPowerSeries σ k} (h : subst a f = 0) : f = 0 := by
  rw [← order_eq_top_iff, ← order_subst_eq ha hA f, h, order_zero]

end SeriesOrder

/-! ### The monomial factor under a change of parameters in `k[[x]]` -/

section SeriesDivisibility

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- The substitution `x_l ↦ 0` in `k[[x]]`. -/
noncomputable def killVarSeries (l : σ) : σ → MvPowerSeries σ k :=
  fun i => if i = l then 0 else X i

omit [Fintype σ] in
theorem killVarSeries_self (l : σ) : killVarSeries (k := k) l l = 0 := by
  simp [killVarSeries]

omit [Fintype σ] in
theorem killVarSeries_of_ne {i l : σ} (h : i ≠ l) : killVarSeries (k := k) l i = X i := by
  simp [killVarSeries, h]

omit [Fintype σ] in
theorem constantCoeff_killVarSeries (l i : σ) :
    constantCoeff (killVarSeries (k := k) l i) = 0 := by
  unfold killVarSeries
  split_ifs <;> simp

theorem hasSubst_killVarSeries (l : σ) : HasSubst (killVarSeries (k := k) l) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_killVarSeries l)

omit [Fintype σ] in
/-- The coefficients of `f(x_l = 0)`. -/
theorem coeff_subst_killVarSeries (l : σ) (n : σ →₀ ℕ) (f : MvPowerSeries σ k) :
    coeff n (subst (killVarSeries (k := k) l) f) = if n l = 0 then coeff n f else 0 := by
  have hc : killVarSeries l =
      (fun i => if i = l then (0 : k) else 1) • (X : σ → MvPowerSeries σ k) := by
    funext i
    simp only [killVarSeries, Pi.smul_apply']
    split_ifs <;> simp
  rw [hc, ← rescale_eq_subst, coeff_rescale]
  have hprod : (n.prod fun s m => (if s = l then (0 : k) else 1) ^ m) =
      if n l = 0 then 1 else 0 := by
    unfold Finsupp.prod
    split_ifs with hn
    · refine Finset.prod_eq_one fun s hs => ?_
      have hsl : s ≠ l := fun h => (Finsupp.mem_support_iff.mp hs) (h ▸ hn)
      simp [hsl]
    · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hn) (by simp [hn])
  rw [hprod]
  split_ifs <;> simp

omit [Fintype σ] in
/-- `x_l` divides `f` if and only if `f(x_l = 0) = 0`. -/
theorem X_dvd_iff_subst_killVarSeries (l : σ) (f : MvPowerSeries σ k) :
    X l ∣ f ↔ subst (killVarSeries (k := k) l) f = 0 := by
  rw [X_dvd_iff]
  constructor
  · intro h
    ext n
    rw [coeff_subst_killVarSeries, map_zero]
    split_ifs with hn
    · exact h n hn
    · rfl
  · intro h n hn
    have := congrArg (coeff n) h
    simpa [coeff_subst_killVarSeries, hn] using this

omit [Fintype σ] in
theorem coeff_single_mul_X_series (u : MvPowerSeries σ k) (j l : σ) :
    coeff (Finsupp.single j 1) (u * X l) = if j = l then constantCoeff u else 0 := by
  rw [show (X l : MvPowerSeries σ k) = monomial (Finsupp.single l 1) 1 from rfl,
    coeff_mul_monomial]
  by_cases hjl : j = l
  · subst hjl
    simp [coeff_zero_eq_constantCoeff_apply]
  · have hle : ¬ Finsupp.single l 1 ≤ Finsupp.single j 1 := fun h => by
      have := Finsupp.le_def.mp h l
      simp [hjl] at this
    simp [hle, hjl]

/-- The change of parameters `a` restricted to the hyperplane `x_l = 0`: `x_l` for `l`, and
`a_i(x_l = 0)` for `i ≠ l`. -/
noncomputable def restrictParamsSeries (a : σ → MvPowerSeries σ k) (l : σ) :
    σ → MvPowerSeries σ k :=
  fun i => if i = l then X l else subst (killVarSeries l) (a i)

omit [Fintype σ] in
theorem restrictParamsSeries_self (a : σ → MvPowerSeries σ k) (l : σ) :
    restrictParamsSeries a l l = X l := by
  simp [restrictParamsSeries]

omit [Fintype σ] in
theorem restrictParamsSeries_of_ne (a : σ → MvPowerSeries σ k) {i l : σ} (h : i ≠ l) :
    restrictParamsSeries a l i = subst (killVarSeries l) (a i) := by
  simp [restrictParamsSeries, h]

omit [Fintype σ] in
theorem constantCoeff_restrictParamsSeries {a : σ → MvPowerSeries σ k}
    (ha : ∀ i, constantCoeff (a i) = 0) (l i : σ) :
    constantCoeff (restrictParamsSeries a l i) = 0 := by
  rcases eq_or_ne i l with rfl | h
  · rw [restrictParamsSeries_self, constantCoeff_X]
  · rw [restrictParamsSeries_of_ne a h, ← coeff_zero_eq_constantCoeff_apply,
      coeff_subst_killVarSeries]
    simp [coeff_zero_eq_constantCoeff_apply, ha]

/-- The linear part of the restricted change is invertible. -/
theorem det_seriesLinearPart_restrictParamsSeries_ne_zero {a : σ → MvPowerSeries σ k} {l : σ}
    {u : MvPowerSeries σ k} (hu : a l = u * X l) (hA : (seriesLinearPart a).det ≠ 0) :
    (seriesLinearPart (restrictParamsSeries a l)).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hrow : ∀ i, ∑ j, seriesLinearPart (restrictParamsSeries a l) i j * v j = 0 := fun i =>
    congrFun hBv i
  have hvl : v l = 0 := by
    have h := hrow l
    simp only [seriesLinearPart, restrictParamsSeries_self, coeff_X] at h
    simpa [Finsupp.single_left_inj] using h
  refine hA (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩)
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rcases eq_or_ne i l with rfl | hi
  · simp only [seriesLinearPart, hu, coeff_single_mul_X_series]
    simp [hvl]
  · rw [← hrow i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j l with rfl | hj
    · rw [hvl, mul_zero, mul_zero]
    · simp [seriesLinearPart, restrictParamsSeries_of_ne a hi, coeff_subst_killVarSeries, hj]

/-- **`x_l` is not lost in `k[[x]]`.** Let `a` be a change of parameters with `a_l = u x_l`. If
`x_l` divides `f(a)`, then `x_l` divides `f`. -/
theorem X_dvd_of_X_dvd_subst {a : σ → MvPowerSeries σ k} (ha : ∀ i, constantCoeff (a i) = 0)
    (hA : (seriesLinearPart a).det ≠ 0) {l : σ} {u : MvPowerSeries σ k} (hu : a l = u * X l)
    {f : MvPowerSeries σ k} (h : X l ∣ subst a f) : X l ∣ f := by
  have hS := hasSubst_of_constantCoeff_zero ha
  have hK := hasSubst_killVarSeries (k := k) l
  have hb0 := constantCoeff_restrictParamsSeries ha l
  have hB := hasSubst_of_constantCoeff_zero hb0
  rw [X_dvd_iff_subst_killVarSeries] at h ⊢
  refine eq_zero_of_subst_eq_zero hb0 (det_seriesLinearPart_restrictParamsSeries_ne_zero hu hA) ?_
  rw [subst_comp_subst_apply hK hB, ← h, subst_comp_subst_apply hS hK]
  refine congrArg (fun c => subst c f) (funext fun i => ?_)
  rcases eq_or_ne i l with hi | hi
  · subst hi
    rw [killVarSeries_self, ← substAlgHom_apply hB, map_zero, hu, subst_mul hK, subst_X hK,
      killVarSeries_self, mul_zero]
  · rw [killVarSeries_of_ne hi, subst_X hB, restrictParamsSeries_of_ne a hi]

omit [Fintype σ] in
theorem X_ne_zero_series (l : σ) : (X l : MvPowerSeries σ k) ≠ 0 := by
  simpa using X_pow_ne_zero_series (k := k) l 1

theorem X_pow_dvd_of_X_pow_dvd_subst {a : σ → MvPowerSeries σ k}
    (ha : ∀ i, constantCoeff (a i) = 0) (hA : (seriesLinearPart a).det ≠ 0) {l : σ}
    {u : MvPowerSeries σ k} (hu0 : constantCoeff u ≠ 0) (hu : a l = u * X l) (n : ℕ)
    {f : MvPowerSeries σ k} (h : X l ^ n ∣ subst a f) : X l ^ n ∣ f := by
  have hS := hasSubst_of_constantCoeff_zero ha
  have hU : IsUnit u := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu0)
  induction n generalizing f with
  | zero => rw [pow_zero]; exact one_dvd f
  | succ n ih =>
    obtain ⟨g, rfl⟩ := X_dvd_of_X_dvd_subst ha hA hu
      ((dvd_pow_self (X l) n.succ_ne_zero).trans h)
    rw [subst_mul hS, subst_X hS, hu, pow_succ',
      show u * X l * subst a g = X l * (u * subst a g) by ring] at h
    have h1 : X l ^ n ∣ u * subst a g := (mul_dvd_mul_iff_left (X_ne_zero_series l)).mp h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (hU.dvd_mul_left.mp h1))

omit [Fintype σ] [DecidableEq σ] in
/-- `x^s` divides `f` if and only if each coefficient of `f` outside `s + ℕ^σ` is `0`. -/
theorem monomial_one_dvd_iff_series {s : σ →₀ ℕ} {f : MvPowerSeries σ k} :
    monomial s (1 : k) ∣ f ↔ ∀ m, ¬ s ≤ m → coeff m f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ m hm
    simp [coeff_monomial_mul, hm]
  · intro h
    let G : MvPowerSeries σ k := fun m => coeff (m + s) f
    have hG : ∀ n, coeff n G = coeff (n + s) f := fun n => rfl
    refine ⟨G, ?_⟩
    ext m
    rw [coeff_monomial_mul]
    split_ifs with hm
    · rw [one_mul, hG, tsub_add_cancel_of_le hm]
    · exact h m hm

omit [Fintype σ] [DecidableEq σ] in
theorem monomial_dvd_iff_forall_X_pow_dvd_series (s : σ →₀ ℕ) (f : MvPowerSeries σ k) :
    monomial s (1 : k) ∣ f ↔ ∀ l, X l ^ s l ∣ f := by
  rw [monomial_one_dvd_iff_series]
  simp only [X_pow_dvd_iff]
  constructor
  · intro h l m hml
    exact h m fun hsm => absurd (Finsupp.le_def.mp hsm l) (not_le.mpr hml)
  · intro h m hm
    simp only [Finsupp.le_def, not_forall, not_le] at hm
    obtain ⟨l, hl⟩ := hm
    exact h l m hl

/-- **The monomial factor is not lost in `k[[x]]`.** Let `a` be a change of parameters with
`a_l = u_l x_l` for each `l ∈ Δ`. If `x^s` divides `f(a)` and `s` is supported in `Δ`, then
`x^s` divides `f`. -/
theorem monomial_dvd_of_dvd_subst {Δ : Finset σ} {a u : σ → MvPowerSeries σ k}
    (hu : ∀ l ∈ Δ, constantCoeff (u l) ≠ 0 ∧ a l = u l * X l)
    (ha : ∀ i, constantCoeff (a i) = 0) (hA : (seriesLinearPart a).det ≠ 0) {s : σ →₀ ℕ}
    (hs : ∀ i, i ∉ Δ → s i = 0) {f : MvPowerSeries σ k} (h : monomial s (1 : k) ∣ subst a f) :
    monomial s (1 : k) ∣ f := by
  rw [monomial_dvd_iff_forall_X_pow_dvd_series] at h ⊢
  intro l
  by_cases hl : l ∈ Δ
  · exact X_pow_dvd_of_X_pow_dvd_subst ha hA (hu l hl).1 (hu l hl).2 _ (h l)
  · rw [hs l hl, pow_zero]
    exact one_dvd f

omit [Fintype σ] [DecidableEq σ] in
/-- `x^s` divides `x^s(a)` if `a_l = u_l x_l` for each `l ∈ Δ` and `s` is supported in `Δ`. -/
theorem monomial_dvd_subst_monomial {Δ : Finset σ} {a u : σ → MvPowerSeries σ k}
    (hS : HasSubst a) (hu : ∀ l ∈ Δ, a l = u l * X l) {s : σ →₀ ℕ}
    (hs : ∀ i, i ∉ Δ → s i = 0) : monomial s (1 : k) ∣ subst a (monomial s (1 : k)) := by
  rw [monomial_dvd_iff_forall_X_pow_dvd_series, subst_monomial hS, map_one, one_mul]
  intro l
  by_cases hl : s l = 0
  · rw [hl, pow_zero]
    exact one_dvd _
  · have hlΔ : l ∈ Δ := by
      by_contra h
      exact hl (hs l h)
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun i => a i ^ s i)
      (Finsupp.mem_support_iff.mpr hl))
    rw [hu l hlΔ, mul_pow]
    exact dvd_mul_left _ _

end SeriesDivisibility

/-! ### The log-Jacobian ideal under a change of parameters in `k[[x]]` -/

section SeriesJacobian

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ] {Δ : Finset σ}
  {φ : MvPowerSeries σ k →ₐ[k] MvPowerSeries σ k} {u : σ → MvPowerSeries σ k}

omit [DecidableEq σ] in
/-- The chain rule for the substitution, in the form of an algebra map:
`∂_i φ(G) = ∑_l φ(∂_l G) ∂_i φ(x_l)`. -/
theorem pderiv_substAlgHom {a : σ → MvPowerSeries σ k} (ha : ∀ i, constantCoeff (a i) = 0)
    (G : MvPowerSeries σ k) (i : σ) :
    pderiv i (substAlgHom (hasSubst_of_constantCoeff_zero ha) G) =
      ∑ l, substAlgHom (hasSubst_of_constantCoeff_zero ha) (pderiv l G) *
        pderiv i (substAlgHom (hasSubst_of_constantCoeff_zero ha) (X l : MvPowerSeries σ k)) := by
  simp only [substAlgHom_apply, subst_X (hasSubst_of_constantCoeff_zero ha)]
  exact pderiv_subst ha i G

omit [Fintype σ] [DecidableEq σ] in
/-- If `a` is a unit of `k[[x]]`, then `ord(a f) = ord(f)`. -/
theorem order_mul_of_constantCoeff_ne_zero {a : MvPowerSeries σ k} (ha : constantCoeff a ≠ 0)
    (f : MvPowerSeries σ k) : (a * f).order = f.order := by
  have h0 : a.order = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    have := order_le (d := 0) (f := a) (by rwa [coeff_zero_eq_constantCoeff_apply])
    simpa using this
  rw [order_mul, h0, zero_add]

/-- The coefficient `x_i` for `i ∈ Δ` and `1` for `i ∉ Δ` of the log derivation `x_i ∂_i` or
`∂_i`, in `k[[x]]`. -/
noncomputable def logCoordSeries (Δ : Finset σ) (i : σ) : MvPowerSeries σ k :=
  if i ∈ Δ then X i else 1

omit [Fintype σ] in
theorem logJacobianSeries_eq_span_range (Δ : Finset σ) (g : MvPowerSeries σ k) :
    logJacobianSeries Δ g = Ideal.span (Set.range fun i => logCoordSeries Δ i * pderiv i g) := by
  rw [logJacobianSeries]
  congr 1
  ext f
  simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_compl_iff, Set.mem_range,
    logCoordSeries]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨i, by simp [hi]⟩
    · exact ⟨j, by simp [hj]⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ Δ
    · exact Or.inl ⟨i, hi, by simp [hi]⟩
    · exact Or.inr ⟨i, hi, by simp [hi]⟩

omit [Fintype σ] in
theorem logCoordSeries_mul_pderiv_mem (Δ : Finset σ) (g : MvPowerSeries σ k) (i : σ) :
    logCoordSeries Δ i * pderiv i g ∈ logJacobianSeries Δ g := by
  rw [logJacobianSeries_eq_span_range]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- The matrix of the log derivations of the new parameters in `k[[x]]`. The entry `(i, l)` is
`e_i ∂_i u_l + δ_{il} u_l` for `l ∈ Δ` and `e_i ∂_i φ(x_l)` for `l ∉ Δ`. -/
noncomputable def logJacobianMatrixSeries (Δ : Finset σ)
    (φ : MvPowerSeries σ k →ₐ[k] MvPowerSeries σ k) (u : σ → MvPowerSeries σ k) :
    Matrix σ σ (MvPowerSeries σ k) :=
  fun i l => if l ∈ Δ then logCoordSeries Δ i * pderiv i (u l) + (if i = l then u l else 0)
    else logCoordSeries Δ i * pderiv i (φ (X l))

/-- The chain rule for the log derivations in `k[[x]]`. -/
theorem logCoordSeries_mul_pderiv_map
    (hchain : ∀ (G : MvPowerSeries σ k) (i : σ),
      pderiv i (φ G) = ∑ l, φ (pderiv l G) * pderiv i (φ (X l)))
    (hu : ∀ l ∈ Δ, φ (X l) = u l * X l) (G : MvPowerSeries σ k) (i : σ) :
    logCoordSeries Δ i * pderiv i (φ G) =
      ∑ l, logJacobianMatrixSeries Δ φ u i l * (logCoordSeries Δ l * φ (pderiv l G)) := by
  rw [hchain, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ Δ
  · rw [hu l hl, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rcases eq_or_ne i l with rfl | hil
    · simp only [logJacobianMatrixSeries, logCoordSeries, hl, reduceIte, pderiv_X_self]
      ring
    · simp only [logJacobianMatrixSeries, logCoordSeries, hl, hil, reduceIte,
        pderiv_X_of_ne (Ne.symm hil)]
      ring
  · simp only [logJacobianMatrixSeries, logCoordSeries, hl, reduceIte]
    ring

/-- `U Θ(φ(G)) ⊆ φ(Θ(G))` in `k[[x]]` for `U = ∏_{l ∈ Δ} u_l`. -/
theorem mul_mem_map_logJacobianSeries
    (hchain : ∀ (G : MvPowerSeries σ k) (i : σ),
      pderiv i (φ G) = ∑ l, φ (pderiv l G) * pderiv i (φ (X l)))
    (hu : ∀ l ∈ Δ, φ (X l) = u l * X l) (G : MvPowerSeries σ k)
    {f : MvPowerSeries σ k} (hf : f ∈ logJacobianSeries Δ (φ G)) :
    (∏ l ∈ Δ, u l) * f ∈ Ideal.map φ (logJacobianSeries Δ G) := by
  have hw : ∀ l, (∏ l ∈ Δ, u l) * (logCoordSeries Δ l * φ (pderiv l G)) ∈
      Ideal.map φ (logJacobianSeries Δ G) := fun l => by
    by_cases hl : l ∈ Δ
    · rw [← Finset.mul_prod_erase Δ u hl]
      have e : u l * (∏ l' ∈ Δ.erase l, u l') * (logCoordSeries Δ l * φ (pderiv l G)) =
          (∏ l' ∈ Δ.erase l, u l') * φ (X l * pderiv l G) := by
        rw [map_mul, hu l hl]
        simp only [logCoordSeries, hl, reduceIte]
        ring
      rw [e]
      exact Ideal.mul_mem_left _ _
        (Ideal.mem_map_of_mem φ (X_mul_pderiv_mem_logJacobianSeries hl G))
    · simp only [logCoordSeries, hl, reduceIte, one_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ (pderiv_mem_logJacobianSeries hl G))
  rw [logJacobianSeries_eq_span_range] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    show (∏ l ∈ Δ, u l) * (logCoordSeries Δ i * pderiv i (φ G)) ∈
      Ideal.map φ (logJacobianSeries Δ G)
    rw [logCoordSeries_mul_pderiv_map hchain hu, Finset.mul_sum]
    refine Ideal.sum_mem _ fun l _ => ?_
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hw l)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

/-- `D φ(Θ(G)) ⊆ Θ(φ(G))` in `k[[x]]` for the determinant `D` of the matrix of the log
derivations. -/
theorem det_mul_map_mem_logJacobianSeries
    (hchain : ∀ (G : MvPowerSeries σ k) (i : σ),
      pderiv i (φ G) = ∑ l, φ (pderiv l G) * pderiv i (φ (X l)))
    (hu : ∀ l ∈ Δ, φ (X l) = u l * X l) (G : MvPowerSeries σ k)
    {f : MvPowerSeries σ k} (hf : f ∈ Ideal.map φ (logJacobianSeries Δ G)) :
    (logJacobianMatrixSeries Δ φ u).det * f ∈ logJacobianSeries Δ (φ G) := by
  set M := logJacobianMatrixSeries Δ φ u
  set w : σ → MvPowerSeries σ k := fun l => logCoordSeries Δ l * φ (pderiv l G)
  have hθ : (fun i => logCoordSeries Δ i * pderiv i (φ G)) = M *ᵥ w := by
    funext i
    show logCoordSeries Δ i * pderiv i (φ G) = (M *ᵥ w) i
    rw [logCoordSeries_mul_pderiv_map hchain hu]
    rfl
  have hDw : ∀ l, M.det * w l ∈ logJacobianSeries Δ (φ G) := fun l => by
    have e : M.det • w = M.adjugate *ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← hθ] at e
    have e' := congrFun e l
    simp only [Pi.smul_apply, smul_eq_mul] at e'
    rw [e']
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (logCoordSeries_mul_pderiv_mem Δ _ i)
  rw [logJacobianSeries_eq_span_range, Ideal.map_span] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := hx
    show M.det * φ (logCoordSeries Δ l * pderiv l G) ∈ logJacobianSeries Δ (φ G)
    rw [map_mul]
    by_cases hl : l ∈ Δ
    · have e : M.det * (φ (logCoordSeries Δ l) * φ (pderiv l G)) = u l * (M.det * w l) := by
        simp only [w, logCoordSeries, hl, reduceIte, hu l hl]
        ring
      rw [e]
      exact Ideal.mul_mem_left _ _ (hDw l)
    · have e : φ (logCoordSeries Δ l) * φ (pderiv l G) = w l := by
        simp only [w, logCoordSeries, hl, reduceIte, map_one]
      rw [e]
      exact hDw l
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

/-- The constant term of `D` is not `0`: `D` is a unit of `k[[x]]`. -/
theorem constantCoeff_det_logJacobianMatrixSeries_ne_zero
    (hu : ∀ l ∈ Δ, constantCoeff (u l) ≠ 0 ∧ φ (X l) = u l * X l)
    (hA : (seriesLinearPart fun i => φ (X i)).det ≠ 0) :
    constantCoeff (logJacobianMatrixSeries Δ φ u).det ≠ 0 := by
  rw [RingHom.map_det]
  intro h
  obtain ⟨w, hw, hwM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have hcol : ∀ l, ∑ i, w i * constantCoeff (logJacobianMatrixSeries Δ φ u i l) = 0 := fun l =>
    congrFun hwM l
  have hcc : ∀ i, constantCoeff (logCoordSeries Δ i : MvPowerSeries σ k) =
      if i ∈ Δ then 0 else 1 := fun i => by
    by_cases hi : i ∈ Δ
    · simp [logCoordSeries, hi]
    · simp [logCoordSeries, hi]
  have hpd : ∀ (i : σ) (f : MvPowerSeries σ k),
      constantCoeff (pderiv i f) = coeff (Finsupp.single i 1) f := fun i f => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
    simp
  have hv : (seriesLinearPart fun i => φ (X i)) *ᵥ (fun i => if i ∈ Δ then 0 else w i) = 0 := by
    funext l
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hl : l ∈ Δ
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp only [seriesLinearPart, (hu l hl).2, coeff_single_mul_X_series]
      by_cases hil : i = l
      · simp [hil, hl]
      · simp [hil]
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans (hcol l)
      simp only [logJacobianMatrixSeries, hl, reduceIte, map_mul, hcc, hpd, seriesLinearPart]
      by_cases hi : i ∈ Δ
      · simp only [hi, reduceIte, mul_zero, zero_mul]
      · simp only [hi, reduceIte, one_mul]
        ring
  have hv0 : ∀ i, i ∉ Δ → w i = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨i, hi, hwi⟩ := hne
    refine hA (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, fun h0 => hwi ?_, hv⟩)
    have := congrFun h0 i
    simpa [hi] using this
  refine hw (funext fun l => ?_)
  by_cases hl : l ∈ Δ
  · have h1 := hcol l
    rw [Finset.sum_eq_single l] at h1
    · simp only [logJacobianMatrixSeries, hl, reduceIte, map_add, map_mul, hcc] at h1
      simp only [zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right (hu l hl).1
    · intro i _ hil
      by_cases hi : i ∈ Δ
      · simp only [logJacobianMatrixSeries, hl, hil, reduceIte, map_mul, hcc, hi,
          zero_mul, add_zero, mul_zero]
      · rw [hv0 i hi, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  · exact hv0 l hl

end SeriesJacobian

/-! ### Corollary 3.8 with parameters that are power series -/

section SeriesCorollary

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ] (p : ℕ) [CharP k p]
  {Δ : Finset σ} {a : σ → MvPowerSeries σ k}

/-- **A regular system of parameters of `k[[x]]` adapted to `E`**, given by power series `a_i`:
`a_l = u_l x_l` with `u_l(0) ≠ 0` for each `l ∈ Δ`, `a_i(0) = 0` for each `i`, and the linear
part of the `a_i` is invertible. -/
def IsAdaptedParamsSeries (Δ : Finset σ) (a : σ → MvPowerSeries σ k) : Prop :=
  (∃ u : σ → MvPowerSeries σ k, ∀ l ∈ Δ, constantCoeff (u l) ≠ 0 ∧ a l = u l * X l) ∧
    (∀ i, constantCoeff (a i) = 0) ∧ (seriesLinearPart a).det ≠ 0

omit [Fintype σ] [DecidableEq σ] in
/-- A lower bound on the order of the generators of an ideal of `k[[x]]` holds on the ideal. -/
theorem le_order_of_mem_span {S : Set (MvPowerSeries σ k)} {n : ℕ∞}
    (h : ∀ s ∈ S, n ≤ s.order) {f : MvPowerSeries σ k} (hf : f ∈ Ideal.span S) : n ≤ f.order := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [order_zero]; exact le_top
  | add x y _ _ hx hy => exact (le_min hx hy).trans min_order_le_add
  | smul c x _ hx =>
    rw [smul_eq_mul]
    exact (hx.trans le_add_self).trans le_order_mul

/-- **`Θ(G(a))` and `Θ(G)` have the same order in `k[[x]]`**, for parameters `a` adapted to
`E`: a lower bound `n` on the order holds on `Θ(G(a))` if and only if it holds on `Θ(G)`. -/
theorem le_order_logJacobianSeries_subst_iff (hφ : IsAdaptedParamsSeries Δ a)
    (G : MvPowerSeries σ k) (n : ℕ∞) :
    (∀ f ∈ logJacobianSeries Δ (subst a G), n ≤ f.order) ↔
      ∀ f ∈ logJacobianSeries Δ G, n ≤ f.order := by
  obtain ⟨⟨u, hu⟩, h0, hA⟩ := hφ
  set φ : MvPowerSeries σ k →ₐ[k] MvPowerSeries σ k :=
    substAlgHom (hasSubst_of_constantCoeff_zero h0) with hφdef
  have hφX : ∀ i, φ (X i) = a i := fun i => by
    rw [hφdef, substAlgHom_apply, subst_X (hasSubst_of_constantCoeff_zero h0)]
  have hu' : ∀ l ∈ Δ, φ (X l) = u l * X l := fun l hl => by rw [hφX]; exact (hu l hl).2
  have hu'' : ∀ l ∈ Δ, constantCoeff (u l) ≠ 0 ∧ φ (X l) = u l * X l := fun l hl =>
    ⟨(hu l hl).1, hu' l hl⟩
  have hA' : (seriesLinearPart fun i => φ (X i)).det ≠ 0 := by simpa only [hφX] using hA
  have hchain : ∀ (G : MvPowerSeries σ k) (i : σ),
      pderiv i (φ G) = ∑ l, φ (pderiv l G) * pderiv i (φ (X l)) := pderiv_substAlgHom h0
  have hG : subst a G = φ G := (substAlgHom_apply _ G).symm
  have hord : ∀ f, (φ f).order = f.order := fun f => by
    rw [hφdef, substAlgHom_apply]
    exact order_subst_eq h0 hA f
  have hU : constantCoeff (∏ l ∈ Δ, u l) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun l hl => (hu l hl).1
  have hD := constantCoeff_det_logJacobianMatrixSeries_ne_zero hu'' hA'
  rw [hG]
  constructor
  · intro h f hf
    have h1 := h _ (det_mul_map_mem_logJacobianSeries hchain hu' G (Ideal.mem_map_of_mem φ hf))
    rwa [order_mul_of_constantCoeff_ne_zero hD, hord] at h1
  · intro h f hf
    have h2 := mul_mem_map_logJacobianSeries hchain hu' G hf
    rw [logJacobianSeries_eq_span_range, Ideal.map_span] at h2
    have h1 := le_order_of_mem_span (n := n) (fun _ hx => by
      obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
      rw [hord]
      exact h _ (logCoordSeries_mul_pderiv_mem Δ G i)) h2
    rwa [order_mul_of_constantCoeff_ne_zero hU] at h1

/-- **`Θ(G(a))` and `Θ(G)` have the same monomial factor in `k[[x]]`**, for parameters `a`
adapted to `E` and for `s` supported in `Δ`. -/
theorem logJacobianSeries_subst_le_span_monomial_iff (hφ : IsAdaptedParamsSeries Δ a)
    (G : MvPowerSeries σ k) {s : σ →₀ ℕ} (hs : ∀ i, i ∉ Δ → s i = 0) :
    logJacobianSeries Δ (subst a G) ≤ Ideal.span {monomial s (1 : k)} ↔
      logJacobianSeries Δ G ≤ Ideal.span {monomial s (1 : k)} := by
  obtain ⟨⟨u, hu⟩, h0, hA⟩ := hφ
  set φ : MvPowerSeries σ k →ₐ[k] MvPowerSeries σ k :=
    substAlgHom (hasSubst_of_constantCoeff_zero h0) with hφdef
  have hφX : ∀ i, φ (X i) = a i := fun i => by
    rw [hφdef, substAlgHom_apply, subst_X (hasSubst_of_constantCoeff_zero h0)]
  have hu' : ∀ l ∈ Δ, φ (X l) = u l * X l := fun l hl => by rw [hφX]; exact (hu l hl).2
  have hu'' : ∀ l ∈ Δ, constantCoeff (u l) ≠ 0 ∧ φ (X l) = u l * X l := fun l hl =>
    ⟨(hu l hl).1, hu' l hl⟩
  have hA' : (seriesLinearPart fun i => φ (X i)).det ≠ 0 := by simpa only [hφX] using hA
  have hchain : ∀ (G : MvPowerSeries σ k) (i : σ),
      pderiv i (φ G) = ∑ l, φ (pderiv l G) * pderiv i (φ (X l)) := pderiv_substAlgHom h0
  have hG : subst a G = φ G := (substAlgHom_apply _ G).symm
  have hUu : IsUnit (∏ l ∈ Δ, u l) := by
    rw [isUnit_iff_constantCoeff, map_prod]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun l hl => (hu l hl).1)
  have hDu : IsUnit (logJacobianMatrixSeries Δ φ u).det := by
    rw [isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr (constantCoeff_det_logJacobianMatrixSeries_ne_zero hu'' hA')
  have hmap : Ideal.map φ (Ideal.span {monomial s (1 : k)}) ≤ Ideal.span {monomial s (1 : k)} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton, hφdef,
      substAlgHom_apply]
    exact monomial_dvd_subst_monomial (hasSubst_of_constantCoeff_zero h0) (fun l hl => (hu l hl).2) hs
  rw [hG]
  constructor
  · intro h f hf
    have h1 := h (det_mul_map_mem_logJacobianSeries hchain hu' G (Ideal.mem_map_of_mem φ hf))
    rw [Ideal.mem_span_singleton] at h1 ⊢
    rw [hDu.dvd_mul_left, hφdef, substAlgHom_apply] at h1
    exact monomial_dvd_of_dvd_subst hu h0 hA hs h1
  · intro h f hf
    have h1 : (∏ l ∈ Δ, u l) * f ∈ Ideal.span {monomial s (1 : k)} :=
      hmap (Ideal.map_mono h (mul_mem_map_logJacobianSeries hchain hu' G hf))
    rw [Ideal.mem_span_singleton] at h1 ⊢
    exact hUu.dvd_mul_left.mp h1

omit [Fintype σ] [DecidableEq σ] in
/-- For a polynomial `g`, a lower bound `n` on the order holds on the ideal `Θ(g)` of `k[[x]]`
if and only if `n ≤ ord Θ(g)` in `k[x]`. -/
theorem le_order_logJacobianSeries_coe_iff (Δ : Finset σ) (g : MvPolynomial σ k) (n : ℕ∞) :
    (∀ f ∈ logJacobianSeries Δ (g : MvPowerSeries σ k), n ≤ f.order) ↔
      n ≤ idealOrd (logJacobian Δ g) := by
  rw [logJacobianSeries_coe]
  constructor
  · intro h
    refine le_idealOrd fun f hf => ?_
    rw [ord_def]
    exact h _ (Ideal.mem_map_of_mem _ hf)
  · intro h f hf
    refine le_order_of_mem_span ?_ hf
    rintro _ ⟨x, hx, rfl⟩
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, ← ord_def]
    exact h.trans (idealOrd_le_ord hx)

omit [Fintype σ] [DecidableEq σ] in
/-- For a polynomial `g`, the ideal `Θ(g)` of `k[[x]]` lies in `(x^s)` if and only if the ideal
`Θ(g)` of `k[x]` lies in `(x^s)`. -/
theorem logJacobianSeries_coe_le_span_monomial_iff (Δ : Finset σ) (g : MvPolynomial σ k)
    (s : σ →₀ ℕ) :
    logJacobianSeries Δ (g : MvPowerSeries σ k) ≤ Ideal.span {monomial s (1 : k)} ↔
      logJacobian Δ g ≤ Ideal.span {MvPolynomial.monomial s (1 : k)} := by
  rw [logJacobianSeries_coe]
  constructor
  · intro h f hf
    have h1 := h (Ideal.mem_map_of_mem MvPolynomial.coeToMvPowerSeries.ringHom hf)
    rw [Ideal.mem_span_singleton] at h1 ⊢
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, monomial_one_dvd_iff_series] at h1
    rw [monomial_one_dvd_iff]
    intro m hm
    by_contra hsm
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [← MvPolynomial.coeff_coe]; exact h1 m hsm)
  · intro h
    refine (Ideal.map_mono h).trans ?_
    rw [Ideal.map_span, Set.image_singleton, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_monomial]

variable {g G : MvPolynomial σ k} {h : MvPowerSeries σ k}

/-- **`Θ(G)` and `Θ(g)` have the same order** if `G(a) = g + h^p` in `k[[x]]` for parameters `a`
adapted to `E`. -/
theorem idealOrd_logJacobian_eq_of_paramsSeries (hφ : IsAdaptedParamsSeries Δ a)
    (hG : subst a (G : MvPowerSeries σ k) = (g : MvPowerSeries σ k) + h ^ p) :
    idealOrd (logJacobian Δ G) = idealOrd (logJacobian Δ g) := by
  have key : ∀ n : ℕ∞, n ≤ idealOrd (logJacobian Δ G) ↔ n ≤ idealOrd (logJacobian Δ g) :=
    fun n => by
      rw [← le_order_logJacobianSeries_coe_iff, ← le_order_logJacobianSeries_coe_iff,
        ← le_order_logJacobianSeries_subst_iff hφ, hG, logJacobianSeries_add_pow p]
  exact le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)

/-- **`Θ(G)` and `Θ(g)` have the same monomial factor** if `G(a) = g + h^p` in `k[[x]]` for
parameters `a` adapted to `E`, for `s` supported in `Δ`. -/
theorem logJacobian_le_span_monomial_iff_of_paramsSeries (hφ : IsAdaptedParamsSeries Δ a)
    (hG : subst a (G : MvPowerSeries σ k) = (g : MvPowerSeries σ k) + h ^ p) {s : σ →₀ ℕ}
    (hs : ∀ i, i ∉ Δ → s i = 0) :
    logJacobian Δ G ≤ Ideal.span {MvPolynomial.monomial s (1 : k)} ↔
      logJacobian Δ g ≤ Ideal.span {MvPolynomial.monomial s (1 : k)} := by
  rw [← logJacobianSeries_coe_le_span_monomial_iff, ← logJacobianSeries_coe_le_span_monomial_iff,
    ← logJacobianSeries_subst_le_span_monomial_iff hφ _ hs, hG, logJacobianSeries_add_pow p]

/-- **`ρ` does not depend on the parameters that are power series.** Let `g ≠ 0` be clean, let
`a` be a regular system of parameters of `k[[x]]` adapted to `E`, and let `G` be a polynomial with
`G(a) = g + h^p` for a power series `h`. Then the clean part of `G` has the same monomial factor
and the same `ρ` as `g`. -/
theorem logJacobianOrder_cleanPart_eq_of_paramsSeries (hφ : IsAdaptedParamsSeries Δ a)
    (hg : g ≠ 0) (hc : IsClean p g)
    (hG : subst a (G : MvPowerSeries σ k) = (g : MvPowerSeries σ k) + h ^ p) :
    divisorExponent Δ (cleanPart p G) = divisorExponent Δ g ∧
      logJacobianOrder Δ (cleanPart p G) = logJacobianOrder Δ g := by
  have hord : idealOrd (logJacobian Δ (cleanPart p G)) = idealOrd (logJacobian Δ g) := by
    rw [logJacobian_cleanPart, idealOrd_logJacobian_eq_of_paramsSeries p hφ hG]
  have hne : cleanPart p G ≠ 0 := by
    intro h0
    rw [h0, logJacobian_zero, idealOrd_bot] at hord
    exact idealOrd_logJacobian_ne_top p hg hc hord.symm
  have hs : ∀ s : σ →₀ ℕ, (∀ i, i ∉ Δ → s i = 0) →
      (logJacobian Δ g ≤ Ideal.span {MvPolynomial.monomial s (1 : k)} ↔
        logJacobian Δ (cleanPart p G) ≤ Ideal.span {MvPolynomial.monomial s (1 : k)}) :=
    fun s hs => by
      rw [logJacobian_cleanPart, logJacobian_le_span_monomial_iff_of_paramsSeries p hφ hG hs]
  exact ⟨divisorExponent_eq_of_logJacobian_le_iff p hg hc hne (isClean_cleanPart p G) hs,
    logJacobianOrder_eq_of_logJacobian_le_iff p hg hc hne (isClean_cleanPart p G) hs hord⟩

/-- **Corollary 3.8 of research note 03, lower bound**, for parameters that are power series:
`ρ(g) ≤ d(G)` if `G(a) = g + h^p`. -/
theorem logJacobianOrder_le_residualOrderAlong_of_paramsSeries (hφ : IsAdaptedParamsSeries Δ a)
    (hg : g ≠ 0) (hc : IsClean p g)
    (hG : subst a (G : MvPowerSeries σ k) = (g : MvPowerSeries σ k) + h ^ p) :
    logJacobianOrder Δ g ≤ residualOrderAlong Δ p G := by
  rw [← (logJacobianOrder_cleanPart_eq_of_paramsSeries p hφ hg hc hG).2,
    ← residualOrderAlong_cleanPart p Δ G]
  exact logJacobianOrder_le_residualOrderAlong p (isClean_cleanPart p G)

/-- **Corollary 3.8 of research note 03, upper bound**, for parameters that are power series:
`d(G) ≤ ρ(g) + 1` if `G(a) = g + h^p`. -/
theorem residualOrderAlong_le_logJacobianOrder_add_one_of_paramsSeries
    (hφ : IsAdaptedParamsSeries Δ a) (hg : g ≠ 0) (hc : IsClean p g)
    (hG : subst a (G : MvPowerSeries σ k) = (g : MvPowerSeries σ k) + h ^ p) :
    residualOrderAlong Δ p G ≤ logJacobianOrder Δ g + 1 := by
  rw [← (logJacobianOrder_cleanPart_eq_of_paramsSeries p hφ hg hc hG).2,
    ← residualOrderAlong_cleanPart p Δ G]
  exact residualOrderAlong_le_logJacobianOrder_add_one p (isClean_cleanPart p G)

/-- The variables are a system of parameters adapted to each `Δ`. -/
theorem isAdaptedParamsSeries_X : IsAdaptedParamsSeries Δ (X : σ → MvPowerSeries σ k) := by
  refine ⟨⟨fun _ => 1, fun l _ => ⟨by simp, by simp⟩⟩, fun i => by simp, ?_⟩
  have h1 : seriesLinearPart (X : σ → MvPowerSeries σ k) = 1 := by
    ext i j
    simp [seriesLinearPart, coeff_X, Matrix.one_apply, Finsupp.single_left_inj, eq_comm]
  rw [h1, Matrix.det_one]
  exact one_ne_zero

/-- A polynomial system of parameters adapted to `E` is a system of parameters of `k[[x]]`
adapted to `E`. -/
theorem isAdaptedParamsSeries_coe {φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k}
    (hφ : IsAdaptedParams Δ φ) :
    IsAdaptedParamsSeries Δ (fun i => (φ (MvPolynomial.X i) : MvPowerSeries σ k)) := by
  obtain ⟨⟨u, hu⟩, h0, hA⟩ := hφ
  refine ⟨⟨fun l => (u l : MvPowerSeries σ k), fun l hl => ⟨?_, ?_⟩⟩, fun i => ?_, ?_⟩
  · rw [constantCoeff_coe]
    exact (hu l hl).1
  · show (φ (MvPolynomial.X l) : MvPowerSeries σ k) = (u l : MvPowerSeries σ k) * X l
    rw [(hu l hl).2, MvPolynomial.coe_mul, MvPolynomial.coe_X]
  · rw [constantCoeff_coe]
    exact h0 i
  · have hlin : seriesLinearPart (fun i => (φ (MvPolynomial.X i) : MvPowerSeries σ k)) =
        linearPart φ := by
      ext i j
      simp only [seriesLinearPart, linearPart, MvPolynomial.coeff_coe]
    rwa [hlin]

omit [Fintype σ] [DecidableEq σ] in
/-- The substitution of the polynomials `φ(x_i)` in a polynomial `G` is `φ(G)`. -/
theorem subst_coe_eq_coe_map (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k)
    (G : MvPolynomial σ k) :
    subst (fun i => (φ (MvPolynomial.X i) : MvPowerSeries σ k)) (G : MvPowerSeries σ k) =
      ((φ G : MvPolynomial σ k) : MvPowerSeries σ k) := by
  have hφ : MvPolynomial.aeval (fun i => φ (MvPolynomial.X i)) = φ :=
    MvPolynomial.algHom_ext fun i => by simp
  rw [subst_coe, ← coe_aeval_eq, hφ]

/-- The residual orders of `g` in the regular systems of parameters of `k[[x]]` adapted to `E`:
the residual orders `d(G)` of the polynomials `G` with `G(a) = g + h^p` for a power series `h`. -/
def paramsSeriesResidualOrders (Δ : Finset σ) (p : ℕ) (g : MvPolynomial σ k) : Set ℕ∞ :=
  {d | ∃ (a : σ → MvPowerSeries σ k) (G : MvPolynomial σ k) (h : MvPowerSeries σ k),
    IsAdaptedParamsSeries Δ a ∧ subst a (G : MvPowerSeries σ k) = (g : MvPowerSeries σ k) + h ^ p ∧
      residualOrderAlong Δ p G = d}

/-- **The maximal residual order** `d^max` of `g` over the regular systems of parameters of
`k[[x]]` adapted to `E`, for the polynomials `G`. -/
noncomputable def residualOrderMaxParamsSeries (Δ : Finset σ) (p : ℕ) (g : MvPolynomial σ k) :
    ℕ∞ :=
  sSup (paramsSeriesResidualOrders Δ p g)

omit [CharP k p] in
/-- The polynomial systems of parameters give residual orders in the larger set. -/
theorem paramsResidualOrders_subset_paramsSeriesResidualOrders (g : MvPolynomial σ k) :
    paramsResidualOrders Δ p g ⊆ paramsSeriesResidualOrders Δ p g := by
  rintro _ ⟨φ, G, h, hφ, hG, rfl⟩
  refine ⟨_, G, (h : MvPowerSeries σ k), isAdaptedParamsSeries_coe hφ, ?_, rfl⟩
  rw [subst_coe_eq_coe_map, hG, MvPolynomial.coe_add, MvPolynomial.coe_pow]

omit [CharP k p] in
theorem residualOrderMaxParams_le_residualOrderMaxParamsSeries (g : MvPolynomial σ k) :
    residualOrderMaxParams Δ p g ≤ residualOrderMaxParamsSeries Δ p g :=
  sSup_le_sSup (paramsResidualOrders_subset_paramsSeriesResidualOrders p g)

omit [CharP k p] in
theorem residualOrderAlong_add_pow_mem_paramsSeriesResidualOrders (g : MvPolynomial σ k) :
    residualOrderAlong Δ p (g + 0 ^ p) ∈ paramsSeriesResidualOrders Δ p g :=
  paramsResidualOrders_subset_paramsSeriesResidualOrders p g
    (residualOrderAlong_add_pow_mem_paramsResidualOrders p g)

theorem le_logJacobianOrder_add_one_of_mem_paramsSeriesResidualOrders (hg : g ≠ 0)
    (hc : IsClean p g) {d : ℕ∞} (hd : d ∈ paramsSeriesResidualOrders Δ p g) :
    logJacobianOrder Δ g ≤ d ∧ d ≤ logJacobianOrder Δ g + 1 := by
  obtain ⟨a, G, h, hφ, hG, rfl⟩ := hd
  exact ⟨logJacobianOrder_le_residualOrderAlong_of_paramsSeries p hφ hg hc hG,
    residualOrderAlong_le_logJacobianOrder_add_one_of_paramsSeries p hφ hg hc hG⟩

/-- **The bound on `d^max` over power series parameters, lower half**: `ρ ≤ d^max`. -/
theorem logJacobianOrder_le_residualOrderMaxParamsSeries (hg : g ≠ 0) (hc : IsClean p g) :
    logJacobianOrder Δ g ≤ residualOrderMaxParamsSeries Δ p g :=
  (le_logJacobianOrder_add_one_of_mem_paramsSeriesResidualOrders p hg hc
    (residualOrderAlong_add_pow_mem_paramsSeriesResidualOrders p g)).1.trans
    (le_sSup (residualOrderAlong_add_pow_mem_paramsSeriesResidualOrders p g))

/-- **The bound on `d^max` over power series parameters, upper half**: `d^max ≤ ρ + 1`. -/
theorem residualOrderMaxParamsSeries_le_logJacobianOrder_add_one (hg : g ≠ 0)
    (hc : IsClean p g) : residualOrderMaxParamsSeries Δ p g ≤ logJacobianOrder Δ g + 1 :=
  sSup_le fun _ hd => (le_logJacobianOrder_add_one_of_mem_paramsSeriesResidualOrders p hg hc hd).2

/-- **`d^max ∈ {ρ, ρ + 1}`** over the regular systems of parameters of `k[[x]]` adapted to `E`. -/
theorem residualOrderMaxParamsSeries_eq_or (hg : g ≠ 0) (hc : IsClean p g) :
    residualOrderMaxParamsSeries Δ p g = logJacobianOrder Δ g ∨
      residualOrderMaxParamsSeries Δ p g = logJacobianOrder Δ g + 1 :=
  eq_or_eq_add_one_of_le_of_le (logJacobianOrder_ne_top p hg hc)
    (logJacobianOrder_le_residualOrderMaxParamsSeries p hg hc)
    (residualOrderMaxParamsSeries_le_logJacobianOrder_add_one p hg hc)

end SeriesCorollary

end Singularity
