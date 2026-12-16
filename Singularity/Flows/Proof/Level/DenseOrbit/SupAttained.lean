/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation

/-!
# Attained sup norms: series with all coefficients below `1`

This file is item L4-1a of the plan for Statement F (issue #1434). It gives the last step of the
proof that the sup norm of a series algebraically dependent on suitable integral series is
attained at a coefficient.

Series with integral coefficients whose coefficients all have absolute value below `1` form an
ideal of the series with integral coefficients. A polynomial whose coefficients have absolute
value at most `c`, evaluated at series with integral coefficients, has coefficients of absolute
value at most `c`. Together these give the step: let `y` be integral series whose polynomial
expressions `G(y)` have a coefficient at least as large as each coefficient of `G`. If a
polynomial `Q` over the polynomials in `y` has integral coefficients, its constant term has a
coefficient of absolute value `1`, and `Q(y, f)` has all coefficients below `1` for an integral
series `f`, then some coefficient of `f` has absolute value `1`.

## Main results

* `Singularity.Polydisc.valuation_coeff_mul_lt_one_of_integral`: the product of a series with
  all coefficients below `1` and an integral series has all coefficients below `1`.
* `Singularity.Polydisc.valuation_coeff_aeval_le`: coefficient bounds pass from a polynomial to
  its value at integral series.
* `Singularity.Polydisc.exists_valuation_coeff_eq_one_of_eval_lt`: the step above.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {σ P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- The product of a series with all coefficients of absolute value below `1` and a series with
integral coefficients has all coefficients of absolute value below `1`. -/
theorem valuation_coeff_mul_lt_one_of_integral {f g : MvPowerSeries σ P}
    (hf : ∀ u, w (coeff u f) < 1) (hg : HasIntegralCoeffs w g) (u : σ →₀ ℕ) :
    w (coeff u (f * g)) < 1 := by
  classical
  rw [coeff_mul]
  exact w.map_sum_lt one_ne_zero fun x _ => by
    rw [map_mul]
    calc w (coeff x.1 f) * w (coeff x.2 g) ≤ w (coeff x.1 f) * 1 := by gcongr; exact hg _
      _ < 1 := by rw [mul_one]; exact hf _

/-- A polynomial whose coefficients have absolute value at most `c`, evaluated at series with
integral coefficients, has coefficients of absolute value at most `c`. -/
theorem valuation_coeff_aeval_le {ι : Type*} {y : ι → MvPowerSeries σ P}
    (hy : ∀ l, HasIntegralCoeffs w (y l)) {G : MvPolynomial ι P} {c : ℝ≥0}
    (hG : ∀ m, w (G.coeff m) ≤ c) (u : σ →₀ ℕ) :
    w (coeff u (MvPolynomial.aeval y G)) ≤ c := by
  classical
  rw [G.as_sum, map_sum, map_sum]
  refine w.map_sum_le fun v _ => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul]
  calc w (G.coeff v) * w (coeff u (v.prod fun i e => y i ^ e)) ≤ c * 1 :=
        mul_le_mul' (hG v) (HasIntegralCoeffs.finsuppProd hy v u)
    _ = c := mul_one c

/-- Let `y` be series with integral coefficients such that every polynomial expression `G(y)` has
a coefficient at least as large as each coefficient of `G`. Let `Q` be a polynomial over the
polynomials in `y` with integral coefficients, whose constant term has a coefficient of absolute
value `1`. If `Q(y, f)` has all coefficients below `1` for a series `f` with integral
coefficients, then some coefficient of `f` has absolute value `1`. -/
theorem exists_valuation_coeff_eq_one_of_eval_lt {ι : Type*}
    {y : ι → MvPowerSeries σ P} (hy : ∀ l, HasIntegralCoeffs w (y l))
    (hdom : ∀ (G : MvPolynomial ι P) u,
      ∃ u', w (G.coeff u) ≤ w (coeff u' (MvPolynomial.aeval y G)))
    {f : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f) {Q : Polynomial (MvPolynomial ι P)}
    (hQ : ∀ i m, w ((Q.coeff i).coeff m) ≤ 1) (hQ0 : ∃ m, w ((Q.coeff 0).coeff m) = 1)
    (hlt : ∀ u, w (coeff u (Q.eval₂ (MvPolynomial.aeval y).toRingHom f)) < 1) :
    ∃ u, w (coeff u f) = 1 := by
  by_contra hne
  simp only [not_exists] at hne
  have hf1 : ∀ u, w (coeff u f) < 1 := fun u => lt_of_le_of_ne (hf u) (hne u)
  -- The terms of positive degree have all coefficients below `1`.
  have hterm : ∀ i u,
      w (coeff u (MvPolynomial.aeval y (Q.coeff (i + 1)) * f ^ (i + 1))) < 1 := by
    intro i u
    rw [pow_succ', mul_left_comm]
    exact valuation_coeff_mul_lt_one_of_integral hf1
      (HasIntegralCoeffs.mul (valuation_coeff_aeval_le hy (hQ (i + 1))) (hf.pow i)) u
  -- So the constant term has all coefficients below `1`.
  have h0 : MvPolynomial.aeval y (Q.coeff 0) = Q.eval₂ (MvPolynomial.aeval y).toRingHom f -
      ∑ i ∈ Finset.range Q.natDegree, MvPolynomial.aeval y (Q.coeff (i + 1)) * f ^ (i + 1) := by
    rw [eq_sub_iff_add_eq, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ']
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pow_zero, mul_one]
    exact add_comm _ _
  obtain ⟨m, hm⟩ := hQ0
  obtain ⟨u, hu⟩ := hdom (Q.coeff 0) m
  have hlt0 : w (coeff u (MvPolynomial.aeval y (Q.coeff 0))) < 1 := by
    rw [h0, map_sub, map_sum]
    exact lt_of_le_of_lt (w.map_sub _ _)
      (max_lt (hlt u) (w.map_sum_lt one_ne_zero fun i _ => hterm i u))
  rw [hm] at hu
  exact absurd hu (not_le.mpr hlt0)

/-- An inhabitant over any valued field, for example in model `B` or `B_p`: the variables
`y = X`, whose polynomial expressions are the polynomials themselves, the series `f = X i` and
`Q = T - X i`, so that `Q(y, f) = 0`. -/
example (i : σ) : ∃ u, w (coeff u (X i : MvPowerSeries σ P)) = 1 := by
  classical
  have hX : ∀ G : MvPolynomial σ P,
      MvPolynomial.aeval (X : σ → MvPowerSeries σ P) G = (G : MvPowerSeries σ P) := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => simp [MvPowerSeries.algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p l hp => simp [hp]
  have hy : ∀ l, HasIntegralCoeffs w (X l : MvPowerSeries σ P) := fun l u => by
    rw [coeff_X]
    split_ifs <;> simp
  refine exists_valuation_coeff_eq_one_of_eval_lt hy
    (fun G u => ⟨u, le_of_eq (by rw [hX, MvPolynomial.coeff_coe])⟩) (hy i)
    (Q := Polynomial.X - Polynomial.C (MvPolynomial.X i)) (fun k m => ?_)
    ⟨Finsupp.single i 1, by simp⟩ (fun u => by simp)
  rcases k with _ | _ | k <;>
    simp [Polynomial.coeff_X, Polynomial.coeff_C, MvPolynomial.coeff_X, MvPolynomial.coeff_one] <;>
    split_ifs <;> simp

end Polydisc

end Singularity
