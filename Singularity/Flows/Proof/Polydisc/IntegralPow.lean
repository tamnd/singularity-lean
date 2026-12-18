/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Expand
import Singularity.Flows.Proof.Level.Evaluation

/-!
# Integral coefficients of `p`-th powers and of substitutions

Part of item R-W of the plan for Statement F (issue #1434). Let `P` be a field with an absolute
value `w`. In characteristic `p` the coefficients of `f^p` at the exponents `p u` are the `p`-th
powers of the coefficients of `f`, so a bound `c^p` on the coefficients of `f^p` gives the bound
`c` on those of `f`, and `f` has integral coefficients
(`Singularity.Polydisc.HasIntegralCoeffs`) when `f^p` has. A series whose power has constant term
`0` has constant term `0` itself. Substituting a finite family of series with integral
coefficients and constant terms `0` into `f` gives coefficients each bounded by some coefficient
of `f`, with no bound on `f` needed.

## Main results

* `Singularity.Polydisc.coeff_smul_pow_of_charP`: the coefficient of `f^p` at `p u` is the
  `p`-th power of the coefficient of `f` at `u`.
* `Singularity.Polydisc.valuation_coeff_le_of_pow_le`: a bound `c^p` at `p u` for `f^p` bounds
  the coefficient of `f` at `u` by `c`.
* `Singularity.Polydisc.HasIntegralCoeffs.of_pow`: `f` has integral coefficients when `f^p` has.
* `Singularity.Polydisc.constantCoeff_eq_zero_of_pow`: the constant term of `f` is `0` when that
  of a power of `f` is.
* `Singularity.Polydisc.exists_valuation_coeff_subst_le`: each coefficient of `subst a f` is
  bounded by a coefficient of `f`.

## Proof

In characteristic `p`, `f^p` is the image under Frobenius of the expansion of `f` by `p`
(`MvPowerSeries.map_frobenius_expand`), and the expansion has the coefficient of `f` at `u` in
the place `p u`. Taking `p`-th roots of nonnegative reals keeps inequalities. For the
substitution, `MvPowerSeries.coeff_subst` writes the coefficient at `e` as a finite sum of the
products of the coefficient of `f` at `d` with the coefficient of `a^d` at `e`, which has value at
most `1`. If every coefficient of `f` had value below that of the sum, so would every term, and
the ultrametric inequality would put the value of the sum strictly below itself.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

section Reduced

variable {A σ : Type*} [CommRing A] [IsReduced A]

/-- The constant term of `f` is `0` when the constant term of a power of `f` is `0`. -/
theorem constantCoeff_eq_zero_of_pow {f : MvPowerSeries σ A} {n : ℕ}
    (h : constantCoeff (f ^ n) = 0) : constantCoeff f = 0 :=
  eq_zero_of_pow_eq_zero ((map_pow _ f n).symm.trans h)

end Reduced

section Frobenius

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

variable (p : ℕ) [hp : Fact p.Prime] [CharP P p] in
/-- In characteristic `p`, the coefficient of `f^p` at `p u` is the `p`-th power of the
coefficient of `f` at `u`. -/
theorem coeff_smul_pow_of_charP (f : MvPowerSeries σ P) (u : σ →₀ ℕ) :
    coeff (p • u) (f ^ p) = coeff u f ^ p := by
  rw [← map_frobenius_expand p hp.out.ne_zero, coeff_map, coeff_expand_smul, frobenius_def]

variable {p : ℕ} [hp : Fact p.Prime] [CharP P p]

/-- In characteristic `p`, a bound `c^p` on the coefficient of `f^p` at `p u` bounds the
coefficient of `f` at `u` by `c`. -/
theorem valuation_coeff_le_of_pow_le {f : MvPowerSeries σ P} {c : ℝ≥0} {u : σ →₀ ℕ}
    (h : w (coeff (p • u) (f ^ p)) ≤ c ^ p) : w (coeff u f) ≤ c := by
  rw [coeff_smul_pow_of_charP p, map_pow] at h
  exact (pow_le_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).1 h

/-- In characteristic `p`, a series has integral coefficients when its `p`-th power has. -/
theorem HasIntegralCoeffs.of_pow {f : MvPowerSeries σ P} (h : HasIntegralCoeffs w (f ^ p)) :
    HasIntegralCoeffs w f := fun u =>
  valuation_coeff_le_of_pow_le ((h (p • u)).trans_eq (one_pow p).symm)

end Frobenius

section Subst

variable {P σ τ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Substituting a finite family of series with integral coefficients and constant terms `0`
gives coefficients each bounded by some coefficient of the original series. -/
theorem exists_valuation_coeff_subst_le [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, HasIntegralCoeffs w (a s))
    (f : MvPowerSeries σ P) (e : τ →₀ ℕ) : ∃ d, w (coeff e (subst a f)) ≤ w (coeff d f) := by
  by_contra hne
  have hlt : ∀ d, w (coeff d f) < w (coeff e (subst a f)) := fun d =>
    lt_of_not_ge fun hd => hne ⟨d, hd⟩
  have hs := hasSubst_of_constantCoeff_zero ha0
  have hfin := coeff_subst_finite hs f e
  refine lt_irrefl (w (coeff e (subst a f))) ?_
  calc w (coeff e (subst a f))
      = w (∑ d ∈ hfin.toFinset, coeff d f • coeff e (d.prod fun s n => a s ^ n)) := by
        rw [coeff_subst hs, finsum_eq_sum _ hfin]
    _ < w (coeff e (subst a f)) := w.map_sum_lt' (zero_le.trans_lt (hlt 0)) fun d _ => by
        rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right zero_le (HasIntegralCoeffs.finsuppProd ha d e)).trans_lt
          (hlt d)

end Subst

end Singularity.Polydisc
