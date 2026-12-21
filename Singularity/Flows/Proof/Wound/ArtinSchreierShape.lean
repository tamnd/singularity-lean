/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.IntegralPow
import Singularity.Flows.Proof.Wound.LeafFactor

/-!
# Artin-Schreier leaves of a given shape

Part of item R-W of the plan for Statement F (issue #1434). An Artin-Schreier leaf
(`Singularity.Model.IsArtinSchreierLeaf`) asks that every `θ` with `e(θ) = f` and `y(θ) = g`, for
an integral solution `(f, g)`, be integral. This file gives a sufficient condition on the shape of
`(e, y)` which is easy to check after recentring: an integral `q` turns `e` into the additive
polynomial `X^p - γ X` with `|γ| ≤ 1`, and `y = π (g̃(e) + ρ X)` for a bounded `g̃` and `ρ ≠ 0`.

## Main results

* `Singularity.Polydisc.HasIntegralCoeffs.of_pow_sub_C_mul`: in characteristic `p`, a bounded
  series `θ` is integral when `θ^p - γ θ` is integral and `|γ| ≤ 1`.
* `Singularity.Polydisc.exists_valuation_coeff_eq_one_of_subst`: if a coefficient of `q(e)` in
  positive degree has absolute value `1`, for integral `q` and `e`, then so has a coefficient of
  `e`.
* `Singularity.Polydisc.coeff_one_subst_eq_zero`: `q(e)` has no linear term when `e` has none.
* `Singularity.Model.IsArtinSchreierLeaf.of_shape`: the shape above gives an Artin-Schreier leaf.

## Proof

Let `M` be the sup norm of `θ`. The coefficient of `θ^p` at `p u` is the `p`-th power of the
coefficient of `θ` at `u`, and it is the sum of a coefficient of `θ^p - γ θ` and `γ` times a
coefficient of `θ`. So every coefficient of `θ` has `p`-th power at most `max 1 M`. If `M > 1` this
bounds `M` by `M^(1/p) < M`, which is absurd.

For the leaf, a coefficient of `q(e)` in positive degree is a finite sum of the products of the
coefficients of `q` with those of the powers `e^d`, `d ≥ 1`. When every coefficient of `e` is
below `1` in absolute value, so is every such term. The coefficient of `X^p - γ X` at `p` is `1`,
so some coefficient of `e` has absolute value `1`. Its linear coefficient is `-γ ≠ 0`, so `e` has
a linear term.

Given `(f, g)` and `θ`, substituting `θ` in `q(e) = X^p - γ X` gives `θ^p - γ θ = q(f)`, which is
integral since `f` is. Substituting `θ` in the shape of `y` gives `ρ θ = g / π - g̃(f)`, which is
bounded. So `θ` is integral by the first result.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Polydisc

section Bounded

variable {Q σ : Type*} [Field Q] {v : Valuation Q ℝ≥0} {p : ℕ} [hp : Fact p.Prime] [CharP Q p]

/-- In characteristic `p`, a bounded series `θ` has integral coefficients when `θ^p - γ θ` has and
`|γ| ≤ 1`. -/
theorem HasIntegralCoeffs.of_pow_sub_C_mul {γ : Q} (hγ : v γ ≤ 1) {θ : MvPowerSeries σ Q}
    (hθ : IsUnitBounded v θ) (h : HasIntegralCoeffs v (θ ^ p - C γ * θ)) :
    HasIntegralCoeffs v θ := by
  set M := unitNorm v θ
  have hpow : ∀ u, (v (coeff u θ) : ℝ) ^ p ≤ max 1 M := fun u => by
    have h₁ : coeff u θ ^ p = coeff (p • u) (θ ^ p - C γ * θ) + γ * coeff (p • u) θ := by
      rw [← coeff_smul_pow_of_charP p, map_sub, coeff_C_mul]
      ring
    have h₂ : v (coeff u θ) ^ p ≤ max 1 (v (coeff (p • u) θ)) := by
      rw [← map_pow, h₁]
      refine (v.map_add _ _).trans (max_le_max (h _) ?_)
      rw [map_mul]
      exact mul_le_of_le_one_left zero_le hγ
    calc (v (coeff u θ) : ℝ) ^ p = ((v (coeff u θ) ^ p : ℝ≥0) : ℝ) := (NNReal.coe_pow _ _).symm
      _ ≤ ((max 1 (v (coeff (p • u) θ)) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 h₂
      _ = max 1 (v (coeff (p • u) θ) : ℝ) := by rw [NNReal.coe_max, NNReal.coe_one]
      _ ≤ max 1 M := max_le_max le_rfl (hθ.valuation_coeff_le _)
  have hM : M ≤ 1 := by
    by_contra hlt
    have hM1 : 1 < M := not_le.1 hlt
    have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    have hroot : M ≤ M ^ (p : ℝ)⁻¹ :=
        unitNorm_le_of_forall_le (Real.rpow_nonneg (zero_le_one.trans hM1.le) _) fun u => by
      have hu := hpow u
      rw [max_eq_right hM1.le] at hu
      calc (v (coeff u θ) : ℝ) = ((v (coeff u θ) : ℝ) ^ p) ^ (p : ℝ)⁻¹ :=
            (Real.pow_rpow_inv_natCast (by positivity) hp.out.ne_zero).symm
        _ ≤ M ^ (p : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hu hp0
    have hlt' : M ^ (p : ℝ)⁻¹ < M ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hM1 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
    rw [Real.rpow_one] at hlt'
    exact lt_irrefl M (hroot.trans_lt hlt')
  exact fun u => by exact_mod_cast (hθ.valuation_coeff_le u).trans hM

end Bounded

section Subst

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- If a coefficient of `q(e)` in positive degree has absolute value `1`, for `q` and `e` integral
and `e` without constant term, then some coefficient of `e` has absolute value `1`. -/
theorem exists_valuation_coeff_eq_one_of_subst {q e : PowerSeries P} (hq : HasIntegralCoeffs w q)
    (he0 : PowerSeries.constantCoeff e = 0) (he : HasIntegralCoeffs w e) {n : ℕ} (hn : n ≠ 0)
    (h : w (PowerSeries.coeff n (PowerSeries.subst e q)) = 1) :
    ∃ m, w (PowerSeries.coeff m e) = 1 := by
  by_contra hne
  have hlt : ∀ m, w (PowerSeries.coeff m e) < 1 := fun m =>
    lt_of_le_of_ne (he (Finsupp.single () m)) fun h' => hne ⟨m, h'⟩
  have hpow : ∀ d, w (PowerSeries.coeff n (e ^ d)) < 1 := by
    rintro (_ | d)
    · simp [PowerSeries.coeff_one, hn]
    · rw [pow_succ, PowerSeries.coeff_mul]
      refine w.map_sum_lt one_ne_zero fun x _ => ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (he.pow d (Finsupp.single () x.1))).trans_lt (hlt x.2)
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' he0
  have hfin := PowerSeries.coeff_subst_finite' hs q n
  have key : w (PowerSeries.coeff n (PowerSeries.subst e q)) < 1 := by
    rw [PowerSeries.coeff_subst' hs, finsum_eq_sum _ hfin]
    refine w.map_sum_lt one_ne_zero fun d _ => ?_
    rw [smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le (hq (Finsupp.single () d))).trans_lt (hpow d)
  exact key.ne h

/-- The series `q(e)` has no linear term when `e` has neither a constant nor a linear term. -/
theorem coeff_one_subst_eq_zero {q e : PowerSeries P} (he0 : PowerSeries.constantCoeff e = 0)
    (he1 : PowerSeries.coeff 1 e = 0) : PowerSeries.coeff 1 (PowerSeries.subst e q) = 0 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' he0
  have hX : PowerSeries.X ^ 2 ∣ e := PowerSeries.X_pow_dvd_iff.2 fun m hm => by
    interval_cases m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact he0
    · exact he1
  rw [PowerSeries.coeff_subst' hs]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [PowerSeries.coeff_one]
  · rw [PowerSeries.X_pow_dvd_iff.1 (hX.trans (dvd_pow_self e hd.ne')) 1 one_lt_two, smul_zero]

end Subst

end Polydisc

namespace Model

open Polydisc

variable {P : Type u} [Field P] {w : Valuation P ℝ≥0}

/-- **Artin-Schreier leaves of a given shape.** Let `(e, y)` be an integral solution of
`y^p - π^(p-1) y = H(e)` without constant terms, in characteristic `p`. Suppose that an integral
`q` turns `e` into `X^p - γ X` with `0 < |γ| ≤ 1`, and that `y = π (g̃(e) + ρ X)` for a bounded
`g̃` and `ρ ≠ 0`. Then `(e, y)` is an Artin-Schreier leaf. -/
theorem IsArtinSchreierLeaf.of_shape {p : ℕ} (hp : p.Prime) [CharP P p] {π : P} (hπ : π ≠ 0)
    {H e y q g : PowerSeries P} {γ ρ : P} (hq : HasIntegralCoeffs w q)
    (hqe : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)
    (hγ0 : γ ≠ 0) (hγ : w γ ≤ 1) (hg : IsUnitBounded w g) (hρ : ρ ≠ 0)
    (hy : y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C ρ * PowerSeries.X))
    (he : PowerSeries.constantCoeff e = 0 ∧ HasIntegralCoeffs w e)
    (hyi : PowerSeries.constantCoeff y = 0 ∧ HasIntegralCoeffs w y)
    (hsol : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H) :
    IsArtinSchreierLeaf w p π H e y := by
  have := Fact.mk hp
  have hp2 := hp.two_le
  have hc1 : PowerSeries.coeff 1 (PowerSeries.subst e q) = -γ := by
    rw [hqe]
    simp [PowerSeries.coeff_X_pow, show 1 ≠ p by omega]
  have hcp : PowerSeries.coeff p (PowerSeries.subst e q) = 1 := by
    rw [hqe]
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      show p ≠ 1 by omega]
  refine IsArtinSchreierLeaf.of_integral hp2 hπ he hyi
    (exists_valuation_coeff_eq_one_of_subst hq he.1 he.2 hp.ne_zero (by rw [hcp, map_one]))
    (fun h => neg_ne_zero.2 hγ0 (hc1.symm.trans (coeff_one_subst_eq_zero he.1 h))) hsol ?_
  intro Q _ w' i hi m' f g' θ hf0 hfi _ hgi _ hθ0 hθe hθy
  have : CharP Q p := charP_of_injective_ringHom i.injective p
  have hes := PowerSeries.HasSubst.of_constantCoeff_zero' he.1
  have hie0 : PowerSeries.constantCoeff (PowerSeries.map i e) = 0 := by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, he.1]
  have hies := PowerSeries.HasSubst.of_constantCoeff_zero' hie0
  have hθs := PowerSeries.HasSubst.of_constantCoeff_zero hθ0
  -- substituting `θ` after `e` is substituting `f`
  have hcomp : ∀ G : PowerSeries P, PowerSeries.subst θ (PowerSeries.map i
      (PowerSeries.subst e G)) = PowerSeries.subst f (PowerSeries.map i G) := fun G => by
    have hm : PowerSeries.map i (PowerSeries.subst e G) =
        PowerSeries.subst (PowerSeries.map i e) (PowerSeries.map i G) :=
      PowerSeries.map_subst hes G
    rw [hm, PowerSeries.subst_comp_subst_apply hies hθs, hθe]
  -- every substitution of `f` into a series bounded by `B` is bounded by `B`
  have hfB : ∀ (G : PowerSeries P) (B : ℝ≥0), (∀ u, w (coeff u G) ≤ B) →
      ∀ u, w' (coeff u (PowerSeries.subst f (PowerSeries.map i G))) ≤ B := fun G B hB u => by
    obtain ⟨d, hd⟩ := exists_valuation_coeff_subst_le (a := fun _ : Unit => f) (fun _ => hf0)
      (fun _ => hfi) (PowerSeries.map i G) u
    refine hd.trans ?_
    rw [show PowerSeries.map i G = MvPowerSeries.map i G from rfl, coeff_map, hi]
    exact hB d
  have hint : HasIntegralCoeffs w' (θ ^ p - C (i γ) * θ) := by
    have hAS : θ ^ p - C (i γ) * θ = PowerSeries.subst f (PowerSeries.map i q) := by
      rw [← hcomp, hqe, map_sub, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C,
        PowerSeries.subst_sub hθs, PowerSeries.subst_pow hθs, PowerSeries.subst_mul hθs,
        PowerSeries.subst_X hθs, PowerSeries.subst_C]
    rw [hAS]
    exact hfB q 1 hq
  have hgθ : g' = C (i π) * (PowerSeries.subst f (PowerSeries.map i g) + C (i ρ) * θ) := by
    rw [hθy, hy, map_mul, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C,
      PowerSeries.map_X, PowerSeries.subst_mul hθs, PowerSeries.subst_add hθs,
      PowerSeries.subst_mul hθs, PowerSeries.subst_C, PowerSeries.subst_C,
      PowerSeries.subst_X hθs, hcomp]
  have hθ' : θ = C (i ρ)⁻¹ * (C (i π)⁻¹ * g' - PowerSeries.subst f (PowerSeries.map i g)) := by
    rw [hgθ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ((map_ne_zero i).2 hπ), map_one, one_mul,
      add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ((map_ne_zero i).2 hρ),
      map_one, one_mul]
  obtain ⟨B, hB⟩ := hg.exists_le
  have hbd : IsUnitBounded w' θ := isUnitBounded_of_le
    (C := w' (i ρ)⁻¹ * max (w' (i π)⁻¹) B) fun u => by
    rw [hθ', coeff_C_mul, map_mul, map_sub, coeff_C_mul]
    refine mul_le_mul_of_nonneg_left ((w'.map_sub _ _).trans (max_le_max ?_ (hfB g B hB u)))
      zero_le
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le (hgi u)
  exact HasIntegralCoeffs.of_pow_sub_C_mul (by rw [hi]; exact hγ) hbd hint

end Model

end Singularity
