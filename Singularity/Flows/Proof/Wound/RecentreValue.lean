/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LeafTower

/-!
# Values of recentred series

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. The splitting radii of `Singularity.Polydisc.ArtinSchreierSplitsAt` are
taken for the recentred series `H(c + T)` (`Singularity.Polydisc.recentre`), defined by its
coefficients `∑_l binom(l + m, m) H_(l+m) c^l`. This file computes its values on the open unit
disc, which is how the transport of the orbit of a line flow compares recentred series.

## Main results

* `Singularity.Polydisc.hasValueAt_unit_iff`: a value of a series in one variable is the sum of
  the terms `f_n z^n`.
* `Singularity.Polydisc.hasValueAt_recentre`: the value of `H(c + T)` at `z` is the value of `H`
  at `c + z`, for `H` integral and `|c|, |z| < 1`.
* `Singularity.Polydisc.valueAt_recentreTail`: the value of `H(c + T) - H(c)` at `z` is
  `H(c + z) - H(c)`.
* `Singularity.Polydisc.valueAt_comp_eq_map`: if `f ∘ τ = g(f)`, then `f(τ(g(x))) = g(f(x))`.

## Proof

The value of `H(c + T)` at `z` is the sum of the terms `binom(l + m, m) H_(l+m) c^l z^m` over
`(l, m)`. These terms tend to `0`, so the sum exists. Summing first over `l` gives the
coefficients of `H(c + T)` times `z^m`; summing over `l + m = n` gives `H_n (c + z)^n` by the
binomial theorem.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Recentre

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- A value of a series in one variable at `z` is a sum of the terms `f_n z^n`. -/
theorem hasValueAt_unit_iff {f : PowerSeries P} {z y : P} :
    HasValueAt w (fun _ : Unit => z) f y ↔
      HasValuedSum w (fun n => PowerSeries.coeff n f * z ^ n) y := by
  rw [hasValueAt_iff_hasValuedSum]
  refine (hasValuedSum_comp_iff (e := Finsupp.single ()) (Finsupp.single_injective ())
    fun u hu => absurd ⟨u (), (Finsupp.unique_single u).symm⟩ hu).symm.trans (Iff.of_eq ?_)
  congr 1
  funext n
  simp only [Function.comp_apply, pointMonomial]
  rw [Finsupp.prod_single_index (by simp)]
  rfl

/-- The terms of the coefficients of `H(c + T)` are bounded by `|c|^l` for `H` integral. -/
theorem valuation_recentre_term_le {H : PowerSeries P} (hH : HasIntegralCoeffs w H) (c : P)
    (l m : ℕ) : w (((l + m).choose m : P) * PowerSeries.coeff (l + m) H * c ^ l) ≤ w c ^ l := by
  rw [map_mul, map_mul, map_pow]
  exact mul_le_of_le_one_left zero_le
    (mul_le_one' (Arc.valuation_natCast_le_one _) (hH (Finsupp.single () (l + m))))

/-- The coefficients of `H(c + T)` are the sums `∑_l binom(l + m, m) H_(l+m) c^l`. -/
theorem hasValuedSum_coeff_recentre (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : HasIntegralCoeffs w H) {c : P} (hc : w c < 1) (m : ℕ) :
    HasValuedSum w (fun l : ℕ => ((l + m).choose m : P) * PowerSeries.coeff (l + m) H * c ^ l)
      (PowerSeries.coeff m (recentre w c H)) := by
  obtain ⟨y, hy⟩ := TendsToZero.exists_hasValuedSum hsc (tendsToZero_of_le_pow (w := w)
    (fun l : ℕ => l) (fun N => Set.finite_Iic N) (C := 1) hc fun l => by
      rw [one_mul]
      exact valuation_recentre_term_le hH c l m)
  rw [recentre, PowerSeries.coeff_mk, hy.valuedSum_eq]
  exact hy

/-- `H(c + T)` has integral coefficients for `H` integral and `|c| < 1`. -/
theorem hasIntegralCoeffs_recentre (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : HasIntegralCoeffs w H) {c : P} (hc : w c < 1) : HasIntegralCoeffs w (recentre w c H) :=
  fun u => by
    have := (hasValuedSum_coeff_recentre hsc hH hc (u ())).valuation_le (C := 1) fun l =>
      (valuation_recentre_term_le hH c l _).trans (pow_le_one₀ zero_le hc.le)
    rwa [PowerSeries.coeff_def (s := u) rfl] at this

/-- **The value of a recentred series.** For `H` integral and `|c|, |z| < 1`, the value of
`H(c + T)` at `z` is the value of `H` at `c + z`. -/
theorem hasValueAt_recentre (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : HasIntegralCoeffs w H) {c z : P} (hc : w c < 1) (hz : w z < 1) :
    HasValueAt w (fun _ : Unit => z) (recentre w c H) (valueAt w (fun _ : Unit => c + z) H) := by
  set g : ℕ × ℕ → P := fun x =>
    ((x.1 + x.2).choose x.2 : P) * PowerSeries.coeff (x.1 + x.2) H * c ^ x.1 * z ^ x.2 with hg_def
  have hg : TendsToZero w g := by
    refine tendsToZero_of_le_pow (w := w) (fun x : ℕ × ℕ => x.1 + x.2) (fun N => ?_) (C := 1)
      (max_lt hc hz) fun x => ?_
    · refine (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).finite_toSet.subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq] at hx
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      omega
    · show w (((x.1 + x.2).choose x.2 : P) * PowerSeries.coeff (x.1 + x.2) H * c ^ x.1 *
        z ^ x.2) ≤ 1 * max (w c) (w z) ^ (x.1 + x.2)
      rw [one_mul, pow_add, Valuation.map_mul w _ (z ^ x.2), Valuation.map_pow]
      exact mul_le_mul' ((valuation_recentre_term_le hH c x.1 x.2).trans
        (pow_le_pow_left₀ zero_le (le_max_left _ _) _))
        (pow_le_pow_left₀ zero_le (le_max_right _ _) _)
  obtain ⟨Y, hY⟩ := hg.exists_hasValuedSum hsc
  have h1 : HasValuedSum w (fun m => PowerSeries.coeff m (recentre w c H) * z ^ m) Y :=
    hY.prod_snd hg fun m => (hasValuedSum_coeff_recentre hsc hH hc m).mul_right (z ^ m)
  have h2 : HasValuedSum w (fun n => PowerSeries.coeff n H * (c + z) ^ n) Y := by
    refine hY.fibres hg (fun x : ℕ × ℕ => x.1 + x.2) fun n => ?_
    have hsum := hasValuedSum_of_support_subset (w := w)
      (g := fun x : ℕ × ℕ => if x.1 + x.2 = n then g x else 0)
      (Finset.HasAntidiagonal.antidiagonal n) fun x hx => ite_eq_right (by simpa using hx)
    convert hsum using 1
    rw [(Commute.all c z).add_pow', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [ite_eq_left hx]
    subst hx
    simp only [hg_def]
    rw [Nat.choose_symm_add, nsmul_eq_mul]
    ring
  rw [(hasValueAt_unit_iff.2 h2).valueAt_eq]
  exact hasValueAt_unit_iff.2 h1

/-- The value of `H(c + T)` at `z` is the value of `H` at `c + z`. -/
theorem valueAt_recentre (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : HasIntegralCoeffs w H) {c z : P} (hc : w c < 1) (hz : w z < 1) :
    valueAt w (fun _ : Unit => z) (recentre w c H) = valueAt w (fun _ : Unit => c + z) H :=
  (hasValueAt_recentre hsc hH hc hz).valueAt_eq

/-- The constant term of `H(c + T)` is the value of `H` at `c`. -/
theorem constantCoeff_recentre (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : HasIntegralCoeffs w H) {c : P} (hc : w c < 1) :
    PowerSeries.constantCoeff (recentre w c H) = valueAt w (fun _ : Unit => c) H := by
  have := (hasValueAt_recentre hsc hH hc (z := 0) (by simp)).unique (hasValueAt_zero _)
  rw [add_zero] at this
  exact this.symm

/-- The value of `H(c + T) - H(c)` at `z` is `H(c + z) - H(c)`. -/
theorem valueAt_recentreTail (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : HasIntegralCoeffs w H) {c z : P} (hc : w c < 1) (hz : w z < 1) :
    valueAt w (fun _ : Unit => z) (recentreTail w c H) =
      valueAt w (fun _ : Unit => c + z) H - valueAt w (fun _ : Unit => c) H := by
  rw [recentreTail, constantCoeff_recentre hsc hH hc]
  exact ((hasValueAt_recentre hsc hH hc hz).sub_C _).valueAt_eq

/-- `H(c + T) - H(c)` has integral coefficients for `H` integral and `|c| < 1`. -/
theorem hasIntegralCoeffs_recentreTail (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : HasIntegralCoeffs w H) {c : P} (hc : w c < 1) :
    HasIntegralCoeffs w (recentreTail w c H) := fun u => by
  have hR := hasIntegralCoeffs_recentre hsc hH hc
  rw [recentreTail, map_sub]
  refine w.map_sub_le (hR u) ?_
  rw [PowerSeries.C_apply, MvPowerSeries.coeff_C]
  split_ifs
  · exact hR 0
  · simp

/-- `H(c + T) - H(c)` has no constant term. -/
theorem constantCoeff_recentreTail (c : P) (H : PowerSeries P) :
    PowerSeries.constantCoeff (recentreTail w c H) = 0 := by
  simp [recentreTail]

/-- **Values under a conjugation.** If `f ∘ τ = g(f)` for an isometric automorphism `g`, a family
`τ` with integral coefficients and constant terms in the open unit disc, and `f` bounded, then
`f(τ(g(x))) = g(f(x))` at every point `x` of the open unit polydisc. -/
theorem valueAt_comp_eq_map {j : ℕ} (hsc : IsSphericallyComplete w) (g : P ≃+* P)
    (hg : ∀ x, w (g x) = w x) {τ : Fin j → MvPowerSeries (Fin j) P}
    (hτ : ∀ a, HasIntegralCoeffs w (τ a)) (hτ0 : ∀ a, w (constantCoeff (τ a)) < 1)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f)
    (h : comp w τ f = MvPowerSeries.map (g : P →+* P) f) {x : Fin j → P}
    (hx : InOpenUnitPolydisc w x) :
    valueAt w (fun a => valueAt w (fun i => g (x i)) (τ a)) f = g (valueAt w x f) := by
  have hgx : InOpenUnitPolydisc w fun i => g (x i) := fun i => by
    rw [hg]
    exact hx i
  rw [← valueAt_comp hsc hτ hτ0 hf hgx, h]
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc hf hx
  rw [hy.valueAt_eq]
  exact (hy.map (g : P →+* P) hg).valueAt_eq

end Recentre

end Polydisc

end Singularity
