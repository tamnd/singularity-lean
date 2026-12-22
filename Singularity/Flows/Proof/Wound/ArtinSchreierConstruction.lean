/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.IntegralInverse
import Singularity.Flows.Proof.Wound.ArtinSchreierDominant
import Singularity.Flows.Proof.Wound.ArtinSchreierShape

/-!
# Construction of an Artin-Schreier leaf

Part of item R-W of the plan for Statement F (issue #1434), toward
`Singularity.Model.ArtinSchreierUniversal`. Write `H = π^p (g^p - g + G)` with `g` bounded and
`G` without constant term, and suppose that the linear coefficient `β = G_1` has `|β| > 1` and
`|G_n| ≤ |β|` for every `n`. This file builds the data of an Artin-Schreier leaf over `H`: series
`q`, `e`, `y` and constants `γ`, `ρ` with `q(e) = X^p - γ X`, `y = π (g(e) + ρ X)` and
`y^p - π^(p-1) y = H(e)`, all integral. It also reaches these hypotheses from the failure of
splitting at `0` on some disc, when only finitely many sets of splitting radii occur.

## Main results

* `Singularity.Polydisc.exists_subst_eq_X_of_coeff_one`: an integral series without constant term
  and with linear coefficient `1` has an integral inverse for substitution.
* `Singularity.Polydisc.exists_artinSchreier_shape`: the construction.
* `Singularity.Polydisc.exists_artinSchreier_shape_of_not_splitsAt`: the construction when the
  equation does not split at `0` on a disc of radius `r₀ < 1`.

## Proof

Take `ρ` with `ρ^p = β` and put `γ = ρ / β`. Since `|ρ| ≥ 1`, `|ρ| ≤ |ρ|^p = |β|`, so `|γ| ≤ 1`.
The series `q = G / β` is integral with `q_1 = 1`; let `L` be its integral inverse and
`e = L(X^p - γ X)`, so that `q(e) = X^p - γ X`. For `Y = g(e) + ρ X`, in characteristic `p`,
`Y^p - Y = g(e)^p - g(e) + β X^p - ρ X = g(e)^p - g(e) + β q(e) = (g^p - g + G)(e)`. Multiplying by
`π^p` gives the equation for `y = π Y`. The series `y` is bounded and `H(e)` is integral, so `y`
is integral by `Singularity.Polydisc.HasIntegralCoeffs.of_pow_sub_C_mul`.

For the second form, reduce `H / π^p = g^p - g + G` with `|G_(pn)| ≤ B` for a `B > 1` with
`B r₀ < 1`, and apply `Singularity.Polydisc.dominant_linear_of_finite`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open NNReal

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- **An integral inverse in one variable.** An integral series `q` without constant term and with
linear coefficient `1` has an integral inverse `L` without constant term: `q(L) = X`. -/
theorem exists_subst_eq_X_of_coeff_one {q : PowerSeries P} (hq : HasIntegralCoeffs w q)
    (hq0 : PowerSeries.constantCoeff q = 0) (hq1 : PowerSeries.coeff 1 q = 1) :
    ∃ L : PowerSeries P, PowerSeries.constantCoeff L = 0 ∧ HasIntegralCoeffs w L ∧
      PowerSeries.subst L q = PowerSeries.X := by
  have hdet : (linearCoeffMatrix fun _ : Unit => q).det = 1 := by
    rw [Matrix.det_unique, linearCoeffMatrix, Matrix.of_apply]
    exact hq1
  obtain ⟨s, hs0, hs, -, hsb⟩ := exists_integralInverse (w := w) (f := fun _ : Unit => q)
    (fun _ => hq) (fun _ => hq0) (by rw [hdet]; exact one_ne_zero)
  refine ⟨s (), hs0 (), fun u => ?_, hs ()⟩
  have h := hsb () u
  rwa [hdet, map_one, one_pow, mul_one] at h

variable {p : ℕ} [hp : Fact p.Prime] [CharP P p] [IsAlgClosed P]

/-- **The Artin-Schreier leaf data.** Let `H = π^p (g^p - g + G)` be integral, with `|π| ≤ 1`,
`g` bounded and `g` and `G` without constant terms. If `|G_1| > 1` and
`|G_n| ≤ |G_1|` for every `n`, there are integral `q`, `e` and `y` and constants `γ ≠ 0` and
`ρ ≠ 0` with `|γ| ≤ 1`, `q(e) = X^p - γ X`, `y = π (g(e) + ρ X)` and `y^p - π^(p-1) y = H(e)`,
where `e` and `y` have no constant terms. -/
theorem exists_artinSchreier_shape {π : P} (hπ1 : w π ≤ 1) {H g G : PowerSeries P}
    (hH : H = PowerSeries.C (π ^ p) * (g ^ p - g + G)) (hHi : HasIntegralCoeffs w H)
    (hg : IsUnitBounded w g) (hg0 : PowerSeries.constantCoeff g = 0)
    (hG0 : PowerSeries.constantCoeff G = 0) (h1 : 1 < w (PowerSeries.coeff 1 G))
    (hle : ∀ n, w (PowerSeries.coeff n G) ≤ w (PowerSeries.coeff 1 G)) :
    ∃ (q e y : PowerSeries P) (γ ρ : P), HasIntegralCoeffs w q ∧
      PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X ∧
      γ ≠ 0 ∧ w γ ≤ 1 ∧ ρ ≠ 0 ∧
      y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C ρ * PowerSeries.X) ∧
      (PowerSeries.constantCoeff e = 0 ∧ HasIntegralCoeffs w e) ∧
      (PowerSeries.constantCoeff y = 0 ∧ HasIntegralCoeffs w y) ∧
      y ^ p - PowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have : CharP (PowerSeries P) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have hint : ∀ f : PowerSeries P, (∀ n, w (PowerSeries.coeff n f) ≤ 1) →
      HasIntegralCoeffs w f := fun f h u => by
    have := h (u ())
    rwa [PowerSeries.coeff_def (s := u) rfl] at this
  obtain ⟨β, hβ⟩ : ∃ β, PowerSeries.coeff 1 G = β := ⟨_, rfl⟩
  rw [hβ] at h1 hle
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp at h1
  have hwβ : 0 < w β := one_pos.trans h1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq β hp.out.pos
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    exact hβ0 (by rw [← hρ, zero_pow hp0])
  have hwρ : 1 ≤ w ρ := by
    by_contra h
    have h' : w ρ ^ p ≤ 1 := pow_le_one₀ zero_le (not_le.1 h).le
    rw [← map_pow, hρ] at h'
    exact not_lt.2 h' h1
  have hγ : w (ρ / β) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hwβ, ← hρ, map_pow]
    exact le_self_pow₀ hwρ hp0
  -- the series `q = G / β` and its inverse `L`
  have hGq : G = PowerSeries.C β * (PowerSeries.C β⁻¹ * G) := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ0, map_one, one_mul]
  have hq : HasIntegralCoeffs w (PowerSeries.C β⁻¹ * G) := hint _ fun n => by
    rw [PowerSeries.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ hwβ, mul_one]
    exact hle n
  obtain ⟨L, hL0, hLi, hL⟩ := exists_subst_eq_X_of_coeff_one hq
    (by rw [map_mul, hG0, mul_zero]) (by rw [PowerSeries.coeff_C_mul, hβ, inv_mul_cancel₀ hβ0])
  -- the series `e = L(X^p - γ X)`
  obtain ⟨u, hu⟩ : ∃ u : PowerSeries P,
      u = PowerSeries.X ^ p - PowerSeries.C (ρ / β) * PowerSeries.X := ⟨_, rfl⟩
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [hu, hp0]
  have hui : HasIntegralCoeffs w u := by
    rw [hu]
    exact ((hasIntegralCoeffs_X w ()).pow p).sub
      ((hasIntegralCoeffs_C hγ).mul (hasIntegralCoeffs_X w ()))
  have hsu := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  obtain ⟨e, he⟩ : ∃ e : PowerSeries P, e = PowerSeries.subst u L := ⟨_, rfl⟩
  have he0 : PowerSeries.constantCoeff e = 0 := by
    rw [he]
    exact PowerSeries.constantCoeff_subst_eq_zero hu0 L hL0
  have hei : HasIntegralCoeffs w e := fun n => by
    obtain ⟨d, hd⟩ := exists_valuation_coeff_subst_le (a := fun _ : Unit => u) (fun _ => hu0)
      (fun _ => hui) L n
    rw [he]
    exact hd.trans (hLi d)
  have hse := PowerSeries.HasSubst.of_constantCoeff_zero' he0
  have hqe : PowerSeries.subst e (PowerSeries.C β⁻¹ * G) = u := by
    rw [he, ← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' hL0) hsu, hL, PowerSeries.subst_X hsu]
  -- the equation for `y = π (g(e) + ρ X)`
  have hC : ∀ r : P, (MvPowerSeries.C r : PowerSeries P) = PowerSeries.C r := fun _ => rfl
  have hβγ : PowerSeries.C β * PowerSeries.C (ρ / β) = PowerSeries.C ρ := by
    rw [← map_mul, mul_div_cancel₀ ρ hβ0]
  obtain ⟨y, hy⟩ : ∃ y, y = PowerSeries.C π *
      (PowerSeries.subst e g + PowerSeries.C ρ * PowerSeries.X) := ⟨_, rfl⟩
  have hsol : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H := by
    rw [hy, pow_sub_C_mul_C_mul_eq, hH, PowerSeries.subst_mul hse, PowerSeries.subst_C,
      PowerSeries.subst_add hse, PowerSeries.subst_sub hse, PowerSeries.subst_pow hse, hGq,
      PowerSeries.subst_mul hse, PowerSeries.subst_C, hqe, hC, hC, add_pow_char, mul_pow,
      ← map_pow, hρ, hu]
    linear_combination (PowerSeries.C (π ^ p) * PowerSeries.X) * hβγ
  -- integrality of `y`
  have hYb : IsUnitBounded w (PowerSeries.subst e g + PowerSeries.C ρ * PowerSeries.X) := by
    obtain ⟨M, hM⟩ := (isUnitBounded_powerSeriesSubst ⟨hei, he0⟩ hg).exists_le
    obtain ⟨M', hM'⟩ := ((isUnitBounded_C ρ).mul (isUnitBounded_X ())).exists_le
    exact isUnitBounded_of_le (C := max M M') fun i => by
      rw [map_add]
      exact w.map_add_le ((hM i).trans (le_max_left _ _)) ((hM' i).trans (le_max_right _ _))
  have hHe : HasIntegralCoeffs w (PowerSeries.subst e H) := fun n => by
    obtain ⟨d, hd⟩ := exists_valuation_coeff_subst_le (a := fun _ : Unit => e) (fun _ => he0)
      (fun _ => hei) H n
    exact hd.trans (hHi d)
  have hyi : HasIntegralCoeffs w y := HasIntegralCoeffs.of_pow_sub_C_mul
    (γ := π ^ (p - 1)) (by rw [map_pow]; exact pow_le_one₀ zero_le hπ1)
    (by rw [hy]; exact (isUnitBounded_C π).mul hYb) (by rw [hC, hsol]; exact hHe)
  have hsg0 : PowerSeries.constantCoeff (PowerSeries.subst e g) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero he0 g hg0
  refine ⟨_, e, y, ρ / β, ρ, hq, hqe.trans hu, div_ne_zero hρ0 hβ0, hγ, hρ0, hy, ⟨he0, hei⟩,
    ⟨?_, hyi⟩, hsol⟩
  rw [hy, map_mul, map_add, hsg0, map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero,
    mul_zero]

/-- **The leaf data when splitting fails.** Let `H` be integral without constant term, with
`π ≠ 0` and `|π| < 1`. If `w` takes every value, only finitely many sets of splitting radii occur
on the open unit disc, and `y^p - π^(p-1) y = H(T)` does not split on the disc of radius
`r₀ < 1`, then `H = π^p (g^p - g + G)` with `g` bounded without constant term, and the data of
`Singularity.Polydisc.exists_artinSchreier_shape` exist. -/
theorem exists_artinSchreier_shape_of_not_splitsAt (hsc : IsSphericallyComplete w)
    (hsurj : Function.Surjective w) {π : P} (hπ : π ≠ 0) (hπ1 : w π < 1) {H : PowerSeries P}
    (hH0 : PowerSeries.constantCoeff H = 0) (hHi : HasIntegralCoeffs w H)
    (hfin : {R : Set ℝ≥0 | ∃ c : P, w c < 1 ∧ R = splittingRadii w p π c H}.Finite) {r₀ : ℝ≥0}
    (hr₀ : r₀ < 1) (hns : ¬ ArtinSchreierSplitsAt w p π 0 H r₀) :
    ∃ g : PowerSeries P, IsUnitBounded w g ∧ PowerSeries.constantCoeff g = 0 ∧
      ∃ (q e y : PowerSeries P) (γ ρ : P), HasIntegralCoeffs w q ∧
        PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X ∧
        γ ≠ 0 ∧ w γ ≤ 1 ∧ ρ ≠ 0 ∧
        y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C ρ * PowerSeries.X) ∧
        (PowerSeries.constantCoeff e = 0 ∧ HasIntegralCoeffs w e) ∧
        (PowerSeries.constantCoeff y = 0 ∧ HasIntegralCoeffs w y) ∧
        y ^ p - PowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H := by
  obtain ⟨t, hr₀t, ht1⟩ := exists_between hr₀
  have ht0 : 0 < t := lt_of_le_of_lt zero_le hr₀t
  have hπp : π ^ p ≠ 0 := pow_ne_zero p hπ
  obtain ⟨g, G, hFG, hg0, hG0, hg, hG, hGB⟩ :=
    exists_pow_sub_reduction_of_isUnitBounded (p := p) ((one_lt_inv₀ ht0).2 ht1)
      (F := PowerSeries.C (π ^ p)⁻¹ * H) (by rw [map_mul, hH0, mul_zero])
      ((isUnitBounded_C _).mul hHi.isUnitBounded)
  have hH : H = PowerSeries.C (π ^ p) * (g ^ p - g + G) := by
    rw [← hFG, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hπp, map_one, one_mul]
  obtain ⟨h1, hle⟩ := dominant_linear_of_finite hsc hsurj hπ hg hG hG0 hH
    ((one_lt_inv₀ ht0).2 ht1).le hGB (by rw [inv_mul_lt_iff₀ ht0, mul_one]; exact hr₀t) hns hfin
  exact ⟨g, hg, hg0, exists_artinSchreier_shape hπ1.le hH hHi hg hg0 hG0
    (((one_lt_inv₀ ht0).2 ht1).trans h1) hle⟩

end Polydisc

end Singularity
