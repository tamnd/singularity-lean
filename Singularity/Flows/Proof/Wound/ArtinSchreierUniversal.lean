/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.ArtinSchreierConstruction
import Singularity.Flows.Proof.Wound.ArtinSchreierShape
import Singularity.Flows.Proof.Wound.RadiusSubst

/-!
# The universal Artin-Schreier solution

Part of item R-W of the plan for Statement F (issue #1434). This file proves
`Singularity.Model.ArtinSchreierUniversal`: over a large valued field, for `H` integral without
constant term and `0 < |π| < 1`, if only finitely many sets of splitting radii of
`y^p - π^(p-1) y = H(c + T)` occur on the open unit disc, some `(e, y)` without constant terms is
an Artin-Schreier leaf after recentring at every point of that disc.

## Main results

* `Singularity.Polydisc.exists_integral_artinSchreier_of_splitsAt`: if the equation splits at `0`
  on every disc of radius `r < 1`, it has an integral solution without constant term.
* `Singularity.Model.IsArtinSchreierLeafAt.X_of_integral`: an integral solution `y` of
  `y^p - π^(p-1) y = H` gives the leaf `(X, y)` at every point.
* `Singularity.Model.IsArtinSchreierLeafAt.of_shape`: a leaf of the shape of
  `Singularity.Model.IsArtinSchreierLeaf.of_shape` is a leaf at every point.
* `Singularity.Model.artinSchreierUniversal`: the statement.

## Proof

Split on whether the equation at `0` splits on every disc of radius `r < 1`.

If it does, take a solution for each `r` and subtract its constant term `d`; since `H(0) = 0`,
`d^p = π^(p-1) d`, so the result is again a solution, now without constant term. Formal uniqueness
(`Singularity.Polydisc.eq_of_pow_sub_C_mul_eq`) makes all of these one series `y`, which therefore
converges on every disc of radius `r < 1`. There its sup norm is below `1`
(`Singularity.Polydisc.gaussNorm_lt_one_of_artinSchreier`), so `|y_m| r^m < 1` for all `r < 1`
and `|y_m| ≤ 1`. Take `e = X`. Recentring at `c` fixes `X`, keeps `y` integral and commutes with
`y ↦ y^p - π^(p-1) y`, and with `e = X` every `θ` in the factor clause is the given integral `f`.

If it does not, `Singularity.Polydisc.exists_artinSchreier_shape_of_not_splitsAt` gives `q`, `e`,
`y`, `γ`, `ρ` and a bounded `g` with `q(e) = X^p - γ X` and `y = π (g(e) + ρ X)`. Recentring at `c`
keeps this shape with the same `γ` and `ρ`: by the chain rule
`(A(e))_c = A_(e(c))(e_c)` for bounded `A`, the series `q_(e(c))` and `g_(e(c))` play the roles of
`q` and `g`, while `X^p - γ X` and `X` are unchanged. The shape lemma then gives a leaf at `c`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open NNReal Filter Topology

universe u

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {p : ℕ} [hp : Fact p.Prime] [CharP P p]

/-- **Splitting on every disc gives an integral solution.** Let `π ≠ 0`, `|π| < 1` and `H`
integral without constant term. If `y^p - π^(p-1) y = H` splits at `0` on every disc of radius
`r < 1`, it has an integral solution without constant term. -/
theorem exists_integral_artinSchreier_of_splitsAt {π : P} (hπ : π ≠ 0) (hπ1 : w π < 1)
    {H : PowerSeries P} (hH0 : PowerSeries.constantCoeff H = 0) (hHi : HasIntegralCoeffs w H)
    (hS : ∀ r : ℝ≥0, r < 1 → ArtinSchreierSplitsAt w p π 0 H r) :
    ∃ y : PowerSeries P, PowerSeries.constantCoeff y = 0 ∧ HasIntegralCoeffs w y ∧
      y ^ p - PowerSeries.C (π ^ (p - 1)) * y = H := by
  have : CharP (PowerSeries P) p := charP_of_injective_ringHom PowerSeries.C_injective p
  -- removing the constant term of a solution gives a solution
  have hshift : ∀ z : PowerSeries P, z ^ p - PowerSeries.C (π ^ (p - 1)) * z = H →
      (z - PowerSeries.C (PowerSeries.constantCoeff z)) ^ p - PowerSeries.C (π ^ (p - 1)) *
        (z - PowerSeries.C (PowerSeries.constantCoeff z)) = H ∧
      PowerSeries.constantCoeff (z - PowerSeries.C (PowerSeries.constantCoeff z)) = 0 := by
    intro z hz
    have hd : PowerSeries.constantCoeff z ^ p - π ^ (p - 1) * PowerSeries.constantCoeff z = 0 := by
      have h := congrArg PowerSeries.constantCoeff hz
      rwa [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C, hH0] at h
    have hd' : PowerSeries.C (PowerSeries.constantCoeff z) ^ p -
        PowerSeries.C (π ^ (p - 1)) * PowerSeries.C (PowerSeries.constantCoeff z) = 0 := by
      rw [← map_pow, ← map_mul, ← map_sub, hd, map_zero]
    refine ⟨?_, by rw [map_sub, PowerSeries.constantCoeff_C, sub_self]⟩
    rw [sub_pow_char]
    linear_combination hz - hd'
  obtain ⟨y₁, hy₁, -⟩ := hS 0 zero_lt_one
  rw [recentre_zero] at hy₁
  obtain ⟨Y, hY, hY0⟩ : ∃ Y : PowerSeries P,
      Y ^ p - PowerSeries.C (π ^ (p - 1)) * Y = H ∧ PowerSeries.constantCoeff Y = 0 :=
    ⟨_, hshift y₁ hy₁⟩
  -- every solution without constant term is `Y`, so `Y` converges on every disc `r < 1`
  have hconv : ∀ r : ℝ≥0, r < 1 →
      Tendsto (fun m => w (PowerSeries.coeff m Y) * r ^ m) atTop (𝓝 0) := by
    intro r hr
    obtain ⟨z, hz, ht⟩ := hS r hr
    rw [recentre_zero] at hz
    obtain ⟨hZ, hZ0⟩ := hshift z hz
    have hYZ := eq_of_pow_sub_C_mul_eq hp.out.two_le (pow_ne_zero (p - 1) hπ) hZ0 hY0
      (hZ.trans hY.symm)
    refine ht.congr' (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    have hm0 : m ≠ 0 := by omega
    simp [← hYZ, PowerSeries.coeff_C, hm0]
  -- `|Y_m| r^m < 1` for every `0 < r < 1`, so `|Y_m| ≤ 1`
  have hle : ∀ m, w (PowerSeries.coeff m Y) ≤ 1 := by
    intro m
    refine NNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0, map_zero, mul_zero]
      exact zero_le_one
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_mul]
      exact zero_le_one
    obtain ⟨r, hrm⟩ : ∃ r : ℝ≥0, r ^ m = a := ⟨_, NNReal.rpow_inv_natCast_pow a hm⟩
    have hr1 : r < 1 := by
      by_contra h
      have h1 := one_le_pow₀ (n := m) (not_lt.1 h)
      rw [hrm] at h1
      exact not_le.2 ha h1
    have hr0 : 0 < r := pos_of_ne_zero fun h => ha0 (by rw [← hrm, h, zero_pow hm])
    have hn := gaussNorm_lt_one_of_artinSchreier hp.out.one_lt hπ1 hHi hH0 hY hr0 hr1
      (hconv r hr1)
    have hb := ((Arc.isGaussRestricted_unit_iff w).2 (hconv r hr1)).isGaussBounded
      fun _ => NNReal.coe_pos.2 hr0
    have ht := (hb.gaussTerm_le (Finsupp.single () m)).trans_lt hn
    rw [Arc.gaussTerm_unit, Finsupp.single_eq_same, hrm] at ht
    rw [mul_comm]
    exact_mod_cast ht.le
  refine ⟨Y, hY0, fun u => ?_, hY⟩
  have h := hle (u ())
  rwa [PowerSeries.coeff_def (s := u) rfl] at h

end Polydisc

namespace Model

open Polydisc

section Leaf

variable {P : Type u} [Field P] {w : Valuation P ℝ≥0}

/-- **The leaf `e = X`.** With `π ≠ 0` and `p ≥ 2`, an integral solution `y` without constant term
of `y^p - π^(p-1) y = H` makes `(X, y)` an Artin-Schreier leaf over `H`. -/
theorem IsArtinSchreierLeaf.X_of_integral {p : ℕ} (hp : 2 ≤ p) {π : P} (hπ : π ≠ 0)
    {H y : PowerSeries P} (hy : PowerSeries.constantCoeff y = 0 ∧ HasIntegralCoeffs w y)
    (hsol : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = H) :
    IsArtinSchreierLeaf w p π H PowerSeries.X y := by
  refine IsArtinSchreierLeaf.of_integral hp hπ
    ⟨PowerSeries.constantCoeff_X, hasIntegralCoeffs_X w ()⟩ hy ⟨1, by simp⟩ (by simp)
    (by rw [PowerSeries.X_subst]; exact hsol) ?_
  intro Q _ w' i hi m' f g θ hf0 hfi _ _ _ hθ0 hθe _
  rw [PowerSeries.map_X, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hθ0)]
    at hθe
  rw [hθe]
  exact hfi

/-- **The leaf `e = X` at every point.** In characteristic `p`, over a spherically complete
field, an integral solution `y` of `y^p - π^(p-1) y = H` without constant term makes `(X, y)` an
Artin-Schreier leaf at every point `c` of the open unit disc. -/
theorem IsArtinSchreierLeafAt.X_of_integral {p : ℕ} [hp : Fact p.Prime] [CharP P p]
    (hsc : IsSphericallyComplete w) {π : P} (hπ : π ≠ 0) {H y : PowerSeries P}
    (hy : HasIntegralCoeffs w y) (hsol : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = H) {c : P}
    (hc : w c < 1) : IsArtinSchreierLeafAt w p π H PowerSeries.X y c := by
  rw [IsArtinSchreierLeafAt, recentre_X hsc hc, map_add, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, add_zero, recentreTail_X hsc hc]
  exact IsArtinSchreierLeaf.X_of_integral hp.out.two_le hπ
    ⟨constantCoeff_recentreTail c y, hasIntegralCoeffs_recentreTail hsc hy hc⟩
    (by rw [← recentreTail_pow_sub_C_mul (p := p) hsc hy hc, hsol])

/-- **The shape survives recentring.** Over a spherically complete perfect field of
characteristic `p`, let `H` be integral and let `(e, y)` satisfy the hypotheses of
`Singularity.Model.IsArtinSchreierLeaf.of_shape` with `q` integral and `g` bounded. Then `(e, y)`
is an Artin-Schreier leaf at every point `c` of the open unit disc. -/
theorem IsArtinSchreierLeafAt.of_shape {p : ℕ} [hp : Fact p.Prime] [CharP P p] [PerfectRing P p]
    (hsc : IsSphericallyComplete w) {π : P} (hπ : π ≠ 0) {H e y q g : PowerSeries P} {γ ρ : P}
    (hHi : HasIntegralCoeffs w H) (hq : HasIntegralCoeffs w q)
    (hqe : PowerSeries.subst e q = PowerSeries.X ^ p - PowerSeries.C γ * PowerSeries.X)
    (hγ0 : γ ≠ 0) (hγ : w γ ≤ 1) (hg : IsUnitBounded w g) (hρ : ρ ≠ 0)
    (hy : y = PowerSeries.C π * (PowerSeries.subst e g + PowerSeries.C ρ * PowerSeries.X))
    (he : PowerSeries.constantCoeff e = 0 ∧ HasIntegralCoeffs w e)
    (hyi : PowerSeries.constantCoeff y = 0 ∧ HasIntegralCoeffs w y)
    (hsol : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H) {c : P}
    (hc : w c < 1) : IsArtinSchreierLeafAt w p π H e y c := by
  have heB : HasIntegralCoeffs w e ∧ MvPowerSeries.constantCoeff e = 0 := ⟨he.2, he.1⟩
  have hc1 : w (valueAt w (fun _ : Unit => c) e) < 1 :=
    inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (r := fun _ : Unit => e) (fun _ => he.2)
      (fun _ => he.1) (fun _ => hc) ()
  have hchain := fun (A : PowerSeries P) (hA : IsUnitBounded w A) =>
    recentreTail_powerSeriesSubst_of_isUnitBounded (p := p) hsc heB hA hc
  rw [IsArtinSchreierLeafAt, constantCoeff_recentre hsc he.2 hc]
  refine IsArtinSchreierLeaf.of_shape hp.out hπ (hasIntegralCoeffs_recentreTail hsc hq hc1) ?_
    hγ0 hγ (isUnitBounded_recentreTail hsc hg hc1) hρ ?_
    ⟨constantCoeff_recentreTail c e, hasIntegralCoeffs_recentreTail hsc he.2 hc⟩
    ⟨constantCoeff_recentreTail c y, hasIntegralCoeffs_recentreTail hsc hyi.2 hc⟩ ?_
  · rw [← hchain q hq.isUnitBounded, hqe,
      recentreTail_pow_sub_C_mul (p := p) (f := PowerSeries.X) hsc (hasIntegralCoeffs_X w ()) hc,
      recentreTail_X hsc hc]
  · have hρX : IsUnitBounded w (PowerSeries.C ρ * PowerSeries.X) :=
      (isUnitBounded_C ρ).mul (Polydisc.isUnitBounded_X ())
    rw [hy, recentreTail_C_mul, recentreTail_add hsc (isUnitBounded_powerSeriesSubst heB hg) hρX hc,
      recentreTail_C_mul, recentreTail_X hsc hc, hchain g hg]
  · rw [← recentreTail_pow_sub_C_mul (p := p) hsc hyi.2 hc, hsol, hchain H hHi.isUnitBounded]

end Leaf

variable (k : Type u) [Field k] (p : ℕ)

/-- **The universal Artin-Schreier solution** (`Singularity.Model.ArtinSchreierUniversal`). Over a
large valued field, for `H` integral without constant term and `0 < |π| < 1`, if only finitely many
sets of splitting radii occur on the open unit disc, some `(e, y)` without constant terms is an
Artin-Schreier leaf at every point of that disc. -/
theorem artinSchreierUniversal : ArtinSchreierUniversal k p := by
  intro _ hp P _ _ _ w hL π H hπ hπ1 hH0 hHi hfin
  have := Fact.mk hp
  have := hL.isAlgClosed
  have hsc := hL.isSphericallyComplete
  by_cases hS : ∀ r : ℝ≥0, r < 1 → ArtinSchreierSplitsAt w p π 0 H r
  · obtain ⟨y, hy0, hyi, hsol⟩ := exists_integral_artinSchreier_of_splitsAt hπ hπ1 hH0 hHi hS
    exact ⟨PowerSeries.X, y, PowerSeries.constantCoeff_X, hy0,
      fun c hc => IsArtinSchreierLeafAt.X_of_integral hsc hπ hyi hsol hc⟩
  simp only [not_forall] at hS
  obtain ⟨r₀, hr₀, hns⟩ := hS
  obtain ⟨g, hg, -, q, e, y, γ, ρ, hq, hqe, hγ0, hγ, hρ, hy, he, hyi, hsol⟩ :=
    exists_artinSchreier_shape_of_not_splitsAt hsc hL.surjective hπ hπ1 hH0 hHi hfin hr₀ hns
  exact ⟨e, y, he.1, hyi.1, fun c hc =>
    IsArtinSchreierLeafAt.of_shape hsc hπ hHi hq hqe hγ0 hγ hg hρ hy he hyi hsol hc⟩

end Model

end Singularity
