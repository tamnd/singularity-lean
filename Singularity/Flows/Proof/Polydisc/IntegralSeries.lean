/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.GenericTranslate
import Singularity.Flows.Proof.Level.OrderPInvariants
import Singularity.Flows.Proof.Polydisc.AdmissibleSubst
import Singularity.Flows.Proof.Polydisc.IntegralInverse
import Singularity.Flows.Proof.Polydisc.SubringNewton

/-!
# Integral series over an ultrametric normed field and their inverses

Part of item R-W of the plan for Statement F (issue #1434). Over an ultrametric normed field `K`,
a power series is integral when all its coefficients have norm at most `1`. For the norm valuation
`NormedField.valuation` this is `Singularity.Polydisc.HasIntegralCoeffs`
(`Singularity.Polydisc.hasIntegralCoeffs_valuation_iff`), and these series form the subring
`Singularity.Polydisc.integralSubring`. This file states the facts about integral series used by
the polydisc automorphisms in the norm language of `Polydisc/AdmissibleSubst.lean`, and the
inverse function theorem for integral families whose linear part has a determinant of norm `1`.

## Main results

* `Singularity.Polydisc.mem_integralSubring_valuation_iff`: membership in the integral subring
  for the norm valuation.
* `Singularity.Polydisc.hasIntegralCoeffs_valuation_iff_isCoeffBoundedPow`: integral series are
  the series with the coefficient bound of constant `1` and exponent `0`.
* `Singularity.Polydisc.IsAdmissibleSubst.mono`: admissibility for a radius gives admissibility
  for every larger radius.
* `Singularity.Polydisc.hasIntegralCoeffs_jacobian`: the Jacobian determinant of an integral
  family is integral.
* `Singularity.Polydisc.exists_admissibleInverse_of_norm_det_eq_one`: an integral family without
  constant terms whose linear part has a determinant of norm `1` has a two sided inverse for the
  composition, admissible with radius `0`.

## Proof

For the inverse, the determinant `J` of the linear part is not `0`, so
`Singularity.Polydisc.exists_integralInverse` gives a two sided inverse `G` for the substitution,
with constant terms `0` and `|G_u| |J|^(2|u|) ≤ |J|`. Since `|J| = 1` this says that `G` is
integral, and with its constant terms `0` it is admissible with radius `0`. Both families have
constant terms `0`, so composition with either of them is the formal substitution
(`Singularity.Polydisc.comp_eq_subst`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

section Jacobian

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The Jacobian determinant `det (∂τ_a / ∂X_b)` of a family `τ` with integral coefficients has
integral coefficients: so do the partial derivatives, and so does the determinant of a matrix of
integral series. -/
theorem hasIntegralCoeffs_jacobian {τ : Fin j → MvPowerSeries (Fin j) P}
    (hτ : ∀ m, HasIntegralCoeffs w (τ m)) : HasIntegralCoeffs w (jacobian τ) :=
  hasIntegralCoeffs_det fun a b => valuation_coeff_pderiv_le (hτ a) b

end Jacobian

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

section Norm

variable {σ : Type*} {f : MvPowerSeries σ K}

/-- A series lies in the integral subring for the norm valuation exactly when all its
coefficients have norm at most `1`. -/
theorem mem_integralSubring_valuation_iff :
    f ∈ integralSubring (σ := σ) (NormedField.valuation (K := K)) ↔ ∀ u, ‖coeff u f‖ ≤ 1 :=
  hasIntegralCoeffs_valuation_iff

/-- For the norm valuation, a series is integral exactly when it has the coefficient bound
`‖f_u‖ ≤ 1 · ρ^0` of exponent `0`, for any radius `ρ`. -/
theorem hasIntegralCoeffs_valuation_iff_isCoeffBoundedPow (ρ : ℝ) :
    HasIntegralCoeffs (NormedField.valuation (K := K)) f ↔ IsCoeffBoundedPow ρ 1 0 f := by
  rw [hasIntegralCoeffs_valuation_iff, isCoeffBoundedPow_zero_iff]

/-- The constant term of an integral series has norm at most `1`. -/
theorem norm_constantCoeff_le_one_of_hasIntegralCoeffs
    (hf : HasIntegralCoeffs (NormedField.valuation (K := K)) f) : ‖constantCoeff f‖ ≤ 1 := by
  simpa using hasIntegralCoeffs_valuation_iff.1 hf 0

end Norm

variable {j : ℕ}

omit [IsUltrametricDist K] in
/-- A family admissible with radius `ρ` is admissible with every radius `ρ' ≥ ρ`: only the bound
on the constant terms depends on the radius. -/
theorem IsAdmissibleSubst.mono {ρ ρ' : ℝ} {τ : Fin j → MvPowerSeries (Fin j) K}
    (hτ : IsAdmissibleSubst ρ τ) (hρ : ρ ≤ ρ') : IsAdmissibleSubst ρ' τ :=
  fun m => ⟨(hτ m).1, (hτ m).2.trans hρ⟩

/-- **The inverse of an integral family.** Let `τ` be a family of `j` series in `j` variables with
coefficients of norm at most `1` and constant terms `0`, whose linear part has a determinant of
norm `1`. Then some family `G`, admissible with radius `0`, is a two sided inverse of `τ` for the
composition: `τ ∘ G = X` and `G ∘ τ = X`. -/
theorem exists_admissibleInverse_of_norm_det_eq_one {τ : Fin j → MvPowerSeries (Fin j) K}
    (hτ : ∀ m u, ‖coeff u (τ m)‖ ≤ 1) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hdet : ‖(linearCoeffMatrix τ).det‖ = 1) :
    ∃ G : Fin j → MvPowerSeries (Fin j) K, IsAdmissibleSubst 0 G ∧
      (∀ m, comp NormedField.valuation τ (G m) = X m) ∧
        ∀ m, comp NormedField.valuation G (τ m) = X m := by
  have hJ : (linearCoeffMatrix τ).det ≠ 0 := fun h => by
    rw [h, norm_zero] at hdet
    exact zero_ne_one hdet
  obtain ⟨G, hG0, hGτ, hτG, hGb⟩ := exists_integralInverse (w := NormedField.valuation)
    (fun m => hasIntegralCoeffs_valuation_iff.2 (hτ m)) hτ0 hJ
  have hw : NormedField.valuation (linearCoeffMatrix τ).det = 1 := by
    rw [NormedField.valuation_apply]
    exact NNReal.eq hdet
  refine ⟨G, fun m => ⟨fun u => ?_, by simp [hG0 m]⟩, fun m => ?_, fun m => ?_⟩
  · have h := hGb m u
    rw [hw, one_pow, mul_one, NormedField.valuation_apply] at h
    rw [← coe_nnnorm]
    exact_mod_cast h
  · rw [comp_eq_subst hτ0]
    exact hτG m
  · rw [comp_eq_subst hG0]
    exact hGτ m

end Singularity.Polydisc
