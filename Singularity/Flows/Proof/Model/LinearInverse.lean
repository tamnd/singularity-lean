/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Model.LimitSubst

/-!
# Inverses of tuples of series with an invertible linear part

For the proof of Statement F (issue #1434). Let `E` be a tuple of `n` power series in `n`
variables without constant terms, whose linear terms form the matrix `M`, and let `M N = 1`. The
formal inverse function theorem of main (`Singularity.Polydisc.inverseLinear_spec`) gives a two
sided inverse `G = Polydisc.inverseLinear N E` for substitution. This file records that the linear
terms of `G` form the matrix `N`, and states the result in terms of coefficients.

## Main results

* `Singularity.Model.seriesLinearPart_inverseLinear`: the linear part of the inverse is `N`.
* `Singularity.Model.hasLinearPart_inverseLinear`: the inverse minus the linear substitution of
  `N` has order at least `2`.
* `Singularity.Model.exists_subst_inverse_of_mul_eq_one`: a tuple without constant terms whose
  linear coefficients form `M` has a right inverse for substitution, without constant terms, whose
  linear coefficients form `N`.

## Proof

Substituting `G` into `E` gives `X`, so the product of the linear parts of `E` and `G` is the
identity matrix (`Singularity.Model.seriesLinearPart_mul_eq_one`). Since `N M = 1` as well,
multiplying on the left by `N` shows that the linear part of `G` is `N`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity.Model

open Polydisc

variable {A : Type*} [CommRing A] {n : ℕ}

/-- A tuple with a linear part has no constant terms. -/
theorem constantCoeff_eq_zero_of_hasLinearPart {E : Fin n → MvPowerSeries (Fin n) A}
    {M : Matrix (Fin n) (Fin n) A} (hE : HasLinearPart E M) (i : Fin n) :
    constantCoeff (E i) = 0 := by
  have h := constantCoeff_eq_zero_of_two_le_order (hE i)
  rwa [map_sub, constantCoeff_linearSubst, sub_zero] at h

/-- If `E` has linear part `M` and `M N = 1`, then the linear part of the substitution inverse
`Polydisc.inverseLinear N E` is `N`. -/
theorem seriesLinearPart_inverseLinear {E : Fin n → MvPowerSeries (Fin n) A}
    {M N : Matrix (Fin n) (Fin n) A} (hMN : M * N = 1) (hE : HasLinearPart E M) :
    seriesLinearPart (inverseLinear N E) = N := by
  have hNM : N * M = 1 := mul_eq_one_comm.1 hMN
  obtain ⟨h0, hEG, -⟩ := inverseLinear_spec hMN hNM hE
  have hcomp : substComp E (inverseLinear N E) = X := funext hEG
  have h := seriesLinearPart_mul_eq_one (constantCoeff_eq_zero_of_hasLinearPart hE) h0 hcomp
  rw [seriesLinearPart_eq hE] at h
  calc seriesLinearPart (inverseLinear N E) = N * M * seriesLinearPart (inverseLinear N E) := by
        rw [hNM, Matrix.one_mul]
    _ = N := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- If `E` has linear part `M` and `M N = 1`, then `Polydisc.inverseLinear N E` has linear
part `N`. -/
theorem hasLinearPart_inverseLinear {E : Fin n → MvPowerSeries (Fin n) A}
    {M N : Matrix (Fin n) (Fin n) A} (hMN : M * N = 1) (hE : HasLinearPart E M) :
    HasLinearPart (inverseLinear N E) N := by
  have h0 := (inverseLinear_spec hMN (mul_eq_one_comm.1 hMN) hE).1
  have h := hasLinearPart_seriesLinearPart h0
  rwa [seriesLinearPart_inverseLinear hMN hE] at h

/-- **Inverse with a prescribed linear part.** If the series `E_i` have no constant terms, the
coefficient of `X_j` in `E_i` is `M_ij` and `M N = 1`, then some tuple `G` without constant terms,
with `N_ij` as the coefficient of `X_j` in `G_i`, satisfies `E_i(G) = X_i`. -/
theorem exists_subst_inverse_of_mul_eq_one (E : Fin n → MvPowerSeries (Fin n) A)
    (M N : Matrix (Fin n) (Fin n) A) (hE0 : ∀ i, constantCoeff (E i) = 0)
    (hE1 : ∀ i j, coeff (Finsupp.single j 1) (E i) = M i j) (hMN : M * N = 1) :
    ∃ G : Fin n → MvPowerSeries (Fin n) A, (∀ i, constantCoeff (G i) = 0) ∧
      (∀ i j, coeff (Finsupp.single j 1) (G i) = N i j) ∧ ∀ i, subst G (E i) = X i := by
  have hM : seriesLinearPart E = M := by
    ext i j
    rw [seriesLinearPart, Matrix.of_apply, hE1]
  have hE : HasLinearPart E M := hM ▸ hasLinearPart_seriesLinearPart hE0
  obtain ⟨h0, hEG, -⟩ := inverseLinear_spec hMN (mul_eq_one_comm.1 hMN) hE
  refine ⟨inverseLinear N E, h0, fun i j => ?_, hEG⟩
  have h := congrFun (congrFun (seriesLinearPart_inverseLinear hMN hE) i) j
  rwa [seriesLinearPart, Matrix.of_apply] at h

end Singularity.Model
