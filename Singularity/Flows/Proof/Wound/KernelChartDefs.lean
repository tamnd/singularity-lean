/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# Kernel charts in base coordinates

This file states the predicates of item F36 (Vis) of the plan for Statement F (issue #1434) that
split `Singularity.Model.ModelOfVisibleFlow` at a chart of the kernel of a Hasse-Schmidt map in
the base coordinates.

Throughout, `β` are `j` series in `j` variables over a valued field `(P, w)`, and `T` is a ring map
from the series in the `j` variables to the series in `j` new variables `X` with coefficients in the
old series. The coefficient of `X_i^n` in `T(f)` is the divided derivative `D_i^(n)(f)` along the
direction `i`.

## Main definitions

* `Singularity.Model.IsTaylorInBaseCoords`: `T` is a Taylor map in the coordinates `β`. Its constant
  term is the identity and `T(β_m) = β_m + X_m`.
* `Singularity.Model.IsKilledAlong`: the coefficients of `X_i^n` in `T(f)` vanish for `0 < n < q`.
* `Singularity.Model.IsKernelChart`: integral series `c` with constant terms `0` whose substitution
  keeps the sup norm of bounded series. A bounded series is killed along `i` up to `p^N` exactly
  when it is `g(c)` with `g` bounded, and every `β_m` with `m ≠ i` is `g(c)` with `g` bounded and
  free of the variable `i`.
* `Singularity.Model.IsArcOrder`: an order function on the series with integral coefficients. It is
  additive on products and at least the minimum on sums. It is `0` exactly on units and `⊤` on
  series whose coefficients all have absolute value less than `1`, and its finite values on series
  killed along `i` up to `p^N` are divisible by `p^N`.
* `Singularity.Model.KernelChartOfVisible`: a visible line flow of level data of the kind `flat` at
  level `j + 1` gives a Taylor map in the base coordinates of the model and a kernel chart along the
  last base direction.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

section Defs

variable {P : Type u} [Field P] (w : Valuation P ℝ≥0) (p : ℕ) {j : ℕ}

/-- The ring map `T` is a Taylor map in the coordinates `β`: its constant term is the identity and
`T(β_m) = β_m + X_m`. -/
def IsTaylorInBaseCoords (β : Fin j → MvPowerSeries (Fin j) P)
    (T : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P)) : Prop :=
  (∀ f, constantCoeff (T f) = f) ∧ ∀ m, T (β m) = C (β m) + X m

/-- The series `f` is killed along `i` up to `q`: the coefficient of `X_i^n` in `T(f)` is `0` for
`0 < n < q`. -/
def IsKilledAlong
    (T : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P))
    (i : Fin j) (q : ℕ) (f : MvPowerSeries (Fin j) P) : Prop :=
  ∀ n, 0 < n → n < q → coeff (Finsupp.single i n) (T f) = 0

/-- A kernel chart of level `N` along `i`: integral series `c` with constant terms `0` whose
substitution keeps the sup norm of bounded series. A bounded series is killed along `i` up to
`p^N` exactly when it is `g(c)` with `g` bounded, and every `β_m` with `m ≠ i` is `g(c)` with `g`
bounded and free of the variable `i`. -/
structure IsKernelChart (β : Fin j → MvPowerSeries (Fin j) P)
    (T : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P))
    (i : Fin j) (N : ℕ) (c : Fin j → MvPowerSeries (Fin j) P) : Prop where
  constantCoeff_eq : ∀ m, constantCoeff (c m) = 0
  valuation_coeff_le : ∀ m u, w (coeff u (c m)) ≤ 1
  unitNorm_subst : ∀ g : MvPowerSeries (Fin j) P, IsUnitBounded w g →
    unitNorm w (subst c g) = unitNorm w g
  killed_iff : ∀ f, IsUnitBounded w f →
    (IsKilledAlong T i (p ^ N) f ↔ ∃ g, IsUnitBounded w g ∧ f = subst c g)
  base : ∀ m, m ≠ i → ∃ g ∈ varsIn (R := P) {l | l ≠ i}, IsUnitBounded w g ∧ β m = subst c g

/-- An order function along `i` on the series with integral coefficients. It is additive on
products and at least the minimum on sums. It is `0` exactly when the constant term has absolute
value `1`, and `⊤` when every coefficient has absolute value less than `1`. A finite value on a
series killed along `i` up to `p^N` is divisible by `p^N`, and some variable has finite order. -/
structure IsArcOrder
    (T : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P))
    (i : Fin j) (ord : MvPowerSeries (Fin j) P → ℕ∞) : Prop where
  map_mul : ∀ f g, HasIntegralCoeffs w f → HasIntegralCoeffs w g → ord (f * g) = ord f + ord g
  min_le_map_add : ∀ f g, HasIntegralCoeffs w f → HasIntegralCoeffs w g →
    min (ord f) (ord g) ≤ ord (f + g)
  eq_zero_iff : ∀ f, HasIntegralCoeffs w f → (ord f = 0 ↔ w (constantCoeff f) = 1)
  eq_top : ∀ f, HasIntegralCoeffs w f → (∀ u, w (coeff u f) < 1) → ord f = ⊤
  dvd_of_isKilledAlong : ∀ (N : ℕ) f, HasIntegralCoeffs w f → IsKilledAlong T i (p ^ N) f →
    ∀ m : ℕ, ord f = m → p ^ N ∣ m
  exists_ne_top : ∃ m, ord (X m) ≠ ⊤

end Defs

variable (k : Type u) [Field k] (p : ℕ)

/-- **Kernel charts of a visible flow** (part of (Vis)). A visible line flow of level data of the
kind `flat` at level `j + 1` gives a Taylor map `T` in the base coordinates of the model and a
kernel chart of `T` along the last base direction. -/
def KernelChartOfVisible : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y, L.IsVisible →
        ∃ (T : MvPowerSeries (Fin (j + 1)) P →ₐ[P]
            MvPowerSeries (Fin (j + 1)) (MvPowerSeries (Fin (j + 1)) P)) (N : ℕ)
          (c : Fin (j + 1) → MvPowerSeries (Fin (j + 1)) P),
          IsTaylorInBaseCoords (Y.S.baseMap hj) T ∧
            IsKernelChart w p (Y.S.baseMap hj) T (Fin.last j) N c

end Model

end Singularity
