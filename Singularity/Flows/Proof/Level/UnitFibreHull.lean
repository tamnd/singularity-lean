/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.LevelData
import Singularity.Flows.Proof.Reduction

/-!
# Unit fibre hulls of level data

The hull square of level data may contract the fibre. A unit fibre hull is a hull square of the
same level whose lift moves the fibre coordinates by a linear map of unit determinant. Two open
hypotheses are stated at the levels of a state frame: `Singularity.Model.ExistsUnitFibreHull`
(one exists) and `Singularity.Model.UnitFibreHullIndependent` (independent coordinates).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity.Model

open Polydisc Hull

namespace LevelData

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind} (Y : LevelData p w η t j hj κ)

/-- The linear part of the motion of the fibre coordinates under `lift`: the entry at `(l, l')`
is the coefficient of the hull variable `l'` in `lift` of the coordinate change of `j + l`. -/
def fibreLinear (lift : Fin n ⊕ Fin 0 → MvPowerSeries (Fin (n - j)) P) :
    Matrix (Fin (n - j)) (Fin (n - j)) P :=
  Matrix.of fun l l' =>
    coeff (Finsupp.single l' 1) (subst lift (Y.c ⟨j + l, by have := l.isLt; omega⟩))

/-- A unit fibre hull of the level: a polydisc hull of `K` over the base field in the fibre
variables, with an integral lift without constant terms that kills the base series, sends the
Taylor series of `η(h)` to the expansion of `h`, and moves the fibre coordinates by a linear map
whose determinant has absolute value `1`, so that the hull sees the closed unit fibre polydisc.

Model status: [G], no [D] model at j < n; at j = n it is inhabited by `nonempty_unitFibreHull_of_eq`.
Its existence for frames with `s < n` is `Singularity.Model.ExistsUnitFibreHull`, which Statement F
implies. -/
structure UnitFibreHull where
  H : PolydiscHull w η ⊤ Y.T.B₀ (n - j)
  lift : Fin n ⊕ Fin 0 → MvPowerSeries (Fin (n - j)) P
  valuation_coeff_lift_le : ∀ a u, w (coeff u (lift a)) ≤ 1
  constantCoeff_lift : ∀ a, constantCoeff (lift a) = 0
  subst_lift_taylor : ∀ h : K,
    subst lift (Y.T.taylor ⟨η h, Y.T.map_mem_KK h⟩) = H.ex ⟨h, trivial⟩
  subst_lift_base : ∀ i, subst lift (Y.T.base i) = (0 : MvPowerSeries (Fin (n - j)) P)
  valuation_det_fibreLinear : w (Y.fibreLinear lift).det = 1

namespace UnitFibreHull

variable {Y}

/-- Some combinations of the hull series with coefficients in the base field `K'` of the level,
with integral coefficients, one for each hull variable, are independent on the unit polydisc:
each coefficient of a polynomial `G` is bounded by the sup norm of `G` at these combinations. -/
def HasIndependentCoordinatesOverBase (U : Y.UnitFibreHull) : Prop :=
  ∃ y : Fin (n - j) → MvPowerSeries (Fin (n - j)) P,
    (∀ l, (∃ (r : ℕ) (c : Fin r → P) (h : Fin r → K), (∀ s, c s ∈ Y.T.K') ∧
        y l = ∑ s, C (c s) * U.H.ex ⟨h s, trivial⟩) ∧ ∀ u, w (coeff u (y l)) ≤ 1) ∧
      ∀ (G : MvPolynomial (Fin (n - j)) P) (u : Fin (n - j) →₀ ℕ),
        (w (G.coeff u) : ℝ) ≤ unitNorm w (MvPolynomial.aeval y G)

variable (Y)

/-- The hull square of the level is a unit fibre hull when its lift has unit determinant. -/
def ofHullSetting (h : w (Y.fibreLinear Y.T.lift).det = 1) : Y.UnitFibreHull :=
  ⟨Y.T.H, Y.T.lift, Y.T.valuation_coeff_lift_le, Y.T.constantCoeff_lift, Y.T.subst_lift_taylor,
    Y.T.subst_lift_base, h⟩

end UnitFibreHull

/-- At the top level there are no fibre variables, and the hull square is a unit fibre hull. -/
theorem nonempty_unitFibreHull_of_eq (h : j = n) : Nonempty Y.UnitFibreHull := by
  have : IsEmpty (Fin (n - j)) := ⟨fun l => by have := l.isLt; omega⟩
  exact ⟨UnitFibreHull.ofHullSetting Y (by rw [Matrix.det_isEmpty, map_one])⟩

end LevelData

variable (k : Type u) [Field k] (p : ℕ)

/-- **Open hypothesis.** Over a perfect field `k`, for a state frame with `s < n`, level data at a
level `j ≥ s` over an isometric embedding whose tangent setting preserves orthonormality have
independent coordinates over the base field for every unit fibre hull, unless `(K, v)` has a
separating flow.

Model status: [G], no [D] model at j < n. At j = n it is [D]: with no hull coordinates, independence is trivial.
Second line of defence: Statement F implies it. A state frame with `s < n` over a perfect `k` gives
the hypotheses of `Singularity.SeparatingFlowOver`, so Statement F gives the first disjunct
`HasSeparatingFlow k v`. -/
def UnitFibreHullIndependent : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (κ : QuotientKind) (Y : LevelData p w η t j hj κ),
        Y.T.toTangentSetting.OrthonormalPreserved → HasSeparatingFlow k v ∨
          ∀ U : Y.UnitFibreHull, U.HasIndependentCoordinatesOverBase

/-- **Open hypothesis.** Over a perfect field `k`, for a state frame with `s < n`, level data at a
level `j ≥ s` over an isometric embedding whose tangent setting preserves orthonormality have a
unit fibre hull, unless `(K, v)` has a separating flow.

Model status: [G], no [D] model at j < n. At j = n it is [D], by `LevelData.nonempty_unitFibreHull_of_eq`.
Second line of defence: Statement F implies it. A state frame with `s < n` over a perfect `k` gives
the hypotheses of `Singularity.SeparatingFlowOver`, so Statement F gives the first disjunct
`HasSeparatingFlow k v`. -/
def ExistsUnitFibreHull : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (κ : QuotientKind) (Y : LevelData p w η t j hj κ),
        Y.T.toTangentSetting.OrthonormalPreserved →
          HasSeparatingFlow k v ∨ Nonempty Y.UnitFibreHull

end Singularity.Model
