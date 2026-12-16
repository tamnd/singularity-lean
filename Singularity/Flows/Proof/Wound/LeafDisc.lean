/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Substitution
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# Leaf discs

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
This file states the inputs of the leaf route to `Singularity.Model.ExistsUniversalFibre` and
`Singularity.Model.DisplacementBound`.

* A leaf disc of quotient coordinates `W` over a curve `U` (`Singularity.Model.IsLeafDisc`) is an
  integral disc `u` in one variable with `W(u) = U(A)`, through which every integral disc `a` with
  `W(a) = U(f)` factors. For level data and a line flow, `W` is the family of quotient coordinates
  and `U` is the orbit of the origin under the flow.
* Integral displacement on the model (`Singularity.Model.IntegralDisplacementOnModel`): every
  contractive fibre of the model field moves the last base member by at most the speed `|λ|`.
* Fibres extend to the field (`Singularity.Model.FibreExtendsToField`): a universal fibre of the
  model field extends to a universal fibre of `K` for the fibre members of `t`, by a substitution
  that does not shrink coefficients.

## Main definitions

* `Singularity.Model.IsLeafDisc`, `Singularity.Model.ExistsLeafDisc`
* `Singularity.Model.IntegralDisplacementOnModel`
* `Singularity.Model.FibreExtendsToField`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

/-- The last base member `t_j` lies in the model field at level `j + 1`. -/
theorem LevelData.lastBase_mem {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K]
    [Algebra k P] {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ}
    {t : Fin n → K} {j : ℕ} {hj : j + 1 ≤ n} {κ : QuotientKind}
    (Y : LevelData p w η t (j + 1) hj κ) : lastBase t hj ∈ Y.S.M :=
  Y.S.base_mem ⟨Fin.castLE hj (Fin.last j), by simp⟩

/-- A leaf disc of `W` over the curve `U`: the family `u` and the series `A` in one variable are
integral without constant terms, `A` has a coefficient of absolute value `1` and a nonzero linear
coefficient, `W(u) = U(A)`, and every integral disc `a` with `W(a) = U(f)`, over every isometric
extension, factors through the leaf: `f = A(θ)` and `a = u(θ)` for an integral `θ` without
constant term.

Not vacuous: for `p = 2`, `W = (X_0, X_1^2 - π X_1)` with `0 < |π| < 1` and `U = (0, λ Z)` with
`|λ| = 1`, the disc `u = (0, Z)` and `A = λ⁻¹ (Z^2 - π Z)` is a leaf disc. A disc `a` with
`W(a) = U(f)` has `a_0 = 0` and `a_1^2 - π a_1 = λ f`, so `θ = a_1` works. -/
structure IsLeafDisc {P : Type u} [Field P] (w : Valuation P ℝ≥0) {j : ℕ}
    (W : Fin j → MvPowerSeries (Fin j) P) (U u : Fin j → PowerSeries P) (A : PowerSeries P) :
    Prop where
  u_integral : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ HasIntegralCoeffs w (u m)
  A_integral : PowerSeries.constantCoeff A = 0 ∧ HasIntegralCoeffs w A
  exists_unit : ∃ e, w (PowerSeries.coeff e A) = 1
  coeff_one_ne : PowerSeries.coeff 1 A ≠ 0
  subst_eq : ∀ m, subst u (W m) = PowerSeries.subst A (U m)
  factor : ∀ (Q : Type u) [Field Q] (w' : Valuation Q ℝ≥0) (i : P →+* Q), (∀ x, w' (i x) = w x) →
    ∀ (m' : ℕ) (a : Fin j → MvPowerSeries (Fin m') Q) (f : MvPowerSeries (Fin m') Q),
      (∀ m, constantCoeff (a m) = 0 ∧ HasIntegralCoeffs w' (a m)) →
      constantCoeff f = 0 → HasIntegralCoeffs w' f →
      (∀ m, subst a (MvPowerSeries.map i (W m)) = PowerSeries.subst f (PowerSeries.map i (U m))) →
      ∃ θ : MvPowerSeries (Fin m') Q, constantCoeff θ = 0 ∧ HasIntegralCoeffs w' θ ∧
        PowerSeries.subst θ (PowerSeries.map i A) = f ∧
        ∀ m, a m = PowerSeries.subst θ (PowerSeries.map i (u m))

variable (k : Type u) [Field k] (p : ℕ)

/-- **Leaf discs.** For flat level data with a line flow `L`, the quotient coordinates `Y.W` have
a leaf disc over the orbit of the origin under the flow of `L`.

Not vacuous: in the polydisc model of a flat level with `β` a translation and one Artin-Schreier
step `W = (X_0, X_1^2 - π X_1)`, a line flow has `|λ| = 1`, its orbit is `(0, λ Z)`, and the leaf
disc of `Singularity.Model.IsLeafDisc` is one. -/
def ExistsLeafDisc : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
        ∃ (u : Fin (j + 1) → PowerSeries P) (A : PowerSeries P),
          IsLeafDisc w Y.W (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A

/-- **Integral displacement on the model.** For a line flow with speed `λ`, every contractive
fibre of the model field over the base field at level `j`, in any isometric extension and in any
number of variables, moves `t_j` by at most `|λ|`.

Not vacuous: in the polydisc model of `Singularity.Model.ExistsLeafDisc`, a contractive fibre has
an integral base part `a` with `W(a) = U(f)`, so it moves `t_1` by `a_1^2 - π a_1`, whose
coefficients have absolute value at most `1 = |λ|`, while the leaf fibre attains `1`. -/
def IntegralDisplacementOnModel : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
        ∀ (Q : Type u) [Field Q] [Algebra k Q] (w' : Valuation Q ℝ≥0) (i : P →ₐ[k] Q),
          (∀ x, w' (i x) = w x) → ∀ (m' : ℕ) (Ψ' : Y.S.M →ₐ[k] MvPowerSeries (Fin m') Q),
          IsContractiveFibre w' ((baseField k t j).comap Y.S.M.val) ((i.comp η).comp Y.S.M.val)
            Ψ' → ∀ u,
          w' (coeff u (Ψ' ⟨lastBase t hj, Y.lastBase_mem⟩ - C (i (η (lastBase t hj))))) ≤
            w' (i L.lam)

/-- **Fibres extend to the field.** A universal fibre `Ψ₀` of the model field over the base field
at level `j`, for a separating basis, extends to a universal fibre `Ψ` of `K` over the base field
for the fibre members `t_j, ..., t_(n-1)`: `Ψ = c(Ψ₀)` on the model field, for integral series `c`
without constant terms such that every coefficient of an integral series is at most some
coefficient of its image under `c`.

Not vacuous: when the model field is all of `K`, `c` is the identity and `Ψ = Ψ₀`, because the
linear part of a fibre is a derivation, so it is invertible on one separating basis exactly when
it is invertible on every one. -/
def FibreExtendsToField : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved →
        ∀ (y₀ : Fin (n - j) → Y.S.M) (Ψ₀ : Y.S.M →ₐ[k] MvPowerSeries (Fin (n - j)) P),
          AlgebraicIndependent ((baseField k t j).comap Y.S.M.val) y₀ →
          Algebra.IsSeparable
            (IntermediateField.adjoin ((baseField k t j).comap Y.S.M.val) (Set.range y₀)) Y.S.M →
          IsUniversalFibre w ((baseField k t j).comap Y.S.M.val) (η.comp Y.S.M.val) y₀ Ψ₀ →
          ∃ (Ψ : K →ₐ[k] MvPowerSeries (Fin (n - j)) P)
            (c : Fin (n - j) → MvPowerSeries (Fin (n - j)) P),
            IsUniversalFibre w (baseField k t j) η (fun l => t ⟨j + l, by have := l.2; omega⟩) Ψ ∧
            (∀ l, constantCoeff (c l) = 0 ∧ HasIntegralCoeffs w (c l)) ∧
            (∀ h : Y.S.M, Ψ h = subst c (Ψ₀ h)) ∧
            ∀ f : MvPowerSeries (Fin (n - j)) P, HasIntegralCoeffs w f → ∀ e,
              ∃ e', w (coeff e f) ≤ w (coeff e' (subst c f))

end Model

end Singularity
