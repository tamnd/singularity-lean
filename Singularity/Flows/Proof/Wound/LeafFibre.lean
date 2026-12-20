/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LeafDisc

/-!
# Leaf fibres

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
This file states the steps of the leaf route that turn a leaf disc into a universal fibre of the
model field and carry it to the field `K`.

Fix flat level data at level `j + 1`, a line flow with speed `λ` and a leaf disc `(u, A)` of the
quotient coordinates over the orbit of the flow. The leaf substitution sends `X_m` to `u_m(Z_0)`
for `m ≤ j` and `X_m` to `Z_(m-j)` for `m > j`. Applied to the virtual coordinates of the model,
it gives the leaf fibre, a map of the model field into series in the `n - j` fibre variables.

* `Singularity.Model.ExistsLeafFibre`: the leaf substitution of the virtual coordinates is a map
  of `k`-algebras.
* `Singularity.Model.LeafFibreMovesLastBase`: the leaf fibre moves `t_j` along `λ A(Z_0)`.
* `Singularity.Model.LeafFibreFixesBase`: the leaf fibre fixes `t_m` for `m < j`.
* `Singularity.Model.LeafFibreUniversal`: with integral displacement on the model, the leaf fibre
  is universal over the base field at level `j` for a leaf basis.
* `Singularity.Model.CarriedFibreDisplacement`: a fibre of `K` that is the leaf fibre followed by
  a substitution that does not shrink coefficients moves `t_j` by at least `|λ|`.

## Main definitions

* `Singularity.Model.leafSubst`, the leaf substitution.
* The five statements above.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

/-- The leaf substitution of a family `u` of series in one variable: `X_m` goes to `u_m(Z_0)`
for `m ≤ j` and to `Z_(m-j)` for `m > j`, in series in the `n - j` variables `Z`. -/
noncomputable def leafSubst {P : Type u} [Field P] {n j : ℕ} (hj : j + 1 ≤ n)
    (u : Fin (j + 1) → PowerSeries P) : Fin n → MvPowerSeries (Fin (n - j)) P := fun m =>
  if h : (m : ℕ) ≤ j then
    PowerSeries.subst (X ⟨0, Nat.sub_pos_of_lt hj⟩ : MvPowerSeries (Fin (n - j)) P)
      (u ⟨m, Nat.lt_succ_of_le h⟩)
  else X ⟨(m : ℕ) - j, by have := m.2; omega⟩

variable (k : Type u) [Field k] (p : ℕ)

/-- **Leaf fibres exist.** For a leaf disc `(u, A)` over the orbit of a line flow, the leaf
substitution of the virtual coordinates of the model is a map of `k`-algebras on the model field.

Not vacuous: the leaf disc of `Singularity.Model.IsLeafDisc` has integral entries without
constant terms, so the leaf substitution is a substitution of series without constant terms. -/
def ExistsLeafFibre : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
        ∀ (u : Fin (j + 1) → PowerSeries P) (A : PowerSeries P),
          IsLeafDisc w Y.W (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A →
          ∃ Ψ₀ : Y.S.M →ₐ[k] MvPowerSeries (Fin (n - j)) P,
            ∀ h : Y.S.M, Ψ₀ h = subst (leafSubst hj u) (Y.S.Φ h)

/-- **The leaf fibre moves the last base member along the leaf.** A map of the model field that
is the leaf substitution of the virtual coordinates sends `t_j` to `η(t_j) + λ A(Z_0)`.

Not vacuous: maps of this kind exist when `Singularity.Model.ExistsLeafFibre` holds. -/
def LeafFibreMovesLastBase : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
        ∀ (u : Fin (j + 1) → PowerSeries P) (A : PowerSeries P),
          IsLeafDisc w Y.W (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A →
          ∀ Ψ₀ : Y.S.M →ₐ[k] MvPowerSeries (Fin (n - j)) P,
            (∀ h : Y.S.M, Ψ₀ h = subst (leafSubst hj u) (Y.S.Φ h)) →
            Ψ₀ ⟨lastBase t hj, Y.lastBase_mem⟩ = C (η (lastBase t hj)) +
              C L.lam * PowerSeries.subst (X ⟨0, by omega⟩ : MvPowerSeries (Fin (n - j)) P) A

/-- **The leaf fibre fixes the base.** A map of the model field that is the leaf substitution of
the virtual coordinates sends each base member `t_m`, `m < j`, to the constant `η(t_m)`.

Not vacuous: maps of this kind exist when `Singularity.Model.ExistsLeafFibre` holds. -/
def LeafFibreFixesBase : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
        ∀ (u : Fin (j + 1) → PowerSeries P) (A : PowerSeries P),
          IsLeafDisc w Y.W (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A →
          ∀ Ψ₀ : Y.S.M →ₐ[k] MvPowerSeries (Fin (n - j)) P,
            (∀ h : Y.S.M, Ψ₀ h = subst (leafSubst hj u) (Y.S.Φ h)) →
            ∀ (m : Fin n) (hm : (m : ℕ) < j),
              Ψ₀ ⟨t m, Y.S.base_mem ⟨m, by omega⟩⟩ = C (η (t m))

/-- **The leaf fibre is universal.** Assume integral displacement on the model. A map of the
model field that is the leaf substitution of the virtual coordinates and fixes the base is a
universal fibre over the base field at level `j`, for a separating basis `y₀` of the model field
that starts with `t_j` and whose other members have an invertible fibre matrix.

Not vacuous: such a basis exists by `Singularity.Model.PowerSeriesModel.exists_leafBasis`. -/
def LeafFibreUniversal : Prop :=
  IntegralDisplacementOnModel k p →
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
        ∀ (u : Fin (j + 1) → PowerSeries P) (A : PowerSeries P),
          IsLeafDisc w Y.W (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A →
          ∀ Ψ₀ : Y.S.M →ₐ[k] MvPowerSeries (Fin (n - j)) P,
            (∀ h : Y.S.M, Ψ₀ h = subst (leafSubst hj u) (Y.S.Φ h)) →
            (∀ (m : Fin n) (hm : (m : ℕ) < j),
              Ψ₀ ⟨t m, Y.S.base_mem ⟨m, by omega⟩⟩ = C (η (t m))) →
            ∀ y₀ : Fin (n - j) → Y.S.M, (y₀ ⟨0, by omega⟩ : K) = lastBase t hj →
            AlgebraicIndependent ((baseField k t j).comap Y.S.M.val) y₀ →
            Algebra.IsSeparable
              (IntermediateField.adjoin ((baseField k t j).comap Y.S.M.val) (Set.range y₀))
              Y.S.M →
            (Matrix.of fun a b : Fin (n - j - 1) =>
              coeff (Finsupp.single (⟨j + 1 + (b : ℕ), by have := b.2; omega⟩ : Fin n) 1)
                (Y.S.Φ (y₀ ⟨(a : ℕ) + 1, by have := a.2; omega⟩))).det ≠ 0 →
            IsUniversalFibre w ((baseField k t j).comap Y.S.M.val) (η.comp Y.S.M.val) y₀ Ψ₀

/-- **The carried fibre moves the last base member by the speed.** Let `Ψ₀` be a map of the
model field that sends `t_j` to `η(t_j) + λ A(Z_0)`, and let `Ψ` be a fibre of `K` that is `Ψ₀`
followed by a substitution `c` of integral series without constant terms such that every
coefficient of an integral series is at most some coefficient of its image under `c`. Then some
coefficient of `Ψ(t_j) - η(t_j)` has absolute value at least `|λ|`: the coefficient of `A` of
absolute value `1` survives the substitution.

Not vacuous: the hypotheses hold with `c` the identity and `Ψ₀` the leaf fibre, when the model
field is all of `K`. -/
def CarriedFibreDisplacement : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
        ∀ (u : Fin (j + 1) → PowerSeries P) (A : PowerSeries P),
          IsLeafDisc w Y.W (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A →
          ∀ Ψ₀ : Y.S.M →ₐ[k] MvPowerSeries (Fin (n - j)) P,
            Ψ₀ ⟨lastBase t hj, Y.lastBase_mem⟩ = C (η (lastBase t hj)) +
              C L.lam * PowerSeries.subst (X ⟨0, by omega⟩ : MvPowerSeries (Fin (n - j)) P) A →
            ∀ (Ψ : K →ₐ[k] MvPowerSeries (Fin (n - j)) P)
              (c : Fin (n - j) → MvPowerSeries (Fin (n - j)) P),
            (∀ l, constantCoeff (c l) = 0 ∧ HasIntegralCoeffs w (c l)) →
            (∀ h : Y.S.M, Ψ h = subst c (Ψ₀ h)) →
            (∀ f : MvPowerSeries (Fin (n - j)) P, HasIntegralCoeffs w f → ∀ e,
              ∃ e', w (coeff e f) ≤ w (coeff e' (subst c f))) →
            ∃ e, w L.lam ≤ w (coeff e (Ψ (lastBase t hj) - C (η (lastBase t hj))))

end Model

end Singularity
