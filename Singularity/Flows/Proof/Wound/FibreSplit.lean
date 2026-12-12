/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.UnitSubstitution

/-!
# Fibre systems from universal fibres

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
This file reduces `Singularity.Model.ExistsFibreSystem` to three statements about universal
fibres.

A universal fibre `Ψ` for a separating basis, with a coefficient of `Ψ(t_j) - η(t_j)` of absolute
value at least `|λ|`, gives a fibre system after a unit substitution. With at least two fibre
variables the coefficient comes from the displacement bound through
`Singularity.Model.IsUniversalFibre.exists_coeff_ge`. With one fibre variable it comes from
attainment, which also gives the coefficient at `(e+1) v` needed by the shear.

## Main results

* `Singularity.Model.FibreSystem.of_coeff`: a universal fibre with a large coefficient gives a
  fibre system.
* `Singularity.Model.ExistsUniversalFibre`, `Singularity.Model.DisplacementBound`,
  `Singularity.Model.UniversalFibreAttains`: the three statements.
* `Singularity.Model.existsFibreSystem_of_split`: the three statements give `ExistsFibreSystem`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

section Assembly

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

/-- **A fibre system from a large coefficient.** A separating basis `y` with a universal fibre
`Ψ`, and a coefficient of `Ψ(t_j) - η(t_j)` of absolute value at least `|λ|`, give a fibre system,
when there are at least two fibre variables or the coefficient at `(e+1) v` is at most the one at
`v` for some `e ≥ 1`. -/
theorem FibreSystem.of_coeff {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}
    (L : LineFlow Y) (y : Fin (n - j) → K) (hy : AlgebraicIndependent (baseField k t j) y)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K)
    (Ψ : K →ₐ[k] MvPowerSeries (Fin (n - j)) P)
    (hΨ : IsUniversalFibre w (baseField k t j) η y Ψ) (v : Fin (n - j) →₀ ℕ)
    (hv : w L.lam ≤ w (coeff v (Ψ (lastBase t hj) - C (η (lastBase t hj)))))
    (hm : 2 ≤ n - j ∨ ∃ e, 1 ≤ e ∧
      w (coeff ((e + 1) • v) (Ψ (lastBase t hj) - C (η (lastBase t hj)))) ≤
        w (coeff v (Ψ (lastBase t hj) - C (η (lastBase t hj))))) :
    Nonempty (FibreSystem L) := by
  have := Y.T.isLarge.isAlgClosed
  obtain ⟨σ, hσ, D, hD⟩ := exists_isUnitSubst_coeff_subst_eq w
    (hΨ.isContractiveFibre.constantCoeff_sub_C _) L.lam hv hm
  exact ⟨{
    y := y
    algebraicIndependent := hy
    isSeparable := hsep
    Ψ := unitSubstFibre hσ Ψ
    isUniversalFibre := hΨ.unitSubst hσ
    exists_unit := ⟨D, by
      rw [unitSubstFibre_apply, hσ.subst_sub_C, hD, inv_mul_cancel₀ L.lam_ne, map_one]⟩ }⟩

end Assembly

variable (k : Type u) [Field k] (p : ℕ)

/-- **Universal fibres** (paper section 4). For level data of the kind `flat` at level `j + 1`,
there are a separating transcendence basis `y` of `K` over the base field at level `j` and a
universal fibre for `y` over that field. -/
def ExistsUniversalFibre : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved →
        ∃ (y : Fin (n - j) → K) (Ψ : K →ₐ[k] MvPowerSeries (Fin (n - j)) P),
          AlgebraicIndependent (baseField k t j) y ∧
          Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K ∧
          IsUniversalFibre w (baseField k t j) η y Ψ

/-- **(D) The displacement bound.** For a line flow with speed `λ` and at least two fibre
variables, some contractive fibre over the base field at level `j`, in a big isometric extension,
has a coefficient of `Ψ'(t_j) - η(t_j)` of absolute value at least `|λ|`. -/
def DisplacementBound : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y, 2 ≤ n - j →
        ∃ (E : BigIsometricExtension k w) (m' : ℕ) (Ψ' : K →ₐ[k] MvPowerSeries (Fin m') E.Q)
          (u : Fin m' →₀ ℕ), IsContractiveFibre E.val (baseField k t j) (E.i.comp η) Ψ' ∧
          E.val (E.i L.lam) ≤
            E.val (coeff u (Ψ' (lastBase t hj) - C (E.i (η (lastBase t hj)))))

/-- **(Att) Attainment in one fibre variable.** With one fibre variable, every universal fibre
`Ψ` over the base field at level `j` for a separating basis has a coefficient `v` of
`Ψ(t_j) - η(t_j)` of absolute value at least `|λ|` and some `e ≥ 1` with the coefficient at
`(e+1) v` at most the one at `v`. -/
def UniversalFibreAttains : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y, n - j = 1 →
        ∀ y : Fin (n - j) → K, AlgebraicIndependent (baseField k t j) y →
        Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K →
        ∀ Ψ : K →ₐ[k] MvPowerSeries (Fin (n - j)) P,
        IsUniversalFibre w (baseField k t j) η y Ψ →
        ∃ (v : Fin (n - j) →₀ ℕ) (e : ℕ), 1 ≤ e ∧
          w L.lam ≤ w (coeff v (Ψ (lastBase t hj) - C (η (lastBase t hj)))) ∧
          w (coeff ((e + 1) • v) (Ψ (lastBase t hj) - C (η (lastBase t hj)))) ≤
            w (coeff v (Ψ (lastBase t hj) - C (η (lastBase t hj))))

variable {k p}

/-- **Fibre systems from their parts.** Universal fibres, the displacement bound for at least two
fibre variables and attainment for one fibre variable give `ExistsFibreSystem`. -/
theorem existsFibreSystem_of_split (hU : ExistsUniversalFibre k p) (hD : DisplacementBound k p)
    (hA : UniversalFibreAttains k p) : ExistsFibreSystem k p := by
  intro _ K _ _ _ v n t s j hj hs hsj P _ _ _ w η hη Y hO L
  obtain ⟨y, Ψ, hy, hsep, hΨ⟩ := hU K v t s j hj hs hsj P w η hη Y hO
  by_cases h2 : 2 ≤ n - j
  · obtain ⟨E, m', Ψ', u, hΨ', hu⟩ := hD K v t s j hj hs hsj P w η hη Y hO L h2
    obtain ⟨v', hv'⟩ := hΨ.exists_coeff_ge E.val_i hΨ' (lastBase t hj) u
    exact FibreSystem.of_coeff L y hy hsep Ψ hΨ v' (by rw [← E.val_i]; exact hu.trans hv')
      (Or.inl h2)
  · obtain ⟨v', e, he, hv', hle⟩ :=
      hA K v t s j hj hs hsj P w η hη Y hO L (by omega) y hy hsep Ψ hΨ
    exact FibreSystem.of_coeff L y hy hsep Ψ hΨ v' hv' (Or.inr ⟨e, he, hle⟩)

end Model

end Singularity
