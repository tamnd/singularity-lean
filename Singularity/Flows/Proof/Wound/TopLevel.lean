/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Radius
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# Invisible line flows at the top level: radius and contraction

This file states two named hypotheses of route B for (Inv) at the top level `n = j + 1`
(`Singularity.Model.FlowOfInvisibleAtTop`). They are statements only; nothing here is proved.

Both are about the Taylor map along the last base member `t_j`: a Hasse-Schmidt map `θ` of `K`
with `θ(t_j) = t_j + X` and `θ(t_i) = t_i` for the other base members. Such a `θ` is unique when
it exists. Over a perfect field `k` every Hasse-Schmidt map fixes `k` (write `c = d^(p^e)`, then
`θ(c) = c` up to terms of degree `p^e` for every `e`), so it is fixed on `k(t)` once its values on
the base are fixed, and it extends in at most one way through the separable extension `K / k(t)`.
So the statements quantify over every such `θ`, which reads as the Taylor map along `t_j`.

## Main definitions

* `Singularity.Model.RadiusEqLamAtTop`: (B1) the radius of the Taylor map along `t_j` is the
  absolute value `|λ|` of the speed of a line flow that is not visible. It is expected only
  under the integral displacement bound `|λ| ≥ r(θ)`; invisibility gives `|λ| ≤ r(θ)`.
* `Singularity.Model.ContractionAtTop`: (B2) the Taylor map along `t_j` contracts strictly at
  `|λ|`: `|θ_m g| |λ|^m < |g|` for `g ≠ 0` and `m ≥ 1`. This is open.

Let `C` be the closure of the algebraic closure of `k(t_0, …, t_(j-1))` in a complete
algebraically closed field containing `K`. Together with the statement that `K` lies in the
closure of `C(t_j)`, (B1) and (B2) are the hypotheses of the planned `notAttained_of_invisible`,
which shows that the distance from `t_j` to `C` is not attained.
-/

open NNReal ENNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable (k : Type u) [Field k] (p : ℕ)

/-- **(B1) The radius at the top level is the speed.** For `n = j + 1`: given a line flow that
is not visible, with start data, a fibre system and a wound orthonormal flag frame, every
Hasse-Schmidt map `θ` of `K` with `θ(t_j) = t_j + X` that fixes the other base members (the
Taylor map along `t_j`, unique when it exists) has radius `|λ|`. A named hypothesis of route B,
expected only under the integral displacement bound `|λ| ≥ r(θ)`; it is used by
`notAttained_of_invisible`. -/
def RadiusEqLamAtTop : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), n = j + 1 → StateFrame k p v t s →
    s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (Y : LevelData p w η t (j + 1) hj .flat)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → F.IsWound →
        ∀ L : LineFlow Y, ¬ L.IsVisible → StartData L → FibreSystem L →
        ∀ θ : HasseSchmidtMap K,
          θ.toRingHom (lastBase t hj) = PowerSeries.C (lastBase t hj) + PowerSeries.X →
          (∀ i, i ≠ Fin.castLE hj (Fin.last j) → θ.toRingHom (t i) = PowerSeries.C (t i)) →
          θ.radius v = (w L.lam : ℝ≥0∞)

/-- **(B2) Strict contraction at the top level.** With the data of `RadiusEqLamAtTop`, the
Taylor map `θ` along `t_j` contracts strictly at the speed: `|θ_m g| |λ|^m < |g|` for every
`g ≠ 0` and `m ≥ 1`. A named hypothesis of route B, open; it is used by
`notAttained_of_invisible`. -/
def ContractionAtTop : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), n = j + 1 → StateFrame k p v t s →
    s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (Y : LevelData p w η t (j + 1) hj .flat)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → F.IsWound →
        ∀ L : LineFlow Y, ¬ L.IsVisible → StartData L → FibreSystem L →
        ∀ θ : HasseSchmidtMap K,
          θ.toRingHom (lastBase t hj) = PowerSeries.C (lastBase t hj) + PowerSeries.X →
          (∀ i, i ≠ Fin.castLE hj (Fin.last j) → θ.toRingHom (t i) = PowerSeries.C (t i)) →
          ∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m → v (θ.coeff m g) * w L.lam ^ m < v g

end Model

end Singularity
