/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.LiftPoint

/-!
# Lifts that are small on the base are small on the unit ball

This file is part of item F41 of the plan for the proof of Statement F (issue #1434). The
separating flow of a curve setting needs a restricted series lift of `D` that is not uniformly
small on `η(K)` (`Singularity.Arc.CurveSetting.LiftNotUniformlySmall`). This file states, as an
open hypothesis on the ring of a curve setting, that a ring map `A → P[[X]]` which is uniformly
small on the constants `K'` and on `η(K)` is small on the whole unit ball of `A`, and derives
from it that every restricted series lift of the lifted action `D` is not uniformly small. The
argument uses only the clauses of a restricted series lift and the clause `ne` of
`Singularity.Arc.IsLiftOfGaAction`, so it holds for any `D`, not only for the canonical lift.

## Main definitions

* `Singularity.Arc.CurveSetting.SmallLiftsAreSmallOnBall`: the open hypothesis.

## Main results

* `Singularity.Arc.CurveSetting.liftNotUniformlySmall_of_smallLiftsAreSmallOnBall`: under the
  hypothesis, every restricted series lift of `D` is not uniformly small on `η(K)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal

universe u

namespace Singularity

namespace Arc

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (S : CurveSetting k p v)

/-- **Open hypothesis: lifts that are small on the base are small on the unit ball.** Every ring
map `φ : A → P[[X]]` such that

* each `φ(y)` is restricted with coefficients in `N` of absolute value at most `|y|`, and has
  constant term `y`,
* some `c < 1` bounds `|φ_m(y)| ≤ c |y|` for `y ∈ K'` and `m > 0`,
* some `c < 1` bounds `|φ_m(η(g))| ≤ c |η(g)|` for `g ∈ K` and `m > 0`,

has `|φ_m(y)| < 1` for every `y` of the unit ball of `A` and every `m > 0`.

This is an OPEN hypothesis. It fails on some curve settings, namely when the constants `K'`
approximate `η(K)` strictly better than the closure of the base does. Whether it holds at
`Singularity.Arc.CurveSetting.ofLevel` is open. There it would follow from a covering statement
for good points, which is also open. The weak parametrization
`Singularity.Hull.HullSetting.HasCountableHullParametrization`, for some radius `c > 0`, is not
known to suffice. -/
def SmallLiftsAreSmallOnBall : Prop :=
  ∀ φ : S.A →+* PowerSeries S.P,
    (∀ y : S.A, IsRestrictedSeriesLE S.w S.N (S.w y) (φ y) ∧ coeff 0 (φ y) = y) →
    (∃ c : ℝ≥0, c < 1 ∧ ∀ y : S.A, (y : S.P) ∈ S.K' → ∀ m, 0 < m →
        S.w (coeff m (φ y)) ≤ c * S.w y) →
    (∃ c : ℝ≥0, c < 1 ∧ ∀ (g : K) m, 0 < m →
        S.w (coeff m (φ ⟨S.η g, S.mem_A g⟩)) ≤ c * S.w (S.η g)) →
    ∀ y : S.A, S.w y ≤ 1 → ∀ m, 0 < m → S.w (coeff m (φ y)) < 1

variable {S}

/-- **Lifts are not uniformly small, from the open hypothesis.** If lifts of the curve setting
that are small on the base are small on the unit ball, then every restricted series lift of the
lifted action `D` is not uniformly small on `η(K)`: otherwise its coefficients would be small on
the unit ball, while some `D_m x` with `m > 0` and `|x| ≤ 1` has absolute value `1`.

The hypothesis is about the one curve setting `S`. It is to be used only at the curve settings
built at a level (`Singularity.Arc.CurveSetting.ofLevel`), never for all curve settings, since it
fails on some of them. Any downstream use at `Singularity.Arc.CurveSetting.ofLevel` carries the
open hypothesis `Singularity.Arc.CurveSetting.SmallLiftsAreSmallOnBall` there, which may be
false. -/
theorem liftNotUniformlySmall_of_smallLiftsAreSmallOnBall (hS : S.SmallLiftsAreSmallOnBall)
    {φ₀ : S.A →+* PowerSeries S.P}
    (hφ₀ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀) : S.LiftNotUniformlySmall φ₀ := by
  by_contra hnu
  simp only [LiftNotUniformlySmall] at hnu
  push_neg at hnu
  obtain ⟨c, hc, hle⟩ := hnu
  obtain ⟨hser, hD, hK'⟩ := hφ₀
  have hsmall := hS φ₀ hser hK' ⟨c, hc, hle⟩
  obtain ⟨m, x, hm, hx, hDx⟩ := S.ga.ne
  have h1 : S.w ((S.D m x : S.P)) < 1 := by
    have := Valuation.map_sub_lt S.w (hsmall x hx m hm) (hD x hx m)
    rwa [sub_sub_cancel] at this
  exact h1.ne hDx

end CurveSetting

end Arc

end Singularity
