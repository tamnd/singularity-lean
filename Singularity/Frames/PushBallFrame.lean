/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.PushVisible

/-!
# The pushed ball on a cube frame

Statement P (issue #1432), item PC.7g, the frame side of step G19: the ball along which the radii step pushes, carried from the function field `K` of the cube frame `C` to the function field `K′` of a cube frame `C′` with new variables, and the hand-off `V` of the assembly `DirectionData.isDirectionConclusion_of_push` built from `DirectionData.PushVisibleAt`.

## Main definitions

* `Singularity.LinkFrame.CubeFrame.IsPushBall κ ν qK qb`: `qb : K′ → K′[[σ]]` has constant term the identity, extends the ball `qK` of `K` along `κ`, and fixes the new coordinates `t_{ν i}`.
* `Singularity.LinkFrame.CubeFrame.DirectionData.pushRadii D x mult qK π a`: the hand-off for the ball `qK` with coordinates `x` and multiplicative coordinates `mult`, the boundary generator `π` on `K` and the exponent `a`: for all chart binders of the direction conclusion and every ball `qb` that extends `qK`, `PushVisibleAt` holds with `π₀ = κ(π)` and `h = π₀^a`.

## The choices

The hand-off quantifies over every `qb` with the clauses of `IsPushBall`, not over one chosen ball. The radii step then reads the ball it is given, and the descent needs one ball with these clauses; it gets it from the existence theorem `LinkFrame.CubeFrame.exists_isPushBall` of the next part of step G19, so that the hand-off is not used for a `qK` and a `κ` with no such ball. With this form no uniqueness of the ball is needed. The ball `qK` on `K` and its coordinates are parameters: they come from the chart `C♯` of the direction data and are fixed before the radii. The generator `π₀` of the boundary at the pushed centre is pinned to `κ(π)` for one element `π` of the stalk at the centre of `η₁ = C.gaussExtOf w ρ`, which the caller takes to generate the boundary there (`boundary_invertible` of the frame of `C`). So `π` is chosen on `K` before the radii, the exponent `k` with `ϖ^k ∈ (π)` from `radical_ϖ` and the exponent `n₀` of the ball denominator depend only on the direction data, and `c₀ = k n₀` in (W1) does not depend on `C′`. The exponent `a` is a parameter for the same reason; it is chosen after `π` and the ball denominator of `qK`, as the bound in (W1) asks.

## An example

With no new variables (`s = 0`), no directions and the empty ball (`σ` empty), the only `IsPushBall` is the constant embedding, and `pushRadii` says at each `C′` what `PushVisibleAt` says in the cell-free case: (W1) holds with `u = h₀ = 1`, `c₀ = 0` and `a ≥ Σ_{v ∈ S} ⌈N_v⌉ + 2`, (W4) and (W5) range over the empty set, and the rest is the chart clause at the centre. The characteristic plays no role.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- `qb` is a pushed ball of the ball `qK` of `K` on `K′` along `κ`, for the new coordinates `t_{ν i}`: the constant term of `qb f` is `f`, `qb (κ g)` is `qK g` with `κ` applied to its coefficients, and `qb` fixes every `t_{ν i}`. -/
def IsPushBall {C : A.CubeFrame S} {S' : Finset Patching.Var} {C' : A.CubeFrame S'}
    (κ : C.frame.X.functionField →+* C'.frame.X.functionField) {s : ℕ} (ν : Fin s → S')
    {σX : Type*}
    (qK : letI := (toFunctionField C.frame.toBase).toAlgebra
      C.frame.X.functionField →ₐ[k] MvPowerSeries σX C.frame.X.functionField)
    (qb : letI := (toFunctionField C'.frame.toBase).toAlgebra
      C'.frame.X.functionField →ₐ[k] MvPowerSeries σX C'.frame.X.functionField) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (qb f) = f) ∧
    (∀ g, qb (κ g) = MvPowerSeries.map κ (qK g)) ∧
    ∀ i, qb (C'.coordFn (ν i)) = MvPowerSeries.C (C'.coordFn (ν i))

variable {C : A.CubeFrame S} {w : A.Link} {ρ : Patching.Var → ℝ}
  {hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0}

/-- The hand-off of the push for the ball `qK` of `K` with coordinates `x` and multiplicative coordinates `mult`, and the exponent `a`: for all chart binders of the direction conclusion (the cube frame `C′` over `C` with map `κ` of function fields, the new variables `ν` with radii `c`, and the translations `α′` that extend `α` and fix the new variables), every `qb` with `IsPushBall κ ν qK qb`, `PushVisibleAt` holds at `η′ = C'.gaussExtOf w ρ'` for `qb`, the coordinates `κ ∘ x`, the generator `π₀ = κ(π)` and `a`. The element `π` of the stalk at the centre of `η₁ = C.gaussExtOf w ρ` is meant to generate the boundary there; it is fixed on `K`, so that the exponents in (W1) do not depend on `C′`. The descent reads it through `exists_isPushBall`, the existence of a pushed ball. -/
def DirectionData.pushRadii (D : C.DirectionData w ρ hρ) {σX : Type*}
    (x : σX → C.frame.X.functionField) (mult : σX → Prop)
    (qK : letI := (toFunctionField C.frame.toBase).toAlgebra
      C.frame.X.functionField →ₐ[k] MvPowerSeries σX C.frame.X.functionField)
    (π : C.frame.X.presheaf.stalk (C.gaussExtOf w ρ hρ).centre) (a : ℕ) : D.Radii :=
  fun s c ℓ F => ∀ {S' : Finset Patching.Var} (C' : A.CubeFrame S') (q : C'.frame.X ⟶ C.frame.X)
    (_ : C'.Restricts C q) (κ : C.frame.X.functionField →+* C'.frame.X.functionField)
    (_ : ∀ x, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q x)) C.frame.X.functionField) =
      (algebraMap (C'.frame.X.presheaf.stalk x) C'.frame.X.functionField).comp (q.stalkMap x).hom)
    (ν : Fin s → S') (_ : Function.Injective ν) (_ : ∀ i, (ν i : Patching.Var) ∉ S)
    (_ : ∀ v : S', (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v) (ρ' : Patching.Var → ℝ)
    (hρ' : ∀ v ∈ S', -v.bound ≤ ρ' v ∧ ρ' v < 0) (_ : ∀ v ∈ S, ρ' v = ρ v)
    (_ : ∀ i, ρ' (ν i) = Real.log (c i))
    (α' : (Σ γ, D.Dir γ) → (C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField))
    (_ : ∀ l g, α' l (κ g) = PowerSeries.map κ (D.α l.1 l.2 g))
    (_ : ∀ l i, α' l (C'.coordFn (ν i)) = PowerSeries.C (C'.coordFn (ν i)))
    (qb : letI := (toFunctionField C'.frame.toBase).toAlgebra
      C'.frame.X.functionField →ₐ[k] MvPowerSeries σX C'.frame.X.functionField)
    (_ : IsPushBall κ ν qK qb),
    D.PushVisibleAt ℓ F C' κ ν ρ' hρ' α' (fun i => κ (x i)) mult qb
      (κ (algebraMap _ C.frame.X.functionField π)) a

end LinkFrame.CubeFrame

end Singularity
