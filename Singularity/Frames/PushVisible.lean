/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ValuedFieldPush
import Singularity.Frames.PushDirection

/-!
# Visibility at the pushed point

Statement P (issue #1432), items PC.7f and PC.7g, the hand-off between the radii at the pushed point (step G13) and the descent of the charts along the push (steps G14 to G19). The assembly `DirectionData.isDirectionConclusion_of_push` takes this hand-off as a parameter `V`; this file gives its shape at one Gauss extension.

## Main definitions

* `Singularity.LinkFrame.CubeFrame.DirectionData.PushVisibleAt`: what the descent reads from the radii step at the Gauss extension `η′` of `w` with radii `ρ′` on a cube frame `C′`, for a ball `qb` with coordinates `x`, a boundary generator `π₀` and an exponent `a`. It has five groups of clauses.
  - (W1) the rescaling monomial `u`, a ball denominator `h₀` of `qb` at the centre, the bound of `a` against `h₀`, and `h = π₀^a`.
  - (W2) the norm of the rescaled ball at `η′` is the value `v₁` of the pushed point.
  - (W3) a monomial chart of `v₁` with monomial denominators over the centre, kept by the rescaled ball and by the flows of the chain off the new variables, each scaled by `π₀` to its level.
  - (W4) (3b) for every direction and (3c) on the visible set `F`, the shapes `Singularity.Charts.ValuedField.IsPushCarried` and `IsPushVisible`.
  - (W5) `u / h` and `t_{ν(ℓ(l))} / h³` lie in the maximal ideal of the chart for `l ∈ F`.

## The choices

The ball `qb`, its coordinates `x` and the set `mult` of its multiplicative coordinates are parameters. They are fixed by the frame, not by the solution of the radii step, and a later step builds them and quantifies over the chart binders of the direction conclusion. The clauses of `h` that fail at the plain stalk (`h / x_i ∈ R0` for a cube coordinate `x_i`, and `h` as a ball denominator) are not here; they hold at the centre of the blowup along the ball ideal and are stated with that step.

## An example

With no new variables (`s = 0`), no directions and the empty ball (`σX` empty, so `qb` is the constant embedding), take `u = h₀ = 1` and `a = Σ_{v ∈ S} ⌈N_v⌉ + 2`. Then (W1) holds with `n₀ = c₀ = 0` (`h = π₀^a` divides a power of `p = κ(ϖ)` since `ϖ` is in the radical of the cube boundary, which lies in `(π₀)`), (W2) holds with `O = K′` and `wη = v₁`, (W4) and (W5) range over the empty set, and the rest says that `v₁` is `η′` on `R0` and that `Cc` is a monomial chart of `v₁` over `R0` in which `κ(ϖ)` is a monomial dividing `∏ z_i` and whose ring the flows of the chain keep after scaling by `π₀` to their level. The scaling is needed: for `S = {v}`, `ρ_v = -1` and `π₀ = x` over the line `k[x]`, the unscaled translation `t ↦ t + X` keeps no monomial chart of `v₁`, while `x^m θ_m` keeps the chart `k[x, t/x]`. No clause involves the characteristic, so characteristic `2` is allowed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

open scoped NNReal

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

open Charts.ValuedField Hartogs

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}
  {C : A.CubeFrame S} {w : A.Link} {ρ : Patching.Var → ℝ}
  {hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0}

/-- The hand-off from the radii at the pushed point to the descent, at the Gauss extension `η′ = C'.gaussExtOf w ρ'` of `w` on the cube frame `C'`, with centre ring `R0`, boundary section `p = κ(ϖ) ∏ t_{ν i}` and rescaled translations `β l = α'_l(t_{ν(ℓ(l))} X)`, for the ball `qb` with coordinates `x` and multiplicative coordinates `mult`, the generator `π₀` of the boundary at the centre and the exponent `a`, with `h = π₀^a`.
* (W1) `u` is `1` if there are no new coordinates and one of them otherwise; `h₀ ∈ R0` is a nonzero boundary section of `p` that divides a power of `κ(ϖ)`, with `h₀ / x_i ∈ R0` for the multiplicative coordinates and `h₀^|d| coeff_d (qb f) ∈ R0` for `f ∈ R0`; some `c₀` has `(π₀ ∏_{v ∈ S} t_v)^c₀ ∈ h₀ R0` and `c₀ (1 + Σ_{v ∈ S} ⌈N_v⌉) + Σ_{v ∈ S} ⌈N_v⌉ + 2 ≤ a`, so `a` is large against `h₀`; and `h ∈ R0` is a nonzero boundary section of `p`.
* (W2) `wη` reads the seminorm of `η′` on the image of the stalk, is multiplicative and ultrametric on a subring `O ⊇ R0` that holds the coefficients of `qb(u X)` on `R0`, and is positive at `h₀`; and `v₁ f = sup_d wη(coeff_d (qb f)(u X))` for `f ∈ R0`.
* (W3) `Cc` is a monomial chart of `v₁` with monomial denominators over `R0`, `p` is a monomial of `Cc` with `p / ∏ z_i` in its ring, and the rescaled ball and the flows of the chain of `C'` off the new variables, scaled by `π₀` to their level (`scaledFlowsOff`), keep its ring.
* (W4) every `β l` satisfies (3b) at `Cc`, and every `β l`, `l ∈ F`, satisfies (3c).
* (W5) for `l ∈ F`, `u / h` and `t_{ν(ℓ(l))} / h³` lie in the ring of `Cc` with absolute value `< 1`. -/
def DirectionData.PushVisibleAt (D : C.DirectionData w ρ hρ) {s : ℕ}
    (ℓ : (Σ γ, D.Dir γ) → Fin s) (F : Set (Σ γ, D.Dir γ)) {S' : Finset Patching.Var}
    (C' : A.CubeFrame S') (κ : C.frame.X.functionField →+* C'.frame.X.functionField)
    (ν : Fin s → S') (ρ' : Patching.Var → ℝ) (hρ' : ∀ v ∈ S', -v.bound ≤ ρ' v ∧ ρ' v < 0)
    (α' : (Σ γ, D.Dir γ) → (C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField))
    {σX : Type*} (x : σX → C'.frame.X.functionField) (mult : σX → Prop)
    (qb : letI := (toFunctionField C'.frame.toBase).toAlgebra
      C'.frame.X.functionField →ₐ[k] MvPowerSeries σX C'.frame.X.functionField)
    (π₀ : C'.frame.X.functionField) (a : ℕ) : Prop :=
  letI := (toFunctionField C'.frame.toBase).toAlgebra
  let η' := C'.gaussExtOf w ρ' hρ'
  let R0 := (stalkRing η'.centre).toSubring
  let κϖ := κ (algebraMap _ _ D.ϖ)
  let p := κϖ * ∏ i, C'.coordFn (ν i)
  let β := fun l => (PowerSeries.rescale (C'.coordFn (ν (ℓ l)))).comp (α' l)
  let h := π₀ ^ a
  let T := Finset.univ.filter (fun v : S' => (v : Patching.Var) ∈ S)
  let N := ∑ v ∈ T, ⌈(v : Patching.Var).bound⌉₊
  ∃ (u h₀ : C'.frame.X.functionField) (n₀ : ℕ) (wη : C'.frame.X.functionField → ℝ≥0)
    (v₁ : AbsValue k C'.frame.X.functionField) (Cc : Chart k C'.frame.X.functionField),
    -- (W1)
    ((s = 0 ∧ u = 1) ∨ ∃ i₀, u = C'.coordFn (ν i₀)) ∧
    h₀ ≠ 0 ∧ IsBoundarySection R0 p h₀ ∧ (∀ i, mult i → h₀ / x i ∈ R0) ∧
    (∀ f ∈ R0, ∀ d, h₀ ^ d.degree * MvPowerSeries.coeff d (qb f) ∈ R0) ∧
    (∃ g ∈ R0, κϖ ^ n₀ = h₀ * g) ∧
    (∃ c₀ : ℕ, (∃ g ∈ R0, (π₀ * ∏ v ∈ T, C'.coordFn v) ^ c₀ = h₀ * g) ∧ c₀ * (1 + N) + N + 2 ≤ a) ∧
    h ≠ 0 ∧ IsBoundarySection R0 p h ∧
    -- (W2)
    (∀ b : C'.frame.X.presheaf.stalk η'.centre, wη (algebraMap _ _ b) = Real.toNNReal (η'.seminorm b)) ∧
    (∃ O : Subring C'.frame.X.functionField, R0 ≤ O ∧
      (∀ f ∈ R0, ∀ d, MvPowerSeries.coeff d (rescaleFlow u qb f) ∈ O) ∧
      (∀ f ∈ O, ∀ g ∈ O, wη (f * g) = wη f * wη g) ∧
      (∀ f ∈ O, ∀ g ∈ O, wη (f + g) ≤ max (wη f) (wη g))) ∧
    0 < wη h₀ ∧
    (∀ f ∈ R0, v₁.val f = ⨆ d, wη (MvPowerSeries.coeff d (rescaleFlow u qb f))) ∧
    -- (W3)
    IsMonomialChart v₁ Cc ∧ HasMonomialDenominators v₁ Cc (R0 : Set _) ∧
    IsMonomial v₁ Cc p ∧ p / ∏ i, Cc.z i ∈ chartRing v₁ Cc ∧
    (∀ f ∈ chartRing v₁ Cc, ∀ d, MvPowerSeries.coeff d (rescaleFlow u qb f) ∈ chartRing v₁ Cc) ∧
    (∀ θ ∈ C'.scaledFlowsOff (Set.range fun i => (ν i : Patching.Var)) π₀,
      ∀ f ∈ chartRing v₁ Cc, ∀ e, PowerSeries.coeff e (θ f) ∈ chartRing v₁ Cc) ∧
    -- (W4)
    (∀ l, IsPushCarried v₁ Cc (β l)) ∧ (∀ l ∈ F, IsPushVisible v₁ Cc (β l)) ∧
    -- (W5)
    ∀ l ∈ F, u / h ∈ chartRing v₁ Cc ∧ v₁.val (u / h) < 1 ∧
      C'.coordFn (ν (ℓ l)) / h ^ 3 ∈ chartRing v₁ Cc ∧
      v₁.val (C'.coordFn (ν (ℓ l)) / h ^ 3) < 1

end LinkFrame.CubeFrame

end Singularity
