/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Defs
import Singularity.Charts.Proof.HenselFun

/-!
# Henselian point actions

A Henselian point action with `e` parameters sends a point `P` of `K` and a tuple `s` of `Ω`
to a new point of `K`. On points over `k` and tuples of the closed unit polydisc, each value
`(ℓ.act P s) f` is `P f` times a Henselian function of `(P, s)` whose residue is a unit of the
closed unit ball of `K`. The clause predicates record that an action keeps the graded data,
that two actions are inverse, that an action commutes with the isometric automorphisms of `Ω`,
and that an action is `θ`-Lipschitz in the point and the parameter.

## Main definitions

* `Letter.unitBall`: the closed unit ball of `K`, a subring.
* `Letter.HenselianPointAction`.
* `Letter.PreservesSameGraded`, `Letter.IsInverseAction`.
* `Letter.IsAutEquivariant`, `Letter.IsLipschitzWith`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable (K : IntermediateField k (HahnSeries ℝ κ))

/-- The closed unit ball `{f ∈ K | |f| ≤ 1}` of `K`, a subring of `K`. -/
def unitBall : Subring K :=
  (absVal.comap (algebraMap K (HahnSeries ℝ κ))).integer

/-- A Henselian point action on `K` with `e` parameters: a map `act` from points and tuples to
points such that, for each nonzero `f : K`, there are a unit `c` of `unitBall K` and a
Henselian function `g` with residue `c` for the small constants of `(unitBall K)[X₁, …, X_e]`
with `(act P s) f = P f · g (P, s)` at every point `P` over `k` and every `s` with
`|s_i| ≤ 1`. -/
structure HenselianPointAction (e : ℕ) where
  /-- The action on points. -/
  act : (K →ₐ[k] Ω) → (Fin e → Ω) → (K →ₐ[k] Ω)
  hens : ∀ f : K, f ≠ 0 → ∃ c : unitBall K, absVal (((c : K) : Ω)) = 1 ∧
    ∃ g : (MvPolynomial (Fin e) (unitBall K) →+* Ω) → Ω,
      HenselFun.IsHenselFun (HenselFun.ballCIdeal (unitBall K) e) g (C c) ∧
      ∀ (P : K →ₐ[k] Ω) (s : Fin e → Ω), IsPt P → (∀ i, absVal (s i) ≤ 1) →
        act P s f = P f * g (HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s)

variable {K} {e : ℕ}

/-- The action keeps the graded data: `ℓ.act P s` has the leading terms of `P` at every point
over `k` and every tuple of the closed unit polydisc. -/
def PreservesSameGraded (ℓ : HenselianPointAction K e) : Prop :=
  ∀ (P : K →ₐ[k] Ω) (s : Fin e → Ω), IsPt P → (∀ i, absVal (s i) ≤ 1) →
    SameGraded P (ℓ.act P s)

/-- `ℓi` undoes `ℓ` and `ℓ` undoes `ℓi` with the same parameter, at every point over `k` and
every tuple of the closed unit polydisc. -/
def IsInverseAction (ℓ ℓi : HenselianPointAction K e) : Prop :=
  ∀ (P : K →ₐ[k] Ω) (s : Fin e → Ω), IsPt P → (∀ i, absVal (s i) ≤ 1) →
    ℓi.act (ℓ.act P s) s = P ∧ ℓ.act (ℓi.act P s) s = P

/-- The action commutes with the `k`-automorphisms of `Ω` that keep the absolute value:
`ℓ.act (g ∘ P) (g ∘ s) = g ∘ ℓ.act P s`. -/
def IsAutEquivariant (ℓ : HenselianPointAction K e) : Prop :=
  ∀ g ∈ isometricAut k κ, ∀ (P : K →ₐ[k] Ω) (s : Fin e → Ω), IsPt P → (∀ i, absVal (s i) ≤ 1) →
    ℓ.act ((g : Ω →ₐ[k] Ω).comp P) (fun i => g (s i)) = (g : Ω →ₐ[k] Ω).comp (ℓ.act P s)

/-- The action is `θ`-Lipschitz: if `Q` is `θ`-close to the point `P` relative to `|P f|` and
`s'` is `θ`-close to `s`, both in the closed unit polydisc, then `ℓ.act Q s'` is `θ`-close to
`ℓ.act P s` relative to `|P f|`. -/
def IsLipschitzWith (ℓ : HenselianPointAction K e) (θ : ℝ) : Prop :=
  ∀ (P Q : K →ₐ[k] Ω) (s s' : Fin e → Ω), IsPt P → (∀ i, absVal (s i) ≤ 1) →
    (∀ i, absVal (s' i) ≤ 1) → (∀ f : K, (absVal (Q f - P f) : ℝ) ≤ θ * absVal (P f : Ω)) →
    (∀ i, (absVal (s' i - s i) : ℝ) ≤ θ) →
    ∀ f : K, (absVal ((ℓ.act Q s') f - (ℓ.act P s) f) : ℝ) ≤ θ * absVal (P f : Ω)

end

end Singularity.Charts.Letter
