/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.ActionData
import Singularity.Charts.Letter.PushClauses
import Singularity.Monomialization.Basic.Setting
import Singularity.Statements.StableChart

/-!
# The equivariant flow letter statement

Block B3.5b of round R1 of Statement C (issue #1435) produces, from isometric families over a
function field, a Henselian point action with `e ≥ 1` parameters and its inverse that satisfy the
pushed-action clauses. This file states that output as a proposition, so that the tower can be
built against it.

## Main definitions

* `Letter.ExistsEquivariantFlowLetter`: under the standing hypotheses with the cardinality bound,
  for a function field `K`, a Gauss tuple `a` of radius `1` over `K`, group-law isometric families
  `FF t` with additive action data at `(t₀, j₀)`, and an element `ω` of norm `1`, transcendental
  over `k`, multiplied by a parameter by every `FF t` and fixed by `FF t₀`, there is an
  equivariant flow letter for the families.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

/-- The equivariant flow letter. Let `K` be a function field in `Ω`, `a` a Gauss tuple of radius
`1` over `K`, and `FF t` group-law isometric families over `(K, a)` with additive action data at
`(t₀, j₀)`. Let `ω ∈ K` be transcendental of norm `1` over `k`, multiplied by a parameter by every
`FF t` and fixed by `FF t₀`. Then there are `e ≥ 1` and a Henselian point action `Θ` with `e`
parameters and its inverse `Θi` such that:
1. both keep the graded data and `Θi` is inverse to `Θ`;
2. both commute with the isometric `k`-automorphisms of `Ω`;
3. both are near-Lipschitz;
4. `Θ` is additive up to nearness;
5. at every point `P` over `k`, some parameter of the closed unit polydisc moves `P` to a point
   not near it;
6. `Θ` commutes up to nearness with the moves of every graded trivial `FF t`;
7. both fix every `f ∈ K` that every `FF t` multiplies by a parameter and `FF t₀` fixes;
8. for some `D` and each `t` there is a coefficient family `c` of `p`-degree at most `D`, with
   coefficients in `K(a)` of absolute value at most `1` and normalized at the top degree, on whose
   small zero locus `Θ` conjugates the moves of `FF t`. -/
def ExistsEquivariantFlowLetter : Prop := Bridge.StandingHypotheses₁.{u} fun k κ p =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K →
  ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ (n : ℕ) (FF : Fin n → Bridge.IsometricFamily K a), (∀ t, (FF t).IsGroupLaw) →
  ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : AdditiveActionData (FF t₀) j₀) (ω : K),
    (∀ g : Polynomial k, g ≠ 0 → absVal ((Polynomial.aeval ω g : K) : HahnSeries ℝ κ) = 1) →
    (∀ t, (FF t).MulByParameterField ω) → (FF t₀).g ω = ω →
  ∃ (e : ℕ) (Θ Θi : HenselianPointAction K e), 1 ≤ e ∧
    PreservesSameGraded Θ ∧ PreservesSameGraded Θi ∧ IsInverseAction Θ Θi ∧
    IsAutEquivariant Θ ∧ IsAutEquivariant Θi ∧
    IsNearLipschitz Θ ∧ IsNearLipschitz Θi ∧
    IsNearAdditive Θ ∧
    (∀ P : K →ₐ[k] HahnSeries ℝ κ, IsPt P → ∃ s : Fin e → HahnSeries ℝ κ,
      (∀ i, absVal (s i) ≤ 1) ∧ ¬ Charts.IsNear K (P : K →+* HahnSeries ℝ κ) (Θ.act P s)) ∧
    (∀ t, (FF t).IsGradedTrivial → CommutesWithMovesUpToNear (FF t) Θ) ∧
    (∀ f : K, (∀ t, (FF t).MulByParameterField f) → (FF t₀).g f = f →
      ∀ P s, IsPt P → (∀ i, absVal (s i) ≤ 1) → Θ.act P s f = P f ∧ Θi.act P s f = P f) ∧
    ∃ D : ℕ, ∀ t, ∃ c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ,
      IsLetterCharacterBound K a D c ∧ ConjugatesMovesOnZeroLocus p (FF t) Θ c

end Singularity.Charts.Letter
