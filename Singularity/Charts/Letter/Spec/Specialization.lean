/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.Interface

/-!
# The specialization at a semi-invariant

Part G4a of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). This file states the export of the block: at a semi-invariant `ω` fixed by `T i₀`,
the shape word extends equivariantly through some `(u, h)` whose word at every tuple of
`k[ω]`-constants of norm at most `1` where `u` does not vanish is realised by a pair of inverse
Henselian letters.

## Main definitions

* `Singularity.Charts.Letter.SpecWordAtSemiInvariant`: the statement.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal Singularity.Charts.Bridge

universe u x

namespace Singularity.Charts.Letter

/-- The specialization at a semi-invariant `ω`. Take an attached system `S` of Henselian-generated
Gauss families `T` over subfields of `Ω`, an additive family `R` with Henselian letters `ρ, ρi`
realising the moves of `T i₀`, a good balanced shape `sh`, and `ω ∈ K` semi-invariant for every
`T i` and fixed by `T i₀`. Then there is an equivariant extension `(u, h)` of `sh` whose word at
every tuple of `k[ω]`-constants of norm at most `1` where `u` does not vanish is realised by a pair
of inverse Henselian letters `ℓ, ℓi` that preserve same-graded points and fix every `f` that is
semi-invariant for all `T i` and fixed by `T i₀`. -/
def SpecWordAtSemiInvariant : Prop := StandingHypotheses₁.{u} fun k κ _ =>
  ∀ (K : IntermediateField k (HahnSeries ℝ κ)) [Algebra.EssFiniteType k K],
    (∃ r : K, r ≠ 0 ∧ absVal (r : HahnSeries ℝ κ) < 1) →
  ∀ (I : Type x) (N n : ℕ) (E : I → IntermediateField k (HahnSeries ℝ κ))
    (T : ∀ i, GaussFamily (E i) K N)
    (S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n),
    IsAttachedSystem T S → (∀ i, (T i).IsHenselianGenerated) →
  ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀) (ρ ρi : HenselianPointAction K 1),
    PreservesSameGraded ρ → PreservesSameGraded ρi → (T i₀).RealisedBy j₀ ρ ρi →
  ∀ (M : ℕ) (sh : Words.Shape I M), Words.IsBalanced sh → Words.IsGoodShape S R sh →
  ∀ ω : K, IsSemiInvariant T ω → (T i₀).Φ ((T i₀).ι ω) = (T i₀).ι ω →
    ∃ u h, ExtendsEquivariantly S R sh u h ∧ WordAtAdjoinConstantsPointwise T i₀ S M u h ω

end Singularity.Charts.Letter
