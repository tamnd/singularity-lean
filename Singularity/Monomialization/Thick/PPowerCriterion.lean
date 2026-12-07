/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Thick.Basic

/-!
# The p-th power criterion

Theorem 16.4.6 of Volume 10 of the handbook, the `p`-th power criterion in the thick case: let `l` be a function field over the perfect field `k` whose valuation is thick, `x_1, ..., x_r` a `p`-basis of `l` with thickness constant `C_0`, and `d_i = x_i ∂_i`, where `∂_1, ..., ∂_r` are the derivations dual to the `p`-basis. Then for every `a ∈ l`,

`dist(a, l^p) ≤ C_0⁻¹ max_i |d_i(a)|` and `max_i |d_i(a)| ≤ C_0⁻¹ dist(a, l^p)`,

where `dist(a, l^p) = inf_{b ∈ l} |a - b^p|`.

## Main definitions

* `pPowerDistance l p a`: the distance `dist(a, l^p)` from `a` to the `p`-th powers of `l`.
* `PPowerCriterionIn k κ p`: Theorem 16.4.6 in the big field `Ω = κ((t^ℝ))`.
* `PPowerCriterion k p`: Theorem 16.4.6 over `k`, in every big field `Ω = κ((t^ℝ))` of Proposition 14.1.1.

## Choices

The `p`-basis is a finite set `B ⊆ l`, as in `IsThickValuation`, and the derivations dual to it are a family `D b = ∂_b ∈ Der_k(l)`, `b ∈ B`, with `∂_b(b') = 1` if `b = b'` and `0` otherwise. They are unique, so the statement asks the inequalities for every such family. The maximum over `b ∈ B` is a supremum in `ℝ≥0`. As for `StatementO`, `p` is a parameter, and a theorem that uses `PPowerCriterion k p` assumes `CharP k p` and that `k` is perfect separately.

## What is not proved

The book proves Theorem 16.4.6. Its proof is not formalized yet: this file states it and proves nothing.
-/

universe u

namespace Singularity.Monomialization

open Charts Singularity.Algebra
open scoped NNReal

variable (k : Type u) [Field k]

variable {k} in
/-- The distance `dist(a, l^p) = inf_{b ∈ l} |a - b^p|` from `a ∈ l` to the `p`-th powers of `l`, in Theorem 16.4.6. -/
noncomputable def pPowerDistance {κ : Type u} [Field κ] [Algebra k κ]
    (l : IntermediateField k (HahnSeries ℝ κ)) (p : ℕ) (a : l) : ℝ≥0 :=
  ⨅ b : l, absVal ((a - b ^ p : l) : HahnSeries ℝ κ)

open scoped Classical in
/-- Theorem 16.4.6, the `p`-th power criterion in the thick case, in the big field `Ω = κ((t^ℝ))`: let `l` be a function field in `Ω` and `B` a `p`-basis of `l` with thickness constant `C_0`, and let `∂_b`, `b ∈ B`, be the derivations dual to `B`. Then for every `a ∈ l`, `dist(a, l^p) ≤ C_0⁻¹ max_b |b ∂_b(a)|` and `max_b |b ∂_b(a)| ≤ C_0⁻¹ dist(a, l^p)`. -/
def PPowerCriterionIn (κ : Type u) [Field κ] [Algebra k κ] (p : ℕ) : Prop :=
  ∀ l : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn l →
    ∀ (B : Finset l) (C₀ : ℝ≥0), IsPBasis k p B → IsThicknessConstant l p B C₀ →
      ∀ D : B → Derivation k l l, (∀ b b' : B, D b b' = if b = b' then 1 else 0) →
        ∀ a : l,
          pPowerDistance l p a ≤
              C₀⁻¹ * Finset.univ.sup (fun b : B => absVal ((b * D b a : l) : HahnSeries ℝ κ)) ∧
            Finset.univ.sup (fun b : B => absVal ((b * D b a : l) : HahnSeries ℝ κ)) ≤
              C₀⁻¹ * pPowerDistance l p a

/-- Theorem 16.4.6, the `p`-th power criterion in the thick case over the field `k`: `PPowerCriterionIn k κ p` for every algebraically closed `κ ⊇ k` of infinite transcendence degree over `k`, the fields of Proposition 14.1.1. -/
def PPowerCriterion (p : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ → PPowerCriterionIn k κ p

end Singularity.Monomialization
