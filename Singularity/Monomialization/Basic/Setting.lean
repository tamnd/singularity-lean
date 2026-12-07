/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# The big field and function fields in it

The setting of Part IV of Volume 10 of the handbook: Definition 13.1.1 and Proposition 14.1.1. All fields of Part IV live in one big field `Ω = κ((t^ℝ))`, the Hahn field over an algebraically closed field `κ ⊇ k` of infinite transcendence degree over `k`, with the absolute value `|a| = e^(-ord a)`. A function field in `Ω` is a subfield `K ⊆ Ω`, finitely generated over `k`, on which `|·|` is nontrivial. Its invariants are the rational rank `rr(K)`, the residue transcendence degree `s(K)` and the corank `cork(K) = trdeg_k K - rr(K) - s(K)`.

The field `Ω` is `HahnSeries ℝ κ` of Mathlib with the absolute value `Singularity.Charts.absVal`, and a subfield is an `IntermediateField k (HahnSeries ℝ κ)`, as in `Singularity/Statements/StableChart.lean`, whose Definitions 20.1.1 to 20.1.5 are Definitions 13.1.3 to 13.1.7 of the book. The rational rank and the residue transcendence degree of Definition 13.1.1 are `Singularity.Charts.ratRank` and `Singularity.Charts.residueTrdeg` of that file. This file adds the rest.

## Main definitions

* `IsBigFieldConstants k κ`: the hypotheses of Proposition 14.1.1 on `κ`, algebraically closed and of infinite transcendence degree over `k`.
* `HasIsometricEmbeddings k κ`: Proposition 14.1.1(b), every valued function field over `k` with an absolute value trivial on `k` has an isometric `k`-embedding in `Ω`.
* `IsFunctionFieldIn L`: Definition 13.1.1, `L` is a function field in `Ω`.
* `corank L`: Definition 13.1.1, the corank `cork(L) = trdeg_k L - rr(L) - s(L)`.

## Choices

The corank is a natural number, the difference computed with truncated subtraction of the three cardinals read as natural numbers. For a function field in `Ω` the three numbers are finite and `rr(L) + s(L) ≤ trdeg_k L` by Abhyankar's inequality (Section 4.3), so this is the corank of the book. In particular `0 < corank L` says `rr(L) + s(L) < trdeg_k L`.

Proposition 14.1.1(a), that `Ω` is algebraically closed and complete, is `IsAlgClosed (HahnSeries ℝ κ)` and the completeness of `|·|`; Part IV uses only (a) and (b).

## What is not proved

This file makes definitions only. Proposition 14.1.1 is not proved here: its proof needs the Hahn fields of Chapter 5 and Kaplansky's theorem, and a result that uses it takes `HasIsometricEmbeddings k κ` as a named hypothesis.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]

/-- The hypotheses of Proposition 14.1.1 on the field of constants `κ` of the big field `Ω = κ((t^ℝ))`: `κ ⊇ k` is algebraically closed and has infinite transcendence degree over `k`. -/
def IsBigFieldConstants : Prop :=
  IsAlgClosed κ ∧ Cardinal.aleph0 ≤ Algebra.trdeg k κ

/-- Proposition 14.1.1(b) for the big field `Ω = κ((t^ℝ))` with `|a| = e^(-ord a)`: for every field `K` finitely generated over `k` and every real absolute value `v` on `K` trivial on `k`, there is a `k`-embedding `σ : K → Ω` with `|σ a| = v a` for all `a ∈ K`. -/
def HasIsometricEmbeddings : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K →
    ∀ v : Valuation K ℝ≥0, (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) →
      ∃ σ : K →ₐ[k] HahnSeries ℝ κ, ∀ a : K, absVal (σ a) = v a

variable {k κ}

/-- Definition 13.1.1, a function field in `Ω`: a subfield `L ⊆ Ω`, finitely generated over `k`, on which the absolute value is nontrivial. -/
def IsFunctionFieldIn (L : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  L.FG ∧ ∃ f ∈ L, absVal f ≠ 0 ∧ absVal f ≠ 1

/-- Definition 13.1.1, the corank `cork(L) = trdeg_k L - rr(L) - s(L)` of a subfield `L` of `Ω`. For a function field in `Ω` it is a natural number by Abhyankar's inequality; the definition subtracts with truncation. -/
noncomputable def corank (L : IntermediateField k (HahnSeries ℝ κ)) : ℕ :=
  (Algebra.trdeg k L).toNat - (ratRank L).toNat - (residueTrdeg L).toNat

end Singularity.Monomialization
