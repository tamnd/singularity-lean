/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# Large models

This file states what it means for the model `Ω = κ((t^ℝ))` of Chapter 20 to be large over the ground field `k` (Volume 10, Definition 20.2.3(b)). Two properties are asked of every subfield `F` with `k ⊆ F ⊆ Ω` and `trdeg_k F ≤ ℵ₀`: every isometric embedding of `F` into `Ω` extends to an isometric automorphism of `Ω`, and for every `N ≥ 1` and all radii `c ∈ ℝ_{>0}^N` there is a Gauss tuple of radii `c` over `F`.

## Main definitions

* `Charts.IsIsometricEmbedding`: a ring map from a subfield into `Ω` that keeps the absolute value.
* `Charts.IsLarge k κ`: the model `HahnSeries ℝ κ` is large over `k` (Definition 20.2.3(b)).

## The choices

The book defines largeness for any field `Ω ⊇ k` with a real absolute value trivial on `k`. The Lean definition is stated for the model `HahnSeries ℝ κ` with the absolute value `Charts.absVal` of `Singularity.Statements.StableChart`, the only field to which the book applies it. A subfield `F` is an intermediate field `k ⊆ F ⊆ Ω`. An isometric embedding of `F` is a ring map, not a `k`-algebra map, since the book allows embeddings that move `k`. Gauss tuples are `Charts.IsGaussTuple`, which also serves Statement C.

Proposition 20.2.4 of the book says that the model is large when `κ` is algebraically closed of transcendence degree over `k` larger than `ℵ₀` and than the cardinality of `k`. It is `Charts.isLarge_model` in `Singularity/Charts/ModelLarge.lean`, from Kaplansky's uniqueness theorem, which is proved (`Monomialization.kaplanskyUniqueness`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The ring map `σ : F → Ω` from a subfield `F` is an isometric embedding: `|σ(f)| = |f|` for all `f ∈ F`. It need not fix `k`. -/
def IsIsometricEmbedding {F : IntermediateField k (HahnSeries ℝ κ)}
    (σ : F →+* HahnSeries ℝ κ) : Prop :=
  ∀ f : F, absVal (σ f) = absVal (f : HahnSeries ℝ κ)

variable (k κ) in
/-- The model `Ω = HahnSeries ℝ κ` is large over `k` (Definition 20.2.3(b)): for every subfield `F` with `trdeg_k F ≤ ℵ₀`, (i) every isometric embedding `F → Ω`, whether or not it fixes `k`, extends to an isometric automorphism of `Ω`, and (ii) for every `N ≥ 1` and every `c ∈ ℝ_{>0}^N` there is a Gauss tuple of radii `c` over `F` in `Ω^N`. -/
def IsLarge : Prop :=
  ∀ F : IntermediateField k (HahnSeries ℝ κ), Algebra.trdeg k F ≤ Cardinal.aleph0 →
    (∀ σ : F →+* HahnSeries ℝ κ, IsIsometricEmbedding σ →
      ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g ∧ ∀ f : F, g f = σ f) ∧
    ∀ N : ℕ, 0 < N → ∀ c : Fin N → ℝ≥0, (∀ i, 0 < c i) →
      ∃ a : Fin N → HahnSeries ℝ κ, IsGaussTuple F a c

end Charts

end Singularity
