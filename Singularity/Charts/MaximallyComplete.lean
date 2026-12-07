/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Pseudo Cauchy families and maximally complete fields

This file states Definitions 4.6.1 and 4.6.3 of Volume 10 in the form that the Hahn fields of Chapter 5 use. Let `V` be a valuation subring of a field `K`, with its multiplicative valuation `v`. A family `(c ρ)` indexed by a totally ordered set `Λ` is pseudo Cauchy if `v(c τ - c σ) < v(c σ - c ρ)` for `ρ < σ < τ`, and `t` is a limit of it if `v(t - c ρ) = v(c σ - c ρ)` for `ρ < σ`. The book indexes by a limit ordinal, and every totally ordered set without a largest element has a well ordered cofinal subset without a largest element, so the two forms have the same limits.

A valued field is maximal, or maximally complete, if it has no proper immediate extension (Definition 4.6.3). By Corollary 4.6.5(a) this holds exactly when every pseudo Cauchy family has a limit in `K`. The Lean definition `Singularity.IsMaximallyComplete` is this criterion. The corollary itself is not proved here.

## Main definitions

* `Singularity.IsPseudoCauchyFamily V c`: Definition 4.6.1, the family `c` is pseudo Cauchy (Volume 9, Definition 3.58.1, part 1).
* `Singularity.IsPseudoLimitFamily V c t`: Definition 4.6.1, `t` is a limit of `c`.
* `Singularity.IsMaximallyComplete V`: every pseudo Cauchy family indexed by a totally ordered set without a largest element has a limit in `K`, the criterion of Corollary 4.6.5(a) for Definition 4.6.3.
-/

namespace Singularity

section Definitions

variable {K : Type*} [Field K] {Λ : Type*} [LinearOrder Λ]

/-- **A pseudo Cauchy sequence indexed by `Λ`** (Volume 10, Definition 4.6.1; Volume 9, Definition 3.58.1, part 1, and Definition 10.3.3, part 1). For `ρ < σ < τ` in `Λ`, the value `v(c τ - c σ)` is less than `v(c σ - c ρ)`. In additive notation this is `ν(c_σ - c_ρ) < ν(c_τ - c_σ)`. -/
def IsPseudoCauchyFamily (V : ValuationSubring K) (c : Λ → K) : Prop :=
  ∀ ρ σ τ : Λ, ρ < σ → σ < τ → V.valuation (c τ - c σ) < V.valuation (c σ - c ρ)

/-- **A limit of a pseudo Cauchy sequence indexed by `Λ`** (Volume 10, Definition 4.6.1; Volume 9, Definition 10.3.3, part 2). The element `t` is a limit of `c`: `v(t - c ρ) = v(c σ - c ρ)` for `ρ < σ`. -/
def IsPseudoLimitFamily (V : ValuationSubring K) (c : Λ → K) (t : K) : Prop :=
  ∀ ρ σ : Λ, ρ < σ → V.valuation (t - c ρ) = V.valuation (c σ - c ρ)

end Definitions

universe u v

/-- **A maximally complete valued field** (Volume 10, Definition 4.6.3, in the form of Corollary 4.6.5(a)). Every pseudo Cauchy family in `K`, indexed by a totally ordered set `Λ` without a largest element, has a limit in `K`. -/
def IsMaximallyComplete {K : Type u} [Field K] (V : ValuationSubring K) : Prop :=
  ∀ (Λ : Type v) [LinearOrder Λ] [NoMaxOrder Λ] (c : Λ → K), IsPseudoCauchyFamily V c →
    ∃ t : K, IsPseudoLimitFamily V c t

end Singularity
