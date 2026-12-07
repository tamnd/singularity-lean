/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Flow

/-!
# Thick valuations

This file states the relative form of thickness, Definition 17.1.1 of Volume 10. Let `K` be a field over `k` with a rank one valuation `v`, written multiplicatively. A derivation `D` of `K` over `k` is bounded if `|D g| ≤ C |g|` for a constant `C` and all `g ∈ K`, and `v` is thick over `k` if every derivation of `K` over `k` is bounded.

The absolute form, Definitions 8.3.2, 17.6.1 and 18.4.3, asks the same for every additive derivation of `K`. It is `Singularity.IsAbsolutelyThick` of `Singularity/Statements/Flow.lean`, and it implies the relative form (`Singularity.IsAbsolutelyThick.isThick`). Over a perfect field `k` the two forms agree, because every additive derivation of `K` kills `k`.

## Main definitions

* `Singularity.IsThick k v`: Definition 17.1.1, every derivation of `K` over `k` is bounded for `v`.

## Main results

* `Singularity.IsAbsolutelyThick.isThick`: an absolutely thick valuation is thick over every `k`.
-/

open NNReal

namespace Singularity

variable {K : Type*} [Field K]

/-- Definition 17.1.1, the rank one valuation `v` of `K` is thick over `k`, or has bounded derivations: every derivation `D` of `K` over `k` is bounded, `|D g| ≤ C |g|` for a constant `C` and all `g ∈ K`. -/
def IsThick (k : Type*) [CommRing k] [Algebra k K] (v : Valuation K ℝ≥0) : Prop :=
  ∀ D : Derivation k K K, ∃ C : ℝ≥0, ∀ g : K, v (D g) ≤ C * v g

/-- An absolutely thick valuation is thick over every `k`: a derivation over `k` is an additive derivation. -/
theorem IsAbsolutelyThick.isThick (k : Type*) [CommRing k] [Algebra k K] {v : Valuation K ℝ≥0}
    (h : IsAbsolutelyThick v) : IsThick k v := fun D =>
  h (D.restrictScalars ℤ)

end Singularity
