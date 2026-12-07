/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.SeparablyPlaced

/-!
# The class (FU)

Definition 23.2.1 of Volume 10 of the handbook, which is Definition 1.6.2. A field `K` of characteristic `p` is in class (FU) if every finite subset of `K` lies in an F-finite subfield `K₀` of `K` such that `K / K₀` is separable. Theorem 23.2.2 resolves singularities over every field of this class from resolution over F-finite fields.

## Main definitions

* `IsFU p K`: the field `K` is in class (FU).
-/

namespace Singularity

/-- The field `K` is in **class (FU)** (Definition 23.2.1): every finite subset `S ⊆ K` lies in an F-finite subfield `K₀ ⊆ K` that is separably placed in `K`. -/
def IsFU (p : ℕ) (K : Type*) [Field K] [ExpChar K p] : Prop :=
  ∀ S : Finset K, ∃ K₀ : Subfield K, (S : Set K) ⊆ K₀ ∧ IsFFiniteField K₀ p ∧ IsSeparablyPlaced p K₀

end Singularity
