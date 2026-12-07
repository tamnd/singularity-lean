/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.Hull

/-!
# Own-hull fields

Definition 23.3.1 of Volume 10 of the handbook. A field `K` of characteristic `p` is an own-hull field if `K = C_K(S)` for some finite subset `S` of `K`. By Proposition 23.3.2 the passage from F-finite fields to all fields reduces to these fields, and among them to those of infinite `p`-degree.

## Main definitions

* `IsOwnHull p K`: some finite subset of `K` has the whole field `K` as its separable hull.
-/

namespace Singularity

/-- The field `K` is an **own-hull field** (Definition 23.3.1): `K = C_K(S)` for some finite subset `S ⊆ K`. -/
def IsOwnHull (p : ℕ) (K : Type*) [Field K] : Prop :=
  ∃ S : Finset K, sepHull p (S : Set K) = ⊤

end Singularity
