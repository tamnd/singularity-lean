/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.SeparablyPlaced

/-!
# The separable hull

Definition 23.1.6 of Volume 10 of the handbook. The separable hull `C_K(S)` of a subset `S` of a field `K` is the smallest subfield of `K` that contains `S` and is separably placed in `K`. It is the natural field of definition of a scheme whose coefficients lie in `S`.

## Main definitions

* `sepHull p S`: the intersection of the subfields of `K` that contain `S` and are separably placed in `K`.

## Main results

* `subset_sepHull`: `S ⊆ C_K(S)`.
* `sepHull_le`: `C_K(S)` lies in every separably placed subfield that contains `S`.

## What is not here

That `C_K(S)` is itself separably placed, so that it is the smallest such subfield, is Proposition 23.1.7(a). It is not proved in this file.
-/

namespace Singularity

variable {K : Type*} [Field K] (p : ℕ)

/-- The **separable hull** `C_K(S)` of a subset `S` of `K` (Definition 23.1.6): the intersection of all subfields of `K` that contain `S` and are separably placed in `K`. -/
def sepHull (S : Set K) : Subfield K :=
  sInf {E | S ⊆ E ∧ IsSeparablyPlaced p E}

variable {p}

/-- The hull contains `S`. -/
theorem subset_sepHull (S : Set K) : S ⊆ sepHull p S :=
  fun _ hx => Subfield.mem_sInf.mpr fun _ hE => hE.1 hx

/-- The hull lies in every separably placed subfield that contains `S`. -/
theorem sepHull_le {S : Set K} {E : Subfield K} (hS : S ⊆ E) (hE : IsSeparablyPlaced p E) :
    sepHull p S ≤ E :=
  sInf_le ⟨hS, hE⟩

end Singularity
