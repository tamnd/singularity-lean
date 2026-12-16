/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Finiteness.Basic

/-!
# F-finite fields

A field `k` of characteristic `p > 0` is F-finite if `k` is a finite dimensional vector space over its subfield `k^p` of `p`-th powers. Equivalently, the Frobenius map `x ↦ x ^ p` of `k` is a finite ring map. Perfect fields are F-finite, and so is every field of finite type over a perfect field. The proof of the main theorem first works over F-finite fields, and then passes to all fields.

## Main definitions

* `IsFFiniteField k p`: the Frobenius of `k` is a finite ring map.

## Main results

* `isFFiniteField_of_perfectRing`: a perfect field is F-finite.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

/-- The field `k` of characteristic exponent `p` is F-finite: the Frobenius map `x ↦ x ^ p` of `k` is a finite ring map, so `k` is a finite dimensional vector space over its subfield of `p`-th powers. -/
def IsFFiniteField (k : Type u) [Field k] (p : ℕ) [ExpChar k p] : Prop :=
  (frobenius k p).Finite

/-- A perfect field is F-finite: its Frobenius is surjective, so it is finite. -/
theorem isFFiniteField_of_perfectRing (k : Type u) [Field k] (p : ℕ) [ExpChar k p]
    [PerfectRing k p] : IsFFiniteField k p :=
  RingHom.Finite.of_surjective _ (surjective_frobenius k p)

end Singularity
