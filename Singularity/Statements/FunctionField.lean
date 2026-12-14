/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Function fields and their affine models

The local statements of the proof are about a function field `K` over a field `k` with a valuation ring `V`. A model of `K` is a variety with function field `K`, and the local statements only see an affine piece of it near the center of `V`. This file fixes that vocabulary.

## Main definitions

* `IsFunctionField k K`: `K` is finitely generated as a field over `k`.
* `IsAffineModel A`: the `k`-subalgebra `A` of `K` is finitely generated and has fraction field `K`.
* `valuationCenter V A h`: the center `m_V ∩ A` of the valuation ring `V` on an affine model `A ⊆ V`.
* `centerLocalRing V B`: the local ring of the affine model `B` at the center of `V`, as a set of elements of `K`.

## The choices

The field `K` is a function field over `k` if it is finitely generated over `k` as a field extension: `(⊤ : IntermediateField k K).FG`. Mathlib also has `Algebra.EssFiniteType k K`, and `IntermediateField.fg_top_iff` shows that the two notions agree.

The local ring at the center is given twice. `valuationCenter` is the prime ideal, and its localization `Localization.AtPrime (valuationCenter V A h)` is a separate type. `centerLocalRing V A` is the same ring as a set of elements of `K`: the fractions `a / s` with `a, s ∈ A` and `s` a unit of `V`. On `A ⊆ V` the center is the set of the elements of `A` that are not units of `V`, so these are the right denominators. A statement that compares elements of the local ring with elements of `K`, such as a monomial form of an element of `K`, uses the second form, so that it needs no maps between types.
-/

open IsLocalRing

universe u

namespace Singularity

section Model

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- The field `K` is a function field over `k`: it is finitely generated over `k` as a field extension. The transcendence degree can be any finite number. -/
def IsFunctionField : Prop :=
  (⊤ : IntermediateField k K).FG

variable {k K}

/-- The `k`-subalgebra `A` of `K` is an affine model of `K/k`: it is finitely generated over `k`, and `K` is the fraction field of `A`. Then `Spec A` is an integral affine variety over `k` with function field `K`. -/
def IsAffineModel (A : Subalgebra k K) : Prop :=
  A.FG ∧ IsFractionRing A K

/-- The center of the valuation subring `V` on the affine model `Spec A`, where `A ⊆ V`: the prime ideal `m_V ∩ A` of `A`, the inverse image of the maximal ideal of `V`. -/
def valuationCenter (V : ValuationSubring K) (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V) :
    Ideal A :=
  (maximalIdeal V).comap ((A.val : A →+* K).codRestrict V h)

/-- The center of a valuation subring on an affine model is a prime ideal, because it is the inverse image of a maximal ideal. -/
instance isPrime_valuationCenter (V : ValuationSubring K) (A : Subalgebra k K)
    (h : ∀ a : A, (a : K) ∈ V) : (valuationCenter V A h).IsPrime :=
  Ideal.IsPrime.comap _

/-- The local ring of the affine model `B` at the center of the valuation subring `V`, as a subset of `K`: the fractions `a / s` with `a` and `s` in `B` and `s` a unit of `V`. If `B ⊆ V`, this is the localization of `B` at the prime `m_V ∩ B`. -/
def centerLocalRing (V : ValuationSubring K) (B : Subalgebra k K) : Set K :=
  {z | ∃ a ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ V ∧ z = a / s}

end Model

end Singularity
