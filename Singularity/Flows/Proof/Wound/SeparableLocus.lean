/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Topology.Clopen
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The separable locus of a tensor spectrum

This file is part of item F33 of the plan for the proof of Statement F (issue #1434). It states the input on clopen sets of the tensor spectrum that the tensor norm step of the frame over an étale extension (`Singularity.Wound.TensorNormFromSeparable`) rests on. The statement is used only there, and it is carried as one named hypothesis.

Let `C` be a subfield of a valued field `N`. The tensor spectrum of `N` over `C` (`Singularity.Wound.tensorSpectrum C N w`) is the set of functions `x` on `N ⊗[C] N` that are multiplicative, satisfy the ultrametric inequality, and take `a ⊗ b` to `|a| |b|`. It carries the topology of pointwise convergence. The diagonal point is `z ↦ |a b|` for `z = a ⊗ b`, the value of the multiplication map.

The input (`Singularity.Wound.ClopenContainsSeparableLocus w C`) is a predicate on the one pair `C ⊆ N` used by the tensor norm step, the weakest form that step consumes. It says: a set `U` of functions on `N ⊗[C] N` that is clopen in the tensor spectrum and contains the diagonal point contains every point of the spectrum that vanishes on `a ⊗ 1 - 1 ⊗ a` for the members `a` of some finite set of elements of `N` separable over `C`.

## Main definitions

* `Singularity.Wound.tensorSpectrum C N w`: the tensor spectrum.
* `Singularity.Wound.ClopenContainsSeparableLocus w C`: clopen sets containing the diagonal contain a separable locus.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

namespace Singularity

namespace Wound

/-- **The tensor spectrum.** The functions `x : N ⊗[C] N → ℝ≥0` that are multiplicative, satisfy
`x (a + b) ≤ max (x a) (x b)`, and take `a ⊗ b` to `w a * w b`. -/
def tensorSpectrum (C N : Type*) [Field C] [Field N] [Algebra C N] (w : Valuation N ℝ≥0) :
    Set (N ⊗[C] N → ℝ≥0) :=
  {x | (∀ a b, x (a * b) = x a * x b) ∧ (∀ a b, x (a + b) ≤ max (x a) (x b)) ∧
    ∀ a b : N, x (a ⊗ₜ b) = w a * w b}

/-- **Clopen sets contain a separable locus**, for the field `N` with valuation `w` over its
subfield `C`. Every set `U` of functions on `N ⊗[C] N` that is clopen in the tensor spectrum and
contains the diagonal point `z ↦ w (a b)` contains every point of the spectrum vanishing on
`a ⊗ 1 - 1 ⊗ a` for all `a` in some finite set of elements of `N` separable over `C`.

Open hard problem (F33 (f)): stated in the weakest form consumed by ET1. It is a predicate on the
one pair `C ⊆ N` that the tensor norm step uses, not a statement about all valued fields. -/
def ClopenContainsSeparableLocus {N : Type*} [Field N] (w : Valuation N ℝ≥0) (C : Subfield N) :
    Prop :=
  ∀ U : Set (N ⊗[C] N → ℝ≥0), IsClopen ((↑) ⁻¹' U : Set (tensorSpectrum C N w)) →
    (fun z => w (Algebra.TensorProduct.lmul' C z)) ∈ U →
    ∃ s : Finset N, (∀ a ∈ s, IsSeparable C a) ∧
      ∀ x ∈ tensorSpectrum C N w, (∀ a ∈ s, x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0) → x ∈ U

end Wound

end Singularity
