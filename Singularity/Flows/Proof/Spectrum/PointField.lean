/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient
import Singularity.Flows.Proof.Spectrum.Basic

/-!
# The valued field of a point of the tensor spectrum

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. A point `x` of the tensor spectrum of `N` and `N'` over `C` is a valuation on
`N ⊗[C] N'` (`Singularity.Spectrum.toValuation`). Its kernel `Valuation.supp` is a prime ideal,
and `x` induces on the quotient a valuation with kernel `0` (`Valuation.onQuot`). A valuation on
a domain with kernel `0` extends to its fraction field (`Valuation.extendToLocalization`). So `x`
is a valuation on a field `F`, in the universe of `N ⊗[C] N'`, composed with a ring map
`N ⊗[C] N' → F`. With `Singularity.Spectrum.comp_mem_pairSpectrum` this says that the points
of the spectrum are the valued fields under `N ⊗[C] N'` with the right values on pure tensors.

## Main results

* `Singularity.Spectrum.exists_field_of_mem`: a point is a valuation on a field composed with a
  ring map out of `N ⊗[C] N'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

universe u

namespace Singularity.Spectrum

variable {C N N' : Type u} [Field C] [Field N] [Field N'] [Algebra C N] [Algebra C N']
  {w : Valuation N ℝ≥0} {w' : Valuation N' ℝ≥0} {x : N ⊗[C] N' → ℝ≥0}

/-- **The valued field of a point.** A point `x` of the spectrum is `v ∘ φ` for a ring map
`φ : N ⊗[C] N' →+* F` to a field `F` with a valuation `v`. Here `F` is the fraction field of the
quotient of `N ⊗[C] N'` by the kernel of `x`. -/
theorem exists_field_of_mem (hx : x ∈ pairSpectrum C N N' w w') :
    ∃ (F : Type u) (_ : Field F) (v : Valuation F ℝ≥0) (φ : N ⊗[C] N' →+* F),
      ∀ t, v (φ t) = x t := by
  let v := toValuation hx
  let A := N ⊗[C] N' ⧸ v.supp
  have hS : nonZeroDivisors A ≤ (v.onQuot le_rfl).supp.primeCompl := by
    intro s hs hs0
    rw [Valuation.supp_quot_supp] at hs0
    exact nonZeroDivisors.ne_zero hs hs0
  refine ⟨FractionRing A, inferInstance, (v.onQuot le_rfl).extendToLocalization hS _,
    (algebraMap A (FractionRing A)).comp (Ideal.Quotient.mk _), fun t => ?_⟩
  rw [RingHom.comp_apply, Valuation.extendToLocalization_apply_map_apply]
  rfl

end Singularity.Spectrum
