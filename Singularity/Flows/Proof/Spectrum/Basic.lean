/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.Order.Compact
import Singularity.Flows.Proof.Wound.SeparableLocus

/-!
# The tensor spectrum of two valued fields

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET: clopen sets of the tensor spectrum contain a separable locus. Let `N` and `N'` be
fields over a field `C`, with valuations `w` and `w'` in `ℝ≥0`. A point of their tensor spectrum
is a function `x` on `N ⊗[C] N'` that is multiplicative, satisfies `x (s + t) ≤ max (x s) (x t)`
and takes `a ⊗ b` to `w a * w' b`. For `N' = N` and `w' = w` this is the tensor spectrum
`Singularity.Wound.tensorSpectrum C N w` of the frame over an étale extension.

A point is a valuation on `N ⊗[C] N'`, so its kernel and the valuation it induces on the quotient
are `Valuation.supp` and `Valuation.onQuot`. With the topology of pointwise convergence the
spectrum is compact: it is closed, and each `x t` is bounded on it by a bound found from an
expression of `t` as a sum of pure tensors.

## Main definitions

* `Singularity.Spectrum.pairSpectrum C N N' w w'`: the tensor spectrum.
* `Singularity.Spectrum.toValuation`: a point of the spectrum as a valuation.

## Main results

* `Singularity.Spectrum.pairSpectrum_self`: the case `N' = N` is the tensor spectrum of `Wound`.
* `Singularity.Spectrum.comp_mem_pairSpectrum`: a valuation composed with a ring map out of
  `N ⊗[C] N'` is a point when it has the right values on pure tensors.
* `Singularity.Spectrum.isCompact_pairSpectrum`: the spectrum is compact.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

namespace Singularity.Spectrum

section Def

variable (C N N' : Type*) [Field C] [Field N] [Field N'] [Algebra C N] [Algebra C N']

/-- **The tensor spectrum of `N` and `N'` over `C`.** The functions `x : N ⊗[C] N' → ℝ≥0` that
are multiplicative, satisfy `x (s + t) ≤ max (x s) (x t)` and take `a ⊗ b` to `w a * w' b`. -/
def pairSpectrum (w : Valuation N ℝ≥0) (w' : Valuation N' ℝ≥0) : Set (N ⊗[C] N' → ℝ≥0) :=
  {x | (∀ s t, x (s * t) = x s * x t) ∧ (∀ s t, x (s + t) ≤ max (x s) (x t)) ∧
    ∀ (a : N) (b : N'), x (a ⊗ₜ b) = w a * w' b}

/-- For `N' = N` and `w' = w` the tensor spectrum is the one of the frame over an étale
extension. -/
theorem pairSpectrum_self (w : Valuation N ℝ≥0) :
    pairSpectrum C N N w w = Wound.tensorSpectrum C N w :=
  rfl

end Def

variable {C N N' : Type*} [Field C] [Field N] [Field N'] [Algebra C N] [Algebra C N']
  {w : Valuation N ℝ≥0} {w' : Valuation N' ℝ≥0} {x : N ⊗[C] N' → ℝ≥0}

/-- A point of the spectrum vanishes at `0`. -/
theorem map_zero_of_mem (hx : x ∈ pairSpectrum C N N' w w') : x 0 = 0 := by
  have h0 : x ((0 : N) ⊗ₜ (1 : N')) = w 0 * w' 1 := hx.2.2 0 1
  rwa [TensorProduct.zero_tmul, map_zero, zero_mul] at h0

/-- A point of the spectrum takes the value `1` at `1`. -/
theorem map_one_of_mem (hx : x ∈ pairSpectrum C N N' w w') : x 1 = 1 := by
  have h1 : x ((1 : N) ⊗ₜ (1 : N')) = w 1 * w' 1 := hx.2.2 1 1
  rwa [← Algebra.TensorProduct.one_def, map_one, map_one, one_mul] at h1

/-- A point of the spectrum as a valuation on `N ⊗[C] N'`. -/
def toValuation (hx : x ∈ pairSpectrum C N N' w w') : Valuation (N ⊗[C] N') ℝ≥0 where
  toFun := x
  map_zero' := map_zero_of_mem hx
  map_one' := map_one_of_mem hx
  map_mul' := hx.1
  map_add_le_max' := hx.2.1

/-- The valuation of a point is the point itself. -/
@[simp]
theorem toValuation_apply (hx : x ∈ pairSpectrum C N N' w w') (t : N ⊗[C] N') :
    toValuation hx t = x t :=
  rfl

/-- **Points from ring maps.** If `φ` is a ring map from `N ⊗[C] N'` to a ring with a valuation
`v` and `v (φ (a ⊗ b)) = w a * w' b`, then `v ∘ φ` is a point of the spectrum. -/
theorem comp_mem_pairSpectrum {K : Type*} [CommRing K] (v : Valuation K ℝ≥0)
    (φ : N ⊗[C] N' →+* K) (h : ∀ (a : N) (b : N'), v (φ (a ⊗ₜ b)) = w a * w' b) :
    (fun t => v (φ t)) ∈ pairSpectrum C N N' w w' := by
  refine ⟨fun s t => ?_, fun s t => ?_, h⟩
  · simp only [map_mul]
  · have hadd : v (φ s + φ t) ≤ max (v (φ s)) (v (φ t)) := v.map_add (φ s) (φ t)
    simpa only [map_add] using hadd

variable (C N N' w w')

/-- Each `x t` is bounded on the spectrum: write `t` as a sum of pure tensors and use the
ultrametric inequality. -/
theorem exists_bound (t : N ⊗[C] N') :
    ∃ B : ℝ≥0, ∀ x ∈ pairSpectrum C N N' w w', x t ≤ B := by
  induction t using TensorProduct.inductionOn with
  | zero => exact ⟨0, fun x hx => (map_zero_of_mem hx).le⟩
  | tmul a b => exact ⟨w a * w' b, fun x hx => (hx.2.2 a b).le⟩
  | add s t hs ht =>
    obtain ⟨B, hB⟩ := hs
    obtain ⟨D, hD⟩ := ht
    exact ⟨max B D, fun x hx => (hx.2.1 s t).trans (max_le_max (hB x hx) (hD x hx))⟩

/-- The spectrum is closed for the topology of pointwise convergence. -/
theorem isClosed_pairSpectrum : IsClosed (pairSpectrum C N N' w w') := by
  have hmul : IsClosed {x : N ⊗[C] N' → ℝ≥0 | ∀ s t, x (s * t) = x s * x t} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_eq (continuous_apply _) ((continuous_apply s).mul (continuous_apply t))
  have hadd : IsClosed {x : N ⊗[C] N' → ℝ≥0 | ∀ s t, x (s + t) ≤ max (x s) (x t)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le (continuous_apply _) ((continuous_apply s).max (continuous_apply t))
  have htmul : IsClosed {x : N ⊗[C] N' → ℝ≥0 | ∀ (a : N) (b : N'), x (a ⊗ₜ b) = w a * w' b} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) continuous_const
  exact hmul.inter (hadd.inter htmul)

/-- **The spectrum is compact.** It is a closed subset of a product of intervals `[0, B t]`. -/
theorem isCompact_pairSpectrum : IsCompact (pairSpectrum C N N' w w') := by
  choose B hB using exists_bound C N N' w w'
  have hbox : IsCompact (Set.univ.pi fun t => Set.Icc 0 (B t)) :=
    isCompact_univ_pi fun t => isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_pairSpectrum C N N' w w')
    fun x hx t _ => ⟨zero_le, hB t x hx⟩

end Singularity.Spectrum
