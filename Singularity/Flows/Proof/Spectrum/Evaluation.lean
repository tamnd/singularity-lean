/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.GoingUp
import Singularity.Flows.Proof.Spectrum.Basic

/-!
# Values of points of the tensor spectrum

Two facts about points of the tensor spectrum `Singularity.Spectrum.pairSpectrum C N N' w w'`
of two valued fields, for the proof of Statement F (issue #1434).

A point is a valuation on `N ⊗[C] N'` that takes `a ⊗ b` to `w a * w' b`, so by the ultrametric
inequality it takes a sum `∑ m r ⊗ c r` to at most the largest of the products
`w (m r) * w' (c r)`.

The second fact is a comparison over an integral ring map `f : A →+* D` into a domain. Let
`y ≤ τ` be multiplicative functions on `D` with values in `ℝ≥0` that agree on the image of `f`,
where `τ` vanishes on that image only at `0`. A nonzero `h` in `D` divides some `f a` with
`a ≠ 0`, since the ideal of `h` meets the image of `f`. So `y h' * y h = τ h' * τ h ≠ 0` for some
`h'`, and the two inequalities `y h' ≤ τ h'` and `y h ≤ τ h` must both be equalities. Hence
`y = τ`. For points of the spectrum the multiplicativity hypotheses are the first clause of
`pairSpectrum`.

## Main results

* `Singularity.Spectrum.apply_sum_tmul_le`: a point takes `∑ m r ⊗ c r` to at most `R` when
  `w (m r) * w' (c r) ≤ R` for every `r`.
* `Singularity.Spectrum.eq_of_isIntegral_of_le`: two multiplicative functions `y ≤ τ` that agree
  on the image of an integral ring map are equal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

namespace Singularity.Spectrum

variable {C N N' : Type*} [Field C] [Field N] [Field N'] [Algebra C N] [Algebra C N']
  {w : Valuation N ℝ≥0} {w' : Valuation N' ℝ≥0} {x : N ⊗[C] N' → ℝ≥0}

/-- **Sums of pure tensors.** A point of the spectrum takes `∑ m r ⊗ c r` to at most `R` when
`w (m r) * w' (c r) ≤ R` for every `r`. -/
theorem apply_sum_tmul_le (hx : x ∈ pairSpectrum C N N' w w') {d : ℕ} (m : Fin d → N)
    (c : Fin d → N') {R : ℝ≥0} (h : ∀ r, w (m r) * w' (c r) ≤ R) :
    x (∑ r, m r ⊗ₜ[C] c r) ≤ R := by
  rw [← toValuation_apply hx]
  refine (toValuation hx).map_sum_le fun r _ => ?_
  rw [toValuation_apply, hx.2.2]
  exact h r

/-- **Comparison over an integral map.** Let `f : A →+* D` be integral with `D` a domain, and let
`y ≤ τ` be multiplicative functions on `D` that agree on the image of `f`, where `τ (f a) ≠ 0` for
`a ≠ 0`. Then `y = τ`. -/
theorem eq_of_isIntegral_of_le {A D : Type*} [CommRing A] [CommRing D] [IsDomain D]
    (f : A →+* D) (hf : f.IsIntegral) (y τ : D → ℝ≥0)
    (hy : ∀ s t, y (s * t) = y s * y t) (hτ : ∀ s t, τ (s * t) = τ s * τ t)
    (hle : ∀ z, y z ≤ τ z) (hA : ∀ a, y (f a) = τ (f a))
    (hpos : ∀ a, a ≠ 0 → τ (f a) ≠ 0) : y = τ := by
  have : Nontrivial A := f.domain_nontrivial
  funext h
  rcases eq_or_ne h 0 with rfl | hh
  · simpa only [map_zero] using hA 0
  -- the ideal of `h` meets the image of `f` in some `f a` with `a ≠ 0`
  obtain ⟨p, hmon, hp⟩ := hf h
  have hbot : (Ideal.span {h}).comap f ≠ ⊥ :=
    Ideal.comap_ne_bot_of_root_mem hh (Ideal.mem_span_singleton_self h) hmon.ne_zero hp
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨h', hh'⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp ha)
  have hne : τ h' * τ h ≠ 0 := by
    rw [← hτ, hh']
    exact hpos a ha0
  have heq : y h' * y h = τ h' * τ h := by
    rw [← hy, ← hτ, hh', hA]
  refine le_antisymm (hle h) (le_of_not_gt fun hlt => ?_)
  have hτ' : 0 < τ h' := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hne)
  have hlt' : y h' * y h < τ h' * τ h :=
    (mul_le_mul_of_nonneg_right (hle h') (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left hlt hτ')
  exact hlt'.ne heq

end Singularity.Spectrum
