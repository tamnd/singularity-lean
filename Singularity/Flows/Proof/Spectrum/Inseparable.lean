/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Singularity.Flows.Proof.Spectrum.Connected
import Singularity.Flows.Proof.Spectrum.LeftMap

/-!
# The tensor spectrum along a purely inseparable map

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. Let `C` have characteristic a prime `p` and let `f : N →ₐ[C] N₂` keep the valuations,
with every `l ∈ N₂` having a power `l ^ p ^ m` in the image of `f`. Then every element of
`N₂ ⊗[C] N'` has a power `z ^ p ^ m` in the image of `f ⊗ id`: this holds on pure tensors, and
the `p ^ m`-th power is additive in characteristic `p`. A point of the spectrum for `N₂` is
multiplicative, so it is fixed by its values on the image of `f ⊗ id`, as `p ^ m`-th roots in
`ℝ≥0` are unique. Composition with `f ⊗ id` is thus injective on the spectrum for `N₂`.

Under amalgamation of valued fields this composition maps the spectrum for `N₂` onto the
spectrum for `N`. Its fibres are single points, so connectedness passes up from `N` to `N₂` by
the fibre criterion for compact sets.

## Main results

* `Singularity.Spectrum.exists_pow_eq_map`: powers of elements of `N₂ ⊗[C] N'` in the image of
  `f ⊗ id`.
* `Singularity.Spectrum.eq_of_comp_map_eq`: points for `N₂` are fixed by their composite with
  `f ⊗ id`.
* `Singularity.Spectrum.IsConnectedSpectrum.of_pow_mem_range`: connected spectra pass from `N`
  to `N₂`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

universe u

namespace Singularity.Spectrum

variable {C N N₂ N' : Type u} [Field C] [Field N] [Field N₂] [Field N'] [Algebra C N]
  [Algebra C N₂] [Algebra C N'] {w : Valuation N ℝ≥0} {w₂ : Valuation N₂ ℝ≥0}
  {w' : Valuation N' ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP C p]

/-- **Powers in the image.** If every element of `N₂` has a `p ^ m`-th power in the image of `f`,
every element of `N₂ ⊗[C] N'` has a `p ^ m`-th power in the image of `f ⊗ id`, provided the
tensor product is not the zero ring. -/
theorem exists_pow_eq_map [Nontrivial (N₂ ⊗[C] N')] (f : N →ₐ[C] N₂)
    (hp : ∀ l : N₂, ∃ (m : ℕ) (k : N), f k = l ^ p ^ m) (z : N₂ ⊗[C] N') :
    ∃ (m : ℕ) (t : N ⊗[C] N'), Algebra.TensorProduct.map f (AlgHom.id C N') t = z ^ p ^ m := by
  have hchar : CharP (N₂ ⊗[C] N') p :=
    charP_of_injective_algebraMap (algebraMap C (N₂ ⊗[C] N')).injective p
  induction z using TensorProduct.inductionOn with
  | tmul l b =>
    obtain ⟨m, k, hk⟩ := hp l
    refine ⟨m, k ⊗ₜ (b ^ p ^ m), ?_⟩
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hk, Algebra.TensorProduct.tmul_pow]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨m₁, t₁, ht₁⟩ := h₁
    obtain ⟨m₂, t₂, ht₂⟩ := h₂
    refine ⟨m₁ + m₂, t₁ ^ p ^ m₂ + t₂ ^ p ^ m₁, ?_⟩
    rw [add_pow_char_pow, map_add, map_pow, map_pow, ht₁, ht₂, ← pow_mul, ← pow_mul, ← pow_add,
      ← pow_add, add_comm m₂ m₁]

/-- **Points are fixed by their composite.** Two points for `N₂` and `N'` that agree after
composition with `f ⊗ id` are equal, when every element of `N₂` has a `p ^ m`-th power in the
image of `f`. -/
theorem eq_of_comp_map_eq (f : N →ₐ[C] N₂) (hp : ∀ l : N₂, ∃ (m : ℕ) (k : N), f k = l ^ p ^ m)
    {y₁ y₂ : N₂ ⊗[C] N' → ℝ≥0} (h₁ : y₁ ∈ pairSpectrum C N₂ N' w₂ w')
    (h₂ : y₂ ∈ pairSpectrum C N₂ N' w₂ w')
    (h : (fun t => y₁ (Algebra.TensorProduct.map f (AlgHom.id C N') t)) =
      fun t => y₂ (Algebra.TensorProduct.map f (AlgHom.id C N') t)) : y₁ = y₂ := by
  have hnt : Nontrivial (N₂ ⊗[C] N') := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have h1 : y₁ 1 = 1 := map_one_of_mem h₁
    rw [h10, map_zero_of_mem h₁] at h1
    exact zero_ne_one h1
  funext z
  obtain ⟨m, t, ht⟩ := exists_pow_eq_map (p := p) f hp z
  have hpow : y₁ z ^ p ^ m = y₂ z ^ p ^ m := by
    rw [← toValuation_apply h₁, ← toValuation_apply h₂, ← map_pow, ← map_pow, ← ht]
    exact congrFun h t
  exact (pow_left_inj₀ zero_le zero_le (pow_ne_zero m (Fact.out : p.Prime).ne_zero)).1 hpow

/-- **Connectedness passes up a purely inseparable map.** Under amalgamation of valued fields,
if `f` keeps the valuations, every element of `N₂` has a `p ^ m`-th power in the image of `f`
and the spectrum for `N` and `N'` is connected, so is the spectrum for `N₂` and `N'`. -/
theorem isConnected_of_pow_mem_range (ham : ValuedAmalgamation.{u}) (f : N →ₐ[C] N₂)
    (hf : ∀ a, w₂ (f a) = w a) (hp : ∀ l : N₂, ∃ (m : ℕ) (k : N), f k = l ^ p ^ m)
    (h : IsConnected (pairSpectrum C N N' w w')) : IsConnected (pairSpectrum C N₂ N' w₂ w') := by
  refine isConnected_of_image_of_fibres (continuous_pi fun t => continuous_apply _)
    (isCompact_pairSpectrum C N₂ N' w₂ w') (image_comp_map ham f hf) h fun x _ => ?_
  refine Set.Subsingleton.isPreconnected fun y₁ hy₁ y₂ hy₂ => ?_
  exact eq_of_comp_map_eq (p := p) f hp hy₁.1 hy₂.1 (hy₁.2.trans hy₂.2.symm)

/-- **Connected spectra pass up a purely inseparable map.** Under amalgamation of valued fields,
if `f : N →ₐ[C] N₂` keeps the valuations, every element of `N₂` has a `p ^ m`-th power in the
image of `f` and `N` has connected tensor spectra, so has `N₂`. -/
theorem IsConnectedSpectrum.of_pow_mem_range (ham : ValuedAmalgamation.{u}) (f : N →ₐ[C] N₂)
    (hf : ∀ a, w₂ (f a) = w a) (hp : ∀ l : N₂, ∃ (m : ℕ) (k : N), f k = l ^ p ^ m)
    (h : IsConnectedSpectrum C N w) : IsConnectedSpectrum C N₂ w₂ := by
  intro N' _ _ w' hw'
  have hC : w'.comap (algebraMap C N') = w.comap (algebraMap C N) := by
    rw [hw']
    refine Valuation.ext fun c => ?_
    show w₂ (algebraMap C N₂ c) = w (algebraMap C N c)
    rw [← f.commutes c, hf]
  exact isConnected_of_pow_mem_range (p := p) ham f hf hp (h N' w' hC)

end Singularity.Spectrum
