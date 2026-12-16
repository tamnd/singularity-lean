/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Singularity.Frames.Conductor

/-!
# Conductor descent

This file proves the algebra of the conductor lemma, Lemma 12.2.4 of Volume 10, on an affine open. Let `R → S` be an injective integral ring map, for instance the inclusion of `R` into its normalization, and let `𝔟` be an ideal of `S` contained in the conductor. Put `𝔞 = 𝔟 ∩ R`. Then:

* for every `m ≥ 1` the map `R → S` carries `𝔞 ^ m` bijectively onto `𝔟 ^ m` (`coe_pow_of_le_map_conductor` and `comap_pow_of_le_map_conductor`), so the Rees algebras `R[𝔞 t]` and `S[𝔟 t]` agree in every positive degree. Proj only sees the positive degrees, so the blowup of `Spec R` along `𝔞` is the blowup of `Spec S` along `𝔟`;
* the centre `V(𝔞)` is the image of `V(𝔟)` (`image_comap_zeroLocus`).

The key point is that the image of `𝔞` is already an ideal of `S`, and this property passes to every product `𝔞 𝔠` (`coe_map_mul_of_coe_map`).

## Main results

* `Singularity.OneBlowup.coe_pow_of_le_map_conductor`: `𝔟 ^ m` is the image of `𝔞 ^ m` for `m ≥ 1`.
* `Singularity.OneBlowup.comap_pow_of_le_map_conductor`: `𝔟 ^ m ∩ R = 𝔞 ^ m` for `m ≥ 1` when `R → S` is injective.
* `Singularity.OneBlowup.image_comap_zeroLocus`: for `S` integral over `R`, the image of `V(𝔟)` in `Spec R` is `V(𝔟 ∩ R)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.OneBlowup

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If the image of an ideal `𝔞` of `R` in `S` is already an ideal of `S`, then so is the image of `𝔞 𝔠` for every ideal `𝔠` of `R`. -/
theorem coe_map_mul_of_coe_map {𝔞 : Ideal R}
    (h𝔞 : (𝔞.map (algebraMap R S) : Set S) = algebraMap R S '' 𝔞) (𝔠 : Ideal R) :
    ((𝔞 * 𝔠).map (algebraMap R S) : Set S) = algebraMap R S '' ↑(𝔞 * 𝔠) := by
  refine subset_antisymm (fun x hx => ?_)
    (Set.image_subset_iff.2 fun a ha => Ideal.mem_map_of_mem _ ha)
  have hx' : x ∈ Ideal.span (algebraMap R S '' ↑(𝔞 * 𝔠)) := hx
  refine Submodule.span_induction (p := fun x _ => x ∈ algebraMap R S '' ↑(𝔞 * 𝔠))
    (fun x hx => hx) ⟨0, zero_mem _, map_zero _⟩ ?_ ?_ hx'
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  · rintro s x - ⟨a, ha, rfl⟩
    refine Submodule.mul_induction_on
      (C := fun a => s • algebraMap R S a ∈ algebraMap R S '' ↑(𝔞 * 𝔠)) ha ?_ ?_
    · intro u hu v hv
      obtain ⟨u', hu', hu''⟩ := (Set.ext_iff.1 h𝔞 (s * algebraMap R S u)).1
        (Ideal.mul_mem_left _ s (Ideal.mem_map_of_mem _ hu))
      exact ⟨u' * v, Ideal.mul_mem_mul hu' hv,
        by rw [map_mul, hu'', smul_eq_mul, map_mul, mul_assoc]⟩
    · rintro x y ⟨x', hx', hx''⟩ ⟨y', hy', hy''⟩
      exact ⟨x' + y', add_mem hx' hy', by rw [map_add, hx'', hy'', map_add, smul_add]⟩

/-- If the image of `𝔞` in `S` is an ideal of `S`, then so is the image of `𝔞 ^ m` for `m ≥ 1`. -/
theorem coe_map_pow_of_coe_map {𝔞 : Ideal R}
    (h𝔞 : (𝔞.map (algebraMap R S) : Set S) = algebraMap R S '' 𝔞) {m : ℕ} (hm : 1 ≤ m) :
    ((𝔞 ^ m).map (algebraMap R S) : Set S) = algebraMap R S '' ↑(𝔞 ^ m) := by
  obtain _ | k := m
  · omega
  · rw [pow_succ']
    exact coe_map_mul_of_coe_map h𝔞 _

/-- For an ideal `𝔟` of `S` inside the conductor, the image of `𝔟 ∩ R` in `S` is `𝔟` itself. -/
theorem coe_map_comap_of_le_map_conductor {𝔟 : Ideal S}
    (h : 𝔟 ≤ (conductor R S).map (algebraMap R S)) :
    ((𝔟.comap (algebraMap R S)).map (algebraMap R S) : Set S) =
      algebraMap R S '' ↑(𝔟.comap (algebraMap R S)) := by
  rw [(map_comap_eq_of_le_map_conductor h).2]
  ext x
  refine ⟨fun hx => ?_, fun ⟨a, ha, hax⟩ => hax ▸ ha⟩
  have hx' : x ∈ ((conductor R S).map (algebraMap R S) : Set S) := h hx
  rw [coe_map_conductor] at hx'
  obtain ⟨a, -, rfl⟩ := hx'
  exact ⟨a, hx, rfl⟩

/-- Conductor descent, Lemma 12.2.4. For an ideal `𝔟` of `S` inside the conductor and `𝔞 = 𝔟 ∩ R`, the power `𝔟 ^ m` is the image of `𝔞 ^ m` for every `m ≥ 1`. -/
theorem coe_pow_of_le_map_conductor {𝔟 : Ideal S}
    (h : 𝔟 ≤ (conductor R S).map (algebraMap R S)) {m : ℕ} (hm : 1 ≤ m) :
    ((𝔟 ^ m : Ideal S) : Set S) = algebraMap R S '' ↑(𝔟.comap (algebraMap R S) ^ m) := by
  conv_lhs => rw [← (map_comap_eq_of_le_map_conductor h).2, ← Ideal.map_pow]
  exact coe_map_pow_of_coe_map (coe_map_comap_of_le_map_conductor h) hm

/-- Conductor descent, Lemma 12.2.4. If `R → S` is injective, `𝔟` is an ideal of `S` inside the conductor and `𝔞 = 𝔟 ∩ R`, then `𝔟 ^ m ∩ R = 𝔞 ^ m` for every `m ≥ 1`. So the Rees algebras of `𝔞` and `𝔟` agree in positive degrees. -/
theorem comap_pow_of_le_map_conductor (hinj : Function.Injective (algebraMap R S))
    {𝔟 : Ideal S} (h : 𝔟 ≤ (conductor R S).map (algebraMap R S)) {m : ℕ} (hm : 1 ≤ m) :
    (𝔟 ^ m).comap (algebraMap R S) = 𝔟.comap (algebraMap R S) ^ m := by
  refine le_antisymm (fun x hx => ?_) ?_
  · have hx' : algebraMap R S x ∈ ((𝔟 ^ m : Ideal S) : Set S) := hx
    rw [coe_pow_of_le_map_conductor h hm] at hx'
    obtain ⟨y, hy, hxy⟩ := hx'
    exact hinj hxy ▸ hy
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, (map_comap_eq_of_le_map_conductor h).2]

/-- The centre of the descended blowup. For `S` integral over `R` and any ideal `𝔟` of `S`, the image of `V(𝔟)` in `Spec R` is `V(𝔟 ∩ R)`. -/
theorem image_comap_zeroLocus [Algebra.IsIntegral R S] (𝔟 : Ideal S) :
    PrimeSpectrum.comap (algebraMap R S) '' PrimeSpectrum.zeroLocus (𝔟 : Set S) =
      PrimeSpectrum.zeroLocus (𝔟.comap (algebraMap R S) : Set R) := by
  ext p
  refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨q, hq, rfl⟩ x hx
    exact hq hx
  · obtain ⟨Q, hQ, hQp, hQ'⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal 𝔟 fun x hx => hp hx
    exact ⟨⟨Q, hQp⟩, hQ, PrimeSpectrum.ext hQ'⟩

end Singularity.OneBlowup
