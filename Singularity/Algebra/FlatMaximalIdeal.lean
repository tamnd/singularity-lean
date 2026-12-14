/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Generators of a maximal ideal and faithfully flat local maps

This file is a step to Target T5 (milestone S13, issue #678). It proves two facts of commutative algebra that Steps 2 and 4 of the proof of Theorem 7.1 of the note "tstar" (rational Krasner towers) use, in the form of the repair R2 of its referee report.

## Main results

* `span_insert_insert_eq_of_associated`: **Step 2 of the proof of Theorem 7.1.** Let `f ∈ (ω)`, `ω ∈ (f)` and `g - ξ ∈ (ω)`. Then the ideals `(ξ, ω, Y)` and `(g, f, Y)` are equal.
* `span_eq_maximalIdeal_of_flat`: **Step 4 of the proof of Theorem 7.1, the repair R2 (c).** Let `A → B` be a flat local homomorphism of local rings, and let `Z ⊆ A` be a set whose image generates the maximal ideal of `B`. Then `Z` generates the maximal ideal of `A`. The map is faithfully flat, so `I B ∩ A = I` for `I = (Z)`.
* `isUnit_add_of_mem_maximalIdeal`: in a local ring, a unit plus an element of the maximal ideal is a unit.

## References

* The note "tstar" of the Target T5 research (rational Krasner towers): Theorem 7.1, Steps 2 and 4, with the repair R2 of its referee report.
* [Mat] H. Matsumura, *Commutative ring theory*, Theorem 7.2 (faithful flatness of a flat local homomorphism).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

namespace Singularity.Algebra

/-- **Step 2 of the proof of Theorem 7.1 of the note "tstar".** Let `f ∈ (ω)`, `ω ∈ (f)` and `g - ξ ∈ (ω)` in a commutative ring. Then `(ξ, ω, Y) = (g, f, Y)` for every set `Y`. -/
theorem span_insert_insert_eq_of_associated {T : Type*} [CommRing T] {ξ ω g f : T} (Y : Set T)
    (hf : f ∈ Ideal.span {ω}) (hω : ω ∈ Ideal.span {f}) (hg : g - ξ ∈ Ideal.span {ω}) :
    Ideal.span (insert ξ (insert ω Y)) = Ideal.span (insert g (insert f Y)) := by
  have hωf : Ideal.span {ω} = Ideal.span {f} :=
    le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hω)
      ((Ideal.span_singleton_le_iff_mem _).mpr hf)
  rw [Ideal.span_insert, Ideal.span_insert, Ideal.span_insert, Ideal.span_insert, hωf]
  have hg' : g - ξ ∈ Ideal.span {f} ⊔ Ideal.span Y := Ideal.mem_sup_left (hωf ▸ hg)
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have hgmem : g ∈ Ideal.span {g} ⊔ (Ideal.span {f} ⊔ Ideal.span Y) :=
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self g)
    have h := sub_mem hgmem (Ideal.mem_sup_right hg')
    rwa [sub_sub_cancel] at h
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have hξmem : ξ ∈ Ideal.span {ξ} ⊔ (Ideal.span {f} ⊔ Ideal.span Y) :=
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self ξ)
    have h := add_mem hξmem (Ideal.mem_sup_right hg')
    rwa [add_sub_cancel] at h

/-- In a local ring, a unit plus an element of the maximal ideal is a unit. -/
theorem isUnit_add_of_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] {u x : A}
    (hu : IsUnit u) (hx : x ∈ maximalIdeal A) : IsUnit (u + x) := by
  by_contra h
  have h' : u + x ∈ maximalIdeal A := (mem_maximalIdeal _).mpr h
  have hu' : u ∈ maximalIdeal A := by
    have := sub_mem h' hx
    rwa [add_sub_cancel_right] at this
  exact (mem_maximalIdeal _).mp hu' hu

/-- **Step 4 of the proof of Theorem 7.1 of the note "tstar", the repair R2 (c).** Let `A → B` be a flat local homomorphism of local rings, and let `Z ⊆ A` be a set whose image generates the maximal ideal of `B`. Then `Z` generates the maximal ideal of `A`. -/
theorem span_eq_maximalIdeal_of_flat {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [Algebra A B] [Module.Flat A B] [IsLocalHom (algebraMap A B)] {Z : Set A}
    (hZ : Ideal.span (algebraMap A B '' Z) = maximalIdeal B) :
    Ideal.span Z = maximalIdeal A := by
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hmap : (Ideal.span Z).map (algebraMap A B) = maximalIdeal B := by
    rw [Ideal.map_span, hZ]
  have hle : Ideal.span Z ≤ maximalIdeal A := by
    refine le_maximalIdeal fun htop => ?_
    rw [htop, Ideal.map_top] at hmap
    exact (maximalIdeal.isMaximal B).ne_top hmap.symm
  have hmA : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
    exact le_antisymm (map_maximalIdeal_le _) (hmap ▸ Ideal.map_mono hle)
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (Ideal.span Z) (B := B), hmap, ← hmA,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

end Singularity.Algebra
