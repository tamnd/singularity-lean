/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Hausdorff

/-!
# Connectedness by lifting paths

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. The tensor spectrum of a finite separable extension of a complete field is shown to
be connected by moving each point of the spectrum of the base along a path of radii to one
common point, and by lifting these paths to the extension. The two facts below about compact
sets carry that argument.

* A compact set `X` that maps onto `Y` is connected when each point `x` of `Y` has a path
  `p x` on `[0, 1]` from `x` to one point `e`, the set `X` has a single point over `e`, and a lift
  over the path at a radius `r₀ < 1` can be pushed, inside any open set around it, to a larger
  radius. A clopen part of `X` that misses the point over `e` would hold a lift over each path
  from radius `0`; the largest radius with such a lift is attained, as the image of a compact
  set is closed, and it can neither be below `1` nor equal to `1`.
* A continuous map that is injective on a compact set `X` sends the points of `X` outside an
  open set `U` to a closed set, so the points of `X` with image near the image of a point of
  `X ∩ U` lie in `U`.

## Main results

* `Singularity.Spectrum.isConnected_of_pathLifting`: the path lifting criterion.
* `Singularity.Spectrum.exists_isOpen_forall_mem_of_injOn`: the open image criterion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Set

namespace Singularity.Spectrum

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]

/-- **Connected by path lifting.** Let the compact set `X` map onto `Y` by a continuous `π`. Let
each `x ∈ Y` have a continuous path `p x` with `p x 0 = x` and `p x 1 = e` for one `e ∈ Y` over
which `X` has a single point. If a lift `y₀ ∈ X` over `p x r₀` with `r₀ < 1` has, in each open set
around it, a lift over `p x r` for some `r ∈ (r₀, 1]`, then `X` is connected. -/
theorem isConnected_of_pathLifting {X : Set α} {Y : Set β} (π : α → β) (hπ : Continuous π)
    (hX : IsCompact X) (hXY : π '' X = Y) (p : β → ℝ≥0 → β) (hp : ∀ x ∈ Y, Continuous (p x))
    (hp₀ : ∀ x ∈ Y, p x 0 = x) (e : β) (hp₁ : ∀ x ∈ Y, p x 1 = e) (he : e ∈ Y)
    (hfib : ∀ y₁ ∈ X, ∀ y₂ ∈ X, π y₁ = e → π y₂ = e → y₁ = y₂)
    (hpush : ∀ x ∈ Y, ∀ r₀ < 1, ∀ y₀ ∈ X, π y₀ = p x r₀ → ∀ W : Set α, IsOpen W → y₀ ∈ W →
      ∃ r ∈ Ioc r₀ 1, ∃ y ∈ X ∩ W, π y = p x r) :
    IsConnected X := by
  obtain ⟨z₁, hz₁, hπz₁⟩ := (hXY ▸ he : e ∈ π '' X)
  refine ⟨⟨z₁, hz₁⟩, fun u v hu hv hcov hXu hXv => ?_⟩
  by_contra hne
  have hsep : ∀ z ∈ X, z ∈ u → z ∉ v := fun z hz hzu hzv => hne ⟨z, hz, hzu, hzv⟩
  -- Over the path from `π y`, a point `y ∈ X ∩ u` forces `z₁ ∈ u`; the same with `u` and `v`
  -- exchanged.
  have hreach : ∀ U V : Set α, IsOpen U → IsOpen V → X ⊆ U ∪ V → (∀ z ∈ X, z ∈ U → z ∉ V) →
      (X ∩ U).Nonempty → z₁ ∈ U := by
    rintro U V hU hV hUV hUV' ⟨y, hyX, hyU⟩
    have hx : π y ∈ Y := hXY ▸ mem_image_of_mem π hyX
    let L : Set ℝ≥0 := Iic 1 ∩ p (π y) ⁻¹' (π '' (X \ V))
    have hL : IsClosed L :=
      isClosed_Iic.inter ((((hX.diff hV).image hπ).isClosed).preimage (hp _ hx))
    have hbd : BddAbove L := ⟨1, fun r hr => hr.1⟩
    have hsup : sSup L ∈ L :=
      hL.csSup_mem ⟨0, mem_Iic.2 zero_le_one, y, ⟨hyX, hUV' y hyX hyU⟩, (hp₀ _ hx).symm⟩ hbd
    obtain ⟨w, ⟨hwX, hwV⟩, hπw⟩ := hsup.2
    have hwU : w ∈ U := (hUV hwX).resolve_right hwV
    obtain hlt | heq := lt_or_eq_of_le (mem_Iic.1 hsup.1)
    · obtain ⟨r, hr, z, ⟨hzX, hzU⟩, hπz⟩ := hpush _ hx _ hlt w hwX hπw U hU hwU
      exact absurd (le_csSup hbd ⟨mem_Iic.2 hr.2, z, ⟨hzX, hUV' z hzX hzU⟩, hπz⟩) (not_le.2 hr.1)
    · rw [heq, hp₁ _ hx] at hπw
      rwa [← hfib w hwX z₁ hz₁ hπw hπz₁]
  have h₁ : z₁ ∈ u := hreach u v hu hv hcov hsep hXu
  have h₂ : z₁ ∈ v := hreach v u hv hu (fun z hz => (hcov hz).symm)
    (fun z hz hzv hzu => hsep z hz hzu hzv) hXv
  exact hne ⟨z₁, hz₁, h₁, h₂⟩

/-- **Open near the image.** Let `f` be continuous and injective on the compact set `X`. For an
open `U` and `x₀ ∈ X ∩ U`, there is an open `V ∋ f x₀` such that every `x ∈ X` with `f x ∈ V`
lies in `U`: take for `V` the complement of the image of `X \ U`, a compact and so closed set. -/
theorem exists_isOpen_forall_mem_of_injOn {X : Set α} (hX : IsCompact X) {f : α → β}
    (hf : Continuous f) (hinj : InjOn f X) {U : Set α} (hU : IsOpen U) {x₀ : α} (hx₀ : x₀ ∈ X)
    (hxU : x₀ ∈ U) : ∃ V : Set β, IsOpen V ∧ f x₀ ∈ V ∧ ∀ x ∈ X, f x ∈ V → x ∈ U := by
  refine ⟨(f '' (X \ U))ᶜ, ((hX.diff hU).image hf).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, ⟨hxX, hxU'⟩, hfx⟩
    exact hxU' (by rwa [hinj hxX hx₀ hfx])
  · intro x hxX hxV
    by_contra hxU'
    exact hxV ⟨x, ⟨hxX, hxU'⟩, rfl⟩

end Singularity.Spectrum
