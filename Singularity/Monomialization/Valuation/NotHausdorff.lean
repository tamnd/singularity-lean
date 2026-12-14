/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.ZariskiRiemann

/-!
# The Zariski-Riemann space is not Hausdorff

This file proves Proposition 2.2.1 of Volume 10 of the handbook. Let `𝒪₂ ⊊ 𝒪₁` be two points of the Zariski-Riemann space `ZR(K/k)` (Definition 2.1.2, here `Singularity.ZariskiRiemann k K`). Then every open set that contains `𝒪₂` contains `𝒪₁`, so `ZR(K/k)` is not Hausdorff.

The proof is the one of the book. An open set `U ∋ 𝒪₂` contains a basic open set `U(a_1, …, a_m) ∋ 𝒪₂`, so `a_1, …, a_m ∈ 𝒪₂ ⊆ 𝒪₁` and `𝒪₁ ∈ U`. In the language of topology, `𝒪₁` specializes to `𝒪₂`, and in a Hausdorff space two points with this property are equal.

## Main results

* `Singularity.ZariskiRiemann.mem_of_le_of_mem_isOpen`: Proposition 2.2.1, first claim. Every open set that contains `W` contains every `V ⊇ W`.
* `Singularity.ZariskiRiemann.specializes_of_le`: if `W ⊆ V`, then `V` specializes to `W`.
* `Singularity.ZariskiRiemann.not_t2Space_of_lt`: Proposition 2.2.1, second claim. If `W ⊊ V`, then `ZR(K/A)` is not Hausdorff.

The statements hold for `ZR(K/A)` over any ring `A` with an algebra map to `K`. The case of the book is `A = k`.
-/

namespace Singularity.ZariskiRiemann

variable {A : Type*} {K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- **Open sets of the Zariski-Riemann space** (Proposition 2.2.1 of Volume 10, first claim). Let `W ⊆ V` be two points of `ZR(K/A)`. Then every open set `U` that contains `W` contains `V`: a basic open set `U(F)` with `W ∈ U(F) ⊆ U` has `F ⊆ W ⊆ V`. -/
theorem mem_of_le_of_mem_isOpen {U : Set (ZariskiRiemann A K)} (hU : IsOpen U)
    {V W : ZariskiRiemann A K} (h : W.toValuationSubring ≤ V.toValuationSubring) (hW : W ∈ U) :
    V ∈ U := by
  obtain ⟨_, ⟨F, rfl⟩, hWF, hFU⟩ := isTopologicalBasis_basicOpen.exists_subset_of_mem_open hW hU
  exact hFU (mem_basicOpen.2 fun x hx => h (mem_basicOpen.1 hWF x hx))

/-- If `W ⊆ V` in `ZR(K/A)`, then `V` specializes to `W`. -/
theorem specializes_of_le {V W : ZariskiRiemann A K}
    (h : W.toValuationSubring ≤ V.toValuationSubring) : V ⤳ W :=
  specializes_iff_forall_open.2 fun _ hU hW => mem_of_le_of_mem_isOpen hU h hW

/-- **The Zariski-Riemann space is not Hausdorff** (Proposition 2.2.1 of Volume 10, second claim). If `ZR(K/A)` has two points `W ⊊ V`, then it is not Hausdorff. -/
theorem not_t2Space_of_lt {V W : ZariskiRiemann A K}
    (h : W.toValuationSubring < V.toValuationSubring) : ¬ T2Space (ZariskiRiemann A K) :=
  fun _ => h.ne (congrArg toValuationSubring (specializes_of_le h.le).eq.symm)

end Singularity.ZariskiRiemann
