/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.HensCharts.Eventually
import Singularity.Monomialization.Chart.ProductChart

/-!
# Coefficients in the rings of product charts far enough up

Let `K` be a function field in `Ω` with local monomialization, `C` a monomial chart of `K` and `a` a Gauss tuple of radius `1` over `K`. Every `f ∈ K(a)` with `|f| ≤ 1` lies in the ring of the product chart of `C'` and `a` for every monomial chart `C'` of `K` far enough up over `C` (`Tower.eventuallyDom_mem_productChart_ring`). The ring of a product chart is not Hensel closed, but it is a local ring of an affine model, so its elements of absolute value `1` are units, which is all the Gauss normalization uses.

A finite family of properties that each hold far enough up holds jointly far enough up, provided any two monomial charts have a common dominating monomial chart (`Tower.EventuallyDom.forall_fintype`).

## Main results

* `Tower.eventuallyDom_mem_productChart_ring`: an element of `K(a)` of absolute value at most `1` lies in the ring of the product chart far enough up.
* `Tower.EventuallyDom.forall_fintype`: a finite conjunction of properties that hold far enough up.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Finset

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- Let `a` be a Gauss tuple of radius `1` over `K`, where `K` has LM, and `C` a monomial chart of `K`. Every `f ∈ K(a)` with `|f| ≤ 1` lies in the ring of the product chart of `C'` and `a` for every monomial chart `C'` of `K` far enough up over `C`. The Gauss normalization puts `f` in every subring that contains the `a_i`, a finite set `X ⊆ K` of elements of absolute value at most `1`, and the inverses of its elements of absolute value `1`. Far enough up, `X` lies in the ring of `C'`, hence in that of the product chart, which is a local ring and contains the `a_i`. -/
theorem eventuallyDom_mem_productChart_ring {K : IntermediateField k (HahnSeries ℝ κ)}
    (hK : HasLM K) (hC : IsMonomialChart K C) {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    (ha : IsGaussTuple K a fun _ => 1) {f : HahnSeries ℝ κ} (hf : f ∈ adjoinTuple K a)
    (hf1 : absVal f ≤ 1) :
    EventuallyDom K C fun C' => f ∈ (Monomialization.productChart C' a).ring := by
  obtain ⟨X, hX, hS⟩ := exists_finset_forall_mem_of_mem_adjoinTuple ha hf hf1
  refine (eventuallyDom_forall_mem_ring hK hC X hX).mono fun C' _ hXC' => ?_
  exact hS (Monomialization.productChart C' a).ring.toSubring
    (fun s hs hs1 => Monomialization.inv_mem_localRing hs hs1)
    (fun i => Monomialization.mem_localRing_of_mem (Monomialization.mem_productChart_model i))
    fun x hx => Monomialization.ring_le_productChart (hXC' x hx)

/-- If any two monomial charts of `L` have a common dominating monomial chart, a finite family of properties that each hold for every monomial chart far enough up over a monomial chart `C` holds jointly far enough up over `C`. Induction on the finite set of indices, with `EventuallyDom.and` at each step. -/
theorem EventuallyDom.forall_fintype
    (hdir : ∀ C₁ C₂ : Chart k κ, IsMonomialChart L C₁ → IsMonomialChart L C₂ →
      ∃ C', IsMonomialChart L C' ∧ C'.Dominates C₁ ∧ C'.Dominates C₂)
    (hC : IsMonomialChart L C) {ι : Type*} [Fintype ι] {P : ι → Chart k κ → Prop}
    (h : ∀ i, EventuallyDom L C (P i)) :
    EventuallyDom L C fun C' => ∀ i, P i C' := by
  classical
  suffices H : ∀ s : Finset ι, EventuallyDom L C fun C' => ∀ i ∈ s, P i C' from
    (H univ).mono fun C' _ hC' i => hC' i (mem_univ i)
  intro s
  induction s using Finset.induction_on with
  | empty => exact EventuallyDom.of_forall hC fun C' _ i hi => absurd hi (notMem_empty i)
  | insert j s _ ih =>
    refine (EventuallyDom.and hdir (h j) ih).mono fun C' _ hC' i hi => ?_
    rcases mem_insert.1 hi with rfl | hi
    · exact hC'.1
    · exact hC'.2 i hi

end Singularity.Charts.Tower
