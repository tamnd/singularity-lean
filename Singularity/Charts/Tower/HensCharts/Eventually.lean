/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.Defs
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Proof.CorankZeroStable
import Singularity.Charts.Proof.NearLift

/-!
# The henselization of `K(b)` lies in the rings `H(C', b)` far enough up

Let `K` be a function field in `Ω` with local monomialization, `C` a monomial chart of `K` and `b` a Gauss tuple of radius `1` over `K`. Every element `z` of the henselization of `K(b)` with `|z| ≤ 1` lies in `H(C', b)` for every monomial chart `C'` of `K` far enough up over `C` (`Tower.memChartHenselEventually`).

The argument has three steps, none of which looks at the chart `C` beyond its ring.

1. The henselization is finitary (`Charts.exists_finset_of_mem_henselization`): `z` lies in every Hensel closed ring that contains a finite set `T ⊆ K(b)` of elements of absolute value at most `1`.
2. Each `t ∈ T` lies in every Hensel closed ring that contains the `b_i` and a finite set of elements of `K` of absolute value at most `1` (`Charts.exists_finset_forall_mem_of_mem_adjoinTuple`, the Gauss normalization). Together these give one finite set `X ⊆ K` (`Tower.exists_finset_forall_mem_of_mem_henselization`).
3. Local monomialization gives a monomial chart `C₀` of `K` dominating `C` in which every non-zero `x ∈ X` is an adapted monomial (`Charts.IsMonomialChart.exists_dominates_of_hasLM`), so `X` lies in the ring of `C₀`, and hence in the ring of every chart that dominates `C₀` (`Tower.eventuallyDom_forall_mem_ring`). The ring `H(C', b)` is Hensel closed and contains that ring and the `b_i`, so it contains `z`.

## Main results

* `Tower.MemChartHenselEventually`: the statement, under the standing hypotheses.
* `Tower.exists_finset_forall_mem_of_mem_henselization`: steps 1 and 2.
* `Tower.eventuallyDom_forall_mem_ring`: step 3.
* `Tower.memChartHenselEventually`: the proof.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Finset

universe u

namespace Singularity.Charts.Tower

/-- Every element `z` of absolute value at most `1` of the henselization of `K(b)`, for a function field `K` with local monomialization and a Gauss tuple `b` of radius `1` over `K`, lies in `H(C', b)` for every monomial chart `C'` of `K` far enough up over a monomial chart `C` of `K`. -/
def MemChartHenselEventually : Prop :=
  Bridge.StandingHypotheses.{u} fun k κ _ =>
    ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K → HasLM K →
      ∀ C : Chart k κ, IsMonomialChart K C →
        ∀ (N : ℕ) (b : Fin N → HahnSeries ℝ κ), IsGaussTuple K b 1 →
          ∀ z ∈ henselization (adjoinTuple K b), absVal z ≤ 1 →
            EventuallyDom K C fun C' => z ∈ chartHensel C' b

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- Steps 1 and 2. Let `b` be a Gauss tuple of radius `1` over `K`. Every `z` of the henselization of `K(b)` with `|z| ≤ 1` lies in each Hensel closed subring of `Ω` that contains the `b_i` and a finite set `X ⊆ K` of elements of absolute value at most `1`, which depends only on `z`. -/
theorem exists_finset_forall_mem_of_mem_henselization {N : ℕ} {b : Fin N → HahnSeries ℝ κ}
    (hb : IsGaussTuple K b fun _ => 1) {z : HahnSeries ℝ κ}
    (hz : z ∈ henselization (adjoinTuple K b)) (hz1 : absVal z ≤ 1) :
    ∃ X : Finset (HahnSeries ℝ κ), (∀ x ∈ X, x ∈ K ∧ absVal x ≤ 1) ∧
      ∀ S : Subring (HahnSeries ℝ κ), IsHenselClosed S → (∀ i, b i ∈ S) → (∀ x ∈ X, x ∈ S) →
        z ∈ S := by
  classical
  obtain ⟨T, hT, hTS⟩ := exists_finset_of_mem_henselization hz hz1
  have h := fun t (ht : t ∈ T) =>
    exists_finset_forall_mem_of_mem_adjoinTuple hb (hT t ht).1 (hT t ht).2
  choose! Y hY hYS using h
  refine ⟨T.biUnion Y, fun x hx => ?_, fun S hS hbS hXS => hTS S hS fun t ht =>
    hYS t ht S hS.1 hbS fun x hx => hXS x (mem_biUnion.2 ⟨t, ht, hx⟩)⟩
  obtain ⟨t, ht, hx⟩ := mem_biUnion.1 hx
  exact hY t ht x hx

/-- Step 3. If `K` has LM, a finite set `X ⊆ K` of elements of absolute value at most `1` lies in the ring of every monomial chart of `K` far enough up over a monomial chart `C`. Local monomialization makes the non-zero elements of `X` adapted monomials of a monomial chart `C₀` that dominates `C`; an adapted monomial of absolute value at most `1` lies in the ring, and the ring of `C₀` lies in the ring of every chart that dominates `C₀`. -/
theorem eventuallyDom_forall_mem_ring (hK : HasLM K) (hC : IsMonomialChart K C)
    (X : Finset (HahnSeries ℝ κ)) (hX : ∀ x ∈ X, x ∈ K ∧ absVal x ≤ 1) :
    EventuallyDom K C fun C' => ∀ x ∈ X, x ∈ C'.ring := by
  classical
  obtain ⟨C₀, h₀, hd, had⟩ := hC.exists_dominates_of_hasLM hK (X.filter (· ≠ 0)) fun x hx =>
    ⟨(hX x (mem_filter.1 hx).1).1, (mem_filter.1 hx).2⟩
  refine ⟨C₀, h₀, hd, fun C' _ hd' x hx => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem _
  exact hd'.1.1 ((had x (mem_filter.2 ⟨hx, hx0⟩)).2.1 (hX x hx).2)

/-- Every element of absolute value at most `1` of the henselization of `K(b)` lies in `H(C', b)` for every monomial chart `C'` far enough up over a monomial chart `C`, when `K` has LM and `b` is a Gauss tuple of radius `1` over `K`. The finite set `X ⊆ K` of `exists_finset_forall_mem_of_mem_henselization` lies in the ring of `C'` far enough up (`eventuallyDom_forall_mem_ring`), and `H(C', b)` is a Hensel closed ring that contains the ring of `C'` and the `b_i`. -/
theorem memChartHenselEventually : MemChartHenselEventually.{u} := by
  intro k κ p _ _ _ _ _ _ _ _ K _ hK C hC N b hb z hz hz1
  obtain ⟨X, hX, hXS⟩ := exists_finset_forall_mem_of_mem_henselization hb hz hz1
  refine (eventuallyDom_forall_mem_ring hK hC X hX).mono fun C' _ hR => ?_
  set D := Subring.closure ((C'.ring : Set (HahnSeries ℝ κ)) ∪ Set.range b)
  have hDH : ∀ x ∈ (C'.ring : Set (HahnSeries ℝ κ)) ∪ Set.range b, x ∈ hensClosure D :=
    fun x hx => le_hensClosure D (Subring.subset_closure hx)
  exact hXS _ (isHenselClosed_hensClosure D) (fun i => hDH _ (Or.inr ⟨i, rfl⟩))
    fun x hx => hDH _ (Or.inl (hR x hx))

end Singularity.Charts.Tower
