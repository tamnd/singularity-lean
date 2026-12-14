/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3TameClosedField
import Singularity.Valuation.T3TypeFourSplit
import Singularity.Valuation.T3SplitCoordinate

/-!
# Theorem A from its step of degree `p`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K3 of the proof tree, the reduction K3.R. It reduces Theorem A (Theorem 7.13.29 of Volume 9 of the handbook, the hypothesis `hA` of `T3TameClosureDescent.exists_generator`) to the claim (*) of its proof. The claim (*) is the statement `GeneratorStepStatement`. Steps 2 to 6 of the proof of Theorem 7.13.29 prove it. This file proves Step 0, Step 1 (the tower of Corollary 7.13.15 and the induction) and the last perturbation.

## Main results

* `Singularity.T3TypeFourTower.GeneratorStepStatement p Ω`: the claim (*) of the proof of Theorem 7.13.29. Let `k` be perfect and tame-closed, let `E ⊇ k` be closed, approximated and split over `k`, and let `t` be a split coordinate with `[E : cl k(t)] = p`. Then `E` is the closure of `k(T)` for some `T ∈ E`.
* `Singularity.T3TypeFourTower.isAlgApprox_topologicalClosure` and `isSplitOver_topologicalClosure`: the closure of an approximated (split) field is approximated (split).
* `Singularity.T3TypeFourTower.exists_isSplitAt_of_mem_adjoinClosure`: Step 0 of the proof of Theorem 7.13.29. If the closure of `k(T)` contains a coordinate `z`, then `T` is a split coordinate.
* `Singularity.T3TypeFourTower.finiteDimensional_topologicalClosure_of_coord`: the closure of `L` has a finite degree over the closure of `k(z)` for the coordinate `z` of `L`.
* `Singularity.T3TypeFourTower.exists_eq_adjoinClosure_of_step`: Step 1 of the proof of Theorem 7.13.29, the induction on the tower of Corollary 7.13.15.
* `Singularity.T3TypeFourTower.exists_generator_of_step`: Theorem A from the claim (*), in the shape of the hypothesis `hA`.
* `Singularity.T3TypeFourTower.typeFourGeneratorStatement_of_step`: `T3TypeFourSplit.TypeFourGeneratorStatement p` from the claim (*).

## The proof

The field `L` of Theorem A is not closed. Let `Lc` be its closure. Then `Lc` is closed, contains `k`, and is approximated and split over `k`, because each point of `Lc` has a near point in `L`.

Step 0. Let `T ∈ Lc` such that the closure of `k(T)` contains the coordinate `z` of `L`. Then `T` is not a limit of elements that are algebraic over `k`, because the closure of the algebraic closure of `k` is a closed field and `z` is not in it. So `T` is a coordinate of the closure of `k(T)`, and Lemma 7.4.38 (`T3SplitCoordinate.exists_isSplitAt`) gives a radius `D` with `IsSplitAt k T D`.

Step 1. The field `Lc` has a finite degree over `K₀ = cl k(z)`. Let `K = cl k(t)` with `z ∈ K` and `[Lc : K]` finite. The field `K` is closed and approximated over `k`, so it is tame-closed (Lemma 7.13.14, part 1). If `K ≠ Lc`, Corollary 7.13.15 gives `E₁` with `K ⊆ E₁ ⊆ Lc` and `[E₁ : K] = p`. The field `E₁` is closed, because it is finite over `K`. The claim (*) for `E₁` gives `T` with `E₁ = cl k(T)`, and `[Lc : E₁] < [Lc : K]`. Induction on the degree gives `T` with `Lc = cl k(T)`.

The last perturbation. Let `Lc = cl k(T)`, and let `D` be the radius of `T`. Take `t ∈ L` with `v (t - T) < D`. Lemmas 7.13.27 and 7.13.28 (`T3OrthogonalPerturb.finrank_adjoinClosure_eq_of_lt_dist`) give `[Lc : cl k(t)] = [Lc : cl k(T)] = 1`. So each element of `L` is a limit of elements of `k(t)`.

## The scope

* The claim (*) (`GeneratorStepStatement`) is a named hypothesis. Steps 2 to 6 of the proof of Theorem 7.13.29 prove it (box K3, chain A).
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.13: Lemma 7.13.14, Corollary 7.13.15, Lemmas 7.13.27 and 7.13.28 and Theorem 7.13.29. Section 7.4: Lemmas 7.4.36 and 7.4.38.
* The route C report, Part 1.
* [Tem3] M. Temkin, Stable modification of relative curves, J. Algebraic Geom. 19 (2010), Section 6.3, Theorem 6.3.1.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField Module

namespace Singularity

namespace T3TypeFourTower

open T3QuotedInputs T3PDegreeAtMostM T3SplitCoordinate

universe u

/-! ### The claim (*) -/

/-- **The claim (*) of the proof of Theorem 7.13.29** (Volume 9 of the handbook, Theorem A). Let `k` be perfect and tame-closed. Let `E ⊇ k` be closed, approximated by the algebraic closure of `k`, and split over `k`. Let `t` be a split coordinate over `k` with `cl k(t) ⊆ E` and `[E : cl k(t)] = p`. Then `E` is the closure of `k(T)` for some `T ∈ E`.

Steps 2 to 6 of the proof of Theorem 7.13.29 prove this claim: the equation of the step (Proposition 7.13.21), the normal form (Proposition 7.13.25), and the cases `a = 1` and `a = 0`. -/
def GeneratorStepStatement (p : ℕ) (Ω : Type*) [Field Ω] [Valued Ω ℝ≥0] : Prop :=
  ∀ (k E : Subfield Ω) (t : Ω) (D : ℝ≥0),
    (∀ a ∈ k, ∃ b ∈ k, b ^ p = a) →
    IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k →
    IsClosed (E : Set Ω) → k ≤ E →
    IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E →
    IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E →
    IsSplitAt k t D → adjoinClosure k t ≤ E →
    Subfield.relfinrank (adjoinClosure k t) E = p →
    ∃ T ∈ E, E ≤ adjoinClosure k T

/-! ### The closure of `L` -/

section Closure

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **The closure of an approximated field is approximated** (Volume 9, Definition 7.13.12, remark (R2), of the handbook). Let `x ≠ 0` be in the closure of `L`. Take `y ∈ L` with `v (x - y) < v x`. Then `v y = v x`, and an element `α` algebraic over `k` with `v (y - α) < v y` has `v (x - α) < v x`. -/
theorem isAlgApprox_topologicalClosure {k L : Subfield Ω}
    (h : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L) :
    IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L.topologicalClosure := by
  intro x hx hx0
  have hx' : x ∈ closure (L : Set Ω) := hx
  have hv0 : 0 < Valued.v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
  obtain ⟨y, hyL, hxy⟩ := mem_closure_iff_valuation.1 hx' _ hv0
  have hvy : Valued.v y = Valued.v x := Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvy
    exact hv0.ne' hvy.symm
  obtain ⟨α, hα, hyα⟩ := h y hyL hy0
  have hyα' : Valued.v (y - α) < Valued.v y := T3TypeFourSplit.valuationSubring_lt_iff.1 hyα
  refine ⟨α, hα, T3TypeFourSplit.valuationSubring_lt_iff.2 ?_⟩
  have hsum : x - α = (x - y) + (y - α) := by ring
  rw [hsum]
  exact Valuation.map_add_lt _ hxy (hyα'.trans_eq hvy)

/-- **The closure of a split field is split** (Volume 9, Section 7.4 of the handbook). Let `T` be in the closure of `L`, and let `α` be algebraic over `k` with `v (T - α) < v z`. Take `T' ∈ L` with `v (T - T') < v z`. Then `v (T' - α) < v z`, so some `c ∈ k` has `v (T' - c) < v z`, and then `v (T - c) < v z`. -/
theorem isSplitOver_topologicalClosure {k L : Subfield Ω}
    (h : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L) :
    IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k L.topologicalClosure := by
  intro T hT α hα z hTz
  have hT' : T ∈ closure (L : Set Ω) := hT
  have hTz' : Valued.v (T - α) < Valued.v z := T3TypeFourSplit.valuationSubring_lt_iff.1 hTz
  have hz0 : 0 < Valued.v z := lt_of_le_of_lt zero_le hTz'
  obtain ⟨T', hT'L, hTT'⟩ := mem_closure_iff_valuation.1 hT' _ hz0
  have h1 : Valued.v (T' - α) < Valued.v z :=
    valuation_sub_lt (by rwa [Valuation.map_sub_swap]) hTz'
  obtain ⟨c, hc, hT'c⟩ := h T' hT'L α hα z (T3TypeFourSplit.valuationSubring_lt_iff.2 h1)
  exact ⟨c, hc, T3TypeFourSplit.valuationSubring_lt_iff.2
    (valuation_sub_lt hTT' (T3TypeFourSplit.valuationSubring_lt_iff.1 hT'c))⟩

end Closure

/-! ### Step 0: a coordinate is split -/

section StepZero

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

omit [IsAlgClosed Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **A split coordinate gives a value that is not trivial.** Let `T` be a split coordinate over `l` at the radius `D`. Take `c₁, c₂, c₃ ∈ l` with `v (T - c₁) > v (T - c₂) > v (T - c₃) > D`. Then `v (c₂ - c₁) = v (T - c₁)` and `v (c₃ - c₂) = v (T - c₂)`. These two values are positive and different, so one of them is not `1`. -/
theorem exists_valuation_ne_of_isSplitAt {l : Subfield Ω} {T : Ω} {D : ℝ≥0}
    (hT : IsSplitAt l T D) : ∃ x ∈ l, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 := by
  obtain ⟨c₁, hc₁, -⟩ := hT.near (D + 1) (lt_add_one D)
  have d₁ := hT.far c₁ (isAlgebraic_of_mem hc₁)
  obtain ⟨c₂, hc₂, h₂⟩ := hT.near _ d₁
  have d₂ := hT.far c₂ (isAlgebraic_of_mem hc₂)
  obtain ⟨c₃, hc₃, h₃⟩ := hT.near _ d₂
  have e₁ : Valued.v (c₂ - c₁) = Valued.v (T - c₁) := by
    have hs : Valued.v (c₂ - T) = Valued.v (T - c₂) := Valuation.map_sub_swap _ _ _
    exact T3SplitCoordinate.valuation_sub_eq_of_lt (hs.trans_lt h₂)
  have e₂ : Valued.v (c₃ - c₂) = Valued.v (T - c₂) := by
    have hs : Valued.v (c₃ - T) = Valued.v (T - c₃) := Valuation.map_sub_swap _ _ _
    exact T3SplitCoordinate.valuation_sub_eq_of_lt (hs.trans_lt h₃)
  have p₁ : Valued.v (T - c₁) ≠ 0 := (hT.pos.trans d₁).ne'
  have p₂ : Valued.v (T - c₂) ≠ 0 := (hT.pos.trans d₂).ne'
  by_cases h1 : Valued.v (T - c₁) = 1
  · refine ⟨c₃ - c₂, sub_mem hc₃ hc₂, by rw [e₂]; exact p₂, ?_⟩
    rw [e₂]
    exact (h1 ▸ h₂).ne
  · exact ⟨c₂ - c₁, sub_mem hc₂ hc₁, by rw [e₁]; exact p₁, by rw [e₁]; exact h1⟩

/-- **Step 0 of the proof of Theorem 7.13.29** (Volume 9 of the handbook, with Lemmas 7.4.36 and 7.4.38). Let `E ⊇ k` be closed, approximated and split over `k`. Let `z` be an element that is not a limit of elements algebraic over `k`, and let `T ∈ E` with `z` in the closure of `k(T)`. Then `T` is a split coordinate over `k`.

The element `T` is not a limit of elements algebraic over `k`: else the closure of `k(T)` lies in the closure of the algebraic closure of `k`, which is a closed field, and `z` lies in it. So the closure of `k(T)` is one-dimensional of type 4 over `k` with the coordinate `T` and the empty set `G`, and Lemma 7.4.38 (`T3SplitCoordinate.exists_isSplitAt`) applies. -/
theorem exists_isSplitAt_of_mem_adjoinClosure {k E : Subfield Ω} (hkE : k ≤ E)
    (hEc : IsClosed (E : Set Ω))
    (happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E) {z T : Ω} (hTE : T ∈ E)
    (hz : ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} z)
    (hzT : z ∈ adjoinClosure k T) : ∃ D : ℝ≥0, IsSplitAt k T D := by
  have hTE' : adjoinClosure k T ≤ E := adjoinClosure_le hkE hTE hEc
  -- `T` is not a limit of elements that are algebraic over `k`.
  have hT : ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} T := by
    intro hlim
    apply hz
    set C : Subfield Ω := (algebraicClosure k Ω).toSubfield.topologicalClosure with hC
    have hset : {x | IsAlgebraic k x} = ((algebraicClosure k Ω).toSubfield : Set Ω) := by
      ext x
      exact mem_algebraicClosure_iff.symm
    have hkC : k ≤ C := fun x hx => Subfield.le_topologicalClosure _
      ((algebraicClosure k Ω).algebraMap_mem ⟨x, hx⟩)
    have hTC : T ∈ C := by
      rw [T3BaseChangeHR.isLimit_iff_mem_closure, hset] at hlim
      exact hlim
    have hzC : z ∈ C := adjoinClosure_le hkC hTC (Subfield.isClosed_topologicalClosure _) hzT
    rw [T3BaseChangeHR.isLimit_iff_mem_closure, hset]
    exact hzC
  -- The closure of `k(T)` is one-dimensional of type 4 over `k`, with the coordinate `T`.
  have h4 : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k (adjoinClosure k T) :=
    ⟨le_adjoinClosure k T, ⟨T, mem_adjoinClosure k T, hT, ∅, by simp, fun y hy =>
      Subfield.subset_closure (Or.inr (T3BaseChangeHR.isLimit_iff_mem_closure.2 hy))⟩,
      T3TameClosedField.isAlgApprox_of_le happrox hTE'⟩
  have hcoord : (adjoinClosure k T : Set Ω) ⊆ closure (k⟮T⟯ : Set Ω) := by
    have hle : Subfield.closure (insert T (k : Set Ω)) ≤ (k⟮T⟯).toSubfield :=
      Subfield.closure_le.2 (Set.insert_subset (mem_adjoin_simple_self k T)
        fun x hx => (k⟮T⟯).algebraMap_mem ⟨x, hx⟩)
    exact closure_mono hle
  exact exists_isSplitAt h4 (fun x hx => hs x (hTE' hx)) (mem_adjoinClosure k T) hcoord

end StepZero

/-! ### Step 1: the tower -/

section Tower

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω]

omit [IsAlgClosed Ω] in
/-- **The closure of `L` has a finite degree over the closure of `k(z)`** for the coordinate `z` of `L` (Volume 9, Definition 7.13.2 and fact (F1) of Section 7.13 of the handbook). The finite set `G` of the coordinate is algebraic over `M = cl k(z)`. The field `M(G)` is finite over `M`, so it is closed by (F1) (`T3TameClosureDescent.isClosed_of_finiteDimensional`). It contains `L`, so it contains the closure of `L`. This is the proof of `T3TypeFourSplit.finiteDimensional_of_coord` for a field `L` that is not closed. -/
theorem finiteDimensional_topologicalClosure_of_coord {k L : Subfield Ω}
    (hkv : ∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) {z : Ω}
    (hzL : adjoinClosure k z ≤ L.topologicalClosure) {G : Finset Ω}
    (hG : ∀ g ∈ G, g ∈ L ∧ ∃ f : Polynomial Ω, f ≠ 0 ∧
      (∀ i, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert z (k : Set Ω))) (f.coeff i)) ∧ f.eval g = 0)
    (hLG : ∀ y ∈ L, y ∈ Subfield.closure ((G : Set Ω) ∪
      {x | IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert z (k : Set Ω))) x})) :
    FiniteDimensional (adjoinClosure k z) (Subfield.extendScalars hzL) := by
  set Mz := adjoinClosure k z with hMz
  have hmem : ∀ x, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (k : Set Ω))) x → x ∈ Mz := fun x hx =>
    T3BaseChangeHR.isLimit_iff_mem_closure.1 hx
  have hGint : ∀ g ∈ (G : Set Ω), IsIntegral Mz g := fun g hg => by
    obtain ⟨-, f, hf0, hfc, hfg⟩ := hG g hg
    have hlift : f ∈ Polynomial.lifts (algebraMap Mz Ω) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      exact fun n => ⟨⟨_, hmem _ (hfc n)⟩, rfl⟩
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts f).1 hlift
    refine IsAlgebraic.isIntegral ⟨q, ?_, ?_⟩
    · rintro rfl
      exact hf0 (by rw [← hq, Polynomial.map_zero])
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq, hfg]
  let E : IntermediateField Mz Ω := IntermediateField.adjoin Mz (G : Set Ω)
  have : FiniteDimensional Mz E := IntermediateField.finiteDimensional_adjoin hGint
  have hle : L ≤ E.toSubfield := fun ω hω => by
    have h2 : Subfield.closure ((G : Set Ω) ∪ {x | IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (Subfield.closure (insert z (k : Set Ω))) x}) ≤ E.toSubfield := by
      rw [Subfield.closure_le]
      rintro x (hx | hx)
      · exact IntermediateField.subset_adjoin Mz _ hx
      · exact E.algebraMap_mem ⟨x, hmem x hx⟩
    exact h2 (hLG ω hω)
  have hME : Mz ≤ E.toSubfield := fun a ha => E.algebraMap_mem ⟨a, ha⟩
  have hext : Subfield.extendScalars hME = E := IntermediateField.ext fun _ => Iff.rfl
  have : FiniteDimensional Mz (Subfield.extendScalars hME) := by
    rw [hext]
    infer_instance
  have hMv : ∃ a ∈ Mz, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 := by
    obtain ⟨a, ha, h⟩ := hkv
    exact ⟨a, le_adjoinClosure k z ha, h⟩
  have hEc : IsClosed (E.toSubfield : Set Ω) :=
    T3TameClosureDescent.isClosed_of_finiteDimensional hME (isClosed_adjoinClosure k z) hMv
  have hLE : L.topologicalClosure ≤ E.toSubfield := Subfield.topologicalClosure_minimal L hle hEc
  obtain ⟨x, -, hx⟩ := T3OrthogonalPerturb.exists_span_of_finiteDimensional E
  exact (T3OrthogonalPerturb.finiteDimensional_of_subset_span hzL x fun ω hω => hx ω (hLE hω)).1

variable (p : ℕ) [Fact p.Prime] [CharP Ω p]

/-- **Step 1 of the proof of Theorem 7.13.29** (Volume 9 of the handbook, with Lemma 7.13.14, part 1, and Corollary 7.13.15). Assume the claim (*) (`GeneratorStepStatement`). Let `k` be perfect and tame-closed, with a valuation that is not trivial on `k`. Let `E ⊇ k` be closed, approximated and split over `k`, and let `z` be an element that is not a limit of elements algebraic over `k`. Let `t ∈ E` with `z` in `K = cl k(t)` and `[E : K]` finite. Then `E` is the closure of `k(T)` for some `T ∈ E`.

The proof is an induction on `[E : K]`. If `K ≠ E`, the field `K` is tame-closed by Lemma 7.13.14, part 1 (`T3TameClosedField.isTameClosed_of_isAlgApprox`), and Corollary 7.13.15 (`T3TameClosedField.exists_le_relfinrank_eq`) gives `E₁` with `K ⊆ E₁ ⊆ E` and `[E₁ : K] = p`. The field `E₁` is closed by (F1). Step 0 makes `t` a split coordinate, and the claim (*) gives `T` with `E₁ = cl k(T)`. Then `[E : E₁] = [E : K] / p`. -/
theorem exists_eq_adjoinClosure_of_step (hstep : GeneratorStepStatement p Ω) {k E : Subfield Ω}
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a)
    (hkt : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hkv : ∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) (hkE : k ≤ E) (hEc : IsClosed (E : Set Ω))
    (happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E) {z : Ω}
    (hz : ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring {x | IsAlgebraic k x} z)
    {t : Ω} (htE : t ∈ E) (hzt : z ∈ adjoinClosure k t)
    (hfin : Subfield.relfinrank (adjoinClosure k t) E ≠ 0) :
    ∃ T ∈ E, E = adjoinClosure k T := by
  obtain ⟨N, hN⟩ : ∃ N, Subfield.relfinrank (adjoinClosure k t) E = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing t with
  | _ N ih =>
    set K := adjoinClosure k t with hK
    have hKE : K ≤ E := adjoinClosure_le hkE htE hEc
    by_cases hEK : E ≤ K
    · exact ⟨t, htE, le_antisymm hEK hKE⟩
    have hint : ∀ x ∈ E, IsIntegral K x := by
      rw [Subfield.relfinrank_eq_finrank_of_le hKE] at hfin
      have : FiniteDimensional K (Subfield.extendScalars hKE) :=
        Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
      intro x hx
      exact (IsIntegral.of_finite K (⟨x, hx⟩ : Subfield.extendScalars hKE)).map
        (IntermediateField.val _)
    have hKc : IsClosed (K : Set Ω) := isClosed_adjoinClosure k t
    have hKv : ∃ a ∈ K, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 := by
      obtain ⟨a, ha, h⟩ := hkv
      exact ⟨a, le_adjoinClosure k t ha, h⟩
    have hH := T3ClosurePDegree.isHenselianIn_of_isClosed hKc hKv
    have hKt := T3TameClosedField.isTameClosed_of_isAlgApprox hkt (le_adjoinClosure k t)
      (T3TameClosedField.isAlgApprox_of_le happrox hKE) hH
    -- Corollary 7.13.15: a step `E₁` of degree `p`.
    obtain ⟨E₁, hKE₁, hE₁E, hp₁⟩ := T3TameClosedField.exists_le_relfinrank_eq (p := p) hKt hH hKE hint hEK
    have hp0 : Subfield.relfinrank K E₁ ≠ 0 := by
      rw [hp₁]
      exact (Fact.out : p.Prime).ne_zero
    have : FiniteDimensional K (Subfield.extendScalars hKE₁) := by
      rw [Subfield.relfinrank_eq_finrank_of_le hKE₁] at hp0
      exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hp0)
    have hE₁c : IsClosed (E₁ : Set Ω) :=
      T3TameClosureDescent.isClosed_of_finiteDimensional hKE₁ hKc hKv
    have hkE₁ : k ≤ E₁ := (le_adjoinClosure k t).trans hKE₁
    -- Step 0 and the claim (*).
    obtain ⟨D, hD⟩ := exists_isSplitAt_of_mem_adjoinClosure hkE hEc happrox hs htE hz hzt
    obtain ⟨T, hTE₁, hE₁T⟩ := hstep k E₁ t D hkp hkt hE₁c hkE₁
      (T3TameClosedField.isAlgApprox_of_le happrox hE₁E) (fun x hx => hs x (hE₁E hx)) hD hKE₁ hp₁
    have hTeq : adjoinClosure k T = E₁ := le_antisymm (adjoinClosure_le hkE₁ hTE₁ hE₁c) hE₁T
    -- The degree goes down.
    have hmul := Subfield.relfinrank_mul_relfinrank hKE₁ hE₁E
    rw [hp₁, hN] at hmul
    have hne : Subfield.relfinrank E₁ E ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      exact hfin (hN.trans hmul.symm)
    have hlt : Subfield.relfinrank E₁ E < N := by
      rw [← hmul]
      exact lt_mul_left (Nat.pos_of_ne_zero hne) (Fact.out : p.Prime).one_lt
    have hzT : z ∈ adjoinClosure k T := by
      rw [hTeq]
      exact hKE₁ hzt
    have hneT : Subfield.relfinrank (adjoinClosure k T) E ≠ 0 := by
      rw [hTeq]
      exact hne
    exact ih _ hlt (hE₁E hTE₁) hzT hneT (by rw [hTeq])

/-- **Theorem A from the claim (*)** (Volume 9, Theorem 7.13.29 of the handbook, [Tem3, Theorem 6.3.1(i)] in the type 4 case). Assume the claim (*) (`GeneratorStepStatement`). Let `k'` be closed, perfect and tame-closed. Let `L` be one-dimensional of type 4 over `k'` and split over `k'`. Then each element of `L` is a limit of elements of `k'(t)` for some `t ∈ L`.

This is the hypothesis `hA` of `T3TameClosureDescent.exists_generator`. Let `Lc` be the closure of `L`, and let `z` be the coordinate of `L`. Step 0 makes `z` a split coordinate, so the valuation is not trivial on `k'`. The field `Lc` is finite over `cl k'(z)` (`finiteDimensional_topologicalClosure_of_coord`), and Step 1 (`exists_eq_adjoinClosure_of_step`) gives `T ∈ Lc` with `Lc = cl k'(T)`. Let `D` be the radius of `T`, and take `t ∈ L` with `v (t - T) < D`. By Lemmas 7.13.27 and 7.13.28 (`T3OrthogonalPerturb.finrank_adjoinClosure_eq_of_lt_dist`), `[Lc : cl k'(t)] = [Lc : cl k'(T)] = 1`, so `Lc = cl k'(t)`. The proof does not use the hypothesis that `k'` is closed, but the hypothesis stays, so that the statement has the shape of `hA`. -/
theorem exists_generator_of_step (hstep : GeneratorStepStatement p Ω) (k' L : Subfield Ω)
    (_hkc : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k')
    (hkp : ∀ a ∈ k', ∃ b ∈ k', b ^ p = a)
    (hkt : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k')
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L) :
    ∃ t ∈ L, ∀ y ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert t (k' : Set Ω))) y := by
  obtain ⟨z, hzL, hz, G, hG, hLG⟩ := hT.coord
  set Lc := L.topologicalClosure with hLc
  have hLcc : IsClosed (Lc : Set Ω) := Subfield.isClosed_topologicalClosure L
  have hLLc : L ≤ Lc := Subfield.le_topologicalClosure L
  have hkLc : k' ≤ Lc := hT.le.trans hLLc
  have happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' Lc :=
    isAlgApprox_topologicalClosure hT.approx
  have hsc : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' Lc :=
    isSplitOver_topologicalClosure hs
  have hzLc : z ∈ Lc := hLLc hzL
  -- Step 0 for `z`: the valuation is not trivial on `k'`.
  obtain ⟨D₀, hD₀⟩ :=
    exists_isSplitAt_of_mem_adjoinClosure hkLc hLcc happrox hsc hzLc hz (mem_adjoinClosure k' z)
  have hkv := exists_valuation_ne_of_isSplitAt hD₀
  -- `Lc` is finite over `cl k'(z)`.
  have hzLc' : adjoinClosure k' z ≤ Lc := adjoinClosure_le hkLc hzLc hLcc
  have hfin := finiteDimensional_topologicalClosure_of_coord hkv hzLc' hG hLG
  have hfin0 : Subfield.relfinrank (adjoinClosure k' z) Lc ≠ 0 := by
    rw [Subfield.relfinrank_eq_finrank_of_le hzLc']
    exact Module.finrank_pos.ne'
  -- Step 1: `Lc = cl k'(T)`.
  obtain ⟨T, hTLc, hLcT⟩ := exists_eq_adjoinClosure_of_step p hstep hkp hkt hkv hkLc hLcc happrox
    hsc hz hzLc (mem_adjoinClosure k' z) hfin0
  -- The last perturbation.
  obtain ⟨D, hD⟩ :=
    exists_isSplitAt_of_mem_adjoinClosure hkLc hLcc happrox hsc hTLc hz (by rw [← hLcT]; exact hzLc)
  have hTLc' : adjoinClosure k' T ≤ Lc := hLcT.symm.le
  obtain ⟨t, htL, hTt⟩ := mem_closure_iff_valuation.1 (show T ∈ closure (L : Set Ω) from hTLc) D hD.pos
  have htT : Valued.v (t - T) < D := by rwa [Valuation.map_sub_swap]
  have htLc : adjoinClosure k' t ≤ Lc := adjoinClosure_le hkLc (hLLc htL) hLcc
  have hone : finrank (adjoinClosure k' T) (Subfield.extendScalars hTLc') = 1 := by
    rw [← Subfield.relfinrank_eq_finrank_of_le hTLc']
    exact Subfield.relfinrank_eq_one_iff.2 hLcT.le
  have : FiniteDimensional (adjoinClosure k' T) (Subfield.extendScalars hTLc') :=
    Module.finite_of_finrank_pos (by rw [hone]; exact one_pos)
  obtain ⟨-, hrank⟩ := T3OrthogonalPerturb.finrank_adjoinClosure_eq_of_lt_dist hkv hD.pos
    (fun γ hγ => (hD.far γ hγ).le) htT hTLc' htLc
  rw [hone, ← Subfield.relfinrank_eq_finrank_of_le htLc] at hrank
  have hLct : Lc ≤ adjoinClosure k' t := Subfield.relfinrank_eq_one_iff.1 hrank
  exact ⟨t, htL, fun y hy => T3BaseChangeHR.isLimit_iff_mem_closure.2 (hLct (hLLc hy))⟩

end Tower

/-! ### The statement `TypeFourGeneratorStatement` -/

/-- **Theorem A from the claim (*)** (Volume 9, Theorem 7.13.29 of the handbook), in the form `T3TypeFourSplit.TypeFourGeneratorStatement p`. If the claim (*) (`GeneratorStepStatement p Ω`) holds for each complete algebraically closed valued field `Ω` of characteristic `p` with a valuation that is not trivial, then the statement `TypeFourGeneratorStatement p` (the hypothesis `hA`) holds. -/
theorem typeFourGeneratorStatement_of_step {p : ℕ}
    (hstep : p.Prime → ∀ (Ω : Type u) [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
      [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] [CharP Ω p],
      GeneratorStepStatement p Ω) :
    T3TypeFourSplit.TypeFourGeneratorStatement.{u} p := by
  intro hp Ω _ _ _ _ _ _ k' L hkc hkp hkt hT hs
  have : Fact p.Prime := ⟨hp⟩
  exact exists_generator_of_step p (hstep hp Ω) k' L hkc hkp hkt hT hs

end T3TypeFourTower

end Singularity
