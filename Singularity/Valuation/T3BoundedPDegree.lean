/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3BoundedPIndependent
import Singularity.Valuation.T3PBasisClosure

/-!
# An analytic bound gives `d = m + 1`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree. It proves the first part of Theorem 7.2.15 of Volume 9 of the handbook (Theorem 6.8.12): if the family `ζ = (ζ_0, ..., ζ_m)` has an analytic bound, then `d = m + 1`. The other part, `d = m + 1` gives an analytic bound, is `T3DistanceBound.exists_isAnalyticBound`.

## Main results

* `Singularity.T3BoundedPDegree.exists_mem_of_isIntegral`: the valuation of `E = k(ζ)` is not trivial, because `F` is algebraic over `E` and the valuation of `F` is not trivial.
* `Singularity.T3BoundedPDegree.topologicalClosure_eq_closure_union`: the completion `F̂` of `F = k(x)` is the field `Ê(x)`.
* `Singularity.T3BoundedPDegree.pDegree_closure_eq_of_isAnalyticBound`: Theorem 7.2.15, the first part. If `ζ` has an analytic bound, then `[F̂ : F̂^p] = p ^ (m + 1)`.

## The proof

Let `F = k(x)` with `x = (x_1, ..., x_r)`, and let `F` be algebraic over `E = k(ζ)`. If the valuation were trivial on `E`, then the values of the elements of `F` would be at most `1` (`T3PBasisClosure.valuation_le_one_of_isIntegral`), and so the valuation of `F` would be trivial. So the valuation of `E` is not trivial.

Each `x_j` is integral over `E`, so the field `Ê(x)` is finite over the closed field `Ê`. By fact (F1) (`T3PBasisClosure.isClosed_closure_union`) it is closed. It contains `F`, and it lies in `F̂`, because `ζ_j ∈ F̂`. So `F̂ = Ê(x)`, and `F̂` is finite over `Ê`. Lemma 6.2.1 (`T3ClosurePDegree.pDegree_eq_of_relfinrank_ne_zero`) gives `[F̂ : F̂^p] = [Ê : Ê^p]`, and Proposition 7.2.14 (`T3BoundedPIndependent.pDegree_closure_eq_of_isAnalyticBound`) gives `[Ê : Ê^p] = p ^ (m + 1)`.

## The scope

* The field `F` is `k(x)` for a finite family `x` of elements of `Ω`. The handbook asks that `ζ` lies in `F^h`. Here `ζ_j` lies in the closure `F̂` of `F`, and `F` is algebraic over `k(ζ)`. These are the hypotheses of `T3DistanceBound.exists_isAnalyticBound`.
* The hypothesis `ringKrullDim W = 1` says that the valuation has rank one. It is a hypothesis of Theorem 3.52.6 in `T3PerturbGenerators`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 7.2: Theorem 7.2.15 (Theorem 6.8.12) and Proposition 7.2.14 (Proposition 6.8.11).
-/

open scoped NNReal

open Singularity.T3CompletionDegree Singularity.T3AxSenTate Singularity.T3ClosurePDegree
  Singularity.T3QuotedInputs

namespace Singularity

namespace T3BoundedPDegree

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **The valuation of `E` is not trivial** (Volume 9, the proof of Theorem 7.2.15 of the handbook, which is Theorem 6.8.12). Let each element of `F` be integral over a subfield `E`, and let the valuation of `F` be not trivial. Then the valuation of `E` is not trivial. -/
theorem exists_mem_of_isIntegral {E F : Subfield Ω} (hFE : ∀ y ∈ F, IsIntegral E y)
    (hFv : ∃ y ∈ F, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1) :
    ∃ y ∈ E, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1 := by
  by_contra! h
  have hE1 : ∀ a ∈ E, Valued.v a ≤ 1 := by
    intro a ha
    by_cases h0 : Valued.v a = 0
    · rw [h0]
      exact zero_le_one
    · exact (h a ha h0).le
  obtain ⟨y, hy, hy1⟩ := exists_one_lt_of_nontrivial hFv
  exact absurd (T3PBasisClosure.valuation_le_one_of_isIntegral Valued.v hE1 (hFE y hy))
    (not_le.mpr hy1)

variable [CompleteSpace Ω]

/-- **The completion of `F` is finite over the completion of `E`** (Volume 9, the proof of Theorem 7.2.15 of the handbook, which is Theorem 6.8.12). Let `F = k(x)`, let each `x_j` be integral over a subfield `E` with `k ≤ E ≤ F̂`, and let the valuation of `E` be not trivial. Then `F̂ = Ê(x)`. -/
theorem topologicalClosure_eq_closure_union [DecidableEq Ω] {k E : Subfield Ω} {r : ℕ} (x : Fin r → Ω)
    (hkE : k ≤ E) (hEF : E ≤ (genField k x).topologicalClosure)
    (hxE : ∀ j, IsIntegral E (x j)) (hEv : ∃ y ∈ E, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1) :
    (genField k x).topologicalClosure =
      Subfield.closure ((E.topologicalClosure : Set Ω) ∪ (Finset.univ.image x : Finset Ω)) := by
  set D := E.topologicalClosure with hDdef
  have hED : E ≤ D := Subfield.le_topologicalClosure E
  have hDc : IsClosed (D : Set Ω) := Subfield.isClosed_topologicalClosure E
  have hDv : ∃ y ∈ D, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1 :=
    let ⟨y, hy, h⟩ := hEv
    ⟨y, hED hy, h⟩
  set T : Finset Ω := Finset.univ.image x with hTdef
  have hTD : ∀ t ∈ T, IsIntegral D t := by
    intro t ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
    exact isIntegral_of_le hED (hxE j)
  have hGc := T3PBasisClosure.isClosed_closure_union hDc hDv T hTD
  apply le_antisymm
  · refine Subfield.topologicalClosure_minimal _ ?_ hGc
    rw [genField, Subfield.closure_le]
    rintro y (hy | ⟨j, rfl⟩)
    · exact Subfield.subset_closure (Or.inl (hED (hkE hy)))
    · exact Subfield.subset_closure (Or.inr (Finset.mem_image_of_mem x (Finset.mem_univ j)))
  · rw [Subfield.closure_le]
    rintro y (hy | hy)
    · exact Subfield.topologicalClosure_minimal E hEF (Subfield.isClosed_topologicalClosure _) hy
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))

variable [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- **An analytic bound gives `d = m + 1`** (Volume 9, Theorem 7.2.15 of the handbook, which is Theorem 6.8.12, the first part). Let `k` be a perfect subfield of `Ω`, let `F = k(x)` for a finite family `x`, and let the valuation of `F` be not trivial and have rank one. Let `ζ = (ζ_0, ..., ζ_m)` be algebraically independent over `k`, with `ζ_j ∈ F̂` for each `j` and `F` algebraic over `k(ζ)`. If `ζ` has an analytic bound `c` with `c_i ≠ 0` for each `i`, then `[F̂ : F̂^p] = p ^ (m + 1)`, that is, `d = m + 1`. -/
theorem pDegree_closure_eq_of_isAnalyticBound {k : Subfield Ω}
    (hk : ∀ y ∈ k, ∃ z ∈ k, z ^ p = y) {r : ℕ} (x : Fin r → Ω) {m : ℕ}
    {ζ c : Fin (m + 1) → Ω} (hζ : AlgebraicIndependent k ζ)
    (hζF : ∀ j, ζ j ∈ (genField k x).topologicalClosure)
    (hFζ : genField k x ≤ algClosure (genField k ζ))
    (hFv : ∃ y ∈ genField k x, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1) (hc0 : ∀ i, c i ≠ 0)
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1)
    (hb : IsAnalyticBound k (Valued.v : Valuation Ω ℝ≥0).valuationSubring ζ c) :
    pDegree (genField k x).topologicalClosure p = p ^ (m + 1) := by
  classical
  set E := genField k ζ with hEdef
  set F := genField k x with hFdef
  have hint : ∀ y ∈ F, IsIntegral E y := fun y hy => mem_algebraicClosure_iff'.1 (hFζ hy)
  have hEv := exists_mem_of_isIntegral hint hFv
  obtain ⟨-, hEd⟩ :=
    T3BoundedPIndependent.pDegree_closure_eq_of_isAnalyticBound hk hζ hc0 hW hb hEv
  have hkF : k ≤ F := fun y hy => Subfield.subset_closure (Or.inl hy)
  have hkE : k ≤ E := fun y hy => Subfield.subset_closure (Or.inl hy)
  have hEF : E ≤ F.topologicalClosure := by
    rw [hEdef, genField, Subfield.closure_le]
    rintro y (hy | ⟨j, rfl⟩)
    · exact Subfield.le_topologicalClosure F (hkF hy)
    · exact hζF j
  have hxF : ∀ j, x j ∈ F := fun j => Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
  rw [topologicalClosure_eq_closure_union x hkE hEF (fun j => hint _ (hxF j)) hEv, ← hEd]
  exact pDegree_eq_of_relfinrank_ne_zero (fun y hy => Subfield.subset_closure (Or.inl hy))
    (relfinrank_closure_ne_zero _ _ fun t ht => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      exact isIntegral_of_le (Subfield.le_topologicalClosure E) (hint _ (hxF j)))

end T3BoundedPDegree

end Singularity
