/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataGlue
import Singularity.Valuation.T8NagataSeparated

/-!
# The theorem of Nagata for models of Zariski

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. It assembles the proof of Theorem 4.1 of Vojta. File L13 of the plan of box E9n.

Let `X` be a model of `K/k`. The proof has five steps.

* For each chart `A` of `X`, Corollary 2.5 of Vojta gives a complete model `Y A` that contains `Spec A` as an open submodel and quasi-dominates `X`.
* Lemmas 3.2 and 3.3 of Vojta give admissible blowups `Y' A` of the `Y A` such that each valuation of `K/k` has its center on some `Y' A` outside the closure of the bad locus of `A` on `X`.
* The pieces `M_A = X ∪ (Y' A \ G_A)` are models (file L12, `exists_piece`).
* Proposition 2.8 of Vojta glues the finitely many pieces into one model `N` that has the local rings of `X` and a center at each valuation with a center on some piece.
* So `N` is complete, and the union trick (`nagata_of_hasLocalRingsIn`, file L1) gives a complete model that contains `X` as a set of charts.

The theorem `nagataCompactification_of_glue` takes Corollary 2.5 and Proposition 2.8 of Vojta as explicit hypotheses, and uses Lemmas 3.2 and 3.3 from file L11 (`exists_pieces_cover`). The theorem `nagataCompactification` puts in the proofs of Corollary 2.5 and Proposition 2.8 from file L10 (`exists_complete_chart_quasiDominates`, `exists_glue`). It has no hypothesis on `k` or `K`: if `K` is not finitely generated over `k`, then `K/k` has no model, and the statement is empty.

## Main results

* `nagataCompactification_of_glue`: Corollary 2.5 and Proposition 2.8 of Vojta give the theorem of Nagata (`T8Completion.NagataCompactification`).
* `nagataCompactification`: the theorem of Nagata for models of Zariski. Each model of `K/k` is a set of charts of a complete model.

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Corollary 2.5, Proposition 2.8, Lemmas 3.2 and 3.3, and Theorem 4.1.
* [Nag62] M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2 (1962).
-/

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute T8Completion

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Vojta, Theorem 4.1, from Corollary 2.5 and Proposition 2.8.** Corollary 2.5 (`hchart`) and Proposition 2.8 (`hglue`) of Vojta give the theorem of Nagata for `K/k`.

Let `X` be a model. For each chart `A` of `X`, `hchart` gives a complete model `Y A` that contains `Spec A` as an open submodel and quasi-dominates `X`. Lemmas 3.2 and 3.3 of Vojta and file L12 (`exists_pieces_cover`) give pieces `M A` that are models with the local rings of `X`, such that each valuation `V` of `K/k` has a center on some piece. The glued model `N` of `hglue` has a center at each `V`, so it is complete. It has the local rings of `X`, so `nagata_of_hasLocalRingsIn` gives the conclusion. -/
theorem nagataCompactification_of_glue
    (hchart : ∀ {X : Set (Subalgebra k K)}, IsModel k X → ∀ {A : Subalgebra k K}, A ∈ X →
      ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ HasLocalRingsIn {A} Y ∧ QuasiDominates Y X ∧
        ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V Y)
    (hglue : ∀ {X : Set (Subalgebra k K)}, IsModel k X → ∀ (s : Finset (Subalgebra k K))
      (M : Subalgebra k K → Set (Subalgebra k K)), (∀ i ∈ s, IsModel k (M i)) →
      (∀ i ∈ s, HasLocalRingsIn X (M i)) →
      ∃ N : Set (Subalgebra k K), IsModel k N ∧ HasLocalRingsIn X N ∧
        ∀ i ∈ s, ∀ V : ValuationSubring K, HasCenterOn V (M i) → HasCenterOn V N) :
    NagataCompactification k K := by
  classical
  intro X hX
  -- Step 1: a complete model `Y A` for each chart `A` of `X` (Vojta, Corollary 2.5).
  have hY₀ : ∀ A, ∃ Y : Set (Subalgebra k K), A ∈ X → IsModel k Y ∧ HasLocalRingsIn {A} Y ∧
      QuasiDominates Y X ∧
        ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V Y := by
    intro A
    by_cases hA : A ∈ X
    · obtain ⟨Y, h⟩ := hchart hX hA
      exact ⟨Y, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hA⟩
  choose Y hY using hY₀
  -- Steps 2 and 3: the pieces `M A` (Vojta, Lemmas 3.2 and 3.3, and file L12).
  obtain ⟨M, hM, hcov⟩ := exists_pieces_cover hX Y (fun A hA => (hY A hA).1)
    (fun A hA => (hY A hA).2.2.2) (fun A hA => (hY A hA).2.1) (fun A hA => (hY A hA).2.2.1)
  -- Step 4: glue the pieces (Vojta, Proposition 2.8).
  have hfin : X.Finite := hX.2.1
  obtain ⟨N, hN, hXN, hNM⟩ := hglue hX hfin.toFinset M
    (fun A hA => (hM A (hfin.mem_toFinset.mp hA)).1)
    (fun A hA => (hM A (hfin.mem_toFinset.mp hA)).2)
  -- Step 5: `N` is complete, and the union trick ends the proof.
  refine nagata_of_hasLocalRingsIn hX hN hXN fun V hV => ?_
  obtain ⟨A, hA, hVM⟩ := hcov V hV
  exact hNM A (hfin.mem_toFinset.mpr hA) V hVM

variable (k K) in
/-- **The theorem of Nagata** for models of Zariski (Vojta, Theorem 4.1). Each model `X` of `K/k` is a set of charts of a complete model `X'`: each valuation of `K/k` has a center on `X'`. There is no hypothesis on `k` or `K`. -/
theorem nagataCompactification : NagataCompactification k K :=
  nagataCompactification_of_glue (fun hX _ hA => exists_complete_chart_quasiDominates hX hA)
    fun hX s M hM hXM => exists_glue hX s M hM hXM

end Singularity.T8Nagata
