/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Completion

/-!
# Relative compactification of models of Zariski

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). It is the relative form of the theorem of Nagata for the models of Zariski, as in Proposition 12.14.11 of Volume 9 of the handbook. It follows from the absolute named statement `T8Completion.NagataCompactification` by the closure of the graph, that is, by the join.

Let `X` be a complete normal model. Let `W₀` be a model with integrally closed charts that dominates `X`. The proof has three steps.
1. The theorem of Nagata puts `W₀` inside a complete model `W̄`.
2. The join `J` of `W̄` and `X` is the closure of the graph of `W̄ ⇢ X`. It is a complete model, and it dominates `X`. Let `V` contain a chart `A` of `W₀` and a chart `C ⊔ B` of `J`. Since `W₀` dominates `X`, a chart of `X` lies in the local ring `A_V` of `A` at the center of `V`. So `C ⊔ B` lies in `A_V`, and the local ring of `J` at the center of `V` is `A_V` (`centerLocalRing_join_eq`).
3. The normalization `W` of `J` is a complete normal model, by `T8Completion.isCompleteNormalModel_normalization`. It still dominates `X`. The ring `A_V` is integrally closed because `A` is. So the normalization of a chart in `A_V` stays in `A_V`, and `W` has the local ring `A_V` at the center of `V`.

So `W` is a complete normal model over `X` that agrees with `W₀` above `W₀`.

## Main results

* `centerLocalRing_join_eq`: the join lemma. If `W₀ ⊆ Y` and `W₀` dominates `X`, then the join of `Y` and `X` has the same local ring as `W₀` at each valuation that contains a chart of each.
* `exists_relativeCompletion`: the relative compactification. A model `W₀` with integrally closed charts that dominates a complete normal model `X` has a complete normal model `W` that dominates `X` and has the local rings of `W₀` at the valuations with a center on `W₀`.
* `exists_relativeCompletion_hasLocalRingsIn`: the same, with the conclusion `T8Reductions.HasLocalRingsIn W₀ W`.

## References

* The handbook, Volume 9, Section 12.14, Proposition 12.14.11.
* [Nag62] M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2 (1962), 1-10.
* [Con07] B. Conrad, *Deligne's notes on Nagata compactifications*, J. Ramanujan Math. Soc. 22 (2007), 205-257.
-/

universe u

namespace Singularity.T8RelativeNagata

open T8Statements T8Models T8Join T8Reductions T8Completion

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The join lemma. Let `Y` be a model with `W₀ ⊆ Y`, let `X` be a model, and let `W₀` dominate `X`. Let `V` contain a chart `A` of `W₀` and a chart `D` of the join of `Y` and `X`. Then `D` and `A` have the same local ring at the center of `V`. The chart `D` is `C ⊔ B` with `C ∈ Y` and `B ∈ X`. The ring `C` lies in `A_V` because `Y` is separated, and `B` lies in `A_V` because `W₀` dominates `X`. -/
theorem centerLocalRing_join_eq {W₀ Y X : Set (Subalgebra k K)} (hY : IsModel k Y)
    (hX : IsModel k X) (hW₀Y : W₀ ⊆ Y) (hdom : ModelDominates W₀ X) {V : ValuationSubring K}
    {D A : Subalgebra k K} (hD : D ∈ join Y X) (hA : A ∈ W₀) (hDV : ∀ d : D, (d : K) ∈ V)
    (hAV : ∀ a : A, (a : K) ∈ V) : centerLocalRing V D = centerLocalRing V A := by
  obtain ⟨C, hC, B, hB, rfl⟩ := mem_join.mp hD
  have hCV : ∀ c : C, (c : K) ∈ V := fun c => hDV ⟨c, le_sup_left (a := C) (b := B) c.2⟩
  have hBV : ∀ b : B, (b : K) ∈ V := fun b => hDV ⟨b, le_sup_right (a := C) (b := B) b.2⟩
  obtain ⟨B', hB', hB'A⟩ := hdom A hA V hAV
  have hB'V : ∀ b : B', (b : K) ∈ V := fun b =>
    centerLocalRing_subset_valuationSubring hAV (hB'A b.2)
  have hBA : (B : Set K) ⊆ centerLocalRing V A :=
    (hX.2.2.2 B hB B' hB' V hBV hB'V).trans (centerLocalRing_subset_of_subset hB'A)
  have hCA : (C : Set K) ⊆ centerLocalRing V A := hY.2.2.2 C hC A (hW₀Y hA) V hCV hAV
  have hAD : (A : Set K) ⊆ centerLocalRing V (C ⊔ B) :=
    (hY.2.2.2 A (hW₀Y hA) C hC V hAV hCV).trans (centerLocalRing_mono V le_sup_left)
  exact (centerLocalRing_subset_of_subset (sup_subset_centerLocalRing hCA hBA)).antisymm
    (centerLocalRing_subset_of_subset hAD)

/-- **Relative compactification** (Volume 9, Proposition 12.14.11, in the language of models). Let `X` be a complete normal model, and let `W₀` be a model with integrally closed charts that dominates `X`. With the theorem of Nagata, there is a complete normal model `W` that dominates `X` and has the same local rings as `W₀` at each valuation with a center on `W₀`. The model `W` is the normalization of the join of a completion of `W₀` and `X`. -/
theorem exists_relativeCompletion (hN : NagataCompactification k K)
    {X W₀ : Set (Subalgebra k K)} (hX : IsCompleteNormalModel k X) (hW₀ : IsModel k W₀)
    (hnorm : ∀ A ∈ W₀, IsIntegrallyClosed A) (hdom : ModelDominates W₀ X) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W X ∧
      ∀ V : ValuationSubring K, HasCenterOn V W₀ → ∀ C ∈ W, ∀ A ∈ W₀,
        (∀ c : C, (c : K) ∈ V) → (∀ a : A, (a : K) ∈ V) →
          centerLocalRing V C = centerLocalRing V A := by
  obtain ⟨Y, hW₀Y, hY, hYc⟩ := hN W₀ hW₀
  have hXm : IsModel k X := isModel_of_isCompleteNormalModel hX
  refine ⟨normalization (join Y X), isCompleteNormalModel_normalization (isModel_join hY hXm)
    (fun V hV => hasCenterOn_join_iff.2 ⟨hYc V hV, hX.2.2.1 V hV⟩), ?_, ?_⟩
  · rintro _ ⟨D, hD, rfl⟩ V -
    obtain ⟨C, -, B, hB, rfl⟩ := mem_join.mp hD
    exact ⟨B, hB, fun b hb => Monomialization.subset_centerLocalRing V _
      (le_normalizationChart _ (le_sup_right (a := C) (b := B) hb))⟩
  · rintro V - _ ⟨D, hD, rfl⟩ A hA hV hAV
    have hDV : ∀ d : D, (d : K) ∈ V := fun d => hV ⟨d, le_normalizationChart D d.2⟩
    have hDA := centerLocalRing_join_eq hY hXm hW₀Y hdom hD hA hDV hAV
    have : IsIntegrallyClosed A := hnorm A hA
    have h1 : (normalizationChart D : Set K) ⊆ centerLocalRing V A :=
      normalizationChart_subset_centerLocalRing (hW₀.2.2.1 A hA).2
        (isIntegrallyClosed_centerLocalSubalgebra A hAV)
        ((Monomialization.subset_centerLocalRing V D).trans hDA.subset)
    have h2 : (A : Set K) ⊆ centerLocalRing V (normalizationChart D) :=
      ((Monomialization.subset_centerLocalRing V A).trans hDA.symm.subset).trans
        (centerLocalRing_mono V (le_normalizationChart D))
    exact (centerLocalRing_subset_of_subset h1).antisymm (centerLocalRing_subset_of_subset h2)

/-- The relative compactification with the conclusion `HasLocalRingsIn W₀ W`: each chart of `W₀` in `V` has the local ring of a chart of `W` in `V`. The model `W` is complete, so `V` contains a chart of `W`. -/
theorem exists_relativeCompletion_hasLocalRingsIn (hN : NagataCompactification k K)
    {X W₀ : Set (Subalgebra k K)} (hX : IsCompleteNormalModel k X) (hW₀ : IsModel k W₀)
    (hnorm : ∀ A ∈ W₀, IsIntegrallyClosed A) (hdom : ModelDominates W₀ X) :
    ∃ W : Set (Subalgebra k K), IsCompleteNormalModel k W ∧ ModelDominates W X ∧
      HasLocalRingsIn W₀ W := by
  obtain ⟨W, hW, hWX, hloc⟩ := exists_relativeCompletion hN hX hW₀ hnorm hdom
  refine ⟨W, hW, hWX, fun A hA V hAV => ?_⟩
  obtain ⟨C, hC, hCV⟩ := hW.2.2.1 V (algebraMap_mem_of_hasCenterOn ⟨A, hA, hAV⟩)
  exact ⟨C, hC, hCV, (hloc V ⟨A, hA, hAV⟩ C hC A hA hCV hAV).symm⟩

end Singularity.T8RelativeNagata
