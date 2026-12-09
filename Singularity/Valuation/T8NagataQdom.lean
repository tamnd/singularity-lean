/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Reductions

/-!
# Quasi-domination of models and the union trick

This file is a part of the Lean work on Target T8. It is file L1 of the plan for box E9n of milestone S16 (#686): the proof of the theorem of Nagata for the models of Zariski (`T8Completion.NagataCompactification`). The handbook states the theorem of Nagata in Volume 9, Section 12.14. The proof follows the proof of Vojta [Voj07] in the language of models: a model is a finite set of charts of `K`, and an open subscheme is a model with the same local rings (`T8Reductions.HasLocalRingsIn`).

A rational map `W ⇢ X` of models that are the identity on `K` has a closed graph when, at each valuation `V` with a center on `W` and on `X`, each chart of `X` that `V` contains lies in the local ring of `W` at the center of `V`. This file calls this quasi-domination (`QuasiDominates`). It is the condition of [Voj07, Lemma 2.2] in the language of models: the closure of the graph in `W × X` is the set of the centers of the valuations with a center on both models, so the graph is closed exactly when its points over these centers are already in `W`.

The file proves the following.
* A domination `W → X` of models is a quasi-domination.
* Quasi-domination goes down to open submodels of `W` ([Voj07, Lemma 2.2 (b)]) and goes up along dominations `W' → W` ([Voj07, Lemma 2.2 (d)]). It is stable under the union of the sources.
* A model `X` with its local rings in a model `M` and the model `M` quasi-dominate each other.
* Two models that quasi-dominate each other glue to the model `W ∪ X` ([Voj07, Lemma 2.7]). In the language of models this is the separatedness axiom of `IsModel` for `W ∪ X`.
* The union trick. If `X` has its local rings in a complete model `M`, then `X ∪ M` is a complete model that contains `X` as a set of charts. So each step of the proof of the theorem of Nagata can be done up to local rings, and the literal containment of `NagataCompactification` comes at the end.

## Main results

* `QuasiDominates`: the model `W` quasi-dominates the model `X`.
* `quasiDominates_of_modelDominates`: a domination is a quasi-domination.
* `QuasiDominates.of_hasLocalRingsIn`: [Voj07, Lemma 2.2 (b)].
* `QuasiDominates.of_modelDominates_left`: [Voj07, Lemma 2.2 (d)].
* `quasiDominates_of_hasLocalRingsIn`: an open submodel and its ambient model quasi-dominate each other.
* `isModel_union_of_quasiDominates`: [Voj07, Lemma 2.7].
* `nagata_of_hasLocalRingsIn`: the union trick.

## References

* The handbook, Volume 9, Section 12.14.
* [Voj07] P. Vojta, *Nagata's embedding theorem*, arXiv:0706.1907 (2007), Lemma 2.2 and Lemma 2.7.
* [Nag62] M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2 (1962), 1-10.
-/

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Reductions

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Quasi-domination -/

/-- The model `W` quasi-dominates the model `X`: if a valuation `V` contains a chart `A` of `X` and a chart `C` of `W`, then `A` lies in the local ring of `C` at the center of `V`. For models, this says that the rational map `W ⇢ X` that is the identity on `K` has a closed graph ([Voj07, Lemma 2.2]). -/
def QuasiDominates (W X : Set (Subalgebra k K)) : Prop :=
  ∀ V : ValuationSubring K, ∀ A ∈ X, ∀ C ∈ W, (∀ a : A, (a : K) ∈ V) →
    (∀ c : C, (c : K) ∈ V) → (A : Set K) ⊆ centerLocalRing V C

/-- A model is separated exactly when it quasi-dominates itself. -/
theorem quasiDominates_self {X : Set (Subalgebra k K)} (hX : IsModel k X) : QuasiDominates X X :=
  fun V A hA C hC hAV hCV => hX.2.2.2 A hA C hC V hAV hCV

/-- A domination `W → X` is a quasi-domination. Let `V` contain a chart `A` of `X` and a chart `C` of `W`. The domination gives a chart `A'` of `X` in the local ring of `C` at the center of `V`. Then `V` contains `A'`. Since `X` is separated, `A` lies in the local ring of `A'`, and so in the local ring of `C`. -/
theorem quasiDominates_of_modelDominates {W X : Set (Subalgebra k K)} (hX : IsModel k X)
    (h : ModelDominates W X) : QuasiDominates W X := by
  intro V A hA C hC hAV hCV
  obtain ⟨A', hA', hA'V, hA'C⟩ := exists_center_of_modelDominates h hC hCV
  exact (hX.2.2.2 A hA A' hA' V hAV hA'V).trans hA'C

/-- **Vojta, Lemma 2.2 (b).** Quasi-domination goes down to open submodels of the source. Let `W₀` have its local rings in `W`. If `V` contains a chart `D` of `W₀`, then a chart `C` of `W` has the same local ring as `D` at the center of `V`. -/
theorem QuasiDominates.of_hasLocalRingsIn {W W₀ X : Set (Subalgebra k K)}
    (h : QuasiDominates W X) (hW₀ : HasLocalRingsIn W₀ W) : QuasiDominates W₀ X := by
  intro V A hA D hD hAV hDV
  obtain ⟨C, hC, hCV, hDC⟩ := hW₀ D hD V hDV
  rw [hDC]
  exact h V A hA C hC hAV hCV

/-- Quasi-domination goes down to subsets of the source. -/
theorem QuasiDominates.mono_left {W W₀ X : Set (Subalgebra k K)} (h : QuasiDominates W X)
    (hW₀ : W₀ ⊆ W) : QuasiDominates W₀ X :=
  fun V A hA C hC => h V A hA C (hW₀ hC)

/-- Quasi-domination goes down to subsets of the target. -/
theorem QuasiDominates.mono_right {W X X₀ : Set (Subalgebra k K)} (h : QuasiDominates W X)
    (hX₀ : X₀ ⊆ X) : QuasiDominates W X₀ :=
  fun V A hA => h V A (hX₀ hA)

/-- Quasi-domination is stable under the union of the sources. -/
theorem QuasiDominates.union_left {W₁ W₂ X : Set (Subalgebra k K)}
    (h₁ : QuasiDominates W₁ X) (h₂ : QuasiDominates W₂ X) : QuasiDominates (W₁ ∪ W₂) X := by
  rintro V A hA C (hC | hC)
  · exact h₁ V A hA C hC
  · exact h₂ V A hA C hC

/-- Quasi-domination is stable under the union of the targets. -/
theorem QuasiDominates.union_right {W X₁ X₂ : Set (Subalgebra k K)}
    (h₁ : QuasiDominates W X₁) (h₂ : QuasiDominates W X₂) : QuasiDominates W (X₁ ∪ X₂) := by
  rintro V A (hA | hA)
  · exact h₁ V A hA
  · exact h₂ V A hA

/-- **Vojta, Lemma 2.2 (d).** Quasi-domination goes up along a domination `W' → W`. Let `V` contain a chart `A` of `X` and a chart `D` of `W'`. The domination gives a chart `C` of `W` in the local ring of `D` at the center of `V`. Then `V` contains `C`, and `A` lies in the local ring of `C`, which lies in the local ring of `D`. -/
theorem QuasiDominates.of_modelDominates_left {W W' X : Set (Subalgebra k K)}
    (h : QuasiDominates W X) (hW' : ModelDominates W' W) : QuasiDominates W' X := by
  intro V A hA D hD hAV hDV
  obtain ⟨C, hC, hCV, hCD⟩ := exists_center_of_modelDominates hW' hD hDV
  exact (h V A hA C hC hAV hCV).trans hCD

/-- An open submodel and its ambient model quasi-dominate each other. Let `X` have its local rings in the model `M`, and let `V` contain a chart `D` of `X` and a chart `A` of `M`. A chart `C` of `M` has the same local ring as `D` at the center of `V`. Since `M` is separated, `C` and `A` have the same local ring there. -/
theorem quasiDominates_of_hasLocalRingsIn {X M : Set (Subalgebra k K)} (hM : IsModel k M)
    (hXM : HasLocalRingsIn X M) : QuasiDominates X M ∧ QuasiDominates M X := by
  refine ⟨(quasiDominates_self hM).of_hasLocalRingsIn hXM, ?_⟩
  intro V D hD A hA hDV hAV
  obtain ⟨C, hC, hCV, hDC⟩ := hXM D hD V hDV
  rw [← centerLocalRing_eq_of_isModel hM hC hA hCV hAV, ← hDC]
  exact Monomialization.subset_centerLocalRing V D

/-! ### Gluing and the union trick -/

/-- **Vojta, Lemma 2.7.** Two models that quasi-dominate each other glue to a model. The union `W ∪ X` is finite, not empty, and its members are affine models. It is separated: for two charts of `W`, or two charts of `X`, use the separatedness of `W` or of `X`. For a chart of `W` and a chart of `X`, use the two quasi-dominations. -/
theorem isModel_union_of_quasiDominates {W X : Set (Subalgebra k K)} (hW : IsModel k W)
    (hX : IsModel k X) (h₁ : QuasiDominates W X) (h₂ : QuasiDominates X W) :
    IsModel k (W ∪ X) := by
  refine ⟨hW.1.inl, hW.2.1.union hX.2.1, ?_, ?_⟩
  · rintro A (hA | hA)
    · exact hW.2.2.1 A hA
    · exact hX.2.2.1 A hA
  · rintro A (hA | hA) A' (hA' | hA') V hAV hA'V
    · exact hW.2.2.2 A hA A' hA' V hAV hA'V
    · exact h₂ V A hA A' hA' hAV hA'V
    · exact h₁ V A hA A' hA' hAV hA'V
    · exact hX.2.2.2 A hA A' hA' V hAV hA'V

/-- If `X` has its local rings in the model `M`, then `X ∪ M` is a model. -/
theorem isModel_union_of_hasLocalRingsIn {X M : Set (Subalgebra k K)} (hX : IsModel k X)
    (hM : IsModel k M) (hXM : HasLocalRingsIn X M) : IsModel k (X ∪ M) :=
  let h := quasiDominates_of_hasLocalRingsIn hM hXM
  isModel_union_of_quasiDominates hX hM h.1 h.2

/-- If `X` has its local rings in the model `M`, then `X ∪ M` has its local rings in `M`. So the union adds no new local ring. -/
theorem hasLocalRingsIn_union {X M : Set (Subalgebra k K)} (hXM : HasLocalRingsIn X M) :
    HasLocalRingsIn (X ∪ M) M := by
  rintro D (hD | hD) V hDV
  · exact hXM D hD V hDV
  · exact ⟨D, hD, hDV, rfl⟩

/-- **The union trick.** Let `X` be a model with its local rings in a complete model `M`. Then `X ∪ M` is a complete model that contains `X` as a set of charts. This turns each compactification of `X` up to local rings into a compactification in the sense of `T8Completion.NagataCompactification`. -/
theorem nagata_of_hasLocalRingsIn {X M : Set (Subalgebra k K)} (hX : IsModel k X)
    (hM : IsModel k M) (hXM : HasLocalRingsIn X M)
    (hMc : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V M) :
    ∃ X' : Set (Subalgebra k K), X ⊆ X' ∧ IsModel k X' ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V X' := by
  refine ⟨X ∪ M, Set.subset_union_left, isModel_union_of_hasLocalRingsIn hX hM hXM,
    fun V hV => ?_⟩
  obtain ⟨A, hA, hAV⟩ := hMc V hV
  exact ⟨A, Or.inr hA, hAV⟩

end Singularity.T8Nagata
