/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Compactness
import Singularity.Valuation.T8LemmaSevenModel

/-!
# Zariski's reduction to finitely many models

This file proves Proposition 24.7.1 of Volume 10 of the handbook (node SG0V102404), in the language of the models of Zariski of `Singularity/Valuation/T8Statements.lean`. Let `X` be a model of `K/k`, and assume that every valuation ring of `K` with a centre on `X` admits local uniformization. Then there are finitely many models `X_1, ..., X_N`, proper and birational over `X`, and charts `U_j` of `X_j` that are regular, such that every valuation ring with a centre on `X` has its centre on some `X_j` in `U_j`.

## Main results

* `isRegularModel_awayChart`: if the basic open set `D(b)` of an affine model `A` lies in the regular locus, then the chart `A[1/b]` is regular.
* `exists_awayChart_isRegularModel`: let `A ⊆ V` be an affine model whose local ring at the centre of `V` is regular. Then there is `f ∈ A` with `1/f ∈ V` such that the chart `A[1/f]` is regular. This is the step of the proof that uses the openness of the regular locus.
* `exists_finset_isRegularModel_chart`: Proposition 24.7.1.

## The choices

A model of `K/k` (`T8Statements.IsModel`) is a finite set of affine models of `K/k`, its charts, with the condition of separatedness. It stands for an integral separated scheme of finite type over `k` with function field `K`. A chart `U` of a model is an affine open subscheme, it is regular when the model `{U}` is regular (`T8Statements.IsRegularModel`), and a valuation ring `V` has its centre in `U` when `U ⊆ V`. The model `X_j` is proper and birational over `X` (`T8Statements.IsProperBirational`): it dominates `X`, and each valuation ring with a centre on `X` has a centre on `X_j`. The book asks for a projective morphism. The model `X_j` here is the one of `T8Compactness.exists_isProperBirational_mem`, the closure of the graph of `Spec U_j ⇢ X` in `X × ℙ^r`, which is the model of the book, but the projectivity of `X_j → X` is not stated in the language of models.

The proof is the proof of the book. The valuation rings with a centre on `X` form a compact subset of the Zariski-Riemann space (`T8Compactness.isCompact_setOf_hasCenterOn`). Local uniformization gives, for each of them, an affine model `A` over a chart of `X` with a regular centre (`T8Compactness.exists_finset_regularCenter_of_isModel`). The regular locus of `A` is open (`T8RegularLocus.isOpen_regularLocus_of_fg`, Volume 1, Theorem 5.3.3, which the book cites from [Mat, Section 32]), so a basic open set `D(f)` around the centre is regular, and `A[1/f]` is a regular chart. The valuation rings that contain `A[1/f]` form an open set, finitely many of these open sets cover, and each `A[1/f]` is a chart of a model that is proper and birational over `X`.

## References

* [Zar44b] O. Zariski, *The compactness of the Riemann manifold of an abstract field of algebraic functions*, Bull. Amer. Math. Soc. 50 (1944).
* [Mat] H. Matsumura, *Commutative ring theory*, Cambridge Studies in Advanced Mathematics 8, 1986.
-/

universe u

namespace Singularity.ZariskiReduction

open T8Statements T8Join T8Reductions T8Compactness T8LemmaSevenModel

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **A regular basic open set gives a regular chart.** Let `A` be an affine model of `K/k` and `b ∈ A` nonzero. If the basic open set `D(b)` of `Spec A` lies in the regular locus, then the chart `A[1/b]` is regular. -/
theorem isRegularModel_awayChart {A : Subalgebra k K} (hA : IsAffineModel A) {b : A}
    (hb0 : (b : K) ≠ 0)
    (hbG : (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A)) ⊆ Singularity.Algebra.regularLocus A) :
    IsRegularModel ({awayChart A b} : Set (Subalgebra k K)) := by
  refine isRegularModel_of_forall (isSeparatedModel_of_isModel
    (isModel_singleton (isAffineModel_sup hA (Subalgebra.fg_adjoin_finset _)))) ?_
  rintro w ⟨U, hU, hUw⟩
  rw [Set.mem_singleton_iff.mp hU] at hUw
  obtain ⟨hAw, hbw⟩ := forall_mem_awayChart_iff.mp hUw
  have hunit : IsUnit (⟨b, hAw b⟩ : w) :=
    IsUnit.of_mul_eq_one ⟨(b : K)⁻¹, hbw⟩ (Subtype.ext (mul_inv_cancel₀ hb0))
  have hQb : (⟨valuationCenter w A hAw, inferInstance⟩ : PrimeSpectrum A) ∈
      PrimeSpectrum.basicOpen b := by
    have hb1w : w.valuation (b : K) = 1 := (w.valuation_eq_one_iff _).mp hunit
    change b ∉ valuationCenter w A hAw
    rw [mem_valuationCenter_iff', hb1w]
    exact lt_irrefl 1
  exact ⟨awayChart A b, Set.mem_singleton _, hUw, isRegularLocalRing_of_centerLocalRing_eq hAw hUw
    (centerLocalRing_awayChart b.2 hb0 hUw).symm (hbG hQb)⟩

/-- **The regular chart `A[1/f]`.** Let `A ⊆ V` be an affine model of `K/k` whose local ring at the centre of `V` is regular. Then there is a nonzero `f ∈ A` with `1/f ∈ V` such that the chart `A[1/f]` is regular: the basic open set `D(f)` of `Spec A` is a regular neighbourhood of the centre of `V`. -/
theorem exists_awayChart_isRegularModel {A : Subalgebra k K} (hA : IsAffineModel A)
    {V : ValuationSubring K} (hAV : ∀ a : A, (a : K) ∈ V)
    (hreg : IsRegularLocalRing (Localization.AtPrime (valuationCenter V A hAV))) :
    ∃ f ∈ A, f ≠ 0 ∧ f⁻¹ ∈ V ∧ IsRegularModel ({awayChart A f} : Set (Subalgebra k K)) := by
  let P : PrimeSpectrum A := ⟨valuationCenter V A hAV, inferInstance⟩
  have hP : P ∈ Singularity.Algebra.regularLocus A := hreg
  obtain ⟨_, ⟨b, rfl⟩, hPb, hbG⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens).isOpen_iff.mp
      (T8RegularLocus.isOpen_regularLocus_of_fg A hA.1) P hP
  have hb1 : V.valuation (b : K) = 1 := by
    refine le_antisymm ((V.valuation_le_one_iff _).mpr (hAV b)) (not_lt.mp fun hlt => ?_)
    apply hPb
    change b ∈ valuationCenter V A hAV
    rwa [mem_valuationCenter_iff']
  have hb0 : (b : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hb1
    exact zero_ne_one hb1
  exact ⟨b, b.2, hb0, (V.valuation_le_one_iff _).mp (by rw [map_inv₀, hb1, inv_one]),
    isRegularModel_awayChart hA hb0 hbG⟩

/-- **Zariski's reduction to finitely many models** (Proposition 24.7.1 of Volume 10). Let `X` be a model of `K/k`, and assume that every valuation ring of `K` with a centre on `X` admits local uniformization. Then there are finitely many pairs `(X_j, U_j)`, where `X_j` is a model of `K/k` that is proper and birational over `X` and `U_j` is a regular chart of `X_j`, such that every valuation ring with a centre on `X` contains some `U_j`, that is, it has its centre on `X_j` in `U_j`. -/
theorem exists_finset_isRegularModel_chart {X : Set (Subalgebra k K)} (hX : IsModel k X)
    (hLU : ∀ V : ValuationSubring K, HasCenterOn V X → HasLocalUniformization k V) :
    ∃ L : Finset (Set (Subalgebra k K) × Subalgebra k K),
      (∀ WU ∈ L, IsModel k WU.1 ∧ IsProperBirational WU.1 X ∧ WU.2 ∈ WU.1 ∧
        IsRegularModel ({WU.2} : Set (Subalgebra k K))) ∧
      ∀ V : ValuationSubring K, HasCenterOn V X → ∃ WU ∈ L, ∀ u : WU.2, (u : K) ∈ V := by
  classical
  obtain ⟨t, ht, htV⟩ := exists_finset_regularCenter_of_isModel hX hLU
  have hex : ∀ w : {w : ZariskiRiemann k K // HasCenterOn w.toValuationSubring X},
      ∃ U : Subalgebra k K, IsAffineModel U ∧ (∃ B ∈ X, B ≤ U) ∧
        IsRegularModel ({U} : Set (Subalgebra k K)) ∧
        ∀ u : U, (u : K) ∈ w.1.toValuationSubring := by
    rintro ⟨w, hw⟩
    obtain ⟨A, hAt, hAw, hreg⟩ := htV w.toValuationSubring hw
    obtain ⟨hA, B, hB, hBA⟩ := ht A hAt
    obtain ⟨f, -, -, hfw, hU⟩ := exists_awayChart_isRegularModel hA hAw hreg
    exact ⟨awayChart A f, isAffineModel_sup hA (Subalgebra.fg_adjoin_finset _),
      ⟨B, hB, hBA.trans le_sup_left⟩, hU, forall_mem_awayChart_iff.mpr ⟨hAw, hfw⟩⟩
  choose U hU hUX hUreg hwU using hex
  obtain ⟨s, hs⟩ := (isCompact_setOf_hasCenterOn hX.2.1).elim_finite_subcover
    (fun w => {w' : ZariskiRiemann k K | ∀ u : U w, (u : K) ∈ w'.toValuationSubring})
    (fun w => T8Completion.isOpen_setOf_forall_mem (hU w).1)
    (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hwU ⟨w, hw⟩⟩)
  have hW : ∀ w, ∃ W : Set (Subalgebra k K), IsModel k W ∧ IsProperBirational W X ∧ U w ∈ W :=
    fun w => by
      obtain ⟨B, hB, hBU⟩ := hUX w
      exact exists_isProperBirational_mem hX hB hBU (hU w).1
  choose W hWm hWX hUW using hW
  refine ⟨s.image fun w => (W w, U w), fun WU hWU => ?_, fun V hV => ?_⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hWU
    exact ⟨hWm w, hWX w, hUW w, hUreg w⟩
  · have hmem : ZariskiRiemann.mk (A := k) V (T8Compactness.algebraMap_mem_of_hasCenterOn hV) ∈
        {w : ZariskiRiemann k K | HasCenterOn w.toValuationSubring X} := hV
    obtain ⟨w, hw, hVw⟩ := by
      simpa only [Set.mem_iUnion, exists_prop] using hs hmem
    exact ⟨(W w, U w), Finset.mem_image_of_mem _ hw, hVw⟩

end Singularity.ZariskiReduction
