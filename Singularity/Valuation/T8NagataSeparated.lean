/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataSeparate
import Singularity.Valuation.T8NagataPieces

/-!
# The admissible blowups of the compactifications of the charts

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. It gives Lemma 3.2 and Lemma 3.3 of Vojta. File L11 of the plan of box E9n.

Let `X` be a model. For each chart `A` of `X`, let `Y A` be a complete model that contains `Spec A` as an open submodel and that quasi-dominates `X` (the rational map `Y A ⇢ X` has a closed graph). The bad locus of `A` on `X` is the set of the valuations with a center on `X` that do not contain `A`. Its closure `G_A` in `Y A` is the closure of the points of the graph where `Y A ⇢ X` does not map into `Spec A`. The pieces `M_A = X ∪ (Y A \ G_A)` of file L12 glue to a model that contains `X`. This model is complete if each valuation over `k` has its center on `Y A` outside `G_A` for some `A`. This is not true in general. This file shows that it is true after a blowup of each `Y A` that does not change `Spec A`.

The proof has three steps.

* Let `X*` be the join of the models `Y A`. It is complete, and it dominates each `Y A` (`exists_join_finset`). Let `I_A` be the ideal sheaf on `X*` of the closure of the bad locus of `A` (files L4, L5 and L12). A valuation `μ` that contains `A` is not in this closure, because `A` is in the local ring of `X*` at the center of `μ` (`not_isInClosure_badLocus_of_mem`). The charts of `X` cover `X`, so the sum `J` of the ideal sheaves `I_A` is invertible at each valuation with a center on `X`.
* Let `X**` be the blowup of `X*` along `J`. Vojta, Lemma 1.1 (file L4) gives, for each valuation `V` over `k`, a chart `A` such that the center of `V` on `X**` is not in the closure of the bad locus of `A`. This is Vojta, Lemma 3.3 (`exists_model_not_isInClosure_badLocus`).
* Let `Z_A` be the complement in `X**` of the closure of the bad locus of `A`. Vojta, Lemma 1.7 (file L8), applied to the model `Y A`, its open submodel `join (Y A) X`, the bad locus of `A` and the model `Z_A`, gives a blowup `Y' A` of `Y A` that does not change `Spec A`, such that no valuation with a center on `Z_A` is in the closure of the bad locus of `A` in `Y' A`. This is Vojta, Lemma 3.2 (`exists_admissibleBlowup_not_isInClosure`).

## Main results

* `exists_admissibleBlowup_not_isInClosure`: Vojta, Lemma 3.2.
* `exists_model_not_isInClosure_badLocus`: Vojta, Lemma 3.3.
* `exists_admissible_cover`: the blowups `Y' A` of the models `Y A`. Each valuation over `k` is outside the closure of the bad locus of `A` in `Y' A` for some chart `A`.
* `exists_admissible_cover_models`: the same, with the properties of `Y' A` that file L12 needs.
* `exists_pieces_cover`: the pieces `M_A` of file L12 for the models `Y' A`. They contain `X` up to local rings, and each valuation over `k` has a center on one of them.

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Lemma 1.1, Lemma 1.7, Lemma 3.2, Lemma 3.3 and the proof of Theorem 4.1.
* [Nag62] M. Nagata, *Imbedding of an abstract variety in a complete variety*, J. Math. Kyoto Univ. 2 (1962), 1-10.
-/

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The join of finitely many complete models -/

section Join

/-- The join of finitely many complete models. Let `W₀` and the models `Y A` for `A ∈ s` be complete. Then there is a complete model `W` such that each chart of `W` contains a chart of each `Y A`. The model is the iterated join of `W₀` and the models `Y A`. -/
private theorem exists_join_finset {W₀ : Set (Subalgebra k K)} (hW₀ : IsModel k W₀)
    (hW₀c : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V W₀)
    (Y : Subalgebra k K → Set (Subalgebra k K)) (s : Finset (Subalgebra k K)) :
    (∀ A ∈ s, IsModel k (Y A)) →
    (∀ A ∈ s, ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V (Y A)) →
    ∃ W : Set (Subalgebra k K), IsModel k W ∧
      (∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V W) ∧
      ∀ A ∈ s, ∀ E ∈ W, ∃ C ∈ Y A, C ≤ E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ => ⟨W₀, hW₀, hW₀c, fun A hA => absurd hA (Finset.notMem_empty A)⟩
  | insert A s _ ih =>
    intro hY hYc
    obtain ⟨W, hW, hWc, hWY⟩ := ih (fun B hB => hY B (Finset.mem_insert_of_mem hB))
      (fun B hB => hYc B (Finset.mem_insert_of_mem hB))
    refine ⟨join W (Y A), isModel_join hW (hY A (Finset.mem_insert_self A s)),
      fun V hV => hasCenterOn_join_iff.2 ⟨hWc V hV, hYc A (Finset.mem_insert_self A s) V hV⟩,
      ?_⟩
    rintro B hB _ ⟨E, hE, C, hC, rfl⟩
    rcases Finset.mem_insert.1 hB with rfl | hB
    · exact ⟨C, hC, le_sup_right⟩
    · obtain ⟨C', hC', hC'E⟩ := hWY B hB E hE
      exact ⟨C', hC', hC'E.trans le_sup_left⟩

end Join

/-! ### The bad locus on a model above `Y A` -/

section BadLocus

/-- Let `Spec A` be open in the model `Y`, and let each chart of `W` contain a chart of `Y`. If a valuation `μ` contains `A` and a chart `E` of `W`, then `A` is in the local ring of `E` at the center of `μ`. A chart `C ≤ E` of `Y` has the local ring of `A` at the center of `μ`, since `Y` is separated. -/
private theorem subset_centerLocalRing_of_hasLocalRingsIn {Y W : Set (Subalgebra k K)}
    (hY : IsModel k Y) {A : Subalgebra k K} (hAY : HasLocalRingsIn {A} Y)
    (hWY : ∀ E ∈ W, ∃ C ∈ Y, C ≤ E) {μ : ValuationSubring K} (hAμ : ∀ a : A, (a : K) ∈ μ)
    {E : Subalgebra k K} (hE : E ∈ W) (hEμ : ∀ e : E, (e : K) ∈ μ) :
    (A : Set K) ⊆ centerLocalRing μ E := by
  obtain ⟨C, hC, hCE⟩ := hWY E hE
  have hCμ : ∀ c : C, (c : K) ∈ μ := fun c => hEμ ⟨c, hCE c.2⟩
  obtain ⟨C₁, hC₁, hC₁μ, hAC₁⟩ := hAY A rfl μ hAμ
  calc (A : Set K) ⊆ centerLocalRing μ A := Monomialization.subset_centerLocalRing μ A
    _ = centerLocalRing μ C₁ := hAC₁
    _ = centerLocalRing μ C := centerLocalRing_eq_of_isModel hY hC₁ hC hC₁μ hCμ
    _ ⊆ centerLocalRing μ E := centerLocalRing_mono μ hCE

/-- Let `Spec A` be open in the model `Y`, and let each chart of `W` contain a chart of `Y`. A valuation `μ` that contains `A` is not in the closure in `W` of the bad locus of `A` on `X`. If the center of `μ` on `W` is a specialization of the center of `ν`, then the local ring of `W` at the center of `μ` is contained in `ν`, and it contains `A`. So `ν` contains `A`. -/
private theorem not_isInClosure_badLocus_of_mem {X Y W : Set (Subalgebra k K)}
    (hY : IsModel k Y) {A : Subalgebra k K} (hAY : HasLocalRingsIn {A} Y) (hWY : ∀ E ∈ W, ∃ C ∈ Y, C ≤ E)
    {μ : ValuationSubring K} (hAμ : ∀ a : A, (a : K) ∈ μ) :
    ¬ IsInClosure μ W (badLocus X A) := by
  rintro ⟨ν, ⟨-, hν⟩, E, hE, E', -, hEμ, hE'ν, hsub⟩
  exact hν fun a => centerLocalRing_subset_valuationSubring hE'ν
    (hsub (subset_centerLocalRing_of_hasLocalRingsIn hY hAY hWY hAμ hE hEμ a.2))

/-- The closure of a smaller set of points is smaller. -/
private theorem isInClosure_mono {V : ValuationSubring K} {W : Set (Subalgebra k K)}
    {P Q : ValuationSubring K → Prop} (h : IsInClosure V W P) (hPQ : ∀ μ, P μ → Q μ) :
    IsInClosure V W Q := by
  obtain ⟨μ, hμ, hVμ⟩ := h
  exact ⟨μ, hPQ μ hμ, hVμ⟩

/-- On a model `W`, the ideal sheaf of the closure of the bad locus of a chart `A` of `X`: its zero locus is the closure in `W` of the bad locus (files L4 and L12). -/
private theorem exists_idealSheaf_isInClosure_badLocus {X W : Set (Subalgebra k K)}
    (hX : IsModel k X) {A : Subalgebra k K} (hA : A ∈ X) (hW : IsModel k W) :
    ∃ I : Subalgebra k K → Finset K, IsIdealSheaf W I ∧ ∀ V : ValuationSubring K,
      HasCenterOn V W → (IsInZeroLocus V W I ↔ IsInClosure V W (badLocus X A)) := by
  obtain ⟨Φ, hΦtop, hΦ⟩ := exists_generic_isInClosure_badLocus hX hA hW
  obtain ⟨I, hI, -, hZ⟩ := exists_idealOfClosure hW Φ hΦtop
  exact ⟨I, hI, fun V hV => (hZ V hV).trans (hΦ V hV).symm⟩

end BadLocus

/-! ### Vojta, Lemma 3.3 -/

section LemmaThreeThree

/-- **Vojta, Lemma 3.3.** Let `X` be a model, and for each chart `A` of `X` let `Y A` be a complete model that contains `Spec A` as an open submodel. Then there is a complete model `W` such that each valuation `V` over `k` is outside the closure in `W` of the bad locus of some chart `A` of `X`.

The model `W` is the blowup of the join `X*` of the models `Y A` along the sum `J` of the ideal sheaves `I_A` of the closures of the bad loci. Vojta, Lemma 1.1, gives a chart `A` such that `V` is not in the closure in `W` of the set of the valuations in the zero locus of `I_A` and not in the zero locus of `J`. This set contains the bad locus of `A`: a valuation `μ` in the bad locus has a center on `X`, so it contains a chart `B` of `X`. Then `μ` is not in the closure of the bad locus of `B` in `X*` (`not_isInClosure_badLocus_of_mem`), and so not in the zero locus of `J`. -/
theorem exists_model_not_isInClosure_badLocus {X : Set (Subalgebra k K)} (hX : IsModel k X)
    (Y : Subalgebra k K → Set (Subalgebra k K)) (hY : ∀ A ∈ X, IsModel k (Y A))
    (hYc : ∀ A ∈ X, ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
      HasCenterOn V (Y A))
    (hAY : ∀ A ∈ X, HasLocalRingsIn {A} (Y A)) :
    ∃ W : Set (Subalgebra k K), IsModel k W ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
        HasCenterOn V W ∧ ∃ A ∈ X, ¬ IsInClosure V W (badLocus X A) := by
  classical
  obtain ⟨A₀, hA₀⟩ := hX.1
  set s := hX.2.1.toFinset
  have hs : ∀ {A}, A ∈ s ↔ A ∈ X := fun {A} => hX.2.1.mem_toFinset
  obtain ⟨W, hW, hWc, hWY⟩ := exists_join_finset (hY A₀ hA₀) (hYc A₀ hA₀) Y s
    (fun A hA => hY A (hs.1 hA)) (fun A hA => hYc A (hs.1 hA))
  have hI : ∀ A, ∃ I : Subalgebra k K → Finset K, A ∈ X → IsIdealSheaf W I ∧
      ∀ V : ValuationSubring K, HasCenterOn V W →
        (IsInZeroLocus V W I ↔ IsInClosure V W (badLocus X A)) := by
    intro A
    by_cases hA : A ∈ X
    · obtain ⟨I, hI⟩ := exists_idealSheaf_isInClosure_badLocus hX hA hW
      exact ⟨I, fun _ => hI⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hA⟩
  choose I hI using hI
  have hsne : s.Nonempty := ⟨A₀, hs.2 hA₀⟩
  have hJ : IsIdealSheaf W (fun C => s.biUnion fun A => I A C) :=
    isIdealSheaf_biUnion s hsne fun A hA => (hI A (hs.1 hA)).1
  refine ⟨blowupModel W (fun C => s.biUnion fun A => I A C), isModel_blowupModel hW hJ,
    fun V hV => ⟨(hasCenterOn_blowupModel_iff hJ).2 (hWc V hV), ?_⟩⟩
  obtain ⟨A, hA, hn⟩ := exists_not_isInClosure_blowupModel_sup hW s hsne I
    (fun A hA => (hI A (hs.1 hA)).1) (hWc V hV)
  refine ⟨A, hs.1 hA, fun hcl => hn (isInClosure_mono hcl fun μ hμ => ?_)⟩
  have hμk := T8Reductions.algebraMap_mem_of_hasCenterOn hμ.1
  have hμW := hWc μ hμk
  refine ⟨((hI A (hs.1 hA)).2 μ hμW).2 ⟨μ, hμ, centerSpecializes_self hμW⟩, fun hz => ?_⟩
  obtain ⟨B, hB, hBμ⟩ := hμ.1
  obtain ⟨E, hE, hEμ⟩ := hμW
  have hnB : ¬ IsInZeroLocus μ W (I B) := fun h =>
    not_isInClosure_badLocus_of_mem (X := X) (hY B hB) (hAY B hB) (hWY B (hs.2 hB)) hBμ
      (((hI B hB).2 μ ⟨E, hE, hEμ⟩).1 h)
  rw [isInZeroLocus_iff (hI B hB).1 hE hEμ] at hnB
  rw [isInZeroLocus_iff hJ hE hEμ] at hz
  exact hnB fun g hg => hz g (Finset.mem_biUnion.2 ⟨B, hs.2 hB, hg⟩)

end LemmaThreeThree

/-! ### Vojta, Lemma 3.2 -/

section LemmaThreeTwo

/-- **Vojta, Lemma 3.2.** Let `A` be a chart of the model `X`, let `Y` be a complete model that quasi-dominates `X`, and let `Z` be a model such that no valuation with a center on `Z` is in the bad locus of `A` on `X`. Then there is a tower of blowups `Y'` of `Y` that does not change `Spec A`, such that no valuation with a center on `Z` is in the closure in `Y'` of the bad locus of `A`.

This is Vojta, Lemma 1.7 (`exists_separatingIdeal`), applied to `Y`, its open submodel `X₀ = join Y X` (open since `Y` quasi-dominates `X`), and the bad locus of `A`. The bad locus has a center on `X₀`, since `Y` is complete, and it is the closure in `X₀` of finitely many points (`exists_generic_badLocus`). The ideal sheaf is principal at each valuation with a center on `X₀`. A valuation that contains `A` has a center on `X` and on `Y`, so on `X₀`. -/
theorem exists_admissibleBlowup_not_isInClosure {X Y Z : Set (Subalgebra k K)} (hX : IsModel k X)
    {A : Subalgebra k K} (hA : A ∈ X) (hY : IsModel k Y)
    (hYc : ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V Y)
    (hq : QuasiDominates Y X) (hZ : IsModel k Z)
    (hsep : ∀ V : ValuationSubring K, HasCenterOn V Z → ¬ badLocus X A V) :
    ∃ Y' : Set (Subalgebra k K), IsAdmissibleBlowup {A} Y Y' ∧
      ∀ V : ValuationSubring K, HasCenterOn V Z → ¬ IsInClosure V Y' (badLocus X A) := by
  obtain ⟨Φ, -, hΦtop, hΦ⟩ := exists_generic_badLocus (isModel_join hY hX) (hX.2.2.1 A hA)
    (subset_centerLocalRing_join hX hA)
  obtain ⟨I, hI, -, hprin, hcl⟩ := exists_separatingIdeal (P := badLocus X A) hY
    (hasLocalRingsIn_join_of_quasiDominates hq) hZ Φ hΦtop
    (fun V hV => ⟨fun h => (hΦ V hV).1 (badLocus_join_iff.2 ⟨(hasCenterOn_join_iff.1 hV).1, h⟩),
      fun h => (badLocus_join_iff.1 ((hΦ V hV).2 h)).2⟩)
    (fun μ hμ => hasCenterOn_join_iff.2
      ⟨hYc μ (T8Reductions.algebraMap_mem_of_hasCenterOn hμ.1), hμ.1⟩)
    (fun V hV _ => hsep V hV)
  refine ⟨blowupModel Y I, IsAdmissibleBlowup.single hI fun V hV C hC hCV => hprin V ?_ C hC hCV,
    hcl⟩
  obtain ⟨A', hA', hA'V⟩ := hV
  have hAV : ∀ a : A, (a : K) ∈ V := by
    rw [Set.mem_singleton_iff] at hA'
    exact hA' ▸ hA'V
  exact hasCenterOn_join_iff.2
    ⟨hYc V (T8Reductions.algebraMap_mem_of_hasCenterOn (M := X) ⟨A, hA, hAV⟩), ⟨A, hA, hAV⟩⟩

end LemmaThreeTwo

/-! ### The blowups of the compactifications of the charts -/

section Cover

/-- **The blowups of the compactifications of the charts.** Let `X` be a model, and for each chart `A` of `X` let `Y A` be a complete model that contains `Spec A` as an open submodel and quasi-dominates `X`. Then there are towers of blowups `Y' A` of `Y A` that do not change `Spec A`, such that each valuation `V` over `k` is outside the closure in `Y' A` of the bad locus of `A` for some chart `A`.

Take the model `W` of Vojta, Lemma 3.3 (`exists_model_not_isInClosure_badLocus`). For each chart `A`, let `Z_A` be the complement in `W` of the closure of the bad locus of `A` (`exists_complementModel_isInClosure_badLocus`), and apply Vojta, Lemma 3.2 (`exists_admissibleBlowup_not_isInClosure`) to `Y A` and `Z_A`. The hypothesis `hAY` is used only for Lemma 3.3. -/
theorem exists_admissible_cover {X : Set (Subalgebra k K)} (hX : IsModel k X)
    (Y : Subalgebra k K → Set (Subalgebra k K))
    (hY : ∀ A ∈ X, IsModel k (Y A))
    (hYc : ∀ A ∈ X, ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
      HasCenterOn V (Y A))
    (hAY : ∀ A ∈ X, HasLocalRingsIn {A} (Y A)) (hq : ∀ A ∈ X, QuasiDominates (Y A) X) :
    ∃ Y' : Subalgebra k K → Set (Subalgebra k K),
      (∀ A ∈ X, IsAdmissibleBlowup {A} (Y A) (Y' A)) ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
        ∃ A ∈ X, ¬ IsInClosure V (Y' A) (badLocus X A) := by
  obtain ⟨W, hW, hWV⟩ := exists_model_not_isInClosure_badLocus hX Y hY hYc hAY
  have hY' : ∀ A, ∃ Y' : Set (Subalgebra k K), A ∈ X → IsAdmissibleBlowup {A} (Y A) Y' ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
        ¬ IsInClosure V W (badLocus X A) → ¬ IsInClosure V Y' (badLocus X A) := by
    intro A
    by_cases hA : A ∈ X
    · obtain ⟨Z, hZ, -, hcen⟩ := exists_complementModel_isInClosure_badLocus hX hA hW
      obtain ⟨Y', hY'A, hcl⟩ := exists_admissibleBlowup_not_isInClosure hX hA (hY A hA)
        (hYc A hA) (hq A hA) hZ fun V hV h =>
          ((hcen V).1 hV).2 ⟨V, h, centerSpecializes_self ((hcen V).1 hV).1⟩
      exact ⟨Y', fun _ => ⟨hY'A, fun V hV h => hcl V ((hcen V).2 ⟨(hWV V hV).1, h⟩)⟩⟩
    · exact ⟨Y A, fun h => absurd h hA⟩
  choose Y' hY' using hY'
  refine ⟨Y', fun A hA => (hY' A hA).1, fun V hV => ?_⟩
  obtain ⟨-, A, hA, hn⟩ := hWV V hV
  exact ⟨A, hA, (hY' A hA).2 V hV hn⟩

/-- The blowups `Y' A` of `exists_admissible_cover`, with the properties that file L12 (`exists_piece`) needs. Each `Y' A` is a complete model that contains `Spec A` as an open submodel and quasi-dominates `X`. A tower of blowups is proper and birational, so it keeps the completeness and the quasi-domination (Vojta, Lemma 2.2 (d)). -/
theorem exists_admissible_cover_models {X : Set (Subalgebra k K)} (hX : IsModel k X)
    (Y : Subalgebra k K → Set (Subalgebra k K))
    (hY : ∀ A ∈ X, IsModel k (Y A))
    (hYc : ∀ A ∈ X, ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
      HasCenterOn V (Y A))
    (hAY : ∀ A ∈ X, HasLocalRingsIn {A} (Y A)) (hq : ∀ A ∈ X, QuasiDominates (Y A) X) :
    ∃ Y' : Subalgebra k K → Set (Subalgebra k K),
      (∀ A ∈ X, IsModel k (Y' A) ∧ HasLocalRingsIn {A} (Y' A) ∧ QuasiDominates (Y' A) X ∧
        ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasCenterOn V (Y' A)) ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
        ∃ A ∈ X, ¬ IsInClosure V (Y' A) (badLocus X A) := by
  obtain ⟨Y', hY', hcov⟩ := exists_admissible_cover hX Y hY hYc hAY hq
  refine ⟨Y', fun A hA => ⟨(hY' A hA).isModel (hY A hA), (hY' A hA).hasLocalRingsIn (hAY A hA),
    (hq A hA).of_modelDominates_left (hY' A hA).isProperBirational.1,
    fun V hV => (hY' A hA).hasCenterOn_iff.2 (hYc A hA V hV)⟩, hcov⟩

/-- **The pieces cover.** Under the hypotheses of `exists_admissible_cover`, there are models `M A`, one for each chart `A` of `X`, that contain `X` up to local rings, such that each valuation over `k` has a center on some `M A`. The model `M A` is the piece `X ∪ (Y' A \ G_A)` of file L12 (`exists_piece`), for the blowup `Y' A` of `exists_admissible_cover_models`. The gluing of the pieces (Vojta, Proposition 2.8) then gives a complete model that contains `X` up to local rings. -/
theorem exists_pieces_cover {X : Set (Subalgebra k K)} (hX : IsModel k X)
    (Y : Subalgebra k K → Set (Subalgebra k K))
    (hY : ∀ A ∈ X, IsModel k (Y A))
    (hYc : ∀ A ∈ X, ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
      HasCenterOn V (Y A))
    (hAY : ∀ A ∈ X, HasLocalRingsIn {A} (Y A)) (hq : ∀ A ∈ X, QuasiDominates (Y A) X) :
    ∃ M : Subalgebra k K → Set (Subalgebra k K),
      (∀ A ∈ X, IsModel k (M A) ∧ HasLocalRingsIn X (M A)) ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ A ∈ X, HasCenterOn V (M A) := by
  obtain ⟨Y', hY', hcov⟩ := exists_admissible_cover_models hX Y hY hYc hAY hq
  have hM : ∀ A, ∃ M : Set (Subalgebra k K), A ∈ X → IsModel k M ∧ HasLocalRingsIn X M ∧
      ∀ V : ValuationSubring K, HasCenterOn V (Y' A) → ¬ IsInClosure V (Y' A) (badLocus X A) →
        HasCenterOn V M := by
    intro A
    by_cases hA : A ∈ X
    · obtain ⟨hY'm, hAY', hq', -⟩ := hY' A hA
      obtain ⟨M, hM⟩ := exists_piece hX hA hY'm hAY' hq'
      exact ⟨M, fun _ => hM⟩
    · exact ⟨X, fun h => absurd h hA⟩
  choose M hM using hM
  refine ⟨M, fun A hA => ⟨(hM A hA).1, (hM A hA).2.1⟩, fun V hV => ?_⟩
  obtain ⟨A, hA, hn⟩ := hcov V hV
  exact ⟨A, hA, (hM A hA).2.2 V ((hY' A hA).2.2.2 V hV) hn⟩

end Cover

end Singularity.T8Nagata
