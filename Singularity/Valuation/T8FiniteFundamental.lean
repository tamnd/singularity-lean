/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8KernelsQP
import Singularity.Valuation.T8AssemblyNoCompletion
import Singularity.Valuation.LocalUniformizationCells
import Singularity.Algebra.RegularLocalization
import Singularity.Fidelity.LocalUniformization
import Singularity.Fidelity.Fundamental
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Fund_4 for a finite set of valuations: the reductions

Target T8, milestone S16, issue #686, box K2 (`Fund_4`). This file states `Fund_4` for a finite set `N₀` of valuations in the projective form, and proves the reductions of Sections 3.1 to 3.4 of the research note "Fund_4 for two and for finitely many valuations" (`plans/research-fund4-two.md`). The referee report on the note (`plans/referee-fund4-two.md`) finds Proposition 3.1, Lemma 3.2 and Theorem 3.3 correct.

The models are the models of Zariski of `Singularity/Valuation/T8Statements.lean`: a model is a set of charts `Subalgebra k K`, and a valuation is a `ValuationSubring K`. A projective normal model is `IsProjectiveNormalModel k M`: a complete normal model that is projective normal for a finite set `T` (`T8RemovalModel.IsProjectiveNormal`). This is the form of `T8KernelsQP.FundamentalPairProjective` (#922).

## Main definitions

* `FundamentalOnProjective M₀ M₁ N₀`: `Fund_4(N₀)` for the pair `(M₀, M₁)`, with a projective normal output `W`. This is `T8FundamentalRoute.FundamentalOn` with a projective `W`.
* `SimultaneousOn N₀ M`: `Sim(N₀; M)` of the note. There is a projective normal model `W` that dominates `M`, such that each member of `N₀` with a center on `M` has a regular center on `W`.
* `Simultaneous k N₀`: `Sim(N₀)`, that is `Sim(N₀; M)` for each projective normal model `M`.
* `HasSimultaneousRegularCenter k N₀ S`, `HasSimultaneousLocalUniformization k N₀`: `SimLU(N₀)` in the form with separate sets of Section 5.1, item 1, of the note. For each family of finite sets `S V ⊆ V`, there is one affine model `A ⊆ V` for all `V ∈ N₀`, with `S V` in the local ring of `A` at the center of `V`, and this local ring is regular.
* `CommonAffineChart k K`: Lemma 3.2 of the note (the common affine chart, [Liu, Proposition 3.3.36]). Known mathematics, a named hypothesis.
* `RegularPreservingLUOn V M`, `RegularPreservingLU k V`: `LU^reg` of Proposition 3.13 of the note, in the language of models.
* `SimultaneousRankOne`: Theorem 3.29 of the note (Theorem 12.18.27 of Volume 9 of the handbook), for finitely many valuations of rank 1 and rational rank 4. Open in the library.

## Main results

* Proposition 3.1: `fundamentalOnProjective_of_simultaneousOn`, `simultaneousOn_of_fundamentalOnProjective`, `fundamentalOnProjective_iff_simultaneousOn`. `Fund_4(N₀)` for `(M₀, M₁)` is `Sim(N₀; M)` for the normalized join `M`.
* Theorem 3.3: `simultaneous_of_hasSimultaneousLocalUniformization` (1 gives 2), `hasSimultaneousLocalUniformization_of_simultaneous` (2 gives 1, with Lemma 3.2), `hasLocalUniformization_of_simultaneous` and `fundamentalOnProjective_of_simultaneous` (2 gives 3), `simultaneous_of_forall` (3 gives 2), `simultaneous_iff` and `hasSimultaneousLocalUniformization_iff_simultaneous`.
* `hasSimultaneousLocalUniformization_singleton_iff`: for one valuation, `SimLU` is local uniformization.
* Corollary 3.4: `simultaneous_pair_iff`. For two valuations with local uniformization, `Sim` is `Fund_4` for the mixed pairs.
* Proposition 3.6: `hasRegularCenterOn_of_le`, `simultaneous_insert_iff_of_le`, `hasSimultaneousLocalUniformization_insert_iff_of_le`, `hasLocalUniformization_of_le`. Coarsenings are free.
* Proposition 3.7: `Simultaneous.insert_divisorial`, `simultaneous_pair_divisorial`. Divisorial valuations are free.
* Theorem 3.14: `Simultaneous.insert_of_regularPreservingLU`, `Simultaneous.union_of_regularPreservingLU`, `simultaneous_of_regularPreservingLU`.
* Proposition 3.15: `regularPreservingLUOn_iff`, `regularPreservingLUOn_of_fundamentalOnProjective`, `regularPreservingLU_of_fundamentalPairProjective`, and `simultaneous_of_fundamentalPairProjective`: `Fund_4` for all pairs and local uniformization give `Sim(N₀)` for each finite `N₀`.

## The choices

Lemma 3.2 is used only once, in the step from `Sim(N₀)` to `SimLU(N₀)` (`hasSimultaneousLocalUniformization_of_simultaneous`). The other steps do not use it. The step from `SimLU(N₀)` to `Sim(N₀)` uses the separate sets: for each `V ∈ N₀`, the set `S V` is a set of generators of the chart of `M` that contains the center of `V`. The step from `Sim(N₀)` to local uniformization of each member uses one chart of `W` at a time.

`SimultaneousOn N₀ M` asks for a regular center on `W` only for the members of `N₀` with a center on `M`. If `M` is complete, these are the members of `N₀` that contain `k`. Theorem 3.3 of the note uses the subsets `N₀'` of `N₀` with `N₀' ⊆ N(V₀, V₁)`. `FundamentalOnProjective M₀ M₁ N₀` asks for a regular center on `W` only for the members of `N₀` with a regular center on `M₀` or on `M₁`. Thus it is the statement for `N₀' = N₀ ∩ N(M₀, M₁)`, and it gives the statement for each smaller set (`FundamentalOnProjective.mono`).

`RegularPreservingLUOn V M` asks that each valuation with a regular center on `M` has a regular center on `W`. This is the condition `f⁻¹(Reg M) ⊆ Reg W` of the note, because each point of `W` is the center of a valuation [ZS60, Chapter VI, Theorem 3].

Corollary 3.5 of the note (Abhyankar valuations with isomorphic value groups) is not in this file. The referee report shows that its source, [KK05, Theorem 1.4], is not in the published paper.

## References

* The research note `plans/research-fund4-two.md`, Sections 3.1 to 3.4 and 5.1, and its referee report `plans/referee-fund4-two.md`.
* The handbook, Volume 9: Definition 12.6.1 (`Fund_4`), Conjecture 3.24.3, Section 12.18 ("Finite sets of valuations"): Definition 12.18.1, Theorem 12.18.5 and Theorem 12.18.27.
* [Liu] Q. Liu, *Algebraic geometry and arithmetic curves*, Oxford 2002, Proposition 3.3.36.
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. ENS 38 (2005).
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960.
-/

universe u

namespace Singularity.T8FiniteFundamental

open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute T8Completion
  T8AssemblyNoCompletion T8RemovalModel T8ProjectiveModels T8KernelsQP

open scoped Pointwise

/-! ### The statements -/

section Definitions

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- The model `M` is a normal projective model of `K/k`: it is a complete normal model, and it is projective normal for a finite set `T` (`T8RemovalModel.IsProjectiveNormal`). -/
def IsProjectiveNormalModel (M : Set (Subalgebra k K)) : Prop :=
  IsCompleteNormalModel k M ∧ ∃ T : Finset K, IsProjectiveNormal k M T

/-- **`Fund_4(N₀)` in the projective form** (Section 1.1 of the note, and Section 12.18 of Volume 9, "Finite sets of valuations"). There is a projective normal model `W` that dominates `M₀` and `M₁`, such that each member of `N₀` with a regular center on `M₀` or on `M₁` has a regular center on `W`. This is `T8FundamentalRoute.FundamentalOn` with a projective output. -/
def FundamentalOnProjective (M₀ M₁ : Set (Subalgebra k K)) (N₀ : Set (ValuationSubring K)) :
    Prop :=
  ∃ W : Set (Subalgebra k K), IsProjectiveNormalModel k W ∧ ModelDominates W M₀ ∧
    ModelDominates W M₁ ∧ ∀ V ∈ N₀, HasRegularCenterOn V M₀ ∨ HasRegularCenterOn V M₁ →
      HasRegularCenterOn V W

/-- **`Sim(N₀; M)`** (Section 3 of the note). There is a projective normal model `W` that dominates `M`, such that each member of `N₀` with a center on `M` has a regular center on `W`. -/
def SimultaneousOn (N₀ : Set (ValuationSubring K)) (M : Set (Subalgebra k K)) : Prop :=
  ∃ W : Set (Subalgebra k K), IsProjectiveNormalModel k W ∧ ModelDominates W M ∧
    ∀ V ∈ N₀, HasCenterOn V M → HasRegularCenterOn V W

variable (k) in
/-- **`Sim(N₀)`** (Section 3 of the note): `Sim(N₀; M)` for each projective normal model `M`. -/
def Simultaneous (N₀ : Set (ValuationSubring K)) : Prop :=
  ∀ M : Set (Subalgebra k K), IsProjectiveNormalModel k M → SimultaneousOn N₀ M

variable (k) in
/-- The members of `N₀` have a simultaneous regular center for the sets `S`: there is one affine model `A` of `K/k` with `A ⊆ V` for each `V ∈ N₀`, such that `S V` is in the local ring of `A` at the center of `V`, and this local ring is regular. This is item 1 of Section 5.1 of the note: each valuation has its own set `S V`. -/
def HasSimultaneousRegularCenter (N₀ : Set (ValuationSubring K))
    (S : ValuationSubring K → Set K) : Prop :=
  ∃ A : Subalgebra k K, IsAffineModel A ∧ ∀ V ∈ N₀, ∃ h : ∀ a : A, (a : K) ∈ V,
    S V ⊆ centerLocalRing V A ∧ IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h))

variable (k) in
/-- **`SimLU(N₀)`**, simultaneous local uniformization, in the form with separate sets (item 2 of Section 5.1 of the note). For each family of finite sets `S V ⊆ V`, the members of `N₀` have a simultaneous regular center for `S`. For one valuation this is `HasLocalUniformization` (`hasSimultaneousLocalUniformization_singleton_iff`). -/
def HasSimultaneousLocalUniformization (N₀ : Set (ValuationSubring K)) : Prop :=
  ∀ S : ValuationSubring K → Finset K, (∀ V ∈ N₀, ∀ x ∈ S V, x ∈ V) →
    HasSimultaneousRegularCenter k N₀ fun V => (S V : Set K)

variable (k K) in
/-- **Lemma 3.2 of the note (the common affine chart)** in the language of models. Let `W` be a projective normal model and let `N₀` be a finite set of valuations of `K/k`. Then there is an affine open set of `W` that contains the centers of all members of `N₀`. Its ring is an affine model `A ⊆ V` for each `V ∈ N₀`, and the local ring of `A` at the center of `V` is the local ring of `W` at the center of `V`.

This is known: [Liu, Proposition 3.3.36] over any field, by homogeneous prime avoidance, and the proof of Lemma 3.2 of the note over an infinite field. The referee report finds the proof correct. The library does not prove it, so it is a named hypothesis. Only the step from `Sim(N₀)` to `SimLU(N₀)` uses it (`hasSimultaneousLocalUniformization_of_simultaneous`). -/
def CommonAffineChart : Prop :=
  ∀ W : Set (Subalgebra k K), IsProjectiveNormalModel k W →
    ∀ N₀ : Set (ValuationSubring K), N₀.Finite → (∀ V ∈ N₀, ∀ c : k, algebraMap k K c ∈ V) →
      ∃ A : Subalgebra k K, IsAffineModel A ∧ ∀ V ∈ N₀, (∀ a : A, (a : K) ∈ V) ∧
        ∃ C ∈ W, (∀ c : C, (c : K) ∈ V) ∧ centerLocalRing V A = centerLocalRing V C

/-- **`LU^reg` of the valuation `V` over the model `M`** (Proposition 3.13 of the note). There is a projective normal model `W` that dominates `M`, such that `V` has a regular center on `W`, and each valuation with a regular center on `M` has a regular center on `W`. Each point of `W` is the center of a valuation, so the last condition is `f⁻¹(Reg M) ⊆ Reg W` for the morphism `f : W → M`. -/
def RegularPreservingLUOn (V : ValuationSubring K) (M : Set (Subalgebra k K)) : Prop :=
  ∃ W : Set (Subalgebra k K), IsProjectiveNormalModel k W ∧ ModelDominates W M ∧
    HasRegularCenterOn V W ∧ ∀ U : ValuationSubring K, HasRegularCenterOn U M → HasRegularCenterOn U W

variable (k) in
/-- **`LU^reg`** (Proposition 3.13 and Problem 4.2 of the note): `RegularPreservingLUOn V M` for each projective normal model `M`. It holds for the divisorial valuations. For an Abhyankar valuation of rank 1 it is proved in the handbook (Theorem 12.18.43). In Lean it follows for these valuations from the open named statement `Singularity.T8LUReg.LUIsoRankOneAbhyankar` by `Singularity.T8LUReg.regularPreservingLU_of_hasLUIso`. It stays open for the other valuations that are not divisorial. -/
def RegularPreservingLU (V : ValuationSubring K) : Prop :=
  ∀ M : Set (Subalgebra k K), IsProjectiveNormalModel k M → RegularPreservingLUOn V M

end Definitions

/-- **Theorem 3.29 of the note (finitely many valuations of rank 1 and rational rank 4).** Let `k` be algebraically closed, of any characteristic, and let `K` be a function field of transcendence degree 4 over `k`. Then each finite set `N₀` of valuations of `K/k` of rank 1 (`dim V = 1`) and rational rank 4 has simultaneous local uniformization. There is no condition on the value groups. By Theorem 3.3 (`simultaneous_of_simultaneousRankOne`), `Sim(N₀)` and `Fund_4(N₀)` follow for each pair of projective normal models.

The note proves this in Section 3.8 from the known results of Lemmas 3.25 to 3.28, with the fix of the referee report to Lemma 3.26 (the henselization in the separable closure). The library does not prove it, so it is open here. The plan to formalize it is item 3 of Section 5.1 of the note. The handbook proves it as Theorem 12.18.27 of Volume 9. -/
def SimultaneousRankOne : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = 4 → ∀ N₀ : Set (ValuationSubring K), N₀.Finite →
      (∀ V ∈ N₀, (∀ c : k, algebraMap k K c ∈ V) ∧ ringKrullDim V = 1 ∧ rationalRank V = 4) →
        HasSimultaneousLocalUniformization k N₀

section Proofs

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Projective normal models and the normalized join -/

/-- The normalized join of two projective normal models is a projective normal model. -/
theorem isProjectiveNormalModel_normalization_join {M₀ M₁ : Set (Subalgebra k K)}
    (h₀ : IsProjectiveNormalModel k M₀) (h₁ : IsProjectiveNormalModel k M₁) :
    IsProjectiveNormalModel k (normalization (join M₀ M₁)) := by
  classical
  obtain ⟨T₀, hT₀⟩ := h₀.2
  obtain ⟨T₁, hT₁⟩ := h₁.2
  exact ⟨(isNormalCompletion_normalization_join h₀.1 h₁.1).1, T₀ * T₁,
    isProjectiveNormal_normalization_join hT₀ hT₁⟩

/-- The normalized join of two complete normal models dominates their join. -/
theorem modelDominates_normalization_join {M₀ M₁ : Set (Subalgebra k K)}
    (h₀ : IsCompleteNormalModel k M₀) (h₁ : IsCompleteNormalModel k M₁) :
    ModelDominates (normalization (join M₀ M₁)) (join M₀ M₁) :=
  modelDominates_of_isNormalCompletion (isNormalCompletion_normalization_join h₀ h₁)
    fun V hV => hasCenterOn_join_iff.mpr ⟨h₀.2.2.1 V hV, h₁.2.2.1 V hV⟩

/-- A complete normal model `W` that dominates a model `J` dominates the normalization of `J`. The charts of `W` are integrally closed, so their local rings contain the integral closures of the charts of `J`. -/
theorem modelDominates_normalization {W J : Set (Subalgebra k K)}
    (hW : IsCompleteNormalModel k W) (h : ModelDominates W J) :
    ModelDominates W (normalization J) := by
  intro B hB V hBV
  obtain ⟨A, hA, hAB⟩ := h B hB V hBV
  have : IsIntegrallyClosed B := (hW.2.1 B hB).2
  exact ⟨normalizationChart A, ⟨A, hA, rfl⟩, normalizationChart_subset_centerLocalRing
    (hW.2.1 B hB).1.2 (isIntegrallyClosed_centerLocalSubalgebra B hBV) hAB⟩

/-- A valuation with a regular center on a model contains `k`. -/
theorem algebraMap_mem_of_hasRegularCenterOn {V : ValuationSubring K}
    {M : Set (Subalgebra k K)} (h : HasRegularCenterOn V M) (c : k) : algebraMap k K c ∈ V := by
  obtain ⟨B, hB, hBV, -⟩ := h
  exact T8Reductions.algebraMap_mem_of_hasCenterOn ⟨B, hB, hBV⟩ c

/-! ### The finite form of Fund_4 -/

/-- `FundamentalOnProjective` for a set `N₀` gives it for each smaller set. -/
theorem FundamentalOnProjective.mono {M₀ M₁ : Set (Subalgebra k K)}
    {N₀ N₁ : Set (ValuationSubring K)} (h : FundamentalOnProjective M₀ M₁ N₁) (hN : N₀ ⊆ N₁) :
    FundamentalOnProjective M₀ M₁ N₀ := by
  obtain ⟨W, hW, h₀, h₁, hreg⟩ := h
  exact ⟨W, hW, h₀, h₁, fun V hV => hreg V (hN hV)⟩

/-- The projective form gives the form `T8FundamentalRoute.FundamentalOn` with a complete output. -/
theorem FundamentalOnProjective.fundamentalOn {M₀ M₁ : Set (Subalgebra k K)}
    {N₀ : Set (ValuationSubring K)} (h : FundamentalOnProjective M₀ M₁ N₀) :
    FundamentalOn M₀ M₁ N₀ := by
  obtain ⟨W, hW, h₀, h₁, hreg⟩ := h
  exact ⟨W, hW.1, h₀, h₁, hreg⟩

/-- `Fund_4` in the form `T8KernelsQP.FundamentalPairProjective` is `FundamentalOnProjective` for all valuations and for each pair of projective normal models. -/
theorem fundamentalPairProjective_iff :
    FundamentalPairProjective k K ↔ ∀ M₀ M₁ : Set (Subalgebra k K),
      IsProjectiveNormalModel k M₀ → IsProjectiveNormalModel k M₁ →
        FundamentalOnProjective M₀ M₁ Set.univ := by
  constructor
  · intro h M₀ M₁ h₀ h₁
    obtain ⟨W, hW, hWp, hW₀, hW₁, hreg⟩ := h M₀ M₁ h₀.1 h₀.2 h₁.1 h₁.2
    exact ⟨W, ⟨hW, hWp⟩, hW₀, hW₁, fun V _ => hreg V⟩
  · intro h M₀ M₁ h₀ h₀p h₁ h₁p
    obtain ⟨W, hW, hW₀, hW₁, hreg⟩ := h M₀ M₁ ⟨h₀, h₀p⟩ ⟨h₁, h₁p⟩
    exact ⟨W, hW.1, hW.2, hW₀, hW₁, fun V => hreg V (Set.mem_univ V)⟩

/-! ### Proposition 3.1: Fund_4(N₀) is Sim(N₀) over the normalized join -/

/-- **Proposition 3.1 of the note, first direction.** If `Sim(N₀; M)` holds for the normalized join `M` of `M₀` and `M₁`, then `Fund_4(N₀)` holds for `(M₀, M₁)`. -/
theorem fundamentalOnProjective_of_simultaneousOn {M₀ M₁ : Set (Subalgebra k K)}
    {N₀ : Set (ValuationSubring K)} (h₀ : IsProjectiveNormalModel k M₀)
    (h₁ : IsProjectiveNormalModel k M₁) (h : SimultaneousOn N₀ (normalization (join M₀ M₁))) :
    FundamentalOnProjective M₀ M₁ N₀ := by
  obtain ⟨W, hW, hWJ, hreg⟩ := h
  have hWJ' : ModelDominates W (join M₀ M₁) :=
    modelDominates_trans hWJ (modelDominates_normalization_join h₀.1 h₁.1)
  refine ⟨W, hW, modelDominates_trans hWJ' (modelDominates_join_left M₀ M₁),
    modelDominates_trans hWJ' (modelDominates_join_right M₀ M₁), fun V hV hV' => hreg V hV ?_⟩
  refine (isProjectiveNormalModel_normalization_join h₀ h₁).1.2.2.1 V fun c => ?_
  rcases hV' with hV' | hV'
  · exact algebraMap_mem_of_hasRegularCenterOn hV' c
  · exact algebraMap_mem_of_hasRegularCenterOn hV' c

/-- **Proposition 3.1 of the note, second direction.** If `Fund_4(N₀)` holds for `(M₀, M₁)`, and each member of `N₀` has a regular center on `M₀` or on `M₁`, then `Sim(N₀; M)` holds for the normalized join `M`. A model `W` that dominates `M₀` and `M₁` dominates their join, and it is normal, so it dominates the normalized join. -/
theorem simultaneousOn_of_fundamentalOnProjective {M₀ M₁ : Set (Subalgebra k K)}
    {N₀ : Set (ValuationSubring K)}
    (hN : ∀ V ∈ N₀, HasRegularCenterOn V M₀ ∨ HasRegularCenterOn V M₁)
    (h : FundamentalOnProjective M₀ M₁ N₀) : SimultaneousOn N₀ (normalization (join M₀ M₁)) := by
  obtain ⟨W, hW, hW₀, hW₁, hreg⟩ := h
  exact ⟨W, hW, modelDominates_normalization hW.1 (modelDominates_join_of_modelDominates hW₀ hW₁),
    fun V hV _ => hreg V hV (hN V hV)⟩

/-- **Proposition 3.1 of the note.** Let `M₀` and `M₁` be projective normal models, and let `N₀` be a set of valuations with a regular center on `M₀` or on `M₁`. Then `Fund_4(N₀)` holds for `(M₀, M₁)` if and only if `Sim(N₀; M)` holds for the normalized join `M` of `M₀` and `M₁`. -/
theorem fundamentalOnProjective_iff_simultaneousOn {M₀ M₁ : Set (Subalgebra k K)}
    {N₀ : Set (ValuationSubring K)} (h₀ : IsProjectiveNormalModel k M₀)
    (h₁ : IsProjectiveNormalModel k M₁)
    (hN : ∀ V ∈ N₀, HasRegularCenterOn V M₀ ∨ HasRegularCenterOn V M₁) :
    FundamentalOnProjective M₀ M₁ N₀ ↔ SimultaneousOn N₀ (normalization (join M₀ M₁)) :=
  ⟨simultaneousOn_of_fundamentalOnProjective hN, fundamentalOnProjective_of_simultaneousOn h₀ h₁⟩

/-! ### Elementary facts on Sim -/

/-- `Sim(∅)` holds: take `W = M`. -/
theorem simultaneous_empty : Simultaneous k (∅ : Set (ValuationSubring K)) := fun M hM =>
  ⟨M, hM, Fidelity.modelDominates_refl M, fun V hV => by simp at hV⟩

/-- `Sim(N₀)` gives `Sim` for each smaller set. -/
theorem Simultaneous.mono {N₀ N₁ : Set (ValuationSubring K)} (h : Simultaneous k N₁)
    (hN : N₀ ⊆ N₁) : Simultaneous k N₀ := fun M hM => by
  obtain ⟨W, hW, hWM, hreg⟩ := h M hM
  exact ⟨W, hW, hWM, fun V hV => hreg V (hN hV)⟩

/-- **Theorem 3.3 of the note, 2 gives 3 (the part on `Fund_4`).** `Sim(N₀)` gives `Fund_4(N₀)` for each pair of projective normal models. Apply `Sim(N₀)` to the normalized join and use Proposition 3.1. -/
theorem fundamentalOnProjective_of_simultaneous {N₀ : Set (ValuationSubring K)}
    (h : Simultaneous k N₀) {M₀ M₁ : Set (Subalgebra k K)} (h₀ : IsProjectiveNormalModel k M₀)
    (h₁ : IsProjectiveNormalModel k M₁) : FundamentalOnProjective M₀ M₁ N₀ :=
  fundamentalOnProjective_of_simultaneousOn h₀ h₁
    (h _ (isProjectiveNormalModel_normalization_join h₀ h₁))

/-! ### Theorem 3.3: SimLU gives Sim -/

/-- **Theorem 3.3 of the note, 1 gives 2, over one model.** `SimLU(N₀)` gives `Sim(N₀; M)` for each projective normal model `M`.

For each `V ∈ N₀` with a center on `M`, let `S V` be a set of generators of a chart `C ⊆ V` of `M`. `SimLU(N₀)` gives an affine model `A`. Let `Ā` be the normalization of the projective closure of `Spec A`, and let `W` be the normalized join of `M` and `Ā`. The chart `C` is in the local ring of `A` at the center of `V`, so the map `Ā ⇢ M` is defined at the center of `V`, and the local ring of `W` at the center of `V` is the regular local ring of `A`. This step does not use Lemma 3.2. -/
theorem simultaneousOn_of_hasSimultaneousLocalUniformization {N₀ : Set (ValuationSubring K)}
    (h : HasSimultaneousLocalUniformization k N₀) {M : Set (Subalgebra k K)}
    (hM : IsProjectiveNormalModel k M) : SimultaneousOn N₀ M := by
  classical
  have key : ∀ V : ValuationSubring K, ∃ s : Finset K, (∀ x ∈ s, x ∈ V) ∧
      (HasCenterOn V M → ∃ C ∈ M, (∀ c : C, (c : K) ∈ V) ∧ Algebra.adjoin k (s : Set K) = C) := by
    intro V
    by_cases hV : HasCenterOn V M
    · obtain ⟨C, hC, hCV⟩ := hV
      obtain ⟨s, hs⟩ := (hM.1.2.1 C hC).1.1
      refine ⟨s, fun x hx => hCV ⟨x, ?_⟩, fun _ => ⟨C, hC, hCV, hs⟩⟩
      rw [← hs]
      exact Algebra.subset_adjoin hx
    · exact ⟨∅, by simp, fun h' => absurd h' hV⟩
  choose s hsV hsM using key
  obtain ⟨A, hA, hAN⟩ := h s fun V _ => hsV V
  obtain ⟨Abar, hAbar, T, hT⟩ := exists_isNormalCompletion_singleton_proj hA
  have hAbarP : IsProjectiveNormalModel k Abar := ⟨hAbar.1, T, hT⟩
  refine ⟨normalization (join M Abar), isProjectiveNormalModel_normalization_join hM hAbarP,
    modelDominates_trans (modelDominates_normalization_join hM.1 hAbarP.1)
      (modelDominates_join_left M Abar), fun V hV hVM => ?_⟩
  obtain ⟨hAV, hsA, hreg⟩ := hAN V hV
  obtain ⟨C, hC, -, hCs⟩ := hsM V hVM
  have hCA : (C : Set K) ⊆ centerLocalRing V A := by
    rw [← hCs]
    exact Algebra.adjoin_le (S := centerLocalSubalgebra V A) hsA
  have hAreg : HasRegularCenterOn V ({A} : Set (Subalgebra k K)) :=
    ⟨A, Set.mem_singleton A, hAV, hreg⟩
  have hdef : IsDefinedAt V Abar M := fun C' hC' hC'V =>
    ⟨C, hC, by rw [hAbar.2.2 V hAreg C' hC' A (Set.mem_singleton A) hC'V hAV]; exact hCA⟩
  exact hasRegularCenterOn_of_isNormalCompletion (isNormalCompletion_normalization_join hM.1 hAbarP.1)
    (hasRegularCenterOn_join_right (hasRegularCenterOn_of_isNormalCompletion hAbar hAreg) hdef)

/-- **Theorem 3.3 of the note, 1 gives 2.** `SimLU(N₀)` gives `Sim(N₀)`. -/
theorem simultaneous_of_hasSimultaneousLocalUniformization {N₀ : Set (ValuationSubring K)}
    (h : HasSimultaneousLocalUniformization k N₀) : Simultaneous k N₀ := fun _ hM =>
  simultaneousOn_of_hasSimultaneousLocalUniformization h hM

/-- **Theorem 3.3 of the note, 1 gives 3 (the part on `Fund_4`).** `SimLU(N₀)` gives `Fund_4(N₀)` for each pair of projective normal models. -/
theorem fundamentalOnProjective_of_hasSimultaneousLocalUniformization
    {N₀ : Set (ValuationSubring K)} (h : HasSimultaneousLocalUniformization k N₀)
    {M₀ M₁ : Set (Subalgebra k K)} (h₀ : IsProjectiveNormalModel k M₀)
    (h₁ : IsProjectiveNormalModel k M₁) : FundamentalOnProjective M₀ M₁ N₀ :=
  fundamentalOnProjective_of_simultaneous (simultaneous_of_hasSimultaneousLocalUniformization h) h₀ h₁

/-! ### Theorem 3.3: Sim gives SimLU and local uniformization -/

/-- Let `V` contain `k`, and let `s ⊆ V` be finite. Then there is an affine model `B` with `s ⊆ B ⊆ V`: the compositum of `k[s]` and a chart of a complete model that `V` contains. -/
theorem exists_isAffineModel_subset (hK : IsFunctionField k K) {V : ValuationSubring K}
    (hV : ∀ c : k, algebraMap k K c ∈ V) (s : Finset K) (hs : ∀ x ∈ s, x ∈ V) :
    ∃ B : Subalgebra k K, IsAffineModel B ∧ (∀ b : B, (b : K) ∈ V) ∧ (s : Set K) ⊆ B := by
  obtain ⟨A₀, -, hA₀, -, -⟩ := Fidelity.hasLocalUniformization_top hK ∅ (by simp)
  obtain ⟨T, -, hX, hXc, -⟩ := exists_complete_of_finite_proj (M := (∅ : Set (Subalgebra k K)))
    Set.finite_empty (by simp) hA₀
  obtain ⟨C, hC, hCV⟩ := hXc V hV
  let Vk : Subalgebra k K := { V.toSubring with algebraMap_mem' := hV }
  have hle : C ⊔ Algebra.adjoin k (s : Set K) ≤ Vk :=
    sup_le (fun x hx => hCV ⟨x, hx⟩) (Algebra.adjoin_le fun x hx => hs x hx)
  exact ⟨C ⊔ Algebra.adjoin k (s : Set K),
    isAffineModel_sup (hX.2.2.1 C hC) (Subalgebra.fg_adjoin_finset s), fun b => hle b.2,
    fun x hx => le_sup_right (a := C) (b := Algebra.adjoin k (s : Set K))
      (Algebra.subset_adjoin hx)⟩

/-- Let `N₀` be finite, and let `B V` be an affine model for each `V ∈ N₀`. Then there is a projective normal model `M` such that, for each `V ∈ N₀` with `B V ⊆ V` and each model `W` that dominates `M`, the ring `B V` is in the local ring of each chart of `W` at the center of `V`. Take the normalization of the projective closure of `Spec k[T]` for the product `T` of the sets of generators of the `B V`. -/
theorem exists_isProjectiveNormalModel_above (hK : IsFunctionField k K)
    {N₀ : Set (ValuationSubring K)} (hN₀ : N₀.Finite) (B : ValuationSubring K → Subalgebra k K)
    (hB : ∀ V ∈ N₀, IsAffineModel (B V)) :
    ∃ M : Set (Subalgebra k K), IsProjectiveNormalModel k M ∧ ∀ V ∈ N₀,
      (∀ b : B V, (b : K) ∈ V) → ∀ W : Set (Subalgebra k K), ModelDominates W M →
        ∀ C ∈ W, (∀ c : C, (c : K) ∈ V) → (B V : Set K) ⊆ centerLocalRing V C := by
  obtain ⟨A₀, -, hA₀, -, -⟩ := Fidelity.hasLocalUniformization_top hK ∅ (by simp)
  obtain ⟨T, h1, hX, hXc, hsub⟩ := exists_complete_of_finite_proj (hN₀.image B)
    (by rintro _ ⟨V, hV, rfl⟩; exact hB V hV) hA₀
  refine ⟨normalization (projModel k T), ⟨isCompleteNormalModel_normalization hX hXc, T,
    isProjectiveNormal_normalization_projModel h1⟩, ?_⟩
  intro V hV hBV W hWM C hC hCV
  obtain ⟨_, ⟨D, hD, rfl⟩, hDV, hDC⟩ := exists_center_of_modelDominates hWM hC hCV
  have hDV' : ∀ d : D, (d : K) ∈ V := fun d => hDV ⟨d, le_normalizationChart D d.2⟩
  exact (hsub (B V) ⟨V, hV, rfl⟩ D hD V hBV hDV').trans
    ((centerLocalRing_mono V (le_normalizationChart D)).trans hDC)

/-- **Theorem 3.3 of the note, 2 gives 3 (the part on local uniformization).** `Sim(N₀)` gives local uniformization for each member of `N₀` that contains `k`. Let `s ⊆ V` be finite, and let `B` be an affine model with `s ⊆ B ⊆ V`. Apply `Sim(N₀)` to a projective normal model `M` above `B`. This gives a chart `E` of `W` with a regular center of `V`, and `B` is in the local ring of `E`. The affine model `E ⊔ B` has the same local ring. This step does not use Lemma 3.2. -/
theorem hasLocalUniformization_of_simultaneous (hK : IsFunctionField k K)
    {V : ValuationSubring K} {N₀ : Set (ValuationSubring K)} (hV : V ∈ N₀)
    (hk : ∀ c : k, algebraMap k K c ∈ V) (h : Simultaneous k N₀) :
    HasLocalUniformization k V := by
  intro s hs
  obtain ⟨B, hB, hBV, hsB⟩ := exists_isAffineModel_subset hK hk s hs
  obtain ⟨M, hM, hMB⟩ := exists_isProjectiveNormalModel_above hK (Set.finite_singleton V)
    (fun _ => B) fun _ _ => hB
  obtain ⟨W, hW, hWM, hreg⟩ := h M hM
  obtain ⟨E, hE, hEV, hEreg⟩ := hreg V hV (hM.1.2.2.1 V hk)
  have hBE : (B : Set K) ⊆ centerLocalRing V E :=
    hMB V (Set.mem_singleton V) hBV W hWM E hE hEV
  have hAV := sup_subset_of_subset_centerLocalRing hEV hBE
  refine ⟨E ⊔ B, hAV, isAffineModel_sup (hW.1.2.1 E hE).1 hB.1,
    hsB.trans fun x hx => le_sup_right (a := E) (b := B) hx, ?_⟩
  exact isRegularLocalRing_of_centerLocalRing_eq hEV hAV (centerLocalRing_sup_eq hBE).symm hEreg

/-- **Theorem 3.3 of the note, 2 gives 1.** With Lemma 3.2 (`CommonAffineChart`), `Sim(N₀)` gives `SimLU(N₀)` for a finite set `N₀` of valuations that contain `k`. For each `V ∈ N₀`, let `B V` be an affine model with `S V ⊆ B V ⊆ V`. Apply `Sim(N₀)` to a projective normal model `M` above the `B V`, and take a common affine chart `A` of the output `W` for the centers of the members of `N₀`. -/
theorem hasSimultaneousLocalUniformization_of_simultaneous (hK : IsFunctionField k K)
    (hC : CommonAffineChart k K) {N₀ : Set (ValuationSubring K)} (hN₀ : N₀.Finite)
    (hk : ∀ V ∈ N₀, ∀ c : k, algebraMap k K c ∈ V) (h : Simultaneous k N₀) :
    HasSimultaneousLocalUniformization k N₀ := by
  classical
  intro S hS
  have key : ∀ V : ValuationSubring K, ∃ B : Subalgebra k K, V ∈ N₀ →
      IsAffineModel B ∧ (∀ b : B, (b : K) ∈ V) ∧ (S V : Set K) ⊆ B := by
    intro V
    by_cases hV : V ∈ N₀
    · obtain ⟨B, hB, hBV, hSB⟩ := exists_isAffineModel_subset hK (hk V hV) (S V) (hS V hV)
      exact ⟨B, fun _ => ⟨hB, hBV, hSB⟩⟩
    · exact ⟨⊥, fun h' => absurd h' hV⟩
  choose B hB using key
  obtain ⟨M, hM, hMB⟩ := exists_isProjectiveNormalModel_above hK hN₀ B fun V hV => (hB V hV).1
  obtain ⟨W, hW, hWM, hreg⟩ := h M hM
  obtain ⟨A, hA, hAN⟩ := hC W hW N₀ hN₀ hk
  refine ⟨A, hA, fun V hV => ?_⟩
  obtain ⟨hAV, C, hCW, hCV, hAC⟩ := hAN V hV
  obtain ⟨E, hE, hEV, hEreg⟩ := hreg V hV (hM.1.2.2.1 V (hk V hV))
  have hEC : centerLocalRing V E = centerLocalRing V C :=
    centerLocalRing_eq_of_isModel (isModel_of_isCompleteNormalModel hW.1) hE hCW hEV hCV
  refine ⟨hAV, ?_, isRegularLocalRing_of_centerLocalRing_eq hEV hAV (hEC.trans hAC.symm) hEreg⟩
  show (S V : Set K) ⊆ centerLocalRing V A
  rw [hAC]
  exact (hB V hV).2.2.trans (hMB V hV (hB V hV).2.1 W hWM C hCW hCV)

/-! ### One valuation -/

/-- **`SimLU` for one valuation is local uniformization** (Lemma 12.1.4, part 3, of Volume 9, and the argument of Corollary 3.5 of the note). For the direction from `SimLU({V})`, let `A` be the affine model for the set `s`, so `s` is in the local ring of `A` at the center of `V`. Then `A[s] ⊆ V` has the same local ring. -/
theorem hasSimultaneousLocalUniformization_singleton_iff {V : ValuationSubring K} :
    HasSimultaneousLocalUniformization k {V} ↔ HasLocalUniformization k V := by
  constructor
  · intro h s hs
    obtain ⟨A, hA, hAN⟩ := h (fun _ => s) fun U hU => by
      rw [Set.mem_singleton_iff.mp hU]
      exact hs
    obtain ⟨hAV, hsA, hreg⟩ := hAN V (Set.mem_singleton V)
    have hD : ((Algebra.adjoin k (s : Set K) : Subalgebra k K) : Set K) ⊆ centerLocalRing V A :=
      Algebra.adjoin_le (S := centerLocalSubalgebra V A) hsA
    have hBV := sup_subset_of_subset_centerLocalRing hAV hD
    refine ⟨A ⊔ Algebra.adjoin k (s : Set K), hBV,
      isAffineModel_sup hA (Subalgebra.fg_adjoin_finset s),
      fun x hx => le_sup_right (a := A) (b := Algebra.adjoin k (s : Set K))
        (Algebra.subset_adjoin hx), ?_⟩
    exact isRegularLocalRing_of_centerLocalRing_eq hAV hBV (centerLocalRing_sup_eq hD).symm hreg
  · intro h S hS
    obtain ⟨A, hAV, hA, hSA, hreg⟩ := h (S V) (hS V (Set.mem_singleton V))
    refine ⟨A, hA, fun U hU => ?_⟩
    rw [Set.mem_singleton_iff.mp hU]
    exact ⟨hAV, hSA.trans (Fidelity.centerLocalRing_subset V A), hreg⟩

/-- A valuation with local uniformization has `Sim({V})`. -/
theorem simultaneous_singleton_of_hasLocalUniformization {V : ValuationSubring K}
    (h : HasLocalUniformization k V) : Simultaneous k {V} :=
  simultaneous_of_hasSimultaneousLocalUniformization
    (hasSimultaneousLocalUniformization_singleton_iff.mpr h)

/-! ### Theorem 3.3: Fund_4 and local uniformization give Sim -/

/-- `Sim(N₀)`, `Sim({V})` and `Fund_4(insert V N₀)` for all pairs give `Sim(insert V N₀)`. Over `M`, let `W₀` be the output of `Sim(N₀)` and `W₁` the output of `Sim({V})`, and apply `Fund_4` to `(W₀, W₁)`. -/
theorem simultaneous_insert {V : ValuationSubring K} {N₀ : Set (ValuationSubring K)}
    (h : Simultaneous k N₀) (hV : Simultaneous k {V})
    (hF : ∀ M₀ M₁ : Set (Subalgebra k K), IsProjectiveNormalModel k M₀ →
      IsProjectiveNormalModel k M₁ → FundamentalOnProjective M₀ M₁ (insert V N₀)) :
    Simultaneous k (insert V N₀) := by
  intro M hM
  obtain ⟨W₀, hW₀, hW₀M, hreg₀⟩ := h M hM
  obtain ⟨W₁, hW₁, hW₁M, hreg₁⟩ := hV M hM
  obtain ⟨W, hW, hWW₀, -, hreg⟩ := hF W₀ W₁ hW₀ hW₁
  refine ⟨W, hW, modelDominates_trans hWW₀ hW₀M, fun U hU hUM => hreg U hU ?_⟩
  rcases hU with hU | hU
  · rw [hU] at hUM ⊢
    exact Or.inr (hreg₁ V (Set.mem_singleton V) hUM)
  · exact Or.inl (hreg₀ U hU hUM)

/-- **Theorem 3.3 of the note, 3 gives 2.** If each member of the finite set `N₀` has local uniformization, and `Fund_4(N₀)` holds for each pair of projective normal models, then `Sim(N₀)` holds. The proof is by induction on `N₀` with `simultaneous_insert`. -/
theorem simultaneous_of_forall {N₀ : Set (ValuationSubring K)} (hN₀ : N₀.Finite)
    (hLU : ∀ V ∈ N₀, HasLocalUniformization k V)
    (hF : ∀ M₀ M₁ : Set (Subalgebra k K), IsProjectiveNormalModel k M₀ →
      IsProjectiveNormalModel k M₁ → FundamentalOnProjective M₀ M₁ N₀) :
    Simultaneous k N₀ := by
  revert hLU hF
  induction N₀, hN₀ using Set.Finite.induction_on with
  | empty => exact fun _ _ => simultaneous_empty
  | @insert V N₀ _ _ ih =>
    intro hLU hF
    exact simultaneous_insert
      (ih (fun U hU => hLU U (Set.mem_insert_of_mem V hU))
        fun M₀ M₁ h₀ h₁ => (hF M₀ M₁ h₀ h₁).mono (Set.subset_insert V N₀))
      (simultaneous_singleton_of_hasLocalUniformization (hLU V (Set.mem_insert V N₀))) hF

/-- **Theorem 3.3 of the note, 2 is equivalent to 3.** For a finite set `N₀` of valuations that contain `k`, `Sim(N₀)` holds if and only if each member of `N₀` has local uniformization and `Fund_4(N₀)` holds for each pair of projective normal models. This does not use Lemma 3.2. -/
theorem simultaneous_iff (hK : IsFunctionField k K) {N₀ : Set (ValuationSubring K)}
    (hN₀ : N₀.Finite) (hk : ∀ V ∈ N₀, ∀ c : k, algebraMap k K c ∈ V) :
    Simultaneous k N₀ ↔ (∀ V ∈ N₀, HasLocalUniformization k V) ∧
      ∀ M₀ M₁ : Set (Subalgebra k K), IsProjectiveNormalModel k M₀ →
        IsProjectiveNormalModel k M₁ → FundamentalOnProjective M₀ M₁ N₀ :=
  ⟨fun h => ⟨fun V hV => hasLocalUniformization_of_simultaneous hK hV (hk V hV) h,
    fun _ _ h₀ h₁ => fundamentalOnProjective_of_simultaneous h h₀ h₁⟩,
    fun h => simultaneous_of_forall hN₀ h.1 h.2⟩

/-- **Theorem 3.3 of the note, 1 is equivalent to 2.** With Lemma 3.2 (`CommonAffineChart`), `SimLU(N₀)` holds if and only if `Sim(N₀)` holds, for a finite set `N₀` of valuations that contain `k`. -/
theorem hasSimultaneousLocalUniformization_iff_simultaneous (hK : IsFunctionField k K)
    (hC : CommonAffineChart k K) {N₀ : Set (ValuationSubring K)} (hN₀ : N₀.Finite)
    (hk : ∀ V ∈ N₀, ∀ c : k, algebraMap k K c ∈ V) :
    HasSimultaneousLocalUniformization k N₀ ↔ Simultaneous k N₀ :=
  ⟨simultaneous_of_hasSimultaneousLocalUniformization,
    hasSimultaneousLocalUniformization_of_simultaneous hK hC hN₀ hk⟩

/-! ### Corollary 3.4: the mixed case is the whole case -/

/-- **Corollary 3.4 of the note.** Let `V₁` and `V₂` have local uniformization. Then `Sim({V₁, V₂})` holds if and only if `Fund_4({V₁, V₂})` holds for each mixed pair `(M₀, M₁)`: `V₁` has a regular center on `M₀` and not on `M₁`, and `V₂` has a regular center on `M₁` and not on `M₀`. For the direction from the mixed pairs, let `W₀` and `W₁` make `V₁` and `V₂` regular over `M`. If `V₁` is regular on `W₁`, take `W₁`. If `V₂` is regular on `W₀`, take `W₀`. In the other case `(W₀, W₁)` is a mixed pair. -/
theorem simultaneous_pair_iff {V₁ V₂ : ValuationSubring K} (h₁ : HasLocalUniformization k V₁)
    (h₂ : HasLocalUniformization k V₂) :
    Simultaneous k {V₁, V₂} ↔ ∀ M₀ M₁ : Set (Subalgebra k K), IsProjectiveNormalModel k M₀ →
      IsProjectiveNormalModel k M₁ → HasRegularCenterOn V₁ M₀ → ¬ HasRegularCenterOn V₁ M₁ →
        HasRegularCenterOn V₂ M₁ → ¬ HasRegularCenterOn V₂ M₀ →
          FundamentalOnProjective M₀ M₁ {V₁, V₂} := by
  constructor
  · intro h M₀ M₁ h₀ h₁ _ _ _ _
    exact fundamentalOnProjective_of_simultaneous h h₀ h₁
  · intro h M hM
    obtain ⟨W₀, hW₀, hW₀M, hreg₀⟩ := simultaneous_singleton_of_hasLocalUniformization h₁ M hM
    obtain ⟨W₁, hW₁, hW₁M, hreg₁⟩ := simultaneous_singleton_of_hasLocalUniformization h₂ M hM
    have hr₀ : HasRegularCenterOn V₁ W₀ := hreg₀ V₁ (Set.mem_singleton V₁)
      (hM.1.2.2.1 V₁ (Fidelity.algebraMap_mem_of_hasLocalUniformization h₁))
    have hr₁ : HasRegularCenterOn V₂ W₁ := hreg₁ V₂ (Set.mem_singleton V₂)
      (hM.1.2.2.1 V₂ (Fidelity.algebraMap_mem_of_hasLocalUniformization h₂))
    have key : ∀ W : Set (Subalgebra k K), IsProjectiveNormalModel k W → ModelDominates W M →
        HasRegularCenterOn V₁ W → HasRegularCenterOn V₂ W → SimultaneousOn {V₁, V₂} M :=
      fun W hW hWM r₁ r₂ => ⟨W, hW, hWM, fun U hU _ => by
        rcases hU with hU | hU
        · rw [hU]
          exact r₁
        · rw [Set.mem_singleton_iff.mp hU]
          exact r₂⟩
    by_cases hA : HasRegularCenterOn V₁ W₁
    · exact key W₁ hW₁ hW₁M hA hr₁
    by_cases hB : HasRegularCenterOn V₂ W₀
    · exact key W₀ hW₀ hW₀M hr₀ hB
    obtain ⟨W, hW, hWW₀, -, hreg⟩ := h W₀ W₁ hW₀ hW₁ hr₀ hA hr₁ hB
    exact key W hW (modelDominates_trans hWW₀ hW₀M)
      (hreg V₁ (Set.mem_insert V₁ _) (Or.inl hr₀))
      (hreg V₂ (Set.mem_insert_of_mem V₁ (Set.mem_singleton V₂)) (Or.inr hr₁))

/-! ### Proposition 3.6: coarsenings are free -/

/-- If `V ⊆ V'` and `A ⊆ V`, then the center of `V'` on `A` is in the center of `V`. -/
theorem valuationCenter_le_valuationCenter_of_le {V V' : ValuationSubring K} (hle : V ≤ V')
    (A : Subalgebra k K) (hV' : ∀ a : A, (a : K) ∈ V') (hV : ∀ a : A, (a : K) ∈ V) :
    valuationCenter V' A hV' ≤ valuationCenter V A hV := by
  intro a ha
  rw [mem_valuationCenter_iff'] at ha ⊢
  exact (ValuationSubring.nonunits_le_nonunits (A := V) (B := V')).mpr hle ha

/-- Regularity of `B_P` depends only on the ideal `P`. -/
theorem isRegularLocalRing_atPrime_congr {B : Type*} [CommRing B] {P Q : Ideal B}
    (_hP : P.IsPrime) (_hQ : Q.IsPrime) (h : P = Q)
    (hreg : IsRegularLocalRing (Localization.AtPrime P)) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  subst h
  exact hreg

/-- Let `M` be a submonoid of `B` and `P` a prime of `B_M`. If the local ring of `B_M` at `P` is regular, then the local ring of `B` at `P ∩ B` is regular. -/
theorem isRegularLocalRing_atPrime_comap_of_localization {B : Type*} [CommRing B]
    (M : Submonoid B) (P : Ideal (Localization M)) [P.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime P)) :
    IsRegularLocalRing (Localization.AtPrime (P.comap (algebraMap B (Localization M)))) :=
  IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M P).toRingEquiv.symm

/-- **Proposition 3.6 of the note, the local step** ([KK05, Lemma 6.1]). Let `V ⊆ V'` and `A ⊆ V`. If the local ring of `A` at the center of `V` is regular, then the local ring of `A` at the center of `V'` is regular. It is a localization of the first one, and a localization of a regular local ring is regular (the theorem of Serre, `Singularity.Algebra.isRegularLocalRing_localization`). This is the proof of `TargetT.hasRegularCenter_of_le`. -/
theorem isRegularLocalRing_valuationCenter_of_le {V V' : ValuationSubring K} (hle : V ≤ V')
    {A : Subalgebra k K} (hAV : ∀ a : A, (a : K) ∈ V)
    (hreg : IsRegularLocalRing (Localization.AtPrime (valuationCenter V A hAV))) :
    IsRegularLocalRing (Localization.AtPrime (valuationCenter V' A fun a => hle (hAV a))) := by
  have hAV' : ∀ a : A, (a : K) ∈ V' := fun a => hle (hAV a)
  have hPP' := valuationCenter_le_valuationCenter_of_le hle A hAV' hAV
  have hdisj : Disjoint ((valuationCenter V A hAV).primeCompl : Set A)
      (valuationCenter V' A hAV') := by
    rw [Set.disjoint_left]
    intro a ha haP
    exact ha (hPP' haP)
  have hQ := IsLocalization.isPrime_of_isPrime_disjoint (valuationCenter V A hAV).primeCompl
    (Localization.AtPrime (valuationCenter V A hAV)) (valuationCenter V' A hAV')
    (isPrime_valuationCenter V' A hAV') hdisj
  have hcomap := IsLocalization.under_map_of_isPrime_disjoint
    (valuationCenter V A hAV).primeCompl (Localization.AtPrime (valuationCenter V A hAV))
    (isPrime_valuationCenter V' A hAV') hdisj
  have h1 := Singularity.Algebra.isRegularLocalRing_localization
    (R := Localization.AtPrime (valuationCenter V A hAV))
    ((valuationCenter V' A hAV').map (algebraMap A (Localization.AtPrime (valuationCenter V A hAV))))
  exact isRegularLocalRing_atPrime_congr _ _ hcomap
    (isRegularLocalRing_atPrime_comap_of_localization _ _ h1)

/-- **Proposition 3.6 of the note, on a model.** If `V ⊆ V'` and `V` has a regular center on `M`, then `V'` has a regular center on `M`. -/
theorem hasRegularCenterOn_of_le {V V' : ValuationSubring K} (hle : V ≤ V')
    {M : Set (Subalgebra k K)} (h : HasRegularCenterOn V M) : HasRegularCenterOn V' M := by
  obtain ⟨A, hA, hAV, hreg⟩ := h
  exact ⟨A, hA, fun a => hle (hAV a), isRegularLocalRing_valuationCenter_of_le hle hAV hreg⟩

/-- If `V ⊆ V'`, then the local ring of `A` at the center of `V` is in the local ring of `A` at the center of `V'`. -/
theorem centerLocalRing_subset_centerLocalRing_of_le {V V' : ValuationSubring K} (hle : V ≤ V')
    (A : Subalgebra k K) : centerLocalRing V A ⊆ centerLocalRing V' A := by
  rintro x ⟨a, ha, s, hs, hs0, hsV, rfl⟩
  exact ⟨a, ha, s, hs, hs0, hle hsV, rfl⟩

/-- Let `V ⊆ V'` and `x ∈ V'`. If `x⁻¹` is in the local ring of `A` at the center of `V`, then `x` is in the local ring of `A` at the center of `V'`. Write `x⁻¹ = a / s`. Then `x = s / a`, and `a⁻¹ = x s⁻¹ ∈ V'`. -/
theorem mem_centerLocalRing_of_inv_mem {V V' : ValuationSubring K} (hle : V ≤ V')
    {A : Subalgebra k K} {x : K} (hx : x⁻¹ ∈ centerLocalRing V A) (hxV' : x ∈ V') :
    x ∈ centerLocalRing V' A := by
  by_cases hx0 : x = 0
  · rw [hx0]
    exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by rw [inv_one]; exact V'.one_mem,
      (zero_div _).symm⟩
  obtain ⟨a, ha, s, hs, hs0, hsV, hxa⟩ := hx
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_div, inv_eq_zero] at hxa
    exact hx0 hxa
  have hxe : x = s / a := by
    rw [← inv_inv x, hxa, inv_div]
  refine ⟨s, hs, a, ha, ha0, ?_, hxe⟩
  have hinv : a⁻¹ = x * s⁻¹ := by
    rw [hxe, div_eq_mul_inv, mul_comm s, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
  rw [hinv]
  exact mul_mem hxV' (hle hsV)

/-- **Proposition 3.6 of the note for `Sim`.** If `V ∈ N₀` contains `k` and `V ⊆ V'`, then `Sim(N₀)` gives `Sim(insert V' N₀)`. -/
theorem Simultaneous.insert_of_le {V V' : ValuationSubring K} {N₀ : Set (ValuationSubring K)}
    (h : Simultaneous k N₀) (hV : V ∈ N₀) (hk : ∀ c : k, algebraMap k K c ∈ V) (hle : V ≤ V') :
    Simultaneous k (insert V' N₀) := by
  intro M hM
  obtain ⟨W, hW, hWM, hreg⟩ := h M hM
  refine ⟨W, hW, hWM, fun U hU hUM => ?_⟩
  rcases hU with hU | hU
  · rw [hU]
    exact hasRegularCenterOn_of_le hle (hreg V hV (hM.1.2.2.1 V hk))
  · exact hreg U hU hUM

/-- **Proposition 3.6 of the note for `Sim`.** If `V ∈ N₀` contains `k` and `V ⊆ V'`, then `Sim(insert V' N₀)` is equivalent to `Sim(N₀)`. -/
theorem simultaneous_insert_iff_of_le {V V' : ValuationSubring K} {N₀ : Set (ValuationSubring K)}
    (hV : V ∈ N₀) (hk : ∀ c : k, algebraMap k K c ∈ V) (hle : V ≤ V') :
    Simultaneous k (insert V' N₀) ↔ Simultaneous k N₀ :=
  ⟨fun h => h.mono (Set.subset_insert V' N₀), fun h => h.insert_of_le hV hk hle⟩

/-- `SimLU(N₀)` gives `SimLU` for each smaller set. -/
theorem HasSimultaneousLocalUniformization.mono {N₀ N₁ : Set (ValuationSubring K)}
    (h : HasSimultaneousLocalUniformization k N₁) (hN : N₀ ⊆ N₁) :
    HasSimultaneousLocalUniformization k N₀ := by
  classical
  intro S hS
  have hS' : ∀ V ∈ N₁, ∀ x ∈ (if V ∈ N₀ then S V else ∅), x ∈ V := by
    intro V _ x hx
    by_cases hV : V ∈ N₀
    · simp only [hV, ite_true] at hx
      exact hS V hV x hx
    · simp only [hV, ite_false] at hx
      simp at hx
  obtain ⟨A, hA, hAN⟩ := h (fun V => if V ∈ N₀ then S V else ∅) hS'
  refine ⟨A, hA, fun V hV => ?_⟩
  obtain ⟨hAV, hSA, hreg⟩ := hAN V (hN hV)
  refine ⟨hAV, ?_, hreg⟩
  simpa [hV] using hSA

/-- **Proposition 3.6 of the note for `SimLU`.** If `V ∈ N₀` and `V ⊆ V'`, then `SimLU(N₀)` gives `SimLU(insert V' N₀)`. For an element `x` of the set of `V'`, add `x` to the set of `V` if `x ∈ V`, and `x⁻¹` if not. -/
theorem HasSimultaneousLocalUniformization.insert_of_le {V V' : ValuationSubring K}
    {N₀ : Set (ValuationSubring K)} (h : HasSimultaneousLocalUniformization k N₀) (hV : V ∈ N₀)
    (hle : V ≤ V') : HasSimultaneousLocalUniformization k (insert V' N₀) := by
  classical
  intro S hS
  have hS' : ∀ U ∈ N₀, ∀ x ∈ S U ∪ (S V').image (fun y => if y ∈ U then y else y⁻¹), x ∈ U := by
    intro U hU x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS U (Set.mem_insert_of_mem V' hU) x hx
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      show (if y ∈ U then y else y⁻¹) ∈ U
      split_ifs with hy
      · exact hy
      · exact (U.mem_or_inv_mem y).resolve_left hy
  obtain ⟨A, hA, hAN⟩ :=
    h (fun U => S U ∪ (S V').image (fun y => if y ∈ U then y else y⁻¹)) hS'
  refine ⟨A, hA, fun U hU => ?_⟩
  rcases hU with hU | hU
  · rw [hU]
    obtain ⟨hAV, hSA, hreg⟩ := hAN V hV
    refine ⟨fun a => hle (hAV a), fun x hx => ?_, isRegularLocalRing_valuationCenter_of_le hle hAV hreg⟩
    have hxS : x ∈ S V' := hx
    have hmem : (if x ∈ V then x else x⁻¹) ∈ centerLocalRing V A :=
      hSA (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun y => if y ∈ V then y else y⁻¹) hxS)))
    by_cases hxV : x ∈ V
    · simp only [hxV, ite_true] at hmem
      exact centerLocalRing_subset_centerLocalRing_of_le hle A hmem
    · simp only [hxV, ite_false] at hmem
      exact mem_centerLocalRing_of_inv_mem hle hmem (hS V' (Set.mem_insert V' N₀) x hxS)
  · obtain ⟨hAU, hSA, hreg⟩ := hAN U hU
    exact ⟨hAU, fun x hx => hSA (Finset.mem_coe.mpr (Finset.mem_union_left _ hx)), hreg⟩

/-- **Proposition 3.6 of the note for `SimLU`.** If `V ∈ N₀` and `V ⊆ V'`, then `SimLU(insert V' N₀)` is equivalent to `SimLU(N₀)`. -/
theorem hasSimultaneousLocalUniformization_insert_iff_of_le {V V' : ValuationSubring K}
    {N₀ : Set (ValuationSubring K)} (hV : V ∈ N₀) (hle : V ≤ V') :
    HasSimultaneousLocalUniformization k (insert V' N₀) ↔
      HasSimultaneousLocalUniformization k N₀ :=
  ⟨fun h => h.mono (Set.subset_insert V' N₀), fun h => h.insert_of_le hV hle⟩

/-- **Proposition 3.6 of the note for local uniformization.** If `V ⊆ V'` and `V` has local uniformization, then `V'` has local uniformization. -/
theorem hasLocalUniformization_of_le {V V' : ValuationSubring K}
    (h : HasLocalUniformization k V) (hle : V ≤ V') : HasLocalUniformization k V' :=
  hasSimultaneousLocalUniformization_singleton_iff.mp
    (((hasSimultaneousLocalUniformization_singleton_iff.mpr h).insert_of_le
      (Set.mem_singleton V) hle).mono (Set.singleton_subset_iff.mpr (Set.mem_insert V' {V})))

/-! ### Proposition 3.7: divisorial valuations are free -/

/-- **Proposition 3.7 of the note.** Let `d` be a divisorial valuation of `K/k`. Then `Sim(N₀)` gives `Sim(insert d N₀)`. Let `A` be an affine model whose local ring at the center of `d` is `d`, and let `Ā` be its projective normal completion. Over `M`, apply `Sim(N₀)` to the normalized join of `M` and `Ā`. The output dominates `Ā`, so its local ring at the center of `d` is `d`, and it is regular. -/
theorem Simultaneous.insert_divisorial (hK : IsFunctionField k K) {d : ValuationSubring K}
    (hd : IsDivisorialValuation k d) {N₀ : Set (ValuationSubring K)} (h : Simultaneous k N₀) :
    Simultaneous k (insert d N₀) := by
  obtain ⟨A, hA, hAd, hAeq, hreg⟩ := exists_affine_centerLocalRing_eq hK hd
  obtain ⟨Abar, hAbar, T, hT⟩ := exists_isNormalCompletion_singleton_proj hA
  have hAbarP : IsProjectiveNormalModel k Abar := ⟨hAbar.1, T, hT⟩
  have hdAbar : HasDivisorialCenterOn d Abar :=
    hasDivisorialCenterOn_of_isNormalCompletion hAbar ⟨A, Set.mem_singleton A, hAd, hAeq, hreg⟩
  intro M hM
  have hJP := isProjectiveNormalModel_normalization_join hM hAbarP
  obtain ⟨W, hW, hWJ, hregW⟩ := h _ hJP
  have hWJ' : ModelDominates W (join M Abar) :=
    modelDominates_trans hWJ (modelDominates_normalization_join hM.1 hAbarP.1)
  refine ⟨W, hW, modelDominates_trans hWJ' (modelDominates_join_left M Abar), fun U hU hUM => ?_⟩
  rcases hU with hU | hU
  · rw [hU]
    obtain ⟨C, hC, hCd, -, hCreg⟩ := hasDivisorialCenterOn_of_modelDominates
      (isSeparatedModel_of_isCompleteNormalModel hAbarP.1) hW.1
      (modelDominates_trans hWJ' (modelDominates_join_right M Abar)) hdAbar
    exact ⟨C, hC, hCd, hCreg⟩
  · exact hregW U hU (hJP.1.2.2.1 U (T8Reductions.algebraMap_mem_of_hasCenterOn hUM))

/-- **Proposition 3.7 of the note, the pair.** If `V` has local uniformization and `d` is divisorial, then `Sim({d, V})` holds. -/
theorem simultaneous_pair_divisorial (hK : IsFunctionField k K) {d V : ValuationSubring K}
    (hd : IsDivisorialValuation k d) (hV : HasLocalUniformization k V) :
    Simultaneous k {d, V} :=
  (simultaneous_singleton_of_hasLocalUniformization hV).insert_divisorial hK hd

/-! ### Theorem 3.14: the reduction to LU^reg -/

/-- **Theorem 3.14 of the note, the step.** `Sim(N₀)` and `LU^reg` for `V` give `Sim(insert V N₀)`. Over `M`, let `W₁` be the output of `Sim(N₀)`, and apply `LU^reg` for `V` to `W₁`. The regular centers on `W₁` stay regular. -/
theorem Simultaneous.insert_of_regularPreservingLU {V : ValuationSubring K}
    {N₀ : Set (ValuationSubring K)} (h : Simultaneous k N₀) (hV : RegularPreservingLU k V) :
    Simultaneous k (insert V N₀) := by
  intro M hM
  obtain ⟨W₁, hW₁, hW₁M, hreg₁⟩ := h M hM
  obtain ⟨W, hW, hWW₁, hVW, hregW⟩ := hV W₁ hW₁
  refine ⟨W, hW, modelDominates_trans hWW₁ hW₁M, fun U hU hUM => ?_⟩
  rcases hU with hU | hU
  · rw [hU]
    exact hVW
  · exact hregW U (hreg₁ U hU hUM)

/-- **Theorem 3.14 of the note, the induction.** `Sim(N₀)` and `LU^reg` for each member of the finite set `N₁` give `Sim(N₀ ∪ N₁)`. -/
theorem Simultaneous.union_of_regularPreservingLU {N₀ N₁ : Set (ValuationSubring K)}
    (h : Simultaneous k N₀) (hN₁ : N₁.Finite) (hreg : ∀ V ∈ N₁, RegularPreservingLU k V) :
    Simultaneous k (N₀ ∪ N₁) := by
  revert hreg
  induction N₁, hN₁ using Set.Finite.induction_on with
  | empty =>
    intro _
    rwa [Set.union_empty]
  | @insert V N₁ _ _ ih =>
    intro hreg
    rw [Set.union_insert]
    exact (ih fun U hU => hreg U (Set.mem_insert_of_mem V hU)).insert_of_regularPreservingLU
      (hreg V (Set.mem_insert V N₁))

/-- **Theorem 3.14 of the note.** Let `V₁` have local uniformization, and let each member of the finite set `N₀` have `LU^reg`. Then `Sim(insert V₁ N₀)` holds. So `Fund_4(insert V₁ N₀)` holds for each pair of projective normal models (`fundamentalOnProjective_of_simultaneous`). -/
theorem simultaneous_of_regularPreservingLU {V₁ : ValuationSubring K}
    {N₀ : Set (ValuationSubring K)} (h₁ : HasLocalUniformization k V₁) (hN₀ : N₀.Finite)
    (hreg : ∀ V ∈ N₀, RegularPreservingLU k V) : Simultaneous k (insert V₁ N₀) := by
  rw [Set.insert_eq]
  exact (simultaneous_singleton_of_hasLocalUniformization h₁).union_of_regularPreservingLU hN₀ hreg

/-! ### Proposition 3.15: Fund_4 gives LU^reg -/

/-- **Proposition 3.15 of the note, part 2.** `LU^reg` for `V` over `M` holds if and only if there is a projective normal model `M₁` on which `V` has a regular center, such that `Fund_4(N_M ∪ {V})` holds for `(M, M₁)`. Here `N_M` is the set of valuations with a regular center on `M`. For the direction from `LU^reg`, take `M₁ = W`. -/
theorem regularPreservingLUOn_iff {V : ValuationSubring K} {M : Set (Subalgebra k K)} :
    RegularPreservingLUOn V M ↔ ∃ M₁ : Set (Subalgebra k K), IsProjectiveNormalModel k M₁ ∧
      HasRegularCenterOn V M₁ ∧
        FundamentalOnProjective M M₁ (insert V {U | HasRegularCenterOn U M}) := by
  constructor
  · rintro ⟨W, hW, hWM, hVW, hregW⟩
    refine ⟨W, hW, hVW, W, hW, hWM, Fidelity.modelDominates_refl W, fun U hU _ => ?_⟩
    rcases hU with hU | hU
    · rw [hU]
      exact hVW
    · exact hregW U hU
  · rintro ⟨M₁, -, hV, W, hW, hWM, -, hreg⟩
    exact ⟨W, hW, hWM, hreg V (Set.mem_insert V _) (Or.inr hV),
      fun U hU => hreg U (Set.mem_insert_of_mem V hU) (Or.inl hU)⟩

/-- **Proposition 3.15 of the note, part 1.** If `V` has a regular center on `M₁` and `Fund_4` holds for `(M, M₁)` and all valuations, then `LU^reg` for `V` holds over `M`. -/
theorem regularPreservingLUOn_of_fundamentalOnProjective {V : ValuationSubring K}
    {M M₁ : Set (Subalgebra k K)} (hV : HasRegularCenterOn V M₁)
    (h : FundamentalOnProjective M M₁ Set.univ) : RegularPreservingLUOn V M := by
  obtain ⟨W, hW, hWM, -, hreg⟩ := h
  exact ⟨W, hW, hWM, hreg V (Set.mem_univ V) (Or.inr hV),
    fun U hU => hreg U (Set.mem_univ U) (Or.inl hU)⟩

/-- **Proposition 3.15 of the note.** `Fund_4` (`T8KernelsQP.FundamentalPairProjective`) and local uniformization of `V` give `LU^reg` for `V`. Over `M`, local uniformization gives a projective normal model `M₁` on which `V` has a regular center. Then apply part 1. -/
theorem regularPreservingLU_of_fundamentalPairProjective (hF : FundamentalPairProjective k K)
    {V : ValuationSubring K} (hLU : HasLocalUniformization k V) : RegularPreservingLU k V := by
  intro M hM
  obtain ⟨M₁, hM₁, -, hreg⟩ := simultaneous_singleton_of_hasLocalUniformization hLU M hM
  exact regularPreservingLUOn_of_fundamentalOnProjective
    (hreg V (Set.mem_singleton V)
      (hM.1.2.2.1 V (Fidelity.algebraMap_mem_of_hasLocalUniformization hLU)))
    (fundamentalPairProjective_iff.mp hF M M₁ hM hM₁)

/-- **The chain after Proposition 3.15 of the note.** `Fund_4` for all pairs (`T8KernelsQP.FundamentalPairProjective`) and local uniformization of each member of the finite set `N₀` give `Sim(N₀)`: `Fund_4` gives `LU^reg` for each member, and Theorem 3.14 gives `Sim(N₀)`. -/
theorem simultaneous_of_fundamentalPairProjective (hF : FundamentalPairProjective k K)
    {N₀ : Set (ValuationSubring K)} (hN₀ : N₀.Finite)
    (hLU : ∀ V ∈ N₀, HasLocalUniformization k V) : Simultaneous k N₀ := by
  have h := (simultaneous_empty (k := k) (K := K)).union_of_regularPreservingLU hN₀
    fun V hV => regularPreservingLU_of_fundamentalPairProjective hF (hLU V hV)
  rwa [Set.empty_union] at h

end Proofs

/-! ### Theorem 3.29 -/

/-- **Theorem 3.29 of the note, the consequence for `Sim`.** `SimultaneousRankOne` gives `Sim(N₀)` for each finite set `N₀` of valuations of rank 1 and rational rank 4 of a function field of transcendence degree 4 over an algebraically closed field. Then `Fund_4(N₀)` holds for each pair of projective normal models (`fundamentalOnProjective_of_simultaneous`). -/
theorem simultaneous_of_simultaneousRankOne (h : SimultaneousRankOne.{u}) {k K : Type u}
    [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = 4) {N₀ : Set (ValuationSubring K)} (hN₀ : N₀.Finite)
    (hN : ∀ V ∈ N₀, (∀ c : k, algebraMap k K c ∈ V) ∧ ringKrullDim V = 1 ∧ rationalRank V = 4) :
    Simultaneous k N₀ :=
  simultaneous_of_hasSimultaneousLocalUniformization (h k K hK htr N₀ hN₀ hN)

end Singularity.T8FiniteFundamental
