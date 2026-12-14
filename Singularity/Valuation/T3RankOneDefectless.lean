/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3MonomialBaseDefectless
import Singularity.Valuation.T3LimitStepRF
import Singularity.Valuation.T3KnafKuhlmannFromStability
import Singularity.Valuation.T7ClassGeneral
import Singularity.Valuation.T3RankOneDim
import Singularity.Valuation.T3HRLargeProof

/-!
# The defectless henselization in rank one, with no hypothesis

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box L2. It removes the named hypothesis `Singularity.T3MonomialBaseDefectless.AbhyankarDefectlessHigherRank` from the path of Target T3.

## The uses of `AbhyankarDefectless`

Target T3 uses the named hypothesis `Singularity.T3QuotedInputs.AbhyankarDefectless` (Volume 9, Corollary 5.12.4, part 1, of the handbook) at these places, and at each place the value group of the valuation ring `W` is archimedean.

* Box L1, `Singularity.T3LimitStepRF.henselizationDefect_eq_one_of_abhyankarDefectless`. Here `W` is a valuation ring of an algebraic closure `Ω` of `K_0 = k(x)` that is compatible with a valuation ring `V` of `K` of dimension `1` (Setting RF). The value group of `V` is archimedean, and an algebraic extension keeps an archimedean value group (`Singularity.mulArchimedean_of_comap_eq`).
* Box L3, through the theorem of Knaf and Kuhlmann (`Singularity.T3QuotedInputs.KnafKuhlmannTrivialBase`). The proof of Proposition 7.4.18 (`Singularity.T3FiniteExtensionHR.exists_finite_extension_hr`) uses it only through Lemma 7.4.17, at the valuation ring of the valuation of `Ω` with values in `ℝ≥0`. The value group of this valuation ring is archimedean (`Singularity.T3FiniteExtensionHR.mulArchimedean_valuationSubring`).
* Box B7c, `Singularity.T3HRLargeProof.hrLargeOfStep_of_abhyankarDefectless`. It uses the theorem of Knaf and Kuhlmann only through Theorem 7.4.19 (`Singularity.T3RankOneDim.hrWith_fieldFn_of_temkinOver`), that is, through Proposition 7.4.18 at a valuation with values in `ℝ≥0`, as in box L3.

So the forms in rank one, `Singularity.T3QuotedInputs.AbhyankarDefectlessRankOne` and `Singularity.T3QuotedInputs.KnafKuhlmannTrivialBaseRankOne`, are sufficient for Target T3. The proof of Corollary 5.12.4, part 1, in rank one (`Singularity.T3MonomialBaseDefectless.abhyankarDefectless_of_mulArchimedean`) proves them with no hypothesis. No use needs the named hypothesis `AbhyankarDefectlessHigherRank`.

## Main results

* `abhyankarDefectlessRankOne_holds`: `AbhyankarDefectlessRankOne`, with no hypothesis.
* `knafKuhlmannTrivialBaseRankOne_holds`: `KnafKuhlmannTrivialBaseRankOne`, with no hypothesis.
* `mulArchimedean_of_compatible`: a valuation ring of an algebraic extension of `k(x)` that is compatible with a valuation ring of dimension `1` has an archimedean value group.
* `henselizationDefect_eq_one_of_rankOne`: the bridge of box L1 with no named hypothesis.
* `limitStepFactsRF_holds`: `Singularity.T3RationalMProof.LimitStepFactsRF r`, with no hypothesis.
* `rationalM_holds`: the field `rationalM` of `Singularity.T3Assembly.T3Hypotheses`, with no hypothesis.
* `hrWith_fieldFn_of_temkinOver_holds` and `hr_tfae_holds`: Theorem 7.4.19, the case `d = m + 1`, and Proposition 7.4.25, with the corrected theorem of Temkin `TemkinSplitDiscOver` as the only named hypothesis of the first and no named hypothesis for the second.
* `hrLargeOfStep_of_temkinOver_holds`: the named statement `Singularity.T3Assembly.HRLargeOfStep p r` (Theorem 7.4.27, part 4), with `TemkinSplitDiscOver p` as the only named hypothesis.

## References

* The handbook, Volume 9, Corollary 5.12.4, part 1, Theorem 5.11.9, part 1, Theorem 7.4.14, Lemma 7.4.17, Proposition 7.4.18, Theorem 7.4.19, Proposition 7.4.25, Theorem 7.4.27, part 4, Theorem 7.5.30 and Lemma 7.5.45.
* [KK05] H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic, Ann. Sci. École Norm. Sup. (4) 38 (2005), 833-846, Theorem 3.4.
-/

open Polynomial IntermediateField
open scoped NNReal

namespace Singularity

namespace T3RankOneDefectless

open T1DescentAssembly T3QuotedInputs T3RationalMProof T3RFKeyChain

universe u

section Defectless

/-- **Corollary 5.12.4, part 1, in rank one** (Volume 9 of the handbook, with Theorem 5.11.9, part 1, and Remark 5.11.8). The statement `AbhyankarDefectlessRankOne` holds with no hypothesis. -/
theorem abhyankarDefectlessRankOne_holds : AbhyankarDefectlessRankOne.{u} := by
  intro k Ω _ _ _ _ _ W hW hk hres m z hz0 hfree
  have := hW
  exact T3MonomialBaseDefectless.abhyankarDefectless_of_mulArchimedean k Ω W hk hres m z hz0
    hfree

/-- **The theorem of Knaf and Kuhlmann over a trivially valued base, in rank one** (Volume 9, Theorem 7.4.14 of the handbook, [KK05, Theorem 3.4]). The statement `KnafKuhlmannTrivialBaseRankOne` holds with no hypothesis. -/
theorem knafKuhlmannTrivialBaseRankOne_holds : KnafKuhlmannTrivialBaseRankOne.{u} :=
  T3KnafKuhlmannFromStability.knafKuhlmannTrivialBaseRankOne_of_abhyankarDefectlessRankOne
    abhyankarDefectlessRankOne_holds

end Defectless

/-! ### Setting RF -/

section RF

/-- **A compatible valuation ring has rank one** (Volume 9, Definition 7.5.9 of the handbook). Let `V` be a valuation ring of `K` of dimension `1`, let `K₀` be an intermediate field of `K / k`, and let `W` be a valuation ring of an algebraic extension `Ω` of `K₀` that is compatible with `V` on `K₀`. Then the value group of `W` is archimedean. -/
theorem mulArchimedean_of_compatible {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V : ValuationSubring K} (hV : ringKrullDim V = 1) (K₀ : IntermediateField k K)
    {Ω : Type u} [Field Ω] [Algebra K₀ Ω] [Algebra.IsAlgebraic K₀ Ω] (W : ValuationSubring Ω)
    (hcmp : ∀ a b : K₀, W.valuation (algebraMap K₀ Ω a) ≤ W.valuation (algebraMap K₀ Ω b) ↔
      V.valuation (a : K) ≤ V.valuation (b : K)) :
    MulArchimedean W.ValueGroupˣ := by
  have hc : W.comap (algebraMap K₀ Ω) = V.comap (algebraMap K₀ K) := by
    ext a
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    show algebraMap K₀ Ω a ∈ W ↔ (a : K) ∈ V
    rw [← W.valuation_le_one_iff, ← V.valuation_le_one_iff]
    have h1 := hcmp a 1
    rwa [map_one, IntermediateField.coe_one, map_one] at h1
  have := T7ClassGeneral.mulArchimedean_valueGroup_comap V (algebraMap K₀ K) hV
  exact Singularity.mulArchimedean_of_comap_eq (V.comap (algebraMap K₀ K)) hc

/-- **The bridge of box L1 with no named hypothesis** (Volume 9, Corollary 5.12.4, part 1, of the handbook). This is `Singularity.T3LimitStepRF.henselizationDefect_eq_one_of_abhyankarDefectless` with the condition `ringKrullDim V = 1` in place of the named hypothesis `AbhyankarDefectless`. The value group of `W` is archimedean (`mulArchimedean_of_compatible`), so `abhyankarDefectlessRankOne_holds` applies at `W`. -/
theorem henselizationDefect_eq_one_of_rankOne
    {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {V : ValuationSubring K}
    [Algebra k V] [IsScalarTower k V K] (hV : ringKrullDim V = 1)
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V))) {r : ℕ}
    {x : Fin r → K} (hx : ∀ i, x i ≠ 0) (hfree : HasFreeValues V x) (K₀ : IntermediateField k K)
    (hxK : ∀ i, x i ∈ K₀) (hK₀ : K₀ ≤ adjoin k (Set.range x)) {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] [Algebra K₀ Ω] [Algebra.IsAlgebraic K₀ Ω] (W : ValuationSubring Ω)
    (hcmp : ∀ a b : K₀, W.valuation (algebraMap K₀ Ω a) ≤ W.valuation (algebraMap K₀ Ω b) ↔
      V.valuation (a : K) ≤ V.valuation (b : K))
    (L : IntermediateField K₀ Ω) [FiniteDimensional K₀ L] :
    henselizationDefect W L = 1 :=
  T3LimitStepRF.henselizationDefect_eq_one_of_isDefectlessIn hres hx hfree K₀ hxK hK₀ W
    (abhyankarDefectlessRankOne_holds k Ω W (mulArchimedean_of_compatible hV K₀ W hcmp)) hcmp L

/-- **`LimitStepFactsRF` with no hypothesis** (Volume 9, Lemma 7.5.45 and Corollary 5.12.4, part 1, of the handbook, with Definition 7.5.9). This is `Singularity.T3LimitStepRF.limitStepFactsRF_of_defectless` with no named hypothesis. The valuation ring `V` of Setting RF has dimension `1`, so `henselizationDefect_eq_one_of_rankOne` applies. -/
theorem limitStepFactsRF_holds {r : ℕ} : LimitStepFactsRF.{u} r := by
  intro k K _ _ _ _ V _ _ hV hres x w hx hfree _
  refine T3LimitStepRF.limitStepFacts_of_defectless (fun a δ ha hδ => ?_) ?_
  · obtain ⟨y, rfl⟩ := V.valuation_surjective δ
    have hy : y ≠ 0 := by
      rintro rfl
      exact hδ (map_zero _)
    simp only [rfValuation_apply, aeval_C, IntermediateField.algebraMap_apply] at ha ⊢
    exact exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV ha hy
  · intro Ω _ _ _ _ W hcmp L hL
    refine henselizationDefect_eq_one_of_rankOne hV hres hx hfree (adjoin k (Set.range x))
      (fun i => subset_adjoin k _ ⟨i, rfl⟩) le_rfl W (fun a b => ?_) L
    rw [hcmp]
    simp only [rfValuation_apply, aeval_C, IntermediateField.algebraMap_apply]

/-- **The field `rationalM` with no hypothesis** (Volume 9, Theorem 7.5.30 of the handbook, with Lemma 7.5.45 and Corollary 5.12.4, part 1). The statement `RationalM p r`, which is the field `rationalM` of `Singularity.T3Assembly.T3Hypotheses`, holds with no named hypothesis. -/
theorem rationalM_holds {p r : ℕ} : T3Assembly.RationalM.{u} p r :=
  rationalM_of_limitStepFactsRF limitStepFactsRF_holds

end RF

/-! ### Theorem 7.4.19 and Proposition 7.4.25 -/

section Main

open T3SeparableTower T3FrobeniusLink T3ClosurePDegree T3CompletionDegree T3BaseChangeHR
  T3BaseChangeSplit T3HRCriterionSplit T3AxSenTate T3PerturbGenerators

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

/-- **Theorem 7.4.19, the case `d = m + 1`, with the theorem of Temkin as the only named hypothesis** (Volume 9 of the handbook, which is Theorem 6.9.9). This is `Singularity.T3RankOneDim.hrWith_fieldFn_of_temkinOver` with no hypothesis on the theorem of Knaf and Kuhlmann, which holds in rank one by `knafKuhlmannTrivialBaseRankOne_holds`. The named hypothesis is the corrected theorem of Temkin, `TemkinSplitDiscOver`. -/
theorem hrWith_fieldFn_of_temkinOver_holds (hT : TemkinSplitDiscOver.{u} p) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG) {x : Fin m → Ω} (hxF : ∀ i, x i ∈ F)
    (hx0 : ∀ i, x i ≠ 0) (hx : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring x)
    {t : Ω} (htF : t ∈ F) (hind : AlgebraicIndependent k (pairFamily x t))
    (hsep : ∀ z ∈ F, IsSeparable (adjoin k (insert t (Set.range x))) z)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ genField k x,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ N) =
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b)
    (hd : T3CompletionDegree.pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u : Fin m → Ω, (∀ i, u i ^ p ^ n = x i) →
      ∃ (y : Fin m → Ω) (T' : Ω),
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
          (fun i => y i ^ p ^ n) (T' ^ p ^ n) :=
  T3RankOneDim.hrWith_fieldFn_of_temkinOver_rankOne hT knafKuhlmannTrivialBaseRankOne_holds hm hk
    hres hFfg hxF hx0 hx htF hind hsep htor hd

/-- **Proposition 7.4.25, a criterion for HR(`F`), with no named hypothesis** (Volume 9 of the handbook, which is Proposition 6.9.14). This is `Singularity.T3RankOneDim.hr_tfae` with no hypothesis on the theorem of Knaf and Kuhlmann, which holds in rank one by `knafKuhlmannTrivialBaseRankOne_holds`. -/
theorem hr_tfae_holds (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG)
    (hd : T3CompletionDegree.pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    List.TFAE
      [∃ (y : Fin m → Ω) (t : Ω),
          HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring F.toSubfield y t,
        ∃ (x : Fin m → Ω) (t : Ω) (n : ℕ), T3HRCriterionSplit.IsAdmissible k F x t ∧ CondG p F x n,
        ∃ (x : Fin m → Ω) (t : Ω), T3HRCriterionSplit.IsAdmissible k F x t ∧ CondG p F x 0] :=
  T3RankOneDim.hr_tfae_rankOne knafKuhlmannTrivialBaseRankOne_holds hm hk hres hFfg hd

end Main

/-! ### Theorem 7.4.27, part 4 -/

/-- **The named statement `HRLargeOfStep` with the theorem of Temkin as the only named hypothesis** (Volume 9, Theorem 7.4.27, part 4, of the handbook, which is Theorem 6.11.10, part 4, with Theorem 7.4.19). The corrected theorem of Temkin (`TemkinSplitDiscOver p`) gives `Singularity.T3Assembly.HRLargeOfStep p r`. This is `Singularity.T3HRLargeProof.hrLargeOfStep_of_temkinOver` with no hypothesis on the theorem of Knaf and Kuhlmann, which holds in rank one by `knafKuhlmannTrivialBaseRankOne_holds`. -/
theorem hrLargeOfStep_of_temkinOver_holds {p r : ℕ} (hT : TemkinSplitDiscOver.{u} p) :
    T3Assembly.HRLargeOfStep.{u} p r :=
  T3HRLargeProof.hrLargeOfStep_of_temkinOver_rankOne hT knafKuhlmannTrivialBaseRankOne_holds

end T3RankOneDefectless

end Singularity
