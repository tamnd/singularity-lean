/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3HRCriterionSplit
import Singularity.Valuation.T3PerturbGenerators

/-!
# Theorem 7.4.19 and Proposition 7.4.25 without the perturbation hypothesis

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree. The case `d = m + 1` of Theorem 7.4.19 of Volume 9 of the handbook (Theorem 6.9.9) and Proposition 7.4.25 (Proposition 6.9.14) take the perturbation of generators, Theorem 3.52.6, as the named hypothesis `T3QuotedInputs.PerturbationOfGenerators`. That statement is proved in `T3PerturbGenerators` (`perturbationOfGenerators_holds`). This file states the two results without it.

## Main results

* `Singularity.T3PerturbDischarged.hrWith_fieldFn_of_temkin`: Theorem 7.4.19, the case `d = m + 1`, with the theorem of Temkin and the theorem of Knaf and Kuhlmann as the named hypotheses.
* `Singularity.T3PerturbDischarged.hrWith_fieldFn_of_temkinOver`: the same with the corrected statement `TemkinSplitDiscOver`. The statement `TemkinSplitDisc` is false as stated.
* `Singularity.T3PerturbDischarged.hr_tfae`: Proposition 7.4.25, with the theorem of Knaf and Kuhlmann as the named hypothesis.
* `Singularity.T3PerturbDischarged.hrWith_fieldFn_of_temkinOver_rankOne` and `Singularity.T3PerturbDischarged.hr_tfae_rankOne`: the same two results with the form in rank one `KnafKuhlmannTrivialBaseRankOne` of the theorem of Knaf and Kuhlmann.

## The proof

Each result is the result of `T3BaseChangeSplit` or `T3HRCriterionSplit` with `T3PerturbGenerators.perturbationOfGenerators_holds` for the hypothesis `PerturbationOfGenerators`. The analytic bound comes from Theorem 7.2.15 (`T3DistanceBound.exists_isAnalyticBound`).

## The scope

* The theorem of Temkin (`T3QuotedInputs.TemkinSplitDiscOver`, or the older `T3QuotedInputs.TemkinSplitDisc`, which is false as stated) and the theorem of Knaf and Kuhlmann (`T3QuotedInputs.KnafKuhlmannTrivialBase`) stay named hypotheses. They are quoted from [Tem13, Theorem 3.2.6] and [KK05, Theorem 3.4].
* The hypothesis `ringKrullDim W = 1` says that the valuation has rank one. It is a hypothesis of the Setting.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.19 (Theorem 6.9.9) and Proposition 7.4.25 (Proposition 6.9.14).
* The handbook, Volume 9, Section 3.52: Theorem 3.52.6.
-/

open IntermediateField
open scoped NNReal

namespace Singularity

namespace T3PerturbDischarged

open T1DescentAssembly T3QuotedInputs T3SeparableTower T3FrobeniusLink T3ClosurePDegree
  T3CompletionDegree T3BaseChangeHR T3BaseChangeSplit T3HRCriterionSplit

universe u

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

/-- **Theorem 7.4.19, the case `d = m + 1`, over `k`, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9 of the handbook, which is Theorem 6.9.9). This is `hrWith_fieldFn_of_temkinOver` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. -/
theorem hrWith_fieldFn_of_temkinOver_rankOne (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBaseRankOne.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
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
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u : Fin m → Ω, (∀ i, u i ^ p ^ n = x i) →
      ∃ (y : Fin m → Ω) (T' : Ω),
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
          (fun i => y i ^ p ^ n) (T' ^ p ^ n) :=
  T3BaseChangeSplit.hrWith_fieldFn_of_temkinOver_rankOne hT hKK
    T3PerturbGenerators.perturbationOfGenerators_holds
    hW hm hk hres hFfg hxF hx0 hx htF hind hsep htor hd

/-- **Theorem 7.4.19, the case `d = m + 1`** (Volume 9 of the handbook, which is Theorem 6.9.9). Assume the theorem of Temkin in the field form and the theorem of Knaf and Kuhlmann. Let `F` be finitely generated over `k` with `d = m + 1`, let `x ∈ F^m` be nonzero with values that are linearly independent over `ℚ`, let `F` be separable over `k(x, t)`, and let each value of `F` have a power in the values of `K = k(x)`. Then there is `n₀` such that for each `n ≥ n₀` and each `u` with `u_i ^ p ^ n = x_i` there are `y ∈ F_n^m` and `T' ∈ F_n` such that HR(`F_n`) holds with `(y, T')` and HR(`E_n`) holds with `(y ^ p ^ n, T' ^ p ^ n)`. This is `T3BaseChangeSplit.hrWith_fieldFn_of_temkin` with Theorem 3.52.6 (`T3PerturbGenerators.perturbationOfGenerators_holds`). -/
theorem hrWith_fieldFn_of_temkin (hT : TemkinSplitDisc.{u} p) (hKK : KnafKuhlmannTrivialBase.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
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
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u : Fin m → Ω, (∀ i, u i ^ p ^ n = x i) →
      ∃ (y : Fin m → Ω) (T' : Ω),
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
          (fun i => y i ^ p ^ n) (T' ^ p ^ n) :=
  T3BaseChangeSplit.hrWith_fieldFn_of_temkin hT hKK T3PerturbGenerators.perturbationOfGenerators_holds
    hW hm hk hres hFfg hxF hx0 hx htF hind hsep htor hd

/-- **Proposition 7.4.25, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9 of the handbook, which is Proposition 6.9.14). This is `hr_tfae` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. -/
theorem hr_tfae_rankOne (hKK : KnafKuhlmannTrivialBaseRankOne.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    List.TFAE
      [∃ (y : Fin m → Ω) (t : Ω),
          HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring F.toSubfield y t,
        ∃ (x : Fin m → Ω) (t : Ω) (n : ℕ), IsAdmissible k F x t ∧ CondG p F x n,
        ∃ (x : Fin m → Ω) (t : Ω), IsAdmissible k F x t ∧ CondG p F x 0] :=
  T3HRCriterionSplit.hr_tfae_rankOne hKK T3PerturbGenerators.perturbationOfGenerators_holds hW hm hk
    hres hFfg hd

/-- **Theorem 7.4.19, the case `d = m + 1`, over `k`** (Volume 9 of the handbook, which is Theorem 6.9.9). Assume the corrected theorem of Temkin in the field form (`TemkinSplitDiscOver`) and the theorem of Knaf and Kuhlmann. Let `F` be finitely generated over `k` with `d = m + 1`, let `x ∈ F^m` be nonzero with values that are linearly independent over `ℚ`, let `F` be separable over `k(x, t)`, and let each value of `F` have a power in the values of `K = k(x)`. Then there is `n₀` such that for each `n ≥ n₀` and each `u` with `u_i ^ p ^ n = x_i` there are `y ∈ F_n^m` and `T' ∈ F_n` such that HR(`F_n`) holds with `(y, T')` and HR(`E_n`) holds with `(y ^ p ^ n, T' ^ p ^ n)`. This is `T3BaseChangeSplit.hrWith_fieldFn_of_temkinOver` with Theorem 3.52.6 (`T3PerturbGenerators.perturbationOfGenerators_holds`). -/
theorem hrWith_fieldFn_of_temkinOver (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBase.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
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
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u : Fin m → Ω, (∀ i, u i ^ p ^ n = x i) →
      ∃ (y : Fin m → Ω) (T' : Ω),
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
          (fun i => y i ^ p ^ n) (T' ^ p ^ n) :=
  T3BaseChangeSplit.hrWith_fieldFn_of_temkinOver hT hKK
    T3PerturbGenerators.perturbationOfGenerators_holds hW hm hk hres hFfg hxF hx0 hx htF hind hsep
    htor hd

/-- **Proposition 7.4.25, a criterion for HR(`F`)** (Volume 9 of the handbook, which is Proposition 6.9.14). Assume the theorem of Knaf and Kuhlmann, and let the Setting hold with `m > 0` and `d = m + 1`. These statements are equivalent: (1) HR(`F`) holds; (2) (G`_n`)(`x`) holds for some admissible family `x` with some `t` and some `n ≥ 0`; (3) (G`_0`)(`x`) holds for some admissible family `x` with some `t`. This is `T3HRCriterionSplit.hr_tfae` with Theorem 3.52.6 (`T3PerturbGenerators.perturbationOfGenerators_holds`). -/
theorem hr_tfae (hKK : KnafKuhlmannTrivialBase.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    List.TFAE
      [∃ (y : Fin m → Ω) (t : Ω),
          HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring F.toSubfield y t,
        ∃ (x : Fin m → Ω) (t : Ω) (n : ℕ), IsAdmissible k F x t ∧ CondG p F x n,
        ∃ (x : Fin m → Ω) (t : Ω), IsAdmissible k F x t ∧ CondG p F x 0] :=
  hr_tfae_rankOne hKK.rankOne hW hm hk hres hFfg hd

end T3PerturbDischarged

end Singularity
