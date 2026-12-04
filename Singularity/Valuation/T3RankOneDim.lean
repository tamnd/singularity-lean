/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3BoundedPDegree
import Singularity.Valuation.T3PerturbDischarged
import Mathlib.RingTheory.KrullDimension.LocalRing

/-!
# A real valuation has rank one

This file is part of the Lean work on Target T3 (milestone S11, issue #673), boxes B3 and B8 of the proof tree. The Setting of Chapter 7 of Volume 9 of the handbook has a valuation `v` of `Ω` with values in `ℝ≥0` that is not trivial. The valuation ring `W` of `v` then has dimension one. This file proves this fact, and states the main results of box B3 without the hypothesis `ringKrullDim W = 1`.

## Main results

* `Singularity.T3RankOneDim.ringKrullDim_valuationSubring_eq_one`: the valuation ring of a valuation with values in `ℝ≥0` that is not trivial has dimension one.
* `Singularity.T3RankOneDim.pDegree_genField_closure_eq`: Proposition 7.2.14, without the hypothesis `ringKrullDim W = 1`.
* `Singularity.T3RankOneDim.pDegree_closure_eq_of_isAnalyticBound`: Theorem 7.2.15, the first part, without the hypothesis `ringKrullDim W = 1`.
* `Singularity.T3RankOneDim.hrWith_fieldFn_of_temkin`: Theorem 7.4.19, the case `d = m + 1`, without the hypothesis `ringKrullDim W = 1`.
* `Singularity.T3RankOneDim.hrWith_fieldFn_of_temkinOver`: the same with the corrected statement `TemkinSplitDiscOver`. The statement `TemkinSplitDisc` is false as stated.
* `Singularity.T3RankOneDim.hr_tfae`: Proposition 7.4.25, without the hypothesis `ringKrullDim W = 1`.
* `Singularity.T3RankOneDim.hrWith_fieldFn_of_temkinOver_rankOne` and `Singularity.T3RankOneDim.hr_tfae_rankOne`: the same two results with the form in rank one `KnafKuhlmannTrivialBaseRankOne` of the theorem of Knaf and Kuhlmann. `T3RankOneDefectless.lean` proves this form.

## The proof

The ring `W` is a local domain. It is not a field, because some `x` has `0 < v x < 1`, and then `x⁻¹ ∉ W`. Let `x ∈ W` be nonzero, and let `y` be in the maximal ideal, that is, `v y < 1`. The group `ℝ≥0` is archimedean, so `v y ^ n < v x` for some `n`. Then `y ^ n / x ∈ W`, and `y ^ n = x * (y ^ n / x)` lies in the ideal `(x)`. So the maximal ideal lies in the radical of each nonzero principal ideal, and `W` has dimension one (`ringKrullDim_eq_one_iff_of_isLocalRing_isDomain`).

## The scope

* The theorem of Temkin (`T3QuotedInputs.TemkinSplitDiscOver`, or the older `T3QuotedInputs.TemkinSplitDisc`, which is false as stated) and the theorem of Knaf and Kuhlmann (`T3QuotedInputs.KnafKuhlmannTrivialBase`) stay named hypotheses. They are quoted from [Tem13, Theorem 3.2.6] and [KK05, Theorem 3.4].
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 7.1: the Setting.
* The handbook, Volume 9, Section 7.2: Proposition 7.2.14 and Theorem 7.2.15.
* The handbook, Volume 9, Section 7.4: Theorem 7.4.19 and Proposition 7.4.25.
-/

open IntermediateField
open scoped NNReal

namespace Singularity

namespace T3RankOneDim

open T1DescentAssembly T3QuotedInputs T3SeparableTower T3FrobeniusLink T3ClosurePDegree
  T3CompletionDegree T3BaseChangeHR T3BaseChangeSplit T3HRCriterionSplit T3AxSenTate T3PerturbGenerators

/-- **A real valuation has rank one** (Volume 9, Section 7.1 of the handbook, the Setting). Let `v` be a valuation of a field `K` with values in `ℝ≥0` that is not trivial. Then the valuation ring of `v` has dimension one. -/
theorem ringKrullDim_valuationSubring_eq_one {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    [v.IsNontrivial] : ringKrullDim v.valuationSubring = 1 := by
  have hE := Valuation.isEquiv_valuation_valuationSubring v
  have hmax : ∀ y : v.valuationSubring,
      y ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ v y < 1 := fun y => by
    rw [ValuationSubring.valuation_lt_one_iff, hE.lt_one_iff_lt_one]
  rw [ringKrullDim_eq_one_iff_of_isLocalRing_isDomain]
  refine ⟨fun hF => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨z, hz0, hz1⟩ := Valuation.IsNontrivial.exists_val_nontrivial (v := v)
    have hz : z ≠ 0 := fun h => hz0 (by rw [h, map_zero])
    -- An element `a` with `0 < v a < 1`.
    obtain ⟨a, ha0, ha1⟩ : ∃ a : K, a ≠ 0 ∧ v a < 1 := by
      rcases lt_or_gt_of_ne hz1 with h | h
      · exact ⟨z, hz, h⟩
      · refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ h
    have haW : a ∈ v.valuationSubring := (Valuation.mem_valuationSubring_iff v a).2 ha1.le
    have hane : (⟨a, haW⟩ : v.valuationSubring) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
    have hmem : (⟨a, haW⟩ : v.valuationSubring) ∈ IsLocalRing.maximalIdeal v.valuationSubring :=
      (hmax _).2 ha1
    obtain ⟨b, hb⟩ := hF.mul_inv_cancel hane
    exact (IsLocalRing.mem_maximalIdeal _).1 hmem (IsUnit.of_mul_eq_one b hb)
  · have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    have hvx : 0 < v x := by
      rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
      exact hx0
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hvx ((hmax y).1 hy)
    have hq : (y : K) ^ n / x ∈ v.valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff, map_div₀, map_pow, div_le_one₀ hvx]
      exact hn.le
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨_, hq⟩, Subtype.ext ?_⟩⟩
    show (y : K) ^ n / x * x = (y : K) ^ n
    exact div_mul_cancel₀ _ hx0

section Wrappers

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [IsAlgClosed Ω] [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- **Bounded generators are `p`-independent in the completion** (Volume 9, Proposition 7.2.14 of the handbook, which is Proposition 6.8.11). This is `T3BoundedPIndependent.pDegree_closure_eq_of_isAnalyticBound` without the hypothesis `ringKrullDim W = 1`, which holds by `ringKrullDim_valuationSubring_eq_one`. -/
theorem pDegree_genField_closure_eq {k : Subfield Ω}
    (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x) {n : ℕ} {ζ c : Fin (n + 1) → Ω}
    (hζ : AlgebraicIndependent k ζ) (hc0 : ∀ i, c i ≠ 0)
    (hb : IsAnalyticBound k (Valued.v : Valuation Ω ℝ≥0).valuationSubring ζ c)
    (hEv : ∃ x ∈ genField k ζ, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) :
    FiniteDimensional (pthPowers (genField k ζ).topologicalClosure p)
        (genField k ζ).topologicalClosure ∧
      pDegree (genField k ζ).topologicalClosure p = p ^ (n + 1) :=
  T3BoundedPIndependent.pDegree_closure_eq_of_isAnalyticBound hk hζ hc0
    (ringKrullDim_valuationSubring_eq_one _) hb hEv

/-- **An analytic bound gives `d = m + 1`** (Volume 9, Theorem 7.2.15 of the handbook, which is Theorem 6.8.12, the first part). This is `T3BoundedPDegree.pDegree_closure_eq_of_isAnalyticBound` without the hypothesis `ringKrullDim W = 1`, which holds by `ringKrullDim_valuationSubring_eq_one`. -/
theorem pDegree_closure_eq_of_isAnalyticBound {k : Subfield Ω}
    (hk : ∀ y ∈ k, ∃ z ∈ k, z ^ p = y) {r : ℕ} (x : Fin r → Ω) {m : ℕ}
    {ζ c : Fin (m + 1) → Ω} (hζ : AlgebraicIndependent k ζ)
    (hζF : ∀ j, ζ j ∈ (genField k x).topologicalClosure)
    (hFζ : genField k x ≤ algClosure (genField k ζ))
    (hFv : ∃ y ∈ genField k x, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1) (hc0 : ∀ i, c i ≠ 0)
    (hb : IsAnalyticBound k (Valued.v : Valuation Ω ℝ≥0).valuationSubring ζ c) :
    pDegree (genField k x).topologicalClosure p = p ^ (m + 1) :=
  T3BoundedPDegree.pDegree_closure_eq_of_isAnalyticBound hk x hζ hζF hFζ hFv hc0
    (ringKrullDim_valuationSubring_eq_one _) hb

end Wrappers

section Main

universe u

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

/-- **Theorem 7.4.19, the case `d = m + 1`, over `k`, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9 of the handbook, which is Theorem 6.9.9). This is `hrWith_fieldFn_of_temkinOver` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. The theorem `Singularity.T3RankOneDefectless.hrWith_fieldFn_of_temkinOver_holds` removes this hypothesis. -/
theorem hrWith_fieldFn_of_temkinOver_rankOne (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBaseRankOne.{u}) (hm : 0 < m)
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
  T3PerturbDischarged.hrWith_fieldFn_of_temkinOver_rankOne hT hKK
    (ringKrullDim_valuationSubring_eq_one _) hm hk hres hFfg hxF hx0 hx htF hind hsep htor hd

/-- **Theorem 7.4.19, the case `d = m + 1`** (Volume 9 of the handbook, which is Theorem 6.9.9). This is `T3PerturbDischarged.hrWith_fieldFn_of_temkin` without the hypothesis `ringKrullDim W = 1`, which holds by `ringKrullDim_valuationSubring_eq_one`. The theorem of Temkin and the theorem of Knaf and Kuhlmann are the named hypotheses. -/
theorem hrWith_fieldFn_of_temkin (hT : TemkinSplitDisc.{u} p) (hKK : KnafKuhlmannTrivialBase.{u})
    (hm : 0 < m)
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
  T3PerturbDischarged.hrWith_fieldFn_of_temkin hT hKK (ringKrullDim_valuationSubring_eq_one _) hm
    hk hres hFfg hxF hx0 hx htF hind hsep htor hd

/-- **Proposition 7.4.25, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9 of the handbook, which is Proposition 6.9.14). This is `hr_tfae` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. The theorem `Singularity.T3RankOneDefectless.hr_tfae_holds` removes this hypothesis. -/
theorem hr_tfae_rankOne (hKK : KnafKuhlmannTrivialBaseRankOne.{u}) (hm : 0 < m)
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
  T3PerturbDischarged.hr_tfae_rankOne hKK (ringKrullDim_valuationSubring_eq_one _) hm hk hres
    hFfg hd

/-- **Theorem 7.4.19, the case `d = m + 1`, over `k`** (Volume 9 of the handbook, which is Theorem 6.9.9). This is `T3PerturbDischarged.hrWith_fieldFn_of_temkinOver` without the hypothesis `ringKrullDim W = 1`, which holds by `ringKrullDim_valuationSubring_eq_one`. The corrected theorem of Temkin (`TemkinSplitDiscOver`) and the theorem of Knaf and Kuhlmann are the named hypotheses. -/
theorem hrWith_fieldFn_of_temkinOver (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBase.{u})
    (hm : 0 < m)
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
  T3PerturbDischarged.hrWith_fieldFn_of_temkinOver hT hKK (ringKrullDim_valuationSubring_eq_one _)
    hm hk hres hFfg hxF hx0 hx htF hind hsep htor hd

/-- **Proposition 7.4.25, a criterion for HR(`F`)** (Volume 9 of the handbook, which is Proposition 6.9.14). This is `T3PerturbDischarged.hr_tfae` without the hypothesis `ringKrullDim W = 1`, which holds by `ringKrullDim_valuationSubring_eq_one`. The theorem of Knaf and Kuhlmann is the named hypothesis. -/
theorem hr_tfae (hKK : KnafKuhlmannTrivialBase.{u}) (hm : 0 < m)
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
  hr_tfae_rankOne hKK.rankOne hm hk hres hFfg hd

end Main

end T3RankOneDim

end Singularity
