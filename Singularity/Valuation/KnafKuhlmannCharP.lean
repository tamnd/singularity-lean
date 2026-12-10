/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.PerfectUniformization
import Singularity.Valuation.OpenCaseRankOne
import Singularity.Valuation.T8LUReg

/-!
# The reductions of Volumes 5 and 9 without the theorem of Knaf and Kuhlmann

Several reductions of the library took the theorem of Knaf and Kuhlmann [KK05] (`Singularity.localUniformization_abhyankar`) as a hypothesis. They use it only for Abhyankar valuations of function fields over a perfect field of characteristic `p`. Over such a field the library proves local uniformization of Abhyankar valuations, of any rank, without the hypothesis that the residue field is separably generated (`Singularity.Monomialization.hasLocalUniformization_of_isAbhyankarValuation_of_charP`, Theorem 4.3.3 of Volume 10 of the handbook over a perfect field). This file removed the hypothesis from these reductions in characteristic `p`. The library now proves the theorem of Knaf and Kuhlmann in every characteristic (`Singularity.localUniformization_abhyankar_holds` in `Singularity/Monomialization/Abhyankar/PerfectUniformization.lean`), and the reductions themselves no longer take it as a hypothesis. The theorems of this file stay as the forms in characteristic `p` whose proof does not use `localUniformization_abhyankar`.

## Main results

* `Singularity.hasLocalUniformization_of_isAbhyankarValuation_of_perfectField_of_charP`: Corollary 2.2.3 of Volume 5 over a perfect field of characteristic `p`, without the theorem of Knaf and Kuhlmann.
* `Singularity.hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW_of_charP`, `Singularity.localUniformizationPerfectInDim_four_of_problemW_rankOneReduction_of_charP`, `Singularity.hasLocalUniformization_of_outsideOpenCaseNonAbhyankar_of_rankOneReduction_of_charP`, `Singularity.resolutionDimFourCharP_of_problemW_rankOneReduction_of_charP` and `Singularity.resolutionDimFourCharP_of_problemW_rankOneReduction_fund4_of_charP`: the theorems of `Singularity/Valuation/OpenCaseRankOne.lean`, proved without `localUniformization_abhyankar`.
* `Singularity.localUniformizationPerfectInDim_four_of_problemW_nonAbhyankar_of_charP` and `Singularity.resolutionDimFourCharP_of_problemW_nonAbhyankar_of_charP`: the theorems of `Singularity/Valuation/OpenCaseNonAbhyankar.lean`, proved without `localUniformization_abhyankar`.
* `Singularity.T8LUReg.simultaneous_of_luIsoRankOneAbhyankar_of_isAbhyankarValuation_of_charP`: Theorem 3.10 of the research note on `LU^reg`, with an Abhyankar valuation `v₀`, over an algebraically closed field of characteristic `p`, without the theorem of Knaf and Kuhlmann.

## What is not proved

This file does not treat characteristic 0. The theorem of Knaf and Kuhlmann in characteristic 0, and so `localUniformization_abhyankar` itself, is proved in `Singularity/Monomialization/Abhyankar/PerfectUniformization.lean`. The other hypotheses of the reductions (Problem W, the theorem of Temkin, the monomial step, the theorem of Cossart and Piltant and the patching statements) are not proved either. The theorem of `T8LUReg` keeps the hypothesis `LUIsoRankOneAbhyankar` (Theorem 3.8 of the note).

## References

* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005).
* Volume 5, Corollary 2.2.3, Volume 9, Section 3.35, and Volume 10, Theorem 4.3.3 and Remark 13.4.6 of the handbook.
-/

universe u

namespace Singularity

open IsLocalRing Monomialization

section Corollary

variable {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]

/-- **Volume 5, Corollary 2.2.3 in characteristic `p`.** Let `k` be a perfect field of characteristic `p`. Then each Abhyankar valuation of a function field `K/k` has local uniformization. This is `Singularity.hasLocalUniformization_of_isAbhyankarValuation_of_perfectField` without the theorem of Knaf and Kuhlmann: it is `Singularity.Monomialization.hasLocalUniformization_of_isAbhyankarValuation_of_charP`. -/
theorem hasLocalUniformization_of_isAbhyankarValuation_of_perfectField_of_charP {p : ℕ}
    [Fact p.Prime] [CharP k p] (hK : IsFunctionField k K) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hV : IsAbhyankarValuation k V) : HasLocalUniformization k V :=
  hasLocalUniformization_of_isAbhyankarValuation_of_charP (p := p) hK V hV

end Corollary

section RankOne

/-- **Local uniformization of a valuation of rank 1 over a perfect field, without the theorem of Knaf and Kuhlmann.** This is `Singularity.hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW`, proved without `localUniformization_abhyankar`. The Abhyankar case is `Singularity.hasLocalUniformization_of_isAbhyankarValuation_of_perfectField_of_charP`. -/
theorem hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW_of_charP (p n : ℕ)
    [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectField k] (hW : ProblemW.{u} p n k)
    (hmono : MonomialInseparableStepRankOne.{u} p n k)
    (htem : localUniformization_inseparable.{u})
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m)
    {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = n) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (h1 : ringKrullDim V = 1) : HasLocalUniformization k V := by
  by_cases h0 : residueTrdeg k V = 0
  · have hVa : Algebra.IsAlgebraic k (ResidueField V) := (residueTrdeg_eq_zero_iff V).1 h0
    by_cases hA : IsAbhyankarValuation k V
    · exact hasLocalUniformization_of_isAbhyankarValuation_of_perfectField_of_charP (p := p) hK V
        hA
    · exact hasLocalUniformization_of_regularCenterInseparableStepRankOne p n htem
        (regularCenterInseparableStepRankOne_of_foliated p n
          (foliatedLogMonomializationRankOne_of_problemW hW) hmono)
        hK htr V ((isResidueAlgebraic_iff V).2 hVa)
        ((isBelowAbhyankar_iff_not_isAbhyankarValuation V hVa).2 hA) h1
  · exact hasLocalUniformization_of_residueTrdeg_ne_zero hlow hK htr V h0

/-- **Local uniformization in transcendence degree 4 over perfect fields, without `hout` and without the theorem of Knaf and Kuhlmann.** This is `Singularity.localUniformizationPerfectInDim_four_of_problemW_rankOneReduction`, proved without `localUniformization_abhyankar`. -/
theorem localUniformizationPerfectInDim_four_of_problemW_rankOneReduction_of_charP (p : ℕ)
    (hp : p.Prime)
    (hW : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], ProblemW.{u} p 4 k)
    (hmono : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepRankOne.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationPerfectInDim.{u} p 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have hlow := localUniformizationInDim_lt_four p hp htwo hthree
  intro k K _ _ _ _ _ hK htr V _ _
  refine rankOneReductionOverField_holds k 4 (fun K' _ _ hK' htr' V' _ _ h1 => ?_) K hK htr V
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (htr'.trans_lt Cardinal.natCast_lt_aleph0)
  have hm4 : m ≤ 4 := by
    rw [hm] at htr'
    exact_mod_cast htr'
  rcases hm4.lt_or_eq with hm4 | rfl
  · exact hlow m hm4 k K' hK' hm V'
  · exact hasLocalUniformization_of_ringKrullDim_eq_one_of_problemW_of_charP p 4 (hW k) (hmono k)
      htem hlow hK' hm V' h1

/-- **The valuations of `hout` have local uniformization, without the theorem of Knaf and Kuhlmann.** This is `Singularity.hasLocalUniformization_of_outsideOpenCaseNonAbhyankar_of_rankOneReduction`, proved without `localUniformization_abhyankar`. The hypotheses `_hV`, `_hA` and `_hO` of the class are not used. -/
theorem hasLocalUniformization_of_outsideOpenCaseNonAbhyankar_of_rankOneReduction_of_charP
    (p : ℕ) (hp : p.Prime)
    (hW : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], ProblemW.{u} p 4 k)
    (hmono : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepRankOne.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    {k K : Type u} [Field k] [CharP k p] [PerfectField k] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = 4) (V : ValuationSubring K)
    [Algebra k V] [IsScalarTower k V K] (_hV : Algebra.IsAlgebraic k (ResidueField V))
    (_hA : ¬ IsAbhyankarValuation k V) (_hO : ¬ IsOpenCaseValuation 4 k V) :
    HasLocalUniformization k V :=
  localUniformizationPerfectInDim_four_of_problemW_rankOneReduction_of_charP p hp hW hmono htem
    htwo hthree k K hK htr V

/-- **Resolution in dimension 4 from Problem W, without the outside hypothesis and without the theorem of Knaf and Kuhlmann.** This is `Singularity.resolutionDimFourCharP_of_problemW_rankOneReduction`, proved without `localUniformization_abhyankar`. The library does not prove the other hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_rankOneReduction_of_charP
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepRankOne.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} := by
  intro p hp
  refine hpatch p hp fun n hn => ?_
  rcases hn.lt_or_eq with hn | rfl
  · exact localUniformizationInDim_lt_four p hp htwo hthree n hn
  · exact hperf p hp (localUniformizationPerfectInDim_four_of_problemW_rankOneReduction_of_charP
      p hp (hW p hp) (hmono p hp) htem htwo hthree)

/-- **The main reduction without the outside hypothesis, in the `Fund_4` form, without the theorem of Knaf and Kuhlmann.** This is `Singularity.resolutionDimFourCharP_of_problemW_rankOneReduction_fund4`, proved without `localUniformization_abhyankar`. The library does not prove the other hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_rankOneReduction_fund4_of_charP
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepRankOne.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hfund : FundamentalTheoremFour.{u})
    (hreg : regularModification_of_weakLocalUniformization_fundamental_four.{u})
    (hstrong : StrongResolutionOfRegularModificationFour.{u})
    (hbase : ResolutionBaseChangeFour.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_rankOneReduction_of_charP hW htem hmono hperf htwo hthree
    (resolution_of_localUniformization_four_of_fundamental hfund hreg hstrong hbase)

end RankOne

section NonAbhyankar

/-- **Local uniformization in transcendence degree 4 over perfect fields, with the Abhyankar valuations removed from the hypothesis, without the theorem of Knaf and Kuhlmann.** This is `Singularity.localUniformizationPerfectInDim_four_of_problemW_nonAbhyankar`, proved without `localUniformization_abhyankar`. -/
theorem localUniformizationPerfectInDim_four_of_problemW_nonAbhyankar_of_charP (p : ℕ)
    (hp : p.Prime)
    (hW : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k], ProblemW.{u} p 4 k)
    (hout : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationPerfectInDim.{u} p 4 := by
  have : Fact p.Prime := ⟨hp⟩
  intro k K _ _ _ _ _ hK htr V _ _
  by_cases h0 : residueTrdeg k V = 0
  · have hVa : Algebra.IsAlgebraic k (ResidueField V) := (residueTrdeg_eq_zero_iff V).1 h0
    by_cases hA : IsAbhyankarValuation k V
    · exact hasLocalUniformization_of_isAbhyankarValuation_of_perfectField_of_charP (p := p) hK V
        hA
    · exact hasLocalUniformization_of_regularCenterInseparableStepNonAbhyankar p 4 htem
        (regularCenterInseparableStepNonAbhyankar_of_foliated p 4
          (foliatedLogMonomializationNonAbhyankar_of_problemW (hW k) (hout k)) (hmono k))
        hK htr V ((isResidueAlgebraic_iff V).2 hVa)
        ((isBelowAbhyankar_iff_not_isAbhyankarValuation V hVa).2 hA)
  · exact hasLocalUniformization_of_residueTrdeg_ne_zero
      (localUniformizationInDim_lt_four p hp htwo hthree) hK htr V h0

/-- **Resolution in dimension 4 from Problem W, with the Abhyankar valuations removed from the outside hypothesis, without the theorem of Knaf and Kuhlmann.** This is `Singularity.resolutionDimFourCharP_of_problemW_nonAbhyankar`, proved without `localUniformization_abhyankar`, so it has the hypotheses of `Singularity.resolutionDimFourCharP_of_problemW_residueAlgebraic` with a weaker outside hypothesis. The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_nonAbhyankar_of_charP
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} := by
  intro p hp
  refine hpatch p hp fun n hn => ?_
  rcases hn.lt_or_eq with hn | rfl
  · exact localUniformizationInDim_lt_four p hp htwo hthree n hn
  · exact hperf p hp (localUniformizationPerfectInDim_four_of_problemW_nonAbhyankar_of_charP p hp
      (hW p hp) (hout p hp) htem (hmono p hp) htwo hthree)

end NonAbhyankar

namespace T8LUReg

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Theorem 3.10 of the note on `LU^reg`, with an Abhyankar valuation `v₀`, in characteristic `p`.** Assume Theorem 3.8 (`LUIsoRankOneAbhyankar`), and let `k` be an algebraically closed field of characteristic `p`. Let `v₀` be an Abhyankar valuation of any rank. Then the conclusion of `Singularity.T8LUReg.simultaneous_of_luIsoRankOneAbhyankar` holds. This is `Singularity.T8LUReg.simultaneous_of_luIsoRankOneAbhyankar_of_isAbhyankarValuation` without the theorem of Knaf and Kuhlmann. -/
theorem simultaneous_of_luIsoRankOneAbhyankar_of_isAbhyankarValuation_of_charP {p : ℕ}
    [Fact p.Prime] [CharP k p] (h38 : LUIsoRankOneAbhyankar.{u}) [IsAlgClosed k]
    (hK : IsFunctionField k K) {v₀ : ValuationSubring K} [Algebra k v₀] [IsScalarTower k v₀ K]
    (hv₀ : IsAbhyankarValuation k v₀) {N₁ N₂ : Set (ValuationSubring K)} (hN₁ : N₁.Finite)
    (hA : ∀ V ∈ N₁, IsRankOneAbhyankar k V) (hN₂ : ∀ U ∈ N₂, ∃ V ∈ insert v₀ N₁, V ≤ U) :
    T8FiniteFundamental.Simultaneous k (insert v₀ N₁ ∪ N₂) :=
  simultaneous_of_luIsoRankOneAbhyankar h38 hK
    (hasLocalUniformization_of_isAbhyankarValuation_of_perfectField_of_charP (p := p) hK v₀ hv₀)
    hN₁ hA hN₂

end T8LUReg

end Singularity
