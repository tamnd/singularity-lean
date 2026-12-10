/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5TwoAgainstOne
import Singularity.Valuation.T5Descent
import Singularity.Valuation.T5Transcendental
import Singularity.Valuation.T5KindOneM
import Singularity.Valuation.T5ExchangeCellFour
import Singularity.Valuation.T5FirstCoordinate
import Singularity.Valuation.T5CoefficientCriterion
import Singularity.Valuation.HahnAlgClosed.Consequences
import Singularity.Valuation.EtaleExchange.ExchangeFailureHolds
import Singularity.Valuation.T5HenselRelAlg

/-!
# Target T5 with the proved named statements removed

This file is a step to Target T5 of the milestone S13 (issue #678). Some named statements that the T5 files take as hypotheses are now proved with no hypothesis:

* `TwoAgainstOne` (Theorem 9.8.4, `Singularity.T5TwoAgainstOne.twoAgainstOne_holds`).
* `ExchangeFailureFieldExists` (the field `F_ex` of Theorem 9.71.8, `Singularity.T5ExchangeFailureHahn.exchangeFailureFieldExists_holds`), with the steps `CriterionPartThree`, `CompletionDerivation`, `EtaleExchangeRoot`, `ClosureFormFails`, `FirstGeneratorTranscendental`, `AlgebraicPartInfiniteSecond` (`algebraicPartInfiniteSecond_holds` below), `AlgebraicPartSeparable`, `AlgebraicPartLinearDisjoint`, `SeparablePartDegree`, `SecondLevelTowerDegree`, `FiniteOverClosedIsClosed`, `FirstLevelAlgebraicDistance`, `SecondLevelImmediate` and `FirstGeneratorInPowerField`.
* `HahnAlgClosed` (`Singularity.T5HahnAlgClosed.hahnAlgClosed`).
* `HenselizationRelAlgClosed` (Theorem 9.4.10, part A4, `Singularity.T5HenselRelAlg.henselizationRelAlgClosed_holds`).
* `FullPDegreeTauOneEmpty` (`Singularity.T5TauOnePDegree.fullPDegreeTauOneEmpty_holds`) and `BoundedPartialDerivations` (`Singularity.T5GoodPairPDegree`).

This file states the main results of the files that use these statements, with the proved statements removed from the hypotheses. The old theorems are not changed. The T5 dependency tree then shows only the statements that are really open.

## The main assembly

The bundle `Singularity.T5FrobeniusGrading.T5OpenHypotheses` of the main assembly has nine fields. The four fields of the descent are proved (`Singularity.T5Descent.t5DescentOpenHypotheses_holds`), and the field WSLE follows from the two forms of (TERM) (`weakSecondLevelExchange_of_termination`). Thus the bundle is equivalent to four open statements (`t5OpenHypotheses_iff`), and these four statements give Target T5 (`targetT5_of_termination`).

## The statements that are open for Target T5

The main assembly (`targetT5_of_termination`) depends on these four named statements. They are open in the handbook (research-open):

* `Singularity.T5HenselDescent.AlgebraicTypeTerminationTauTwo`: (TERM) on cell 4 with `τ = 2`. It gives (O2) empty.
* `Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne`: (TERM) on the fields of (O) with `τ = 1`. It is equivalent to `Singularity.T5Exchange.ClassOTauOneEmpty`.
* `Singularity.T5Assembly.PurelyInseparableSecondLevel`: the purely inseparable step HR5 (Question 3.60.42).
* `Singularity.T5HenselDescent.RestrictedHenselianSkeleton`: the restricted skeleton of T5-HR.

Part T5-HR needs fewer open statements. `Singularity.T5SepNG.targetT5HR_of_sep` (Corollary 9.99.15) gives T5-HR from three research-open statements and from six formalization-open statements that are listed in the module doc of `Singularity.T5SepNG`. The three research-open statements are these:

* `Singularity.T5TermSepHR.SeparableCellTwo`: (SEP) on cell 2.
* `Singularity.T5SepNG.SeparableNoGoodPairTauTwo`: (SEP-NG) at `τ = 2` (Question 9.99.19).
* `Singularity.T5SepNG.SeparableNoGoodPairTauOne`: (SEP-NG) at `τ = 1` (Question 9.99.18). Section 9.112 of the handbook answers it, and `Singularity.T5PerfectDensity.separableNoGoodPairTauOne_holds` proves it.

This reduction does not use (TERM) or the purely inseparable step HR5. `Singularity.T5SepNG.henselianRationalTargetT5_iff_sep` proves that, relative to the formalization-open statements, T5-HR is equivalent to these three statements.

Part T5-R alone is equivalent to three statements that are also open in the handbook (`propertyMSecondLevel_iff`): `Singularity.T5ClassO.ClassOTwoEmpty` (Question 9.11.18), `Singularity.T5TauAlgebraic.ClassONOneCl` (equivalently `Singularity.T5ClassO.ClassONOne`, (N1)) and `Singularity.T5HenselDescent.ClassONTwoDisc` (equivalently `Singularity.T5ClassO.ClassONTwo`, (N2)). The other research-open statements of the T5 files are `Singularity.T5KindOneM.KindOneClassOG` (Corollary 9.77.4) and `Singularity.T5KindOne.KindTwoEmptyClassOG` (equivalently `Singularity.T5KindsTwoToFour.PropertyMKindTwo`).

These named statements are proved in the handbook or in the literature, but not in Lean (formalization-open). The main assembly does not use them. Some side results below take them as hypotheses:

* `Singularity.T5FirstLevel.DenseImmediateRoot` (Lemma 9.59.2, part 2, from the Artin-Schreier defect of Theorem 9.44.2).
* `Singularity.T5FirstLevel.CompletionRootClosed` (Corollary 9.59.5, part 1, from Corollary 9.24.8).
* `Singularity.T5FirstCoordinate.SeparableOverFirstLevelOfGenerator` (Proposition 9.59.13, part 1).
* `Singularity.T5FarFirstCoordinate.GoodPairOfSecondGeneratorSep` (Proposition 9.48.8, part (b), relative to [ER2, Lemma 4.6]).

The statements `SecondLevelExchange`, `AlgebraicTypeTermination` and `AlgebraicTypeTerminationCellFour` are false (Theorem 9.71.8). This file uses them only in their refutations.

## Main results

* `weakSecondLevelExchange_of_termination` and `t5OpenHypotheses_iff`: the bundle of the main assembly from the four open statements.
* `propertyMSecondLevel_iff`: T5-R is equivalent to (O2) empty, (N1) and (N2-disc).
* `propertyMSecondLevel_of_termination`, `henselianRationalSecondLevel_of_termination` and `targetT5_of_termination`: the two parts of Target T5 from the open statements.
* `algebraicPartInfiniteSecond_holds`: Theorem 9.71.9, part 3, for `F_ex`, with no hypothesis.
* `ExchangeFailure.criterion_first`, `ExchangeFailure.isExchangeFailureField` and `ExchangeFailure.hasPropertyM_baseField`: Theorem 9.58.2, part 1, with `i = 1`, the field `F_ex` of a setting, and the base field of box D1 (Theorem 3.47.2, part 3), with no named hypothesis.
* `hasPropertyM_of_isKindOne` and `propertyMClassOG_iff`: Theorem 9.66.6, part 3, and Corollary 9.77.4, part 1, with (N1) and (N2-disc).
* The results of `Singularity.T5HenselDescent`, `Singularity.T5ContinuousBiClosed`, `Singularity.T5ExchangeTauOne`, `Singularity.T5ExchangeForms`, `Singularity.T5KindsTwoToFour`, `Singularity.T5TauAlgebraic`, `Singularity.T5ExchangeFailure`, `Singularity.T5ExchangeCellFour`, `Singularity.T5FirstLevel`, `Singularity.T5FarFirstCoordinate`, `Singularity.T5FirstCoordinate` and `Singularity.T5CoefficientCriterion` with `TwoAgainstOne`, `ExchangeFailureFieldExists`, `HahnAlgClosed` and `HenselizationRelAlgClosed` removed, each in a namespace with the name of its file.

## References

* The handbook, Volume 9, Sections 9.8, 9.11, 9.62, 9.66, 9.71 and 9.77, and Section 3.60.
-/

open IntermediateField

open Singularity.T5HenselRelAlg (henselizationRelAlgClosed_holds)

namespace Singularity

namespace T5Unconditional

universe u

/-! ### The main assembly -/

section Assembly

variable {p : ℕ}

/-- **(O) is empty from the two forms of (TERM).** (TERM) on cell 4 with `τ = 2` gives (O2) empty, and (TERM) on the fields of (O) with `τ = 1` gives (O) empty at `τ = 1`. -/
theorem classOEmpty_of_termination (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (hT1 : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p) : T5ClassO.ClassOEmpty.{u} p :=
  T5Exchange.classOEmpty_of_classOTauOneEmpty
    (T5TwoAgainstOne.classOTauOneEmpty_of_algebraicTypeTerminationClassOTauOne hT1)
    (T5TwoAgainstOne.classOTwoEmpty_of_algebraicTypeTerminationTauTwo hT2)

/-- **WSLE from the two forms of (TERM).** WSLE is equivalent to "(O) is empty" (`Singularity.T5ClassO.classOEmpty_iff_weakSecondLevelExchange`). -/
theorem weakSecondLevelExchange_of_termination
    (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (hT1 : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p) :
    T5CellThree.WeakSecondLevelExchange.{u} p :=
  T5ClassO.classOEmpty_iff_weakSecondLevelExchange.1 (classOEmpty_of_termination hT2 hT1)

/-- **The bundle of the main assembly is four open statements.** The bundle `Singularity.T5FrobeniusGrading.T5OpenHypotheses` holds if and only if (TERM) on cell 4 with `τ = 2`, (TERM) on the fields of (O) with `τ = 1`, the purely inseparable step and the restricted skeleton hold. The descent is proved, and WSLE follows from the two forms of (TERM). -/
theorem t5OpenHypotheses_iff : T5FrobeniusGrading.T5OpenHypotheses.{u} p ↔
    T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p ∧
      T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p ∧
      T5Assembly.PurelyInseparableSecondLevel.{u} p ∧
      T5HenselDescent.RestrictedHenselianSkeleton.{u} p :=
  ⟨fun h => ⟨h.terminationTauTwo, h.terminationClassOTauOne, h.inseparable, h.skeleton⟩,
    fun ⟨hT2, hT1, hI, hS⟩ =>
      { toT5DescentOpenHypotheses := T5Descent.t5DescentOpenHypotheses_holds p
        exchange := weakSecondLevelExchange_of_termination hT2 hT1
        terminationTauTwo := hT2
        terminationClassOTauOne := hT1
        inseparable := hI
        skeleton := hS }⟩

/-- **Part T5-R is three open statements.** T5-R holds if and only if (O2) is empty, (N1) holds in the form with the closure and (N2-disc) holds. This is `Singularity.T5ClassO.propertyMSecondLevel_iff` with `TwoAgainstOne` (Theorem 9.8.4) and (N2-cont) discharged. -/
theorem propertyMSecondLevel_iff : PropertyMSecondLevel.{u} p ↔
    T5ClassO.ClassOTwoEmpty.{u} p ∧ T5TauAlgebraic.ClassONOneCl.{u} p ∧
      T5HenselDescent.ClassONTwoDisc.{u} p := by
  rw [T5ClassO.propertyMSecondLevel_iff,
    T5TauAlgebraic.classONOneCl_iff_classONOne (T5TwoAgainstOne.twoAgainstOne_holds p),
    T5TauOnePDegree.classONTwo_iff_classONTwoDisc]

/-- **Part T5-R from (TERM) at `τ = 2`, (N1) and (N2-disc).** (TERM) on cell 4 with `τ = 2` gives (O2) empty. -/
theorem propertyMSecondLevel_of_classONOneCl
    (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (h1 : T5TauAlgebraic.ClassONOneCl.{u} p) (h2 : T5HenselDescent.ClassONTwoDisc.{u} p) :
    PropertyMSecondLevel.{u} p :=
  propertyMSecondLevel_iff.2
    ⟨T5TwoAgainstOne.classOTwoEmpty_of_algebraicTypeTerminationTauTwo hT2, h1, h2⟩

/-- **Part T5-R from the two forms of (TERM)** (box A1 of the plan). WSLE gives the case of algebraic type, and the case of transcendental type is proved. -/
theorem propertyMSecondLevel_of_termination
    (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (hT1 : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p) :
    PropertyMSecondLevel.{u} p :=
  propertyMSecondLevel_of_cases
    (T5CellThree.propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange
      (weakSecondLevelExchange_of_termination hT2 hT1))
    (T5Transcendental.propertyMSecondLevelTranscendental_holds p)

/-- **Part T5-HR from the open statements** (box A4 of the plan). This is `Singularity.T5FrobeniusGrading.henselianRationalSecondLevel_of_restrictedSkeleton`: the grading is proved, and the restricted skeleton applies to the two forms of (TERM) and the purely inseparable step. -/
theorem henselianRationalSecondLevel_of_termination
    (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (hT1 : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hI : T5Assembly.PurelyInseparableSecondLevel.{u} p)
    (hS : T5HenselDescent.RestrictedHenselianSkeleton.{u} p) :
    T5Assembly.HenselianRationalSecondLevel.{u} p :=
  T5FrobeniusGrading.henselianRationalSecondLevel_of_restrictedSkeleton hS hT2 hT1 hI

/-- **Target T5 from the four open statements.** Parts T5-R and T5-HR hold if (TERM) on cell 4 with `τ = 2`, (TERM) on the fields of (O) with `τ = 1`, the purely inseparable step and the restricted skeleton hold. No other hypothesis is used. -/
theorem targetT5_of_termination
    (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (hT1 : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hI : T5Assembly.PurelyInseparableSecondLevel.{u} p)
    (hS : T5HenselDescent.RestrictedHenselianSkeleton.{u} p) :
    PropertyMSecondLevel.{u} p ∧ T5Assembly.HenselianRationalSecondLevel.{u} p :=
  ⟨propertyMSecondLevel_of_termination hT2 hT1,
    henselianRationalSecondLevel_of_termination hT2 hT1 hI hS⟩

/-- **Target T5 from the bundle of the main assembly.** This is `t5OpenHypotheses_iff` with `targetT5_of_termination`. -/
theorem targetT5_of_t5OpenHypotheses (h : T5FrobeniusGrading.T5OpenHypotheses.{u} p) :
    PropertyMSecondLevel.{u} p ∧ T5Assembly.HenselianRationalSecondLevel.{u} p :=
  ⟨T5FrobeniusGrading.propertyMSecondLevel_of_hypotheses h,
    T5FrobeniusGrading.henselianRationalSecondLevel_of_hypotheses h⟩

end Assembly

/-! ### A named statement of `F_ex` -/

/-- **Theorem 9.71.9, part 3, for `F_ex`** (Volume 9 of the handbook), with no hypothesis. The statement `Singularity.T5ExchangeFailureHahn.AlgebraicPartInfiniteSecond` follows from `SecondLevelTowerDegree` (`Singularity.T5ExchangeFailureHahn.algebraicPartInfiniteSecond_of`), which is proved. -/
theorem algebraicPartInfiniteSecond_holds (p : ℕ) :
    T5ExchangeFailureHahn.AlgebraicPartInfiniteSecond.{u} p :=
  T5ExchangeFailureHahn.algebraicPartInfiniteSecond_of
    (T5ExchangeFailureHahn.secondLevelTowerDegree_holds p)

/-! ### Theorem 9.66.6 and Corollary 9.77.4 with (N1) and (N2-disc) -/

namespace KindOneM

open T5Exchange T5Termination T5CellThree T5ClassO T5ExchangeTauOne T5TermSepHR T5KindsTwoToFour
  T5TauAlgebraic T5KindOneM

section Main

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

/-- **Theorem 9.66.6, part 3, at `K'`** (Volume 9 of the handbook), with (N1) and (N2-disc). This is `Singularity.T5KindOneM.hasPresentationM_of_classONOne_of_classONTwo` with the closure form of (N1) replaced by (N1) (Theorem 9.8.4) and (N2) replaced by (N2-disc). -/
theorem hasPresentationM_of_classONOne_of_classONTwo (h1 : ClassONOne.{u} p)
    (h2 : T5HenselDescent.ClassONTwoDisc.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') : HasPresentationM k W x t₁' t₂' :=
  T5KindOneM.hasPresentationM_of_classONOne_of_classONTwo
    ((classONOneCl_iff_classONOne (T5TwoAgainstOne.twoAgainstOne_holds p)).2 h1)
    (T5TauOnePDegree.classONTwo_iff_classONTwoDisc.2 h2) hp hW hk hV hG hP

/-- **Theorem 9.66.6, part 3** (Volume 9 of the handbook), with (N1) and (N2-disc). Assume (N1) and (N2-disc). Then M holds on each pair of (O)_G of kind (K1). -/
theorem hasPropertyM_of_isKindOne (h1 : ClassONOne.{u} p)
    (h2 : T5HenselDescent.ClassONTwoDisc.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (hK : IsKindOne k W x) :
    HasPropertyM k V :=
  T5KindOneM.hasPropertyM_of_isKindOne
    ((classONOneCl_iff_classONOne (T5TwoAgainstOne.twoAgainstOne_holds p)).2 h1)
    (T5TauOnePDegree.classONTwo_iff_classONTwoDisc.2 h2) hp hW hk hV hG hK

/-- **Theorem 9.66.6, part 3, the bi-closed case** (Volume 9 of the handbook), with (N2-disc). -/
theorem hasPropertyM_of_isBiClosedPresentation (h2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (a b : F)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω b) (insert (algebraMap F Ω a)
        (Set.range (algebraMap F Ω ∘ x))))))
    (hb : IsBiClosedPresentation k W x (algebraMap F Ω a) (algebraMap F Ω b)) :
    HasPropertyM k V :=
  T5KindOneM.hasPropertyM_of_isBiClosedPresentation
    (T5TauOnePDegree.classONTwo_iff_classONTwoDisc.2 h2) hp hW hk hV hG a b hle hb

/-- **Corollary 9.77.4, part 4** (Volume 9 of the handbook), with (N1) and (N2-disc). A pair of (O)_G has M if and only if it has kind (K1). -/
theorem hasPropertyM_iff_isKindOne_of_isClassOG (h1 : ClassONOne.{u} p)
    (h2 : T5HenselDescent.ClassONTwoDisc.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) :
    HasPropertyM k V ↔ IsKindOne k W x :=
  T5KindOneM.hasPropertyM_iff_isKindOne_of_isClassOG
    ((classONOneCl_iff_classONOne (T5TwoAgainstOne.twoAgainstOne_holds p)).2 h1)
    (T5TauOnePDegree.classONTwo_iff_classONTwoDisc.2 h2) hp hW hk hV hG

end Main

section Corollary

variable {p : ℕ}

/-- **Corollary 9.77.4, part 1** (Volume 9 of the handbook), with (N1) and (N2-disc). GAP`_m` holds for each `m` if and only if (N1) and (N2-disc) hold and each pair of (O)_G has kind (K1). -/
theorem propertyMClassOG_iff :
    (∀ m, PropertyMClassOG.{u} p m) ↔
      ClassONOne.{u} p ∧ T5HenselDescent.ClassONTwoDisc.{u} p ∧ ∀ m, KindOneClassOG.{u} p m := by
  rw [T5KindOneM.propertyMClassOG_iff,
    classONOneCl_iff_classONOne (T5TwoAgainstOne.twoAgainstOne_holds p),
    T5TauOnePDegree.classONTwo_iff_classONTwoDisc]

end Corollary

end KindOneM

/-! ### `T5HenselDescent` -/

namespace HenselDescent

open IntermediateField Polynomial
open T5Bridge T5Assembly T5Termination T1DescentAssembly T5CellThree T5ClassO

open T5HenselDescent

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- `T5HenselDescent.exists_isExchangePair` with `TwoAgainstOne` discharged. -/
theorem exists_isExchangePair (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (htop : adjoin k (insert t₂ (insert t₁ (Set.range x))) = ⊤) (hτ : ¬ HasTauOne k W x t₁ t₂)
    {t₁' t₂' : Ω} (h₁ : t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (h₂ : t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hH : IsHenselizationIn W.valuation (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange))
    (hg : IsGoodOver W (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) t₂') :
    ∃ s₁ : F, IsExchangePair k W x s₁ t₂' :=
  T5HenselDescent.exists_isExchangePair (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp)
    (hW := hW) (hk := hk) (hV := hV) (htop := htop) (hτ := hτ) (h₁ := h₁) (h₂ := h₂) (hH := hH)
    (hg := hg)

end

end HenselDescent

/-! ### `T5ContinuousBiClosed` -/

namespace ContinuousBiClosed

open IntermediateField Polynomial
open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5HenselDescent T5KindsTwoToFour

open T5ContinuousBiClosed

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

/-- `T5ContinuousBiClosed.isBiClosedPresentation_of_hasExchange` with `TwoAgainstOne` discharged. -/
theorem isBiClosedPresentation_of_hasExchange (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {t₁ t₂ : F}
    (hO : IsClassO k V W x t₁ t₂) (hτ : HasTauOne k W x t₁ t₂) (hE : HasExchange k W x) {a b : Ω}
    (hP : IsHenselianPresentation k W x a b) :
    IsBiClosedPresentation k W x a b :=
  T5ContinuousBiClosed.isBiClosedPresentation_of_hasExchange
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hO := hO) (hτ := hτ) (hE := hE) (hP := hP)

end

section

variable {p : ℕ}

/-- `T5ContinuousBiClosed.continuousTemkinHenselian_of_exchangeOnClassO` with `TwoAgainstOne` discharged. -/
theorem continuousTemkinHenselian_of_exchangeOnClassO (h : ExchangeOnClassO.{u} p) :
    ContinuousTemkinHenselian.{u} p :=
  T5ContinuousBiClosed.continuousTemkinHenselian_of_exchangeOnClassO
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (h := h)

end

end ContinuousBiClosed

/-! ### `T5ExchangeTauOne` -/

namespace ExchangeTauOne

open IntermediateField Polynomial
open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption

open T5ExchangeTauOne

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- `T5ExchangeTauOne.memClosure_or_memClosure` with `TwoAgainstOne` discharged. -/
theorem memClosure_or_memClosure (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hτ : HasTauOne k W x t₁ t₂)
    {s η : Ω} (hs : s ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hη : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation (adjoin k (insert s (Set.range (algebraMap F Ω ∘ x))) ⊔ adjoin k {η})) :
    (∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange, MemClosure W (adjoin k (insert s (Set.range (algebraMap F Ω ∘ x)))) z)
      ∨ ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange, MemClosure W
      (adjoin k (insert η (Set.range (algebraMap F Ω ∘ x)))) z :=
  T5ExchangeTauOne.memClosure_or_memClosure (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hτ := hτ) (hs := hs) (hη := hη) (hle := hle)

/-- `T5ExchangeTauOne.memClosure_of_hasFiniteAlgebraicDistance` with `TwoAgainstOne` discharged. -/
theorem memClosure_of_hasFiniteAlgebraicDistance (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hτ : HasTauOne k W x t₁ t₂)
    {s η : Ω} (hs : s ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hη : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation (adjoin k (insert s (Set.range (algebraMap F Ω ∘ x))) ⊔ adjoin k {η}))
    (hd : HasFiniteAlgebraicDistance W (adjoin k (insert s (Set.range (algebraMap F Ω ∘ x)))) η)
    {z : Ω} (hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    MemClosure W (adjoin k (insert η (Set.range (algebraMap F Ω ∘ x)))) z :=
  T5ExchangeTauOne.memClosure_of_hasFiniteAlgebraicDistance
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hτ := hτ) (hs := hs) (hη := hη) (hle := hle) (hd := hd) (hz := hz)

/-- `T5ExchangeTauOne.memClosure_of_isHenselianGoodPair` with `TwoAgainstOne` discharged. -/
theorem memClosure_of_isHenselianGoodPair (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂)
    (hτ : HasTauOne k W x t₁ t₂) {t₁' t₂' : Ω} (hP : IsHenselianGoodPair k W x t₁' t₂') :
    (∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange, MemClosure W (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) z)
      ∧ ¬ IsInClosure k F W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) :=
  T5ExchangeTauOne.memClosure_of_isHenselianGoodPair (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hO := hO) (hτ := hτ) (hP := hP)

/-- `T5ExchangeTauOne.exchange_fails_of_isHenselianGoodPair` with `TwoAgainstOne` discharged. -/
theorem exchange_fails_of_isHenselianGoodPair (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂)
    (hτ : HasTauOne k W x t₁ t₂) {t₁' t₂' : Ω} (hP : IsHenselianGoodPair k W x t₁' t₂') :
    MemClosure W (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) t₁' ∧ ¬ MemClosure W
      (adjoin k (Set.range (algebraMap F Ω ∘ x))) t₁' ∧ ¬ MemClosure W
      (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) t₂' :=
  T5ExchangeTauOne.exchange_fails_of_isHenselianGoodPair
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hO := hO) (hτ := hτ) (hP := hP)

/-- `T5ExchangeTauOne.not_hasExchange_of_isHenselianGoodPair` with `TwoAgainstOne` discharged. -/
theorem not_hasExchange_of_isHenselianGoodPair (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂)
    (hτ : HasTauOne k W x t₁ t₂) {t₁' t₂' : Ω} (hP : IsHenselianGoodPair k W x t₁' t₂') :
    ¬ HasExchange k W x :=
  T5ExchangeTauOne.not_hasExchange_of_isHenselianGoodPair
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hO := hO) (hτ := hτ) (hP := hP)

/-- `T5ExchangeTauOne.exchange_fails_at_base_of_isHenselianGoodPair` with `TwoAgainstOne` discharged. -/
theorem exchange_fails_at_base_of_isHenselianGoodPair (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂) {c : F}
    (hc : IsInClosure k F W (baseIn k Ω x c)) {t₁' t₂' : Ω}
    (hP : IsHenselianGoodPair k W x t₁' t₂') :
    MemClosure W (adjoin k (insert (algebraMap F Ω c) (Set.range (algebraMap F Ω ∘ x)))) t₁' ∧ ¬
      MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) t₁' ∧ ¬ MemClosure W
      (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) (algebraMap F Ω c) :=
  T5ExchangeTauOne.exchange_fails_at_base_of_isHenselianGoodPair
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hO := hO) (hc := hc) (hP := hP)

/-- `T5ExchangeTauOne.closure_ssubset_of_isHenselianGoodPair` with `TwoAgainstOne` discharged. -/
theorem closure_ssubset_of_isHenselianGoodPair (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂)
    {c : F} (hc : IsInClosure k F W (baseIn k Ω x c)) {t₁' t₂' : Ω}
    (hP : IsHenselianGoodPair k W x t₁' t₂') :
    (∀ z : Ω, MemClosure W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) z → MemClosure W (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) z)
      ∧ MemClosure W (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) t₂' ∧ ¬ MemClosure W
      (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) t₂' ∧ ∀ z : Ω, MemClosure W
      (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) z ↔ MemClosure W
      (adjoin k (insert (algebraMap F Ω c) (Set.range (algebraMap F Ω ∘ x)))) z :=
  T5ExchangeTauOne.closure_ssubset_of_isHenselianGoodPair
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hO := hO) (hc := hc) (hP := hP)

end

section

variable {p : ℕ}

/-- `T5ExchangeTauOne.classOEmpty_of_exchangeOnClassO` with `TwoAgainstOne` discharged. -/
theorem classOEmpty_of_exchangeOnClassO (hEX : ExchangeOnClassO.{u} p)
    (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (hT1 : AlgebraicTypeTerminationClassOTauOne.{u} p) :
    ClassOEmpty.{u} p :=
  T5ExchangeTauOne.classOEmpty_of_exchangeOnClassO (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hEX := hEX) (hT2 := hT2) (hT1 := hT1)

/-- `T5ExchangeTauOne.propertyMSecondLevel_of_exchangeOnClassO` with `TwoAgainstOne` discharged. -/
theorem propertyMSecondLevel_of_exchangeOnClassO (hEX : ExchangeOnClassO.{u} p)
    (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (hT1 : AlgebraicTypeTerminationClassOTauOne.{u} p) :
    PropertyMSecondLevel.{u} p :=
  T5ExchangeTauOne.propertyMSecondLevel_of_exchangeOnClassO
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hEX := hEX) (hT2 := hT2) (hT1 := hT1)

end

end ExchangeTauOne

/-! ### `T5ExchangeForms` -/

namespace ExchangeForms

open IntermediateField Polynomial
open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5KindsTwoToFour

open T5ExchangeForms

section

variable {p : ℕ}

/-- `T5ExchangeForms.classOEmpty_of_exchangeOnClassO_of_termination` with `TwoAgainstOne` discharged. -/
theorem classOEmpty_of_exchangeOnClassO_of_termination (hEX : ExchangeOnClassO.{u} p)
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hT₂ : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p) :
    ClassOEmpty.{u} p :=
  T5ExchangeForms.classOEmpty_of_exchangeOnClassO_of_termination
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hEX := hEX) (hT := hT) (hT₂ := hT₂)

/-- `T5ExchangeForms.propertyMSecondLevel_of_exchangeOnClassO_of_termination` with `TwoAgainstOne` discharged. -/
theorem propertyMSecondLevel_of_exchangeOnClassO_of_termination (hEX : ExchangeOnClassO.{u} p)
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hT₂ : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p) :
    PropertyMSecondLevel.{u} p :=
  T5ExchangeForms.propertyMSecondLevel_of_exchangeOnClassO_of_termination
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hEX := hEX) (hT := hT) (hT₂ := hT₂)

/-- `T5ExchangeForms.exchangeHenselianGoodPair_iff` with `TwoAgainstOne` discharged. -/
theorem exchangeHenselianGoodPair_iff  :
    ExchangeHenselianGoodPair.{u} p ↔ ClassOTauOneNoHenselianGoodPair.{u} p :=
  T5ExchangeForms.exchangeHenselianGoodPair_iff (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)

/-- `T5ExchangeForms.classOTauOneEmpty_of_exchangeHenselianGoodPair` with `TwoAgainstOne` discharged. -/
theorem classOTauOneEmpty_of_exchangeHenselianGoodPair
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (h : ExchangeHenselianGoodPair.{u} p) :
    ClassOTauOneEmpty.{u} p :=
  T5ExchangeForms.classOTauOneEmpty_of_exchangeHenselianGoodPair
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hT := hT) (h := h)

/-- `T5ExchangeForms.exchangeOnClassO_iff_exchangeHenselianGoodPair` with `TwoAgainstOne` discharged. -/
theorem exchangeOnClassO_iff_exchangeHenselianGoodPair
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p) :
    ExchangeOnClassO.{u} p ↔ ExchangeHenselianGoodPair.{u} p :=
  T5ExchangeForms.exchangeOnClassO_iff_exchangeHenselianGoodPair
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hT := hT)

end

end ExchangeForms

/-! ### `T5KindsTwoToFour` -/

namespace KindsTwoToFour

open IntermediateField Polynomial
open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5TermSepHR

open T5KindsTwoToFour

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

/-- `T5KindsTwoToFour.hasTauOne_fieldIn` with `TwoAgainstOne` discharged. -/
theorem hasTauOne_fieldIn (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hc : ∃ c : Ω, IsInClosure k F W (adjoin k (insert c (Set.range (algebraMap F Ω ∘ x)))))
    {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂') :
    HasTauOne k W (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
      (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') :=
  T5KindsTwoToFour.hasTauOne_fieldIn (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp)
    (hW := hW) (hk := hk) (hV := hV) (hc := hc) (hP := hP)

/-- `T5KindsTwoToFour.exists_isHenselianGoodPair_of_termination` with `TwoAgainstOne` discharged. -/
theorem exists_isHenselianGoodPair_of_termination (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) (htr : Algebra.trdeg k F = (m + 2 : ℕ))
    (hc : ∃ c : Ω, IsInClosure k F W (adjoin k (insert c (Set.range (algebraMap F Ω ∘ x)))))
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    (∃ a b : Ω, IsHenselianGoodPair k W x a b) ∨ IsDescentDatum k
      (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W :=
  T5KindsTwoToFour.exists_isHenselianGoodPair_of_termination (hT := hT)
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hX := hX) (hF := hF) (htr := htr) (hc := hc) (hC := hC) (hP := hP)

/-- `T5KindsTwoToFour.memClosure_of_isHenselianGoodPair'` with `TwoAgainstOne` discharged. -/
theorem memClosure_of_isHenselianGoodPair' (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hc : ∃ c : Ω, IsInClosure k F W (adjoin k (insert c (Set.range (algebraMap F Ω ∘ x)))))
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {u v : Ω}
    (hP : IsHenselianGoodPair k W x u v) :
    MemClosure W (adjoin k (insert v (Set.range (algebraMap F Ω ∘ x)))) u :=
  T5KindsTwoToFour.memClosure_of_isHenselianGoodPair'
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hX := hX) (hF := hF) (hc := hc) (hC := hC) (hP := hP)

/-- `T5KindsTwoToFour.isDescentDatum_fieldIn_of_isKindThree` with `TwoAgainstOne` discharged. -/
theorem isDescentDatum_fieldIn_of_isKindThree (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (h3 : IsKindThree k W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W :=
  T5KindsTwoToFour.isDescentDatum_fieldIn_of_isKindThree (hT := hT)
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hG := hG) (h3 := h3) (hP := hP)

/-- `T5KindsTwoToFour.not_isKindFourB_of_propertyMClassOTauOne` with `TwoAgainstOne` discharged. -/
theorem not_isKindFourB_of_propertyMClassOTauOne (h : PropertyMClassOTauOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) :
    ¬ IsKindFourB k W x :=
  T5KindsTwoToFour.not_isKindFourB_of_propertyMClassOTauOne
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (h := h) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hG := hG)

/-- `T5KindsTwoToFour.not_isKindFourB_of_classONOne_of_classONTwo` with `TwoAgainstOne` discharged. -/
theorem not_isKindFourB_of_classONOne_of_classONTwo (h1 : ClassONOne.{u} p) (h2 : ClassONTwo.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) :
    ¬ IsKindFourB k W x :=
  T5KindsTwoToFour.not_isKindFourB_of_classONOne_of_classONTwo
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (h1 := h1) (h2 := h2) (hp := hp) (hW := hW)
    (hk := hk) (hV := hV) (hG := hG)

/-- `T5KindsTwoToFour.not_isKindFourB_of_termination` with `TwoAgainstOne` discharged. -/
theorem not_isKindFourB_of_termination (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) :
    ¬ IsKindFourB k W x :=
  T5KindsTwoToFour.not_isKindFourB_of_termination (hT := hT)
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hG := hG)

/-- `T5KindsTwoToFour.isKindOne_or_isKindTwo_of_termination` with `TwoAgainstOne` discharged. -/
theorem isKindOne_or_isKindTwo_of_termination (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂')
    (hD' : ¬ IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W) :
    IsKindOne k W x ∨ IsKindTwo k W x :=
  T5KindsTwoToFour.isKindOne_or_isKindTwo_of_termination (hT := hT)
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hG := hG) (hP := hP) (hD' := hD')

end

section

variable {p : ℕ}

/-- `T5KindsTwoToFour.hasPropertyM_of_termination_of_propertyMKindTwo` with `TwoAgainstOne` discharged. -/
theorem hasPropertyM_of_termination_of_propertyMKindTwo
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p) (hK2 : PropertyMKindTwo.{u} p) (hp : p.Prime)
    {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F}
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂')
    (hD' : ¬ IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W) (h1 : ¬ IsKindOne k W x) :
    HasPropertyM k V :=
  T5KindsTwoToFour.hasPropertyM_of_termination_of_propertyMKindTwo (hT := hT)
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hK2 := hK2) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hG := hG) (hP := hP) (hD' := hD') (h1 := h1)

end

end KindsTwoToFour

/-! ### `T5TauAlgebraic` -/

namespace TauAlgebraic

open IntermediateField
open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5TermSepHR T5KindsTwoToFour

open T5TauAlgebraic

section

variable {p : ℕ}

/-- `T5TauAlgebraic.classONOneCl_iff_classONOne` with `TwoAgainstOne` discharged. -/
theorem classONOneCl_iff_classONOne  :
    ClassONOneCl.{u} p ↔ ClassONOne.{u} p :=
  T5TauAlgebraic.classONOneCl_iff_classONOne (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)

end

end TauAlgebraic

/-! ### `T5ExchangeFailure` -/

namespace ExchangeFailure

open IntermediateField Polynomial
open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5KindsTwoToFour T5ExchangeForms

open T5ExchangeFailure

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- `T5ExchangeFailure.not_isHenselianGoodPair` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem not_isHenselianGoodPair (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂) {a b : Ω}
    (hP : IsHenselianGoodPair k W x a b) :
    False :=
  T5ExchangeFailure.not_isHenselianGoodPair (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hE := hE) (hP := hP)

/-- `T5ExchangeFailure.not_exists_isHenselianGoodPair` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem not_exists_isHenselianGoodPair (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂) :
    ¬ ∃ a b : Ω, IsHenselianGoodPair k W x a b :=
  T5ExchangeFailure.not_exists_isHenselianGoodPair (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hE := hE)

/-- `T5ExchangeFailure.not_isGeneratingGoodPair` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem not_isGeneratingGoodPair (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂) (u v : F) :
    ¬ IsGeneratingGoodPair k V x u v :=
  T5ExchangeFailure.not_isGeneratingGoodPair (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hE := hE) (u := u) (v := v)

/-- `T5ExchangeFailure.isAlgebraicApproximationType` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem isAlgebraicApproximationType (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂) :
    IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ :=
  T5ExchangeFailure.isAlgebraicApproximationType (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hE := hE)

/-- `T5ExchangeFailure.isCellFour` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem isCellFour (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂) :
    IsRationalSecondLevel k V x t₁ t₂ ∧ HasFiniteDistance V (adjoin k (Set.range x)) t₁ ∧
      IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ ∧ ∀ u v : F, ¬
      IsGeneratingGoodPair k V x u v :=
  T5ExchangeFailure.isCellFour (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hA4 := henselizationRelAlgClosed_holds p)
    (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hE := hE)

/-- `T5ExchangeFailure.isClassO_iff_not_isDescentDatum` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem isClassO_iff_not_isDescentDatum (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂) :
    IsClassO k V W x t₁ t₂ ↔ ¬ IsDescentDatum k F W :=
  T5ExchangeFailure.isClassO_iff_not_isDescentDatum (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hE := hE)

/-- `T5ExchangeFailure.hasPropertyM_of_classOOneBiClosed` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem hasPropertyM_of_classOOneBiClosed (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂)
    (h : ClassOOneBiClosed.{u} p) :
    HasPropertyM k V :=
  T5ExchangeFailure.hasPropertyM_of_classOOneBiClosed
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hE := hE) (h := h)

/-- `T5ExchangeFailure.hasPropertyM_of_classONOne` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem hasPropertyM_of_classONOne (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂) (h : ClassONOne.{u} p) :
    HasPropertyM k V :=
  T5ExchangeFailure.hasPropertyM_of_classONOne (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hE := hE) (h := h)

/-- `T5ExchangeFailure.hasPropertyM_of_exchangeClassONOne` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem hasPropertyM_of_exchangeClassONOne (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂)
    (h : ExchangeClassONOne.{u} p) :
    HasPropertyM k V :=
  T5ExchangeFailure.hasPropertyM_of_exchangeClassONOne
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hE := hE) (h := h)

/-- `T5ExchangeFailure.hasPropertyM_of_exchangeOnClassO` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem hasPropertyM_of_exchangeOnClassO (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂)
    (h : ExchangeOnClassO.{u} p) :
    HasPropertyM k V :=
  T5ExchangeFailure.hasPropertyM_of_exchangeOnClassO (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hE := hE) (h := h)

end

section

variable {p : ℕ}

/-- `T5ExchangeFailure.not_exchangeUnrestricted` with `ExchangeFailureFieldExists` discharged. -/
theorem not_exchangeUnrestricted (hp : p.Prime) :
    ¬ ExchangeUnrestricted.{u} p :=
  T5ExchangeFailure.not_exchangeUnrestricted (hp := hp)
    (hex := T5ExchangeFailureHahn.exchangeFailureFieldExists_holds hp)

/-- `T5ExchangeFailure.not_exchangeAll` with `ExchangeFailureFieldExists` discharged. -/
theorem not_exchangeAll (hp : p.Prime) :
    ¬ ExchangeAll.{u} p :=
  T5ExchangeFailure.not_exchangeAll (hp := hp)
    (hex := T5ExchangeFailureHahn.exchangeFailureFieldExists_holds hp)

/-- `T5ExchangeFailure.not_algebraicTypeTerminationCellFour` with `TwoAgainstOne`, `ExchangeFailureFieldExists` and `HenselizationRelAlgClosed` discharged. -/
theorem not_algebraicTypeTerminationCellFour (hp : p.Prime) :
    ¬ AlgebraicTypeTerminationCellFour.{u} p :=
  T5ExchangeFailure.not_algebraicTypeTerminationCellFour (hp := hp)
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hA4 := henselizationRelAlgClosed_holds p)
    (hex := T5ExchangeFailureHahn.exchangeFailureFieldExists_holds hp)

/-- `T5ExchangeFailure.not_algebraicTypeTermination` with `TwoAgainstOne`, `ExchangeFailureFieldExists` and `HenselizationRelAlgClosed` discharged. -/
theorem not_algebraicTypeTermination (hp : p.Prime) :
    ¬ AlgebraicTypeTermination.{u} p :=
  T5ExchangeFailure.not_algebraicTypeTermination (hp := hp)
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hA4 := henselizationRelAlgClosed_holds p)
    (hex := T5ExchangeFailureHahn.exchangeFailureFieldExists_holds hp)

/-- `T5ExchangeFailure.not_secondLevelExchange` with `TwoAgainstOne`, `ExchangeFailureFieldExists` and `HenselizationRelAlgClosed` discharged. -/
theorem not_secondLevelExchange (hp : p.Prime) :
    ¬ SecondLevelExchange.{u} p :=
  T5ExchangeFailure.not_secondLevelExchange (hp := hp)
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hA4 := henselizationRelAlgClosed_holds p)
    (hex := T5ExchangeFailureHahn.exchangeFailureFieldExists_holds hp)

end

end ExchangeFailure

/-! ### `T5ExchangeCellFour` -/

namespace ExchangeCellFour

open IntermediateField Polynomial
open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5KindsTwoToFour T5ExchangeForms T5ExchangeFailure

open T5ExchangeCellFour

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- `T5ExchangeCellFour.memClosure_of_transcendental` with `TwoAgainstOne` discharged. -/
theorem memClosure_of_transcendental (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hF1 : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂))
    (hF2 : IsInClosure k F W (baseIn k Ω x t₂)) {u : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hut : Transcendental (baseIn k Ω x t₁) u) {z : Ω}
    (hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    MemClosure W (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) z :=
  T5ExchangeCellFour.memClosure_of_transcendental (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hd := hd) (hF1 := hF1) (hF2 := hF2) (hu := hu)
    (hut := hut) (hz := hz)

/-- `T5ExchangeCellFour.memClosure_baseIn_of_transcendental` with `TwoAgainstOne` discharged. -/
theorem memClosure_baseIn_of_transcendental (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hF1 : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂))
    (hF2 : IsInClosure k F W (baseIn k Ω x t₂)) {u : F}
    (hut : Transcendental (baseIn k Ω x t₁) (algebraMap F Ω u)) {v : Ω}
    (hv : v ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    MemClosure W (baseIn k Ω x u) v :=
  T5ExchangeCellFour.memClosure_baseIn_of_transcendental
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hd := hd) (hF1 := hF1) (hF2 := hF2) (hut := hut) (hv := hv)

/-- `T5ExchangeCellFour.not_isExchangePair` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem not_isExchangePair (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂) (u : F) (v : Ω) :
    ¬ IsExchangePair k W x u v :=
  T5ExchangeCellFour.not_isExchangePair (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hA4 := henselizationRelAlgClosed_holds p)
    (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hE := hE) (u := u) (v := v)

/-- `T5ExchangeCellFour.terminationInstance_iff_hasPropertyM` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem terminationInstance_iff_hasPropertyM (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂) :
    (IsClassO k V W x t₁ t₂ → HasTauOne k W x t₁ t₂ → ∃ a b : Ω, IsHenselianGoodPair k W x a b) ↔
      HasPropertyM k V :=
  T5ExchangeCellFour.terminationInstance_iff_hasPropertyM
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hE := hE)

/-- `T5ExchangeCellFour.hasPropertyM_of_terminationClassOTauOne` with `TwoAgainstOne` and `HenselizationRelAlgClosed` discharged. -/
theorem hasPropertyM_of_terminationClassOTauOne
    (hT : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) :
    HasPropertyM k V :=
  T5ExchangeCellFour.hasPropertyM_of_terminationClassOTauOne (hT := hT)
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hA4 := henselizationRelAlgClosed_holds p) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hE := hE)

/-- `T5ExchangeCellFour.isAlgebraic_of_isDescentDatum` with `TwoAgainstOne` discharged. -/
theorem isAlgebraic_of_isDescentDatum (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hF1 : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂))
    (hF2 : IsInClosure k F W (baseIn k Ω x t₂)) {B : IntermediateField k F} {η : Ω}
    (hηN : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hfin : HasFiniteAlgebraicDistance W (B.map (IsScalarTower.toAlgHom k F Ω)) η)
    (hx : ∀ i, IsAlgebraic (B.map (IsScalarTower.toAlgHom k F Ω)) (algebraMap F Ω (x i))) {b : F}
    (hb : b ∈ B) :
    IsAlgebraic (baseIn k Ω x t₁) (algebraMap F Ω b) :=
  T5ExchangeCellFour.isAlgebraic_of_isDescentDatum (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hd := hd) (hF1 := hF1) (hF2 := hF2) (hηN := hηN)
    (hfin := hfin) (hx := hx) (hb := hb)

end

end ExchangeCellFour

/-! ### `T5FirstLevel` -/

namespace FirstLevel

open IntermediateField Polynomial
open T5Bridge T5Assembly T5Termination T1DescentAssembly T5CellThree T5ClassO T5HenselDescent
  T5ExchangeBase

open T5FirstLevel

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- `T5FirstLevel.not_hasSecondGenerator_of_isClassOTwo` with `TwoAgainstOne` discharged. -/
theorem not_hasSecondGenerator_of_isClassOTwo (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hFD : FiniteFirstDistance.{u} p)
    (hG : GoodPairOfSecondGenerator.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂)
    {s₁ : Ω} (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    ¬ HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :=
  T5FirstLevel.not_hasSecondGenerator_of_isClassOTwo (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hD := hD) (hC := hC) (hFD := hFD) (hG := hG) (hp := hp) (hW := hW) (hk := hk) (hV := hV)
    (hO := hO) (hs := hs) (htr := htr) (hi := hi)

/-- `T5FirstLevel.not_amTame_and_degP_of_isClassOTwo` with `TwoAgainstOne` discharged. -/
theorem not_amTame_and_degP_of_isClassOTwo (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hR : TamePRoot.{u} p) (hT : TameTower.{u} p)
    (hS : FrameStep.{u} p) (hDe : TameDescent.{u} p) (hFD : FiniteFirstDistance.{u} p)
    (hG : GoodPairOfSecondGenerator.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂)
    {s₁ : Ω} (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁))
    (hsep : IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁ (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)) :
    ¬ (AMTame.{u} p ∧ DegP.{u} p) :=
  T5FirstLevel.not_amTame_and_degP_of_isClassOTwo (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hD := hD) (hC := hC) (hR := hR) (hT := hT) (hS := hS) (hDe := hDe) (hFD := hFD) (hG := hG)
    (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hO := hO) (hs := hs) (htr := htr) (hi := hi)
    (hsep := hsep)

/-- `T5FirstLevel.classOTwoEmpty_of_amTame_of_degP` with `TwoAgainstOne` discharged. -/
theorem classOTwoEmpty_of_amTame_of_degP (hQ : FirstCoordinateTauTwo.{u} p) (hAM : AMTame.{u} p)
    (hDP : DegP.{u} p) (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p)
    (hR : TamePRoot.{u} p) (hT : TameTower.{u} p) (hS : FrameStep.{u} p) (hDe : TameDescent.{u} p)
    (hFD : FiniteFirstDistance.{u} p) (hG : GoodPairOfSecondGenerator.{u} p) :
    ClassOTwoEmpty.{u} p :=
  T5FirstLevel.classOTwoEmpty_of_amTame_of_degP (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hQ := hQ) (hAM := hAM) (hDP := hDP) (hD := hD) (hC := hC) (hR := hR) (hT := hT) (hS := hS)
    (hDe := hDe) (hFD := hFD) (hG := hG)

end

end FirstLevel

/-! ### `T5FarFirstCoordinate` -/

namespace FarFirstCoordinate

open IntermediateField Polynomial Module
open T5Bridge T5Assembly T5CellThree T5ClassO T5HenselDescent T5FirstLevel T5ExchangeTauOne

open T5FarFirstCoordinate

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- `T5FarFirstCoordinate.not_hasSecondGenerator_of_isAlgMaximal` with `TwoAgainstOne` discharged. -/
theorem not_hasSecondGenerator_of_isAlgMaximal (hG : GoodPairOfSecondGenerator.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hE : IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    ¬ HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :=
  T5FarFirstCoordinate.not_hasSecondGenerator_of_isAlgMaximal
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hG := hG) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hO := hO) (hs := hs) (hE := hE)

/-- `T5FarFirstCoordinate.not_hasSecondGenerator_of_isSepAlgMaximal` with `TwoAgainstOne` discharged. -/
theorem not_hasSecondGenerator_of_isSepAlgMaximal (hGS : GoodPairOfSecondGeneratorSep.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hE : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    ¬ HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :=
  T5FarFirstCoordinate.not_hasSecondGenerator_of_isSepAlgMaximal
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hGS := hGS) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hO := hO) (hs := hs) (hE := hE)

/-- `T5FarFirstCoordinate.not_isHenselianPresentation_of_isAlgMaximal` with `TwoAgainstOne` discharged. -/
theorem not_isHenselianPresentation_of_isAlgMaximal (hG : GoodPairOfSecondGenerator.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hE : IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) (s : Ω) :
    ¬ IsHenselianPresentation k W x s₁ s ∧ ¬ IsHenselianPresentation k W x s s₁ :=
  T5FarFirstCoordinate.not_isHenselianPresentation_of_isAlgMaximal
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hG := hG) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hO := hO) (hE := hE) (s := s)

/-- `T5FarFirstCoordinate.not_isHenselianPresentation_of_isSepAlgMaximal` with `TwoAgainstOne` discharged. -/
theorem not_isHenselianPresentation_of_isSepAlgMaximal (hGS : GoodPairOfSecondGeneratorSep.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hE : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) (s : Ω) :
    ¬ IsHenselianPresentation k W x s₁ s ∧ ¬ IsHenselianPresentation k W x s s₁ :=
  T5FarFirstCoordinate.not_isHenselianPresentation_of_isSepAlgMaximal
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hGS := hGS) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hO := hO) (hE := hE) (s := s)

/-- `T5FarFirstCoordinate.exists_transcendental_lt_isImmediateOver_of_isAlgMaximal` with `TwoAgainstOne` discharged. -/
theorem exists_transcendental_lt_isImmediateOver_of_isAlgMaximal
    (hG : GoodPairOfSecondGenerator.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂)
    {s₁ : Ω} (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hE : IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    ∃ t ∈ ({t₁, t₂} : Set F), Transcendental (firstLevel k W (algebraMap F Ω ∘ x) s₁)
      (algebraMap F Ω t) ∧ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω t) (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) <
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧ IsImmediateOver W
      (henselization W.valuation (adjoin k (insert (algebraMap F Ω t) (insert s₁ (Set.range (algebraMap F Ω ∘ x))))))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :=
  T5FarFirstCoordinate.exists_transcendental_lt_isImmediateOver_of_isAlgMaximal
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hG := hG) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hO := hO) (hs := hs) (hE := hE)

/-- `T5FarFirstCoordinate.not_isAlgMaximal_of_isHenselianPresentation` with `TwoAgainstOne` discharged. -/
theorem not_isAlgMaximal_of_isHenselianPresentation (hG : GoodPairOfSecondGenerator.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂) {s₁ s₂ : Ω}
    (hP : IsHenselianPresentation k W x s₁ s₂) :
    ¬ IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) :=
  T5FarFirstCoordinate.not_isAlgMaximal_of_isHenselianPresentation
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hG := hG) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hO := hO) (hP := hP)

/-- `T5FarFirstCoordinate.not_isSepAlgMaximal_of_isHenselianPresentation` with `TwoAgainstOne` discharged. -/
theorem not_isSepAlgMaximal_of_isHenselianPresentation (hGS : GoodPairOfSecondGeneratorSep.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂) {s₁ s₂ : Ω}
    (hP : IsHenselianPresentation k W x s₁ s₂) :
    ¬ IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) :=
  T5FarFirstCoordinate.not_isSepAlgMaximal_of_isHenselianPresentation
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hGS := hGS) (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hO := hO) (hP := hP)

end

end FarFirstCoordinate

/-! ### `T5FirstCoordinate` -/

namespace FirstCoordinate

open IntermediateField Polynomial
open T5Bridge T5Assembly T5Exchange T5Termination T5CellThree T5ClassO T5ExchangeTauOne
  T5HenselDescent T5FirstLevel T5FarFirstCoordinate

open T5FirstCoordinate

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- `T5FirstCoordinate.dichotomy` with `TwoAgainstOne` discharged. -/
theorem dichotomy (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (hcl : IsInClosure k F W (baseIn k Ω x t₂))
    (hns : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂)) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    MemClosure W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) (algebraMap F Ω t₁) ∧ ¬
      MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧ HasFiniteDistance W
      (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧
      ((IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) s₁ ∧ ¬ IsInClosure k F W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) ∨ (Transcendental (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) s₁ ∧ IsInClosure k F W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x))))))
      :=
  T5FirstCoordinate.dichotomy (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hp := hp) (hW := hW)
    (hk := hk) (hV := hV) (hd := hd) (hlam := hlam) (hcl := hcl) (hns := hns) (hs₁ := hs₁)
    (htr := htr)

end

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- `T5FirstCoordinate.isAlgebraic_of_isSepAlgMaximal` with `TwoAgainstOne` discharged. -/
theorem isAlgebraic_of_isSepAlgMaximal (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hNB : IsSettingNB k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) s₁ ∧ ¬
      IsInClosure k F W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) ∧ HasFiniteDistance
      W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ :=
  T5FirstCoordinate.isAlgebraic_of_isSepAlgMaximal (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hD := hD) (hC := hC) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hNB := hNB) (hs₁ := hs₁)
    (htr := htr) (hi := hi)

/-- `T5FirstCoordinate.isAMAt_of_isSepAlgMaximal` with `TwoAgainstOne` discharged. -/
theorem isAMAt_of_isSepAlgMaximal (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hNB : IsSettingNB k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    IsAMAt k W x t₁ s₁ :=
  T5FirstCoordinate.isAMAt_of_isSepAlgMaximal (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hD := hD) (hC := hC) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hNB := hNB) (hs₁ := hs₁)
    (htr := htr) (hi := hi)

/-- `T5FirstCoordinate.isFirst_iff_isSepAlgMaximal` with `TwoAgainstOne` discharged. -/
theorem isFirst_iff_isSepAlgMaximal (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hSep : SeparableOverFirstLevelOfGenerator.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hNB : IsSettingNB k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    IsFirst k p V W x t₁ t₂ s₁ ↔ IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) :=
  T5FirstCoordinate.isFirst_iff_isSepAlgMaximal (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hD := hD) (hC := hC) (hSep := hSep) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hNB := hNB)
    (hs₁ := hs₁) (htr := htr)

/-- `T5FirstCoordinate.isSepAlgMaximal_iff_isAMAt` with `TwoAgainstOne` discharged. -/
theorem isSepAlgMaximal_iff_isAMAt (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hNB : IsSettingNB k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) ↔ IsAMAt k W x t₁ s₁ :=
  T5FirstCoordinate.isSepAlgMaximal_iff_isAMAt (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hD := hD) (hC := hC) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hNB := hNB) (hs₁ := hs₁)
    (htr := htr)

/-- `T5FirstCoordinate.exists_isFirst_iff_exists_isAMAt` with `TwoAgainstOne` discharged. -/
theorem exists_isFirst_iff_exists_isAMAt (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hSep : SeparableOverFirstLevelOfGenerator.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hNB : IsSettingNB k V W x t₁ t₂) :
    (∃ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange, Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧ IsFirst k p V W x t₁ t₂ s₁)
      ↔ ∃ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange, Transcendental
      (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧ IsAMAt k W x t₁ s₁ :=
  T5FirstCoordinate.exists_isFirst_iff_exists_isAMAt (hTA := T5TwoAgainstOne.twoAgainstOne_holds p)
    (hD := hD) (hC := hC) (hSep := hSep) (hp := hp) (hW := hW) (hk := hk) (hV := hV) (hNB := hNB)

end

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- `T5FirstCoordinate.not_isSepAlgMaximal_of_isExchangeFailureField` with `TwoAgainstOne` discharged. -/
theorem not_isSepAlgMaximal_of_isExchangeFailureField (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : T5ExchangeFailure.IsExchangeFailureField k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    ¬ IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) :=
  T5FirstCoordinate.not_isSepAlgMaximal_of_isExchangeFailureField
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hD := hD) (hC := hC) (hp := hp) (hW := hW)
    (hk := hk) (hV := hV) (hE := hE) (hs₁ := hs₁) (htr := htr)

/-- `T5FirstCoordinate.not_isFirst_of_isExchangeFailureField` with `TwoAgainstOne` discharged. -/
theorem not_isFirst_of_isExchangeFailureField (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : T5ExchangeFailure.IsExchangeFailureField k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    ¬ IsFirst k p V W x t₁ t₂ s₁ :=
  T5FirstCoordinate.not_isFirst_of_isExchangeFailureField
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hD := hD) (hC := hC) (hp := hp) (hW := hW)
    (hk := hk) (hV := hV) (hE := hE) (hs₁ := hs₁) (htr := htr)

/-- `T5FirstCoordinate.not_isSepAlgMaximal_and_hasSecondGenerator` with `TwoAgainstOne` discharged. -/
theorem not_isSepAlgMaximal_and_hasSecondGenerator (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : T5ExchangeFailure.IsExchangeFailureField k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    ¬
      (IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) ∧ HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁ (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange))
      :=
  T5FirstCoordinate.not_isSepAlgMaximal_and_hasSecondGenerator
    (hTA := T5TwoAgainstOne.twoAgainstOne_holds p) (hD := hD) (hC := hC) (hp := hp) (hW := hW)
    (hk := hk) (hV := hV) (hE := hE) (hs₁ := hs₁) (htr := htr)

end

end FirstCoordinate

/-! ### `T5CoefficientCriterion` -/

namespace CoefficientCriterion

open IntermediateField Polynomial
open T5Bridge T5Assembly T5ClassO T1DescentAssembly

open T5CoefficientCriterion

section

variable {k : Type u} [Field k]

/-- `T5CoefficientCriterion.isAlgClosed_fieldRange_mapHom` with `HahnAlgClosed` discharged. -/
theorem isAlgClosed_fieldRange_mapHom {K : Type u} [Field K] [IsAlgClosed K] (f : K →+* k) :
    IsAlgClosed (mapHom f).fieldRange :=
  T5CoefficientCriterion.isAlgClosed_fieldRange_mapHom (hH := T5HahnAlgClosed.hahnAlgClosed)
    (f := f)

/-- `T5CoefficientCriterion.isAlgClosed_hahnTower` with `HahnAlgClosed` discharged. -/
theorem isAlgClosed_hahnTower [IsAlgClosed k] (K : Subfield k) (A : Finset k) :
    IsAlgClosed (hahnTower K A) :=
  T5CoefficientCriterion.isAlgClosed_hahnTower (hH := T5HahnAlgClosed.hahnAlgClosed) (K := K)
    (A := A)

/-- `T5CoefficientCriterion.exists_finset_of_isRoot` with `HahnAlgClosed` discharged. -/
theorem exists_finset_of_isRoot [IsAlgClosed k] (K : Subfield k) {Z : Set (HahnSeries ℝ k)}
    (hZ : ∀ θ ∈ Z, ∀ e, θ.coeff e ∈ K) {q : (HahnSeries ℝ k)[X]} (hq : q ≠ 0)
    (hc : ∀ i, q.coeff i ∈ Subfield.closure (Set.range HahnSeries.C ∪ Z)) {a : HahnSeries ℝ k}
    (ha : q.eval a = 0) :
    ∃ A : Finset k, ∀ e, IsAlgebraic (IntermediateField.adjoin K (A : Set k)) (a.coeff e) :=
  T5CoefficientCriterion.exists_finset_of_isRoot (hH := T5HahnAlgClosed.hahnAlgClosed) (K := K)
    (hZ := hZ) (hq := hq) (hc := hc) (ha := ha)

/-- `T5CoefficientCriterion.orderTop_sub_lt_of_isRoot` with `HahnAlgClosed` discharged. -/
theorem orderTop_sub_lt_of_isRoot [IsAlgClosed k] (K : Subfield k) {Z : Set (HahnSeries ℝ k)}
    (hZ : ∀ θ ∈ Z, ∀ e, θ.coeff e ∈ K) {q : (HahnSeries ℝ k)[X]} (hq : q ≠ 0)
    (hc : ∀ i, q.coeff i ∈ Subfield.closure (Set.range HahnSeries.C ∪ Z)) {a : HahnSeries ℝ k}
    (ha : q.eval a = 0) {Λ : ℝ} {T : HahnSeries ℝ k} (hT : IsInfiniteTrdeg K (coeffBelow Λ T)) :
    (T - a).orderTop < Λ :=
  T5CoefficientCriterion.orderTop_sub_lt_of_isRoot (hH := T5HahnAlgClosed.hahnAlgClosed) (K := K)
    (hZ := hZ) (hq := hq) (hc := hc) (ha := ha) (hT := hT)

end

section

variable {k : Type u} {F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω]
  [Algebra F Ω] [IsScalarTower k F Ω]
variable {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {ι : Ω →+* HahnSeries ℝ k}
variable [IsAlgClosed k]

/-- `T5CoefficientCriterion.orderTop_sub_lt_of_eval_eq_zero` with `HahnAlgClosed` discharged. -/
theorem orderTop_sub_lt_of_eval_eq_zero (hι : IsHahnEmbedding k W x ι) {t₁ t₂ : F} {Λ : ℝ}
    (hT : IsInfiniteTrdeg (coeffField {ι (algebraMap F Ω t₁)}) (coeffBelow Λ (ι (algebraMap F Ω t₂))))
    {q : Polynomial Ω} (hq : q ≠ 0) (hc : ∀ i, q.coeff i ∈ baseIn k Ω x t₁) {a : Ω}
    (ha : q.eval a = 0) :
    (ι (algebraMap F Ω t₂) - ι a).orderTop < Λ :=
  T5CoefficientCriterion.orderTop_sub_lt_of_eval_eq_zero (hH := T5HahnAlgClosed.hahnAlgClosed)
    (hι := hι) (hT := hT) (hq := hq) (hc := hc) (ha := ha)

/-- `T5CoefficientCriterion.orderTop_sub_lt_of_isAlgebraic` with `HahnAlgClosed` discharged. -/
theorem orderTop_sub_lt_of_isAlgebraic (hι : IsHahnEmbedding k W x ι) {t₁ t₂ : F} {Λ : ℝ}
    (hT : IsInfiniteTrdeg (coeffField {ι (algebraMap F Ω t₁)}) (coeffBelow Λ (ι (algebraMap F Ω t₂))))
    {a : Ω} (ha : IsAlgebraic (baseIn k Ω x t₁) a) :
    (ι (algebraMap F Ω t₂) - ι a).orderTop < Λ :=
  T5CoefficientCriterion.orderTop_sub_lt_of_isAlgebraic (hH := T5HahnAlgClosed.hahnAlgClosed)
    (hι := hι) (hT := hT) (ha := ha)

/-- `T5CoefficientCriterion.hasTranscendentalApproximationType_of_isInfiniteTrdeg` with `HahnAlgClosed` discharged. -/
theorem hasTranscendentalApproximationType_of_isInfiniteTrdeg [IsAlgClosed Ω]
    {V : ValuationSubring F} (hW : W.comap (algebraMap F Ω) = V) (hι : IsHahnEmbedding k W x ι)
    {t₁ t₂ : F} {Λ : ℝ}
    (hT : IsInfiniteTrdeg (coeffField {ι (algebraMap F Ω t₁)}) (coeffBelow Λ (ι (algebraMap F Ω t₂))))
    (hΛ : ∀ γ : ℝ, γ < Λ → ∃ c ∈ adjoin k (insert t₁ (Set.range x)), (γ : WithTop ℝ) < (ι (algebraMap F Ω (t₂ - c))).orderTop) :
    HasTranscendentalApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ :=
  T5CoefficientCriterion.hasTranscendentalApproximationType_of_isInfiniteTrdeg (hW := hW)
    (hH := T5HahnAlgClosed.hahnAlgClosed) (hι := hι) (hT := hT) (hΛ := hΛ)

/-- `T5CoefficientCriterion.not_isClassO_of_isInfiniteTrdeg` with `HahnAlgClosed` discharged. -/
theorem not_isClassO_of_isInfiniteTrdeg [IsAlgClosed Ω] {V : ValuationSubring F}
    (hW : W.comap (algebraMap F Ω) = V) (hι : IsHahnEmbedding k W x ι) {t₁ t₂ : F} {Λ : ℝ}
    (hT : IsInfiniteTrdeg (coeffField {ι (algebraMap F Ω t₁)}) (coeffBelow Λ (ι (algebraMap F Ω t₂))))
    (hΛ : ∀ γ : ℝ, γ < Λ → ∃ c ∈ adjoin k (insert t₁ (Set.range x)), (γ : WithTop ℝ) < (ι (algebraMap F Ω (t₂ - c))).orderTop) :
    ¬ IsClassO k V W x t₁ t₂ :=
  T5CoefficientCriterion.not_isClassO_of_isInfiniteTrdeg (hW := hW)
    (hH := T5HahnAlgClosed.hahnAlgClosed) (hι := hι) (hT := hT) (hΛ := hΛ)

/-- `T5CoefficientCriterion.not_isClassOTwo_of_isInfiniteTrdeg` with `HahnAlgClosed` discharged. -/
theorem not_isClassOTwo_of_isInfiniteTrdeg [IsAlgClosed Ω] {V : ValuationSubring F}
    (hW : W.comap (algebraMap F Ω) = V) (hι : IsHahnEmbedding k W x ι) {t₁ t₂ : F} {Λ : ℝ}
    (hT : IsInfiniteTrdeg (coeffField {ι (algebraMap F Ω t₁)}) (coeffBelow Λ (ι (algebraMap F Ω t₂))))
    (hΛ : ∀ γ : ℝ, γ < Λ → ∃ c ∈ adjoin k (insert t₁ (Set.range x)), (γ : WithTop ℝ) < (ι (algebraMap F Ω (t₂ - c))).orderTop) :
    ¬ IsClassOTwo k V W x t₁ t₂ :=
  T5CoefficientCriterion.not_isClassOTwo_of_isInfiniteTrdeg (hW := hW)
    (hH := T5HahnAlgClosed.hahnAlgClosed) (hι := hι) (hT := hT) (hΛ := hΛ)

/-- `T5CoefficientCriterion.not_isClassOTwo_of_algebraicIndependent` with `HahnAlgClosed` discharged. -/
theorem not_isClassOTwo_of_algebraicIndependent [IsAlgClosed Ω] {V : ValuationSubring F}
    (hW : W.comap (algebraMap F Ω) = V) (hι : IsHahnEmbedding k W x ι) {t₁ t₂ : F} {Λ : ℝ}
    {e : ℕ → ℝ} (he : ∀ n, e n < Λ)
    (hind : AlgebraicIndependent (coeffField {ι (algebraMap F Ω t₁)}) fun n => (ι (algebraMap F Ω t₂)).coeff (e n))
    (hΛ : ∀ γ : ℝ, γ < Λ → ∃ c ∈ adjoin k (insert t₁ (Set.range x)), (γ : WithTop ℝ) < (ι (algebraMap F Ω (t₂ - c))).orderTop) :
    ¬ IsClassOTwo k V W x t₁ t₂ :=
  T5CoefficientCriterion.not_isClassOTwo_of_algebraicIndependent (hW := hW)
    (hH := T5HahnAlgClosed.hahnAlgClosed) (hι := hι) (he := he) (hind := hind) (hΛ := hΛ)

end

section

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F}
  {ι : Ω →+* HahnSeries ℝ k}

/-- `T5CoefficientCriterion.hasPropertyM_of_isInfiniteTrdeg` with `HahnAlgClosed` discharged. -/
theorem hasPropertyM_of_isInfiniteTrdeg (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hι : IsHahnEmbedding k W x ι)
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) {Λ : ℝ}
    (hT : IsInfiniteTrdeg (coeffField {ι (algebraMap F Ω t₁)}) (coeffBelow Λ (ι (algebraMap F Ω t₂))))
    (hΛ : ∀ γ : ℝ, γ < Λ → ∃ c ∈ adjoin k (insert t₁ (Set.range x)), (γ : WithTop ℝ) < (ι (algebraMap F Ω (t₂ - c))).orderTop) :
    HasPropertyM k V :=
  T5CoefficientCriterion.hasPropertyM_of_isInfiniteTrdeg (hp := hp) (hW := hW) (hk := hk)
    (hV := hV) (hH := T5HahnAlgClosed.hahnAlgClosed) (hι := hι) (hd := hd) (hT := hT) (hΛ := hΛ)

/-- `T5CoefficientCriterion.not_isInfiniteTrdeg_of_isClassOTwo` with `HahnAlgClosed` discharged. -/
theorem not_isInfiniteTrdeg_of_isClassOTwo (hW : W.comap (algebraMap F Ω) = V)
    (hι : IsHahnEmbedding k W x ι) {t₁ t₂ : F} (hO : IsClassOTwo k V W x t₁ t₂) {Λ : ℝ}
    (hΛ : ∀ γ : ℝ, γ < Λ → ∃ c ∈ adjoin k (insert t₁ (Set.range x)), (γ : WithTop ℝ) < (ι (algebraMap F Ω (t₂ - c))).orderTop) :
    ¬ IsInfiniteTrdeg (coeffField {ι (algebraMap F Ω t₁)}) (coeffBelow Λ (ι (algebraMap F Ω t₂))) :=
  T5CoefficientCriterion.not_isInfiniteTrdeg_of_isClassOTwo (hW := hW)
    (hH := T5HahnAlgClosed.hahnAlgClosed) (hι := hι) (hO := hO) (hΛ := hΛ)

/-- `T5CoefficientCriterion.not_isInfiniteTrdeg_swap_of_isClassOTwo` with `HahnAlgClosed` discharged. -/
theorem not_isInfiniteTrdeg_swap_of_isClassOTwo [Algebra.IsAlgebraic F Ω] (hp : p.Prime)
    (hS : ClassOTwoSwap.{u} p) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hι : IsHahnEmbedding k W x ι)
    {t₁ t₂ : F} (hO : IsClassOTwo k V W x t₁ t₂) {Λ' : ℝ}
    (hΛ' : ∀ γ : ℝ, γ < Λ' → ∃ c ∈ adjoin k (insert t₂ (Set.range x)), (γ : WithTop ℝ) < (ι (algebraMap F Ω (t₁ - c))).orderTop) :
    ¬ IsInfiniteTrdeg (coeffField {ι (algebraMap F Ω t₂)}) (coeffBelow Λ' (ι (algebraMap F Ω t₁)))
      :=
  T5CoefficientCriterion.not_isInfiniteTrdeg_swap_of_isClassOTwo (hp := hp) (hS := hS) (hW := hW)
    (hk := hk) (hV := hV) (hH := T5HahnAlgClosed.hahnAlgClosed) (hι := hι) (hO := hO) (hΛ' := hΛ')

end

end CoefficientCriterion

/-! ### The base field and the field `F_ex` with no named hypothesis -/

namespace ExchangeFailure

open T5ExchangeFailureHahn T5ExchangeFailure T5CoefficientCriterion HahnSeries

section

variable {p : ℕ} {k : Type u} [Field k] [IsAlgClosed k] [CharP k p]

/-- **Theorem 9.58.2, part 1, with `i = 1`, with no named hypothesis** (Volume 9, Section 9.71 of the handbook, condition (C) for the field `F_ex` in a field of Hahn series). This is `T5ExchangeFailureHahn.FexSetting.criterion_first` with Theorem 9.11.3, part 3, discharged by `T5ExchangeFailureHahn.criterionPartThree_holds`, and with no hypothesis on `HahnSeries ℝ k`, which is algebraically closed (`T5HahnAlgClosed.hahnAlgClosed`). -/
theorem criterion_first (S : FexSetting p k) {V : HahnSeries ℝ k} (hV : V ∈ S.Fhat)
    (hF : ∀ a : S.F, (a : HahnSeries ℝ k) ∈ Lu V)
    (h1 : S.t₁ ∈ S.powAdjoin (insert S.t₂ (Set.range (xM k)))) :
    S.t₂ ∉ S.powAdjoin (Set.range (xM k)) ∧
      FiniteDimensional (Lu S.t₂) (adjoin (Lu S.t₂) (S.Fhat : Set (HahnSeries ℝ k))) ∧
      (∀ y ∈ S.Fhat, IsSeparable (Lu S.t₂) y) ∧ IsAlgebraic (Lu S.t₂) S.t₁ :=
  haveI : IsAlgClosed (HahnSeries ℝ k) := T5HahnAlgClosed.hahnAlgClosed k
  S.criterion_first (criterionPartThree_holds p) hV hF h1

/-- **The field of a setting is a field where exchange fails, with no named hypothesis** (Volume 9, Section 9.71 of the handbook, the field `F_ex` in a field of Hahn series). This is `T5ExchangeFailureHahn.FexSetting.isExchangeFailureField` with its six named statements discharged by their proofs, and with no hypothesis on `HahnSeries ℝ k`, which is algebraically closed (`T5HahnAlgClosed.hahnAlgClosed`). -/
theorem isExchangeFailureField (S : FexSetting p k) :
    IsExchangeFailureField k S.V S.W S.x S.u₁ S.u₂ :=
  haveI : IsAlgClosed (HahnSeries ℝ k) := T5HahnAlgClosed.hahnAlgClosed k
  S.isExchangeFailureField (firstLevelImmediate_holds p) (noAlgebraicPointNear_holds p)
    (secondLevelImmediate_holds p) (reverseApproximation_holds p) (towerInHenselization_holds p)
    (closureFormFails_holds p)

end

section

open T5Bridge

variable {p : ℕ}

/-- **The base field, with no named hypothesis** (box D1 of the plan of Target T5, Volume 9, Theorem 3.47.2, part 3, of the handbook, Proposition 9.3.2 of Part 9). In the data of Part T5-R, the field `E₁ = k(x, t₁)` has the property M. This is `T5Assembly.hasPropertyM_baseField` with Theorem 3.47.2, part 3, discharged by `T4Final.rationalFieldM_holds`. -/
theorem hasPropertyM_baseField (hp : p.Prime)
    {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    {V : ValuationSubring F} (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    {m : ℕ} {x : Fin m → F} {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) :
    HasPropertyM k (V.comap (algebraMap (adjoin k (insert t₁ (Set.range x))) F)) :=
  T5Assembly.hasPropertyM_baseField (T4Final.rationalFieldM_holds p) hp hk hV hd

end

end ExchangeFailure

end T5Unconditional

end Singularity
