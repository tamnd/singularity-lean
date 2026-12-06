/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.EtaleExchange.CriterionPartThree
import Singularity.Valuation.EtaleExchange.Derivation
import Singularity.Valuation.EtaleExchange.Exchange
import Singularity.Valuation.T5SecondLevelDegree

/-!
# The field `F_ex` exists

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Volume 9, Sections 9.10, 9.11 and 9.71 of the handbook. It puts together the proofs of the named statements `CompletionDerivation` (Lemma 9.10.1, part 1, `completionDerivation_holds` of `Singularity.Valuation.EtaleExchange.Derivation`) and `EtaleExchangeRoot` (Theorem 9.10.3, parts 1 and 2, `etaleExchangeRoot_holds` of `Singularity.Valuation.EtaleExchange.Exchange`) with the earlier reductions. The result is that the named statement `ExchangeFailureFieldExists p` holds for each prime `p`, with no hypothesis.

## Main results

* `exchangeFailureFieldExists_of_etaleExchangeLeaves`: `ExchangeFailureFieldExists p` for a prime `p` from `CompletionDerivation` and `EtaleExchangeRoot` alone.
* `criterionPartThree_holds`: the named statement `CriterionPartThree` (Theorem 9.11.3, part 3, for `F_ex`).
* `firstGeneratorTranscendental_holds`: the named statement `FirstGeneratorTranscendental` (Theorem 9.71.9, part 4, first claim).
* `closureFormFails_holds`: the named statement `ClosureFormFails` (Theorem 9.71.9, part 4).
* `exchangeFailureFieldExists_holds`: the named statement `ExchangeFailureFieldExists p` for each prime `p`.
* `not_exchangeUnrestricted_holds` and `not_exchangeAll_holds`: (EX-un) and (EX-all) are false for each prime `p` (Proposition 9.71.2, part 5).

## What is not proved

* Target T5 is not proved.

## References

* The handbook, Volume 9, Lemma 9.10.1, Theorem 9.10.3, Theorem 9.11.3, Proposition 9.71.2 and Theorem 9.71.9.
* The plan of Target T5 (issue #678).
-/

namespace Singularity

namespace T5ExchangeFailureHahn

open T5ExchangeFailure T5ExchangeForms T5CoefficientCriterion T5EtaleExchange

universe u

/-- **The field `F_ex` exists**, from the two named statements `CompletionDerivation` (Lemma 9.10.1, part 1) and `EtaleExchangeRoot` (Theorem 9.10.3, parts 1 and 2) alone. The other three hypotheses of `exchangeFailureFieldExists_of_etaleExchange` are proved. -/
theorem exchangeFailureFieldExists_of_etaleExchangeLeaves {p : ℕ} (hp : p.Prime)
    (hD : CompletionDerivation.{u}) (hE : EtaleExchangeRoot.{u}) :
    ExchangeFailureFieldExists.{u} p :=
  exchangeFailureFieldExists_of_etaleExchange hp hD hE (algebraicPartSeparable_holds p)
    (algebraicPartLinearDisjoint_holds p) (secondLevelTowerDegree_holds p)

/-- **Theorem 9.11.3, part 3, for `F_ex`**, as the named statement `CriterionPartThree`. -/
theorem criterionPartThree_holds (p : ℕ) : CriterionPartThree.{u} p :=
  criterionPartThree_of completionDerivation_holds etaleExchangeRoot_holds

/-- **Theorem 9.71.9, part 4, first claim**, as the named statement `FirstGeneratorTranscendental`: `t₁` is transcendental over `L_{t₂}`. -/
theorem firstGeneratorTranscendental_holds (p : ℕ) : FirstGeneratorTranscendental.{u} p :=
  firstGeneratorTranscendental_of finiteOverClosedIsClosed_holds
    (separablePartDegree_of (algebraicPartSeparable_holds p)
      (algebraicPartLinearDisjoint_holds p))
    (algebraicPartInfiniteSecond_of (secondLevelTowerDegree_holds p))

/-- **Theorem 9.71.9, part 4**, as the named statement `ClosureFormFails`: condition (C) fails for `F_ex`. -/
theorem closureFormFails_holds (p : ℕ) : ClosureFormFails.{u} p :=
  closureFormFails_of (firstGeneratorInPowerField_holds p) (criterionPartThree_holds p)
    (firstGeneratorTranscendental_holds p)

/-- **The field `F_ex` exists** (Theorem 9.71.9) for each prime `p`, as the named statement `ExchangeFailureFieldExists p`. -/
theorem exchangeFailureFieldExists_holds {p : ℕ} (hp : p.Prime) :
    ExchangeFailureFieldExists.{u} p :=
  exchangeFailureFieldExists_of_etaleExchangeLeaves hp completionDerivation_holds
    etaleExchangeRoot_holds

/-- **(EX-un) is false** (Proposition 9.71.2, part 5) for each prime `p`. -/
theorem not_exchangeUnrestricted_holds {p : ℕ} (hp : p.Prime) :
    ¬ ExchangeUnrestricted.{u} p :=
  not_exchangeUnrestricted hp (exchangeFailureFieldExists_holds hp)

/-- **(EX-all) is false** (Proposition 9.71.2, part 5) for each prime `p`. -/
theorem not_exchangeAll_holds {p : ℕ} (hp : p.Prime) : ¬ ExchangeAll.{u} p :=
  not_exchangeAll hp (exchangeFailureFieldExists_holds hp)

end T5ExchangeFailureHahn

end Singularity
