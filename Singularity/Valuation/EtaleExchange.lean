/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.EtaleExchange.Basic
import Singularity.Valuation.EtaleExchange.CriterionPartThree

/-!
# The derivation of a completion and the étale exchange

This module collects the files of the Lean work on Target T5 (milestone S13, issue #678) on Section 9.10 of the handbook (Volume 9): the derivation `∂` of a completion (Lemma 9.10.1) and the étale exchange (Theorem 9.10.3), and their use for Theorem 9.11.3, part 3, for the field `F_ex` of Section 9.71.

## Files

* `Singularity.Valuation.EtaleExchange.Basic`: closed subfields of `HahnSeries ℝ k`, the field `L_V`, bounded derivations and their kernels. It proves Lemma 9.10.1, part 2 (`ker ∂ ⊆ L^p(x)`), and Theorem 9.10.3, part 3, for an arbitrary subfield `K`, and states Lemma 9.10.1, part 1, and Theorem 9.10.3, parts 1 and 2, as the named statements `CompletionDerivation` and `EtaleExchangeRoot`.
* `Singularity.Valuation.EtaleExchange.CriterionPartThree`: the named statement `CriterionPartThree` (Theorem 9.11.3, part 3, for `F_ex`) from `CompletionDerivation` and `EtaleExchangeRoot`, with the fact (F1) from `Singularity.Valuation.T5ClosureFormLeaves`.
-/
