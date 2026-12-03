/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8FundamentalRoute

/-!
# The assembly of Target T8 over algebraically closed fields

Target T8, box A1 of milestone S16 (#686). This file puts the steps of the route of Volume 9, Section 12.1, together. Over an algebraically closed field of characteristic `p`, the two kernels give `Fund_4` (box E5, Theorem 12.7.13), and `Fund_4` gives Target T8 for one model (box E8, Proposition 12.1.7).

The statement is in the language of the models of Zariski. The inputs are:

* the kernel K1, `Princ_4^w` over each algebraically closed field of characteristic `p` (`WeakPrincipalizationFour`), with Step 5 of the proof of Theorem 12.7.13 (`PrincipalizationGivesRemoval`);
* the kernel K2 (`KernelTwoFour`);
* the two known statements of box E9 (`CompleteNormalCompletion` and `ModelRestriction`).

K1, Step 5 and K2 are open. The case of fields that are not algebraically closed is box K5, and it is not treated here.

## Main results

* `patchFourAlgClosed_of_kernels`: the inputs above give `PatchFourAlgClosed p`.
* `twoModelsFourAlgClosed_of_kernels`: the same inputs give `TwoModelsFourAlgClosed p`.
-/

universe u

namespace Singularity.T8Assembly

open T8Reductions T8FundamentalRoute

/-- Box A1. Corollary 12.1.13 of Volume 9 over algebraically closed fields: the kernels K1 and K2, with Step 5 and the two known statements of box E9, give Target T8 for one model over each algebraically closed field of characteristic `p`. -/
theorem patchFourAlgClosed_of_kernels {p : ℕ}
    (hK1 : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k)
    (hPR : PrincipalizationGivesRemoval.{u} p) (hK2 : KernelTwoFour.{u} p)
    (hN : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      CompleteNormalCompletion k K)
    (hR : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      ModelRestriction k K) :
    PatchFourAlgClosed.{u} p :=
  patchFourAlgClosed_of_fundamentalTheoremInDim
    (fundamentalTheoremInDim_of_kernelTwo hK1 hPR hK2 hN) hN hR

/-- The same inputs give the problem on two models over each algebraically closed field of characteristic `p`. -/
theorem twoModelsFourAlgClosed_of_kernels {p : ℕ}
    (hK1 : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], WeakPrincipalizationFour k)
    (hPR : PrincipalizationGivesRemoval.{u} p) (hK2 : KernelTwoFour.{u} p)
    (hN : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      CompleteNormalCompletion k K)
    (hR : ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
      ModelRestriction k K) :
    TwoModelsFourAlgClosed.{u} p :=
  twoModelsFourAlgClosed_of_fundamentalTheoremInDim
    (fundamentalTheoremInDim_of_kernelTwo hK1 hPR hK2 hN) hN hR

end Singularity.T8Assembly
