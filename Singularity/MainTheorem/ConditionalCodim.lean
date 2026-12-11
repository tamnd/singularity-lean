/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.Assembly
import Singularity.Frames.ReductionCodim
import Singularity.MainTheorem.Conditional
import Singularity.Monomialization.Wild.StatementXProof

/-!
# The main theorem from the restated Statement P

This file proves Theorems 22.1.1 and 22.1.3 of Volume 10 with the restated Statement P (`FramePatchingCodimOver`, route change on issue #1432) in place of Statement `P_n(k)` and Question 8.4.3.

## Main results

* `resolution_of_framePatchingCodimOver_charP`: Theorem 22.1.1 over an F-finite field from Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and the restated Statement `P_n(k)`.
* `resolution_of_perfect_of_codimPatching_charP`: Theorem 22.1.3 over a perfect field from Statements `F_n(k)`, `C_n(k)` and the restated Statement `P_n(k)`, with Statements O and X proved (`Monomialization.statementO_of_perfect`, `Monomialization.statementX_of_perfect`).

## The choices

The restated Statement P asks for P4 and P8 at every point of the link, valuative or not, under the induction hypothesis of the triple induction. So property (R) at valuative points, the subject of Question 8.4.3, is not an input: parts (a) and (b) are part of the restated statement, and part (c), the new flow, is not used, since the round frames at the critical radius give the drop of the codimension inside the proof of P5 and P7. These theorems sit next to `resolution_charP` and `resolution_of_perfect_of_statements_charP` until the restated statement is proved, when they replace them.
-/

universe u

namespace Singularity

/-- **Theorem 22.1.1** of Volume 10 in characteristic `p` from the restated Statement P. Let `k` be an F-finite field of characteristic `p` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)` and `C_n(k)` (`hL`) and the restated Statement `P_n(k)` (`hP`, `FramePatchingCodimOver`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`.

Compared with `resolution_charP`, the hypotheses Statement `P_n(k)` (`FramePatchingOver`) and parts (a), (b) and (c) of Question 8.4.3 (`ChartNearFibreOfLinkInputsOver`, `ChartsOverBoxesOfLinkInputsOver`, `NewFlowOfLinkInputsOver`) are replaced by the one hypothesis `FramePatchingCodimOver`. -/
theorem resolution_of_framePatchingCodimOver_charP {p n : ℕ} [Fact p.Prime] (k : Type u)
    [Field k] [CharP k p] (hk : IsFFiniteField k p) (hL : LinkInputsOver p k n)
    (hP : FramePatchingCodimOver p n k) : ResolutionConclusionsOver n k :=
  .of_oneBlowupMonomialInDim (GlobalRTrivialInDim.oneBlowupMonomialInDim_of_charP hk
    (globalRTrivialInDim_of_framePatchingCodimOver hP hk hL))

/-- **Theorem 22.1.3** of Volume 10 (Corollary 1.6.5) in characteristic `p` from the restated Statement P. Let `k` be a perfect field of characteristic `p` and `n ≥ 0`. Assume the open Statements `F_n(k)` and `C_n(k)` (`hF`, `hC`), and the restated Statement `P_n(k)` (`hP`, `FramePatchingCodimOver`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`. Statements O and X hold in every transcendence degree (Statements 16.5.6 and 16.6.4, `Monomialization.statementO_of_perfect`, `Monomialization.statementX_of_perfect`), so they are not hypotheses. Statement `T_n` follows from `F_n(k)` by Question 25.2.2 (`Monomialization.statementT_of_approximateAdditiveFlowOver`), and with Statements O and X it gives `M_n(k)` by Theorem 17.5.1.

Compared with `resolution_of_perfect_of_statements_charP`, the hypotheses `hP : FramePatchingOver p n k`, `hQa : ChartNearFibreOfLinkInputsOver p n k`, `hQb : ChartsOverBoxesOfLinkInputsOver p n k` and `hQc : NewFlowOfLinkInputsOver p n k` (Statement `P_n(k)` and parts (a), (b) and (c) of Question 8.4.3) are replaced by the one hypothesis `hP : FramePatchingCodimOver p n k`. -/
theorem resolution_of_perfect_of_codimPatching_charP {p n : ℕ} [Fact p.Prime] (k : Type u)
    [Field k] [PerfectField k] [CharP k p]
    (hF : ApproximateAdditiveFlowOver p k n)
    (hC : StableChartOver k n) (hP : FramePatchingCodimOver p n k) :
    ResolutionConclusionsOver n k :=
  resolution_of_framePatchingCodimOver_charP k (isFFiniteField_of_perfectRing k p)
    ⟨Monomialization.monomialization_of_perfect k
      (fun d _ _ => ⟨Monomialization.statementO_of_perfect k d,
        Monomialization.statementX_of_perfect k d⟩)
      (Monomialization.statementT_of_approximateAdditiveFlowOver hF), hF, hC⟩ hP

end Singularity
