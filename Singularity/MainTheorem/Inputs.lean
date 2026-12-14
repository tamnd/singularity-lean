/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Reduction

/-!
# The hypotheses of the main theorem

Theorem 22.1.1 of Volume 10 assumes, for an F-finite field `k` and `n ≥ 0`, Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)` and a positive answer to Question 8.4.3 for `k` and `n`. This file collects these five hypotheses as one structure. The conditional main theorem in `Singularity/MainTheorem/Conditional.lean` and the questions in `Singularity/MainTheorem/Questions.lean` take it as their hypothesis.

## Main definitions

* `MainInputsOver p n k`: the hypotheses of Theorem 22.1.1 for `k` and `n`.

## The choices

Each field is stated over the one field `k`, as in the book, which notes that Statement C has no dimension shift, so a form for all F-finite fields at once would hide the hypothesis `C_n(k)`. The F-finiteness of `k` is a separate hypothesis of the theorems that use the structure.
-/

universe u

namespace Singularity

/-- The hypotheses of Theorem 22.1.1 for the field `k` and `n`: Statements `M_n(k)`, `F_n(k)` and `C_n(k)` (`LinkInputsOver`), a positive answer to Question 8.4.3 for `k` and `n` (its parts (a), (b) and (c)), and Statement `P_n(k)`. -/
structure MainInputsOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] : Prop where
  /-- Statements `M_n(k)`, `F_n(k)` and `C_n(k)`. -/
  linkInputs : LinkInputsOver p k n
  /-- Part (a) of Question 8.4.3 for `k` and `n`. -/
  chartNearFibre : ChartNearFibreOfLinkInputsOver p n k
  /-- Part (b) of Question 8.4.3 for `k` and `n`. -/
  chartsOverBoxes : ChartsOverBoxesOfLinkInputsOver p n k
  /-- Part (c) of Question 8.4.3 for `k` and `n`. -/
  newFlow : NewFlowOfLinkInputsOver p n k
  /-- Statement `P_n(k)`. -/
  framePatching : FramePatchingOver p n k

end Singularity
