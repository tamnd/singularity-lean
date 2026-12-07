/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.OneBlowupMain
import Singularity.Statements.LinkPatching
import Singularity.Statements.Reduction

/-!
# The hypotheses of the main theorem

Theorem 22.1.1 of Volume 10 assumes Statements M, F, C and P and a positive answer to Question 8.4.3. This file collects these hypotheses, in the forms that the main line states them, as one structure. The conditional main theorem in `Singularity/MainTheorem/Conditional.lean` and the questions in `Singularity/MainTheorem/Questions.lean` take it as their hypothesis.

## Main definitions

* `MainInputsFFinite p n`: the hypotheses of Theorem 22.1.1 over the F-finite fields of characteristic `p`, in dimension at most `n`.

## The choices

The book states Theorem 22.1.1 for one F-finite field `k` at a time, with Statements M, F, C and P and Question 8.4.3 for that `k` only, and notes that Statement C has no dimension shift, so a form for all F-finite fields at once would hide the hypothesis `C_n(k)`. The statements of the main line are uniform: `LinkInputsFFinite p n`, `FramePatchingInDim p n` and the three parts of Question 8.4.3 quantify over every F-finite field of characteristic `p`. So `MainInputsFFinite p n` is stronger than the hypotheses of Theorem 22.1.1 for one field `k`.

Two fields are not hypotheses of the book.

* `oneBlowupInputs` is Steps 1 to 5 of the proof of Theorem 12.3.1, which the book proves and the main line does not prove yet.
* `regularLocusOpen` says that the regular locus of a scheme locally of finite type over a field is open (EGA IV 7.8.3). It is proved as `Singularity.regularLocusOpenOverFields` in `Singularity/Scheme/LinkPatching.lean`, outside the main line.
-/

universe u

namespace Singularity

/-- The hypotheses of Theorem 22.1.1 over the F-finite fields of characteristic `p`, in dimension at most `n`: Statements M, F and C (`LinkInputsFFinite`), parts (a), (b) and (c) of Question 8.4.3, and Statement P, each over every F-finite field of characteristic `p`. Two more fields hold results that the book proves: Steps 1 to 5 of the proof of Theorem 12.3.1, and the openness of the regular locus over a field. -/
structure MainInputsFFinite (p n : ℕ) [Fact p.Prime] : Prop where
  /-- Statements M, F and C over F-finite fields. -/
  linkInputs : LinkInputsFFinite.{u} p n
  /-- Part (a) of Question 8.4.3. -/
  chartNearFibre : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n
  /-- Part (b) of Question 8.4.3. -/
  chartsOverBoxes : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n
  /-- Part (c) of Question 8.4.3. -/
  newFlow : NewFlowOfLinkInputsFFiniteInDim.{u} p n
  /-- Statement P over F-finite fields. -/
  framePatching : FramePatchingInDim.{u} p n
  /-- Steps 1 to 5 of the proof of Theorem 12.3.1, proved in the book. -/
  oneBlowupInputs : OneBlowup.OneBlowupInputsFFiniteInDim.{u} p n
  /-- The regular locus over a field is open, proved outside the main line. -/
  regularLocusOpen : RegularLocusOpenOverFields.{u}

end Singularity
