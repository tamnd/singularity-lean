/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.LinkPatching
import Singularity.MainTheorem.ConditionalCodim
import Singularity.Monomialization.Wild.StatementXProof
import Singularity.Statements.LinkInputsFlat

/-!
# The main theorem from Statement C♭

This file proves the wiring of the main theorem with Statement C♭ (`StableChartFlatOver`) in place of Statement C. The open statements it uses are the flat consumers of `Singularity.Statements.LinkInputsFlat`. They are stronger than the old consumers (issue #1435, comment 7616726726). Every proof here copies the proof of the old form: the inputs at the link are only passed along and are never opened.

## Main results

* `globalRTrivialInDim_of_framePatchingCodimFlatOver`: Theorem 11.2.4 for the trivial frames from the restated Statement `P_n(k)` with Statement C♭.
* `resolution_of_framePatchingCodimFlatOver_charP`: Theorem 22.1.1 over an F-finite field from Statements `M_n(k)`, `F_n(k)`, `C♭_n(k)` and the restated Statement `P_n(k)` with Statement C♭.
* `resolution_of_perfect_of_codimPatchingFlat_charP`: Theorem 22.1.3 over a perfect field from Statements X, `F_n(k)`, `C♭_n(k)` and the restated Statement `P_n(k)` with Statement C♭.
* `linkPatchingFlatInDim_of_globalR`, `linkPatchingFlatInDim_of_statements`: the patching at the link from Statement C♭.

## The choices

The old theorems (`resolution_of_perfect_of_codimPatching_charP` and the others) are unchanged. Whether the headline switches to Statement C♭ is a separate decision.
-/

open AlgebraicGeometry

universe u

namespace Singularity

variable {p n : ℕ} [Fact p.Prime]

/-- Theorem 11.2.4 for the trivial frames from the restated Statement `P_n(k)` with Statement C♭. If `k` is F-finite and Statements `M_n(k)`, `F_n(k)` and `C♭_n(k)` hold, then every trivial frame over `k` with `n(A) ≤ n` has global property (R). -/
theorem globalRTrivialInDim_of_framePatchingCodimFlatOver {k : Type u} [Field k] [CharP k p]
    (hP : FramePatchingCodimFlatOver p n k) (hk : IsFFiniteField k p)
    (hL : LinkInputsFlatOver p k n) : GlobalRTrivialInDim p n k := by
  obtain ⟨𝒜, htriv, hcod, hsys⟩ := hP hk hL
  exact fun A hA hn => hasGlobalR_of_framePatchingCodimOver hcod hsys A (htriv A hA) hn

/-- The restated Statement P with Statement C♭ over every F-finite field gives `LinkInputsFlatGiveGlobalRFFiniteInDim`. -/
theorem linkInputsFlatGiveGlobalR_of_framePatchingCodimFlat
    (hP : ∀ (k : Type u) [Field k] [CharP k p], FramePatchingCodimFlatOver p n k) :
    LinkInputsFlatGiveGlobalRFFiniteInDim.{u} p n :=
  fun hL k _ _ hk => globalRTrivialInDim_of_framePatchingCodimFlatOver (hP k) hk (hL.over k hk)

/-- Parts (a), (b) and (c) of Question 8.4.3 from Statement C♭, for `k` and `n`, give property (R) at every valuative point of every link frame over `k` of effective dimension at most `n`, under Statements `M_n(k)`, `F_n(k)` and `C♭_n(k)`. -/
theorem propertyRAtInDim_of_linkInputsFlatOver {k : Type u} [Field k]
    (ha : ChartNearFibreOfLinkInputsFlatOver p n k) (hb : ChartsOverBoxesOfLinkInputsFlatOver p n k)
    (hc : NewFlowOfLinkInputsFlatOver p n k) (hL : LinkInputsFlatOver p k n) :
    PropertyRAtInDim p n k :=
  fun A hA w hw => ⟨ha hL A hA w hw, hb hL A hA w hw, hc hL A hA w hw⟩

/-- The patching at the link with Statement C♭ from global property (R): if the inputs at the link with Statement C♭ give global property (R) for the trivial frames, then Theorem 12.3.1 gives `LinkPatchingFlatInDim`. -/
theorem linkPatchingFlatInDim_of_globalR (hR : LinkInputsFlatGiveGlobalRFFiniteInDim.{u} p n)
    (h : StrongResolutionOfGlobalRFFiniteInDim.{u} p n) : LinkPatchingFlatInDim.{u} p n :=
  fun hL k _ _ hk X f _ _ hX =>
    exists_isStrongResolution_of_globalR h k hk (hR hL k hk) X f hX

/-- Corollary 8.5.2 with Statement C♭ in the form of `LinkPatchingFlatInDim`. Parts (a), (b) and (c) of Question 8.4.3 from Statement C♭ and Statement P over every F-finite field of characteristic `p` give it, through Theorem 11.2.4 and Theorem 12.3.1. -/
theorem linkPatchingFlatInDim_of_statements
    (ha : ChartNearFibreOfLinkInputsFlatFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFlatFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFlatFFiniteInDim.{u} p n) (hP : FramePatchingInDim.{u} p n) :
    LinkPatchingFlatInDim.{u} p n :=
  fun hL k _ _ hk X f _ _ hX =>
    let ⟨_, _, W, π, J, _, hs, _⟩ :=
      (GlobalRTrivialInDim.oneBlowupMonomialInDim_of_charP hk fun A _ hA =>
        hasGlobalR_of_hasPropertyRAt_over (hP k hk)
          (propertyRAtInDim_of_linkInputsFlatOver (ha k hk) (hb k hk) (hc k hk) (hL.over k hk))
          A hA).oneBlowupInDim.exists_resolution X f hX
    ⟨W, π, J, hs⟩

/-- **Theorem 22.1.1** of Volume 10 in characteristic `p`, from the restated Statement P with Statement C♭. Let `k` be an F-finite field of characteristic `p` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)` and `C♭_n(k)` (`hL`) and the restated Statement `P_n(k)` with Statement C♭ (`hP`, `FramePatchingCodimFlatOver`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`. -/
theorem resolution_of_framePatchingCodimFlatOver_charP (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (hL : LinkInputsFlatOver p k n)
    (hP : FramePatchingCodimFlatOver p n k) : ResolutionConclusionsOver n k :=
  .of_oneBlowupMonomialInDim (GlobalRTrivialInDim.oneBlowupMonomialInDim_of_charP hk
    (globalRTrivialInDim_of_framePatchingCodimFlatOver hP hk hL))

/-- **Theorem 22.1.3** of Volume 10 (Corollary 1.6.5) in characteristic `p`, from the restated Statement P with Statement C♭. Let `k` be a perfect field of characteristic `p` and `n ≥ 0`. Assume:

* the open Statements `F_n(k)` and `C♭_n(k)` (`hF`, `hC`);
* the restated Statement `P_n(k)` with Statement C♭ (`hP`, `FramePatchingCodimFlatOver`).

Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`. Statements O and X hold in every transcendence degree (`Monomialization.statementO_of_perfect`, `Monomialization.statementX_of_perfect`), so they are not hypotheses.

This is `resolution_of_perfect_of_codimPatching_charP` with two hypotheses changed:

* `hC` is Statement C♭, which is weaker than Statement C;
* `hP` is the restated Statement P with Statement C♭, which is stronger than the old one (issue #1435, comment 7616726726). -/
theorem resolution_of_perfect_of_codimPatchingFlat_charP (k : Type u) [Field k] [PerfectField k]
    [CharP k p] (hF : ApproximateAdditiveFlowOver p k n) (hC : StableChartFlatOver k n)
    (hP : FramePatchingCodimFlatOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_framePatchingCodimFlatOver_charP k (isFFiniteField_of_perfectRing k p)
    ⟨Monomialization.monomialization_of_perfect k
      (fun d _ _ => ⟨Monomialization.statementO_of_perfect k d,
        Monomialization.statementX_of_perfect k d⟩)
      (Monomialization.statementT_of_approximateAdditiveFlowOver hF), hF, hC⟩ hP

end Singularity
