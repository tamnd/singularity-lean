/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.OneBlowupGlue
import Singularity.Frames.Reduction
import Singularity.Reduction.OneBlowupResolution

/-!
# The reduction theorem and its corollary

This file proves Theorem 12.3.1 of Volume 10 over all F-finite fields of characteristic `p` at once with no hypotheses, Theorem 8.5.1 from Statement P alone, and Corollary 8.5.2: Statements `M_n(k)`, `F_n(k)` and `C_n(k)` give `OB_n(k)`, and every variety of dimension at most `n` over the F-finite field `k` has a strong resolution by one blowup along an ideal with the singular locus as support.

Corollary 8.5.2 is Proposition 8.4.3, Theorem 8.5.1 and Corollary 8.1.6, and as in the book it assumes the statements for the field `k` alone. Proposition 8.4.3 enters as parts (a), (b) and (c) of Question 8.4.3, Theorem 8.5.1 as Theorem 11.2.4 over `k` (`hasGlobalR_of_hasPropertyRAt_over`) with Statement `P_n(k)`, and Theorem 12.3.1 over `k` (`GlobalRTrivialInDim.oneBlowupMonomialInDim_of_charP`). Corollary 8.1.6 is `OneBlowupInDim.exists_resolution` of `Singularity/Reduction/OneBlowupResolution.lean`, applied to `OB_n(k)` of Definition 8.1.3, which the monomial form of Theorem 8.5.1 contains (`OneBlowupMonomialInDim.oneBlowupInDim`).

The results of Kato that Theorem 12.3.1 uses, Theorem 12.1.3, A.3.2 and Proposition 9.1.2(c), are proved in characteristic `p` (`toricResolutionOfLogRegularCharP`, `katoChartNear`, `katoLogRefinement_of_field`). So Theorem 12.3.1 over F-finite fields of characteristic `p` (`GlobalRTrivialInDim.oneBlowupMonomialInDim_of_charP`), Theorem 8.5.1 and Corollary 8.5.2 take none of them.

## Main results

* `OneBlowup.strongResolutionOfGlobalR`: Theorem 12.3.1 over all F-finite fields of characteristic `p`, with no hypotheses.
* `oneBlowup_of_framePatching`: Theorem 8.5.1 from Statement P alone.
* `OneBlowupMonomialInDim.oneBlowupInDim`: the monomial form of `OB_n(k)` gives `OB_n(k)`.
* `oneBlowup_of_statements`: Corollary 8.5.2, Statements `M_n(k)`, `F_n(k)` and `C_n(k)` give `OB_n(k)`.
* `exists_isStrongResolution_of_statements`: Corollary 8.5.2, Statements `M_n(k)`, `F_n(k)` and `C_n(k)` give, for every variety over `k` of dimension at most `n`, a closed nowhere dense singular locus and a strong resolution by one blowup along an ideal with the singular locus as support.
* `linkPatchingInDim_of_statements`: the field `linkPatching` of `PatchedKernelsInDim` from Corollary 8.5.2.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- **Theorem 12.3.1** of Volume 10 over F-finite fields of characteristic `p`, with no hypotheses (`StrongResolutionOfGlobalRFFiniteInDim`): for every F-finite field `k` of characteristic `p`, global property (R) of the trivial link frames over `k` of dimension at most `n` gives `OneBlowupMonomialInDim n k`. -/
theorem OneBlowup.strongResolutionOfGlobalR (p n : ℕ) [Fact p.Prime] :
    StrongResolutionOfGlobalRFFiniteInDim.{u} p n :=
  fun _ _ _ hk hR => GlobalRTrivialInDim.oneBlowupMonomialInDim_of_charP hk hR

/-- **Theorem 8.5.1** of Volume 10 from Statement P alone: Statement P, the abstract patching theorem (Theorem 11.2.4) and Theorem 12.3.1 (`OneBlowup.strongResolutionOfGlobalR`, proved in characteristic `p`) give `ReductionFFiniteInDim p n`. -/
theorem oneBlowup_of_framePatching {p n : ℕ} [Fact p.Prime] (hP : FramePatchingInDim.{u} p n) :
    ReductionFFiniteInDim.{u} p n :=
  oneBlowup_of_propertyRAt hP (OneBlowup.strongResolutionOfGlobalR p n)

/-- The monomial form of `OB_n(k)` gives `OB_n(k)` of Definition 8.1.3: take `𝒥 = B`, and forget that the blowup centre has the support of `B` and the monomiality of `𝒥`. -/
theorem OneBlowupMonomialInDim.oneBlowupInDim {n : ℕ} {k : Type u} [Field k]
    (h : OneBlowupMonomialInDim.{u} n k) : OneBlowupInDim.{u} n k :=
  fun X f _ hX B hB hint => by
    obtain ⟨W, π, 𝔞, h𝔞, hbl, hreg, hprop, E, hE, hsnc, -⟩ := h X f hX B hB hint B le_rfl
    exact ⟨W, π, 𝔞, hbl, h𝔞.le, hreg, hprop, E, hE, hsnc⟩

/-- Corollary 8.5.2, first part, over the field `k`. Assume Statements `M_n(k)`, `F_n(k)` and `C_n(k)`, positive answers to parts (a), (b) and (c) of Question 8.4.3 for `k` and `n` (Proposition 8.4.3), and Statement `P_n(k)`. Then `OB_n(k)` holds, with the monomial form of Theorem 8.5.1. The statements are used at `k` alone: Proposition 8.4.3 gives property (R) at the valuative points of the frames over `k` (`propertyRAtInDim_of_linkInputsOver`), Theorem 11.2.4 over `k` turns it into global property (R) (`hasGlobalR_of_hasPropertyRAt_over`), and Theorem 12.3.1 over `k` gives `OB_n(k)`. -/
theorem oneBlowup_of_statements {p n : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    (hL : LinkInputsOver p k n) (ha : ChartNearFibreOfLinkInputsOver p n k)
    (hb : ChartsOverBoxesOfLinkInputsOver p n k) (hc : NewFlowOfLinkInputsOver p n k)
    (hP : FramePatchingOver p n k) (hk : IsFFiniteField k p) : OneBlowupMonomialInDim.{u} n k :=
  GlobalRTrivialInDim.oneBlowupMonomialInDim_of_charP hk fun A _ hA =>
    hasGlobalR_of_hasPropertyRAt_over hP (propertyRAtInDim_of_linkInputsOver ha hb hc hL) A hA

/-- **Corollary 8.5.2**, second part. Under the hypotheses of `oneBlowup_of_statements` for the F-finite field `k` of characteristic `p`, let `X` be a variety over `k` of dimension at most `n`. Then `Sing X` is closed with empty interior, and there is an ideal sheaf `J` with support `Sing X` whose blowup is a strong resolution and a resolution of `X` (Corollary 8.1.6). -/
theorem exists_isStrongResolution_of_statements {p n : ℕ} [Fact p.Prime] {k : Type u} [Field k]
    [CharP k p] (hL : LinkInputsOver p k n) (ha : ChartNearFibreOfLinkInputsOver p n k)
    (hb : ChartsOverBoxesOfLinkInputsOver p n k) (hc : NewFlowOfLinkInputsOver p n k)
    (hP : FramePatchingOver p n k) (hk : IsFFiniteField k p) (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n) :
    IsClosed (regularLocus X)ᶜ ∧ interior (regularLocus X)ᶜ = ∅ ∧
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData),
        (J.support : Set X) = (regularLocus X)ᶜ ∧ IsStrongResolution π J ∧ IsResolution π :=
  (oneBlowup_of_statements hL ha hb hc hP hk).oneBlowupInDim.exists_resolution X f hX

/-- The field `linkPatching` of `PatchedKernelsInDim` from Corollary 8.5.2. Given parts (a), (b) and (c) of Question 8.4.3 and Statement P over every F-finite field of characteristic `p`, Statements M, F and C give a strong resolution of every integral variety of dimension at most `n` over an F-finite field of characteristic `p`. -/
theorem linkPatchingInDim_of_statements {p n : ℕ} [Fact p.Prime]
    (ha : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFFiniteInDim.{u} p n) (hP : FramePatchingInDim.{u} p n) :
    LinkPatchingInDim.{u} p n :=
  fun hL k _ _ hk X f _ _ hX =>
    let ⟨_, _, W, π, J, _, hs, _⟩ :=
      exists_isStrongResolution_of_statements (hL.over k hk) (ha k hk) (hb k hk) (hc k hk)
        (hP k hk) hk X f hX
    ⟨W, π, J, hs⟩

end Singularity
