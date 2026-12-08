/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.OneBlowupGlue
import Singularity.Frames.Reduction
import Singularity.Reduction.OneBlowupResolution

/-!
# The reduction theorem and its corollary

This file proves Theorem 8.5.1 of Volume 10 with Theorem 12.3.1 from `Singularity/Frames/OneBlowupGlue.lean`, and Corollary 8.5.2: Statements M, F and C give `OB_n(k)`, and every variety of dimension at most `n` over an F-finite field has a strong resolution by one blowup along an ideal with the singular locus as support.

Corollary 8.5.2 is Proposition 8.4.3, Theorem 8.5.1 and Corollary 8.1.6. Proposition 8.4.3 enters as parts (a), (b) and (c) of Question 8.4.3, Theorem 8.5.1 as `oneBlowup_of_propertyRAt` with Statement P, and Theorem 12.3.1 through its inputs `OneBlowup.OneBlowupInputs`. Corollary 8.1.6 is `OneBlowupInDim.exists_resolution` of `Singularity/Reduction/OneBlowupResolution.lean`, applied to `OB_n(k)` of Definition 8.1.3, which the monomial form of Theorem 8.5.1 contains (`OneBlowupMonomialInDim.oneBlowupInDim`).

## Main results

* `oneBlowup_of_propertyRAt_of_inputs`: Theorem 8.5.1 from Statement P and the inputs of Theorem 12.3.1.
* `OneBlowupMonomialInDim.oneBlowupInDim`: the monomial form of `OB_n(k)` gives `OB_n(k)`.
* `oneBlowup_of_statements`: Corollary 8.5.2, Statements M, F and C give `OB_n(k)`.
* `exists_isStrongResolution_of_statements`: Corollary 8.5.2, Statements M, F and C give, for every variety of dimension at most `n`, a closed nowhere dense singular locus and a strong resolution by one blowup along an ideal with the singular locus as support.
* `linkPatchingInDim_of_statements`: the field `linkPatching` of `PatchedKernelsInDim` from Corollary 8.5.2.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Theorem 8.5.1 from Statement P, the abstract patching theorem and the inputs of Theorem 12.3.1 in characteristic `p` (`OneBlowup.OneBlowupInputs`). -/
theorem oneBlowup_of_propertyRAt_of_inputs {p n : ℕ} [Fact p.Prime]
    (hP : FramePatchingInDim.{u} p n)
    (hin : OneBlowup.OneBlowupInputs.{u} p) :
    ReductionFFiniteInDim.{u} p n :=
  oneBlowup_of_propertyRAt hP (OneBlowup.strongResolutionOfGlobalR_of_inputs hin)

/-- The monomial form of `OB_n(k)` gives `OB_n(k)` of Definition 8.1.3: take `𝒥 = B`, and forget that the blowup centre has the support of `B` and the monomiality of `𝒥`. -/
theorem OneBlowupMonomialInDim.oneBlowupInDim {n : ℕ} {k : Type u} [Field k]
    (h : OneBlowupMonomialInDim.{u} n k) : OneBlowupInDim.{u} n k :=
  fun X f _ hX B hB hint => by
    obtain ⟨W, π, 𝔞, h𝔞, hbl, hreg, hprop, E, hE, hsnc, -⟩ := h X f hX B hB hint B le_rfl
    exact ⟨W, π, 𝔞, hbl, h𝔞.le, hreg, hprop, E, hE, hsnc⟩

/-- Corollary 8.5.2, first part. Assume Statements M, F and C over F-finite fields of characteristic `p` in dimension at most `n`, positive answers to parts (a), (b) and (c) of Question 8.4.3 (Proposition 8.4.3), Statement P, and the inputs of Theorem 12.3.1. Then `OB_n(k)` holds, with the monomial form of Theorem 8.5.1, for every F-finite field `k` of characteristic `p`. -/
theorem oneBlowup_of_statements {p n : ℕ} [Fact p.Prime] (hL : LinkInputsFFinite.{u} p n)
    (ha : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFFiniteInDim.{u} p n) (hP : FramePatchingInDim.{u} p n)
    (hin : OneBlowup.OneBlowupInputs.{u} p)
    (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) : OneBlowupMonomialInDim.{u} n k :=
  oneBlowup_of_propertyRAt_of_inputs hP hin k hk
    (propertyRAtInDim_of_linkInputs ha hb hc hL k hk)

/-- **Corollary 8.5.2**, second part. Under the hypotheses of `oneBlowup_of_statements`, let `X` be a variety of dimension at most `n` over an F-finite field `k` of characteristic `p`. Then `Sing X` is closed with empty interior, and there is an ideal sheaf `J` with support `Sing X` whose blowup is a strong resolution and a resolution of `X` (Corollary 8.1.6). -/
theorem exists_isStrongResolution_of_statements {p n : ℕ} [Fact p.Prime]
    (hL : LinkInputsFFinite.{u} p n)
    (ha : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFFiniteInDim.{u} p n) (hP : FramePatchingInDim.{u} p n)
    (hin : OneBlowup.OneBlowupInputs.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IsVariety X f] (hX : topologicalKrullDim X ≤ n) :
    IsClosed (regularLocus X)ᶜ ∧ interior (regularLocus X)ᶜ = ∅ ∧
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData),
        (J.support : Set X) = (regularLocus X)ᶜ ∧ IsStrongResolution π J ∧ IsResolution π :=
  (oneBlowup_of_statements hL ha hb hc hP hin k hk).oneBlowupInDim.exists_resolution X f hX

/-- The field `linkPatching` of `PatchedKernelsInDim` from Corollary 8.5.2. Given parts (a), (b) and (c) of Question 8.4.3, Statement P and the inputs of Theorem 12.3.1, Statements M, F and C give a strong resolution of every integral variety of dimension at most `n` over an F-finite field of characteristic `p`. -/
theorem linkPatchingInDim_of_statements {p n : ℕ} [Fact p.Prime]
    (ha : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFFiniteInDim.{u} p n) (hP : FramePatchingInDim.{u} p n)
    (hin : OneBlowup.OneBlowupInputs.{u} p) :
    LinkPatchingInDim.{u} p n :=
  fun hL k _ _ hk X f _ _ hX =>
    let ⟨_, _, W, π, J, _, hs, _⟩ :=
      exists_isStrongResolution_of_statements hL ha hb hc hP hin k hk X f hX
    ⟨W, π, J, hs⟩

end Singularity
