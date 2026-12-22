/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FramePatchingCodimProof
import Singularity.Frames.SliceGluingDischarge
import Singularity.Statements.LinkInputsFlat

/-!
# The restated Statement P with Statement C♭ from its clauses

This file assembles the restated Statement `P_n(k)` with Statement C♭ (`FramePatchingCodimFlatOver`, item PC.11♭ of issue #1432) for the class of link frames with the chain conditions (`LinkFrame.ChainConditions`) and the patching systems `G(A) = LinkFrame.gaussFrameSystem hk A`. It is the copy of `framePatchingCodimOver_of_codimClauses` for the C♭ target: by the user decision of 2026-12-13, the perfect field headline `resolution_of_perfect_of_codimPatchingFlat_charP` takes Statement C♭ (`StableChartFlatOver`), so the clauses P4 to P8 are proved from `LinkInputsFlatOver` (Statements M, F and C♭) in place of `LinkInputsOver`.

## Main results

* `framePatchingCodimFlatOver_of_codimClauses`: the restated Statement `P_n(k)` with Statement C♭, from P4, P5 and P7, P6 and P8 for `G(A)` under the induction hypothesis of the triple induction.
* `framePatchingCodimFlatOver_of_codimClauses_of_perfect`: the same over a perfect field, with the clauses stated for the F-finiteness proof `isFFiniteField_of_perfectRing`.

## The proof

As for `framePatchingCodimOver_of_codimClauses`: the trivial frames have the chain conditions (`LinkFrame.chainConditions_of_isTrivial`), a frame with the chain conditions has codimension at most some `m` at every point of its link (`LinkFrame.ChainConditions.exists_codimLE`), and P1 for `G(A)` is `LinkFrame.frameSystemOf_gluing_of_chainConditions`. The hypothesis `hS` of the old assembly is gone: P2 for `G(A)` is discharged by `LinkFrame.frameSystemOf_sliceGluing_of_chainConditions`, that is by `LinkFrame.cubeSliceGluing_of_chainConditions` (PR P2e of DS.4c). The clauses `CodimClauses` are the four hypotheses `h4`, `h57`, `h6` and `h8`, in the order of the old assembly, so that one proof of each clause feeds both.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

/-- **The restated Statement `P_n(k)` with Statement C♭ from its clauses** (item PC.11♭ of issue #1432), for the class `𝒜 = ChainConditions` and the patching systems `G(A) = gaussFrameSystem hk A`. Let `k` be a field of characteristic `p`. Assume, for F-finite `k`, Statements `M_n(k)`, `F_n(k)` and `C♭_n(k)` (`LinkInputsFlatOver`, the C♭ target), every frame `A` with the chain conditions and `n(A) ≤ n`, and every bound `m` such that `A` has codimension at most `m` at every point of its link and every frame with the chain conditions before `(A, m)` in the triple induction has global property (R) (`CodimSmallerR`):

* `h4`: P4 (local boxes) for `G(A)` at every point of `L_∅`;
* `h57`: P5 (extension) and P7 (family principalization) for `G(A)`;
* `h6`: P6 (thickening) for `G(A)`;
* `h8`: P8 (charts near the level fibre) for `G(A)` at every point of `L_∅`.

Then the restated Statement `P_n(k)` with Statement C♭ holds. Unlike `framePatchingCodimOver_of_codimClauses`, there is no hypothesis for P2: it is discharged by `LinkFrame.cubeSliceGluing_of_chainConditions`. -/
theorem framePatchingCodimFlatOver_of_codimClauses {p n : ℕ} [Fact p.Prime] {k : Type u}
    [Field k] [CharP k p]
    (h4 : ∀ hk : IsFFiniteField k p, LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w, (A.gaussFrameSystem hk).sys.LocalBoxAt w)
    (h57 : ∀ hk : IsFFiniteField k p, LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          (A.gaussFrameSystem hk).sys.Extension ∧
            (A.gaussFrameSystem hk).sys.FamilyPrincipalization)
    (h6 : ∀ hk : IsFFiniteField k p, LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          (A.gaussFrameSystem hk).sys.Thickening)
    (h8 : ∀ hk : IsFFiniteField k p, LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w, (A.gaussFrameSystem hk).sys.ChartsNearFibreAt w) :
    FramePatchingCodimFlatOver p n k := framePatchingCodimFlatOver_of_inert <| by
  intro hk hL
  refine ⟨LinkFrame.ChainConditions, fun A h => LinkFrame.chainConditions_of_isTrivial (A := A) h,
    fun A h => h.exists_codimLE, fun A hA hn => ⟨A.gaussFrameSystem hk, ?_, ?_, fun m hm hR => ?_⟩⟩
  · exact LinkFrame.frameSystemOf_gluing_of_chainConditions _ hk _ hA
  · exact LinkFrame.frameSystemOf_sliceGluing_of_chainConditions _ hk _ hA
  · obtain ⟨h5, h7⟩ := h57 hk hL A hA hn m hm hR
    exact ⟨h5, h6 hk hL A hA hn m hm hR, h7,
      fun w => ⟨h4 hk hL A hA hn m hm hR w, h8 hk hL A hA hn m hm hR w⟩⟩

/-- **The restated Statement `P_n(k)` with Statement C♭ from its clauses over a perfect field** (item PC.11♭ of issue #1432). This is `framePatchingCodimFlatOver_of_codimClauses` at a perfect field `k`, the only case used by the headline `resolution_of_perfect_of_codimPatchingFlat_charP`. A perfect field is F-finite (`isFFiniteField_of_perfectRing`), so the clauses are stated for the patching systems `G(A)` built from that proof, in the order of the general form. -/
theorem framePatchingCodimFlatOver_of_codimClauses_of_perfect {p n : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [PerfectField k] [CharP k p]
    (h4 : LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w, (A.gaussFrameSystem (isFFiniteField_of_perfectRing k p)).sys.LocalBoxAt w)
    (h57 : LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          (A.gaussFrameSystem (isFFiniteField_of_perfectRing k p)).sys.Extension ∧
            (A.gaussFrameSystem (isFFiniteField_of_perfectRing k p)).sys.FamilyPrincipalization)
    (h6 : LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          (A.gaussFrameSystem (isFFiniteField_of_perfectRing k p)).sys.Thickening)
    (h8 : LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w, (A.gaussFrameSystem (isFFiniteField_of_perfectRing k p)).sys.ChartsNearFibreAt w) :
    FramePatchingCodimFlatOver p n k :=
  framePatchingCodimFlatOver_of_codimClauses (fun _ => h4) (fun _ => h57) (fun _ => h6)
    (fun _ => h8)

end Singularity
