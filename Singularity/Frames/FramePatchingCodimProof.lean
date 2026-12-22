/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditions
import Singularity.Frames.CubeControlBaseChange
import Singularity.Frames.FrameSliceControl
import Singularity.Frames.RealFrame
import Singularity.Frames.WallTranslationDischarge
import Singularity.Statements.FramePatchingCodim

/-!
# The restated Statement P from its clauses

This file assembles the restated Statement `P_n(k)` (`FramePatchingCodimOver`, item PC.11 of issue #1432) for the class of link frames with the chain conditions (`LinkFrame.ChainConditions`). Every part of the statement except the clauses P2 and P4 to P8 is proved, and those clauses are explicit hypotheses.

The patching system of a frame `A` is `G(A)` of Definition 11.3.1 (`LinkFrame.frameSystemOf`) with the Gauss points of Section 9.2 on the cubes (`LinkFrame.CubeFrame.gaussPointOnLink`) and the base change of control between cube frames (`LinkFrame.cubeControlBaseChange`). It is `LinkFrame.gaussFrameSystem`. The hypotheses are stated for this one patching system, so a proof of a clause may use the chosen Gauss points.

## Main definitions

* `LinkFrame.gaussFrameSystem hk A`: the patching system `G(A)` with the Gauss points of Section 9.2.

## Main results

* `framePatchingCodimOver_of_codimClauses`: the restated Statement `P_n(k)` with `𝒜 = ChainConditions`, from P2 in its control form (`LinkFrame.CubeSliceGluing`) and from P4, P5 and P7, P6 and P8 for `G(A)` under the induction hypothesis of the triple induction.

## The proof

The trivial frames have the chain conditions (`LinkFrame.chainConditions_of_isTrivial`), and a frame with the chain conditions has codimension at most some `m` at every point of its link (`LinkFrame.ChainConditions.exists_codimLE`). P1 for `G(A)` is `LinkFrame.frameSystemOf_gluing_of_chainConditions`, and P2 follows from its control form by `LinkFrame.sliceGluing_frameSystemOf`. The clauses `CodimClauses` are the four hypotheses `h4`, `h57`, `h6` and `h8`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {p : ℕ} {k : Type u} [Field k]

/-- The patching system `G(A)` of Definition 11.3.1 for a link frame `A` over an F-finite field `k` of characteristic `p` (`frameSystemOf`), with the Gauss points of Section 9.2 on the cubes (`CubeFrame.gaussPointOnLink`) and the base change of control between cube frames (`cubeControlBaseChange`). -/
noncomputable abbrev gaussFrameSystem [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (A : LinkFrame.{u} k) : A.FrameSystem p :=
  A.frameSystemOf (fun S => (A.cubeFrame S).gaussPointOnLink hk) hk (cubeControlBaseChange hk A)

end LinkFrame

/-- **The restated Statement `P_n(k)` from its clauses** (item PC.11 of issue #1432), for the class `𝒜 = ChainConditions` and the patching systems `G(A) = gaussFrameSystem hk A`. Let `k` be a field of characteristic `p`. Assume, for F-finite `k` and every frame `A` with the chain conditions and `n(A) ≤ n`:

* `hS`: P2 for `G(A)` in its control form, `A.CubeSliceGluing p`;

and, if moreover Statements `M_n(k)`, `F_n(k)` and `C_n(k)` hold, for every bound `m` such that `A` has codimension at most `m` at every point of its link and every frame with the chain conditions before `(A, m)` in the triple induction has global property (R) (`CodimSmallerR`):

* `h4`: P4 (local boxes) for `G(A)` at every point of `L_∅`;
* `h57`: P5 (extension) and P7 (family principalization) for `G(A)`;
* `h6`: P6 (thickening) for `G(A)`;
* `h8`: P8 (charts near the level fibre) for `G(A)` at every point of `L_∅`.

Then the restated Statement `P_n(k)` holds. -/
theorem framePatchingCodimOver_of_codimClauses {p n : ℕ} [Fact p.Prime] {k : Type u} [Field k]
    [CharP k p]
    (hS : IsFFiniteField k p → ∀ A : LinkFrame.{u} k, A.ChainConditions → A.n ≤ n →
      A.CubeSliceGluing p)
    (h4 : ∀ hk : IsFFiniteField k p, LinkInputsOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w, (A.gaussFrameSystem hk).sys.LocalBoxAt w)
    (h57 : ∀ hk : IsFFiniteField k p, LinkInputsOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          (A.gaussFrameSystem hk).sys.Extension ∧
            (A.gaussFrameSystem hk).sys.FamilyPrincipalization)
    (h6 : ∀ hk : IsFFiniteField k p, LinkInputsOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          (A.gaussFrameSystem hk).sys.Thickening)
    (h8 : ∀ hk : IsFFiniteField k p, LinkInputsOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w, (A.gaussFrameSystem hk).sys.ChartsNearFibreAt w) :
    FramePatchingCodimOver p n k := framePatchingCodimOver_of_inert <| by
  intro hk hL
  refine ⟨LinkFrame.ChainConditions, fun A h => LinkFrame.chainConditions_of_isTrivial (A := A) h,
    fun A h => h.exists_codimLE, fun A hA hn => ⟨A.gaussFrameSystem hk, ?_, ?_, fun m hm hR => ?_⟩⟩
  · exact LinkFrame.frameSystemOf_gluing_of_chainConditions _ hk _ hA
  · exact LinkFrame.sliceGluing_frameSystemOf _ hk _ (hS hk A hA hn)
  · obtain ⟨h5, h7⟩ := h57 hk hL A hA hn m hm hR
    exact ⟨h5, h6 hk hL A hA hn m hm hR, h7,
      fun w => ⟨h4 hk hL A hA hn m hm hR w, h8 hk hL A hA hn m hm hR w⟩⟩

end Singularity
