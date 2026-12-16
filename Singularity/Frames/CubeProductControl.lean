/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ProductControl
import Singularity.Frames.FrameVis

/-!
# Control passes to a good product on a cube frame

This file states item (M) of the plan for P2 on issue #1432 (comment 7607033464) on a cube `(X_S, π_S)` of a link frame over an F-finite field `k` of characteristic `p`: if `I K` is good at `w` and `I ▷_w J`, then `I K ▷_w J`. It is `controlsAt_mul_of_isGoodAt`, since `X_S` is an integral normal variety over `k` and `π_S` is invertible. In the plan it is applied on the cube frame `X_{S ⊔ {v}}` with `I = Ξ` and `K` a correction `R'`.

## Main results

* `LinkFrame.CubeFrame.controlsAt_mul_of_isGoodAt`: item (M) on a cube frame.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {p : ℕ}

/-- Item (M) of the plan for P2 (issue #1432) on a cube `(X_S, π_S)` of a link frame over an F-finite field `k` of characteristic `p`: for admissible `I` and `K`, if `I K` is good at `w` and `I ▷_w J`, then `I K ▷_w J`. It is `controlsAt_mul_of_isGoodAt` with the Gauss points `CubeFrame.gaussPointOnLink`. -/
theorem CubeFrame.controlsAt_mul_of_isGoodAt [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    {S : Finset Patching.Var} (C : A.CubeFrame S) {I K J : C.frame.X.IdealSheafData}
    (hI : IsAdmissible C.cubeBoundary I) (hK : IsAdmissible C.cubeBoundary K)
    {w : LinkPoint C.frame.X C.cubeBoundary}
    (hw : Singularity.IsGoodAt p C.cubeBoundary (I * K) w.toBethPoint)
    (hIJ : Singularity.ControlsAt p C.cubeBoundary I J w.toBethPoint) :
    Singularity.ControlsAt p C.cubeBoundary (I * K) J w.toBethPoint :=
  have : AlgebraicGeometry.LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : AlgebraicGeometry.QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  have : AlgebraicGeometry.IsNoetherian C.frame.X :=
    Reduction.isNoetherian_of_isVariety C.frame.toBase
  Singularity.controlsAt_mul_of_isGoodAt (fun x => ⟨inferInstance, C.frame.isIntegrallyClosed x⟩)
    (isNowhereDense_support_of_invertible C.cubeBoundary_invertible) k hk C.frame.toBase
    (C.gaussPointOnLink hk) hI hK hw hIJ

end LinkFrame

end Singularity
