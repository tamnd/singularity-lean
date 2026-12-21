/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClosureFrameClass
import Singularity.Frames.ClosureFrameCodim
import Singularity.Frames.ClosureLogResolutionCodim

/-!
# Global property (R) for the closure frame

This file is part of item P8 of the route for Statement P on issue #1432, step L8. Let `A` be a frame with the chain conditions whose codimension is at most `d` at every point of its link, and assume the induction hypothesis of the triple induction at `(A, d)` (`Singularity.LinkFrame.CodimSmallerR`). Let `g : Y ⟶ X` be a stable log resolution of `J (b + π^M)` along `I`, with `b` invariant and nonzero at some point, and let `A_V` be the frame on the open set `V` of `Y`. Then a closure frame `Z` of `A_V` with the constraints of step L6 has global property (R).

* `Z` has the chain conditions, since `A_V` has them (step L8a).
* `A_V` has the effective dimension and the torus rank of `A`, so `n(Z) < n(A)`, or `n(Z) = n(A)` and `j(Z) < j(A)` (step L8a).
* The codimension of `A_V` is at most `d`, so the codimension of `Z` is at most `d` with the same bound (step L7).

So `Z` comes before `(A, d)` in the triple induction, and the induction hypothesis applies to it. At step 4 of the argument at a maximal point `m` that is not valuative, this is applied with `b` the bad ideal of the closure of the kernel point of `m` and `Z` the closure frame of step L6.

## Main results

* `Singularity.LinkFrame.IsStableLogResolution.hasGlobalR_of_l6Constraints`: a closure frame of `A_V` with the constraints of step L6 has global property (R).
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace Singularity

namespace LinkFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k}
  {J b I : A.X.IdealSheafData} {M : ℕ} {Y : Scheme.{u}} {g : Y ⟶ A.X}

/-- **Closure frames of `A_V` have global property (R).** Let `A` have the chain conditions and codimension at most `d`, under the induction hypothesis at `(A, d)`. A closure frame `Z` of `A_V` with the constraints of step L6 has the chain conditions, comes before `(A, d)` in the triple induction and has codimension at most `d`, so it has global property (R). -/
theorem IsStableLogResolution.hasGlobalR_of_l6Constraints
    (hLR : A.IsStableLogResolution (J * (b ⊔ A.boundary ^ M)) I g) (hA : A.ChainConditions)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) {d : ℕ} (hcod : A.CodimLE d)
    (hIH : A.CodimSmallerR p LinkFrame.ChainConditions d)
    {C : (hLR.localFrame hA.integral hbinv hb0).ClosureFrame} (hL : C.L6Constraints) :
    C.frame.HasGlobalR p :=
  C.hasGlobalR_of_codimSmallerR (hLR.n_localFrame hA.integral hbinv hb0)
    (hLR.j_localFrame hA.integral hbinv hb0)
    (hL.chainConditions (hLR.chainConditions_localFrame hA hbinv hb0))
    (C.codimLE hL (hLR.codimLE_localFrame hA hbinv hb0 hcod)) hIH

end LinkFrame

end Singularity
