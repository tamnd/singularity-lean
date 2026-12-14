/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Separation

/-!
# Tubes on the scheme itself

This file proves Proposition 7.3.8 of Volume 10 for the identity model `W = X`: the reduction map `w ↦ centre of w` from the normalized link `L(X, π)` to `X` is anticontinuous. The tube of a closed set is open, and the tube of an open set is closed.

## Main results

* `Singularity.LinkPoint.continuous_idealNorm`: `w ↦ |J|_w` is continuous on the link.
* `Singularity.LinkPoint.isOpen_setOf_centre_mem_support`: Proposition 7.3.8(1) for `W = X`. For an ideal sheaf `J` the tube of `V(J)` is `{w : |J|_w < 1}`, so it is open.
* `Singularity.LinkPoint.isOpen_tube_of_isClosed`: the tube of a closed set `F` of `X` is open, using the vanishing ideal of `F`.
* `Singularity.LinkPoint.isClosed_tube_of_isOpen`: Proposition 7.3.8(2) for `W = X`: the tube of an open set is closed.

## What is not proved

For a model `p : W → X` other than the identity, the book transports these statements through the homeomorphism `L(X, π) ≅ L(W, π 𝒪_W)` of Theorem 7.3.5. That needs the valuative criterion for the proper map `p`, which is not here.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkPoint

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- The norm `w ↦ |J|_w` of an ideal sheaf is continuous on the normalized link. -/
theorem continuous_idealNorm (J : X.IdealSheafData) :
    Continuous fun w : LinkPoint X π => w.idealNorm J := by
  have hind : Topology.IsInducing fun (w : LinkPoint X π) (J : X.IdealSheafData) => w.idealNorm J :=
    ⟨rfl⟩
  exact (continuous_apply J).comp hind.continuous

/-- Proposition 7.3.8(1) for the identity model: on a locally Noetherian scheme, the points of the
link centred in the support of an ideal sheaf `J` are the points with `|J|_w < 1`, so they form an
open set. -/
theorem isOpen_setOf_centre_mem_support [IsLocallyNoetherian X] (J : X.IdealSheafData) :
    IsOpen {w : LinkPoint X π | w.centre ∈ J.support} := by
  have : {w : LinkPoint X π | w.centre ∈ J.support} = {w | w.idealNorm J < 1} := by
    ext w
    exact w.idealNorm_lt_one_iff.symm
  rw [this]
  exact isOpen_lt (continuous_idealNorm J) continuous_const

/-- The tube `{w : centre of w ∈ F}` of a closed set `F` of a locally Noetherian scheme is open in
the normalized link. -/
theorem isOpen_tube_of_isClosed [IsLocallyNoetherian X] {F : Set X} (hF : IsClosed F) :
    IsOpen {w : LinkPoint X π | w.centre ∈ F} := by
  have h := isOpen_setOf_centre_mem_support (π := π)
    (Scheme.IdealSheafData.vanishingIdeal ⟨F, hF⟩)
  simp_rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
  exact h

/-- Proposition 7.3.8(2) for the identity model: the tube `{w : centre of w ∈ V}` of an open set
`V` of a locally Noetherian scheme is closed in the normalized link. -/
theorem isClosed_tube_of_isOpen [IsLocallyNoetherian X] {V : Set X} (hV : IsOpen V) :
    IsClosed {w : LinkPoint X π | w.centre ∈ V} := by
  have h := isOpen_tube_of_isClosed (π := π) hV.isClosed_compl
  rw [← isOpen_compl_iff]
  exact h

end LinkPoint

end Singularity
