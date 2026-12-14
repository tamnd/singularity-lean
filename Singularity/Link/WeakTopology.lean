/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Models

/-!
# Compact tubes and the weak topology of the link

This file proves Corollary 7.4.3 of Volume 10.

1. For a model `p : Y ⟶ X` of `(X, π)` and an open set `V` of `Y`, the tube of `V` in `L(X, π)` is compact. The proof needs only that `Y` is quasi-compact and locally Noetherian. The tube is the image of the tube of `V` in `L(Y, π 𝒪_Y)`, which is closed (Proposition 7.3.8(2)) in the compact space `L(Y, π 𝒪_Y)` (Theorem 7.4.1), under the restriction map, which is continuous. The book argues in `L(X, π)` instead, as a closed subset of a compact space; both arguments need compactness, and the one used here needs it only for `Y`.
2. The topology of `L(X, π)` is induced by the norms `|J|` of the ideal sheaves `J` with `V(J) ⊆ V(π)`. These maps are continuous, they separate the points of the link (Theorem 7.3.7), and the link is compact, so the induced map to a product of copies of `ℝ` is a closed embedding.

## Main results

* `Singularity.LinkPoint.isCompact_setOf_liesOver_centre_mem`: Corollary 7.4.3(1).
* `Singularity.LinkPoint.isCompact_tube_of_isOpen`: Corollary 7.4.3(1) for the identity model.
* `Singularity.LinkPoint.injective_idealNorm_support_le`: the norms separate points (Theorem 7.3.7).
* `Singularity.LinkPoint.isInducing_idealNorm_support_le`: Corollary 7.4.3(2).
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

namespace LinkPoint

variable {X Y : Scheme.{u}} {π : X.IdealSheafData}

/-- Corollary 7.4.3(1) for the identity model: on a quasi-compact locally Noetherian scheme `X`, the
tube `{w : centre of w ∈ V}` of an open set `V` is compact in the normalized link. -/
theorem isCompact_tube_of_isOpen [CompactSpace X] [IsLocallyNoetherian X] {V : Set X}
    (hV : IsOpen V) : IsCompact {w : LinkPoint X π | w.centre ∈ V} :=
  (isClosed_tube_of_isOpen hV).isCompact

/-- Corollary 7.4.3(1): for a morphism `p : Y ⟶ X` with `Y` quasi-compact and locally Noetherian,
in particular for a model of `(X, π)`, the tube `{w : red_Y(w) ∈ V}` in `L(X, π)` of an open set
`V` of `Y`, the set of points that lift to a point of `Y^beth` centred in `V`, is compact. -/
theorem isCompact_setOf_liesOver_centre_mem (p : Y ⟶ X) [CompactSpace Y] [IsLocallyNoetherian Y]
    {V : Set Y} (hV : IsOpen V) :
    IsCompact {w : LinkPoint X π |
      ∃ v : BethPoint Y, v.LiesOver p w.toBethPoint ∧ v.centre ∈ V} := by
  rw [← image_comap_setOf_centre_mem]
  exact (isCompact_tube_of_isOpen hV).image (continuous_comap p)

/-- The norms `|J|` of the ideal sheaves `J` with `V(J) ⊆ V(π)` separate the points of the
normalized link (Theorem 7.3.7). -/
theorem injective_idealNorm_support_le [IsLocallyNoetherian X] :
    Function.Injective fun (w : LinkPoint X π)
      (J : {J : X.IdealSheafData // J.support ≤ π.support}) => w.idealNorm J.1 := by
  intro w w' h
  refine eq_of_idealNorm_eq fun J hJ => ?_
  exact congrFun h ⟨J, hJ⟩

/-- Corollary 7.4.3(2): on a quasi-compact locally Noetherian scheme `X`, the topology of the
normalized link `L(X, π)` is the coarsest topology for which the maps `w ↦ |J|_w` are continuous,
for the ideal sheaves `J` with `V(J) ⊆ V(π)`. -/
theorem isInducing_idealNorm_support_le [CompactSpace X] [IsLocallyNoetherian X] :
    IsInducing fun (w : LinkPoint X π) (J : {J : X.IdealSheafData // J.support ≤ π.support}) =>
      w.idealNorm J.1 := by
  have hc : Continuous fun (w : LinkPoint X π)
      (J : {J : X.IdealSheafData // J.support ≤ π.support}) => w.idealNorm J.1 :=
    continuous_pi fun J => continuous_idealNorm J.1
  exact (hc.isClosedEmbedding injective_idealNorm_support_le).isInducing

end LinkPoint

end Singularity
