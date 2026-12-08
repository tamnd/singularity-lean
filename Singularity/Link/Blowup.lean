/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Models
import Singularity.Scheme.NormalizedBlowupIso
import Singularity.Scheme.OneBlowup

/-!
# Blowups act on the link by homeomorphisms

This file proves Theorem 7.6.3(1) of Volume 10. Let `J` be an ideal sheaf on `X` with `V(J) ⊆ V(π)`, and let `p : W ⟶ X` be the blowup or the normalized blowup of `X` along `J`. Then `p` is a model of `(X, π)`: it is proper, and it is an isomorphism over the complement of `V(J)`, which contains the complement of `V(π)`. So Theorem 7.3.5 (`Singularity.LinkPoint.comapHomeomorph`) shows that the restriction map `L(W, π 𝒪_W) → L(X, π)` is a homeomorphism.

For the normalized blowup the isomorphism over the complement of `V(J)` needs the local rings of `X` there to be normal. The book gets this from the pair condition, which asks `X \ V(π)` to be regular. The lemma used here (`Singularity.IsNormalizedBlowup.isIso_restrict_supportCompl`) asks `X` to be integral with all local rings integrally closed, so the statement for normalized blowups carries these hypotheses.

## Main results

* `Singularity.IsBlowup.isHomeomorph_comap`: Theorem 7.6.3(1) for the blowup.
* `Singularity.IsNormalizedBlowup.isHomeomorph_comap`: Theorem 7.6.3(1) for the normalized blowup.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

variable {X W : Scheme.{u}} {p : W ⟶ X} {J π : X.IdealSheafData}

/-- A proper morphism that is an isomorphism over the complement of `V(J)`, with `V(J) ⊆ V(π)`,
restricts to a homeomorphism of normalized links `L(W, π 𝒪_W) → L(X, π)`. -/
theorem isHomeomorph_comap_of_isIso_restrict_supportCompl [CompactSpace X]
    [IsLocallyNoetherian X] [IsLocallyNoetherian W] [IsProper p] [IsIso (p ∣_ supportCompl J)]
    (hJ : J.support ≤ π.support) : IsHomeomorph (LinkPoint.comap (π := π) p) := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  have h := (LinkPoint.comapHomeomorph p (U := supportCompl J)
    (Set.compl_subset_compl.mpr hJ)).isHomeomorph
  rwa [show ⇑(LinkPoint.comapHomeomorph p (U := supportCompl J) (Set.compl_subset_compl.mpr hJ)) =
    LinkPoint.comap p from funext (LinkPoint.comapHomeomorph_apply p _)] at h

/-- Theorem 7.6.3(1) for blowups: if `p : W ⟶ X` is the blowup of a quasi-compact locally
Noetherian scheme `X` along an ideal sheaf `J` with `V(J) ⊆ V(π)`, the restriction map
`L(W, π 𝒪_W) → L(X, π)` is a homeomorphism. -/
theorem IsBlowup.isHomeomorph_comap [CompactSpace X] [IsLocallyNoetherian X] (hp : IsBlowup p J)
    (hJ : J.support ≤ π.support) : IsHomeomorph (LinkPoint.comap (π := π) p) := by
  have := hp.isProper
  have := hp.locallyNoetherian
  have := hp.isIso_restrict_supportCompl
  exact isHomeomorph_comap_of_isIso_restrict_supportCompl hJ

/-- Theorem 7.6.3(1) for normalized blowups: if `p : W ⟶ X` is the normalized blowup of a
quasi-compact locally Noetherian integral scheme `X` with integrally closed local rings along an
ideal sheaf `J` with `V(J) ⊆ V(π)`, the restriction map `L(W, π 𝒪_W) → L(X, π)` is a
homeomorphism. -/
theorem IsNormalizedBlowup.isHomeomorph_comap [CompactSpace X] [IsLocallyNoetherian X]
    [IsIntegral X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hp : IsNormalizedBlowup p J) (hJ : J.support ≤ π.support) :
    IsHomeomorph (LinkPoint.comap (π := π) p) := by
  have := hp.isProper
  have := hp.isLocallyNoetherian
  have := hp.isIso_restrict_supportCompl hX
  exact isHomeomorph_comap_of_isIso_restrict_supportCompl hJ

end Singularity
