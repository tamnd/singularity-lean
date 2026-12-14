/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.BaseChange
import Singularity.Scheme.BlowupFlatBaseChange
import Singularity.Scheme.FiniteBirationalBlowup

/-!
# Blowups and flat base change

This file proves Appendix A.6.5 of Volume 10 of the handbook ([Stacks, Tag 0805]), so
`BlowupFlatBaseChange` holds (`blowupFlatBaseChange_holds`).

Theorem 6.1.3(3) is `Singularity.IsBlowup.pullback_snd` of
`Singularity/Scheme/BlowupFlatBaseChange.lean`: if `π : W ⟶ X` is the blowup of `X` along `J`
and `g : X' ⟶ X` is flat with `X'` locally Noetherian, then `pullback.snd π g` is the blowup of
`X'` along `J 𝒪_{X'}`. A pullback square `W' ⟶ W`, `W' ⟶ X'` over `π` and `g` identifies `W'`
with `W ×_X X'` (`IsPullback.isoPullback`), and a blowup composed with an isomorphism is a blowup
(`Singularity.IsBlowup.iso_hom_comp`).
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

/-- Appendix A.6.5 holds: blowing up commutes with flat base change to a locally Noetherian
scheme. It is Theorem 6.1.3(3) (`IsBlowup.pullback_snd`) for any choice of the fibre product. -/
theorem blowupFlatBaseChange_holds : BlowupFlatBaseChange.{u} :=
  fun _ _ _ _ g π _ _ _ _ _ _ hπ hpb => by
    have h := (hπ.pullback_snd g).iso_hom_comp hpb.isoPullback
    rwa [IsPullback.isoPullback_hom_snd] at h

end Singularity
