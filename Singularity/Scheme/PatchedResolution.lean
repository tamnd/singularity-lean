/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.FFiniteResolution
import Singularity.Statements.PatchedKernels

/-!
# Resolution from the five fields

This file proves that the five fields of `PatchedKernelsInDim p n` give resolution of singularities in dimension `n` over fields of characteristic `p`. The three local statements form the inputs at the link, the patching at the link turns them into strong resolution of integral varieties over F-finite fields, `IntegralStrongResolutionFFiniteInDim.resolutionFFiniteInDim` turns this into resolution over F-finite fields, and the passage to all fields ends the proof.

## Main results

* `resolutionInDim_of_patchedKernelsInDim`: `PatchedKernelsInDim p n` gives `ResolutionInDim p n`.
* `StrongResolutionInDim.linkPatching` and `StrongResolutionInDim.allFields`: the strong form `StrongResolutionInDim p n` gives the fields `linkPatching` and `allFields` as constant functions.
-/

universe u

namespace Singularity

/-- The five fields of the proof give resolution of singularities in dimension `n` over fields of characteristic `p`. -/
theorem resolutionInDim_of_patchedKernelsInDim {p n : ℕ} [Fact p.Prime]
    (h : PatchedKernelsInDim.{u} p n) : ResolutionInDim.{u} p n :=
  h.allFields (h.linkPatching ⟨h.monomialization, h.flows, h.charts⟩).resolutionFFiniteInDim

/-- The strong form gives the field `linkPatching`: it gives strong resolution of integral varieties over F-finite fields without the inputs at the link. -/
theorem StrongResolutionInDim.linkPatching {p n : ℕ} [Fact p.Prime]
    (h : StrongResolutionInDim.{u} p n) :
    LinkInputsFFinite.{u} p n → IntegralStrongResolutionFFiniteInDim.{u} p n :=
  fun _ k _ _ _ X f _ _ hX => h k X f hX

/-- The strong form gives the field `allFields`: it gives resolution over every field of characteristic `p` without resolution over F-finite fields. -/
theorem StrongResolutionInDim.allFields {p n : ℕ} [Fact p.Prime]
    (h : StrongResolutionInDim.{u} p n) :
    ResolutionFFiniteInDim.{u} p n → ResolutionInDim.{u} p n :=
  fun _ => h.resolutionInDim

end Singularity
