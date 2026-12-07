/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.LinkPatching
import Singularity.Scheme.RegularLocus

/-!
# The patching at the link without the openness hypothesis

The main line proves the field `linkPatching` of `PatchedKernelsInDim` under the hypothesis `RegularLocusOpenOverFields`, because the proof that the regular locus is open lies outside the main line. This file discharges the hypothesis.

## Main results

* `regularLocusOpenOverFields`: the regular locus of a scheme locally of finite type over a field is open.
* `LinkInputsGiveGlobalRFFiniteInDim.linkPatchingInDim`: `LinkInputsGiveGlobalRFFiniteInDim` and Theorem 12.3.1 give `LinkPatchingInDim`.
-/

universe u

namespace Singularity

/-- The regular locus of a scheme locally of finite type over a field is open (`regularLocus_isOpen_of_field`). -/
theorem regularLocusOpenOverFields : RegularLocusOpenOverFields.{u} :=
  fun _ _ X f _ => regularLocus_isOpen_of_field X f

/-- If the inputs at the link give global property (R) for the trivial frames, then Theorem 12.3.1 gives the field `linkPatching` of `PatchedKernelsInDim`. -/
theorem LinkInputsGiveGlobalRFFiniteInDim.linkPatchingInDim {p n : ℕ} [Fact p.Prime]
    (hR : LinkInputsGiveGlobalRFFiniteInDim.{u} p n)
    (h : StrongResolutionOfGlobalRFFiniteInDim.{u} p n) : LinkPatchingInDim.{u} p n :=
  linkPatchingInDim_of_globalR regularLocusOpenOverFields hR h

end Singularity
