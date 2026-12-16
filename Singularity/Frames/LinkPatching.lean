/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.OneBlowup
import Singularity.Scheme.RegularLocus
import Singularity.Statements.LinkPatching

/-!
# The patching at the link from global property (R)

This file proves the field `linkPatching` of `PatchedKernelsInDim` from two statements of Volume 10: the inputs at the link give global property (R) for the trivial frames (Question 8.4.3 and Theorem 11.2.4), and Theorem 12.3.1. It also uses that the singular locus of a variety is closed (`regularLocus_isOpen_of_field`).

## Main results

* `genericPoint_mem_regularLocus`: the generic point of an integral scheme is regular.
* `interior_compl_regularLocus`: the singular locus of an integral scheme has empty interior.
* `exists_isStrongResolution_of_globalR`: under the hypotheses of Theorem 12.3.1, an integral variety has a strong resolution.
* `linkPatchingInDim_of_globalR`: `LinkInputsGiveGlobalRFFiniteInDim` and `StrongResolutionOfGlobalRFFiniteInDim` give `LinkPatchingInDim`.

## The proof

Let `X` be an integral variety. Its regular locus is open, so the singular locus `Z` is closed, and `Z` is the support of its vanishing ideal `B`. The generic point is regular, and it lies in every nonempty open set, so `Z` has empty interior. Theorem 12.3.1 for `B` gives the strong resolution (`StrongResolutionOfGlobalRFFiniteInDim.isStrongResolution`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

/-- The generic point of an integral scheme is regular: its local ring is the function field. -/
theorem genericPoint_mem_regularLocus (X : Scheme.{u}) [IsIntegral X] :
    genericPoint X ∈ regularLocus X := by
  change IsRegularLocalRing X.functionField
  infer_instance

/-- The singular locus of an integral scheme has empty interior: a nonempty open set contains the generic point, which is regular. -/
theorem interior_compl_regularLocus (X : Scheme.{u}) [IsIntegral X] :
    interior (regularLocus X)ᶜ = ∅ := by
  by_contra h
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
  have hg : genericPoint X ∈ interior (regularLocus X)ᶜ :=
    ((genericPoint_spec X).mem_open_set_iff isOpen_interior).mpr ⟨x, Set.mem_univ x, hx⟩
  exact interior_subset hg (genericPoint_mem_regularLocus X)

/-- Theorem 12.3.1 resolves integral varieties. If `k` is F-finite of characteristic `p` and every trivial link frame over `k` of dimension at most `n` has global property (R), then every integral variety over `k` of dimension at most `n` has a strong resolution. The boundary is the vanishing ideal of the singular locus, which is closed by `regularLocus_isOpen_of_field`. -/
theorem exists_isStrongResolution_of_globalR {p n : ℕ} [Fact p.Prime]
    (h : StrongResolutionOfGlobalRFFiniteInDim.{u} p n)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (hR : GlobalRTrivialInDim p n k)
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsIntegral X]
    (hX : topologicalKrullDim X ≤ n) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolution π J := by
  have : LocallyOfFiniteType f := IsVariety.finiteType
  let Z : TopologicalSpace.Closeds X := ⟨(regularLocus X)ᶜ, (regularLocus_isOpen_of_field X f).isClosed_compl⟩
  have hB : ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) = (regularLocus X)ᶜ := by
    simp [Z]
  exact h.isStrongResolution k hk hR X f hX _ hB (by rw [hB]; exact interior_compl_regularLocus X)

/-- The patching at the link from global property (R). If the inputs at the link give global property (R) for the trivial frames (Question 8.4.3 and Theorem 11.2.4), then Theorem 12.3.1 gives the field `linkPatching` of `PatchedKernelsInDim`. -/
theorem linkPatchingInDim_of_globalR {p n : ℕ} [Fact p.Prime]
    (hR : LinkInputsGiveGlobalRFFiniteInDim.{u} p n)
    (h : StrongResolutionOfGlobalRFFiniteInDim.{u} p n) : LinkPatchingInDim.{u} p n :=
  fun hL k _ _ hk X f _ _ hX =>
    exists_isStrongResolution_of_globalR h k hk (hR hL k hk) X f hX

end Singularity
