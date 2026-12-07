/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Lex
import Singularity.Frames.LinkPatching
import Singularity.Statements.Reduction

/-!
# Global property (R) and the reduction theorem from property (R) at points

This file proves Theorem 11.2.4 from Statement P by lexicographic induction, Theorem 8.5.1 from Theorems 11.2.4 and 12.3.1, and the field `linkPatching` of `PatchedKernelsInDim` from Question 8.4.3, Statement P and Theorem 12.3.1.

## Main results

* `hasGlobalR_of_hasPropertyRAt`: Statement P gives Theorem 11.2.4.
* `reduction_of_globalR`: Theorems 11.2.4 and 12.3.1 give Theorem 8.5.1.
* `oneBlowup_of_propertyRAt`: Statement P and Theorem 12.3.1 give Theorem 8.5.1.
* `linkInputsGiveGlobalR_of_propertyRAt`: Question 8.4.3 and Theorem 11.2.4 give `LinkInputsGiveGlobalRFFiniteInDim`.
* `linkPatchingInDim_of_propertyRAt`: Question 8.4.3, Statement P and Theorem 12.3.1 give `LinkPatchingInDim`, given that regular loci over fields are open.
-/

universe u

namespace Singularity

/-- Theorem 11.2.4 from Statement P. The induction step `FramePatchingInDim` and lexicographic induction on `μ(A) = (n(A), m(A), j(A))` (Lemma 11.2.1), over the frames of effective dimension at most `n`, give global property (R) for all of them. -/
theorem hasGlobalR_of_hasPropertyRAt {p n : ℕ} [Fact p.Prime] (hP : FramePatchingInDim.{u} p n) :
    GlobalROfPropertyRAtFFiniteInDim.{u} p n := by
  intro k _ _ hk hR A hA
  exact lex_induction (F := {A : LinkFrame.{u} k // A.n ≤ n}) (fun B => B.1.mu)
    (P := fun B => B.1.HasGlobalR p)
    (fun B ih => hP k hk hR B.1 B.2 fun C hC hlt => ih ⟨C, hC⟩ hlt) ⟨A, hA⟩

/-- Theorem 8.5.1 from Theorems 11.2.4 and 12.3.1. Theorem 11.2.4 gives global property (R) for every frame of effective dimension at most `n`, in particular for the trivial ones, and Theorem 12.3.1 turns it into one blowup. -/
theorem reduction_of_globalR {p n : ℕ} [Fact p.Prime] (h11 : GlobalROfPropertyRAtFFiniteInDim.{u} p n)
    (h12 : StrongResolutionOfGlobalRFFiniteInDim.{u} p n) : ReductionFFiniteInDim.{u} p n :=
  fun k _ _ hk hR => h12 k hk fun A _ hA => h11 k hk hR A hA

/-- Theorem 8.5.1 from Statement P and Theorem 12.3.1. -/
theorem oneBlowup_of_propertyRAt {p n : ℕ} [Fact p.Prime] (hP : FramePatchingInDim.{u} p n)
    (h12 : StrongResolutionOfGlobalRFFiniteInDim.{u} p n) : ReductionFFiniteInDim.{u} p n :=
  reduction_of_globalR (hasGlobalR_of_hasPropertyRAt hP) h12

/-- Question 8.4.3 and Theorem 11.2.4 give global property (R) for the trivial frames from the inputs at the link. -/
theorem linkInputsGiveGlobalR_of_propertyRAt {p n : ℕ} [Fact p.Prime]
    (h8 : PropertyRAtOfLinkInputsFFiniteInDim.{u} p n) (h11 : GlobalROfPropertyRAtFFiniteInDim.{u} p n) :
    LinkInputsGiveGlobalRFFiniteInDim.{u} p n :=
  fun hL k _ _ hk A _ hA => h11 k hk (h8 hL k hk) A hA

/-- The field `linkPatching` of `PatchedKernelsInDim` from Question 8.4.3, Statement P and Theorem 12.3.1, given that regular loci over fields are open. -/
theorem linkPatchingInDim_of_propertyRAt {p n : ℕ} [Fact p.Prime]
    (hopen : RegularLocusOpenOverFields.{u}) (h8 : PropertyRAtOfLinkInputsFFiniteInDim.{u} p n)
    (hP : FramePatchingInDim.{u} p n) (h12 : StrongResolutionOfGlobalRFFiniteInDim.{u} p n) :
    LinkPatchingInDim.{u} p n :=
  linkPatchingInDim_of_globalR hopen
    (linkInputsGiveGlobalR_of_propertyRAt h8 (hasGlobalR_of_hasPropertyRAt hP)) h12

end Singularity
