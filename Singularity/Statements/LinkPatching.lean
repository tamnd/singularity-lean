/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.LinkInputs
import Singularity.Statements.OneBlowup

/-!
# The patching at the link

This file names the field `linkPatching` of `PatchedKernelsInDim` and the step of Part III that feeds Theorem 12.3.1: the inputs at the link give global property (R) for the trivial frames.

## Main definitions

* `LinkPatchingInDim p n`: the inputs at the link give strong resolution of integral varieties of dimension at most `n` over F-finite fields of characteristic `p`. This is the type of the field `PatchedKernelsInDim.linkPatching`.
* `LinkInputsGiveGlobalRFFiniteInDim p n`: the inputs at the link give global property (R) for every trivial link frame of dimension at most `n` over every F-finite field of characteristic `p`.
* `RegularLocusOpenOverFields`: the regular locus of a scheme locally of finite type over a field is open.

## The choices

Chapters 8 to 12 of Volume 10 chain as follows. Question 8.4.3, which the book treats as open, asks whether Statements M, F and C give property (R) at every valuative point of every link frame of dimension at most `n`. Theorem 11.2.4, under the frame patching statement, turns this into global property (R) for every link frame of dimension at most `n`, in particular for the trivial ones. Theorem 12.3.1 (`StrongResolutionOfGlobalRFFiniteInDim`) turns global property (R) for the trivial frames into one blowup that resolves a variety. `LinkInputsGiveGlobalRFFiniteInDim` is the composite of the first two steps. It is stated over F-finite fields, the fields of `LinkInputsFFinite` and of Theorem 12.3.1.

The passage from Theorem 12.3.1 to a strong resolution uses that the singular locus of a variety is closed. This is `Singularity.regularLocus_isOpen_of_field` in `Singularity/Scheme/RegularLocus.lean`, whose proof lies outside the main line. The main line takes it as the hypothesis `RegularLocusOpenOverFields`, and `Singularity.regularLocusOpenOverFields` in `Singularity/Scheme/LinkPatching.lean` discharges it, as `Singularity.ReductionToIntegral` is discharged for the reduction to integral varieties.
-/

open AlgebraicGeometry

universe u

namespace Singularity

/-- The patching at the link (the field `linkPatching` of `PatchedKernelsInDim`): Statements M, F and C over F-finite fields of characteristic `p`, in dimension at most `n`, give strong resolution of integral varieties of dimension at most `n` over F-finite fields of characteristic `p`. -/
def LinkPatchingInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  LinkInputsFFinite.{u} p n → IntegralStrongResolutionFFiniteInDim.{u} p n

/-- The inputs at the link give global property (R) for the trivial frames (Question 8.4.3 followed by Theorem 11.2.4). If Statements M, F and C hold over F-finite fields of characteristic `p` in dimension at most `n`, then over every F-finite field `k` of characteristic `p` every trivial link frame of dimension at most `n` has global property (R). -/
def LinkInputsGiveGlobalRFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  LinkInputsFFinite.{u} p n →
    ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → GlobalRTrivialInDim p n k

/-- The regular locus of a scheme locally of finite type over a field is open. The proof is `Singularity.regularLocus_isOpen_of_field`, and `Singularity.regularLocusOpenOverFields` discharges this statement. -/
def RegularLocusOpenOverFields : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f],
    IsOpen (regularLocus X)

end Singularity
