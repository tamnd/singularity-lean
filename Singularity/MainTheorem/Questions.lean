/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.Inputs
import Singularity.Statements.Blowup

/-!
# Two questions on the reach of the main theorem

This file states two open questions of Section 25.2 of Volume 10, which ask how far the method of Theorem 22.1.1 goes. Both are open in the book, so they are statements and not theorems.

## Main definitions

* `QuestionEmbedded p n`: Question 25.2.6, embedded resolution by one blowup.
* `QuestionNonSeparated p n`: Question 25.2.11, strong resolution of non-separated schemes.

## The choices

Each question assumes the hypotheses of Theorem 22.1.1 for one F-finite field `k`. Here they are `MainInputsFFinite p n`, which holds them over every F-finite field of characteristic `p` at once and also holds two results that the book proves (see `Singularity/MainTheorem/Inputs.lean`). So the hypothesis is stronger than in the book, and a positive answer to a question of the book gives a positive answer to the question here.

The blowup `Bl_J M → M` of the book is a projective morphism. `IsBlowup` characterizes the blowup by its universal property and does not include properness, so both questions ask for a proper blowup, as `IsStrongResolution` does.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Question 25.2.6, embedded resolution by one blowup, open in the book. Assume the hypotheses of Theorem 22.1.1. Let `k` be an F-finite field of characteristic `p`, `M` a regular separated scheme of finite type over `k` with `dim M ≤ n`, and `X` a reduced closed subscheme of `M`. Is there an ideal sheaf `J` on `M` such that the blowup `π : M' ⟶ M` along `J` is an embedded resolution of `X ⊆ M` (Definition 1.2.3)?

The embedded resolution is `IsEmbeddedResolution X π U E` with `U` the complement of the singular locus of `X`, so that `π` is an isomorphism over `M ∖ Sing X` and the support of `E` is `π⁻¹(Sing X)`, as in Definition 1.2.3. The density of `π⁻¹(M ∖ Sing X)` and the regularity of the strict transform follow from the fields of `IsEmbeddedResolution`.

The hypotheses are stronger than in the book: `MainInputsFFinite p n` holds the hypotheses of Theorem 22.1.1 for every F-finite field of characteristic `p`, not only for `k`. -/
def QuestionEmbedded (p n : ℕ) [Fact p.Prime] : Prop :=
  MainInputsFFinite.{u} p n → ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
    ∀ (M : Scheme.{u}) (f : M ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]
      [IsSeparated f], IsRegularScheme M → topologicalKrullDim M ≤ n →
      ∀ X : M.IdealSheafData, IsReduced X.subscheme →
        ∃ (M' : Scheme.{u}) (π : M' ⟶ M) (J : M.IdealSheafData) (U : M.Opens)
          (E : M'.IdealSheafData), IsBlowup π J ∧ (U : Set M) = (singularLocusIn X)ᶜ ∧
            IsEmbeddedResolution X π U E

/-- Question 25.2.11, non-separated schemes, open in the book. Assume the hypotheses of Theorem 22.1.1. Let `k` be an F-finite field of characteristic `p` and `X` a reduced scheme of finite type over `k` with `dim X ≤ n`, not necessarily separated. Is there an ideal sheaf `J` on `X` with `V(J) = Sing X` such that the blowup `W` of `X` along `J` is regular and the preimage of `Sing X` in `W` is an snc divisor?

The snc divisor is an ideal sheaf `E` on `W` with support the preimage of `Sing X` and `IsSncDivisor E`, as in `IsStrongResolution`.

The hypotheses are stronger than in the book: `MainInputsFFinite p n` holds the hypotheses of Theorem 22.1.1 for every F-finite field of characteristic `p`, not only for `k`. -/
def QuestionNonSeparated (p n : ℕ) [Fact p.Prime] : Prop :=
  MainInputsFFinite.{u} p n → ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsReduced X] [LocallyOfFiniteType f]
      [QuasiCompact f], topologicalKrullDim X ≤ n →
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData),
        (J.support : Set X) = (regularLocus X)ᶜ ∧ IsBlowup π J ∧ IsRegularScheme W ∧
          IsProper π ∧ ∃ E : W.IdealSheafData,
            (E.support : Set W) = π.base ⁻¹' (regularLocus X)ᶜ ∧ IsSncDivisor E

end Singularity
