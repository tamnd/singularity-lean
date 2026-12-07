/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Noetherian
import Singularity.Statements.Embedded

/-!
# The components of an snc divisor

This file states the part of Lemma 8.1.2(1) of Volume 10 that Corollary 22.2.3 uses: the irreducible components of a divisor with simple normal crossings, with their reduced structure, are regular.

## Main definitions

* `SncComponentsRegular`: the irreducible components of an snc divisor on a locally Noetherian scheme are regular.

## What is not proved

The book proves the statement in the paragraph after Definition 8.1.1: at a point `x` of the divisor, with `𝓘_{D,x} = (z_1 ⋯ z_r)` for a regular system of parameters `z_1, …, z_d`, each `z_i` is a prime element, the minimal primes of `(z_1 ⋯ z_r)` are the ideals `(z_i)`, and the local ring of the component through `x` with local equation `z_i` is the regular local ring `𝒪_{W,x}/(z_i)`. The library does not yet identify the stalks of the reduced subscheme on an irreducible component of the support with these quotients, so the statement is a definition of a proposition, and the results that use it take it as a hypothesis.
-/

open AlgebraicGeometry

universe u

namespace Singularity

/-- Lemma 8.1.2(1) of Volume 10, the regularity of the components: let `W` be a locally Noetherian scheme and `D` a divisor with simple normal crossings on `W`. Then every irreducible component `Z` of the support of `D`, with its reduced structure (the closed subscheme of the vanishing ideal of `Z`), is a regular scheme.

An snc divisor in the sense of `IsSncDivisor` forces `W` to be regular, so the book's hypothesis that `W` is regular is implied. The book states the lemma for `W` of finite type over a field and proves the regularity of the components in the paragraph after Definition 8.1.1 for any regular Noetherian `W`, the generality of this statement. -/
def SncComponentsRegular : Prop :=
  ∀ (W : Scheme.{u}) [IsLocallyNoetherian W] (D : W.IdealSheafData), IsSncDivisor D →
    ∀ Z : TopologicalSpace.Closeds W,
      Maximal (fun Z : Set W => IsIrreducible Z ∧ Z ⊆ D.support) (Z : Set W) →
        IsRegularScheme (Scheme.IdealSheafData.vanishingIdeal Z).subscheme

end Singularity
