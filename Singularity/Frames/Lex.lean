/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.Prod.Lex.Basic

/-!
# Lexicographic induction

This file proves the induction principle of Chapter 11 (Lemma 11.2.1): a property of the members of a class holds for all of them if it holds for each member as soon as it holds for every member of lexicographically smaller invariant in `ℕ³`.

## Main results

* `lex_induction`: induction on an invariant with values in `ℕ³`, ordered lexicographically.

## The choices

The invariant takes values in `ℕ ×ₗ ℕ ×ₗ ℕ`, the type `ℕ × ℕ × ℕ` with the lexicographic order on both factors. The order is a well-order, so the induction is well-founded induction along the inverse image of the order.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

/-- Lexicographic induction (Lemma 11.2.1). Let `μ` map a class `F` to `ℕ³` with the lexicographic order. If a property `P` holds for each `A` as soon as it holds for every `B` with `μ B < μ A`, then it holds for every `A`. -/
theorem lex_induction {F : Type*} (μ : F → ℕ ×ₗ ℕ ×ₗ ℕ) {P : F → Prop}
    (h : ∀ A, (∀ B, μ B < μ A → P B) → P A) (A : F) : P A :=
  (InvImage.wf μ wellFounded_lt).induction A h

end Singularity
