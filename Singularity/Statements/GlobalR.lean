/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Frame

/-!
# Global property (R)

This file states global property (R) of a link frame (Definition 11.1.9). It is the conclusion of the triple induction of Chapter 11 and the input of the one blowup theorem of Chapter 12.

## Main definitions

* `LinkFrame.HasGlobalR p A`: the link frame `A` has global property (R).

## The choices

Control `I ▷_w J` is `ControlsAt p π I J w` of `Singularity.Statements.Control`, with `π` the boundary of the frame, so the characteristic `p` is a parameter. The stable ideals `J`, `a`, `b`, `I₀` and the ideal `I` of the conclusion are stable ideals on `X` (see `Singularity.Statements.Frame`). The neighbourhoods are taken in the link `L(A)` with its topology from `Singularity.Statements.Link`.
-/

open Topology

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {md : DomMode}

/-- The link frame `A` has global property (R) (Definition 11.1.9). Let `J`, `a`, `b`, `I₀` be stable ideals of `A` and `0 < x' < x`, and assume that every point `w` of the link with `|a|_w ≤ x |b|_w` has a neighbourhood on which `I₀` controls `J`, `a` and `b`. Then there is a stable ideal `I` that controls `J` at every point of the link, and an open set `N` containing every point `w` with `|a|_w ≤ x' |b|_w` such that `I ∼_w I₀` for every `w ∈ N`. -/
def HasGlobalR (p : ℕ) (A : LinkFrame k md) : Prop :=
  ∀ J a b I₀ : A.X.IdealSheafData, A.IsStable J → A.IsStable a → A.IsStable b → A.IsStable I₀ →
    ∀ x' x : ℝ, 0 < x' → x' < x →
      (∀ w : A.Link, w.idealNorm a ≤ x * w.idealNorm b → ∀ᶠ w' in 𝓝 w,
        ControlsAt p A.boundary I₀ J w'.toBethPoint ∧
          ControlsAt p A.boundary I₀ a w'.toBethPoint ∧
            ControlsAt p A.boundary I₀ b w'.toBethPoint) →
      ∃ I : A.X.IdealSheafData, A.IsStable I ∧
        (∀ w : A.Link, ControlsAt p A.boundary I J w.toBethPoint) ∧
          ∃ N : Set A.Link, IsOpen N ∧ {w | w.idealNorm a ≤ x' * w.idealNorm b} ⊆ N ∧
            ∀ w ∈ N, IsEquivalentAt p A.boundary I I₀ w.toBethPoint

end LinkFrame

end Singularity
