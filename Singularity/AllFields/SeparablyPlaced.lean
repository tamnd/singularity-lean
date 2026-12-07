/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.MacLane

/-!
# Separably placed subfields

Chapter 23 of Volume 10 of the handbook works with subfields `E` of a field `K` of characteristic `p` such that `K / E` is separable in the sense of Definition 3.2.2: `E` and `K^p` are linearly disjoint over `E^p`. The book then says that `E` is separably placed in `K`. The extension need not be algebraic or finitely generated.

## Main definitions

* `IsSeparablyPlaced p E`: the subfield `E` of `K` is separably placed in `K`, that is, `K / E` is separable in the sense of Definition 3.2.2 (`PreservesPIndep p E K`).

## Main results

* `isSeparablyPlaced_iff_isTranscendentalSeparable`: `E` is separably placed in `K` if and only if `K / E` is separable in the sense of Mathlib, by the criterion of Mac Lane.
* `isSeparablyPlaced_top`: `K` is separably placed in itself.
-/

open Singularity.Algebra.MacLaneCriterion

namespace Singularity

variable {K : Type*} [Field K] (p : ℕ)

/-- The subfield `E` is **separably placed** in `K`: `K / E` is separable in the sense of Definition 3.2.2, every finite subset of `E` that is linearly independent over `E^p` stays linearly independent over `K^p`. -/
def IsSeparablyPlaced (E : Subfield K) : Prop :=
  PreservesPIndep p E K

variable {p}

/-- A subfield is separably placed if and only if `K / E` is separable in the sense of Mathlib: each finitely generated subextension has a separating transcendence basis. This is the criterion of Mac Lane. -/
theorem isSeparablyPlaced_iff_isTranscendentalSeparable [Fact p.Prime] [CharP K p]
    (E : Subfield K) : IsSeparablyPlaced p E ↔ Algebra.IsTranscendentalSeparable E K :=
  preservesPIndep_iff_isTranscendentalSeparable

/-- The field `K` is separably placed in itself. -/
theorem isSeparablyPlaced_top : IsSeparablyPlaced p (⊤ : Subfield K) :=
  fun B hB y hy b hb => congrArg Subtype.val (hB (fun c => ⟨y c, trivial⟩)
    (Subtype.ext (by simpa [Subfield.algebraMap_ofSubfield] using hy)) b hb)

end Singularity
