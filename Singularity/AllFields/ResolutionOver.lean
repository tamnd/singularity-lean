/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StrongResolution

/-!
# Resolution over one field

Definition 23.1.1 of Volume 10 of the handbook. For a field `K` and `n ≥ 0`, `Res_n(K)` says that every reduced separated scheme of finite type over `K` of dimension at most `n` has a strong resolution by one blowup. Chapter 23 passes from F-finite fields to other fields one field at a time, so it works with this assertion.

## Main definitions

* `ResolutionOver n K`: the assertion `Res_n(K)` (Definition 23.1.1).

## Main results

* `strongResolutionInDim_iff_forall_resolutionOver`: `StrongResolutionInDim p n` is `Res_n(K)` for every field `K` of characteristic `p`.

## The choices

A reduced separated scheme of finite type over `K` is a variety in the sense of `IsVariety`, and a strong resolution by one blowup is `IsStrongResolution`, as in `StrongResolutionInDim`. The coherent ideal `J` of the book is an ideal sheaf `X.IdealSheafData`; on a Noetherian scheme it is coherent.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- **Resolution over a field** (Definition 23.1.1). `Res_n(K)`: every reduced separated scheme `X` of finite type over `K` with `dim X ≤ n` has a strong resolution by one blowup. -/
def ResolutionOver (n : ℕ) (K : Type u) [Field K] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of K)) [IsVariety X f], topologicalKrullDim X ≤ n →
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolution π J

/-- `StrongResolutionInDim p n` says `Res_n(K)` for every field `K` of characteristic `p`. -/
theorem strongResolutionInDim_iff_forall_resolutionOver {p n : ℕ} :
    StrongResolutionInDim.{u} p n ↔ ∀ (K : Type u) [Field K] [CharP K p], ResolutionOver n K :=
  Iff.rfl

end Singularity
