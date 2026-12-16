/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.OneBlowup

/-!
# Resolution over F-finite and perfect fields

This file proves the two steps from the integral strong form over F-finite fields to resolution over perfect fields. Over one F-finite field `k`, a strong resolution of an integral variety is a resolution (`IsStrongResolution.isResolution`), and the reduction to integral varieties (`Reduction.resolution_of_integralResolution`) gives a resolution of each variety over `k`. A perfect field is F-finite (`isFFiniteField_of_perfectRing`), so resolution over F-finite fields gives resolution over perfect fields.

## Main results

* `IntegralStrongResolutionFFiniteInDim.resolutionFFiniteInDim`: `IntegralStrongResolutionFFiniteInDim p n` gives `ResolutionFFiniteInDim p n`.
* `ResolutionFFiniteInDim.perfect`: `ResolutionFFiniteInDim p n` gives `ResolutionPerfectInDim p n`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- `IntegralStrongResolutionFFiniteInDim p n` gives `ResolutionFFiniteInDim p n`. Over one F-finite field, a strong resolution of an integral variety is a resolution, and the reduction to integral varieties gives a resolution of each variety. -/
theorem IntegralStrongResolutionFFiniteInDim.resolutionFFiniteInDim {p n : ℕ} [Fact p.Prime]
    (h : IntegralStrongResolutionFFiniteInDim.{u} p n) : ResolutionFFiniteInDim.{u} p n :=
  fun k _ _ hk X f _ hX => Reduction.resolution_of_integralResolution (fun Y g _ _ hY => by
    obtain ⟨W, π, J, hπ⟩ := h k hk Y g hY
    have : IsNoetherian Y := Reduction.isNoetherian_of_isVariety g
    exact ⟨W, π, hπ.isResolution⟩) X f hX

/-- `ResolutionFFiniteInDim p n` gives `ResolutionPerfectInDim p n`, because a perfect field is F-finite. -/
theorem ResolutionFFiniteInDim.perfect {p n : ℕ} [Fact p.Prime]
    (h : ResolutionFFiniteInDim.{u} p n) : ResolutionPerfectInDim.{u} p n :=
  fun k _ _ _ X f _ hX => h k (isFFiniteField_of_perfectRing k p) X f hX

end Singularity
