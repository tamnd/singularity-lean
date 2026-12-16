/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogRefinement

/-!
# A log refinement of a good ideal controls the same ideals

If `I'` is a log refinement of `I`, both admissible, then `I ▷_w J` implies `I' ▷_w J` (Proposition 9.3.3 of Volume 10 of the handbook, `controlsAt_of_isLogRefinement`). This file proves the converse at a point `w` where `I` is good: then `I' ▷_w J` implies `I ▷_w J`, so that `I` and `I'` control the same ideal sheaves at `w`. The Taylor values agree, `|Tc_{I'}(J)|_w = |Tc_I(J)|_w` (`norm_taylorCoeffIdeal_eq_of_isLogRefinement`), and the values `|J R|` at points over `w` are `|J|_w` on both sides.

## Main results

* `controlsAt_of_isLogRefinement_of_isGoodAt`: if `I` is good at `w` and `I'` is a log refinement of `I`, then `I' ▷_w J` implies `I ▷_w J`.
* `controlsAt_iff_of_isLogRefinement`: if `I` is good at `w`, then `I' ▷_w J` if and only if `I ▷_w J`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X : Scheme.{u}} {p : ℕ}

/-- The converse of Proposition 9.3.3 of Volume 10 of the handbook at a point where `I` is good: if `I'` is a log refinement of `I`, both admissible, `I` is good at `w` and `I' ▷_w J`, then `I ▷_w J`. Take the data of goodness of `I` at a point `w₀` over `w` on a normalized blowup along `I`. Then `|Tc_R(J R)|_{w₀} = |Tc_{R'}(J R')|_{w'} ≤ |J R'|_{w'} = |J|_w = |J R|_{w₀}` (`norm_taylorCoeffIdeal_eq_of_isLogRefinement`). The scheme `X` is integral with integrally closed local rings and of finite type over an F-finite field `k` of characteristic `p`, and `π` has nowhere dense support. -/
theorem controlsAt_of_isLogRefinement_of_isGoodAt [Fact p.Prime] [IsIntegral X] (k : Type u)
    [Field k] [CharP k p] (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k))
    [LocallyOfFiniteType h] [QuasiCompact h] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {π I I' J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X))
    (hI : IsAdmissible π I) (hI' : IsAdmissible π I') (hl : IsLogRefinement π I I')
    {w : LinkPoint X π} (hw : IsGoodAt p π I w.toBethPoint)
    (hc : ControlsAt p π I' J w.toBethPoint) : ControlsAt p π I J w.toBethPoint := by
  obtain ⟨Z, g, hg, w₀, hw₀, C, n, b, hb, τ, hτ, -⟩ := hw
  obtain ⟨Y, f, hf, w', hw', C', s, b', hb', τ', hτ', hle⟩ := hc
  refine ⟨Z, g, hg, w₀, hw₀, C, n, b, hb, τ, hτ, ?_⟩
  rw [← norm_taylorCoeffIdeal_eq_of_isLogRefinement k hk h hX hπ hI hI' hl hg hw₀ C hb hτ hf hw'
    C' hb' hτ' J, hw₀.norm_pullbackIdealAt, ← hw'.norm_pullbackIdealAt]
  exact hle

/-- Proposition 9.3.3 of Volume 10 of the handbook and its converse at a point where `I` is good: if `I'` is a log refinement of `I`, both admissible, and `I` is good at `w`, then `I' ▷_w J` if and only if `I ▷_w J`. -/
theorem controlsAt_iff_of_isLogRefinement [Fact p.Prime] [IsIntegral X] (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h]
    [QuasiCompact h] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {π I I' J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X))
    (hI : IsAdmissible π I) (hI' : IsAdmissible π I') (hl : IsLogRefinement π I I')
    {w : LinkPoint X π} (hw : IsGoodAt p π I w.toBethPoint) :
    ControlsAt p π I' J w.toBethPoint ↔ ControlsAt p π I J w.toBethPoint :=
  ⟨controlsAt_of_isLogRefinement_of_isGoodAt k hk h hX hπ hI hI' hl hw,
    controlsAt_of_isLogRefinement k hk h hX hI hI' hl⟩

end Singularity
