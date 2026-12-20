/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FibreSplit
import Singularity.Flows.Proof.Wound.LeafDisc

/-!
# Integral displacement from the model field

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
This file proves `Singularity.Model.IntegralDisplacement`, input (I) of
`Singularity.Model.existsFibreSystem_of_leaf`, from its form on the model field,
`Singularity.Model.IntegralDisplacementOnModel`.

## Main results

* `Singularity.Model.IsContractiveFibre.restrict`: a contractive fibre of `K` over `B` restricts
  to a contractive fibre of an intermediate field `M` over the pullback of `B` to `M`.
* `Singularity.Model.integralDisplacement_of_onModel`: integral displacement on the model field
  gives integral displacement.

## Proof

A contractive fibre `Ψ'` of `K` over the base field at level `j`, in a big isometric extension
`E`, restricts to the model field `M` of the level data as a contractive fibre over the pullback
of the base field. The last base member `t_j` lies in `M`, so the displacement of `t_j` under
`Ψ'` is its displacement under the restriction, which the statement on the model field bounds by
the speed `|λ|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

/-- **Restriction of a contractive fibre.** If `Ψ` is a contractive fibre of `K` over `B` with
constant terms `ι`, then its restriction to an intermediate field `M` is a contractive fibre of
`M` over the pullback of `B` to `M`, with constant terms the restriction of `ι`. -/
theorem IsContractiveFibre.restrict {k K Q : Type u} [Field k] [Field K] [Algebra k K] [Field Q]
    [Algebra k Q] {w' : Valuation Q ℝ≥0} {σ : Type*} {B : IntermediateField k K}
    {ι : K →ₐ[k] Q} {Ψ : K →ₐ[k] MvPowerSeries σ Q} (hΨ : IsContractiveFibre w' B ι Ψ)
    (M : IntermediateField k K) :
    IsContractiveFibre w' (B.comap M.val) (ι.comp M.val) (Ψ.comp M.val) where
  constantCoeff_eq h := hΨ.constantCoeff_eq h
  valuation_coeff_le h u := hΨ.valuation_coeff_le h u
  eq_C h hh := hΨ.eq_C h hh

variable {k : Type u} [Field k] {p : ℕ}

/-- **(I) from the model field.** Integral displacement on the model field gives integral
displacement: a contractive fibre of `K` restricts to one of the model field, and the last base
member lies in the model field. -/
theorem integralDisplacement_of_onModel (h : IntegralDisplacementOnModel k p) :
    IntegralDisplacement k p := by
  intro _ K _ _ _ v n t s j hj hS hsj P _ _ _ w η hη Y hY L E m' Ψ' hΨ' u
  exact h K v t s j hj hS hsj P w η hη Y hY L E.Q E.val E.i E.val_i m' (Ψ'.comp Y.S.M.val)
    (hΨ'.restrict Y.S.M) u

end Model

end Singularity
