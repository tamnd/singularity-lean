/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.NearOrthogonal
import Singularity.Flows.Proof.Action.TaylorArc
import Singularity.Flows.Proof.Level.HullDefs
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# Taylor curves of a tangent setting

This file is part of item F41 of the plan for the proof of Statement F (issue #1434), step P7-2a.
Let `T` be a tangent setting, with its field `KK`, its orthonormal `p`-basis `ε_b` of `KK` and its
Taylor map `taylor : KK → P[[X_b]]`, which has constant terms the identity and sends `ε_b` to
`ε_b + X_b`. For power series `γ_b ∈ P[[T]]` without constant terms, the Taylor curve
`ψ_γ = subst γ ∘ taylor : KK → P[[T]]` is a ring map with constant terms the identity, sending
`ε_b` to `ε_b + γ_b`. When the coefficients of the `γ_b` have absolute value at most `1`, the
coefficients of `ψ_γ(x)` have absolute value at most `|x|`.

Every ring map `Ψ : KK → P[[T]]` with constant terms the identity is the Taylor curve of
`γ_b = Ψ(ε_b) - ε_b`, since two such maps that agree on the `p`-basis `ε` are equal
(`Singularity.IsRingPBasis.ringHom_powerSeries_ext`). In particular rescaling `T ↦ π T` turns the
Taylor curve of `γ` into the Taylor curve of the rescaled `γ`.

## Main definitions

* `Singularity.Hull.TangentSetting.taylorCurve`: the Taylor curve `ψ_γ`.

## Main results

* `Singularity.Hull.TangentSetting.taylorCurve_ε`: `ψ_γ(ε_b) = ε_b + γ_b`.
* `Singularity.Hull.TangentSetting.valuation_coeff_taylorCurve_le`: `|coeff_m ψ_γ(x)| ≤ |x|`.
* `Singularity.Hull.TangentSetting.eq_taylorCurve`: every ring map `KK → P[[T]]` with constant
  terms the identity is a Taylor curve.
* `Singularity.Hull.TangentSetting.taylorCurve_rescale`: the rescaling of a Taylor curve.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Hull

namespace TangentSetting

open Polydisc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p w η n n' j)

/-- **The Taylor curve** `ψ_γ = subst γ ∘ taylor : KK → P[[T]]` of series `γ_b` without
constant terms. -/
noncomputable def taylorCurve (γ : Fin n ⊕ Fin n' → PowerSeries P)
    (hγ : ∀ b, PowerSeries.constantCoeff (γ b) = 0) : T.KK →+* PowerSeries P :=
  (substAlgHom (R := P) (hasSubst_of_constantCoeff_zero (a := γ) hγ)).toRingHom.comp T.taylor

variable {T} {γ : Fin n ⊕ Fin n' → PowerSeries P}
  {hγ : ∀ b, PowerSeries.constantCoeff (γ b) = 0}

theorem taylorCurve_apply (x : T.KK) : T.taylorCurve γ hγ x = subst γ (T.taylor x) := by
  rw [taylorCurve, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom]

theorem taylorCurve_congr {γ' : Fin n ⊕ Fin n' → PowerSeries P}
    {hγ' : ∀ b, PowerSeries.constantCoeff (γ' b) = 0} (h : γ = γ') :
    T.taylorCurve γ hγ = T.taylorCurve γ' hγ' := by
  subst h
  rfl

/-- The Taylor curve has constant terms the identity. -/
@[simp]
theorem constantCoeff_taylorCurve (x : T.KK) :
    PowerSeries.constantCoeff (T.taylorCurve γ hγ x) = x := by
  change MvPowerSeries.constantCoeff (T.taylorCurve γ hγ x) = x
  rw [taylorCurve_apply, constantCoeff_subst_of_constantCoeff_zero
    (hasSubst_of_constantCoeff_zero (a := γ) hγ) hγ, T.constantCoeff_taylor]

/-- `ψ_γ(ε_b) = ε_b + γ_b`. -/
theorem taylorCurve_ε (b : Fin n ⊕ Fin n') :
    T.taylorCurve γ hγ (T.ε b) = PowerSeries.C (T.ε b : P) + γ b := by
  have ha := hasSubst_of_constantCoeff_zero (a := γ) hγ
  rw [taylorCurve_apply, T.taylor_ε, subst_add ha, subst_C, subst_X ha]
  rfl

/-- **The coefficient bound.** When the coefficients of the `γ_b` have absolute value at most `1`,
the coefficients of `ψ_γ(x)` have absolute value at most `|x|`. -/
theorem valuation_coeff_taylorCurve_le (hγ1 : ∀ b m, w (PowerSeries.coeff m (γ b)) ≤ 1)
    (x : T.KK) (m : ℕ) : w (PowerSeries.coeff m (T.taylorCurve γ hγ x)) ≤ w (x : P) := by
  have h1 : ∀ b (u : Unit →₀ ℕ), w (MvPowerSeries.coeff u (γ b)) ≤ 1 := fun b u => by
    rw [Finsupp.unique_single u]
    exact hγ1 b (u ())
  rw [taylorCurve_apply]
  exact LineFlows.coeff_subst_le w hγ h1 (T.valuation_coeff_taylor_le x) (Finsupp.single () m)

/-- **Uniqueness.** Every ring map `Ψ : KK → P[[T]]` with constant terms the identity is the
Taylor curve of `γ_b = Ψ(ε_b) - ε_b`. -/
theorem eq_taylorCurve [Fact p.Prime] [CharP P p] (Ψ : T.KK →+* PowerSeries P)
    (hΨ : ∀ x, PowerSeries.constantCoeff (Ψ x) = x) :
    Ψ = T.taylorCurve (fun b => Ψ (T.ε b) - PowerSeries.C (T.ε b : P))
      (fun b => by rw [map_sub, hΨ, PowerSeries.constantCoeff_C, sub_self]) := by
  have : CharP T.KK p := Subfield.charP T.KK p
  exact (IsAbsolutePBasis.isRingPBasis T.isOrthonormalPBasis_ε.1.1).ringHom_powerSeries_ext
    (fun x => by rw [hΨ, constantCoeff_taylorCurve]) fun b => by
      rw [taylorCurve_ε, add_sub_cancel]

/-- **Rescaling.** `T ↦ π T` turns the Taylor curve of `γ` into the Taylor curve of the rescaled
`γ`. -/
theorem taylorCurve_rescale [Fact p.Prime] [CharP P p] (π : P) :
    (PowerSeries.rescale π).comp (T.taylorCurve γ hγ) =
      T.taylorCurve (fun b => PowerSeries.rescale π (γ b)) (fun b => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
          one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ]) := by
  have hC : ∀ c : P, PowerSeries.rescale π (PowerSeries.C c) = PowerSeries.C c := fun c =>
    PowerSeries.ext fun m => by
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with hm
      · rw [hm, pow_zero, one_mul]
      · rw [mul_zero]
  refine (eq_taylorCurve _ fun x => ?_).trans (taylorCurve_congr (funext fun b => ?_))
  · rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_taylorCurve]
  · rw [RingHom.comp_apply, taylorCurve_ε, map_add, hC, add_sub_cancel_left]

end TangentSetting

end Hull

end Singularity
