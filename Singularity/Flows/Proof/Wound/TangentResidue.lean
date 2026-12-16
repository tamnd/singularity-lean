/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GaussResidue
import Singularity.Flows.Proof.Level.HullDefs

/-!
# The residue of the Taylor map of the base field of a tangent setting

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), step E2 (ii)
of Route E. Let `T` be a tangent setting with Taylor map `taylor : KK → P[[X]]`. Its coefficients
are bounded by the absolute value, so its restriction to the base field `K' ⊆ KK` induces a ring
map `x̄ ↦ taylor(x)‾` from the residue field of `K'` to series over the residue field `κ` of `P`.
Its constant terms are the residue inclusion, and it sends the residue of a member `u_i` of the
`p`-basis to `ū_i` plus the reduction of the base series `base i`.

## Main definitions

* `Singularity.Hull.TangentSetting.residueTaylorK'`: the map `res(K') → κ[[X]]`.

## Main results

* `Singularity.Hull.TangentSetting.residueTaylorK'_res`: its value on a residue.
* `Singularity.Hull.TangentSetting.constantCoeff_residueTaylorK'`: its constant terms.
* `Singularity.Hull.TangentSetting.residueTaylorK'_res_u`: its value on the `p`-basis.
* `Singularity.Hull.TangentSetting.taylor_of_mem_P₀`: the Taylor map is constant on `P₀`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Hull

namespace TangentSetting

open LargeField

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p w η n n' j)

/-- **The residue of the Taylor map of `K'`.** The ring map `x̄ ↦ taylor(x)‾` from the residue
field of the base field `K'` to series over the residue field of `P`. -/
def residueTaylorK' :
    ResidueField (w.comap T.K'.subtype) →+* MvPowerSeries (Fin n ⊕ Fin n') (ResidueField w) :=
  gaussTaylor (T.taylor.comp (Subfield.inclusion T.K'_le)) fun _ _ =>
    T.valuation_coeff_taylor_le _ _

/-- The residue of the Taylor map of `K'` on the residue of `x` is the reduction of `taylor(x)`. -/
theorem residueTaylorK'_res {x : T.K'} (hx : w x ≤ 1) :
    T.residueTaylorK' (res (w.comap T.K'.subtype) x) =
      gaussReduce w (T.taylor (Subfield.inclusion T.K'_le x)) :=
  gaussTaylor_res _ _ hx

/-- The constant terms of the residue of the Taylor map of `K'` are the residue inclusion. -/
theorem constantCoeff_residueTaylorK' (e : ResidueField (w.comap T.K'.subtype)) :
    constantCoeff (T.residueTaylorK' e) =
      resMap T.K'.subtype (valuation_subtype_apply w T.K') e :=
  constantCoeff_gaussTaylor (T.taylor.comp (Subfield.inclusion T.K'_le)) _
    (fun _ => T.constantCoeff_taylor _) e

/-- **The residue of the Taylor map on the `p`-basis.** It sends `ū_i` to `ū_i` plus the reduction
of the base series `base i`. -/
theorem residueTaylorK'_res_u (i : Fin j) :
    T.residueTaylorK' (res (w.comap T.K'.subtype) (T.u i)) =
      C (res w (T.u i : P)) + gaussReduce w (T.base i) := by
  have hu : w (T.u i : P) ≤ 1 :=
    (T.isOrthonormalPBasis_u.2 i).le
  have hb : Polydisc.HasIntegralCoeffs w (T.base i) := fun m => by
    rw [T.base_eq, map_sub, coeff_C]
    split_ifs
    · refine (Valuation.map_sub _ _ _).trans (max_le ?_ hu)
      exact (T.valuation_coeff_taylor_le _ m).trans hu
    · rw [sub_zero]
      exact (T.valuation_coeff_taylor_le _ m).trans hu
  have hC : Polydisc.HasIntegralCoeffs w (C (T.u i : P) : MvPowerSeries (Fin n ⊕ Fin n') P) := fun m => by
    rw [coeff_C]
    split_ifs
    · exact hu
    · simp
  rw [T.residueTaylorK'_res hu, show T.taylor (Subfield.inclusion T.K'_le (T.u i)) =
    C (T.u i : P) + T.base i by rw [T.base_eq]; exact (add_sub_cancel _ _).symm,
    gaussReduce_add hC hb]
  congr 1
  ext m
  rw [coeff_gaussReduce, coeff_C, coeff_C]
  split_ifs
  · rfl
  · exact res_zero

/-- **The Taylor map is constant on `P₀`.** An element `x` of the perfect field `P₀` is a
`p^e`-th power `y^(p^e)` in `P₀` for every `e`, so `taylor(x) - x = (taylor(y) - y)^(p^e)` has
order at least `p^e` for every `e`, and vanishes. -/
theorem taylor_of_mem_P₀ [Fact p.Prime] (x : T.KK) (hx : (x : P) ∈ T.P₀) :
    T.taylor x = C (x : P) := by
  have hp := (Fact.out : p.Prime)
  have : CharP P p := (expChar_prime_iff P hp).1 inferInstance
  have : CharP (MvPowerSeries (Fin n ⊕ Fin n') P) p :=
    charP_of_injective_ringHom (C_injective (σ := Fin n ⊕ Fin n') (R := P)) p
  have hroot : ∀ e, ∀ a ∈ T.P₀, ∃ b ∈ T.P₀, b ^ p ^ e = a := by
    intro e
    induction e with
    | zero => exact fun a ha => ⟨a, ha, by rw [pow_zero, pow_one]⟩
    | succ e ih =>
      intro a ha
      obtain ⟨b, hb, rfl⟩ := ih a ha
      obtain ⟨c, hc, rfl⟩ := T.exists_pow_eq b hb
      exact ⟨c, hc, by rw [← pow_mul, pow_succ']⟩
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_orderIdeal fun e => ?_)
  obtain ⟨y, hy, hye⟩ := hroot e x hx
  have hyK : y ∈ T.KK := T.K'_le (T.P₀_le hy)
  have hyx : (⟨y, hyK⟩ : T.KK) ^ p ^ e = x := Subtype.ext (by simpa using hye)
  have h1 : T.taylor ⟨y, hyK⟩ - C y ∈ orderIdeal (Fin n ⊕ Fin n') P 1 := by
    rw [mem_orderIdeal_one, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]
  have h2 := pow_mem_orderIdeal h1 (p ^ e)
  rw [sub_pow_char_pow, ← map_pow, ← map_pow, hyx, mul_one, hye] at h2
  exact orderIdeal_anti (Nat.lt_pow_self hp.one_lt).le h2
