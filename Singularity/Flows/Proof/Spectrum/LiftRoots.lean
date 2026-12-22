/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Roots under a lift of a field map

This file is part of item F41 of the plan for the proof of Statement F (issue #1434), the residue
step of the branch-point argument for `ResiduePointsCountable`. Let `F` be a subfield of a field
`P`, let `ρ : F → P` be a ring map, let `L` be an extension of `ρ(F)` inside `P`, and let
`τ : L → P` be a ring map that undoes `ρ` on `ρ(F)`. Then every `l` in `L` is a root of the image
under `ρ` of the minimal polynomial of `τ(l)` over `F`, and when `L` is algebraic over `ρ(F)`,
`τ(l)` is integral over `F`.

Indeed `τ` carries the minimal polynomial of `l` over `ρ(F)` to a monic polynomial over `F` that
vanishes at `τ(l)`. Conversely the minimal polynomial `μ` of `τ(l)`, read over `ρ(F)` through
`ρ`, is sent by `τ` to `μ` itself, so its value at `l` is sent to `μ(τ(l)) = 0`, and `τ` is
injective.

## Main results

* `Singularity.Spectrum.isIntegral_of_lift`: the values of the lift are integral over `F`.
* `Singularity.Spectrum.isRoot_map_minpoly_of_lift`: `l` is a root of `ρ(μ)` for the minimal
  polynomial `μ` of `τ(l)` over `F`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity.Spectrum

variable {P : Type*} [Field P] {F : Subfield P} (ρ : F →+* P)
  {L : IntermediateField ρ.fieldRange P} (τ : L →+* P)

/-- On `ρ(F)` the lift `τ` is the inverse of `ρ`. -/
private theorem lift_algebraMap
    (hτ : ∀ x : F, τ (algebraMap ρ.fieldRange L ⟨ρ x, ρ.mem_fieldRange_self x⟩) = x)
    (e : ρ.fieldRange) :
    τ (algebraMap ρ.fieldRange L e) = (ρ.rangeRestrictFieldEquiv.symm e : P) := by
  obtain ⟨x, rfl⟩ := ρ.rangeRestrictFieldEquiv.surjective e
  rw [RingEquiv.symm_apply_apply]
  exact hτ x

/-- **The lift takes integral values.** A ring map `τ : L → P` on an algebraic extension `L` of
`ρ(F)` that undoes `ρ` on `ρ(F)` takes values integral over `F`. -/
theorem isIntegral_of_lift [Algebra.IsAlgebraic ρ.fieldRange L]
    (hτ : ∀ x : F, τ (algebraMap ρ.fieldRange L ⟨ρ x, ρ.mem_fieldRange_self x⟩) = x) (l : L) :
    IsIntegral F (τ l) := by
  have hl : IsIntegral ρ.fieldRange l := (Algebra.IsAlgebraic.isAlgebraic l).isIntegral
  have h : (algebraMap F P).comp (ρ.rangeRestrictFieldEquiv.symm : ρ.fieldRange →+* F) =
      τ.comp (algebraMap ρ.fieldRange L) :=
    RingHom.ext fun e => (lift_algebraMap ρ τ hτ e).symm
  refine ⟨(minpoly ρ.fieldRange l).map (ρ.rangeRestrictFieldEquiv.symm : ρ.fieldRange →+* F),
    (minpoly.monic hl).map _, ?_⟩
  rw [eval₂_map, h, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]

/-- **Roots under the lift.** For any ring map `τ : L → P` that undoes `ρ` on `ρ(F)`, `l` is a
root of `ρ(μ)` for the minimal polynomial `μ` of `τ(l)` over `F`. -/
theorem isRoot_map_minpoly_of_lift
    (hτ : ∀ x : F, τ (algebraMap ρ.fieldRange L ⟨ρ x, ρ.mem_fieldRange_self x⟩) = x) (l : L) :
    ((minpoly F (τ l)).map ρ).IsRoot (l : P) := by
  set g : F →+* L := (algebraMap ρ.fieldRange L).comp
    (ρ.rangeRestrictFieldEquiv : F →+* ρ.fieldRange)
  have hg : τ.comp g = algebraMap F P := RingHom.ext fun x => by
    simp only [g, RingHom.comp_apply, RingHom.coe_coe, lift_algebraMap ρ τ hτ,
      RingEquiv.symm_apply_apply]
    rfl
  have h0 : (minpoly F (τ l)).eval₂ g l = 0 := by
    apply τ.injective
    rw [hom_eval₂, hg, ← aeval_def, minpoly.aeval, map_zero]
  have h1 := congrArg L.val.toRingHom h0
  have hρ : L.val.toRingHom.comp g = ρ := RingHom.ext fun _ => rfl
  rw [hom_eval₂, map_zero, hρ] at h1
  exact (eval_map ρ _).trans h1
