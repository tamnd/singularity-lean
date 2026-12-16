/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Ring.Action.End

/-!
# Lifting a group of field automorphisms to an algebraic closure

This file collects the generic Galois theory used by the θ step of item F33 of the plan for
Statement F (issue #1434).

Let `S` be a subgroup of the ring automorphisms of a field `L`, and let `Ω` be an algebraic
closure of `L`. The set `liftSubgroup S` of all automorphisms of `Ω` that restrict on `L` to
some element of `S` is a subgroup; no choice of extension is made. Every element of `S` has a
lift. If `S` fixes the coefficients of a nonzero polynomial `f`, then every lift permutes the
roots of `f` in `Ω`, so the stabilizer of a root has finite index. The main result,
`finite_image_of_finite_stabilizer_image`, says that finiteness of the orbit of
`algebraMap L Ω a` under that stabilizer gives finiteness of the `S`-orbit of `a`.

## Main results

* `Singularity.Wound.finite_orbit_of_finiteIndex`: a finite orbit of a finite-index subgroup
  is contained in a finite orbit of the whole group.
* `Singularity.Wound.liftSubgroup`: the subgroup of all lifts of elements of `S`.
* `Singularity.Wound.exists_mem_liftSubgroup`: every element of `S` has a lift.
* `Singularity.Wound.mem_rootSet_of_mem_liftSubgroup`: lifts permute the roots of `f`.
* `Singularity.Wound.finite_image_of_finite_stabilizer_image`: the main result.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Wound

open Polynomial

section Orbit

variable {G X : Type*} [Group G] [MulAction G X]

/-- If a subgroup of finite index has a finite orbit through `y`, then so does the whole
group: the `G`-orbit is the union, over a set of coset representatives, of the translates of
the `H`-orbit. -/
theorem finite_orbit_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] (y : X)
    (hy : (MulAction.orbit H y).Finite) : (MulAction.orbit G y).Finite := by
  refine ((Set.finite_univ (α := G ⧸ H)).prod hy).image
    (fun qz : (G ⧸ H) × X => qz.1.out • qz.2) |>.subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  refine ⟨((g : G ⧸ H), (h⁻¹ : H) • y), ⟨Set.mem_univ _, MulAction.mem_orbit y _⟩, ?_⟩
  show (QuotientGroup.mk g : G ⧸ H).out • ((h⁻¹ : H) • y) = g • y
  rw [hh, Subgroup.smul_def, smul_smul, Subgroup.coe_inv, mul_inv_cancel_right]

/-- A point with a finite orbit has a stabilizer of finite index. -/
theorem finiteIndex_stabilizer_of_finite (y : X) (hy : (MulAction.orbit G y).Finite) :
    (MulAction.stabilizer G y).FiniteIndex := by
  have : Finite (MulAction.orbit G y) := hy.to_subtype
  have : Finite (G ⧸ MulAction.stabilizer G y) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G y)
  exact Subgroup.finiteIndex_of_finite_quotient

end Orbit

section Lift

variable {L Ω : Type*} [Field L] [Field Ω] [Algebra L Ω]

/-- The automorphisms of `Ω` whose restriction to `L` is some element of `S`. -/
def liftSubgroup (S : Subgroup (RingAut L)) : Subgroup (RingAut Ω) where
  carrier := {τ | ∃ σ ∈ S, ∀ a, τ (algebraMap L Ω a) = algebraMap L Ω (σ a)}
  one_mem' := ⟨1, S.one_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro τ₁ τ₂ ⟨σ₁, h₁, e₁⟩ ⟨σ₂, h₂, e₂⟩
    refine ⟨σ₁ * σ₂, S.mul_mem h₁ h₂, fun a => ?_⟩
    rw [RingAut.mul_apply, RingAut.mul_apply, e₂, e₁]
  inv_mem' := by
    rintro τ ⟨σ, h, e⟩
    refine ⟨σ⁻¹, S.inv_mem h, fun a => τ.injective ?_⟩
    show τ (τ.symm (algebraMap L Ω a)) = τ (algebraMap L Ω (σ.symm a))
    rw [RingEquiv.apply_symm_apply, e, RingEquiv.apply_symm_apply]

theorem mem_liftSubgroup {S : Subgroup (RingAut L)} {τ : RingAut Ω} :
    τ ∈ liftSubgroup S ↔ ∃ σ ∈ S, ∀ a, τ (algebraMap L Ω a) = algebraMap L Ω (σ a) :=
  Iff.rfl

/-- Every element of `S` lifts to an automorphism of an algebraic closure of `L`. -/
theorem exists_mem_liftSubgroup [IsAlgClosure L Ω] {S : Subgroup (RingAut L)} {σ : RingAut L}
    (hσ : σ ∈ S) : ∃ τ ∈ liftSubgroup (Ω := Ω) S,
      ∀ a, τ (algebraMap L Ω a) = algebraMap L Ω (σ a) :=
  ⟨IsAlgClosure.equivOfEquiv Ω Ω σ, ⟨σ, hσ, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω σ⟩,
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω σ⟩

/-- If every element of `S` fixes the coefficients of `f`, then every lift of an element of `S`
sends roots of `f` in `Ω` to roots of `f`. -/
theorem mem_rootSet_of_mem_liftSubgroup {S : Subgroup (RingAut L)} {f : L[X]}
    (hf : ∀ σ ∈ S, f.map (σ : L →+* L) = f) {τ : RingAut Ω} (hτ : τ ∈ liftSubgroup S)
    {x : Ω} (hx : x ∈ f.rootSet Ω) : τ x ∈ f.rootSet Ω := by
  obtain ⟨σ, hσ, e⟩ := hτ
  rw [mem_rootSet] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have hc : (τ : Ω →+* Ω).comp (algebraMap L Ω) = (algebraMap L Ω).comp (σ : L →+* L) :=
    RingHom.ext e
  have h := congrArg (τ : Ω →+* Ω) hx.2
  rw [map_zero, aeval_def, hom_eval₂, hc, ← eval₂_map, hf σ hσ] at h
  rw [aeval_def]
  exact h

/-- If `S` fixes the coefficients of a nonzero polynomial `f` and `θ` is a root of `f` in `Ω`,
then the stabilizer of `θ` in `liftSubgroup S` has finite index. -/
theorem finiteIndex_stabilizer_root {S : Subgroup (RingAut L)} {f : L[X]}
    (hf : ∀ σ ∈ S, f.map (σ : L →+* L) = f) {θ : Ω} (hθ : θ ∈ f.rootSet Ω) :
    (MulAction.stabilizer (liftSubgroup (Ω := Ω) S) θ).FiniteIndex := by
  refine finiteIndex_stabilizer_of_finite θ ((f.rootSet_finite Ω).subset ?_)
  rintro _ ⟨τ, rfl⟩
  exact mem_rootSet_of_mem_liftSubgroup hf τ.2 hθ

/-- The main result. Let `S` fix the coefficients of a polynomial `f`, and let `θ` be a root of
`f` in an algebraic closure `Ω` of `L`. If the lifts of elements of `S` that fix `θ` move
`algebraMap L Ω a` to only finitely many points, then the `S`-orbit of `a` is finite. -/
theorem finite_image_of_finite_stabilizer_image [IsAlgClosure L Ω] {S : Subgroup (RingAut L)}
    {f : L[X]} (hf : ∀ σ ∈ S, f.map (σ : L →+* L) = f) {θ : Ω} (hθ : θ ∈ f.rootSet Ω) (a : L)
    (ha : ((fun τ : RingAut Ω => τ (algebraMap L Ω a)) ''
      {τ | τ ∈ liftSubgroup S ∧ τ θ = θ}).Finite) :
    ((fun σ : RingAut L => σ a) '' (S : Set (RingAut L))).Finite := by
  have := finiteIndex_stabilizer_root hf hθ
  have hstab : (MulAction.orbit (MulAction.stabilizer (liftSubgroup (Ω := Ω) S) θ)
      (algebraMap L Ω a)).Finite := by
    refine ha.subset ?_
    rintro _ ⟨τ, rfl⟩
    exact ⟨((τ : liftSubgroup (Ω := Ω) S) : RingAut Ω), ⟨(τ : liftSubgroup (Ω := Ω) S).2, τ.2⟩, rfl⟩
  have hfull := finite_orbit_of_finiteIndex _ _ hstab
  refine (hfull.preimage (FaithfulSMul.algebraMap_injective L Ω).injOn).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨τ, hτ, e⟩ := exists_mem_liftSubgroup (Ω := Ω) hσ
  exact ⟨⟨τ, hτ⟩, e a⟩

end Lift

end Singularity.Wound
