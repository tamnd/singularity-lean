/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Singularity.Frames.Hartogs.Defs

/-!
# The generic translate of a local subring

This file holds the definitions of step (G19b) of item PC.7f of the plan for Statement P (issue #1432). Let `z` be a local subring of a field `K` and `φ : K → K[[σ]]` a flow that preserves `z`.

* `Singularity.Hartogs.restrictFlow τ hτ` (built from `Singularity.Hartogs.restrictSeries`): a flow that preserves a subring `A`, read as a ring map `A → A[[σ]]`.
* `Singularity.Hartogs.translateIdeal φ z hφ`: the prime `P` of `z` of the `f` whose image `φ(f)` has every coefficient in the maximal ideal `m_z`, the kernel of `z → κ(z)[[σ]]`.
* `Singularity.Hartogs.genericTranslate φ z hφ`: the localization `ξ = z_P`, a local subring of `K`.

An element of `K` lies in `ξ` exactly when it is `a / b` with `a, b ∈ z` and `b ∉ P` (`Singularity.Hartogs.mem_genericTranslate`), and the elements of `P` lie in the maximal ideal of `ξ` (`Singularity.Hartogs.mem_maxSet_genericTranslate`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : Type*}

/-- An element of `z` lies in the maximal ideal of `z` exactly when it lies in `maxSet z`. -/
theorem coe_mem_maxSet_iff {z : LocalSubring K} (a : z.toSubring) :
    (a : K) ∈ maxSet z ↔ a ∈ IsLocalRing.maximalIdeal z.toSubring :=
  Subtype.val_injective.mem_set_image

/-- Series over a subring `A` embed into series over `K`. -/
theorem map_subtype_injective (A : Subring K) :
    Function.Injective (MvPowerSeries.map (σ := σ) A.subtype) := fun F G h => by
  ext d
  have hd := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at hd
  exact hd

/-- The coefficients of `τ f`, for `f ∈ A`, read as a series over `A`. -/
def restrictSeries (τ : K →ₐ[k] MvPowerSeries σ K) {A : Subring K} (hτ : PreservesSubring τ A)
    (f : A) : MvPowerSeries σ A :=
  fun d => ⟨coeff d (τ f), hτ f f.2 d⟩

theorem map_restrictSeries (τ : K →ₐ[k] MvPowerSeries σ K) {A : Subring K}
    (hτ : PreservesSubring τ A) (f : A) :
    MvPowerSeries.map A.subtype (restrictSeries τ hτ f) = τ f := by
  ext d
  rfl

/-- A flow that preserves `A`, read as a ring map `A → A[[σ]]`. -/
def restrictFlow (τ : K →ₐ[k] MvPowerSeries σ K) {A : Subring K} (hτ : PreservesSubring τ A) :
    A →+* MvPowerSeries σ A where
  toFun := restrictSeries τ hτ
  map_one' := map_subtype_injective A (by
    rw [map_restrictSeries, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := map_subtype_injective A (by
    rw [map_restrictSeries, map_mul, map_restrictSeries, map_restrictSeries, MulMemClass.coe_mul,
      map_mul])
  map_zero' := map_subtype_injective A (by
    rw [map_restrictSeries, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := map_subtype_injective A (by
    rw [map_restrictSeries, map_add, map_restrictSeries, map_restrictSeries, AddMemClass.coe_add,
      map_add])

theorem map_restrictFlow (τ : K →ₐ[k] MvPowerSeries σ K) {A : Subring K} (hτ : PreservesSubring τ A)
    (f : A) : MvPowerSeries.map A.subtype (restrictFlow τ hτ f) = τ f :=
  map_restrictSeries τ hτ f

/-- The translate prime of `z`: the kernel of `z → κ(z)[[σ]]`, `f ↦ φ(f) mod m_z`. -/
def translateIdeal (φ : K →ₐ[k] MvPowerSeries σ K) (z : LocalSubring K)
    (hφ : PreservesSubring φ z.toSubring) : Ideal z.toSubring :=
  RingHom.ker ((MvPowerSeries.map (IsLocalRing.residue z.toSubring)).comp (restrictFlow φ hφ))

variable {φ : K →ₐ[k] MvPowerSeries σ K} {z : LocalSubring K} {hφ : PreservesSubring φ z.toSubring}

instance translateIdeal.isPrime : (translateIdeal φ z hφ).IsPrime :=
  have : IsDomain (MvPowerSeries σ (IsLocalRing.ResidueField z.toSubring)) :=
    NoZeroDivisors.to_isDomain _
  RingHom.ker_isPrime _

theorem mem_translateIdeal (f : z.toSubring) :
    f ∈ translateIdeal φ z hφ ↔ ∀ d, coeff d (φ f) ∈ maxSet z := by
  rw [translateIdeal, RingHom.mem_ker, RingHom.comp_apply, MvPowerSeries.ext_iff]
  refine forall_congr' fun d => ?_
  rw [coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff, ← coe_mem_maxSet_iff]
  rfl

variable (φ z hφ) in
/-- The generic `φ`-translate `ξ = z_P` of `z`, the localization at the translate prime. -/
def genericTranslate : LocalSubring K :=
  LocalSubring.ofPrime z.toSubring (translateIdeal φ z hφ)

theorem le_genericTranslate : z.toSubring ≤ (genericTranslate φ z hφ).toSubring :=
  LocalSubring.le_ofPrime _ _

theorem mem_genericTranslate {f : K} : f ∈ (genericTranslate φ z hφ).toSubring ↔
    ∃ a b : z.toSubring, b ∉ translateIdeal φ z hφ ∧ (a : K) = b * f := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (translateIdeal φ z hφ).primeCompl x
    dsimp only
    exact ⟨a, s, s.2, (IsLocalization.lift_mk'_spec (g := z.toSubring.subtype) _ a _ s).1 rfl⟩
  · rintro ⟨a, b, hb, h⟩
    exact ⟨IsLocalization.mk' (Localization.AtPrime (translateIdeal φ z hφ)) a ⟨b, hb⟩,
      (IsLocalization.lift_mk'_spec _ _ _ _).2 h⟩

/-- An element of `z` outside the translate prime is invertible in `ξ`. -/
theorem inv_mem_genericTranslate {b : z.toSubring} (hb : b ∉ translateIdeal φ z hφ) :
    (b : K)⁻¹ ∈ (genericTranslate φ z hφ).toSubring := by
  have hb0 : (b : K) ≠ 0 := fun h => hb (by
    rw [show b = 0 from Subtype.ext h]
    exact Ideal.zero_mem _)
  exact mem_genericTranslate.2 ⟨1, b, hb, by rw [mul_inv_cancel₀ hb0]; rfl⟩

/-- The translate prime lies in the maximal ideal of `ξ`. -/
theorem mem_maxSet_genericTranslate {a : z.toSubring} (ha : a ∈ translateIdeal φ z hφ) :
    (a : K) ∈ maxSet (genericTranslate φ z hφ) := by
  refine (coe_mem_maxSet_iff (⟨a, le_genericTranslate a.2⟩ : (genericTranslate φ z hφ).toSubring)).2
    ((IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hv' : (a : K) * v = 1 := congrArg Subtype.val hv
  obtain ⟨c, d, hd, hcd⟩ := mem_genericTranslate.1 v.2
  refine hd ?_
  have : d = c * a := Subtype.ext (by
    rw [Subring.coe_mul, hcd, mul_assoc, mul_comm (v : K), hv', mul_one])
  rw [this]
  exact Ideal.mul_mem_left _ _ ha

end Singularity.Hartogs
