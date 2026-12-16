/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFamily
import Singularity.Charts.Proof.BallPoint
import Singularity.Charts.Proof.PatchSpec

/-!
# The local ring of a Henselian family

Let `B` be a subalgebra of `Ω` with `|B| ≤ 1`, and let `R_B = {x / s : x, s ∈ B, |s| = 1}` be its
local ring. A point `ρ` of `B` that does not vanish on the elements of absolute value `1` extends
to `R_B` by `x / s ↦ ρ x / ρ s` (`Charts.localRingExtHom`). As a ring, `R_B` is the localization
of `B` at the elements of absolute value `1`.

A Henselian family `U` into the points of `B`, for the open unit ball of `B`, whose residue map
sends the elements of absolute value `1` to units, gives a Henselian family `π ↦ (U π extended to
R_B)` into the points of `R_B`, for the open unit ball of `R_B`: the value at `x / s` is
`U π x * (U π s)⁻¹`, a product of Henselian functions.

## Main results

* `Charts.HenselFun.isLocalization_localRing`: `R_B` is the localization of `B` at the elements of
  absolute value `1`.
* `Charts.HenselFun.localExt`: the extension of a point of `B` to `R_B`.
* `Charts.HenselFun.localRes`: the residue map of `R_B`.
* `Charts.HenselFun.IsHenselFamily.localExt`: the local ring of a Henselian family.

This is part of block B4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.HenselFun

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

local notation "𝒪" => Valuation.integer (absVal (κ := κ))

variable {B : Subalgebra k (HahnSeries ℝ κ)}

/-- `|R_B| ≤ 1` when `|B| ≤ 1`. -/
theorem localRing_toSubring_le_integer (hB : B.toSubring ≤ 𝒪) : (localRing B).toSubring ≤ 𝒪 :=
  fun _ hf => absVal_le_one_of_mem_localRing (fun _ hx => hB hx) hf

variable (B) in
/-- `R_B` as an algebra over `B`, by the inclusion. -/
noncomputable abbrev localRingAlgebra : Algebra B.toSubring (localRing B).toSubring :=
  (Subring.inclusion (toSubring_le_localRing B)).toAlgebra

/-- **`R_B` is a localization** of `B` at the elements of absolute value `1`. -/
theorem isLocalization_localRing :
    letI := localRingAlgebra B
    IsLocalization (unitSubmonoid B.toSubring) (localRing B).toSubring := by
  let := localRingAlgebra B
  rw [isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h =>
    ⟨1, by rw [show x = y from Subtype.ext (congrArg Subtype.val h :)]⟩⟩
  · have hy1 := (mem_unitSubmonoid _).1 y.2
    refine isUnit_iff_exists_inv.2 ⟨⟨((y : B.toSubring) : Ω)⁻¹,
      inv_mem_localRing (mem_localRing_of_mem (y : B.toSubring).2) hy1⟩, ?_⟩
    exact Subtype.ext (mul_inv_cancel₀ (ne_zero_of_absVal_one hy1))
  · obtain ⟨p, hp1, hz⟩ := exists_localRing_toSubring_rep z
    refine ⟨(p.1, ⟨p.2, hp1⟩), Subtype.ext ?_⟩
    show (z : Ω) * p.2 = p.1
    rw [hz, div_mul_cancel₀ _ (ne_zero_of_absVal_one hp1)]

open Classical in
/-- The extension `x / s ↦ ρ x / ρ s` of a point `ρ` of `B` to `R_B`, when `ρ s ≠ 0` for `|s| = 1`,
and the inclusion otherwise. -/
noncomputable def localExt (ρ : B.toSubring →+* Ω) : (localRing B).toSubring →+* Ω :=
  if h : ∀ s : B.toSubring, absVal (s : Ω) = 1 → ρ s ≠ 0 then localRingExtHom ρ h
  else (localRing B).toSubring.subtype

theorem localExt_apply {ρ : B.toSubring →+* Ω} (h : ∀ s : B.toSubring, absVal (s : Ω) = 1 → ρ s ≠ 0)
    (f : (localRing B).toSubring) {p : B.toSubring × B.toSubring} (hp : absVal (p.2 : Ω) = 1)
    (hf : (f : Ω) = p.1 / p.2) : localExt ρ f = ρ p.1 / ρ p.2 := by
  rw [localExt, dite_eq_left h]
  exact localRingExtHom_apply ρ h f hp hf

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- The residue map of `R_B` over `τ` on `B`, when `τ` sends the elements of absolute value `1` to
units. -/
noncomputable def localRes (τ : B.toSubring →+* A ⧸ I)
    (hu : ∀ s : B.toSubring, absVal (s : Ω) = 1 → IsUnit (τ s)) :
    (localRing B).toSubring →+* A ⧸ I :=
  letI := localRingAlgebra B
  haveI := isLocalization_localRing (B := B)
  IsLocalization.lift (M := unitSubmonoid B.toSubring) (S := (localRing B).toSubring) (g := τ)
    fun s => hu s s.2

theorem localRes_mul (τ : B.toSubring →+* A ⧸ I)
    (hu : ∀ s : B.toSubring, absVal (s : Ω) = 1 → IsUnit (τ s)) (f : (localRing B).toSubring)
    {p q : B.toSubring} (hf : (f : Ω) * q = p) : localRes τ hu f * τ q = τ p := by
  let := localRingAlgebra B
  have := isLocalization_localRing (B := B)
  have e : f * algebraMap B.toSubring (localRing B).toSubring q = algebraMap _ _ p :=
    Subtype.ext hf
  have h := congrArg (localRes τ hu) e
  rwa [map_mul, localRes, IsLocalization.lift_eq, IsLocalization.lift_eq] at h

/-- **The local ring of a Henselian family.** A Henselian family `U` into the points of `B`, for
the open unit ball of `B`, whose residue map `τ` sends the elements of absolute value `1` to
units, gives the Henselian family `π ↦ localExt (U π)` into the points of `R_B`, for the open unit
ball of `R_B`. -/
theorem IsHenselFamily.localExt (hB : B.toSubring ≤ 𝒪) {U : (A →+* Ω) → (B.toSubring →+* Ω)}
    {τ : B.toSubring →+* A ⧸ I} (h : IsHenselFamily I (ballIdeal hB) U τ)
    (hu : ∀ s : B.toSubring, absVal (s : Ω) = 1 → IsUnit (τ s)) :
    IsHenselFamily I (ballIdeal (localRing_toSubring_le_integer hB))
      (fun π => HenselFun.localExt (U π)) (localRes τ hu) := by
  have rep : ∀ f : (localRing B).toSubring, ∃ p : B.toSubring × B.toSubring,
      absVal (p.2 : Ω) = 1 ∧ (f : Ω) = p.1 / p.2 ∧ (f : Ω) * p.2 = p.1 := fun f => by
    obtain ⟨p, hp1, hfp⟩ := exists_localRing_toSubring_rep f
    exact ⟨p, hp1, hfp, by rw [hfp, div_mul_cancel₀ _ (ne_zero_of_absVal_one hp1)]⟩
  refine ⟨fun f c hc => ?_, fun f hf => ?_⟩
  · obtain ⟨p, hp1, hfp, hfq⟩ := rep f
    obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (I := I) (τ p.1)
    obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (I := I) (τ p.2)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (I := I) (↑(hu p.2 hp1).unit⁻¹ : A ⧸ I)
    have hva : v * a₂ - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hv, ha₂,
        IsUnit.val_inv_mul, sub_self]
    refine (((h.1 p.1 a₁ ha₁).mul ((h.1 p.2 a₂ ha₂).inv hva)).congr fun π hπ => ?_).of_sub_mem ?_
    · have hne : ∀ s : B.toSubring, absVal (s : Ω) = 1 → U π s ≠ 0 := fun s hs h0 => by
        have h1 := h.absVal_eq_one hπ (hu s hs)
        rw [h0, map_zero] at h1
        exact zero_ne_one h1
      rw [localExt_apply hne f hp1 hfp, div_eq_mul_inv]
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ha₁, hv, hc,
        ← localRes_mul τ hu f hfq, mul_assoc, IsUnit.mul_val_inv, mul_one, sub_self]
  · obtain ⟨p, hp1, -, hfq⟩ := rep f
    have hp : p.1 ∈ ballIdeal hB := by
      rw [mem_ballIdeal, ← hfq, map_mul, hp1, mul_one]
      exact hf
    have e := localRes_mul τ hu f hfq
    rw [h.2 _ hp] at e
    exact (IsUnit.mul_left_eq_zero (hu p.2 hp1)).1 e

end Singularity.Charts.HenselFun
