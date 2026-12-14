/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnComplete
import Singularity.Flows.Proof.Wound.OrbitTransfer

/-!
# Series with coefficients in a subalgebra

Part G1c of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Fix a `k`-subalgebra `Rs` of `κ`. The series of `Ω = κ((t^ℝ))` whose coefficients
all lie in `Rs` form a `k`-subalgebra of `Ω`, and a `k`-algebra map `φ : Rs → κ` acts on them
coefficient by coefficient. This action is a `k`-algebra map that is 1-Lipschitz for `|·|` and
keeps `|z|` when `φ` keeps the leading coefficient of `z`.

## Main definitions

* `Singularity.Charts.Letter.seriesWithCoeffsIn`: the series with all coefficients in `Rs`.
* `Singularity.Charts.Letter.leadingCoeffOf`: the leading coefficient of such a series, in `Rs`.
* `Singularity.Charts.Letter.mapCoeffsOf`: the coefficientwise action of `φ : Rs →ₐ[k] κ`.

## Main statements

* `Singularity.Charts.Letter.absVal_mapCoeffsOf_sub_le`: the action is 1-Lipschitz.
* `Singularity.Charts.Letter.absVal_mapCoeffsOf_eq`: it keeps `|z|` when the leading coefficient
  of `z` is a unit of `Rs`.

Main's `Singularity.Charts.mapCoeff` and `absVal_mapCoeff` treat an injective map of fields; here
`Rs` need not be a field and `φ` need not be injective.

## The choices

The subalgebra is the range of main's `Singularity.Wound.hahnMap` along the inclusion of `Rs`, so
its ring axioms come for free, and the action is `hahnMap φ` after the inverse of that injective
map. The map `φ` need not be injective.
-/

open HahnSeries

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### The subalgebra -/

/-- The series over `Rs` with the coefficients of `z`. -/
private noncomputable def liftCoeffs {Rs : Subalgebra k κ} (z : HahnSeries ℝ κ)
    (h : ∀ γ, z.coeff γ ∈ Rs) : HahnSeries ℝ Rs where
  coeff γ := ⟨z.coeff γ, h γ⟩
  isPWO_support' := z.isPWO_support.mono fun _ hγ h0 => hγ (Subtype.ext h0)

/-- The series of `Ω` whose coefficients all lie in the subalgebra `Rs` of `κ`. -/
noncomputable def seriesWithCoeffsIn (Rs : Subalgebra k κ) : Subalgebra k (HahnSeries ℝ κ) :=
  { (Wound.hahnMap (Γ := ℝ) Rs.val.toRingHom).rangeS with
    algebraMap_mem' := fun c => RingHom.mem_rangeS.2 ⟨HahnSeries.C (algebraMap k Rs c), by
      rw [Wound.hahnMap_C, HahnSeries.algebraMap_apply]
      exact congrArg HahnSeries.C (Rs.val.commutes c)⟩ }

theorem mem_seriesWithCoeffsIn {Rs : Subalgebra k κ} {z : HahnSeries ℝ κ} :
    z ∈ seriesWithCoeffsIn Rs ↔ ∀ γ, z.coeff γ ∈ Rs := by
  change z ∈ (Wound.hahnMap (Γ := ℝ) Rs.val.toRingHom).rangeS ↔ _
  rw [RingHom.mem_rangeS]
  refine ⟨?_, fun h => ⟨liftCoeffs z h, HahnSeries.ext rfl⟩⟩
  rintro ⟨x, rfl⟩ γ
  exact (x.coeff γ).2

/-- A series in the subalgebra as a series over `Rs`. -/
private noncomputable def toRs {Rs : Subalgebra k κ} (z : seriesWithCoeffsIn Rs) :
    HahnSeries ℝ Rs :=
  liftCoeffs (z : Ω) (mem_seriesWithCoeffsIn.1 z.2)

private theorem hahnMap_toRs {Rs : Subalgebra k κ} (z : seriesWithCoeffsIn Rs) :
    Wound.hahnMap Rs.val.toRingHom (toRs z) = z :=
  HahnSeries.ext rfl

private theorem hahnMap_val_injective (Rs : Subalgebra k κ) :
    Function.Injective (Wound.hahnMap (Γ := ℝ) Rs.val.toRingHom) := fun _ _ h =>
  HahnSeries.ext (funext fun γ => Subtype.ext (congrArg (fun z => HahnSeries.coeff z γ) h))

private theorem toRs_mul {Rs : Subalgebra k κ} (z w : seriesWithCoeffsIn Rs) :
    toRs (z * w) = toRs z * toRs w :=
  hahnMap_val_injective Rs (by
    rw [map_mul, hahnMap_toRs, hahnMap_toRs, hahnMap_toRs, MulMemClass.coe_mul])

private theorem toRs_add {Rs : Subalgebra k κ} (z w : seriesWithCoeffsIn Rs) :
    toRs (z + w) = toRs z + toRs w :=
  hahnMap_val_injective Rs (by
    rw [map_add, hahnMap_toRs, hahnMap_toRs, hahnMap_toRs, AddMemClass.coe_add])

private theorem toRs_one {Rs : Subalgebra k κ} : toRs (1 : seriesWithCoeffsIn Rs) = 1 :=
  hahnMap_val_injective Rs (by rw [map_one, hahnMap_toRs, OneMemClass.coe_one])

private theorem toRs_zero {Rs : Subalgebra k κ} : toRs (0 : seriesWithCoeffsIn Rs) = 0 :=
  hahnMap_val_injective Rs (by rw [map_zero, hahnMap_toRs, ZeroMemClass.coe_zero])

private theorem toRs_algebraMap {Rs : Subalgebra k κ} (c : k) :
    toRs (algebraMap k (seriesWithCoeffsIn Rs) c) = HahnSeries.C (algebraMap k Rs c) :=
  hahnMap_val_injective Rs (by
    rw [hahnMap_toRs, Wound.hahnMap_C, Subalgebra.coe_algebraMap, HahnSeries.algebraMap_apply]
    exact congrArg HahnSeries.C (Rs.val.commutes c).symm)

/-! ### Orders under a coefficient map -/

private theorem order_le_order_hahnMap {R : Type*} [CommRing R] (f : R →+* κ)
    (x : HahnSeries ℝ R) (hx : Wound.hahnMap f x ≠ 0) : x.order ≤ (Wound.hahnMap f x).order :=
  order_le_of_coeff_ne_zero fun h0 =>
    hx (coeff_order_eq_zero.1 (by rw [Wound.coeff_hahnMap, h0, map_zero]))

private theorem order_hahnMap {R : Type*} [CommRing R] (f : R →+* κ) (x : HahnSeries ℝ R)
    (h : f x.leadingCoeff ≠ 0) : (Wound.hahnMap f x).order = x.order := by
  rw [leadingCoeff_eq] at h
  have h' : (Wound.hahnMap f x).coeff x.order ≠ 0 := h
  exact le_antisymm (order_le_of_coeff_ne_zero h')
    (order_le_order_hahnMap f x (ne_zero_of_coeff_ne_zero h'))

private theorem leadingCoeff_hahnMap {R : Type*} [CommRing R] (f : R →+* κ)
    (x : HahnSeries ℝ R) (h : f x.leadingCoeff ≠ 0) :
    (Wound.hahnMap f x).leadingCoeff = f x.leadingCoeff := by
  rw [leadingCoeff_eq, leadingCoeff_eq, order_hahnMap f x h]
  rfl

/-! ### Leading coefficients -/

/-- The leading coefficient of a series with coefficients in `Rs`, as an element of `Rs`
(`0` for the zero series). -/
noncomputable def leadingCoeffOf (Rs : Subalgebra k κ) (z : seriesWithCoeffsIn Rs) : Rs :=
  (toRs z).leadingCoeff

@[simp]
theorem coe_leadingCoeffOf {Rs : Subalgebra k κ} (z : seriesWithCoeffsIn Rs) :
    (leadingCoeffOf Rs z : κ) = (z : Ω).leadingCoeff := by
  by_cases h : (toRs z).leadingCoeff = 0
  · have hz : (z : Ω) = 0 := by
      rw [← hahnMap_toRs z, leadingCoeff_eq_zero.1 h, map_zero]
    rw [leadingCoeffOf, h, hz, leadingCoeff_zero, ZeroMemClass.coe_zero]
  · have h' : Rs.val.toRingHom (toRs z).leadingCoeff ≠ 0 := fun h0 =>
      h ((ZeroMemClass.coe_eq_zero).1 h0)
    rw [← hahnMap_toRs z, leadingCoeff_hahnMap _ _ h']
    rfl

private theorem order_toRs {Rs : Subalgebra k κ} (z : seriesWithCoeffsIn Rs) :
    (toRs z).order = (z : Ω).order := by
  by_cases h : (toRs z).leadingCoeff = 0
  · have hz : (z : Ω) = 0 := by
      rw [← hahnMap_toRs z, leadingCoeff_eq_zero.1 h, map_zero]
    rw [leadingCoeff_eq_zero.1 h, hz, order_zero, order_zero]
  · have h' : Rs.val.toRingHom (toRs z).leadingCoeff ≠ 0 := fun h0 =>
      h ((ZeroMemClass.coe_eq_zero).1 h0)
    rw [← order_hahnMap _ _ h', hahnMap_toRs]

/-- Leading coefficients multiply. -/
theorem leadingCoeffOf_mul {Rs : Subalgebra k κ} (z w : seriesWithCoeffsIn Rs) :
    leadingCoeffOf Rs (z * w) = leadingCoeffOf Rs z * leadingCoeffOf Rs w := by
  rw [leadingCoeffOf, toRs_mul, leadingCoeff_mul]
  rfl

/-! ### The coefficient map -/

/-- The action of a `k`-algebra map `φ : Rs → κ` on the coefficients of a series with
coefficients in `Rs`. The map `φ` need not be injective. -/
noncomputable def mapCoeffsOf (Rs : Subalgebra k κ) (φ : Rs →ₐ[k] κ) :
    seriesWithCoeffsIn Rs →ₐ[k] HahnSeries ℝ κ where
  toFun z := Wound.hahnMap φ.toRingHom (toRs z)
  map_one' := by rw [toRs_one, map_one]
  map_mul' z w := by rw [toRs_mul, map_mul]
  map_zero' := by rw [toRs_zero, map_zero]
  map_add' z w := by rw [toRs_add, map_add]
  commutes' c := by
    change Wound.hahnMap φ.toRingHom (toRs (algebraMap k _ c)) = _
    rw [toRs_algebraMap, Wound.hahnMap_C, HahnSeries.algebraMap_apply]
    exact congrArg HahnSeries.C (φ.commutes c)

@[simp]
theorem coeff_mapCoeffsOf {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ}
    (z : seriesWithCoeffsIn Rs) (γ : ℝ) :
    (mapCoeffsOf Rs φ z).coeff γ = φ ⟨(z : Ω).coeff γ, mem_seriesWithCoeffsIn.1 z.2 γ⟩ :=
  rfl

/-- The inclusion of `Rs` acts as the identity. -/
theorem mapCoeffsOf_val {Rs : Subalgebra k κ} (z : seriesWithCoeffsIn Rs) :
    mapCoeffsOf Rs Rs.val z = z :=
  HahnSeries.ext rfl

/-! ### The absolute value -/

/-- The coefficient map does not increase `|·|`. -/
theorem absVal_mapCoeffsOf_le {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ}
    (z : seriesWithCoeffsIn Rs) : absVal (mapCoeffsOf Rs φ z) ≤ absVal (z : Ω) := by
  refine absVal_le_iff.2 ?_
  by_cases h : mapCoeffsOf Rs φ z = 0
  · rw [h, orderTop_zero]
    exact le_top
  have hz : (z : Ω) ≠ 0 := fun hz => h (by rw [show z = 0 from Subtype.ext hz, map_zero])
  rw [← order_eq_orderTop_of_ne_zero h, ← order_eq_orderTop_of_ne_zero hz, WithTop.coe_le_coe,
    ← order_toRs]
  exact order_le_order_hahnMap φ.toRingHom (toRs z) h

/-- The coefficient map is 1-Lipschitz for `|·|`. -/
theorem absVal_mapCoeffsOf_sub_le {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ}
    (z w : seriesWithCoeffsIn Rs) :
    absVal (mapCoeffsOf Rs φ z - mapCoeffsOf Rs φ w) ≤ absVal ((z : Ω) - (w : Ω)) := by
  rw [← map_sub]
  exact absVal_mapCoeffsOf_le (z - w)

theorem order_mapCoeffsOf {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ} (z : seriesWithCoeffsIn Rs)
    (h : φ (leadingCoeffOf Rs z) ≠ 0) : (mapCoeffsOf Rs φ z).order = (z : Ω).order :=
  (order_hahnMap φ.toRingHom (toRs z) h).trans (order_toRs z)

theorem leadingCoeff_mapCoeffsOf {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ}
    (z : seriesWithCoeffsIn Rs) (h : φ (leadingCoeffOf Rs z) ≠ 0) :
    (mapCoeffsOf Rs φ z).leadingCoeff = φ (leadingCoeffOf Rs z) :=
  leadingCoeff_hahnMap φ.toRingHom (toRs z) h

/-- The coefficient map keeps `|z|` when `φ` keeps the leading coefficient of `z` nonzero. -/
theorem absVal_mapCoeffsOf_eq_of_ne_zero {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ}
    (z : seriesWithCoeffsIn Rs) (h : φ (leadingCoeffOf Rs z) ≠ 0) :
    absVal (mapCoeffsOf Rs φ z) = absVal (z : Ω) := by
  have hT : mapCoeffsOf Rs φ z ≠ 0 := by
    rw [← leadingCoeff_ne_zero, leadingCoeff_mapCoeffsOf z h]
    exact h
  have hz : (z : Ω) ≠ 0 := fun hz => hT (by rw [show z = 0 from Subtype.ext hz, map_zero])
  refine le_antisymm (absVal_mapCoeffsOf_le z) (absVal_le_iff.2 ?_)
  rw [← order_eq_orderTop_of_ne_zero hT, ← order_eq_orderTop_of_ne_zero hz,
    order_mapCoeffsOf z h]

/-- The coefficient map keeps `|z|` when the leading coefficient of `z` is a unit of `Rs`. -/
theorem absVal_mapCoeffsOf_eq {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ}
    (z : seriesWithCoeffsIn Rs) (hu : IsUnit (leadingCoeffOf Rs z)) :
    absVal (mapCoeffsOf Rs φ z) = absVal (z : Ω) :=
  absVal_mapCoeffsOf_eq_of_ne_zero z (hu.map φ).ne_zero

end Singularity.Charts.Letter
