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
keeps `|z|` when `φ` keeps the leading coefficient of `z`. It commutes with inverses of series whose
leading coefficient is a unit of `Rs`, with polynomial evaluation and with evaluation on a
localization away from one element.

## Main definitions

* `Singularity.Charts.Letter.seriesWithCoeffsIn`: the series with all coefficients in `Rs`.
* `Singularity.Charts.Letter.leadingCoeffOf`: the leading coefficient of such a series, in `Rs`.
* `Singularity.Charts.Letter.mapCoeffsOf`: the coefficientwise action of `φ : Rs →ₐ[k] κ`.

## Main statements

* `Singularity.Charts.Letter.absVal_mapCoeffsOf_sub_le`: the action is 1-Lipschitz.
* `Singularity.Charts.Letter.absVal_mapCoeffsOf_eq`: it keeps `|z|` when the leading coefficient
  of `z` is a unit of `Rs`.
* `Singularity.Charts.Letter.mem_of_forall_exists_absVal_sub_lt`: the subalgebra is closed.
* `Singularity.Charts.Letter.seriesWithCoeffsIn.inv_mem` and `mapCoeffsOf_inv`: inverses of series
  with a unit leading coefficient.
* `Singularity.Charts.Letter.mapCoeffsOf_eval₂` and `mapCoeffsOf_away`: the action commutes with
  evaluation at a tuple of series and with evaluation on `Localization.Away u`.

Main's `Singularity.Charts.mapCoeff` and `absVal_mapCoeff` treat an injective map of fields; here
`Rs` need not be a field and `φ` need not be injective.

## The choices

The subalgebra is the range of main's `Singularity.Wound.hahnMap` along the inclusion of `Rs`, so
its ring axioms come for free, and the action is `hahnMap φ` after the inverse of that injective
map. The map `φ` need not be injective.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

/-- The subalgebra is closed: a series approximated at every precision by series of the
subalgebra lies in it. -/
theorem mem_of_forall_exists_absVal_sub_lt {Rs : Subalgebra k κ} {z : HahnSeries ℝ κ}
    (h : ∀ δ : ℝ, ∃ w ∈ seriesWithCoeffsIn Rs,
      absVal (z - w) < absVal (HahnSeries.single δ (1 : κ))) :
    z ∈ seriesWithCoeffsIn Rs := by
  refine mem_seriesWithCoeffsIn.2 fun γ => ?_
  obtain ⟨w, hw, hzw⟩ := h γ
  rw [coeff_eq_of_absVal_sub_lt hzw le_rfl]
  exact mem_seriesWithCoeffsIn.1 hw γ

/-! ### Constants and monomials -/

theorem seriesWithCoeffsIn.single_mem {Rs : Subalgebra k κ} (γ : ℝ) {a : κ} (ha : a ∈ Rs) :
    HahnSeries.single γ a ∈ seriesWithCoeffsIn Rs := by
  refine mem_seriesWithCoeffsIn.2 fun β => ?_
  by_cases hβ : β = γ
  · rw [hβ, coeff_single_same]
    exact ha
  · rw [coeff_single_of_ne hβ]
    exact Rs.zero_mem

theorem seriesWithCoeffsIn.C_mem {Rs : Subalgebra k κ} {a : κ} (ha : a ∈ Rs) :
    HahnSeries.C (Γ := ℝ) a ∈ seriesWithCoeffsIn Rs := by
  rw [C_apply]
  exact seriesWithCoeffsIn.single_mem 0 ha

@[simp]
theorem mapCoeffsOf_single {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ} (γ : ℝ) {a : κ}
    (ha : a ∈ Rs) :
    mapCoeffsOf Rs φ ⟨HahnSeries.single γ a, seriesWithCoeffsIn.single_mem γ ha⟩ =
      HahnSeries.single γ (φ ⟨a, ha⟩) := by
  ext β
  rw [coeff_mapCoeffsOf]
  by_cases hβ : β = γ
  · subst hβ
    have e : (⟨(HahnSeries.single β a).coeff β,
        mem_seriesWithCoeffsIn.1 (seriesWithCoeffsIn.single_mem β ha) β⟩ : Rs) = ⟨a, ha⟩ :=
      Subtype.ext (coeff_single_same β a)
    rw [e, coeff_single_same]
  · have e : (⟨(HahnSeries.single γ a).coeff β,
        mem_seriesWithCoeffsIn.1 (seriesWithCoeffsIn.single_mem γ ha) β⟩ : Rs) = 0 :=
      Subtype.ext (coeff_single_of_ne hβ)
    rw [e, map_zero, coeff_single_of_ne hβ]

@[simp]
theorem mapCoeffsOf_C {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ} {a : κ} (ha : a ∈ Rs) :
    mapCoeffsOf Rs φ ⟨HahnSeries.C a, seriesWithCoeffsIn.C_mem ha⟩ = HahnSeries.C (φ ⟨a, ha⟩) :=
  mapCoeffsOf_single 0 ha

/-! ### Inverses -/

private theorem ne_zero_of_isUnit {Rs : Subalgebra k κ} {z : seriesWithCoeffsIn Rs}
    (hu : IsUnit (leadingCoeffOf Rs z)) : (z : Ω) ≠ 0 := by
  intro hz
  have h0 : leadingCoeffOf Rs z = 0 :=
    Subtype.ext (by rw [coe_leadingCoeffOf, hz, leadingCoeff_zero, ZeroMemClass.coe_zero])
  exact not_isUnit_zero (h0 ▸ hu)

/-- A series of the subalgebra whose leading coefficient is a unit of `Rs` has its inverse in
the subalgebra. -/
theorem seriesWithCoeffsIn.inv_mem {Rs : Subalgebra k κ} (z : seriesWithCoeffsIn Rs)
    (hu : IsUnit (leadingCoeffOf Rs z)) : (z : Ω)⁻¹ ∈ seriesWithCoeffsIn Rs := by
  obtain ⟨v, hv⟩ := (HahnSeries.isUnit_iff (x := toRs z)).2 hu
  have h1 : (z : Ω) * Wound.hahnMap Rs.val.toRingHom ↑v⁻¹ = 1 := by
    rw [← hahnMap_toRs z, ← hv, ← map_mul, Units.mul_inv, map_one]
  rw [inv_eq_of_mul_eq_one_right h1, mem_seriesWithCoeffsIn]
  exact fun γ => ((↑v⁻¹ : HahnSeries ℝ Rs).coeff γ).2

private theorem mul_inv_eq_one {Rs : Subalgebra k κ} (z : seriesWithCoeffsIn Rs)
    (hu : IsUnit (leadingCoeffOf Rs z)) :
    z * ⟨(z : Ω)⁻¹, seriesWithCoeffsIn.inv_mem z hu⟩ = 1 :=
  Subtype.ext (mul_inv_cancel₀ (ne_zero_of_isUnit hu))

theorem isUnit_leadingCoeffOf_inv {Rs : Subalgebra k κ} (z : seriesWithCoeffsIn Rs)
    (hu : IsUnit (leadingCoeffOf Rs z)) :
    IsUnit (leadingCoeffOf Rs ⟨(z : Ω)⁻¹, seriesWithCoeffsIn.inv_mem z hu⟩) := by
  have h := congrArg (leadingCoeffOf Rs) (mul_inv_eq_one z hu)
  rw [leadingCoeffOf_mul, show leadingCoeffOf Rs 1 = 1 by
    rw [leadingCoeffOf, toRs_one, leadingCoeff_one]] at h
  exact IsUnit.of_mul_eq_one_right _ h

theorem mapCoeffsOf_inv {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ} (z : seriesWithCoeffsIn Rs)
    (hu : IsUnit (leadingCoeffOf Rs z)) :
    mapCoeffsOf Rs φ ⟨(z : Ω)⁻¹, seriesWithCoeffsIn.inv_mem z hu⟩ = (mapCoeffsOf Rs φ z)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_eq_one z hu, map_one])

/-! ### Evaluation -/

section Eval

variable {σ R : Type*} [CommRing R]

/-- The coefficient map commutes with polynomial evaluation at series of the subalgebra, along a
map into the subalgebra (membership by Mathlib's `MvPolynomial.eval₂_mem`). -/
theorem mapCoeffsOf_eval₂ {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ} (g : R →+* HahnSeries ℝ κ)
    (hg : ∀ r, g r ∈ seriesWithCoeffsIn Rs) (c : σ → HahnSeries ℝ κ)
    (hc : ∀ i, c i ∈ seriesWithCoeffsIn Rs) (P : MvPolynomial σ R) :
    mapCoeffsOf Rs φ ⟨MvPolynomial.eval₂ g c P, MvPolynomial.eval₂_mem (fun _ _ => hg _) hc⟩ =
      MvPolynomial.eval₂ ((mapCoeffsOf Rs φ).toRingHom.comp (g.codRestrict _ hg))
        (fun i => mapCoeffsOf Rs φ ⟨c i, hc i⟩) P := by
  have hP : (⟨MvPolynomial.eval₂ g c P, MvPolynomial.eval₂_mem (fun _ _ => hg _) hc⟩ :
      seriesWithCoeffsIn Rs) =
      MvPolynomial.eval₂ (g.codRestrict _ hg) (fun i => ⟨c i, hc i⟩) P := by
    apply Subtype.ext
    change _ = (seriesWithCoeffsIn Rs).val.toRingHom (MvPolynomial.eval₂ _ _ P)
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [hP]
  exact MvPolynomial.eval₂_comp_left (mapCoeffsOf Rs φ).toRingHom _ _ P

end Eval

section Away

variable {A : Type*} [CommRing A] {u : A}

/-- A ring map out of `A[1/u]` whose values on `A` are series of the subalgebra, with a unit
leading coefficient at `u`, takes all its values in the subalgebra. -/
theorem seriesWithCoeffsIn.away_mem {Rs : Subalgebra k κ}
    (ψ : Localization.Away u →+* HahnSeries ℝ κ)
    (hA : ∀ a, ψ (algebraMap A _ a) ∈ seriesWithCoeffsIn Rs)
    (hu : IsUnit (leadingCoeffOf Rs ⟨ψ (algebraMap A _ u), hA u⟩)) (x : Localization.Away u) :
    ψ x ∈ seriesWithCoeffsIn Rs := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) x
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  have h0 : ψ (algebraMap A _ u) ≠ 0 := ne_zero_of_isUnit hu
  have hspec := congrArg ψ (IsLocalization.mk'_spec (Localization.Away u) a s)
  rw [map_mul, ← hn] at hspec
  simp only [map_pow] at hspec
  have hx : ψ (IsLocalization.mk' (Localization.Away u) a s) =
      ψ (algebraMap A _ a) * (ψ (algebraMap A _ u))⁻¹ ^ n := by
    rw [← hspec, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero n h0)]
  rw [hx]
  exact mul_mem (hA a) (pow_mem (seriesWithCoeffsIn.inv_mem _ hu) n)

/-- The coefficient map commutes with evaluation on `A[1/u]`: it carries `ψ` to any ring map
`ψ'` that agrees with it on `A`. -/
theorem mapCoeffsOf_away {Rs : Subalgebra k κ} {φ : Rs →ₐ[k] κ}
    (ψ ψ' : Localization.Away u →+* HahnSeries ℝ κ)
    (hA : ∀ a, ψ (algebraMap A _ a) ∈ seriesWithCoeffsIn Rs)
    (hu : IsUnit (leadingCoeffOf Rs ⟨ψ (algebraMap A _ u), hA u⟩))
    (h : ∀ a, mapCoeffsOf Rs φ ⟨ψ (algebraMap A _ a), hA a⟩ = ψ' (algebraMap A _ a))
    (x : Localization.Away u) :
    mapCoeffsOf Rs φ ⟨ψ x, seriesWithCoeffsIn.away_mem ψ hA hu x⟩ = ψ' x := by
  have key : (mapCoeffsOf Rs φ).toRingHom.comp
      (ψ.codRestrict _ (seriesWithCoeffsIn.away_mem ψ hA hu)) = ψ' :=
    IsLocalization.ringHom_ext (Submonoid.powers u) (RingHom.ext fun a => h a)
  exact RingHom.congr_fun key x

end Away

end Singularity.Charts.Letter
