/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.GenericBase
import Singularity.Flows.Proof.Level.OrderPCoordsAt
import Singularity.Flows.Proof.Level.Isometric.TaylorMap

/-!
# Translating a Taylor map by a point of the open unit polydisc

This file is step H1 of the homogeneity of the base factor, item F23 of the plan for Statement F
(issue #1434). Let `F` be a subfield of a valued field `P` and `θ : F → P[[X]]` a ring map in `N`
variables whose coefficients are bounded by the absolute value: `|coeff_u θ(x)| ≤ |x|`. Let
`ι : P → Q` be an isometric ring map into a spherically complete field `Q` and `b` a point of the
open unit polydisc of `Q`. Pushing `θ(x)` to `Q` and translating it by `b` gives a ring map
`x ↦ ι θ(x)(X + b)` (`Singularity.Polydisc.shiftTaylor`), and its constant term is the value
`θ_b(x)` of `θ(x)` at `b` (`Singularity.Polydisc.shiftValue`).

When the constant term of `θ(x)` is `x`, the map `θ_b` is isometric. When moreover
`θ(x_m) = x_m + X_m` for elements `x_m` with `F = F^p[x]`, the translated map is `θ` followed by
any ring map `g` of `Q` with `g ∘ ι = θ_b` on `F`. The first instance is the Taylor map `tay'`.

## Main definitions

* `Singularity.Polydisc.shiftTaylor`: the ring map `x ↦ ι θ(x)(X + b)`.
* `Singularity.Polydisc.shiftValue`: its constant term `θ_b`, the value of `θ(x)` at `b`.
* `Singularity.Model.LevelData.translateTay'` and `Singularity.Model.LevelData.translateAt`: the
  same for the Taylor map `tay'` of `K'`, pushed to a big isometric extension.

## Main results

* `Singularity.Polydisc.valuation_shiftValue`: `θ_b` is isometric.
* `Singularity.Polydisc.map_eq_C_of_forall_exists_pow_eq`: `θ x` is constant when `x` has all
  `p^e`-th roots.
* `Singularity.Polydisc.shiftTaylor_eq_map`: the translated map is `θ` followed by `g`.
* `Singularity.Model.LevelData.translateAt_of_mem_P₀`, `translateTay'_eq_map`: the case of `tay'`.

## Proof

The map is additive and multiplicative by `Singularity.Polydisc.comp_add` and
`Singularity.Polydisc.comp_mul`. Its coefficients are bounded by `|x|`
(`Singularity.Polydisc.valuation_coeff_comp_le`), so `|θ_b(x)| ≤ |x|`, and applying this to `x⁻¹`
gives equality. If `x = d^(p^e)`, then `θ(x) - x = (θ(d) - d)^(p^e)` has order at least `p^e`.
The two maps of the last result have the same constant terms and agree on the `x_m`, so they
are equal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section Shift

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {v : Valuation Q ℝ≥0} {N : ℕ}
  {F : Subfield P} {b : Fin N → Q}

/-- The coefficients of `θ(x)` pushed along an isometry are at most `|x|`. -/
theorem valuation_coeff_map_le {θ : F →+* MvPowerSeries (Fin N) P}
    (hθ : ∀ x u, w (coeff u (θ x)) ≤ w x) {ι : P →+* Q} (hι : ∀ x, v (ι x) = w x) (x : F)
    (u : Fin N →₀ ℕ) : v (coeff u (map ι (θ x))) ≤ w x := by
  rw [coeff_map, hι]
  exact hθ x u

theorem isUnitBounded_map {θ : F →+* MvPowerSeries (Fin N) P}
    (hθ : ∀ x u, w (coeff u (θ x)) ≤ w x) {ι : P →+* Q} (hι : ∀ x, v (ι x) = w x) (x : F) :
    IsUnitBounded v (map ι (θ x)) :=
  isUnitBounded_of_le (valuation_coeff_map_le hθ hι x)

/-- The ring map `x ↦ ι θ(x)(X + b)`: the series `θ(x)` pushed to `Q` along `ι` and translated by
the point `b` of the open unit polydisc. -/
def shiftTaylor (hsc : IsSphericallyComplete v) (θ : F →+* MvPowerSeries (Fin N) P)
    (hθ : ∀ x u, w (coeff u (θ x)) ≤ w x) (ι : P →+* Q) (hι : ∀ x, v (ι x) = w x)
    (hb : InOpenUnitPolydisc v b) : F →+* MvPowerSeries (Fin N) Q where
  toFun x := comp v (pointShift b) (map ι (θ x))
  map_one' := by rw [map_one, map_one, comp_one]
  map_mul' x y := by
    rw [map_mul, map_mul, comp_mul hsc (isUnitPolydiscAutomorphism_pointShift hb).1
      (isUnitPolydiscAutomorphism_pointShift hb).2.1 (isUnitBounded_map hθ hι x)
      (isUnitBounded_map hθ hι y)]
  map_zero' := by
    simpa using comp_C hsc (isUnitPolydiscAutomorphism_pointShift hb).1
      (isUnitPolydiscAutomorphism_pointShift hb).2.1 (0 : Q)
  map_add' x y := by
    rw [map_add, map_add, comp_add hsc (isUnitPolydiscAutomorphism_pointShift hb).1
      (isUnitPolydiscAutomorphism_pointShift hb).2.1 (isUnitBounded_map hθ hι x)
      (isUnitBounded_map hθ hι y)]

variable (hsc : IsSphericallyComplete v) (θ : F →+* MvPowerSeries (Fin N) P)
  (hθ : ∀ x u, w (coeff u (θ x)) ≤ w x) (ι : P →+* Q) (hι : ∀ x, v (ι x) = w x)
  (hb : InOpenUnitPolydisc v b)

theorem shiftTaylor_apply (x : F) :
    shiftTaylor hsc θ hθ ι hι hb x = comp v (pointShift b) (map ι (θ x)) :=
  rfl

/-- The coefficients of the translated series are at most `|x|`. -/
theorem valuation_coeff_shiftTaylor_le (x : F) (u : Fin N →₀ ℕ) :
    v (coeff u (shiftTaylor hsc θ hθ ι hι hb x)) ≤ w x :=
  valuation_coeff_comp_le (isUnitPolydiscAutomorphism_pointShift hb).1
    (valuation_coeff_map_le hθ hι x) u

/-- The translated series of an element with `θ(y) = y + X_m` is `ι(y) + b_m + X_m`. -/
theorem shiftTaylor_of_eq {y : F} {m : Fin N} (hy : θ y = C (y : P) + X m) :
    shiftTaylor hsc θ hθ ι hι hb y = C (ι y + b m) + X m := by
  rw [shiftTaylor_apply, hy, map_add, map_C, map_X, add_comm,
    comp_X_add_C hsc (isUnitPolydiscAutomorphism_pointShift hb).1
      (isUnitPolydiscAutomorphism_pointShift hb).2.1]
  simp only [pointShift, map_add]
  ring

/-- `θ_b`: the value at `b` of `θ(x)` pushed to `Q`, the constant term of the translated
series. -/
def shiftValue : F →+* Q :=
  constantCoeff.comp (shiftTaylor hsc θ hθ ι hι hb)

theorem shiftValue_apply (x : F) : shiftValue hsc θ hθ ι hι hb x = valueAt v b (map ι (θ x)) := by
  change constantCoeff (comp v (pointShift b) (map ι (θ x))) = _
  rw [constantCoeff_comp hsc (isUnitPolydiscAutomorphism_pointShift hb).1
    (isUnitPolydiscAutomorphism_pointShift hb).2.1 (isUnitBounded_map hθ hι x)]
  congr 1
  funext m
  simp [pointShift]

/-- `θ_b(y) = ι(y) + b_m` when `θ(y) = y + X_m`. -/
theorem shiftValue_of_eq {y : F} {m : Fin N} (hy : θ y = C (y : P) + X m) :
    shiftValue hsc θ hθ ι hι hb y = ι y + b m := by
  change constantCoeff (shiftTaylor hsc θ hθ ι hι hb y) = _
  rw [shiftTaylor_of_eq hsc θ hθ ι hι hb hy, map_add, constantCoeff_C, constantCoeff_X, add_zero]

/-- `θ_b(y) = ι(y)` when `θ(y)` is constant. -/
theorem shiftValue_of_eq_C {y : F} (hy : θ y = C (y : P)) :
    shiftValue hsc θ hθ ι hι hb y = ι y := by
  rw [shiftValue_apply, hy, map_C, valueAt_C]

/-- **(I1)** `θ_b` is isometric when `θ(x)` has constant term `x`. -/
theorem valuation_shiftValue (x : F) : v (shiftValue hsc θ hθ ι hι hb x) = w x := by
  have hle : ∀ y : F, v (shiftValue hsc θ hθ ι hι hb y) ≤ w y := fun y => by
    change v (constantCoeff (shiftTaylor hsc θ hθ ι hι hb y)) ≤ w y
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact valuation_coeff_shiftTaylor_le hsc θ hθ ι hι hb y 0
  refine le_antisymm (hle x) ?_
  by_cases hx : x = 0
  · simp [hx]
  have hw : w (x : P) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact_mod_cast hx
  have h1 : shiftValue hsc θ hθ ι hι hb x * shiftValue hsc θ hθ ι hι hb x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h2 : 1 ≤ v (shiftValue hsc θ hθ ι hι hb x) * (w (x : P))⁻¹ := by
    calc (1 : ℝ≥0) = v (shiftValue hsc θ hθ ι hι hb x) * v (shiftValue hsc θ hθ ι hι hb x⁻¹) := by
          rw [← map_mul, h1, map_one]
      _ ≤ v (shiftValue hsc θ hθ ι hι hb x) * w ((x⁻¹ : F) : P) := by gcongr; exact hle _
      _ = v (shiftValue hsc θ hθ ι hι hb x) * (w (x : P))⁻¹ := by
          rw [Subfield.coe_inv, map_inv₀]
  calc w (x : P) = w (x : P) * 1 := (mul_one _).symm
    _ ≤ w (x : P) * (v (shiftValue hsc θ hθ ι hι hb x) * (w (x : P))⁻¹) := by gcongr
    _ = v (shiftValue hsc θ hθ ι hι hb x) := by
        rw [mul_comm, mul_assoc, inv_mul_cancel₀ hw, mul_one]

omit hsc hθ ι hι hb in
/-- **(I2)** A ring map `θ` with constant terms the identity is constant on elements with
`p^e`-th roots for every `e`. -/
theorem map_eq_C_of_forall_exists_pow_eq {p : ℕ} [hp : Fact p.Prime] [CharP P p]
    (h0 : ∀ x, constantCoeff (θ x) = x) {x : F} (hx : ∀ e : ℕ, ∃ d : F, d ^ p ^ e = x) :
    θ x = C (x : P) := by
  have : CharP (MvPowerSeries (Fin N) P) p :=
    charP_of_injective_ringHom (C_injective (σ := Fin N) (R := P)) p
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_mem_orderIdeal fun e => ?_
  obtain ⟨d, rfl⟩ := hx e
  have hd : θ d - C (d : P) ∈ orderIdeal (Fin N) P 1 := by
    rw [mem_orderIdeal_one, map_sub, h0, constantCoeff_C, sub_self]
  have h := pow_mem_orderIdeal hd (p ^ e)
  rw [sub_pow_char_pow, ← map_pow, ← map_pow, mul_one] at h
  push_cast
  exact orderIdeal_anti (Nat.lt_pow_self hp.out.one_lt).le h

/-- **Translated Taylor maps.** Let `θ` have constant terms the identity and `θ(x_m) = x_m + X_m`
for elements with `F = F^p[x]`. Then for every ring map `g` of `Q` with `g ∘ ι = θ_b` on `F`, the
translated map is `θ` followed by `ι` and `g` on coefficients. -/
theorem shiftTaylor_eq_map {p : ℕ} [Fact p.Prime] [CharP P p] [CharP Q p]
    (h0 : ∀ x, constantCoeff (θ x) = x) {x : Fin N → F} (hx : ∀ g, g ∈ frobeniusAdjoin p x)
    (h1 : ∀ m, θ (x m) = C (x m : P) + X m) {g : Q →+* Q}
    (hg : ∀ y : F, g (ι y) = shiftValue hsc θ hθ ι hι hb y) :
    shiftTaylor hsc θ hθ ι hι hb = ((map g).comp (map ι)).comp θ := by
  have : CharP F p := RingHom.charP F.subtype Subtype.val_injective p
  refine ringHom_mvPowerSeries_ext_of_mem hx (fun y => ?_) fun m => ?_
  · change shiftValue hsc θ hθ ι hι hb y = _
    rw [RingHom.comp_apply, RingHom.comp_apply, constantCoeff_map, constantCoeff_map, h0, hg]
  · rw [shiftTaylor_of_eq hsc θ hθ ι hι hb (h1 m), RingHom.comp_apply, RingHom.comp_apply, h1 m]
    simp only [map_add, map_C, map_X]
    rw [hg, shiftValue_of_eq hsc θ hθ ι hι hb (h1 m), map_add]

end Shift

end Polydisc

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ) (E : BigIsometricExtension k w) {a : Fin j → E.Q}

/-- The Taylor series `tay'(x)` of the base field, pushed to `E.Q` and translated by `a`. -/
def translateTay' (ha : InOpenUnitPolydisc E.val a) : Y.T.K' →+* MvPowerSeries (Fin j) E.Q :=
  shiftTaylor E.isLarge.isSphericallyComplete Y.tay' Y.valuation_coeff_tay'_le
    (E.i : P →+* E.Q) E.val_i ha

theorem translateTay'_apply (ha : InOpenUnitPolydisc E.val a) (x : Y.T.K') :
    Y.translateTay' E ha x =
      comp E.val (pointShift a) (MvPowerSeries.map (E.i : P →+* E.Q) (Y.tay' x)) :=
  rfl

/-- `θ_a`: the value of `tay'(x)` at `a`. -/
def translateAt (ha : InOpenUnitPolydisc E.val a) : Y.T.K' →+* E.Q :=
  shiftValue E.isLarge.isSphericallyComplete Y.tay' Y.valuation_coeff_tay'_le
    (E.i : P →+* E.Q) E.val_i ha

theorem translateAt_apply (ha : InOpenUnitPolydisc E.val a) (x : Y.T.K') :
    Y.translateAt E ha x = valueAt E.val a (MvPowerSeries.map (E.i : P →+* E.Q) (Y.tay' x)) :=
  shiftValue_apply _ _ _ _ _ ha x

theorem translateAt_u (ha : InOpenUnitPolydisc E.val a) (m : Fin j) :
    Y.translateAt E ha (Y.T.u m) = E.i (Y.T.u m) + a m :=
  shiftValue_of_eq _ _ _ _ _ ha (Y.tay'_u m)

/-- **(I1)** `θ_a` is isometric. -/
theorem valuation_translateAt (ha : InOpenUnitPolydisc E.val a) (x : Y.T.K') :
    E.val (Y.translateAt E ha x) = w x :=
  valuation_shiftValue _ _ _ _ _ ha x

/-- **(I2)** `θ_a` fixes the perfect field `P₀`. -/
theorem translateAt_of_mem_P₀ [Fact p.Prime] [CharP P p] (ha : InOpenUnitPolydisc E.val a)
    {x : Y.T.K'} (hx : (x : P) ∈ Y.T.P₀) : Y.translateAt E ha x = E.i x := by
  have hroot : ∀ e : ℕ, ∀ z ∈ Y.T.P₀, ∃ y ∈ Y.T.P₀, y ^ p ^ e = z := by
    intro e
    induction e with
    | zero => exact fun z hz => ⟨z, hz, by rw [pow_zero, pow_one]⟩
    | succ e ih =>
      intro z hz
      obtain ⟨y, hy, rfl⟩ := ih z hz
      obtain ⟨y', hy', rfl⟩ := Y.T.exists_pow_eq y hy
      exact ⟨y', hy', by rw [← pow_mul, ← pow_succ']⟩
  refine shiftValue_of_eq_C _ _ _ _ _ ha
    (map_eq_C_of_forall_exists_pow_eq Y.tay' Y.constantCoeff_tay' fun e => ?_)
  obtain ⟨y, hy, hyx⟩ := hroot e _ hx
  exact ⟨⟨y, Y.T.P₀_le hy⟩, Subtype.ext (by push_cast; exact hyx)⟩

/-- **Translated Taylor maps for `tay'`.** For every ring map `g` of `E.Q` with `g ∘ i = θ_a` on
`K'`, the translated Taylor map is `tay'` followed by `i` and `g` on coefficients. -/
theorem translateTay'_eq_map [Fact p.Prime] [CharP P p] (ha : InOpenUnitPolydisc E.val a)
    {g : E.Q →+* E.Q} (hg : ∀ x : Y.T.K', g (E.i x) = Y.translateAt E ha x) :
    Y.translateTay' E ha =
      ((MvPowerSeries.map g).comp (MvPowerSeries.map (E.i : P →+* E.Q))).comp Y.tay' := by
  have : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  exact shiftTaylor_eq_map _ _ _ _ _ ha Y.constantCoeff_tay'
    Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.mem Y.tay'_u hg

end LevelData

end Model

end Singularity
