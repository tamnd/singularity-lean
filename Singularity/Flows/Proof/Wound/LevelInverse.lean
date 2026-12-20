/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.PointTransport
import Singularity.Flows.Proof.Wound.RadiusSubst
import Singularity.Flows.Proof.Wound.RecentreTranslate

/-!
# Inverse data at a level of a tower

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. The splitting radii of a leaf disc at two points of the open unit disc
are compared by moving the leaf along automorphisms of the closed unit polydisc and their
inverses, and by rescaling series in one variable that converge only on a smaller disc. This file
collects the facts about points, inverses and rescaling used there.

## Main results

* `Singularity.Polydisc.valueAt_comp_pointShift` and `Singularity.Polydisc.valueAt_shiftTail`: the
  translate `f(X + x)` has value `f(x + v)` at `v`.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.point_eq_of_valueAt_eq`: an automorphism of the
  closed unit polydisc is injective on the open unit polydisc.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.exists_pointedInverse`: for a point `y` of the
  open unit polydisc, a point `x` with `τ(x) = y` and an integral family `E` without constant
  terms with `τ(x + E(t)) = y + t`.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.exists_inverseFamily`: an automorphism inverse
  to `τ` on the open unit polydisc.
* `Singularity.Polydisc.hasIntegralCoeffs_rescale_of_gaussNorm_le`,
  `Singularity.Polydisc.valueAt_powerSeriesRescale` and `Singularity.Polydisc.rescale_subst`: the
  series `f(ρT)`, which is integral when `|f| ≤ 1` on the disc of radius `|ρ|`.

## Proof

The translate is a composition, whose values are the values at the values of `X + x`. The
pointwise inverse `c₀` of `τ` satisfies `τ(c₀(y - τ(0))) = y` and `c₀(τ(v) - τ(0)) = v`. The second
identity gives injectivity, and the translate of `c₀` at `y - τ(0)` is the family `E`. For the
inverse family, `c₀` is chosen inverse to `τ - τ(0)` under substitution, so it is an automorphism,
and it is composed with the translation by `-τ(0)`. The coefficients of `f(ρT)` are `ρ^n f_n`, whose
absolute values are the terms `|f_n| r^n` of the Gauss norm at `r = |ρ|`, and the terms of the
value of `f(ρT)` at `z` are those of the value of `f` at `ρz`. Rescaling is a substitution, so it
commutes with substitutions.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section LevelInverse

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- The sum of two points of the open unit polydisc lies in the open unit polydisc. -/
theorem inOpenUnitPolydisc_add {σ : Type*} {a b : σ → P} (ha : InOpenUnitPolydisc w a)
    (hb : InOpenUnitPolydisc w b) : InOpenUnitPolydisc w fun i => a i + b i := fun i =>
  (w.map_add _ _).trans_lt (max_lt (ha i) (hb i))

/-- The difference of two points of the open unit polydisc lies in the open unit polydisc. -/
theorem inOpenUnitPolydisc_sub {σ : Type*} {a b : σ → P} (ha : InOpenUnitPolydisc w a)
    (hb : InOpenUnitPolydisc w b) : InOpenUnitPolydisc w fun i => a i - b i := fun i =>
  (w.map_sub _ _).trans_lt (max_lt (ha i) (hb i))

variable (hsc : IsSphericallyComplete w) {j : ℕ}
include hsc

/-- The translate `f(X + x)` of a bounded series takes the value `f(x + v)` at a point `v` of the
open unit polydisc. -/
theorem valueAt_comp_pointShift {x v : Fin j → P} (hx : InOpenUnitPolydisc w x)
    (hv : InOpenUnitPolydisc w v) {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    valueAt w v (comp w (pointShift x) f) = valueAt w (fun i => x i + v i) f := by
  have h := isUnitPolydiscAutomorphism_pointShift hx
  rw [valueAt_comp hsc h.1 h.2.1 hf hv]
  congr 1
  funext m
  rw [pointShift, ((hasValueAt_X v m).add (hasValueAt_C v (x m))).valueAt_eq, add_comm]

/-- The translates of an integral family at `x` take the values `F(x + v) - F(x)` at a point `v`
of the open unit polydisc. -/
theorem valueAt_shiftTail {ι : Type*} {x v : Fin j → P} (hx : InOpenUnitPolydisc w x)
    (hv : InOpenUnitPolydisc w v) {F : ι → MvPowerSeries (Fin j) P} {m : ι}
    (hF : HasIntegralCoeffs w (F m)) :
    valueAt w v (shiftTail w x F m) =
      valueAt w (fun i => x i + v i) (F m) - valueAt w x (F m) := by
  have hc := hF.comp (isUnitPolydiscAutomorphism_pointShift hx).1
  rw [shiftTail, ((hc.hasValueAt_valueAt hsc hv).sub_C _).valueAt_eq,
    valueAt_comp_pointShift hsc hx hv hF.isUnitBounded]

/-- An automorphism of the closed unit polydisc is injective on the open unit polydisc. -/
theorem IsUnitPolydiscAutomorphism.point_eq_of_valueAt_eq
    {τ : Fin j → MvPowerSeries (Fin j) P} (hτ : IsUnitPolydiscAutomorphism w τ) {x x' : Fin j → P}
    (hx : InOpenUnitPolydisc w x) (hx' : InOpenUnitPolydisc w x')
    (h : ∀ m, valueAt w x (τ m) = valueAt w x' (τ m)) : x = x' := by
  obtain ⟨c₀, -, -, -, hc⟩ := hτ.exists_pointInverse hsc
  have e : (fun m => valueAt w x (τ m) - constantCoeff (τ m)) =
      fun m => valueAt w x' (τ m) - constantCoeff (τ m) := funext fun m => by rw [h m]
  funext m
  rw [← (hc x hx).2 m, ← (hc x' hx').2 m, e]

/-- **Pointed inverse.** For an automorphism `τ` of the closed unit polydisc and a point `y` of the
open unit polydisc, there are a point `x` with `τ(x) = y` and an integral family `E` without
constant terms such that `τ(x + E(t)) = y + t` for every point `t` of the open unit polydisc. -/
theorem IsUnitPolydiscAutomorphism.exists_pointedInverse {τ : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) {y : Fin j → P} (hy : InOpenUnitPolydisc w y) :
    ∃ x : Fin j → P, InOpenUnitPolydisc w x ∧ (∀ m, valueAt w x (τ m) = y m) ∧
      ∃ E : Fin j → MvPowerSeries (Fin j) P, (∀ m, HasIntegralCoeffs w (E m)) ∧
        (∀ m, constantCoeff (E m) = 0) ∧
        ∀ t, InOpenUnitPolydisc w t →
          InOpenUnitPolydisc w (fun m => x m + valueAt w t (E m)) ∧
            ∀ m, valueAt w (fun m => x m + valueAt w t (E m)) (τ m) = y m + t m := by
  obtain ⟨c₀, hci, -, hc, -⟩ := hτ.exists_pointInverse hsc
  set y₀ : Fin j → P := fun m => y m - constantCoeff (τ m) with hy₀d
  have hy₀ : InOpenUnitPolydisc w y₀ := inOpenUnitPolydisc_sub hy hτ.2.1
  obtain ⟨hx, hxτ⟩ := hc y hy₀
  refine ⟨fun m => valueAt w y₀ (c₀ m), hx, hxτ, shiftTail w y₀ c₀,
    fun m => hasIntegralCoeffs_shiftTail hsc hy₀ (hci m),
    fun m => constantCoeff_shiftTail hsc hy₀ (hci m).isUnitBounded, fun t ht => ?_⟩
  have e : (fun m => valueAt w y₀ (c₀ m) + valueAt w t (shiftTail w y₀ c₀ m)) =
      fun m => valueAt w (fun i => y₀ i + t i) (c₀ m) := funext fun m => by
    rw [valueAt_shiftTail hsc hy₀ ht (hci m), add_sub_cancel]
  have e' : (fun m => (y m + t m) - constantCoeff (τ m)) = fun m => y₀ m + t m :=
    funext fun m => by simp only [hy₀d]; ring
  obtain ⟨ho, hv⟩ := hc (fun m => y m + t m) (by rw [e']; exact inOpenUnitPolydisc_add hy₀ ht)
  rw [e'] at ho hv
  rw [e]
  exact ⟨ho, hv⟩

/-- **Inverse family.** An automorphism `τ` of the closed unit polydisc has an inverse `σ` on the
open unit polydisc, `τ(σ(y)) = y` and `σ(τ(v)) = v`, which is itself an automorphism of the closed
unit polydisc. -/
theorem IsUnitPolydiscAutomorphism.exists_inverseFamily {τ : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) :
    ∃ σ : Fin j → MvPowerSeries (Fin j) P, IsUnitPolydiscAutomorphism w σ ∧
      (∀ y, InOpenUnitPolydisc w y → InOpenUnitPolydisc w (fun m => valueAt w y (σ m)) ∧
        ∀ m, valueAt w (fun m => valueAt w y (σ m)) (τ m) = y m) ∧
      ∀ v, InOpenUnitPolydisc w v → ∀ m, valueAt w (fun m => valueAt w v (τ m)) (σ m) = v m := by
  set τ₀ : Fin j → MvPowerSeries (Fin j) P := fun m => τ m - C (constantCoeff (τ m)) with hτ₀
  have hτ₀a : IsUnitPolydiscAutomorphism w τ₀ := hτ.sub_constantCoeff
  have hτ₀0 : ∀ m, constantCoeff (τ₀ m) = 0 := fun m => by simp [hτ₀]
  obtain ⟨c, hci, hc0, hcτ, hτc⟩ := hτ₀a.exists_inverse hτ₀0
  have hca : IsUnitPolydiscAutomorphism w c :=
    Model.IsUnitPolydiscAutomorphism.of_subst_eq_X hci hc0 hτ₀a.1 hcτ
  have hbo : InOpenUnitPolydisc w fun m => -constantCoeff (τ m) := fun m => by
    rw [Valuation.map_neg]
    exact hτ.2.1 m
  have hval : ∀ v, InOpenUnitPolydisc w v → ∀ m,
      valueAt w v (τ₀ m) = valueAt w v (τ m) - constantCoeff (τ m) := fun v hv m =>
    ((HasIntegralCoeffs.hasValueAt_valueAt hsc (hτ.1 m) hv).sub_C _).valueAt_eq
  have hσ : ∀ y, InOpenUnitPolydisc w y → ∀ m,
      valueAt w y (Polydisc.compFamily w (pointShift fun m => -constantCoeff (τ m)) c m) =
        valueAt w (fun i => y i - constantCoeff (τ i)) (c m) := fun y hy m => by
    show valueAt w y (comp w (pointShift _) (c m)) = _
    rw [valueAt_comp_pointShift hsc hbo hy (hci m).isUnitBounded]
    congr 1
    funext i
    ring
  refine ⟨Polydisc.compFamily w (pointShift fun m => -constantCoeff (τ m)) c,
    (isUnitPolydiscAutomorphism_pointShift hbo).compFamily hsc hca, fun y hy => ?_,
    fun v hv m => ?_⟩
  · obtain ⟨ho, h⟩ := valueAt_valueAt_of_subst_eq_X hsc hτ₀a.1 hci hc0 hcτ
      (inOpenUnitPolydisc_sub hy hτ.2.1)
    have e := funext (hσ y hy)
    rw [e]
    refine ⟨ho, fun m => ?_⟩
    have h' := h m
    rw [hval _ ho m] at h'
    exact sub_left_inj.1 h'
  · rw [hσ _ (inOpenUnitPolydisc_valueAt hsc hτ.1 hτ.2.1 hv) m]
    have e : (fun i => valueAt w v (τ i) - constantCoeff (τ i)) = fun i => valueAt w v (τ₀ i) :=
      funext fun i => (hval v hv i).symm
    rw [e]
    exact (valueAt_valueAt_of_subst_eq_X hsc hci hτ₀a.1 hτ₀0 hτc hv).2 m

end LevelInverse

section Rescale

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Rescaling fixes constants: `c(ρT) = c`. -/
theorem rescale_C (ρ c : P) : PowerSeries.rescale ρ (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

/-- The series `f(ρT)` is integral when `f` is integral and `|ρ| ≤ 1`. -/
theorem HasIntegralCoeffs.rescale {f : PowerSeries P} (hf : HasIntegralCoeffs w f) {ρ : P}
    (hρ : w ρ ≤ 1) : HasIntegralCoeffs w (PowerSeries.rescale ρ f) := fun u => by
  obtain ⟨n, rfl⟩ : ∃ n, u = Finsupp.single () n := ⟨u (), Finsupp.unique_single u⟩
  show w (PowerSeries.coeff n (PowerSeries.rescale ρ f)) ≤ 1
  rw [PowerSeries.coeff_rescale, map_mul, map_pow]
  exact mul_le_one' (pow_le_one₀ zero_le hρ) (hf _)

/-- If `f` converges on the disc of radius `|ρ| > 0` with Gauss norm at most `1` there, then
`f(ρT)` is integral. -/
theorem hasIntegralCoeffs_rescale_of_gaussNorm_le {f : PowerSeries P} {ρ : P} (hρ : ρ ≠ 0)
    (hf : IsGaussRestricted (seminormOfValuation w (RingHom.id P)) (fun _ => (w ρ : ℝ)) f)
    (h1 : gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (w ρ : ℝ)) f ≤ 1) :
    HasIntegralCoeffs w (PowerSeries.rescale ρ f) := fun u => by
  obtain ⟨n, rfl⟩ : ∃ n, u = Finsupp.single () n := ⟨u (), Finsupp.unique_single u⟩
  have hρ0 : (0 : ℝ) < w ρ := by
    exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hρ)
  have h := ((hf.isGaussBounded fun _ => hρ0).gaussTerm_le (Finsupp.single () n)).trans h1
  rw [gaussTerm, Finsupp.prod_single_index (by simp), seminormOfValuation_apply,
    RingHom.id_apply] at h
  have h' : ((w (PowerSeries.coeff n f) * w ρ ^ n : ℝ≥0) : ℝ) ≤ 1 := by
    push_cast
    exact h
  show w (PowerSeries.coeff n (PowerSeries.rescale ρ f)) ≤ 1
  rw [PowerSeries.coeff_rescale, map_mul, map_pow, mul_comm]
  exact_mod_cast h'

/-- The value of `f(ρT)` at `z` is the value of `f` at `ρz`, for `f` integral, `|ρ| ≤ 1` and
`|z| < 1`. -/
theorem valueAt_powerSeriesRescale (hsc : IsSphericallyComplete w) {f : PowerSeries P}
    (hf : HasIntegralCoeffs w f) {ρ z : P} (hρ : w ρ ≤ 1) (hz : w z < 1) :
    valueAt w (fun _ : Unit => z) (PowerSeries.rescale ρ f) =
      valueAt w (fun _ : Unit => ρ * z) f := by
  have hρz : InOpenUnitPolydisc w fun _ : Unit => ρ * z := fun _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hρ).trans_lt hz
  refine (hasValueAt_unit_iff.2 ((hasValueAt_unit_iff.1 (hf.hasValueAt_valueAt hsc hρz)).congr
    fun n => ?_)).valueAt_eq
  rw [PowerSeries.coeff_rescale, mul_pow]
  ring

/-- Rescaling commutes with the substitution of series without constant terms:
`f(G)(ρT) = f(G(ρT))`. -/
theorem rescale_subst {σ : Type*} [Finite σ] {G : σ → PowerSeries P}
    (hG : ∀ s, PowerSeries.constantCoeff (G s) = 0) (ρ : P) (f : MvPowerSeries σ P) :
    PowerSeries.rescale ρ (subst G f) = subst (fun s => PowerSeries.rescale ρ (G s)) f := by
  have hb : HasSubst fun _ : Unit => (ρ • PowerSeries.X : PowerSeries P) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp [PowerSeries.X]
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hG) hb]
  congr 1
  funext s
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst]

end Rescale

end Polydisc

end Singularity
