/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FlowMap
import Singularity.Flows.Proof.Wound.HasseKernel

/-!
# The kernel layers of a line flow

This file is part of item A3 of the plan for the proof of Statement F (issue #1434), the kernel coordinates of a line flow. Let `θ = ∑_m θ_m T^m` be the flow map of a line flow, an iterative Hasse-Schmidt map in characteristic `p`. A series `f` is in the kernel of level `k` if `θ_m(f) = 0` for `0 < m < p^k`. The kernel of level `k` is a subalgebra, `θ_m(f) = 0` for every `m` not divisible by `p^k`, and the kernel of level `k + 1` is the part of the kernel of level `k` where `θ_{p^k}` vanishes. On the kernel of level `k` the map `D = θ_{p^k}` is a derivation with `D^p = 0`.

The flow map is in the layer setting `Singularity.HasseSchmidtMap.IsLayerSetting`, and the statements of this file are the generic ones of `Singularity.Flows.Proof.Wound.HasseKernel` for `θ` the flow map.

## Main definitions

* `Singularity.Model.LineFlow.IsKernel`: the kernel of level `k`, `θ_m(f) = 0` for `0 < m < p^k`.
* `Singularity.Model.LineFlow.kernelSubalgebra`: the kernel of level `k` as a subalgebra.
* `Singularity.Model.LineFlow.layerDerivation`: the derivation `θ_{p^k}` of the kernel of level `k`.

## Main results

* `Singularity.Model.LineFlow.isLayerSetting`: the flow map is in the layer setting.
* `Singularity.Model.LineFlow.flowMap_coeff_C_mul`: `θ_m` is linear over the constants.
* `Singularity.Model.LineFlow.flowMap_coeff_pow_mul_eq_zero`: if `θ_{p^e}(f) = 0` then `θ_{p^e s}(f) = 0` for `s` prime to `p`.
* `Singularity.Model.LineFlow.IsKernel.coeff_eq_zero`: on the kernel of level `k`, `θ_m` vanishes unless `p^k` divides `m`.
* `Singularity.Model.LineFlow.isKernel_succ_iff`: the kernel of level `k + 1` is the kernel of `θ_{p^k}` on the kernel of level `k`.
* `Singularity.Model.LineFlow.layerDerivation_pow_char`: `D^p = 0`.
* `Singularity.Model.LevelData.exists_tay'_eq_C_mul`: dominance, `tay'(x)` is `x` times an integral unit.

## Proof

The flow map fixes the constants, is iterative, and `θ_m` lowers the order of a series by at most `m`, so it is in the layer setting, and the statements are those of `Singularity.Flows.Proof.Wound.HasseKernel`. For dominance, `tay'(x)` is `x` times a series `e` with constant term `1` and integral coefficients, and the inverse of `e` has integral coefficients.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

namespace LineFlow

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat} (L : LineFlow Y)

/-- The flow map fixes the constants. -/
theorem flowMap_fixesConstants : L.flowMap.FixesConstants :=
  L.flowMap_coeff_C

/-- The flow map is in the layer setting: it fixes the constants, is iterative, and `θ_m` lowers
the order of a series by at most `m`. -/
theorem isLayerSetting [Fact p.Prime] : L.flowMap.IsLayerSetting where
  fixesConstants := L.flowMap_fixesConstants
  isIterative := L.isIterative_flowMap
  coeff_coeff_eq_zero := L.coeff_flowMap_coeff_eq_zero

/-- `θ_m` is linear over the constants. -/
theorem flowMap_coeff_C_mul (m : ℕ) (a : P) (f : MvPowerSeries (Fin (j + 1)) P) :
    L.flowMap.coeff m (C a * f) = C a * L.flowMap.coeff m f :=
  L.flowMap_fixesConstants.coeff_C_mul m a f

/-- If `θ_{p^e}(f) = 0` then `θ_{p^e s}(f) = 0` for `s` prime to `p`, since
`θ_{p^e}(θ_{p^e (s - 1)}(f)) = s θ_{p^e s}(f)`. -/
theorem flowMap_coeff_pow_mul_eq_zero [Fact p.Prime] {f : MvPowerSeries (Fin (j + 1)) P}
    {e s : ℕ} (hs : ¬ p ∣ s) (h : L.flowMap.coeff (p ^ e) f = 0) :
    L.flowMap.coeff (p ^ e * s) f = 0 :=
  L.isLayerSetting.coeff_pow_mul_eq_zero hs h

/-- The kernel of level `k` of the flow map: `θ_m(f) = 0` for `0 < m < p^k`. -/
def IsKernel (k : ℕ) (f : MvPowerSeries (Fin (j + 1)) P) : Prop :=
  L.flowMap.IsKernel p k f

variable {L}

/-- On the kernel of level `k`, `θ_m` vanishes unless `p^k` divides `m`. -/
theorem IsKernel.coeff_eq_zero [Fact p.Prime] {k : ℕ} {f : MvPowerSeries (Fin (j + 1)) P}
    (h : L.IsKernel k f) {m : ℕ} (hm : ¬ p ^ k ∣ m) : L.flowMap.coeff m f = 0 :=
  L.isLayerSetting.coeff_eq_zero_of_isKernel h hm

/-- The kernel of level `k + 1` is the kernel of `θ_{p^k}` on the kernel of level `k`. -/
theorem isKernel_succ_iff [Fact p.Prime] {k : ℕ} {f : MvPowerSeries (Fin (j + 1)) P} :
    L.IsKernel (k + 1) f ↔ L.IsKernel k f ∧ L.flowMap.coeff (p ^ k) f = 0 :=
  L.isLayerSetting.isKernel_succ_iff

variable (L)

/-- The kernel of level `k` of the flow map as a subalgebra. -/
def kernelSubalgebra (k : ℕ) : Subalgebra P (MvPowerSeries (Fin (j + 1)) P) :=
  L.flowMap.kernelSubalgebra p L.flowMap_fixesConstants k

theorem mem_kernelSubalgebra {k : ℕ} {f : MvPowerSeries (Fin (j + 1)) P} :
    f ∈ L.kernelSubalgebra k ↔ L.IsKernel k f :=
  Iff.rfl

/-- `θ_{p^k}` maps the kernel of level `k` to itself, since the `θ_m` commute. -/
theorem flowMap_coeff_pow_mem [Fact p.Prime] {k : ℕ} {f : MvPowerSeries (Fin (j + 1)) P}
    (hf : f ∈ L.kernelSubalgebra k) : L.flowMap.coeff (p ^ k) f ∈ L.kernelSubalgebra k :=
  L.isLayerSetting.coeff_pow_mem hf

/-- The derivation `D = θ_{p^k}` of the kernel of level `k`. -/
def layerDerivation [Fact p.Prime] (k : ℕ) :
    Derivation P (L.kernelSubalgebra k) (L.kernelSubalgebra k) :=
  L.isLayerSetting.layerDerivation p k

@[simp]
theorem coe_layerDerivation [Fact p.Prime] (k : ℕ) (f : L.kernelSubalgebra k) :
    (L.layerDerivation k f : MvPowerSeries (Fin (j + 1)) P) = L.flowMap.coeff (p ^ k) f :=
  rfl

/-- `D^p = 0` for the derivation `D = θ_{p^k}` of the kernel of level `k`, since
`D^a = a! θ_{p^k a}` on the kernel. -/
theorem layerDerivation_pow_char [Fact p.Prime] (k : ℕ) :
    (L.layerDerivation k).toLinearMap ^ p = 0 :=
  L.isLayerSetting.layerDerivation_pow_char p k

/-- **Dominance.** `tay'(x)` is `x` times an integral unit `e` with an integral inverse `e'`. -/
theorem _root_.Singularity.Model.LevelData.exists_tay'_eq_C_mul
    (Y : LevelData p w η t (j + 1) hj .flat) (x : Y.T.K') :
    ∃ e e' : MvPowerSeries (Fin (j + 1)) P, constantCoeff e = 1 ∧ (∀ u, w (coeff u e) ≤ 1) ∧
      (∀ u, w (coeff u e') ≤ 1) ∧ e * e' = 1 ∧ Y.tay' x = C (x : P) * e := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 (u : Fin (j + 1) →₀ ℕ) : w (coeff u (1 : MvPowerSeries (Fin (j + 1)) P)) ≤ 1 := by
      rw [coeff_one]; split_ifs <;> simp
    exact ⟨1, 1, map_one _, h1, h1, mul_one 1, by simp⟩
  have hx' : (x : P) ≠ 0 := by simpa using hx
  set e := C (x : P)⁻¹ * Y.tay' x with he_def
  have he (u : Fin (j + 1) →₀ ℕ) : w (coeff u e) ≤ 1 := by
    rw [he_def, coeff_C_mul, map_mul, map_inv₀]
    calc (w x)⁻¹ * w (coeff u (Y.tay' x)) ≤ (w x)⁻¹ * w x := by
          gcongr
          exact Y.valuation_coeff_tay'_le x u
      _ = 1 := inv_mul_cancel₀ ((Valuation.ne_zero_iff w).2 hx')
  have hc : constantCoeff e = 1 := by
    rw [he_def, map_mul, constantCoeff_C, Y.constantCoeff_tay', inv_mul_cancel₀ hx']
  let e₀ : MvPowerSeries (Fin (j + 1)) w.integer := fun u => ⟨coeff u e, he u⟩
  have he₀ : MvPowerSeries.map w.integer.subtype e₀ = e :=
    MvPowerSeries.ext fun u => by rw [coeff_map]; rfl
  have hc₀ : constantCoeff e₀ = ((1 : w.integerˣ) : w.integer) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact Subtype.ext ((coeff_zero_eq_constantCoeff_apply e).trans hc)
  refine ⟨e, MvPowerSeries.map w.integer.subtype (invOfUnit e₀ 1), hc, he, fun u => ?_, ?_, ?_⟩
  · rw [coeff_map]
    exact (coeff u (invOfUnit e₀ 1)).2
  · rw [← he₀, ← map_mul, mul_invOfUnit e₀ 1 hc₀, map_one]
  · rw [he_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hx', map_one, one_mul]

end LineFlow

end Model

end Singularity
