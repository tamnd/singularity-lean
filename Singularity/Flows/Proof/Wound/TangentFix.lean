/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.PBasisOrthogonal
import Singularity.Flows.Proof.Wound.TangentAction
import Singularity.Flows.Proof.Wound.TaylorDeterminant

/-!
# The tangent action nearly fixes the Taylor series of the constants and the base

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), step TRF-a of
Route E. Let `T` be a tangent setting with expansion `Φ : K → P[[X]]`, and `g` an automorphism of
`P` that preserves tangent norms and is trivial on the graded ring: `|g(a) - a| < |a|` for
`a ≠ 0`. Let `z` be an orthonormal `p`-basis of `K'` with `z_i = η(h_i)/c_i - 1` for elements
`c_i` of the perfect field `P₀` with `|η(h_i)| ≤ |c_i|`. For a polynomial `f ≠ 0` over `P₀`, the
Taylor series of `x = f(z)` is the series `Y = f(y)` in the first `n` variables, where
`y_i = c_i⁻¹ Φ(h_i) - 1`, and the tangent action of `g` moves `Y` by less than `|x|` in sup norm.

The proof uses orthogonality over `P₀` and near fixed points of ring maps
(`Singularity.Flows.Proof.Wound.PBasisOrthogonal`). The sup norm is a valuation of the
combinations `∑_a c_a Φ(h_a)`, on which the tangent action sends `c Φ(h)` to `g(c) Φ(h)`. The
Taylor map is the constant map on `P₀`, and sends `η(h)` to `Φ(h)` in the first `n` variables.

## Main definitions

* `Singularity.Hull.TangentSetting.spanVal`: the sup norm as a valuation of the combinations.
* `Singularity.Hull.TangentSetting.constSpan` and `Singularity.Hull.TangentSetting.normSpan`: the
  constants `C(c)` and the normalized series `c⁻¹ Φ(h) - 1` as combinations.

## Main results

* `Singularity.Hull.TangentSetting.PreservesTangentNorm.exists_taylor_eval₂`: the tangent action
  moves the Taylor series of `f(z)` by less than `|f(z)|`.
* `Singularity.Model.LevelData.exists_taylor_eval₂`: the same at a level, with
  `c_i = i₀(η₀(t_i))`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Singularity.Polydisc
open scoped TensorProduct

universe u

noncomputable section

namespace Singularity

namespace Hull

namespace TangentSetting

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p w η n n' j)

/-- The combinations `∑_a c_a Φ(h_a)` are bounded on the closed unit polydisc. -/
theorem tangentSpan_le_unitBounded : T.tangentSpan ≤ unitBounded (Fin n) w := by
  rintro _ ⟨x, rfl⟩
  exact T.isUnitBounded_tangentTensor x

/-- The sup norm as a valuation of the combinations `∑_a c_a Φ(h_a)`. -/
def spanVal : Valuation T.tangentSpan ℝ≥0 :=
  (unitNormVal (Fin n) w).comap (Subring.inclusion T.tangentSpan_le_unitBounded)

/-- The valuation of a combination is its sup norm. -/
theorem coe_spanVal (y : T.tangentSpan) :
    (T.spanVal y : ℝ) = unitNorm w (y : MvPowerSeries (Fin n) P) :=
  coe_unitNormVal _

/-- The constants `C(c)` as combinations. -/
def constSpan : P →+* T.tangentSpan :=
  T.tangentTensor.toRingHom.rangeRestrict.comp (algebraMap P (P ⊗[k] K))

/-- The expansion `Φ(h)` as a combination. -/
def ΦSpan (h : K) : T.tangentSpan :=
  T.tangentTensor.toRingHom.rangeRestrict (1 ⊗ₜ h)

/-- The normalized series `c⁻¹ Φ(h) - 1` as a combination. -/
def normSpan (c : P) (h : K) : T.tangentSpan :=
  T.constSpan c⁻¹ * T.ΦSpan h - 1

theorem coe_constSpan (c : P) : (T.constSpan c : MvPowerSeries (Fin n) P) = C c := by
  show T.tangentTensor (algebraMap P (P ⊗[k] K) c) = C c
  rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  rfl

theorem coe_ΦSpan (h : K) : (T.ΦSpan h : MvPowerSeries (Fin n) P) = T.Φ h := by
  show T.tangentTensor (1 ⊗ₜ h) = T.Φ h
  rw [tangentTensor_tmul, one_smul]

theorem spanVal_constSpan (c : P) : T.spanVal (T.constSpan c) = w c := by
  apply NNReal.coe_injective
  rw [coe_spanVal, coe_constSpan, unitNorm_C]

theorem spanVal_ΦSpan_le (h : K) : T.spanVal (T.ΦSpan h) ≤ w (η h) := by
  rw [← NNReal.coe_le_coe, coe_spanVal, coe_ΦSpan]
  exact unitNorm_le_of_forall (NNReal.coe_nonneg _) fun u =>
    NNReal.coe_le_coe.2 (T.valuation_coeff_Φ_le h u)

/-- The normalized series `c⁻¹ Φ(h) - 1` has sup norm at most `1` when `|η(h)| ≤ |c|`. -/
theorem spanVal_normSpan_le (c : P) (h : K) (hch : w (η h) ≤ w c) :
    T.spanVal (T.normSpan c h) ≤ 1 := by
  refine (T.spanVal.map_sub _ _).trans (max_le ?_ T.spanVal.map_one.le)
  rw [map_mul, spanVal_constSpan, map_inv₀]
  by_cases hc : c = 0
  · rw [hc, map_zero, inv_zero, zero_mul]
    exact zero_le_one
  calc (w c)⁻¹ * T.spanVal (T.ΦSpan h) ≤ (w c)⁻¹ * w c :=
        mul_le_mul_right ((T.spanVal_ΦSpan_le h).trans hch) _
    _ = 1 := inv_mul_cancel₀ ((Valuation.ne_zero_iff w).2 hc)

variable {T} {g : P ≃ₐ[k] P}

/-- The tangent action fixes the constants up to `g`: it sends `C(c)` to `C(g(c))`. -/
theorem PreservesTangentNorm.tangentAction_constSpan (hg : T.PreservesTangentNorm g) (c : P) :
    hg.tangentAction (T.constSpan c) = T.constSpan (g c) := by
  rw [show T.constSpan c = ⟨T.tangentTensor (algebraMap P (P ⊗[k] K) c),
    T.tangentTensor_mem_tangentSpan _⟩ from rfl, hg.tangentAction_apply]
  apply Subtype.ext
  show T.tangentTensor (tensorAut g (algebraMap P (P ⊗[k] K) c)) =
    T.tangentTensor (algebraMap P (P ⊗[k] K) (g c))
  simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    tensorAut_tmul]

/-- The tangent action fixes the expansions `Φ(h)`. -/
theorem PreservesTangentNorm.tangentAction_ΦSpan (hg : T.PreservesTangentNorm g) (h : K) :
    hg.tangentAction (T.ΦSpan h) = T.ΦSpan h := by
  rw [show T.ΦSpan h = ⟨T.tangentTensor (1 ⊗ₜ h), T.tangentTensor_mem_tangentSpan _⟩ from rfl,
    hg.tangentAction_apply]
  apply Subtype.ext
  show T.tangentTensor (tensorAut g (1 ⊗ₜ h)) = T.tangentTensor (1 ⊗ₜ h)
  rw [tensorAut_tmul, map_one]

/-- An automorphism trivial on the graded ring moves `C(c)` by less than `|c|` for `c ≠ 0`. -/
theorem PreservesTangentNorm.spanVal_tangentAction_constSpan_sub_lt
    (hg : T.PreservesTangentNorm g) (hgr : IsTrivialOnGraded w g) {c : P} (hc : c ≠ 0) :
    T.spanVal (hg.tangentAction (T.constSpan c) - T.constSpan c) < w c := by
  rw [hg.tangentAction_constSpan, ← map_sub, spanVal_constSpan]
  exact hgr c hc

/-- An automorphism trivial on the graded ring moves the normalized series `c⁻¹ Φ(h) - 1` by
less than `1` when `|η(h)| ≤ |c|`. -/
theorem PreservesTangentNorm.spanVal_tangentAction_normSpan_sub_lt
    (hg : T.PreservesTangentNorm g) (hgr : IsTrivialOnGraded w g) (c : P) (h : K)
    (hch : w (η h) ≤ w c) :
    T.spanVal (hg.tangentAction (T.normSpan c h) - T.normSpan c h) < 1 := by
  rw [normSpan, RingHom.map_sub hg.tangentAction, RingHom.map_mul hg.tangentAction,
    RingHom.map_one hg.tangentAction, hg.tangentAction_constSpan, hg.tangentAction_ΦSpan,
    show ∀ a a' x : T.tangentSpan, a' * x - 1 - (a * x - 1) = (a' - a) * x from
      fun _ _ _ => by ring, ← RingHom.map_sub T.constSpan, Valuation.map_mul, spanVal_constSpan]
  by_cases hc : c = 0
  · rw [hc, inv_zero, map_zero, sub_zero, map_zero, zero_mul]
    exact zero_lt_one
  by_cases hΦ : T.spanVal (T.ΦSpan h) = 0
  · rw [hΦ, mul_zero]
    exact zero_lt_one
  calc w (g c⁻¹ - c⁻¹) * T.spanVal (T.ΦSpan h) < w c⁻¹ * T.spanVal (T.ΦSpan h) :=
        mul_lt_mul_of_pos_right (hgr _ (inv_ne_zero hc)) (pos_iff_ne_zero.2 hΦ)
    _ ≤ w c⁻¹ * w c := mul_le_mul_right ((T.spanVal_ΦSpan_le h).trans hch) _
    _ = 1 := by rw [map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff w).2 hc)]

/-- **The tangent action nearly fixes polynomials in the normalized series.** For a polynomial
`f ≠ 0` with coefficients in a subfield `L` and normalized series `y_i = c_i⁻¹ Φ(h_i) - 1` with
`|η(h_i)| ≤ |c_i|`, the tangent action moves `f(y)` by less than the largest value of a
coefficient of `f`. -/
theorem PreservesTangentNorm.spanVal_eval₂_sub_lt (hg : T.PreservesTangentNorm g)
    (hgr : IsTrivialOnGraded w g) {σ : Type*} (L : Subfield P) (c : σ → P) (h : σ → K)
    (hch : ∀ i, w (η (h i)) ≤ w (c i)) (f : MvPolynomial σ L) (hf : f ≠ 0) :
    T.spanVal (hg.tangentAction (f.eval₂ (T.constSpan.comp L.subtype)
        fun i => T.normSpan (c i) (h i)) -
      f.eval₂ (T.constSpan.comp L.subtype) fun i => T.normSpan (c i) (h i)) <
      f.support.sup fun d => w (f.coeff d : P) := by
  have hcoeff : ∀ d ∈ f.support, (f.coeff d : P) ≠ 0 := fun d hd h0 =>
    (MvPolynomial.mem_support_iff.1 hd) (Subtype.ext h0)
  obtain ⟨d₀, hd₀⟩ := Finset.nonempty_of_ne_empty (MvPolynomial.support_eq_empty.not.2 hf)
  refine valuation_eval₂_sub_lt T.spanVal hg.tangentAction _ _
    (fun i => T.spanVal_normSpan_le (c i) (h i) (hch i))
    (fun i => hg.spanVal_tangentAction_normSpan_sub_lt hgr (c i) (h i) (hch i)) f
    (lt_of_lt_of_le (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (hcoeff d₀ hd₀)))
      (Finset.le_sup (f := fun d => w (f.coeff d : P)) hd₀)) fun d hd => ?_
  have hle := Finset.le_sup (f := fun d => w (f.coeff d : P)) hd
  simp only [RingHom.comp_apply, Subfield.subtype_apply]
  refine ⟨(T.spanVal_constSpan _).trans_le hle, ?_⟩
  exact (hg.spanVal_tangentAction_constSpan_sub_lt hgr (hcoeff d hd)).trans_le hle

section Taylor

variable [Fact p.Prime] [CharP P p]

variable (T) in
/-- **The Taylor series of polynomials in the normalized base.** Let `z_i = η(h_i)/c_i - 1` lie in
`K'` with `c_i ∈ P₀`. For a polynomial `f` over `P₀`, the Taylor series of `f(z)` is `f(y)`, for
`y_i = c_i⁻¹ Φ(h_i) - 1`, in the first `n` variables. -/
theorem taylor_eval₂_eq {σ : Type*} (c : σ → P) (h : σ → K) (hcP : ∀ i, c i ∈ T.P₀)
    (z : σ → T.K') (hz : ∀ i, (z i : P) = η (h i) / c i - 1) (f : MvPolynomial σ T.P₀) :
    T.taylor (Subfield.inclusion T.K'_le (f.eval₂ (Subfield.inclusion T.P₀_le) z)) =
      subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin n') P))
        ((f.eval₂ (T.constSpan.comp T.P₀.subtype) fun i => T.normSpan (c i) (h i) :
          T.tangentSpan) : MvPowerSeries (Fin n) P) := by
  have hS : HasSubst (fun m : Fin n => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin n') P)) :=
    hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
  have hle : T.P₀ ≤ T.KK := T.P₀_le.trans T.K'_le
  have hC : ∀ a : P, substAlgHom hS (C a : MvPowerSeries (Fin n) P) = C a := fun a => by
    have := (substAlgHom hS).commutes a
    rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at this
  have htay : ∀ (x : T.KK), (x : P) ∈ T.P₀ → T.taylor x = C (x : P) := fun x hx =>
    LargeField.taylor_eq_C_of_mem_perfect hle T.exists_pow_eq T.taylor T.constantCoeff_taylor hx
  let S : T.tangentSpan →+* MvPowerSeries (Fin n ⊕ Fin n') P :=
    (substAlgHom hS).toRingHom.comp T.tangentSpan.subtype
  rw [← substAlgHom_apply hS]
  change T.taylor (Subfield.inclusion T.K'_le (f.eval₂ (Subfield.inclusion T.P₀_le) z)) =
    S (f.eval₂ (T.constSpan.comp T.P₀.subtype) fun i => T.normSpan (c i) (h i))
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply]
    rw [htay _ a.2]
    change C (a : P) = substAlgHom hS ((T.constSpan (a : P) : T.tangentSpan) :
      MvPowerSeries (Fin n) P)
    rw [coe_constSpan, hC]
  · funext i
    simp only [Function.comp_apply]
    have hci : (c i)⁻¹ ∈ T.KK := hle (inv_mem (hcP i))
    rw [show Subfield.inclusion T.K'_le (z i) =
        ⟨η (h i), T.map_mem_KK (h i)⟩ * ⟨(c i)⁻¹, hci⟩ - 1 from
      Subtype.ext (by show (z i : P) = _; rw [hz, div_eq_mul_inv]; rfl),
      map_sub, map_mul, map_one, T.taylor_map, htay _ (inv_mem (hcP i))]
    change _ = substAlgHom hS ((T.normSpan (c i) (h i) : T.tangentSpan) :
      MvPowerSeries (Fin n) P)
    rw [normSpan, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one,
      coe_constSpan, coe_ΦSpan,
      map_sub, map_mul, map_one, hC, substAlgHom_apply, mul_comm]

/-- **The tangent action nearly fixes the Taylor series of the base** (step TRF-a). Let `z` be an
orthonormal `p`-basis of `K'` with `z_i = η(h_i)/c_i - 1`, `c_i ∈ P₀` and `|η(h_i)| ≤ |c_i|`, and
`f ≠ 0` a polynomial over `P₀`. The Taylor series of `x = f(z)` is the series `Y` in the first
`n` variables, a combination `∑_a c_a Φ(h_a)`, and the tangent action of an automorphism that
preserves tangent norms and is trivial on the graded ring moves `Y` by less than `|x|`. -/
theorem PreservesTangentNorm.exists_taylor_eval₂ (hg : T.PreservesTangentNorm g)
    (hgr : IsTrivialOnGraded w g) {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → P)
    (h : σ → K) (hcP : ∀ i, c i ∈ T.P₀) (hch : ∀ i, w (η (h i)) ≤ w (c i)) (z : σ → T.K')
    (hzo : IsOrthonormalPBasis p (w.comap T.K'.subtype) z)
    (hz : ∀ i, (z i : P) = η (h i) / c i - 1) (f : MvPolynomial σ T.P₀) (hf : f ≠ 0) :
    ∃ Y : T.tangentSpan,
      T.taylor (Subfield.inclusion T.K'_le (f.eval₂ (Subfield.inclusion T.P₀_le) z)) =
        subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin n') P))
          (Y : MvPowerSeries (Fin n) P) ∧
      unitNorm w ((hg.tangentAction Y : MvPowerSeries (Fin n) P) -
          (Y : MvPowerSeries (Fin n) P)) <
        w ((f.eval₂ (Subfield.inclusion T.P₀_le) z : T.K') : P) := by
  refine ⟨_, T.taylor_eval₂_eq c h hcP z hz f, ?_⟩
  rw [T.valuation_eval₂_eq_sup hzo f, ← AddSubgroupClass.coe_sub, ← coe_spanVal]
  exact NNReal.coe_lt_coe.2 (hg.spanVal_eval₂_sub_lt hgr T.P₀ c h hch f hf)

end Taylor

end TangentSetting

end Hull

namespace Model

namespace LevelData

open Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind} [Fact p.Prime] [CharP P p]

/-- **The tangent action nearly fixes the Taylor series of the base at a level** (step TRF-a).
Let `z` be an orthonormal `p`-basis of `K'` with `z_i = η(t_i)/i₀(η₀(t_i)) - 1`, and `f ≠ 0` a
polynomial over `P₀`. The Taylor series of `x = f(z)` is a combination `Y` in the first `n`
variables, and the tangent action of an automorphism that preserves tangent norms and is trivial
on the graded ring moves `Y` by less than `|x|`. -/
theorem exists_taylor_eval₂ (Y : LevelData p w η t j hj κ) {g : P ≃ₐ[k] P}
    (hg : Y.T.PreservesTangentNorm g) (hgr : IsTrivialOnGraded w g) (z : Fin j → Y.T.K')
    (hzo : IsOrthonormalPBasis p (w.comap Y.T.K'.subtype) z)
    (hz : ∀ i, (z i : P) =
      η (t (Fin.castLE hj i)) / Y.i₀ (Y.η₀ (t (Fin.castLE hj i))) - 1)
    (f : MvPolynomial (Fin j) Y.T.P₀) (hf : f ≠ 0) :
    ∃ Yt : Y.T.tangentSpan,
      Y.T.taylor (Subfield.inclusion Y.T.K'_le (f.eval₂ (Subfield.inclusion Y.T.P₀_le) z)) =
        subst (fun m => (MvPowerSeries.X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P))
          (Yt : MvPowerSeries (Fin n) P) ∧
      unitNorm w ((hg.tangentAction Yt : MvPowerSeries (Fin n) P) -
          (Yt : MvPowerSeries (Fin n) P)) <
        w ((f.eval₂ (Subfield.inclusion Y.T.P₀_le) z : Y.T.K') : P) :=
  hg.exists_taylor_eval₂ hgr (fun i => Y.i₀ (Y.η₀ (t (Fin.castLE hj i))))
    (fun i => t (Fin.castLE hj i))
    (fun i => by
      rw [← SetLike.mem_coe, Y.coe_P₀]
      exact ⟨_, rfl⟩)
    (fun i => by rw [Y.valuation_i₀, Y.valuation_η₀]) z hzo hz f hf

end LevelData

end Model

end Singularity
