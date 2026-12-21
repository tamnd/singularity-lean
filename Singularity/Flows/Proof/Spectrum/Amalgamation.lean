/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Singularity.Flows.Proof.Spectrum.LeftMap
import Singularity.Flows.Proof.Seminorm.Tensor
import Singularity.Flows.Proof.Seminorm.Bounded
import Singularity.Flows.Proof.NormField.IsometricClosure

/-!
# Amalgamation of valued fields

This file proves `Singularity.Spectrum.ValuedAmalgamation`: two fields `L₁` and `L₂` with
valuations in `ℝ≥0` that pull back to the same valuation on `K` embed in a common valued field.

Each valuation is an absolute value, so `L₁` and `L₂` are ultrametric normed fields and embed
isometrically in complete normed fields `S₁` and `S₂`. The isometric maps `K → S_i` extend to the
completion `R` of `K`, which makes `S₁` and `S₂` algebras over a complete field sitting
isometrically in both. The tensor seminorm on `S₁ ⊗[R] S₂` takes the value `1` at `1`, so it
dominates a multiplicative nonarchimedean seminorm `μ`. For `a ≠ 0` the bounds
`μ (a ⊗ 1) ≤ ‖a‖` and `μ (a⁻¹ ⊗ 1) ≤ ‖a‖⁻¹` with product `1` force `μ (a ⊗ 1) = ‖a‖`, so `μ` is a
point of the tensor spectrum, and the valued field of that point is the common field.

## Main definitions

* `Singularity.Spectrum.nnAbsOfValuation`: the absolute value of a valuation in `ℝ≥0`.
* `Singularity.Spectrum.completionExtend`: an isometric ring map to a complete normed field,
  extended to the completion.

## Main results

* `Singularity.Spectrum.exists_mem_pairSpectrum_of_isometry`: the tensor spectrum of two
  ultrametric normed fields over a complete normed field sitting isometrically in both is
  nonempty.
* `Singularity.Spectrum.exists_valued_amalgamation_of_isometry`: the amalgamation for isometric
  maps of normed fields.
* `Singularity.Spectrum.valuedAmalgamation`: valued fields amalgamate.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

universe u

namespace Singularity.Spectrum

section Norm

variable {K : Type*} [Field K]

/-- The absolute value `x ↦ v x` of a valuation with values in `ℝ≥0`. -/
def nnAbsOfValuation (v : Valuation K ℝ≥0) : AbsoluteValue K ℝ where
  toFun x := v x
  map_mul' x y := by simp
  nonneg' x := (v x).2
  eq_zero' x := by simp
  add_le' x y := by
    calc ((v (x + y) : ℝ≥0) : ℝ) ≤ ((max (v x) (v y) : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.2 (v.map_add x y)
      _ ≤ v x + v y := by
          rw [NNReal.coe_max]
          exact max_le_add_of_nonneg (v x).2 (v y).2

@[simp]
theorem nnAbsOfValuation_apply (v : Valuation K ℝ≥0) (x : K) : nnAbsOfValuation v x = v x :=
  rfl

/-- The normed field `WithAbs (nnAbsOfValuation v)` is ultrametric. -/
instance isUltrametricDist_withAbs (v : Valuation K ℝ≥0) :
    IsUltrametricDist (WithAbs (nnAbsOfValuation v)) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    simp only [WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_add, nnAbsOfValuation_apply,
      ← NNReal.coe_max, NNReal.coe_le_coe]
    exact v.map_add _ _

/-- The norm of `x` seen in `WithAbs (nnAbsOfValuation v)` is `v x`. -/
theorem norm_toAbs_nnAbsOfValuation (v : Valuation K ℝ≥0) (x : K) :
    ‖WithAbs.toAbs (nnAbsOfValuation v) x‖ = v x :=
  rfl

end Norm

section Extend

variable {R S : Type*} [NormedField R] [NormedField S] [CompleteSpace S]

/-- An isometric ring map to a complete normed field extends to the completion. -/
noncomputable def completionExtend (f : R →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    UniformSpace.Completion R →+* S :=
  UniformSpace.Completion.extensionHom f
    (AddMonoidHomClass.continuous_of_bound f 1 fun x => (hf x).le.trans (one_mul _).symm.le)

theorem completionExtend_coe (f : R →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖) (x : R) :
    completionExtend f hf x = f x :=
  UniformSpace.Completion.extensionHom_coe _ _ x

/-- The extension to the completion is isometric. -/
theorem norm_completionExtend (f : R →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (y : UniformSpace.Completion R) : ‖completionExtend f hf y‖ = ‖y‖ := by
  refine UniformSpace.Completion.induction_on y
    (isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_extension)
      continuous_norm) fun x => ?_
  rw [completionExtend_coe, hf, UniformSpace.Completion.norm_coe]

end Extend

section Point

/-- If `0 ≤ m'`, `m ≤ p`, `m' ≤ p⁻¹` and `m * m' = 1` with `p > 0`, then `m = p`. -/
private theorem eq_of_le_of_mul_eq_one {m m' p : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ p) (hm' : m' ≤ p⁻¹)
    (h : m * m' = 1) (hp : 0 < p) : m = p := by
  refine le_antisymm hm ?_
  have h2 : 1 ≤ m * p⁻¹ := h ▸ mul_le_mul_of_nonneg_left hm' hm0
  rwa [le_mul_inv_iff₀ hp, one_mul] at h2

variable {R A B : Type*} [NormedField R] [NormedField A] [NormedField B] [Algebra R A]
  [Algebra R B] {μ : RingSeminorm (A ⊗[R] B)}

/-- A multiplicative `μ ≤ tensorSeminorm` with `μ 1 = 1` takes the value `‖a‖` at `a ⊗ 1`. -/
theorem map_tmul_one_eq_norm (h1 : μ 1 = 1) (hmul : ∀ s t, μ (s * t) = μ s * μ t)
    (hle : ∀ t, μ t ≤ Seminorm.tensorSeminorm R A B t) (a : A) : μ (a ⊗ₜ 1) = ‖a‖ := by
  have hle' : ∀ c : A, μ (c ⊗ₜ[R] (1 : B)) ≤ ‖c‖ := fun c => by
    simpa only [norm_one, mul_one] using (hle _).trans (Seminorm.tensorSeminorm_tmul_le c (1 : B))
  rcases eq_or_ne a 0 with rfl | ha
  · rw [TensorProduct.zero_tmul, map_zero, norm_zero]
  refine eq_of_le_of_mul_eq_one (apply_nonneg μ _) (hle' a) ((hle' a⁻¹).trans_eq (norm_inv a))
    ?_ (norm_pos_iff.2 ha)
  rw [← hmul, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ ha, mul_one,
    ← Algebra.TensorProduct.one_def, h1]

/-- A multiplicative `μ ≤ tensorSeminorm` with `μ 1 = 1` takes the value `‖b‖` at `1 ⊗ b`. -/
theorem map_one_tmul_eq_norm (h1 : μ 1 = 1) (hmul : ∀ s t, μ (s * t) = μ s * μ t)
    (hle : ∀ t, μ t ≤ Seminorm.tensorSeminorm R A B t) (b : B) : μ (1 ⊗ₜ b) = ‖b‖ := by
  have hle' : ∀ c : B, μ ((1 : A) ⊗ₜ[R] c) ≤ ‖c‖ := fun c => by
    simpa only [norm_one, one_mul] using (hle _).trans (Seminorm.tensorSeminorm_tmul_le (1 : A) c)
  rcases eq_or_ne b 0 with rfl | hb
  · rw [TensorProduct.tmul_zero, map_zero, norm_zero]
  refine eq_of_le_of_mul_eq_one (apply_nonneg μ _) (hle' b) ((hle' b⁻¹).trans_eq (norm_inv b))
    ?_ (norm_pos_iff.2 hb)
  rw [← hmul, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hb, mul_one,
    ← Algebra.TensorProduct.one_def, h1]

end Point

/-- **A point over isometric maps.** If `R` is complete and sits isometrically in the ultrametric
normed fields `A` and `B`, the spectrum of `A ⊗[R] B` for the norm valuations is nonempty. -/
theorem exists_mem_pairSpectrum_of_isometry {R A B : Type u} [NormedField R] [CompleteSpace R]
    [NormedField A] [NormedField B] [IsUltrametricDist A] [IsUltrametricDist B] [Algebra R A]
    [Algebra R B] (hA : ∀ c : R, ‖algebraMap R A c‖ = ‖c‖)
    (hB : ∀ c : R, ‖algebraMap R B c‖ = ‖c‖) :
    ∃ x, x ∈ pairSpectrum R A B (NormedField.valuation (K := A))
      (NormedField.valuation (K := B)) := by
  obtain ⟨μ, hna, h1, hle, hmul⟩ := Seminorm.exists_map_mul_le_of_isNonarchimedean
    (Seminorm.tensorSeminorm R A B) Seminorm.isNonarchimedean_tensorSeminorm
    (Seminorm.tensorSeminorm_one hA hB)
  refine ⟨fun t => (⟨μ t, apply_nonneg μ t⟩ : ℝ≥0), fun s t => Subtype.ext (hmul s t),
    fun s t => NNReal.coe_le_coe.1 ((hna s t).trans_eq
      (NNReal.coe_max ⟨μ s, apply_nonneg μ s⟩ ⟨μ t, apply_nonneg μ t⟩).symm),
    fun a b => Subtype.ext ?_⟩
  have hab : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change μ (a ⊗ₜ[R] b) = ‖a‖ * ‖b‖
  rw [hab, hmul, map_tmul_one_eq_norm h1 hmul hle, map_one_tmul_eq_norm h1 hmul hle]

/-- **Amalgamation for isometric maps.** If `K` sits isometrically in the ultrametric normed
fields `L₁` and `L₂`, both embed in a valued field `M` whose valuation restricts to their norms,
compatibly on `K`. -/
theorem exists_valued_amalgamation_of_isometry {K L₁ L₂ : Type u} [NormedField K] [NormedField L₁]
    [NormedField L₂] [IsUltrametricDist L₁] [IsUltrametricDist L₂] (g₁ : K →+* L₁)
    (g₂ : K →+* L₂) (hg₁ : ∀ k, ‖g₁ k‖ = ‖k‖) (hg₂ : ∀ k, ‖g₂ k‖ = ‖k‖) :
    ∃ (M : Type u) (_ : Field M) (v : Valuation M ℝ≥0) (f₁ : L₁ →+* M) (f₂ : L₂ →+* M),
      (∀ a, (v (f₁ a) : ℝ) = ‖a‖) ∧ (∀ b, (v (f₂ b) : ℝ) = ‖b‖) ∧ f₁.comp g₁ = f₂.comp g₂ := by
  obtain ⟨S₁, _, _, _, _, ι₁, hι₁⟩ := NormField.exists_isometry_completeAlgClosed L₁
  obtain ⟨S₂, _, _, _, _, ι₂, hι₂⟩ := NormField.exists_isometry_completeAlgClosed L₂
  let j₁ : K →+* S₁ := ι₁.comp g₁
  let j₂ : K →+* S₂ := ι₂.comp g₂
  have hj₁ : ∀ k, ‖j₁ k‖ = ‖k‖ := fun k => (hι₁ _).trans (hg₁ k)
  have hj₂ : ∀ k, ‖j₂ k‖ = ‖k‖ := fun k => (hι₂ _).trans (hg₂ k)
  let _ : Algebra (UniformSpace.Completion K) S₁ := (completionExtend j₁ hj₁).toAlgebra
  let _ : Algebra (UniformSpace.Completion K) S₂ := (completionExtend j₂ hj₂).toAlgebra
  obtain ⟨x, hx⟩ := exists_mem_pairSpectrum_of_isometry (R := UniformSpace.Completion K)
    (A := S₁) (B := S₂) (norm_completionExtend j₁ hj₁) (norm_completionExtend j₂ hj₂)
  obtain ⟨M, _, v, φ, hφ⟩ := exists_field_of_mem hx
  refine ⟨M, inferInstance, v, φ.comp (Algebra.TensorProduct.includeLeftRingHom.comp ι₁),
    φ.comp ((Algebra.TensorProduct.includeRight :
      S₂ →ₐ[UniformSpace.Completion K] S₁ ⊗[UniformSpace.Completion K] S₂).toRingHom.comp ι₂),
    fun a => ?_, fun b => ?_, RingHom.ext fun k => ?_⟩
  · change ((v (φ (ι₁ a ⊗ₜ[UniformSpace.Completion K] (1 : S₂))) : ℝ≥0) : ℝ) = ‖a‖
    rw [hφ, hx.2.2, map_one, mul_one, NormedField.valuation_apply, coe_nnnorm, hι₁]
  · change ((v (φ ((1 : S₁) ⊗ₜ[UniformSpace.Completion K] ι₂ b)) : ℝ≥0) : ℝ) = ‖b‖
    rw [hφ, hx.2.2, map_one, one_mul, NormedField.valuation_apply, coe_nnnorm, hι₂]
  · change φ (j₁ k ⊗ₜ[UniformSpace.Completion K] (1 : S₂)) =
      φ ((1 : S₁) ⊗ₜ[UniformSpace.Completion K] j₂ k)
    rw [← completionExtend_coe j₁ hj₁, ← completionExtend_coe j₂ hj₂]
    refine congrArg φ ?_
    change algebraMap (UniformSpace.Completion K) S₁ k ⊗ₜ[UniformSpace.Completion K] (1 : S₂) =
      (1 : S₁) ⊗ₜ[UniformSpace.Completion K] algebraMap (UniformSpace.Completion K) S₂ k
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- **Amalgamation of valued fields.** Two fields with `ℝ≥0`-valuations that pull back to the same
valuation on `K` embed in a common valued field, keeping the valuations and agreeing on `K`. -/
theorem valuedAmalgamation : ValuedAmalgamation.{u} := by
  intro K L₁ L₂ _ _ _ v₁ v₂ g₁ g₂ h
  let e₀ := WithAbs.equiv (nnAbsOfValuation (v₁.comap g₁))
  let e₁ := WithAbs.equiv (nnAbsOfValuation v₁)
  let e₂ := WithAbs.equiv (nnAbsOfValuation v₂)
  have hn₁ : ∀ k, ‖(e₁.symm.toRingHom.comp (g₁.comp e₀.toRingHom)) k‖ = ‖k‖ := fun k =>
    (norm_toAbs_nnAbsOfValuation v₁ _).trans
      (norm_toAbs_nnAbsOfValuation (v₁.comap g₁) (WithAbs.ofAbs k)).symm
  have hn₂ : ∀ k, ‖(e₂.symm.toRingHom.comp (g₂.comp e₀.toRingHom)) k‖ = ‖k‖ := fun k => by
    have hk := congrArg (fun w : Valuation K ℝ≥0 => ((w (WithAbs.ofAbs k) : ℝ≥0) : ℝ)) h
    exact (norm_toAbs_nnAbsOfValuation v₂ _).trans
      (hk.symm.trans (norm_toAbs_nnAbsOfValuation (v₁.comap g₁) (WithAbs.ofAbs k)).symm)
  obtain ⟨M, _, v, f₁, f₂, h₁, h₂, h₃⟩ := exists_valued_amalgamation_of_isometry _ _ hn₁ hn₂
  refine ⟨M, inferInstance, v, f₁.comp e₁.symm.toRingHom, f₂.comp e₂.symm.toRingHom,
    Valuation.ext fun a => NNReal.eq ?_, Valuation.ext fun b => NNReal.eq ?_,
    RingHom.ext fun k => DFunLike.congr_fun h₃ (WithAbs.toAbs _ k)⟩
  · exact (h₁ (WithAbs.toAbs _ a)).trans (norm_toAbs_nnAbsOfValuation v₁ a)
  · exact (h₂ (WithAbs.toAbs _ b)).trans (norm_toAbs_nnAbsOfValuation v₂ b)

end Singularity.Spectrum
