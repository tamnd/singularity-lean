/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Singularity.Flows.Proof.Spectrum.Evaluation
import Singularity.Flows.Proof.Spectrum.LeftMap
import Singularity.Flows.Proof.Spectrum.ProjectiveNormMul

/-!
# The unique point of the spectrum over the largest point

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. Let `C` be an algebraically closed field with a spherically complete valuation `w`
that takes every value in `ℝ≥0`, let `K / B` be a finite extension of valued fields over `C`, and
let `(N', w')` be a valued field over `C`. Let `η` be the largest point of the spectrum of
`B ⊗[C] N'`. Then at most one point of the spectrum of `K ⊗[C] N'` restricts to `η`.

The proof compares a point `y` over `η` with the tensor valuation `τ` of `K ⊗[C] N'`, the
projective norm. Every point is at most the projective norm, since the projective norm is the
infimum of the bounds that a spectrum point respects. The restriction of `τ` is `η`: it is at most
`η` because `η` is the largest point, and at least `η` because an element of `B ⊗[C] N'` is a sum
`∑ e i ⊗ m₀ i` along a family `e` of `B` orthonormal over `C`, which stays orthonormal in `K`, so
each `w' (m₀ i)` is at most `τ`. As `K ⊗[C] N'` is a domain and integral over `B ⊗[C] N'`, a
multiplicative function below `τ` that agrees with `τ` on `B ⊗[C] N'` is `τ`
(`Singularity.Spectrum.eq_of_isIntegral_of_le`). So `y = τ` for every such `y`.

## Main results

* `Singularity.Spectrum.orthonormal_algebraMap`: orthonormal families stay orthonormal in an
  extension of valued fields.
* `Singularity.Spectrum.le_projectiveNorm_of_mem`: points of the spectrum are at most the
  projective norm.
* `Singularity.Spectrum.tensorValuation_mem_pairSpectrum`: the tensor valuation is a point of the
  spectrum.
* `Singularity.Spectrum.eq_of_comp_map_eq_of_forall_le`: the unique point over the largest point.
  It is used in the proof of input (f) of step ET.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct Singularity.Model

namespace Singularity.Spectrum

universe u

/-- **Orthonormal families go up.** If `wK` extends `wB`, a family of `B` orthonormal over `C`
stays orthonormal over `C` in `K`. -/
theorem orthonormal_algebraMap {C B K : Type*} [Field C] [Field B] [Field K] [Algebra C B]
    [Algebra C K] [Algebra B K] [IsScalarTower C B K] {w : Valuation C ℝ≥0}
    {wB : Valuation B ℝ≥0} {wK : Valuation K ℝ≥0} (hBK : ∀ b, wK (algebraMap B K b) = wB b)
    {r : ℕ} {e : Fin r → B}
    (he : ∀ a : Fin r → C, wB (∑ i, algebraMap C B (a i) * e i) = rowNorm w a)
    (a : Fin r → C) :
    wK (∑ i, algebraMap C K (a i) * algebraMap B K (e i)) = rowNorm w a := by
  have h : ∑ i, algebraMap C K (a i) * algebraMap B K (e i) =
      algebraMap B K (∑ i, algebraMap C B (a i) * e i) := by
    rw [map_sum]
    simp only [map_mul, IsScalarTower.algebraMap_apply C B K]
  rw [h, hBK, he a]

/-- **Points lie below the projective norm.** A point of the spectrum of `E ⊗[C] N` is at most
the projective norm. -/
theorem le_projectiveNorm_of_mem {C E N : Type*} [Field C] [Field E] [Field N] [Algebra C E]
    [Algebra C N] {wE : Valuation E ℝ≥0} {wN : Valuation N ℝ≥0} {x : E ⊗[C] N → ℝ≥0}
    (hx : x ∈ pairSpectrum C E N wE wN) (z : E ⊗[C] N) :
    x z ≤ projectiveNorm wE wN z := by
  obtain ⟨m, y, n, hz⟩ := exists_eq_sum_tmul z
  refine le_csInf ⟨_, m, y, n, hz, fun t => Finset.le_sup (f := fun t => wE (y t) * wN (n t))
    (Finset.mem_univ t)⟩ ?_
  rintro R ⟨m, y, n, rfl, hR⟩
  exact apply_sum_tmul_le hx y n hR

/-- **The tensor valuation is a point.** Over an algebraically closed spherically complete `C`
whose valuation takes every value, the tensor valuation is a point of the spectrum of
`E ⊗[C] N`. -/
theorem tensorValuation_mem_pairSpectrum {C E N : Type u} [Field C] [Field E] [Field N]
    [Algebra C E] [Algebra C N] [IsAlgClosed C] {w : Valuation C ℝ≥0}
    {wE : Valuation E ℝ≥0} {wN : Valuation N ℝ≥0}
    (hE : ∀ c, wE (algebraMap C E c) = w c) (hN : ∀ c, wN (algebraMap C N c) = w c)
    (hP : IsSphericallyComplete w) (hw : Function.Surjective w) :
    ⇑(tensorValuation hE hN hP hw) ∈ pairSpectrum C E N wE wN :=
  ⟨fun s t => (tensorValuation hE hN hP hw).map_mul s t,
    fun s t => (tensorValuation hE hN hP hw).map_add s t,
    fun a b => by rw [tensorValuation_apply, projectiveNorm_tmul hE hN hP hw]⟩

/-- **The unique point over the largest point.** Let `C` be algebraically closed with a
spherically complete valuation `w` that takes every value, let `K / B` be a finite extension of
valued fields over `C` and `(N', w')` a valued field over `C`. If `η` is the largest point of the
spectrum of `B ⊗[C] N'`, two points of the spectrum of `K ⊗[C] N'` that restrict to `η` along
`B ⊗[C] N' → K ⊗[C] N'` are equal. This discharges a hypothesis in the proof of input (f). -/
theorem eq_of_comp_map_eq_of_forall_le {C B K N' : Type u} [Field C] [Field B] [Field K]
    [Field N'] [Algebra C B] [Algebra C K] [Algebra B K] [IsScalarTower C B K] [Algebra C N']
    [FiniteDimensional B K] [IsAlgClosed C] {w : Valuation C ℝ≥0}
    {wB : Valuation B ℝ≥0} {wK : Valuation K ℝ≥0} {w' : Valuation N' ℝ≥0}
    (hB : ∀ c, wB (algebraMap C B c) = w c) (hBK : ∀ b, wK (algebraMap B K b) = wB b)
    (hN' : ∀ c, w' (algebraMap C N' c) = w c)
    (hP : IsSphericallyComplete w) (hw : Function.Surjective w)
    {η : B ⊗[C] N' → ℝ≥0} (hη : η ∈ pairSpectrum C B N' wB w')
    (hmax : ∀ x ∈ pairSpectrum C B N' wB w', ∀ z, x z ≤ η z)
    {y₁ y₂ : K ⊗[C] N' → ℝ≥0} (hy₁ : y₁ ∈ pairSpectrum C K N' wK w')
    (hy₂ : y₂ ∈ pairSpectrum C K N' wK w')
    (h₁ : ∀ z, y₁ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K)
      (AlgHom.id C N') z) = η z)
    (h₂ : ∀ z, y₂ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K)
      (AlgHom.id C N') z) = η z) :
    y₁ = y₂ := by
  have hK : ∀ c, wK (algebraMap C K c) = w c := fun c => by
    rw [IsScalarTower.algebraMap_apply C B K, hBK, hB]
  have := isDomain_tensorProduct_of_isSphericallyComplete hK hN' hP hw
  have hτ := tensorValuation_mem_pairSpectrum hK hN' hP hw
  set φ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N') with hφ
  -- the restriction of the tensor valuation is `η`
  have hres : ∀ z, tensorValuation hK hN' hP hw (φ z) = η z := fun z => by
    refine le_antisymm (hmax _ (comp_map_mem (IsScalarTower.toAlgHom C B K) hBK hτ) z) ?_
    obtain ⟨r, e, m₀, he, rfl⟩ := exists_orthonormal_eq_sum_tmul hB hP hw (N := N') z
    refine apply_sum_tmul_le hη e m₀ fun i => ?_
    rw [valuation_eq_one_of_orthonormal wB he, one_mul]
    have hφz : φ (∑ i, e i ⊗ₜ[C] m₀ i) = ∑ i, algebraMap B K (e i) ⊗ₜ[C] m₀ i := by
      rw [hφ, map_sum]
      simp only [Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.id_apply]
    rw [hφz, tensorValuation_apply]
    exact valuation_le_projectiveNorm hK hN' hP hw (orthonormal_algebraMap hBK he) m₀ i
  -- `φ` is injective, as `N'` is flat over the field `C`
  have hinj : Function.Injective φ := by
    have h0 : Function.Injective (IsScalarTower.toAlgHom C B K).toLinearMap :=
      (algebraMap B K).injective
    have hfun : ∀ u, φ u = (IsScalarTower.toAlgHom C B K).toLinearMap.rTensor N' u := fun u => by
      induction u using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add u v hu hv => rw [map_add, map_add, hu, hv]
    intro u v huv
    rw [hfun, hfun] at huv
    exact Module.Flat.rTensor_preserves_injective_linearMap _ h0 huv
  have hpos : ∀ a, a ≠ 0 → tensorValuation hK hN' hP hw (φ.toRingHom a) ≠ 0 := fun a ha h =>
    ha (hinj (by
      rw [map_zero]
      exact eq_zero_of_projectiveNorm_eq_zero hK hN' hP hw (by rwa [tensorValuation_apply] at h)))
  -- `φ` is integral, as `K` is finite over `B`
  have hfin : (IsScalarTower.toAlgHom C B K).Finite :=
    show (algebraMap B K).Finite from RingHom.finite_algebraMap.mpr inferInstance
  have hint : φ.toRingHom.IsIntegral :=
    (RingHom.Finite.tensorProductMap hfin (AlgHom.Finite.id C N')).to_isIntegral
  have key : ∀ y ∈ pairSpectrum C K N' wK w', (∀ z, y (φ z) = η z) →
      y = ⇑(tensorValuation hK hN' hP hw) := fun y hy h =>
    eq_of_isIntegral_of_le φ.toRingHom hint y _ hy.1 hτ.1
      (fun z => by rw [tensorValuation_apply]; exact le_projectiveNorm_of_mem hy z)
      (fun a => (h a).trans (hres a).symm) hpos
  exact (key y₁ hy₁ h₁).trans (key y₂ hy₂ h₂).symm

end Singularity.Spectrum
