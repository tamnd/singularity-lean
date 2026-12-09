/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.QuadricConeBlowup
import Singularity.Control.StepE6Second

/-!
# Example 9.3.9 of Volume 10: the second step on the chart `U_{σ₂}`

Let `k` be a field and `X_{s'}` the normalized blowup of `A²` along `(x², y³)`, the toric surface of the fan with rays `(1, 0)`, `(3, 2)`, `(0, 1)` (`Control/StepE6Blowup.lean`). The second step of Example 9.3.9 is the normalized blowup of `X_{s'}` along `(x, y)`. On the chart `U_{σ₁}`, `σ₁ = ⟨(1, 0), (3, 2)⟩`, the ideal `(x, y)` is principal (`Singularity.StepE6.span_xy_sigmaOne`), so the step changes nothing there. On the chart `U_{σ₂} = Spec k[S_{σ₂}]`, `σ₂ = ⟨(3, 2), (0, 1)⟩`, this file identifies the normalized blowup along `(x, y)` with the blowup along `(x, y)`, whose charts at `x` and `y` are the toric rings of the regular cones `τ₂ = ⟨(1, 1), (0, 1)⟩` and `τ₁ = ⟨(3, 2), (1, 1)⟩` of `Control/StepE6Second.lean`. So the second step adds the ray `(1, 1)` and subdivides `σ₂` into `τ₁` and `τ₂`.

## The proof

* Every power of `(x, y)` in `k[S_{σ₂}]` is integrally closed. An exponent `m ∈ S_{σ₂}` of the Newton polyhedron of `(x, y)^n` has `m_0 + m_1 ≥ n` and `3 m_0 + 2 m_1 ≥ 2 n`, the values at `(1, 1)` and `(3, 2)`. With `i = max(0, n - m_1)`, the difference `m - (i, n - i)` lies in `S_{σ₂}`, so `χ^m` is a multiple of `x^i y^(n - i)` (`Singularity.StepE6.integralClosurePow_idealXYTwo`).
* The cones of the normal fan of `(x, y)` in `σ₂` at `x` and `y` have the monoids `S_{τ₂}` and `S_{τ₁}` (`Singularity.StepE6.monoid_normalCone_xyExpTwo_zero`, `Singularity.StepE6.monoid_normalCone_xyExpTwo_one`), so by Proposition 6.4.6(2) the charts of the blowup are `k[S_{τ₂}]` and `k[S_{τ₁}]`. These are integrally closed domains, so the blowup is the normalized blowup (`Singularity.Algebra.isNormalizedBlowup_blowupSchemeToSpec`).

## Main results

* `Singularity.StepE6.isNormalizedBlowup_idealXYTwo`: the blowup of `U_{σ₂}` along `(x, y)` is the normalized blowup along `(x, y)`.
* `Singularity.StepE6.xChartEquivTwo`, `Singularity.StepE6.yChartEquivTwo`: its charts at `x` and `y` are `k[S_{τ₂}]` and `k[S_{τ₁}]`.
* `Singularity.StepE6.span_xy_sigmaOne`: `(x, y) = (y)` on the chart `U_{σ₁}`.

## What is not proved

The gluing of the two charts `U_{σ₁}` and `U_{σ₂}` of `X_{s'}`, which would identify the normalized blowup of `X_{s'}` along `(x, y)` as a whole with the toric surface of the fan with rays `(1, 0)`, `(3, 2)`, `(1, 1)`, `(0, 1)`, is not formalized.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace StepE6

open Toric AddMonoidAlgebra

/-- The exponents `(1, 0)` and `(0, 1)` of `x` and `y` in `S_{σ₂}`. -/
def xyExpTwo : Fin 2 → monoid sigmaTwo :=
  ![⟨![1, 0], mem_monoid_sigmaTwo.2 (by norm_num)⟩, ⟨![0, 1], mem_monoid_sigmaTwo.2 (by norm_num)⟩]

variable (k : Type u) [Field k]

/-- The ideal `(x, y)` of `k[S_{σ₂}]`. -/
noncomputable abbrev idealXYTwo : Ideal (toricRing k sigmaTwo) :=
  monomialIdeal k xyExpTwo

/-- **Example 9.3.9 of Volume 10**: every power of `(x, y)` in `k[S_{σ₂}]` is integrally closed. An exponent `m` of the Newton polyhedron of `(x, y)^n` has `m_0 + m_1 ≥ n` and `3 m_0 + 2 m_1 ≥ 2 n`, the values at `(1, 1)` and `(3, 2)`, and `m_1 ≥ 0`; with `i = max(0, n - m_1)` it lies in `(i, n - i) + S_{σ₂}`. -/
theorem integralClosurePow_idealXYTwo (n : ℕ) :
    Algebra.integralClosurePow (idealXYTwo k) n = idealXYTwo k ^ n := by
  classical
  refine le_antisymm (fun f hf => ?_) (Algebra.pow_le_integralClosurePow _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Ideal.one_eq_top]
    trivial
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine Ideal.sum_mem _ fun x hx => ?_
  rw [show single x (f.coeff x) = single 0 (f.coeff x) * single x (1 : k) by
    rw [single_mul_single, zero_add, mul_one]]
  refine Ideal.mul_mem_left _ _ ?_
  have hN := isNewtonPoint_nsmul_of_mem_integralClosurePow xyExpTwo hn hf hx
  obtain ⟨j₁, h₁⟩ := hN _ toReal_one_one_mem
  obtain ⟨j₂, h₂⟩ := hN (toReal ![3, 2]) (toReal_mem_cone (by simp))
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have e₁ : (n : ℝ) ≤ ((x : Fin 2 → ℤ) 0 : ℝ) + ((x : Fin 2 → ℤ) 1 : ℝ) := by
    fin_cases j₁ <;> simp [xyExpTwo, toReal, dotProduct, Fin.sum_univ_two] at h₁ <;> linarith
  have e₂ : 2 * (n : ℝ) ≤ 3 * ((x : Fin 2 → ℤ) 0 : ℝ) + 2 * ((x : Fin 2 → ℤ) 1 : ℝ) := by
    fin_cases j₂ <;> simp [xyExpTwo, toReal, dotProduct, Fin.sum_univ_two] at h₂ <;> linarith
  have e₁' : (n : ℤ) ≤ (x : Fin 2 → ℤ) 0 + (x : Fin 2 → ℤ) 1 := by exact_mod_cast e₁
  have e₂' : 2 * (n : ℤ) ≤ 3 * (x : Fin 2 → ℤ) 0 + 2 * (x : Fin 2 → ℤ) 1 := by exact_mod_cast e₂
  obtain ⟨-, hx1⟩ := mem_monoid_sigmaTwo.1 x.2
  obtain ⟨i, hin, hi1, hi2⟩ : ∃ i : ℕ, i ≤ n ∧ (n : ℤ) - (x : Fin 2 → ℤ) 1 ≤ i ∧
      (i : ℤ) ≤ 3 * (x : Fin 2 → ℤ) 0 + 2 * (x : Fin 2 → ℤ) 1 - 2 * n :=
    ⟨((n : ℤ) - (x : Fin 2 → ℤ) 1).toNat, by omega, by omega, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y : monoid sigmaTwo,
      (y : Fin 2 → ℤ) = ![(x : Fin 2 → ℤ) 0 - i, (x : Fin 2 → ℤ) 1 - (n - i)] :=
    ⟨⟨![(x : Fin 2 → ℤ) 0 - i, (x : Fin 2 → ℤ) 1 - (n - i)],
      mem_monoid_sigmaTwo.2 ⟨by simp; omega, by simp; omega⟩⟩, rfl⟩
  have hxy : x = (i • xyExpTwo 0 + (n - i) • xyExpTwo 1) + y := by
    refine Subtype.ext (funext fun t => ?_)
    fin_cases t <;> simp [xyExpTwo, hy, Nat.cast_sub hin]
  have hpow : ∀ (j : Fin 2) (l : ℕ), single (l • xyExpTwo j) (1 : k) ∈ idealXYTwo k ^ l := by
    intro j l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [succ_nsmul, show single (l • xyExpTwo j + xyExpTwo j) (1 : k) =
        single (l • xyExpTwo j) 1 * single (xyExpTwo j) 1 by rw [single_mul_single, mul_one], pow_succ]
      exact Ideal.mul_mem_mul ih (Ideal.subset_span ⟨j, rfl⟩)
  have hn' : idealXYTwo k ^ n = idealXYTwo k ^ i * idealXYTwo k ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hin]
  rw [hxy, show single ((i • xyExpTwo 0 + (n - i) • xyExpTwo 1) + y) (1 : k) =
    single (i • xyExpTwo 0) 1 * single ((n - i) • xyExpTwo 1) 1 * single y 1 by
      rw [single_mul_single, single_mul_single, mul_one, mul_one], hn']
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (hpow 0 i) (hpow 1 (n - i)))

/-- The cone of the normal fan of `(x, y)` in `σ₂` at `x` is `{u ∈ σ₂ : u_0 ≤ u_1}`, and its monoid is `S_{τ₂}`: the values at `(1, 1)` and `(0, 1)` are `m_0 + m_1` and `m_1`, and `m(u) = (m_0 + m_1) u_0 + m_1 (u_1 - u_0)`. -/
theorem monoid_normalCone_xyExpTwo_zero :
    monoid (normalCone sigmaTwo (fun i => (xyExpTwo i : Fin 2 → ℤ)) 0) = monoid tauTwo := by
  ext m
  rw [mem_monoid_tauTwo]
  constructor
  · intro hm
    have ha := hm (toReal ![1, 1]) (mem_normalCone.2 ⟨toReal_one_one_mem, fun i => by
      fin_cases i <;> simp [xyExpTwo, toReal, dotProduct, Fin.sum_univ_two]⟩)
    have hb := hm (toReal ![0, 1]) (mem_normalCone.2 ⟨toReal_mem_cone (by simp), fun i => by
      fin_cases i <;> simp [xyExpTwo, toReal, dotProduct, Fin.sum_univ_two]⟩)
    simp only [toReal, dotProduct, Fin.sum_univ_two] at ha hb
    norm_num at ha hb
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  · rintro ⟨h01, h1⟩ u hu
    obtain ⟨hu, h⟩ := mem_normalCone.1 hu
    have hle := h 1
    have hu0 := (mem_monoid_sigmaTwo.2 (by norm_num) : (![1, 0] : Fin 2 → ℤ) ∈ monoid sigmaTwo) u hu
    simp [xyExpTwo, toReal, dotProduct, Fin.sum_univ_two] at hle hu0
    have h01' : (0 : ℝ) ≤ m 0 + m 1 := by exact_mod_cast h01
    have h1' : (0 : ℝ) ≤ m 1 := by exact_mod_cast h1
    simp only [toReal, dotProduct, Fin.sum_univ_two]
    nlinarith [mul_nonneg h01' hu0, mul_nonneg h1' (sub_nonneg.2 hle)]

/-- The cone of the normal fan of `(x, y)` in `σ₂` at `y` is `{u ∈ σ₂ : u_1 ≤ u_0}`, and its monoid is `S_{τ₁}`: the values at `(3, 2)` and `(1, 1)` are `3 m_0 + 2 m_1` and `m_0 + m_1`, and `m(u) = (u_0 - u_1)(3 m_0 + 2 m_1) + (3 u_1 - 2 u_0)(m_0 + m_1)`, where `3 u_1 - 2 u_0 ≥ 0` on `σ₂`. -/
theorem monoid_normalCone_xyExpTwo_one :
    monoid (normalCone sigmaTwo (fun i => (xyExpTwo i : Fin 2 → ℤ)) 1) = monoid tauOne := by
  ext m
  rw [mem_monoid_tauOne]
  constructor
  · intro hm
    have ha := hm (toReal ![3, 2]) (mem_normalCone.2 ⟨toReal_mem_cone (by simp), fun i => by
      fin_cases i <;> norm_num [xyExpTwo, toReal, dotProduct, Fin.sum_univ_two]⟩)
    have hb := hm (toReal ![1, 1]) (mem_normalCone.2 ⟨toReal_one_one_mem, fun i => by
      fin_cases i <;> simp [xyExpTwo, toReal, dotProduct, Fin.sum_univ_two]⟩)
    simp only [toReal, dotProduct, Fin.sum_univ_two] at ha hb
    norm_num at ha hb
    exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ 3 * m 0 + 2 * m 1),
      by exact_mod_cast (by linarith : (0 : ℝ) ≤ m 0 + m 1)⟩
  · rintro ⟨h32, h01⟩ u hu
    obtain ⟨hu, h⟩ := mem_normalCone.1 hu
    have hle := h 0
    have hu23 :=
      (mem_monoid_sigmaTwo.2 (by norm_num) : (![-2, 3] : Fin 2 → ℤ) ∈ monoid sigmaTwo) u hu
    simp [xyExpTwo, toReal, dotProduct, Fin.sum_univ_two] at hle hu23
    have h32' : (0 : ℝ) ≤ 3 * m 0 + 2 * m 1 := by exact_mod_cast h32
    have h01' : (0 : ℝ) ≤ m 0 + m 1 := by exact_mod_cast h01
    simp only [toReal, dotProduct, Fin.sum_univ_two]
    nlinarith [mul_nonneg h32' (sub_nonneg.2 hle), mul_nonneg h01' (by linarith : (0 : ℝ) ≤ 3 * u 1 - 2 * u 0)]

/-- **Example 9.3.9 of Volume 10**: the blowup of `U_{σ₂} = Spec k[S_{σ₂}]` along `(x, y)` is the normalized blowup along `(x, y)`. Every power of `(x, y)` is integrally closed, so the charts of the blowup are the toric rings of the cones of the normal fan of `(x, y)`, which are integrally closed domains. -/
theorem isNormalizedBlowup_idealXYTwo :
    IsNormalizedBlowup (Algebra.blowupSchemeToSpec (idealXYTwo k))
      (Algebra.specIdealSheaf (idealXYTwo k)) := by
  have : IsNoetherianRing (toricRing k sigmaTwo) := isNoetherianRing_toricRing k ⟨_, rfl⟩
  have hI := integralClosurePow_idealXYTwo k
  refine Algebra.isNormalizedBlowup_blowupSchemeToSpec
    (fun j => single (xyExpTwo j) (1 : k)) (fun j => ?_) fun j => ?_
  · exact (idealChartEquivMonoidAlgebra k xyExpTwo j hI).toMulEquiv.isDomain _
  · have := isIntegrallyClosed_toricRing k (isToricCone_of_mem
      (IsRationalPolyhedral.normalCone ⟨_, rfl⟩ _ j)
      (monoid_le_monoid_normalCone xyExpTwo j (mem_monoid_sigmaTwo.2 (by norm_num)))
      (monoid_le_monoid_normalCone xyExpTwo j (mem_monoid_sigmaTwo.2 (by norm_num))))
    exact IsIntegrallyClosed.of_equiv (idealChartEquivMonoidAlgebra k xyExpTwo j hI).symm

/-- **Example 9.3.9 of Volume 10**: the chart `k[S_{σ₂}][(x, y)/x]` of the second step is the toric ring `k[S_{τ₂}]` of the regular cone `τ₂ = ⟨(1, 1), (0, 1)⟩`. -/
noncomputable def xChartEquivTwo :
    idealChart (idealXYTwo k) (single (xyExpTwo 0) (1 : k)) ≃+* toricRing k tauTwo :=
  (idealChartEquivMonoidAlgebra k xyExpTwo 0 (integralClosurePow_idealXYTwo k)).trans
    (AddMonoidAlgebra.mapDomainRingEquiv k
      (AddEquiv.addSubmonoidCongr monoid_normalCone_xyExpTwo_zero))

/-- **Example 9.3.9 of Volume 10**: the chart `k[S_{σ₂}][(x, y)/y]` of the second step is the toric ring `k[S_{τ₁}]` of the regular cone `τ₁ = ⟨(3, 2), (1, 1)⟩`. -/
noncomputable def yChartEquivTwo :
    idealChart (idealXYTwo k) (single (xyExpTwo 1) (1 : k)) ≃+* toricRing k tauOne :=
  (idealChartEquivMonoidAlgebra k xyExpTwo 1 (integralClosurePow_idealXYTwo k)).trans
    (AddMonoidAlgebra.mapDomainRingEquiv k
      (AddEquiv.addSubmonoidCongr monoid_normalCone_xyExpTwo_one))

/-- **Example 9.3.9 of Volume 10**: `(x, y) = (y)` on the chart of `σ₁ = ⟨(1, 0), (3, 2)⟩`, since `x / y = χ^(1, -1)` has pairings `1` and `1` with the rays. So the second step does not change `U_{σ₁}`. -/
theorem span_xy_sigmaOne :
    Ideal.span {(single ⟨![1, 0], mem_monoid_sigmaOne.mpr (by norm_num)⟩ 1 :
        toricRing k sigmaOne),
      single ⟨![0, 1], mem_monoid_sigmaOne.mpr (by norm_num)⟩ 1} =
      Ideal.span {single ⟨![0, 1], mem_monoid_sigmaOne.mpr (by norm_num)⟩ 1} :=
  span_pair_eq _ _ (mem_monoid_sigmaOne.mpr (by norm_num))

end StepE6

end Singularity
