/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.QuadricConeBlowup
import Singularity.Link.ToricIdealSheaf
import Singularity.Scheme.BlowupPushforward
import Singularity.Scheme.NormalizedBlowupValuations

/-!
# Example 9.3.9 of Volume 10: the normalized blowup of `A²` along `(x², y³)`

Let `k` be a field and `J = (x², y³)` in `k[x, y]`. The step of Example 9.3.9 is the normalized blowup of `A² = Spec k[x, y]` along `J`. The book identifies it with the toric surface of the fan with rays `(1, 0)`, `(3, 2)`, `(0, 1)`, with the charts `U_{σ₁}` and `U_{σ₂}` of `Singularity.StepE6.sigmaOne` and `Singularity.StepE6.sigmaTwo`.

## The proof

* The integral closure of `J` is `J̄ = (x², x y², y³)`. The monomial `x y²` is integral over `J`: at every `u ≥ 0` its value `u_0 + 2 u_1` is at least `2 u_0` or `3 u_1` (`Singularity.StepE6.idealJBar_le_integralClosurePow`). Conversely `J̄` is integrally closed: an exponent `m ≥ 0` of its Newton polyhedron has `3 m_0 + 2 m_1 ≥ 6`, the value at `(3, 2)`, so `m` lies in `(2, 0) + ℕ²`, `(1, 2) + ℕ²` or `(0, 3) + ℕ²` (`Singularity.StepE6.integralClosurePow_idealJBar_one`).
* The blowup of `A²` along the integrally closed monomial ideal `J̄` is the normalized blowup along `J̄` (`Singularity.Toric.isNormalizedBlowup_monomialIdeal_planeBasis`).
* On a scheme `Spec A` of finite type over a field, with `A` a domain, ideals `J ≤ I ≤ J̄` have the same normalized blowup (`Singularity.Algebra.isNormalizedBlowup_specIdealSheaf_of_le_integralClosurePow`): the stalks of `I` and `J` are integral over each other, so Corollary 6.2.7 applies (`Singularity.IsNormalizedBlowup.of_isIntegralOverIdeal`).
* The cones of the normal fan of `J̄` at `x²` and `y³` are `σ₂` and `σ₁`, so the charts `A[J̄/x²]` and `A[J̄/y³]` of the blowup are the toric rings `k[S_{σ₂}]` and `k[S_{σ₁}]` (`Singularity.StepE6.xChartEquiv`, `Singularity.StepE6.yChartEquiv`). The cone at `x y²` is `{0}`, its chart is the open torus.

## Main results

* `Singularity.Algebra.isNormalizedBlowup_specIdealSheaf_of_le_integralClosurePow`: a normalized blowup along `I` is one along `J` when `J ≤ I ≤ J̄`.
* `Singularity.Algebra.isNowhereDense_support_specIdealSheaf`: a nonzero ideal of a domain has an ideal sheaf with nowhere dense support.
* `Singularity.StepE6.isNormalizedBlowup_idealJ`: the blowup of `A²` along `(x², x y², y³)` is the normalized blowup along `(x², y³)`.
* `Singularity.StepE6.xChartEquiv`, `Singularity.StepE6.yChartEquiv`: its charts at `x²` and `y³` are `k[S_{σ₂}]` and `k[S_{σ₁}]`.

That `(x, y)` is controlled at the point `P₂` of order `3`, the vertex of `U_{σ₂}`, is `Singularity.StepE6.controlsAt_idealXY`, in `Control/StepE6Control.lean`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace Algebra

/-- The ideal sheaf on `Spec A` of a nonzero ideal `K` of a domain `A` has nowhere dense support: the generic point `(0)` is not in the support, and `Spec A` is integral. -/
theorem isNowhereDense_support_specIdealSheaf {A : Type u} [CommRing A] [IsDomain A] {K : Ideal A}
    (hK : K ≠ ⊥) : IsNowhereDense ((specIdealSheaf K).support : Set (Spec (CommRingCat.of A))) := by
  refine isNowhereDense_support_of_ne_bot fun h => hK (eq_bot_iff.2 fun f hf => ?_)
  have h0 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈
      ((specIdealSheaf K).support : Set (Spec (CommRingCat.of A))) := by
    rw [h, Scheme.IdealSheafData.support_bot, TopologicalSpace.Closeds.coe_top]
    exact Set.mem_univ _
  rw [Fan.support_specIdealSheaf] at h0
  exact (PrimeSpectrum.mem_zeroLocus _ _).1 h0 hf

/-- **Corollary 6.2.7 of Volume 10 on `Spec A`.** Let `A` be a domain of finite type over a field and `J ≤ I` nonzero ideals with `I` in the integral closure of `J`. A normalized blowup along `I` is a normalized blowup along `J`: at each point the stalks of `I` and `J` are integral over each other. -/
theorem isNormalizedBlowup_specIdealSheaf_of_le_integralClosurePow {k A : Type u} [Field k]
    [CommRing A] [IsDomain A] [_root_.Algebra k A] [_root_.Algebra.FiniteType k A] {I J : Ideal A}
    (hJ : J ≠ ⊥) (hJI : J ≤ I) (hIJ : I ≤ integralClosurePow J 1) {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of A)} (hp : IsNormalizedBlowup p (specIdealSheaf I)) :
    IsNormalizedBlowup p (specIdealSheaf J) := by
  have : IsNoetherianRing A := _root_.Algebra.FiniteType.isNoetherianRing k A
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have hst : ∀ (K : Ideal A) (z : Spec (CommRingCat.of A)), stalkIdeal (specIdealSheaf K) z =
      K.map ((((Spec (CommRingCat.of A)).presheaf.germ ⊤ z trivial).hom.comp
        ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom).comp
          (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) := fun K z => by
    rw [stalkIdeal_eq_map_germ _ ⟨⊤, isAffineOpen_top _⟩ trivial, specIdealSheaf,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, Ideal.map_map]
  refine hp.of_isIntegralOverIdeal (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (isNowhereDense_support_specIdealSheaf (ne_bot_of_le_ne_bot hJ hJI))
    (isNowhereDense_support_specIdealSheaf hJ) (fun z f hf => ?_) fun z f hf => ?_
  · rw [hst] at hf ⊢
    exact isIntegralOverIdeal_iff_mem_integralClosurePow.2
      (map_integralClosurePow_le _ J 1 (Ideal.map_mono hIJ hf))
  · rw [hst] at hf ⊢
    exact isIntegralOverIdeal_of_mem (Ideal.map_mono hJI hf)

end Algebra

namespace StepE6

open Toric AddMonoidAlgebra

/-- The exponents `(2, 0)` and `(0, 3)` of the generators `x²` and `y³` of `J`. -/
def stepExp : Fin 2 → monoid (cone planeBasis) :=
  ![⟨![2, 0], mem_monoid_planeBasis.2 (by simp)⟩, ⟨![0, 3], mem_monoid_planeBasis.2 (by simp)⟩]

/-- The exponents `(2, 0)`, `(1, 2)` and `(0, 3)` of the generators `x²`, `x y²` and `y³` of `J̄`. -/
def closureExp : Fin 3 → monoid (cone planeBasis) :=
  ![⟨![2, 0], mem_monoid_planeBasis.2 (by simp)⟩, ⟨![1, 2], mem_monoid_planeBasis.2 (by simp)⟩,
    ⟨![0, 3], mem_monoid_planeBasis.2 (by simp)⟩]

variable (k : Type u) [Field k]

/-- The ideal `J = (x², y³)` of `k[x, y]`. -/
noncomputable abbrev idealJ : Ideal (toricRing k (cone planeBasis)) :=
  monomialIdeal k stepExp

/-- The ideal `J̄ = (x², x y², y³)` of `k[x, y]`, the integral closure of `J`. -/
noncomputable abbrev idealJBar : Ideal (toricRing k (cone planeBasis)) :=
  monomialIdeal k closureExp

theorem idealJ_ne_bot : idealJ k ≠ ⊥ :=
  (Submodule.ne_bot_iff _).2 ⟨_, Ideal.subset_span ⟨0, rfl⟩, by simp⟩

theorem idealJ_le_idealJBar : idealJ k ≤ idealJBar k := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · exact Ideal.subset_span ⟨0, rfl⟩
  · exact Ideal.subset_span ⟨2, rfl⟩

/-- **Example 9.3.9 of Volume 10**: `x y²` is integral over `J = (x², y³)`. At `u ≥ 0` its value `u_0 + 2 u_1` is at least `2 u_0` when `2 u_0 ≤ 3 u_1`, and at least `3 u_1` otherwise. -/
theorem idealJBar_le_integralClosurePow :
    idealJBar k ≤ Algebra.integralClosurePow (idealJ k) 1 := by
  classical
  refine Ideal.span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, mem_integralClosure_monomialIdeal_iff]
  intro x hx u hu
  obtain rfl : x = closureExp j := by simpa using hx
  obtain ⟨h0, h1⟩ := nonneg_of_mem_cone_planeBasis hu
  fin_cases j
  · exact ⟨0, by simp [stepExp, closureExp]⟩
  · rcases le_or_gt (2 * u 0) (3 * u 1) with h | h
    · refine ⟨0, ?_⟩
      simp [stepExp, closureExp, toReal, dotProduct, Fin.sum_univ_two]
      linarith
    · refine ⟨1, ?_⟩
      simp [stepExp, closureExp, toReal, dotProduct, Fin.sum_univ_two]
      linarith
  · exact ⟨1, by simp [stepExp, closureExp]⟩

/-- **Example 9.3.9 of Volume 10**: `J̄ = (x², x y², y³)` is integrally closed. An exponent `m ≥ 0` of its Newton polyhedron has `3 m_0 + 2 m_1 ≥ 6`, the value at `(3, 2)`, so `m - (2, 0)`, `m - (1, 2)` or `m - (0, 3)` is `≥ 0`. -/
theorem integralClosurePow_idealJBar_one :
    Algebra.integralClosurePow (idealJBar k) 1 = idealJBar k := by
  classical
  refine le_antisymm (fun f hf => ?_)
    ((pow_one (idealJBar k)).symm.le.trans (Algebra.pow_le_integralClosurePow _ _))
  rw [mem_integralClosure_monomialIdeal_iff] at hf
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine Ideal.sum_mem _ fun x hx => ?_
  rw [show single x (f.coeff x) = single 0 (f.coeff x) * single x (1 : k) by
    rw [single_mul_single, zero_add, mul_one]]
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨j, hj⟩ := hf x hx (toReal ![3, 2]) (mem_cone_planeBasis (by simp [toReal])
    (by simp [toReal]))
  obtain ⟨hx0, hx1⟩ := mem_monoid_planeBasis.1 x.2
  have h6 : (6 : ℝ) ≤ 3 * ((x : Fin 2 → ℤ) 0 : ℝ) + 2 * ((x : Fin 2 → ℤ) 1 : ℝ) := by
    fin_cases j <;> simp [closureExp, toReal, dotProduct, Fin.sum_univ_two] at hj <;> linarith
  have h6' : 6 ≤ 3 * (x : Fin 2 → ℤ) 0 + 2 * (x : Fin 2 → ℤ) 1 := by exact_mod_cast h6
  have key : ∀ j (y : monoid (cone planeBasis)), x = closureExp j + y →
      single x (1 : k) ∈ idealJBar k := fun j y hy => by
    rw [hy, show single (closureExp j + y) (1 : k) = single (closureExp j) 1 * single y 1 by
      rw [single_mul_single, mul_one]]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  rcases (show 2 ≤ (x : Fin 2 → ℤ) 0 ∨ (x : Fin 2 → ℤ) 0 = 1 ∨ (x : Fin 2 → ℤ) 0 = 0 by omega)
    with h | h | h
  · refine key 0 ⟨![(x : Fin 2 → ℤ) 0 - 2, (x : Fin 2 → ℤ) 1],
      mem_monoid_planeBasis.2 ⟨by simp; omega, by simpa using hx1⟩⟩ (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> simp [closureExp]
  · refine key 1 ⟨![0, (x : Fin 2 → ℤ) 1 - 2],
      mem_monoid_planeBasis.2 ⟨by simp, by simp; omega⟩⟩ (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> simp [closureExp, h]
  · refine key 2 ⟨![0, (x : Fin 2 → ℤ) 1 - 3],
      mem_monoid_planeBasis.2 ⟨by simp, by simp; omega⟩⟩ (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> simp [closureExp, h]

/-- Every power of `J̄` is integrally closed, by Proposition 6.4.6(3). -/
theorem integralClosurePow_idealJBar (n : ℕ) :
    Algebra.integralClosurePow (idealJBar k) n = idealJBar k ^ n :=
  integralClosurePow_monomialIdeal_eq_pow closureExp (integralClosurePow_idealJBar_one k) n

/-- **Example 9.3.9 of Volume 10**: the blowup of `A² = Spec k[x, y]` along `J̄ = (x², x y², y³)` is the normalized blowup of `A²` along `J = (x², y³)`. -/
theorem isNormalizedBlowup_idealJ :
    IsNormalizedBlowup (Algebra.blowupSchemeToSpec (idealJBar k))
      (Algebra.specIdealSheaf (idealJ k)) := by
  have : _root_.Algebra.FiniteType k (toricRing k (cone planeBasis)) :=
    finiteType_toricRing k ⟨_, rfl⟩
  exact Algebra.isNormalizedBlowup_specIdealSheaf_of_le_integralClosurePow (k := k)
    (idealJ_ne_bot k) (idealJ_le_idealJBar k) (idealJBar_le_integralClosurePow k)
    (isNormalizedBlowup_monomialIdeal_planeBasis k closureExp (integralClosurePow_idealJBar_one k))

/-- The cone of the normal fan of `J̄` at `x²` is `{u ≥ 0 : 2 u_0 ≤ 3 u_1}`. -/
theorem mem_normalCone_zero {u : Fin 2 → ℝ} :
    u ∈ normalCone (cone planeBasis) (fun i => (closureExp i : Fin 2 → ℤ)) 0 ↔
      0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 2 * u 0 ≤ 3 * u 1 := by
  rw [mem_normalCone]
  constructor
  · rintro ⟨hu, h⟩
    obtain ⟨h0, h1⟩ := nonneg_of_mem_cone_planeBasis hu
    have h2 := h 2
    simp [closureExp, toReal, dotProduct, Fin.sum_univ_two] at h2
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨mem_cone_planeBasis h0 h1, fun i => ?_⟩
    fin_cases i <;> simp [closureExp, toReal, dotProduct, Fin.sum_univ_two] <;> linarith

/-- The cone of the normal fan of `J̄` at `y³` is `{u ≥ 0 : 3 u_1 ≤ 2 u_0}`. -/
theorem mem_normalCone_two {u : Fin 2 → ℝ} :
    u ∈ normalCone (cone planeBasis) (fun i => (closureExp i : Fin 2 → ℤ)) 2 ↔
      0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 3 * u 1 ≤ 2 * u 0 := by
  rw [mem_normalCone]
  constructor
  · rintro ⟨hu, h⟩
    obtain ⟨h0, h1⟩ := nonneg_of_mem_cone_planeBasis hu
    have h2 := h 0
    simp [closureExp, toReal, dotProduct, Fin.sum_univ_two] at h2
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨mem_cone_planeBasis h0 h1, fun i => ?_⟩
    fin_cases i <;> simp [closureExp, toReal, dotProduct, Fin.sum_univ_two] <;> linarith

/-- The monoid of the cone of `J̄` at `x²` is `S_{σ₂}`: `m(u) ≥ 0` for `u ≥ 0` with `2 u_0 ≤ 3 u_1` if and only if `m_1 ≥ 0` and `3 m_0 + 2 m_1 ≥ 0`, the values at `(0, 1)` and `(3, 2)`. -/
theorem monoid_normalCone_zero :
    monoid (normalCone (cone planeBasis) (fun i => (closureExp i : Fin 2 → ℤ)) 0) =
      monoid sigmaTwo := by
  ext m
  rw [mem_monoid_sigmaTwo]
  constructor
  · intro hm
    have ha := hm (toReal ![0, 1]) (mem_normalCone_zero.2 (by simp [toReal]))
    have hb := hm (toReal ![3, 2]) (mem_normalCone_zero.2 (by norm_num [toReal]))
    simp only [toReal, dotProduct, Fin.sum_univ_two] at ha hb
    norm_num at ha hb
    have h1 : (0 : ℤ) ≤ m 1 := by exact_mod_cast ha
    have h2 : (0 : ℝ) ≤ 3 * m 0 + 2 * m 1 := by linarith
    exact ⟨by exact_mod_cast h2, h1⟩
  · rintro ⟨h2, h1⟩ u hu
    obtain ⟨hu0, hu1, hu⟩ := mem_normalCone_zero.1 hu
    have h1' : (0 : ℝ) ≤ m 1 := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ 3 * m 0 + 2 * m 1 := by exact_mod_cast h2
    simp only [toReal, dotProduct, Fin.sum_univ_two]
    rcases le_or_gt 0 (m 0) with h0 | h0
    · have h0' : (0 : ℝ) ≤ m 0 := by exact_mod_cast h0
      nlinarith [mul_nonneg h0' hu0, mul_nonneg h1' hu1]
    · have h0' : (m 0 : ℝ) < 0 := by exact_mod_cast h0
      nlinarith [mul_le_mul_of_nonpos_left hu h0'.le, mul_nonneg h2' hu1]

/-- The monoid of the cone of `J̄` at `y³` is `S_{σ₁}`: `m(u) ≥ 0` for `u ≥ 0` with `3 u_1 ≤ 2 u_0` if and only if `m_0 ≥ 0` and `3 m_0 + 2 m_1 ≥ 0`, the values at `(1, 0)` and `(3, 2)`. -/
theorem monoid_normalCone_two :
    monoid (normalCone (cone planeBasis) (fun i => (closureExp i : Fin 2 → ℤ)) 2) =
      monoid sigmaOne := by
  ext m
  rw [mem_monoid_sigmaOne]
  constructor
  · intro hm
    have ha := hm (toReal ![1, 0]) (mem_normalCone_two.2 (by simp [toReal]))
    have hb := hm (toReal ![3, 2]) (mem_normalCone_two.2 (by norm_num [toReal]))
    simp only [toReal, dotProduct, Fin.sum_univ_two] at ha hb
    norm_num at ha hb
    have h0 : (0 : ℤ) ≤ m 0 := by exact_mod_cast ha
    have h2 : (0 : ℝ) ≤ 3 * m 0 + 2 * m 1 := by linarith
    exact ⟨h0, by exact_mod_cast h2⟩
  · rintro ⟨h0, h2⟩ u hu
    obtain ⟨hu0, hu1, hu⟩ := mem_normalCone_two.1 hu
    have h0' : (0 : ℝ) ≤ m 0 := by exact_mod_cast h0
    have h2' : (0 : ℝ) ≤ 3 * m 0 + 2 * m 1 := by exact_mod_cast h2
    simp only [toReal, dotProduct, Fin.sum_univ_two]
    rcases le_or_gt 0 (m 1) with h1 | h1
    · have h1' : (0 : ℝ) ≤ m 1 := by exact_mod_cast h1
      nlinarith [mul_nonneg h0' hu0, mul_nonneg h1' hu1]
    · have h1' : (m 1 : ℝ) < 0 := by exact_mod_cast h1
      nlinarith [mul_le_mul_of_nonpos_left hu h1'.le, mul_nonneg h2' hu0]

/-- **Example 9.3.9 of Volume 10**: the chart `A[J̄/x²]` of the normalized blowup of `A²` along `(x², y³)` is the toric ring `k[S_{σ₂}]`, the chart with the cyclic quotient singularity of order `3`. -/
noncomputable def xChartEquiv :
    idealChart (idealJBar k) (single (closureExp 0) (1 : k)) ≃+* toricRing k sigmaTwo :=
  (idealChartEquivMonoidAlgebra k closureExp 0 (integralClosurePow_idealJBar k)).trans
    (AddMonoidAlgebra.mapDomainRingEquiv k (AddEquiv.addSubmonoidCongr monoid_normalCone_zero))

/-- **Example 9.3.9 of Volume 10**: the chart `A[J̄/y³]` of the normalized blowup of `A²` along `(x², y³)` is the toric ring `k[S_{σ₁}]`, the `A₁` chart. -/
noncomputable def yChartEquiv :
    idealChart (idealJBar k) (single (closureExp 2) (1 : k)) ≃+* toricRing k sigmaOne :=
  (idealChartEquivMonoidAlgebra k closureExp 2 (integralClosurePow_idealJBar k)).trans
    (AddMonoidAlgebra.mapDomainRingEquiv k (AddEquiv.addSubmonoidCongr monoid_normalCone_two))

end StepE6

end Singularity
