/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.StepE6Control
import Singularity.Control.StepE6SecondBlowup
import Singularity.Control.ValueTransfer
import Singularity.Monomialization.Valuation.BlowupFunctionField
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.ToricNormalizedBlowup
import Singularity.Scheme.ToricPlaneBlowup

/-!
# Example 9.3.9 of Volume 10: the second step as one surface

Let `k` be a field, `J = (x², y³)` in `k[x, y]` and `p : X_{s'} ⟶ A²` the normalized blowup of `A²` along `J` (`Singularity.StepE6.isNormalizedBlowup_idealJ`). The second step of Example 9.3.9 is the normalized blowup `q : X₂ ⟶ X_{s'}` along `(x, y) 𝒪_{X_{s'}}`. This file glues the charts of `Control/StepE6SecondBlowup.lean` into one surface: `X₂` is the toric surface `X_Σ` of the fan `Σ` with rays `(1, 0)`, `(3, 2)`, `(1, 1)`, `(0, 1)`, over `A²` (`Singularity.StepE6.exists_iso_secondFan`), and such a `q` exists (`Singularity.StepE6.exists_isNormalizedBlowup_idealXY`). On the cone surface `U_{σ₂}` alone, the blowup along `(x, y)` is the toric surface of the subdivision of `σ₂` into `τ₁` and `τ₂` (`Singularity.StepE6.blowupIsoTwo`), whose charts are those of `Singularity.StepE6.xChartEquivTwo` and `Singularity.StepE6.yChartEquivTwo`.

## The proof

* `J (x, y) = (x³, x² y, x y³, y⁴)` (`Singularity.StepE6.idealJ_mul_idealXY`). By Proposition 6.4.6(2), the toric morphism `X_Σ → A²` of its normal fan `Σ` is the normalized blowup of `A²` along `J (x, y)` (`Singularity.StepE6.isNormalizedBlowup_toricMorphism_secondFan`).
* The cones of `Σ` at `x³`, `x² y` and `y⁴` are `{u ≥ 0 : u_0 ≤ u_1}`, `{u ≥ 0 : u_1 ≤ u_0, 2 u_0 ≤ 3 u_1}` and `{u ≥ 0 : 3 u_1 ≤ 2 u_0}`, with the monoids `S_{τ₂}`, `S_{τ₁}` and `S_{σ₁}` (`Singularity.StepE6.monoid_normalCone_prodExp_zero`, `Singularity.StepE6.monoid_normalCone_prodExp_one`, `Singularity.StepE6.monoid_normalCone_prodExp_three`), and the cone at `x y³` is `{0}` (`Singularity.StepE6.normalCone_prodExp_two`). So `Σ` has the rays `(1, 0)`, `(3, 2)`, `(1, 1)`, `(0, 1)`.
* By Proposition 6.2.5(3), `Bl^ν_{(x, y) 𝒪_{X_{s'}}} X_{s'} ≅ Bl^ν_{J (x, y)} A²` over `A²` (`Singularity.IsNormalizedBlowup.exists_iso_comp`). The supports of `J` and `(x, y)` are nowhere dense, as the ideals are nonzero.
* `X_{s'}` is integral, Noetherian and of finite type over `k`, so the normalized blowup along `(x, y) 𝒪_{X_{s'}}` exists by Theorem 6.2.4.
* On `U_{σ₂}`, every power of `(x, y)` is integrally closed (`Singularity.StepE6.integralClosurePow_idealXYTwo`), so Step 3 of Proposition 6.4.6(2) glues the charts of the blowup (`Singularity.Toric.blowupMonomialIdealIso`).

## Main results

* `Singularity.StepE6.exists_iso_secondFan`: the normalized blowup of `X_{s'}` along `(x, y)` is `X_Σ` over `A²`.
* `Singularity.StepE6.exists_isNormalizedBlowup_idealXY`: it exists.
* `Singularity.StepE6.blowupIsoTwo`, `Singularity.StepE6.blowupIsoTwo_hom_toricMorphism`: the blowup of `U_{σ₂}` along `(x, y)` is the toric surface of the subdivided cone, over `U_{σ₂}`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace StepE6

open Toric AddMonoidAlgebra

variable (k : Type u) [Field k]

/-- **Example 9.3.9 of Volume 10**, the second step on the cone surface: the blowup of `U_{σ₂}` along `(x, y)` is the toric surface of the fan of the faces of the cones of `(x, y)` in `σ₂`, which have the monoids `S_{τ₂}` and `S_{τ₁}` (`Singularity.StepE6.monoid_normalCone_xyExpTwo_zero`, `Singularity.StepE6.monoid_normalCone_xyExpTwo_one`). The charts at `x` and `y` glue along the chart of their common face, by Step 3 of Proposition 6.4.6(2). -/
noncomputable def blowupIsoTwo :
    Algebra.blowupScheme (idealXYTwo k) ≅
      (monomialIdealFan isToricCone_sigmaTwo xyExpTwo).toricVariety k :=
  blowupMonomialIdealIso k isToricCone_sigmaTwo xyExpTwo (integralClosurePow_idealXYTwo k)

/-- **Example 9.3.9 of Volume 10**: under `Singularity.StepE6.blowupIsoTwo`, the blowup of `U_{σ₂}` along `(x, y)` is the toric morphism to `U_{σ₂}`. -/
theorem blowupIsoTwo_hom_toricMorphism :
    (blowupIsoTwo k).hom ≫ (monomialIdealFan isToricCone_sigmaTwo xyExpTwo).toricMorphism k
        sigmaTwo (monomialIdealFan_le isToricCone_sigmaTwo xyExpTwo) =
      Algebra.blowupSchemeToSpec (idealXYTwo k) :=
  blowupMonomialIdealIso_hom_toricMorphism k isToricCone_sigmaTwo xyExpTwo
    (integralClosurePow_idealXYTwo k)

/-- The exponents `(3, 0)`, `(2, 1)`, `(1, 3)` and `(0, 4)` of the generators `x³`, `x² y`, `x y³` and `y⁴` of `J (x, y)`. -/
def prodExp : Fin 4 → monoid (cone planeBasis) :=
  ![⟨![3, 0], mem_monoid_planeBasis.2 (by simp)⟩, ⟨![2, 1], mem_monoid_planeBasis.2 (by simp)⟩,
    ⟨![1, 3], mem_monoid_planeBasis.2 (by simp)⟩, ⟨![0, 4], mem_monoid_planeBasis.2 (by simp)⟩]

theorem idealXY_ne_bot : idealXY k ≠ ⊥ :=
  (Submodule.ne_bot_iff _).2 ⟨_, Ideal.subset_span ⟨0, rfl⟩, by simp⟩

/-- **Example 9.3.9 of Volume 10**: `J (x, y) = (x², y³)(x, y) = (x³, x² y, x y³, y⁴)`. -/
theorem idealJ_mul_idealXY : idealJ k * idealXY k = monomialIdeal k prodExp := by
  refine le_antisymm ((Ideal.span_mul_span _ _).trans_le (Ideal.span_le.2 ?_))
    (Ideal.span_le.2 ?_)
  · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, single_mul_single, mul_one]
    refine Ideal.subset_span ⟨![![0, 1], ![2, 3]] i j, congrArg (single · (1 : k)) ?_⟩
    refine Subtype.ext (funext fun t => ?_)
    fin_cases i <;> fin_cases j <;> fin_cases t <;> simp [prodExp, stepExp, xyExp]
  · rintro _ ⟨l, rfl⟩
    obtain ⟨i, j, h⟩ : ∃ i j, prodExp l = stepExp i + xyExp j := by
      fin_cases l
      exacts [⟨0, 0, Subtype.ext (funext fun t => by fin_cases t <;> simp [prodExp, stepExp, xyExp])⟩,
        ⟨0, 1, Subtype.ext (funext fun t => by fin_cases t <;> simp [prodExp, stepExp, xyExp])⟩,
        ⟨1, 0, Subtype.ext (funext fun t => by fin_cases t <;> simp [prodExp, stepExp, xyExp])⟩,
        ⟨1, 1, Subtype.ext (funext fun t => by fin_cases t <;> simp [prodExp, stepExp, xyExp])⟩]
    dsimp only
    rw [SetLike.mem_coe, h, show single (stepExp i + xyExp j) (1 : k) =
      single (stepExp i) 1 * single (xyExp j) 1 by rw [single_mul_single, mul_one]]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (Ideal.subset_span ⟨j, rfl⟩)

/-- The cone of the normal fan of `J (x, y)` at `x³` is `{u ≥ 0 : u_0 ≤ u_1}`. -/
theorem mem_normalCone_prodExp_zero {u : Fin 2 → ℝ} :
    u ∈ normalCone (cone planeBasis) (fun i => (prodExp i : Fin 2 → ℤ)) 0 ↔
      0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 ≤ u 1 := by
  rw [mem_normalCone]
  constructor
  · rintro ⟨hu, h⟩
    obtain ⟨h0, h1⟩ := nonneg_of_mem_cone_planeBasis hu
    have h2 := h 1
    simp [prodExp, toReal, dotProduct, Fin.sum_univ_two] at h2
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨mem_cone_planeBasis h0 h1, fun i => ?_⟩
    fin_cases i <;> simp [prodExp, toReal, dotProduct, Fin.sum_univ_two] <;> linarith

/-- The cone of the normal fan of `J (x, y)` at `x² y` is `{u ≥ 0 : u_1 ≤ u_0, 2 u_0 ≤ 3 u_1}`. -/
theorem mem_normalCone_prodExp_one {u : Fin 2 → ℝ} :
    u ∈ normalCone (cone planeBasis) (fun i => (prodExp i : Fin 2 → ℤ)) 1 ↔
      0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 1 ≤ u 0 ∧ 2 * u 0 ≤ 3 * u 1 := by
  rw [mem_normalCone]
  constructor
  · rintro ⟨hu, h⟩
    obtain ⟨h0, h1⟩ := nonneg_of_mem_cone_planeBasis hu
    have ha := h 0
    have hb := h 3
    simp [prodExp, toReal, dotProduct, Fin.sum_univ_two] at ha hb
    exact ⟨h0, h1, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h, h'⟩
    refine ⟨mem_cone_planeBasis h0 h1, fun i => ?_⟩
    fin_cases i <;> simp [prodExp, toReal, dotProduct, Fin.sum_univ_two] <;> linarith

/-- The cone of the normal fan of `J (x, y)` at `x y³` is `{0}`: there `2 u_1 ≤ u_0` and `u_0 ≤ u_1`. -/
theorem normalCone_prodExp_two :
    normalCone (cone planeBasis) (fun i => (prodExp i : Fin 2 → ℤ)) 2 = ⊥ := by
  refine eq_bot_iff.2 fun u hu => ?_
  obtain ⟨hu, h⟩ := mem_normalCone.1 hu
  obtain ⟨h0, h1⟩ := nonneg_of_mem_cone_planeBasis hu
  have ha := h 1
  have hb := h 3
  simp [prodExp, toReal, dotProduct, Fin.sum_univ_two] at ha hb
  rw [Submodule.mem_bot]
  funext t
  fin_cases t <;> simp <;> linarith

/-- The cone of the normal fan of `J (x, y)` at `y⁴` is the cone of `J̄` at `y³`, `{u ≥ 0 : 3 u_1 ≤ 2 u_0}`. -/
theorem normalCone_prodExp_three :
    normalCone (cone planeBasis) (fun i => (prodExp i : Fin 2 → ℤ)) 3 =
      normalCone (cone planeBasis) (fun i => (closureExp i : Fin 2 → ℤ)) 2 := by
  ext u
  rw [mem_normalCone_two, mem_normalCone]
  constructor
  · rintro ⟨hu, h⟩
    obtain ⟨h0, h1⟩ := nonneg_of_mem_cone_planeBasis hu
    have h2 := h 1
    simp [prodExp, toReal, dotProduct, Fin.sum_univ_two] at h2
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨mem_cone_planeBasis h0 h1, fun i => ?_⟩
    fin_cases i <;> simp [prodExp, toReal, dotProduct, Fin.sum_univ_two] <;> linarith

/-- The monoid of the cone of `J (x, y)` at `x³` is `S_{τ₂}`: the values at `(1, 1)` and `(0, 1)` are `m_0 + m_1` and `m_1`, and `m(u) = (m_0 + m_1) u_0 + m_1 (u_1 - u_0)`. -/
theorem monoid_normalCone_prodExp_zero :
    monoid (normalCone (cone planeBasis) (fun i => (prodExp i : Fin 2 → ℤ)) 0) = monoid tauTwo := by
  ext m
  rw [mem_monoid_tauTwo]
  constructor
  · intro hm
    have ha := hm (toReal ![1, 1]) (mem_normalCone_prodExp_zero.2 (by simp [toReal]))
    have hb := hm (toReal ![0, 1]) (mem_normalCone_prodExp_zero.2 (by simp [toReal]))
    simp only [toReal, dotProduct, Fin.sum_univ_two] at ha hb
    norm_num at ha hb
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  · rintro ⟨h01, h1⟩ u hu
    obtain ⟨hu0, -, hle⟩ := mem_normalCone_prodExp_zero.1 hu
    have h01' : (0 : ℝ) ≤ m 0 + m 1 := by exact_mod_cast h01
    have h1' : (0 : ℝ) ≤ m 1 := by exact_mod_cast h1
    simp only [toReal, dotProduct, Fin.sum_univ_two]
    nlinarith [mul_nonneg h01' hu0, mul_nonneg h1' (sub_nonneg.2 hle)]

/-- The monoid of the cone of `J (x, y)` at `x² y` is `S_{τ₁}`: the values at `(3, 2)` and `(1, 1)` are `3 m_0 + 2 m_1` and `m_0 + m_1`, and `m(u) = (u_0 - u_1)(3 m_0 + 2 m_1) + (3 u_1 - 2 u_0)(m_0 + m_1)`. -/
theorem monoid_normalCone_prodExp_one :
    monoid (normalCone (cone planeBasis) (fun i => (prodExp i : Fin 2 → ℤ)) 1) = monoid tauOne := by
  ext m
  rw [mem_monoid_tauOne]
  constructor
  · intro hm
    have ha := hm (toReal ![3, 2]) (mem_normalCone_prodExp_one.2 (by norm_num [toReal]))
    have hb := hm (toReal ![1, 1]) (mem_normalCone_prodExp_one.2 (by norm_num [toReal]))
    simp only [toReal, dotProduct, Fin.sum_univ_two] at ha hb
    norm_num at ha hb
    exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ 3 * m 0 + 2 * m 1),
      by exact_mod_cast (by linarith : (0 : ℝ) ≤ m 0 + m 1)⟩
  · rintro ⟨h32, h01⟩ u hu
    obtain ⟨-, -, hle, hle'⟩ := mem_normalCone_prodExp_one.1 hu
    have h32' : (0 : ℝ) ≤ 3 * m 0 + 2 * m 1 := by exact_mod_cast h32
    have h01' : (0 : ℝ) ≤ m 0 + m 1 := by exact_mod_cast h01
    simp only [toReal, dotProduct, Fin.sum_univ_two]
    nlinarith [mul_nonneg h32' (sub_nonneg.2 hle),
      mul_nonneg h01' (by linarith : (0 : ℝ) ≤ 3 * u 1 - 2 * u 0)]

/-- The monoid of the cone of `J (x, y)` at `y⁴` is `S_{σ₁}`. -/
theorem monoid_normalCone_prodExp_three :
    monoid (normalCone (cone planeBasis) (fun i => (prodExp i : Fin 2 → ℤ)) 3) =
      monoid sigmaOne := by
  rw [normalCone_prodExp_three, monoid_normalCone_two]

/-- The fan `Σ` of the second step of Example 9.3.9: the normal fan of `J (x, y)` in `ℝ²_{≥0}`, with the rays `(1, 0)`, `(3, 2)`, `(1, 1)`, `(0, 1)`. -/
abbrev secondFan : Fan 2 :=
  monomialIdealFan isToricCone_cone_planeBasis prodExp

/-- **Example 9.3.9 of Volume 10**: the toric morphism `X_Σ → A²` is the normalized blowup of `A²` along `J (x, y)`, by Proposition 6.4.6(2). -/
theorem isNormalizedBlowup_toricMorphism_secondFan :
    IsNormalizedBlowup (secondFan.toricMorphism k (cone planeBasis)
        (monomialIdealFan_le isToricCone_cone_planeBasis prodExp))
      (Algebra.specIdealSheaf (idealJ k) * Algebra.specIdealSheaf (idealXY k)) := by
  rw [show Algebra.specIdealSheaf (idealJ k) * Algebra.specIdealSheaf (idealXY k) =
      Algebra.specIdealSheaf (idealJ k * idealXY k) by
    simp only [Algebra.specIdealSheaf, Ideal.map_mul,
      ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply, map_mul], idealJ_mul_idealXY]
  exact isNormalizedBlowup_toricMorphism_monomialIdeal k isToricCone_cone_planeBasis prodExp _ rfl _

/-- **Example 9.3.9 of Volume 10**, the second step as one surface. Let `p : X_{s'} ⟶ A²` be the blowup along `J̄ = (x², x y², y³)`, the normalized blowup along `J = (x², y³)`, and `q : X₂ ⟶ X_{s'}` the normalized blowup along `(x, y) 𝒪_{X_{s'}}`. Then `X₂` is the toric surface `X_Σ` of the fan with rays `(1, 0)`, `(3, 2)`, `(1, 1)`, `(0, 1)`, over `A²`. Both are normalized blowups of `A²` along `J (x, y)`, by Proposition 6.2.5(3) and Proposition 6.4.6(2). -/
theorem exists_iso_secondFan {X₂ : Scheme.{u}} {q : X₂ ⟶ Algebra.blowupScheme (idealJBar k)}
    (hq : IsNormalizedBlowup q ((Algebra.specIdealSheaf (idealXY k)).comap
      (Algebra.blowupSchemeToSpec (idealJBar k)))) :
    ∃ e : X₂ ≅ secondFan.toricVariety k,
      e.hom ≫ secondFan.toricMorphism k (cone planeBasis)
          (monomialIdealFan_le isToricCone_cone_planeBasis prodExp) =
        q ≫ Algebra.blowupSchemeToSpec (idealJBar k) := by
  have : IsNoetherianRing (toricRing k (cone planeBasis)) := isNoetherianRing_toricRing k ⟨_, rfl⟩
  exact (isNormalizedBlowup_idealJ k).exists_iso_comp
    (Algebra.isNowhereDense_support_specIdealSheaf (idealJ_ne_bot k))
    (Algebra.isNowhereDense_support_specIdealSheaf (idealXY_ne_bot k)) hq
    (isNormalizedBlowup_toricMorphism_secondFan k)

/-- **Example 9.3.9 of Volume 10**: the second step exists, the normalized blowup of `X_{s'}` along `(x, y) 𝒪_{X_{s'}}`, by Theorem 6.2.4. The surface `X_{s'}` is integral, Noetherian and of finite type over `k`. -/
theorem exists_isNormalizedBlowup_idealXY :
    ∃ (X₂ : Scheme.{u}) (q : X₂ ⟶ Algebra.blowupScheme (idealJBar k)),
      IsNormalizedBlowup q ((Algebra.specIdealSheaf (idealXY k)).comap
        (Algebra.blowupSchemeToSpec (idealJBar k))) := by
  have : IsNoetherianRing (toricRing k (cone planeBasis)) := isNoetherianRing_toricRing k ⟨_, rfl⟩
  have hp := isNormalizedBlowup_idealJ k
  have := hp.isNoetherian
  have := hp.isProper
  have := Monomialization.isIntegral_blowupScheme
    (ne_bot_of_le_ne_bot (idealJ_ne_bot k) (idealJ_le_idealJBar k))
  exact exists_isNormalizedBlowup _ (Algebra.blowupSchemeToSpec (idealJBar k) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (toricRing k (cone planeBasis))))) _
    (hp.isNowhereDense_support_comap
      (Algebra.isNowhereDense_support_specIdealSheaf (idealXY_ne_bot k)))

end StepE6

end Singularity
