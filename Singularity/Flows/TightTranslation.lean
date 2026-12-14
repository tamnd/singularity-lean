/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.CorankOneInvariants

/-!
# A tight translation

This file proves Example 18.5.1 of Volume 10. Let `K = k(x)` with `v = ord_x`, `|x| = e^{-1}`, and let `τ(g)(t) = g(x + t)` be the translation of Example 18.1.1. Its radius is `|x|`, and the radius is attained: `|τ_1 x| |x| = |x|`. So (F1) fails at `|x|`, and `τ` is not an approximate flow of any radius.

As in `Singularity/Flows/CorankOne.lean`, `k(x)` embeds in the Hahn field `Ω = κ((x^ℝ))` through Laurent series (`Singularity.CorankOne.embed`), and `v` is the absolute value `|f| = e^{-ord f}` of `Ω` restricted to `k(x)` (`Singularity.TightTranslation.xValuation`). The book bounds `τ_m` on polynomials and passes to quotients by multiplicativity of the Gauss norm. Here the bound comes from `Singularity.RatFuncTranslation.translation_lt`, for `κ` algebraically closed: every root in `Ω` of a nonzero polynomial over `k` is a constant `c ∈ κ` (`Singularity.TightTranslation.exists_eq_C_of_mem_roots`), at distance `|x - c| ≥ |x|` from `x`, so `|τ_m g| ρ^m < |g|` for every `ρ < |x|`, and the radius is at least `|x|`. The book takes `k` perfect; the proof does not use it.

## Main definitions

* `Singularity.TightTranslation.xValuation`: the valuation `ord_x` of `k(x)`, with `|x| = e^{-1}`.

## Main results

* `Singularity.TightTranslation.radius_translation`: Example 18.5.1, the radius of `τ` is `|x|`.
* `Singularity.TightTranslation.isIsometricAt_translation`: `|τ_m g| |x|^m ≤ |g|` for all `g` and `m`.
* `Singularity.TightTranslation.translation_coeff_one_x`: the radius is attained, `|τ_1 x| |x| = |x|`.
* `Singularity.TightTranslation.not_isApproximateFlow`: Example 18.5.1, `τ` is not an approximate flow of any radius.
-/

open Polynomial HahnSeries NNReal

namespace Singularity

namespace TightTranslation

open Charts CorankOne RatFuncTranslation

variable (κ : Type*) [Field κ] {k : Type*} [Field k] [Algebra k κ]

/-- The constants `k → Ω`. -/
noncomputable def constEmbed : k →+* HahnSeries ℝ κ :=
  (embed (k := k) κ).comp (algebraMap k (RatFunc k))

theorem constEmbed_eq : constEmbed (k := k) κ = HahnSeries.C.comp (algebraMap k κ) :=
  RingHom.ext fun a => by
    rw [constEmbed, RingHom.comp_apply, embed_algebraMap, RingHom.comp_apply, HahnSeries.C_apply]

theorem embed_comp_algebraMap : (embed (k := k) κ).comp (algebraMap k[X] (RatFunc k)) =
    eval₂RingHom (constEmbed κ) (single 1 1) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, constEmbed, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply k k[X] (RatFunc k), Polynomial.algebraMap_eq]
  · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, RatFunc.algebraMap_X, embed_X]

/-- `x` is transcendental over `k`. -/
theorem eval₂_ne_zero {P : k[X]} (hP : P ≠ 0) : eval₂ (constEmbed κ) (single 1 1) P ≠ 0 := by
  rw [← coe_eval₂RingHom, ← embed_comp_algebraMap, RingHom.comp_apply, _root_.map_ne_zero,
    _root_.map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))]
  exact hP

theorem ev_eq_embed :
    ev (constEmbed κ) (single 1 1) (fun _ hP => eval₂_ne_zero κ hP) = embed (k := k) κ :=
  IsLocalization.ringHom_ext (nonZeroDivisors k[X]) <| by
    rw [embed_comp_algebraMap]
    exact RingHom.ext fun P =>
      ev_algebraMap (constEmbed κ) (single 1 1) (fun _ hP => eval₂_ne_zero κ hP) P

/-- Example 18.5.1: the valuation `ord_x` of `k(x)`, with `|x| = e^{-1}`. -/
noncomputable def xValuation : Valuation (RatFunc k) ℝ≥0 :=
  absVal.comap (embed (k := k) κ)

theorem xValuation_apply (g : RatFunc k) : xValuation κ g = absVal (embed κ g) :=
  rfl

theorem xValuation_eq :
    xValuation (k := k) κ =
      absVal.comap (ev (constEmbed κ) (single 1 1) fun _ hP => eval₂_ne_zero κ hP) := by
  rw [ev_eq_embed]
  rfl

/-- Every root in `Ω` of a polynomial over `k` is a constant, for `κ` algebraically closed. -/
theorem exists_eq_C_of_mem_roots [IsAlgClosed κ] {P : k[X]} {α : HahnSeries ℝ κ}
    (hα : α ∈ (P.map (constEmbed κ)).roots) : ∃ c : κ, α = HahnSeries.C c := by
  rw [constEmbed_eq, ← Polynomial.map_map,
    (IsAlgClosed.splits _).roots_map_of_injective HahnSeries.C_injective] at hα
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hα
  exact ⟨c, rfl⟩

theorem absVal_x : absVal (single 1 (1 : κ)) = (Real.exp (-1)).toNNReal := by
  rw [absVal_of_ne_zero (single_ne_zero one_ne_zero), order_single one_ne_zero]

theorem absVal_x_lt_one : absVal (single 1 (1 : κ)) < 1 := by
  rw [absVal_x, Real.toNNReal_lt_one]
  exact Real.exp_lt_one_iff.2 (by norm_num)

/-- A constant is at distance at least `|x|` from `x`. -/
theorem absVal_x_le_sub_C (c : κ) :
    absVal (single 1 (1 : κ)) ≤ absVal (single 1 (1 : κ) - HahnSeries.C c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, sub_zero]
  · have h1 : absVal (HahnSeries.C c : HahnSeries ℝ κ) = 1 := absVal_C hc
    have hlt : absVal (single 1 (1 : κ)) < absVal (HahnSeries.C c : HahnSeries ℝ κ) := by
      rw [h1]
      exact absVal_x_lt_one κ
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, h1]
    exact (absVal_x_lt_one κ).le

/-- `τ_1 x = 1`. -/
theorem translation_coeff_one_x :
    translation.coeff 1 (algebraMap k[X] (RatFunc k) X) = 1 := by
  rw [translation_coeff_algebraMap, hasseDeriv_one, derivative_X, map_one]

theorem xValuation_x : xValuation κ (algebraMap k[X] (RatFunc k) X) = absVal (single 1 (1 : κ)) := by
  rw [xValuation_apply, RatFunc.algebraMap_X, embed_X]

variable [IsAlgClosed κ]

/-- For `ρ < |x|`, `|τ_m g| ρ^m < |g|` for `g ≠ 0` and `m ≥ 1`. -/
theorem translation_lt_of_lt {ρ : ℝ≥0} (hρ : ρ < absVal (single 1 (1 : κ))) {g : RatFunc k}
    (hg : g ≠ 0) {m : ℕ} (hm : 0 < m) :
    xValuation κ (translation.coeff m g) * ρ ^ m < xValuation κ g := by
  rw [xValuation_eq, Valuation.comap_apply, Valuation.comap_apply]
  refine translation_lt (hy := fun _ hP => eval₂_ne_zero κ hP) (fun P _ α hα => ?_) hg hm
  obtain ⟨c, rfl⟩ := exists_eq_C_of_mem_roots κ hα
  exact hρ.trans_le (absVal_x_le_sub_C κ c)

theorem isIsometricAt_of_lt {ρ : ℝ≥0} (hρ : ρ < absVal (single 1 (1 : κ))) :
    (translation (F := k)).IsIsometricAt (xValuation κ) ρ := fun g m => by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, mul_one, HasseSchmidtMap.coeff_zero_apply]
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero, map_zero, zero_mul]
  · exact (translation_lt_of_lt κ hρ hg hm).le

/-- Example 18.5.1: the radius of the translation `τ` is `|x|`. -/
theorem radius_translation :
    (translation (F := k)).radius (xValuation κ) = absVal (single 1 (1 : κ)) := by
  refine le_antisymm (HasseSchmidtMap.radius_le fun Λ _ h => ?_)
    (ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr =>
      HasseSchmidtMap.le_radius (isIsometricAt_of_lt κ (ENNReal.coe_lt_coe.1 hr)))
  have h1 := h (algebraMap k[X] (RatFunc k) X) 1
  rw [translation_coeff_one_x, map_one, one_mul, pow_one, xValuation_x] at h1
  exact ENNReal.coe_le_coe.2 h1

/-- Example 18.5.1: `|τ_m g| |x|^m ≤ |g|` for all `g` and `m`. -/
theorem isIsometricAt_translation :
    (translation (F := k)).IsIsometricAt (xValuation κ) (absVal (single 1 (1 : κ))) :=
  HasseSchmidtMap.isIsometricAt_of_le_radius
    ((absVal.pos_iff).2 (single_ne_zero one_ne_zero)) (radius_translation κ).ge

/-- Example 18.5.1: the translation is not an approximate flow of any radius, since its radius `|x|` is attained at `g = x`, `m = 1`, so (F1) fails at `|x|`. -/
theorem not_isApproximateFlow (Λ : ℝ≥0) :
    ¬ IsApproximateFlow (xValuation κ) (translation (F := k)).toRingHom Λ := fun h => by
  have hr : (translation (F := k)).radius (xValuation κ) = Λ := h.radius_eq
  rw [radius_translation, ENNReal.coe_inj] at hr
  have h1 := h.lt (algebraMap k[X] (RatFunc k) X)
    ((_root_.map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 X_ne_zero) 1 one_pos
  rw [← HasseSchmidtMap.coeff_apply, translation_coeff_one_x, map_one, one_mul, pow_one,
    xValuation_x, hr] at h1
  exact lt_irrefl _ h1

end TightTranslation

end Singularity
