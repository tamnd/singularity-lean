/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LogDualBound
import Singularity.Charts.Proof.NearLiftPoint

/-!
# The chart constant bounds the log Jacobian at a near point

Let `C₁` and `C''` be monomial charts of `K` with `C''` dominating `C₁`, and `P : K → E` a
`k`-algebra map with `|P f - f| ≤ θ |f|` for some `θ < 1`. Let `Dr_a : E → Ω` be derivations
that restrict to the log duals `d''_a` of `C''` at the coordinates of `C''` and satisfy
`|Dr_a g| ε ≤ |g|` at `g = P ξ''_b - ξ''_b`, with `θ < ε`. Then the chart constant of `C₁` bounds
the log Jacobian of `C₁` at the point `P`, computed with the derivations `Dr`.

* `Charts.IsRegularLocalChart.derivation_map_eq_sum`: the chain rule
  `D (P f) = ∑_l P (n_l⁻¹ d_l f) D (P ξ_l)` along a `k`-algebra map `P`.
* `Charts.IsMonomialChart.logJacInf_le_absVal_det_map`: the bound above.

## The proofs

The chain rule is Lemma 13.3.6 for the derivation `D ∘ P` of `L` into `Ω`, an `L`-module
through `P`.

For the bound, the chain rule for `C''` writes the matrix `A a l = Dr_{e a}(P ξ_l) / P n_l` as
`B · P(M'')ᵀ`, where `M''` is the log Jacobian of `C₁` against `C''` and
`B a m = Dr_{e a}(P ξ''_{e m}) / P n''_{e m}`. Write `Dr_a(P ξ''_b)` as
`Dr_a(ξ''_b) + Dr_a(P ξ''_b - ξ''_b)`. The first term is `δ_{ab} n''_b`, and the second has absolute
value at most `(θ / ε) |n''_b|` since `|ξ''_b| ≤ |n''_b|`. As `|P n'' - n''| ≤ θ |n''|`, every
entry of `B - 1` has absolute value at most `η = max θ (θ / ε) < 1`, so `|det B - 1| ≤ η` and
`|det B| = 1`. Since `P` keeps absolute values, `|det A| = |det M''|`, which is at least the chart
constant of `C₁`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **The chain rule along a `k`-algebra map.** For a regular local chart `C` of `L`, a
`k`-algebra map `P : L → E` and a `k`-derivation `D : E → Ω`,
`D (P f) = ∑_l P (n_l⁻¹ d_l f) D (P ξ_l)`. -/
theorem IsRegularLocalChart.derivation_map_eq_sum {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsRegularLocalChart L C) {E : IntermediateField k (HahnSeries ℝ κ)}
    (P : L →ₐ[k] E) (D : Derivation k E (HahnSeries ℝ κ)) (f : L) :
    D (P f) = ∑ l, ((P ((normalizerIn hC l)⁻¹ * logDual hC l f) : E) : HahnSeries ℝ κ) *
      D (P (coordIn hC l)) := by
  classical
  -- `Ω` is an `L`-module through `P`; the instances are passed by hand, since `Ω` already
  -- carries its `L`-module structure as an extension of `L`.
  let φ : L →+* HahnSeries ℝ κ := E.val.toRingHom.comp (P : L →+* E)
  let δ := @Derivation.mk' k _ L _ _ (HahnSeries ℝ κ) _ _ (Module.compHom _ φ)
    ((D : E →ₗ[k] HahnSeries ℝ κ) ∘ₗ P.toLinearMap) fun a b => by
      show D (P (a * b)) = ((P a : E) : HahnSeries ℝ κ) * D (P b) +
        ((P b : E) : HahnSeries ℝ κ) * D (P a)
      rw [map_mul]
      exact D.leibniz (P a) (P b)
  exact @derivation_eq_sum_logDual k _ κ _ _ L C hC _ (HahnSeries ℝ κ) _ (Module.compHom _ φ) _
    (@IsScalarTower.mk k L (HahnSeries ℝ κ) _ (Module.compHom _ φ).toSMul _ fun c g x => by
      show ((P (c • g) : E) : HahnSeries ℝ κ) * x = c • (((P g : E) : HahnSeries ℝ κ) * x)
      rw [Algebra.smul_def c g, map_mul, P.commutes, Algebra.smul_def c (_ * x), ← mul_assoc]
      rfl) δ f

/-- **The chart constant bounds the log Jacobian at a near point.** Let `C''` be a monomial chart
of `K` dominating the monomial chart `C₁`, `e : C₁.Idx ≃ C''.Idx`, and `P : K → E` a `k`-algebra
map with `|P f - f| ≤ θ |f|`, `θ < 1`. Let `Dr_a : E → Ω` be derivations with
`Dr_a(ξ''_b) = δ_{ab} n''_b` and `|Dr_a(P ξ''_b - ξ''_b)| ε ≤ |P ξ''_b - ξ''_b|`, where `θ < ε`.
Then `logJacInf K C₁ ≤ |det (Dr_{e a}(P ξ_l) / P n_l)|`. -/
theorem IsMonomialChart.logJacInf_le_absVal_det_map {K E : IntermediateField k (HahnSeries ℝ κ)}
    (hKE : K ≤ E) {C₁ C'' : Chart k κ} (hC'' : IsMonomialChart K C'')
    (hd : C''.Dominates C₁) (e : C₁.Idx ≃ C''.Idx) (P : K →ₐ[k] E) {θ ε : ℝ≥0} (hθ : θ < 1)
    (hθε : θ < ε)
    (hP : ∀ f : K, absVal (((P f : E) : HahnSeries ℝ κ) - (f : HahnSeries ℝ κ)) ≤
      θ * absVal (f : HahnSeries ℝ κ))
    (Dr : C''.Idx → Derivation k E (HahnSeries ℝ κ))
    (hDr : ∀ a b, Dr a (IntermediateField.inclusion hKE (ofAmbient K (C''.coord b))) =
      if a = b then C''.normalizer b else 0)
    (hDrε : ∀ a b, absVal (Dr a (P (ofAmbient K (C''.coord b)) -
        IntermediateField.inclusion hKE (ofAmbient K (C''.coord b)))) * ε ≤
      absVal (((P (ofAmbient K (C''.coord b)) : E) : HahnSeries ℝ κ) - C''.coord b)) :
    Bridge.logJacInf K C₁ ≤ absVal (Matrix.of fun a l =>
      Dr (e a) (P (ofAmbient K (C₁.coord l))) /
        ((P (ofAmbient K (C₁.normalizer l)) : E) : HahnSeries ℝ κ)).det := by
  classical
  have hR := hC''.toIsRegularLocalChart
  simp only [ofAmbient_coord hR] at hDr hDrε
  set φ : K →+* HahnSeries ℝ κ := E.val.toRingHom.comp (P : K →+* E) with hφdef
  have hφ : ∀ f : K, φ f = ((P f : E) : HahnSeries ℝ κ) := fun _ => rfl
  -- `P` keeps absolute values
  have hφabs : ∀ f : K, absVal (φ f) = absVal (f : HahnSeries ℝ κ) := fun f => by
    by_cases hf : (f : HahnSeries ℝ κ) = 0
    · rw [show f = 0 from Subtype.ext hf, map_zero, IntermediateField.coe_zero]
    · exact Valuation.map_eq_of_sub_lt _ ((hP f).trans_lt
        (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hf)) hθ))
  have hε : 0 < ε := zero_le.trans_lt hθε
  set η : ℝ≥0 := max θ (θ / ε) with hηdef
  have hη : η < 1 := max_lt hθ ((div_lt_one hε).2 hθε)
  have hθη : θ ≤ η := le_max_left _ _
  have hεη : θ / ε ≤ η := le_max_right _ _
  -- the log Jacobian `M''` of `C₁` against `C''`
  set M'' : Matrix C₁.Idx C₁.Idx K := Matrix.of fun l m =>
    (ofAmbient K (C₁.normalizer l))⁻¹ * logDual hR (e m) (ofAmbient K (C₁.coord l)) with hM''
  have hinf : Bridge.logJacInf K C₁ ≤ absVal ((M''.det : K) : HahnSeries ℝ κ) :=
    csInf_le (OrderBot.bddBelow _) ⟨C'', e, M'', hC'', hd, isLogJacobianMatrix_logDual hR e, rfl⟩
  -- the matrix `B` is near `1`
  set B : Matrix C₁.Idx C₁.Idx (HahnSeries ℝ κ) := Matrix.of fun a m =>
    Dr (e a) (P (coordIn hR (e m))) / φ (normalizerIn hR (e m)) with hBdef
  have hBsub : ∀ a m, absVal (B a m - (1 : Matrix C₁.Idx C₁.Idx (HahnSeries ℝ κ)) a m) ≤ η :=
    fun a m => by
    have hn := hR.absVal_normalizer_pos (e m)
    have hφn : absVal (φ (normalizerIn hR (e m))) = absVal (C''.normalizer (e m)) :=
      hφabs _
    have hφn0 : φ (normalizerIn hR (e m)) ≠ 0 := (Valuation.ne_zero_iff _).1 (by
      rw [hφn]
      exact hn.ne')
    -- the error term `r = Dr_{e a}(P ξ'' - ξ'')`
    have hr : absVal (Dr (e a) (P (coordIn hR (e m)) -
        IntermediateField.inclusion hKE (coordIn hR (e m)))) ≤
        η * absVal (C''.normalizer (e m)) := by
      refine ((le_div_iff₀ hε).2 ((hDrε (e a) (e m)).trans ((hP _).trans
        (mul_le_mul_of_nonneg_left (hR.absVal_coord_le_normalizer (e m)) zero_le)))).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hεη zero_le
    have hnum : absVal (Dr (e a) (P (coordIn hR (e m))) -
        if a = m then φ (normalizerIn hR (e m)) else 0) ≤ η * absVal (C''.normalizer (e m)) := by
      rw [← sub_add_cancel (P (coordIn hR (e m))) (IntermediateField.inclusion hKE
        (coordIn hR (e m))), map_add]
      simp only [hDr, e.apply_eq_iff_eq]
      split_ifs
      · rw [show Dr (e a) (P (coordIn hR (e m)) - IntermediateField.inclusion hKE
            (coordIn hR (e m))) + C''.normalizer (e m) - φ (normalizerIn hR (e m)) =
            Dr (e a) (P (coordIn hR (e m)) - IntermediateField.inclusion hKE (coordIn hR (e m))) +
              -(φ (normalizerIn hR (e m)) - C''.normalizer (e m)) by ring]
        refine Valuation.map_add_le _ hr ?_
        rw [Valuation.map_neg]
        exact (hP _).trans (mul_le_mul_of_nonneg_right hθη zero_le)
      · rw [add_zero, sub_zero]
        exact hr
    rw [hBdef, Matrix.of_apply, Matrix.one_apply]
    have hdiv : Dr (e a) (P (coordIn hR (e m))) / φ (normalizerIn hR (e m)) -
        (if a = m then 1 else 0) = (Dr (e a) (P (coordIn hR (e m))) -
          if a = m then φ (normalizerIn hR (e m)) else 0) / φ (normalizerIn hR (e m)) := by
      split_ifs
      · rw [_root_.sub_div, div_self hφn0]
      · rw [sub_zero, sub_zero]
    rw [hdiv, map_div₀, hφn]
    exact (div_le_iff₀ hn).2 hnum
  have hone : ∀ a m, absVal ((1 : Matrix C₁.Idx C₁.Idx (HahnSeries ℝ κ)) a m) ≤ 1 := fun a m => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have hB1 : ∀ a m, absVal (B a m) ≤ 1 := fun a m => by
    rw [← sub_add_cancel (B a m) ((1 : Matrix C₁.Idx C₁.Idx (HahnSeries ℝ κ)) a m)]
    exact Valuation.map_add_le _ ((hBsub a m).trans hη.le) (hone a m)
  have hdetB : absVal B.det = 1 := by
    have h := absVal_det_sub_le hB1 hone hBsub
    rw [Matrix.det_one] at h
    rw [Valuation.map_eq_of_sub_lt _ (h.trans_lt (by rw [map_one]; exact hη)), map_one]
  -- the chain rule for `C''` factors the matrix as `B · P(M'')ᵀ`
  have hA : (Matrix.of fun a l => Dr (e a) (P (ofAmbient K (C₁.coord l))) /
      ((P (ofAmbient K (C₁.normalizer l)) : E) : HahnSeries ℝ κ)) =
      B * (φ.mapMatrix M'').transpose := by
    refine Matrix.ext fun a l => ?_
    rw [Matrix.of_apply, Matrix.mul_apply, hR.derivation_map_eq_sum P (Dr (e a)),
      ← Equiv.sum_comp e, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hBdef, Matrix.of_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      hM'', Matrix.of_apply, ← hφ, ← hφ, map_mul, map_mul, map_inv₀, map_inv₀]
    ring
  rw [hA, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, map_mul, hdetB, one_mul,
    hφabs]
  exact hinf

end Singularity.Charts
