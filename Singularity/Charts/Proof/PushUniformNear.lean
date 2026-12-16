/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaPushFull
import Singularity.Charts.Tower.IsometricBall

/-!
# Close points of a push are uniformly near

Row 4 of route R1 for Statement C pushes a full field `K` along a parameter `u` by a
`k`-embedding `Q : K(u) → Ω`, and compares a point `π` of the ring of a monomial chart `C₁` of `K`
with a second embedding `Q′ : K(u) → Ω` that has the absolute values of `Q`. If `π` is close to
`Q′` (`|π f - Q′ f| < 1` on the ring, `|π ξ_l - Q′ ξ_l| ≤ θ |n_l|` on the coordinates, with
`θ < logJacInf K C₁ ^ 4`), then `π` is uniformly near `Q′`: one `θ′ < 1` gives
`|π f - Q′ f| ≤ θ′ |Q′ f|` on the whole ring of `C₁`.

## Main results

* `Charts.closeImpliesUniformlyNear_of`: close points of a push are uniformly near.

## The proof

Put `J = logJacInf K C₁`, so `0 < J ≤ 1`. The pushed chart `Cu` of `C₁` is a regular local chart
of the image `Q(K(u))` (`Charts.isRegularLocalChart_pushChart`), and the image is full
(`Charts.isFull_fieldRange_of_push`). The reference chart of the push
(`Charts.exists_pushRefChart`) refines to a monomial chart `R₁` of the image with chart constant
`ε₁ > sqrt (θ / J)` (`Bridge.exists_dominates_lt_logJacInf`). The Jacobian bound at `R₁` gives a
logarithmic Jacobian `M` of `Cu` against `R₁` with `J ≤ D = |det M|`. The point `π` extends to a
point `π₀` of the ring of `Cu` (`Charts.exists_pushChart_point`), close to the isometric embedding
`P = Q′ ∘ Q⁻¹` of the image. The ball lemma (`Charts.exists_lift_of_dominates_of_isometric`, with
`δ = θ < D²` and `θ < ε₁² D`) lifts `π₀` to the ring of `R₁` with
`|π′ f - P f| ε₁ D ≤ θ |f|`. At `f = Q g` this reads `|π g - Q′ g| ≤ θ / (ε₁ D) |Q′ g|`, and
`θ / (ε₁ D) < 1`.

This file is part of the row 4 port of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Close points of a push are uniformly near.** Let `K` have local monomialization, `C₁` a
monomial chart of `K` whose ring lies in that of the regular local chart `C₃`, with monomials of
`C₁` monomials of `C₃`, and `θ < logJacInf K C₁ ^ 4`. Let `Q : K(u) → Ω` fix `u`, keep `|·|` on the
monomials of `C₃`, have the series shape of `Charts.IsPushSeries`, map the ring of `C₃` into the
closed unit ball and its maximal ideal into the open one, and satisfy the Jacobian bound, with
`|u| < 1` and `Q(K(u))` with local monomialization. Let `Q′ : K(u) → Ω` have the absolute values
of `Q`, and let `π` be a point of the ring of `C₁` with `|π f - Q′ f| < 1` and
`|π ξ_l - Q′ ξ_l| ≤ θ |n_l|` on the coordinates. Then one `θ′ < 1` gives
`|π f - Q′ f| ≤ θ′ |Q′ f|` on the ring of `C₁`.

The ball lemma and the fullness of the image, which the first draft of this statement took as
hypotheses, are the theorems `Charts.exists_lift_of_dominates_of_isometric` and
`Charts.isFull_fieldRange_of_push`. -/
theorem closeImpliesUniformlyNear_of {K F : IntermediateField k (HahnSeries ℝ κ)}
    {C₁ C₃ : Chart k κ} {u : HahnSeries ℝ κ}
    {θ : ℝ≥0} {Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ}
    (hLM : HasLM K) (hC₁ : IsMonomialChart K C₁) (hC₃ : IsRegularLocalChart K C₃)
    (hθ : θ < Bridge.logJacInf K C₁ ^ 4)
    (h13 : (C₁.ring : Set (HahnSeries ℝ κ)) ⊆ C₃.ring)
    (hmon : ∀ f, IsMonomial C₁ f → IsMonomial C₃ f)
    (hQu : Q (adjoinParam K u) = u)
    (hR2 : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring → IsMonomial C₃ f →
      absVal (Q f) = absVal (f : HahnSeries ℝ κ))
    (hpush : ∃ (e : ℕ) (σ : Fin e → HahnSeries ℝ κ) (r t θ₀ : ℝ≥0)
      (P₀ : K →ₐ[k] HahnSeries ℝ κ), IsPushSeries K F C₃ u Q σ r t θ₀ P₀)
    (hcen : ∀ f : adjoinTuple K ![u], (f : HahnSeries ℝ κ) ∈ C₃.ring →
      absVal (Q f) ≤ 1 ∧ (absVal (f : HahnSeries ℝ κ) < 1 → absVal (Q f) < 1))
    (hu1 : absVal u < 1) (hLMQ : HasLM Q.fieldRange)
    (hPJB : PushedJacobianBound K F C₁ C₃ u Q)
    (Q' : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) (hQ' : ∀ f, absVal (Q' f) = absVal (Q f))
    (π : C₁.ring →ₐ[k] HahnSeries ℝ κ)
    (hπ : ∀ (f : C₁.ring) (g : adjoinTuple K ![u]), (g : HahnSeries ℝ κ) = f →
      absVal (π f - Q' g) < 1)
    (hπξ : ∀ l (f : C₁.ring) (g : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C₁.coord l →
      (g : HahnSeries ℝ κ) = f → absVal (π f - Q' g) ≤ θ * absVal (C₁.normalizer l)) :
    ∃ θ' : ℝ≥0, θ' < 1 ∧ ∀ (f : C₁.ring) (g : adjoinTuple K ![u]), (g : HahnSeries ℝ κ) = f →
      absVal (π f - Q' g) ≤ θ' * absVal (Q' g) := by
  classical
  have hC₁R := hC₁.toIsRegularLocalChart
  -- the chart constant `J` of `C₁`
  set J := Bridge.logJacInf K C₁ with hJdef
  have hJpos : 0 < J := pos_iff_ne_zero.2 fun h0 => by simp [h0] at hθ
  have hJ1 : J ≤ 1 := csInf_le (OrderBot.bddBelow _) (Bridge.one_mem_logJacInf_set hC₁)
  -- the pushed chart and the fullness of the image
  have hu : Transcendental K u := by
    obtain ⟨_, _, _, _, _, _, hPS⟩ := hpush
    exact hPS.transcendental
  have hv := absVal_push_of_mem_ring hC₁R h13 hmon hR2 hcen
  have hCu := isRegularLocalChart_pushChart hC₁R hv hQu hu hu1
  have hfull : IsFull Q.fieldRange := isFull_fieldRange_of_push K F C₁ C₃ u Q hLM hC₁ hC₃ hJpos
    h13 hmon hQu hR2 hpush hcen hu1 hLMQ hPJB
  -- a monomial chart `R₁` of the image with a large chart constant
  have hθJ : θ / J < 1 := by
    rw [div_lt_one hJpos]
    exact hθ.trans_le (pow_le_of_le_one zero_le hJ1 (by norm_num))
  have ht : NNReal.sqrt (θ / J) < 1 := by
    rw [← NNReal.sqrt_one]
    exact NNReal.sqrt_lt_sqrt.2 hθJ
  obtain ⟨R₀, hR₀, hR₀3, hR₀u, hR₀d, hdu₀⟩ := exists_pushRefChart hC₁ hC₃ h13 hmon hQu hR2 hcen
    (fun h => hu (h ▸ isAlgebraic_zero)) hu1 hLMQ
  obtain ⟨R₁, hR₁, hd₁, hε₁⟩ := Bridge.exists_dominates_lt_logJacInf hLMQ hfull hR₀ ht
  set ε₁ := Bridge.logJacInf Q.fieldRange R₁
  have hR₀r := hR₀.toIsRegularLocalChart
  have hR₁r := hR₁.toIsRegularLocalChart
  have hdu : R₁.Dominates (pushChart Q hC₁R) := hd₁.trans_of_isMonomialChart hR₁ hdu₀
  set A : Subring (HahnSeries ℝ κ) :=
    (((C₁.model ⊔ Algebra.adjoin k {u}).comap (adjoinTuple K ![u]).val).map Q).toSubring
  have hA : (A : Set (HahnSeries ℝ κ)) =
      Q '' {f | (f : HahnSeries ℝ κ) ∈ C₁.model ⊔ Algebra.adjoin k {u}} := by
    rw [Subalgebra.coe_toSubring, Subalgebra.coe_map, Subalgebra.coe_comap]
    rfl
  rw [← hA] at hR₀d
  -- the Jacobian bound at `R₁`
  obtain ⟨e, M, hM, hJD, -, -⟩ := hPJB hLM hC₁ h13 hmon hQu hR2 hpush R₁ hR₁
    (fun f hf => ⟨hd₁.ring_le (hR₀3 f hf).1,
      fun hm => hd₁.isMonomial hR₀r hR₁r ((hR₀3 f hf).2 hm)⟩)
    (hd₁.isMonomial hR₀r hR₁r hR₀u) (hA ▸ hd₁.hasMonomialDenominators hR₀r hR₁r hR₀d)
    (pushChart Q hC₁R) (pushChartIdx Q hC₁R) (pushChart_coord_pushChartIdx_some Q hC₁R)
    (pushChart_normalizer_pushChartIdx_some Q hC₁R) (pushChart_coord_pushChartIdx_none Q hC₁R)
    (pushChart_normalizer_pushChartIdx_none Q hC₁R)
  set D := absVal ((M.det : Q.fieldRange) : HahnSeries ℝ κ)
  -- the point `π₀` of the pushed chart and the isometric embedding `P = Q′ ∘ Q⁻¹`
  obtain ⟨π₀, hπ₀Q, hπ₀u, hπ₀⟩ := exists_pushChart_point hC₁R hv hQu hu hu1 Q' hQ' π hπ
  let P : Q.fieldRange →ₐ[k] HahnSeries ℝ κ := Q'.comp Q.equivFieldRange.symm.toAlgHom
  have hPx : ∀ (x : HahnSeries ℝ κ) (hL : x ∈ Q.fieldRange) (g : adjoinTuple K ![u]),
      Q g = x → P ⟨x, hL⟩ = Q' g := by
    rintro _ hL g rfl
    refine congrArg Q' (Q.equivFieldRange.symm_apply_eq.2 (Subtype.ext ?_))
    exact (Q.equivFieldRange_apply_coe g).symm
  have hP : ∀ y : Q.fieldRange, absVal (P y) = absVal (y : HahnSeries ℝ κ) := fun y => by
    change absVal (Q' (Q.equivFieldRange.symm y)) = _
    rw [hQ', ← Q.equivFieldRange_apply_coe, AlgEquiv.apply_symm_apply]
  have hπ₀x : ∀ (x : HahnSeries ℝ κ) (hR : x ∈ (pushChart Q hC₁R).ring)
      (g : adjoinTuple K ![u]) (hg : (g : HahnSeries ℝ κ) ∈ C₁.ring),
      Q g = x → π₀ ⟨x, hR⟩ = π ⟨g, hg⟩ := by
    rintro _ hR g hg rfl
    exact hπ₀Q g hg hR
  -- the two bounds of the ball lemma
  have hθD : θ < D ^ 2 := calc
    θ < J ^ 4 := hθ
    _ ≤ J ^ 2 := pow_le_pow_of_le_one zero_le hJ1 (by norm_num)
    _ ≤ D ^ 2 := pow_le_pow_left₀ zero_le hJD 2
  have hε₁J : θ < ε₁ ^ 2 * J := by
    rw [← div_lt_iff₀ hJpos]
    exact not_le.1 fun h => not_le.2 hε₁ (NNReal.le_sqrt_iff_sq_le.2 h)
  have hθε : θ < ε₁ ^ 2 * D := hε₁J.trans_le (mul_le_mul_of_nonneg_left hJD zero_le)
  have hcm : ∀ l, C₁.coord l ∈ C₁.ring := by
    rintro (i | j | l)
    exacts [hC₁R.z_mem i, hC₁R.y_mem j, hC₁R.w_mem l]
  have hK : ∀ {x : HahnSeries ℝ κ}, x ∈ C₁.ring → x ∈ adjoinTuple K ![u] := fun hx =>
    le_adjoinTuple K ![u] (hC₁R.model.localRing_subset hx)
  have hnear : ∀ x (hR : x ∈ (pushChart Q hC₁R).ring) (hL : x ∈ Q.fieldRange),
      absVal (π₀ ⟨x, hR⟩ - P ⟨x, hL⟩) < 1 := fun x hR hL => by
    obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hL
    rw [hPx _ hL g rfl]
    exact hπ₀ g hR
  have hcoord : ∀ l (hR : (pushChart Q hC₁R).coord l ∈ (pushChart Q hC₁R).ring)
      (hL : (pushChart Q hC₁R).coord l ∈ Q.fieldRange),
      absVal (π₀ ⟨_, hR⟩ - P ⟨_, hL⟩) ≤ θ * absVal ((pushChart Q hC₁R).normalizer l) := by
    intro l hR hL
    obtain ⟨o, rfl⟩ := (pushChartIdx Q hC₁R).surjective l
    rcases o with _ | l
    · have hc := pushChart_coord_pushChartIdx_none Q hC₁R
      have e1 : (⟨_, hR⟩ : (pushChart Q hC₁R).ring) =
          ⟨u, Eq.mp (congrArg (· ∈ (pushChart Q hC₁R).ring) hc) hR⟩ := Subtype.ext hc
      rw [e1, hπ₀u, hPx _ hL _ (hQu.trans hc.symm), sub_self, map_zero]
      exact zero_le
    · let f₀ : adjoinTuple K ![u] := ⟨C₁.coord l, hK (hcm l)⟩
      have hc := pushChart_coord_pushChartIdx_some Q hC₁R l f₀ rfl
      rw [hπ₀x _ hR f₀ (hcm l) hc.symm, hPx _ hL f₀ hc.symm]
      have hnR : C₁.normalizer l ∈ C₁.ring ∧ IsMonomial C₁ (C₁.normalizer l) := by
        rcases l with i | l
        exacts [⟨hC₁R.z_mem i, isMonomial_z i⟩, ⟨C₁.ring.one_mem, Monomialization.isMonomial_one⟩]
      let n₀ : adjoinTuple K ![u] := ⟨C₁.normalizer l, hK hnR.1⟩
      rw [pushChart_normalizer_pushChartIdx_some Q hC₁R l n₀ rfl,
        hR2 n₀ (h13 hnR.1) (hmon _ hnR.2)]
      exact hπξ l ⟨_, hcm l⟩ f₀ rfl rfl
  obtain ⟨π', hπ'π₀, hπ'⟩ := exists_lift_of_dominates_of_isometric hLMQ hCu hR₁ hdu hM hθD hθε
    P hP π₀ hnear hcoord
  -- the uniform constant `θ / (ε₁ D)`
  have hε1 : ε₁ ≤ 1 := csInf_le (OrderBot.bddBelow _) (Bridge.one_mem_logJacInf_set hR₁)
  have hpos : 0 < ε₁ * D := mul_pos (lt_of_le_of_lt zero_le hε₁) (hJpos.trans_le hJD)
  refine ⟨θ / (ε₁ * D), (div_lt_one hpos).2 (hθε.trans_le ?_), fun f g hgf => ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le hε1 (by norm_num)) zero_le
  have hgC : (g : HahnSeries ℝ κ) ∈ C₁.ring := hgf ▸ f.2
  have hgR : Q g ∈ R₁.ring := hd₁.ring_le (hR₀3 g (h13 hgC)).1
  have hgu : Q g ∈ (pushChart Q hC₁R).ring :=
    ring_le_gaussChart (S := pushImageChart Q hC₁R) (a := u) (push_mem_ring hC₁R hv hgC)
  have h1 := hπ' (Q g) hgR (AlgHom.mem_fieldRange.2 ⟨g, rfl⟩)
  rw [hπ'π₀ _ hgu hgR, hπ₀Q g hgC hgu, hPx _ _ g rfl] at h1
  obtain rfl : f = ⟨g, hgC⟩ := Subtype.ext hgf.symm
  rw [hQ', div_mul_eq_mul_div, le_div_iff₀ hpos, ← mul_assoc]
  exact h1

end Singularity.Charts
