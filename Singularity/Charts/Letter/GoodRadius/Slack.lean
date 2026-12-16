/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.GoodRadius.Near
import Singularity.Charts.Letter.GoodRadius.Transport
import Singularity.Charts.Proof.NearLift
import Singularity.Charts.Proof.ThetaAxis
import Singularity.Charts.Tower.LogJacInf

/-!
# The good radius of a coordinate: slack at the radius

Let `α` be a coordinate translation along `y_j` of a monomial chart `C` of `K`, with radius `r` below its cap. This file shows that a uniform slack `|coeff_e α(f)| r^e ≤ ϑ |f|`, `ϑ < 1`, on the ring of `C` makes `α` norm-nonincreasing at some `s > r` (part B3.1b of plan block R1 for Statement C, #1435). This contradicts the definition of `r`, and gives part (iii) of the good radius.

* Finitely many elements of the ring keep a slack `δ > ϑ` on a radius `s > r`.
* The point `Q_u` of a Gauss element `u` of radius `s` is injective on the ring and extends to `K`. It moves those elements by at most `δ` times their size, hence the generators of the model and the coordinates of a chart `C'` (and then its ring, `Charts.absVal_map_sub_le_of_mem_localRing`) that dominates `C`, chosen with log Jacobians at least `θ`, `δ < θ^2` (Proposition 20.4.7, `Charts.Bridge.exists_dominates_lt_logJacInf`).
* The lift through `C'` then bounds `|Q_u(f) - f|` by `(δ / θ) |f| ≤ |f|` on the ring of `C`, and the Gauss bound of the move gives `|coeff_e α(f)| s^e ≤ |f|`.

## Main results

* `Charts.Letter.exists_gt_absVal_coeff_le`, `Charts.Letter.absVal_point_sub_le_of`.
* `Charts.Letter.forall_exists_dominates_logJacInf_le_absVal_det`, `Charts.Letter.exists_dominates_forall_le_absVal_det`.
* `Charts.Letter.exists_isNormNonincreasingAt_gt_of_slack`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

open Monomialization IsCoordinateTranslation

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

section Ring

variable (hR : IsRegularLocalChart K C) {l : C.Idx} {α : K →ₐ[k] PowerSeries K}
  (h : IsCoordinateTranslation K C l α)

include hR h in
/-- **Uniform slack beyond `ρ`.** If finitely many `f` of the ring have `|coeff_e α(f)| ρ^e ≤ ϑ |f|` for `e ≥ 1`, and `ϑ < δ`, then some `s ∈ (ρ, t]` has `|coeff_e α(f)| s^e ≤ δ |f|` for these `f` and `e ≥ 1`. The degrees up to some `E` follow by continuity in `s`; from `E` on, `|coeff_e α(f)| ≤ 1` and `t^E < δ |f|`. -/
theorem exists_gt_absVal_coeff_le {ρ t ϑ δ : ℝ≥0} (hρt : ρ < t) (ht1 : t < 1) (hϑδ : ϑ < δ)
    (S : Finset C.ring) (hS : ∀ f ∈ S, ∀ e, e ≠ 0 →
      absVal (seriesCoeff K α e f) * ρ ^ e ≤ ϑ * absVal (f : HahnSeries ℝ κ)) :
    ∃ s, ρ < s ∧ s ≤ t ∧ ∀ f ∈ S, ∀ e, e ≠ 0 →
      absVal (seriesCoeff K α e f) * s ^ e ≤ δ * absVal (f : HahnSeries ℝ κ) := by
  have hf : ∀ f ∈ S, ∀ᶠ s in nhds ρ, s < t → ∀ e, e ≠ 0 →
      absVal (seriesCoeff K α e f) * s ^ e ≤ δ * absVal (f : HahnSeries ℝ κ) := by
    intro f hfS
    rcases eq_or_ne (f : HahnSeries ℝ κ) 0 with h0 | h0
    · obtain rfl : f = 0 := Subtype.ext h0
      refine Filter.Eventually.of_forall fun s _ e _ => ?_
      rw [← coe_coeff_ringSeries hR h, map_zero, map_zero, ZeroMemClass.coe_zero, map_zero,
        zero_mul]
      exact zero_le
    have hpos : 0 < δ * absVal (f : HahnSeries ℝ κ) :=
      mul_pos (zero_le.trans_lt hϑδ) (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h0))
    obtain ⟨E, hE⟩ := NNReal.exists_pow_lt_of_lt_one hpos ht1
    have hfin : ∀ᶠ s in nhds ρ, ∀ e ∈ Finset.range (E + 1), e ≠ 0 →
        absVal (seriesCoeff K α e f) * s ^ e < δ * absVal (f : HahnSeries ℝ κ) := by
      refine (Filter.eventually_all_finset _).2 fun e _ => ?_
      rcases eq_or_ne e 0 with rfl | he
      · exact Filter.Eventually.of_forall fun _ h => absurd rfl h
      have hc : Continuous fun s : ℝ≥0 => absVal (seriesCoeff K α e f) * s ^ e := by fun_prop
      have hlt := (hS f hfS e he).trans_lt (mul_lt_mul_of_pos_right hϑδ
        (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h0)))
      exact ((hc.tendsto ρ).eventually (eventually_lt_nhds hlt)).mono fun s hs _ => hs
    filter_upwards [hfin] with s hs hst e he
    rcases le_or_gt e E with heE | heE
    · exact (hs e (Finset.mem_range.2 (Nat.lt_succ_of_le heE)) he).le
    calc absVal (seriesCoeff K α e f) * s ^ e ≤ 1 * t ^ e := by
          refine mul_le_mul' ?_ (pow_le_pow_left₀ zero_le hst.le e)
          rw [← coe_coeff_ringSeries hR h]
          exact hR.model.absVal_le_one (PowerSeries.coeff e (ringSeries hR h f)).2
      _ ≤ t ^ E := by rw [one_mul]; exact pow_le_pow_of_le_one zero_le ht1.le heE.le
      _ ≤ _ := hE.le
  have hev : ∀ᶠ s in nhdsWithin ρ (Set.Ioi ρ), (s ∈ Set.Ioi ρ ∧ s < t) ∧ ∀ f ∈ S, s < t →
      ∀ e, e ≠ 0 → absVal (seriesCoeff K α e f) * s ^ e ≤ δ * absVal (f : HahnSeries ℝ κ) :=
    (eventually_mem_nhdsWithin.and ((eventually_lt_nhds hρt).filter_mono nhdsWithin_le_nhds)).and
      (((Filter.eventually_all_finset S).2 hf).filter_mono nhdsWithin_le_nhds)
  obtain ⟨s, ⟨hρs, hst⟩, hs⟩ := hev.exists
  exact ⟨s, hρs, hst.le, fun f hf e he => hs f hf hst e he⟩

variable {b : HahnSeries ℝ κ} (hb : absVal b < 1)

/-- **The move of a point from its terms.** If each term of degree `e ≥ 1` of `Q_b(f)` is at most `δ |f|`, with `δ > 0`, then `|Q_b(f) - f| ≤ δ |f|`: the head is a finite sum of such terms, and the tail is below `|b|^n`. -/
theorem absVal_point_sub_le_of {δ : ℝ≥0} (hδ : 0 < δ) (f : C.ring)
    (hf : ∀ e, e ≠ 0 →
      absVal (seriesCoeff K α e f) * absVal b ^ e ≤ δ * absVal (f : HahnSeries ℝ κ)) :
    absVal (point hR h hb f - (f : HahnSeries ℝ κ)) ≤ δ * absVal (f : HahnSeries ℝ κ) := by
  rcases eq_or_ne (f : HahnSeries ℝ κ) 0 with h0 | h0
  · obtain rfl : f = 0 := Subtype.ext h0
    simp
  have hfK : (f : HahnSeries ℝ κ) ∈ K := hR.model.localRing_subset f.2
  have hM : 0 < δ * absVal (f : HahnSeries ℝ κ) :=
    mul_pos hδ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h0))
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hM hb
  set T := truncEval b (ringSeries hR h f) (n + 1) with hT
  have hhead : T - (f : HahnSeries ℝ κ) = ∑ d ∈ Finset.range n, axisTerm K α b f (d + 1) := by
    have hterm : ∀ d, ((PowerSeries.coeff d (ringSeries hR h f) : C.ring) : HahnSeries ℝ κ) *
        b ^ d = axisTerm K α b f d := fun d => by
      rw [coe_coeff_ringSeries hR h f d]
      rfl
    rw [hT, truncEval_eq_sum, Finset.sum_range_succ']
    simp only [hterm]
    rw [axisTerm_zero h.constantCoeff_eq b hfK, add_sub_cancel_right]
  have h1 : absVal (T - (f : HahnSeries ℝ κ)) ≤ δ * absVal (f : HahnSeries ℝ κ) := by
    rw [hhead]
    exact Valuation.map_sum_le _ fun d _ => by
      rw [axisTerm, map_mul, map_pow]
      exact hf _ d.succ_ne_zero
  have h2 : absVal (T - point hR h hb f) ≤ δ * absVal (f : HahnSeries ℝ κ) :=
    (absVal_truncEval_sub_seriesEval_le (fun _ hs => hR.model.absVal_le_one hs) hb
      (ringSeries hR h f) (n + 1)).trans
        ((pow_le_pow_of_le_one zero_le hb.le n.le_succ).trans hn.le)
  rw [← sub_sub_sub_cancel_left (f : HahnSeries ℝ κ) _ T]
  exact Valuation.map_sub_le _ h1 h2

end Ring

/-- **Log Jacobians from a chart.** If `K` has local monomialization and `C` is a regular local chart of `K`, then for every finite set `Φ` of non-zero elements of `K` some monomial chart of `K` dominates `C`, has every `φ ∈ Φ` as an adapted monomial, and has log Jacobians from `C` at least `logJacInf K C`. -/
theorem forall_exists_dominates_logJacInf_le_absVal_det (hLM : HasLM K) (hC : IsRegularLocalChart K C)
    (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, φ ∈ K ∧ φ ≠ 0) :
    ∃ C' : Chart k κ, IsMonomialChart K C' ∧ C'.Dominates C ∧ (∀ φ ∈ Φ, IsAdapted C' φ) ∧
      ∀ (e : C.Idx ≃ C'.Idx) (M : Matrix C.Idx C.Idx K), IsLogJacobianMatrix K C C' e M →
        Bridge.logJacInf K C ≤ absVal ((M.det : K) : HahnSeries ℝ κ) := by
  obtain ⟨C', hC', hd, -, had⟩ := hLM.exists_dominates_dominates hC hC Φ hΦ
  exact ⟨C', hC', hd, had, fun _ _ hM => Bridge.logJacInf_le_absVal_det hC' hd hM⟩

/-- **Cofinal log Jacobians.** If `K` is full and has local monomialization, `C` is a monomial chart of `K` and `θ < 1`, then some monomial chart `C'` of `K` dominates `C` and has log Jacobians at least `θ` towards the monomial charts of `K` that dominate it and are adapted to any given finite set, that is `Charts.IsLogJacLowerBound K C' θ` (from `Charts.Bridge.exists_dominates_lt_logJacInf`). -/
theorem exists_dominates_forall_le_absVal_det (hLM : HasLM K) (hfull : IsFull K)
    (hC : IsMonomialChart K C) {θ : ℝ≥0} (hθ : θ < 1) :
    ∃ C' : Chart k κ, IsMonomialChart K C' ∧ C'.Dominates C ∧
      ∀ Φ : Finset (HahnSeries ℝ κ), (∀ φ ∈ Φ, φ ∈ K ∧ φ ≠ 0) → ∃ C'' : Chart k κ,
        IsMonomialChart K C'' ∧ C''.Dominates C' ∧ (∀ φ ∈ Φ, IsAdapted C'' φ) ∧
        ∀ (e : C'.Idx ≃ C''.Idx) (M : Matrix C'.Idx C'.Idx K),
          IsLogJacobianMatrix K C' C'' e M → θ ≤ absVal ((M.det : K) : HahnSeries ℝ κ) := by
  obtain ⟨C', hC', hdom, hθC'⟩ := Bridge.exists_dominates_lt_logJacInf hLM hfull hC hθ
  refine ⟨C', hC', hdom, fun Φ hΦ => ?_⟩
  obtain ⟨C'', hC'', hd, had, hM⟩ := forall_exists_dominates_logJacInf_le_absVal_det hLM hC'.toIsRegularLocalChart Φ hΦ
  exact ⟨C'', hC'', hd, had, fun e M hM' => hθC'.le.trans (hM e M hM')⟩

/-- **Slack at the radius gives a larger radius.** Let `α` be a coordinate translation along `y_j` of a monomial chart `C` of a full field `K` with local monomialization, with radius `r` below its cap. If `|coeff_e α(f)| r^e ≤ ϑ |f|` for `e ≥ 1` on the ring of `C`, with `ϑ < 1`, then `α` is norm-nonincreasing at some `s ∈ (r, cap]`. -/
theorem exists_isNormNonincreasingAt_gt_of_slack (hG : HasGaussElements k κ)
    (hLM : HasLM K) (hfull : IsFull K) (hC : IsMonomialChart K C) {j : Fin C.c} (F : FormalFlow K)
    (hF : IsCoordinateTranslation K C (Sum.inr (Sum.inl j)) F.toAlgHom) {ϑ : ℝ≥0} (hϑ : ϑ < 1)
    (hr : F.radius < F.cap) (hslack : ∀ (f : C.ring) e, e ≠ 0 →
      absVal (seriesCoeff K F.toAlgHom e f) * F.radius ^ e ≤ ϑ * absVal (f : HahnSeries ℝ κ)) :
    ∃ s, F.radius < s ∧ s ≤ F.cap ∧ IsNormNonincreasingAt K F.toAlgHom s := by
  classical
  have hR := hC.toIsRegularLocalChart
  have hRK : (C.ring : Set (HahnSeries ℝ κ)) ⊆ K := hR.model.localRing_subset
  -- the constants `ϑ < δ < θ ^ 2 ≤ θ < 1`
  obtain ⟨δ₀, hϑδ₀, hδ₀1⟩ := exists_between hϑ
  set θ := NNReal.sqrt δ₀
  have hθ2 : θ ^ 2 = δ₀ := NNReal.sq_sqrt δ₀
  have hθ1 : θ < 1 := by simpa using NNReal.sqrt_lt_sqrt.2 hδ₀1
  have hθ0 : 0 < θ := NNReal.sqrt_pos.2 (zero_le.trans_lt hϑδ₀)
  obtain ⟨δ, hϑδ, hδδ₀⟩ := exists_between hϑδ₀
  have hδθ : δ ≤ θ := (hδδ₀.trans_eq hθ2.symm).le.trans (pow_le_of_le_one zero_le hθ1.le two_ne_zero)
  have hδ1 : δ < 1 := hδθ.trans_lt hθ1
  have hδ0 : 0 < δ := zero_le.trans_lt hϑδ
  -- the chart `C'`, its generators and coordinates, as quotients in the ring of `C`
  obtain ⟨C', hC', hdom, hε⟩ := exists_dominates_forall_le_absVal_det hLM hfull hC hθ1
  have hR' := hC'.toIsRegularLocalChart
  obtain ⟨t, ht⟩ := hR'.model.1
  set T := t ∪ Finset.univ.image C'.coord
  have hdec : ∀ x ∈ K, ∃ a b : C.ring, x = a / b := fun x hx => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hR.model.2.2.1 x hx
    exact ⟨⟨a, mem_localRing_of_mem ha⟩, ⟨b, mem_localRing_of_mem hb⟩, rfl⟩
  choose! ga gb hg using hdec
  -- the radius `s` and the point of a Gauss element of radius `s`
  obtain ⟨s, hrs, hsc, hs⟩ := exists_gt_absVal_coeff_le hR hF hr F.cap_lt_one hϑδ
    (T.image ga ∪ T.image gb) fun f _ e he => hslack f e he
  obtain ⟨u, hu⟩ := hG K hR.model.fg s (zero_le.trans_lt hrs)
  have hus : absVal u = s := hu.absVal_eq 0
  have hu1 : absVal u < 1 := by rw [hus]; exact hsc.trans_lt F.cap_lt_one
  set P := point hR hF hu1
  have hc0 : ∀ f : C.ring, seriesCoeff K F.toAlgHom 0 f = f := fun f => by
    rw [← coe_coeff_ringSeries hR hF, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coe_constantCoeff_ringSeries]
  have hinj : Function.Injective P := (injective_iff_map_eq_zero P).2 fun f hf => by
    have := absVal_seriesCoeff_mul_le_point hR hF hu1 hu f 0
    rw [hc0, pow_zero, mul_one, hf, map_zero] at this
    exact Subtype.ext ((Valuation.zero_iff _).1 (le_zero_iff.1 this))
  obtain ⟨Q, hQ⟩ := exists_algHom_extend_of_injective hR P hinj
  have hS : ∀ f ∈ T.image ga ∪ T.image gb,
      absVal (Q (ofAmbient K f) - (f : HahnSeries ℝ κ)) ≤ δ * absVal (f : HahnSeries ℝ κ) := fun f hf => by
    rw [hQ]
    exact absVal_point_sub_le_of hR hF hu1 hδ0 f fun e he => by rw [hus]; exact hs f hf e he
  have hS' : ∀ g ∈ T.image ga ∪ T.image gb, absVal (Q ⟨g, hRK g.2⟩ -
      ((⟨g, hRK g.2⟩ : K) : HahnSeries ℝ κ)) ≤ δ * absVal (g : HahnSeries ℝ κ) := fun g hg => by
    have h := hS g hg
    rwa [ofAmbient_of_mem (hRK g.2)] at h
  have hT : ∀ x ∈ T, x ∈ K → absVal (Q (ofAmbient K x) - x) ≤ δ * absVal x := fun x hx hxK => by
    have h : absVal (Q (⟨ga x, hRK (ga x).2⟩ / ⟨gb x, hRK (gb x).2⟩) -
        ((⟨ga x, hRK (ga x).2⟩ / ⟨gb x, hRK (gb x).2⟩ : K) : HahnSeries ℝ κ)) ≤
        δ * absVal ((⟨ga x, hRK (ga x).2⟩ / ⟨gb x, hRK (gb x).2⟩ : K) : HahnSeries ℝ κ) := by
      rw [map_div₀, IntermediateField.coe_div]
      exact Charts.absVal_div_sub_div_le hδ1
        (hS' _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
        (hS' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    have hx' : (⟨ga x, hRK (ga x).2⟩ / ⟨gb x, hRK (gb x).2⟩ : K) = ⟨x, hxK⟩ :=
      Subtype.ext (by rw [IntermediateField.coe_div]; exact (hg x hxK).symm)
    rw [hx'] at h
    rw [ofAmbient_of_mem hxK]
    exact h
  -- the lift through `C'`
  set Q₁ := Q.comp (subalgebraIncl hR'.model.localRing_subset)
  have hQ₁ : ∀ f : C'.ring, Q₁ f = Q (ofAmbient K f) := fun f => by
    rw [ofAmbient_of_mem (hR'.model.localRing_subset f.2)]
    rfl
  have hR1 : ∀ f ∈ C'.ring, absVal f ≤ 1 := fun _ hf => hR'.model.absVal_le_one hf
  have hgen : C'.model ≤ nearSubalgebra Q₁ hR1 δ hδ1.le := by
    have h : Algebra.adjoin k (t : Set (HahnSeries ℝ κ)) ≤ nearSubalgebra Q₁ hR1 δ hδ1.le :=
      Algebra.adjoin_le fun g hg => by
        have hgm : g ∈ C'.model := by rw [← ht]; exact Algebra.subset_adjoin hg
        refine ⟨mem_localRing_of_mem hgm, ?_⟩
        refine (congrArg (fun z => absVal (z - g)) (hQ₁ ⟨g, mem_localRing_of_mem hgm⟩)).trans_le ?_
        exact (hT g (Finset.mem_union_left _ hg) (hR'.model.2.1 hgm)).trans
          ((mul_le_mul_right (hR'.model.2.2.2 g hgm) δ).trans_eq (mul_one δ))
    rwa [ht] at h
  have hring : ∀ f : C'.ring, absVal (Q₁ f - (f : HahnSeries ℝ κ)) ≤ δ := fun f =>
    absVal_map_sub_le_of_mem_localRing Q₁ hR1 hδ1 hgen f f.2
  obtain ⟨Q', hQ'1, hQ'2⟩ := exists_lift_of_near hR' hθ0 hθ1.le hε (hδδ₀.trans_eq hθ2.symm) Q₁
    (fun f => (hring f).trans_lt hδ1) fun l hl => by
      refine (congrArg (fun z => absVal (z - C'.coord l)) (hQ₁ ⟨C'.coord l, hl⟩)).trans_le ?_
      exact (hT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
        (hR'.model.localRing_subset hl)).trans (mul_le_mul_right (hR'.absVal_coord_le_normalizer l) δ)
  -- the Gauss bound at `s`
  refine ⟨s, hrs, hsc, isNormNonincreasingAt_of_ring hR hF fun f e => ?_⟩
  rcases eq_or_ne e 0 with rfl | he
  · rw [hc0, pow_zero, mul_one]
  have hP : Q' ⟨f, hRK f.2⟩ = P f :=
    (hQ'1 f (hdom.1.1 f.2) (hRK f.2)).trans ((hQ₁ _).trans (hQ f))
  have hmove := hQ'2 ⟨f, hRK f.2⟩
  rw [hP] at hmove
  refine (absVal_seriesCoeff_mul_le_point_sub hR hF hu1 hu f he).trans
    (le_of_mul_le_mul_right (hmove.trans ?_) hθ0)
  rw [mul_comm _ θ]
  exact mul_le_mul_left hδθ _

end Singularity.Charts.Letter
