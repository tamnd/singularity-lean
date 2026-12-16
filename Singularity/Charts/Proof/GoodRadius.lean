/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussRadius
import Singularity.Charts.Proof.GaussComposition
import Singularity.Charts.Proof.RadiusProperties
import Singularity.Charts.Proof.ResidueRelation
import Singularity.Charts.Proof.Visibility

/-!
# The good radius of a translation along a non-monomial coordinate

Part 3 of the proof that a coordinate translation along a non-monomial coordinate is not tight at its radius (item SC9 of #1435, the good radius of the induction step of Statement C). Part 1 (`Charts.Proof.GaussComposition`) has the estimates on polynomials with a top term, and Part 2 (`Charts.Proof.ResidueRelation`) has the residue relation.

Let `C` be a monomial chart of `L` and `α` a translation along a coordinate `y_j`, norm-nonincreasing at `0 < ρ < 1`. Suppose some `g ≠ 0` in the ring `R` of the chart is a witness of tightness: `|coeff_N α(g)| ρ^N = |g|` for some `N ≥ 1`.

**The point.** Take a Gauss element `b` of radius `ρ` over `L` and the point `Q = Q_b : R → Ω`. Then `|Q(f)| ≤ |f|` on `R`, `Q` fixes the coordinates `z` and `w`, and `|Q(g)| = |g|`. So `Y = Q(g)/g` has `|Y| = 1`, and `Y` is near `P(b)` for the polynomial `P = Σ_{d < T} (coeff_d α(g)/g) X^d`, whose top term is at some `D ≥ N ≥ 1`.

**The residue relation.** Some power `g^m` times a monomial `z^p` has the absolute value of another monomial `z^q`. Put `G = g^m z^p` and `H = z^q`. Then `Q(G) = Y^m G` and `Q(H) = H`, so Part 2 gives a polynomial `ψ` over `L` with a coefficient of absolute value `1`, smaller ones after it, and `|ψ(Y^m)| < 1`. But `Y^m` is near `P(b)^m`, whose top term is at `D m ≥ 1`, so `|ψ(Y^m)| ≥ 1` by Part 1. Hence no element of `R` is a witness, and since `L` is the fraction field of `R` and slack elements are closed under products and inverses, `α` is not tight.

## Main results

* `Charts.IsCoordinateTranslation.not_isTightWitness_of_mem_ring`: no element of `R` is a witness.
* `Charts.FormalFlow.not_isTightAt_radius_of_isCoordinateTranslation`: a formal flow that translates along `y_j` with `|y_j|` below the cap has radius below the cap and is not tight there.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

local notation "Ω" => HahnSeries ℝ κ

namespace IsCoordinateTranslation

/-- **No element of the ring is a witness.** Let `α` be a translation along a coordinate `y_j` of a monomial chart `C` of `L`, norm-nonincreasing at `0 < ρ < 1`. Then no `g ≠ 0` in the ring `R` of the chart has `|coeff_e α(g)| ρ^e = |g|` with `e ≥ 1`. -/
theorem not_isTightWitness_of_mem_ring_of_hasGaussElements (hgauss : HasGaussElements k κ)
    (hC : IsMonomialChart L C) {j : Fin C.c}
    {α : L →ₐ[k] PowerSeries L} (h : IsCoordinateTranslation L C (Sum.inr (Sum.inl j)) α)
    {ρ : ℝ≥0} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hn : IsNormNonincreasingAt L α ρ) (g : C.ring)
    (hg0 : (g : Ω) ≠ 0) : ¬ IsTightWitness L α ρ g := by
  classical
  rintro ⟨N, hN1, hN⟩
  have hR := hC.toIsRegularLocalChart
  have hRL : ∀ f : C.ring, (f : Ω) ∈ L := fun f => hR.model.localRing_subset f.2
  -- a Gauss element `b` of radius `ρ` over `L` and the point `Q = Q_b`
  obtain ⟨b, hu⟩ := hgauss L hR.model.fg ρ hρ0
  have hbs : absVal b = ρ := hu.absVal_eq 0
  have hb : absVal b < 1 := hbs ▸ hρ1
  have hG : IsGaussTuple L (fun _ : Unit => b) fun _ => absVal b := by
    rw [hbs]
    exact hu.comp (f := fun _ : Unit => (0 : Fin 1)) fun _ _ _ => rfl
  set Q := point hR h hb
  have hQ : ∀ f : C.ring, absVal (Q f) ≤ absVal (f : Ω) := absVal_point_le hR h hb (hbs ▸ hn)
  have hg : 0 < absVal (g : Ω) := (Valuation.pos_iff absVal).2 hg0
  have hQg : absVal (Q g) = absVal (g : Ω) :=
    le_antisymm (hQ g) (hN.symm.trans_le (absVal_seriesCoeff_mul_le_point hR h hb hu g N))
  set Y : Ω := Q g / g with hY
  have hY1 : absVal Y = 1 := by rw [hY, map_div₀, hQg, div_self hg.ne']
  have hQgY : Q g = Y * g := by rw [hY, div_mul_cancel₀ _ hg0]
  -- the truncation `P = Σ_{d < T} (coeff_d α(g) / g) X^d`, with `|Y - P(b)| < 1`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → L, ∀ d, seriesCoeff L α d g = c d :=
    ⟨fun d => PowerSeries.coeff d (α ⟨g, hRL g⟩), fun d => by
      rw [seriesCoeff, ofAmbient_of_mem (hRL g)]⟩
  obtain ⟨gL, hgL⟩ : ∃ gL : L, (gL : Ω) = g := ⟨⟨g, hRL g⟩, rfl⟩
  obtain ⟨T0, hT0⟩ := NNReal.exists_pow_lt_of_lt_one hg hρ1
  set T := max T0 (N + 1)
  have hTg : ρ ^ T < absVal (g : Ω) :=
    (pow_le_pow_of_le_one zero_le hρ1.le (le_max_left _ _)).trans_lt hT0
  set P : L[X] := ∑ d ∈ Finset.range T, monomial d (c d / gL) with hPdef
  have hPc : ∀ d, (P.map (algebraMap L Ω)).coeff d =
      if d < T then seriesCoeff L α d g / g else 0 := fun d => by
    rw [coeff_map, hPdef, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs
    · rw [IntermediateField.algebraMap_apply, IntermediateField.coe_div, hgL, hc]
    · exact map_zero _
  have hPb : aeval b P = (∑ d ∈ Finset.range T, seriesCoeff L α d g * b ^ d) / g := by
    rw [Finset.sum_div, hPdef, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [aeval_monomial, IntermediateField.algebraMap_apply, IntermediateField.coe_div, hgL, hc,
      div_mul_eq_mul_div]
  have htr : truncEval b (ringSeries hR h g) T =
      ∑ d ∈ Finset.range T, seriesCoeff L α d g * b ^ d := by
    rw [truncEval_eq_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [coe_coeff_ringSeries]
  have htail : absVal (truncEval b (ringSeries hR h g) T - Q g) ≤ absVal b ^ T :=
    absVal_truncEval_sub_seriesEval_le (fun _ hs => hR.model.absVal_le_one hs) hb
      (ringSeries hR h g) T
  have hYP : absVal (Y - aeval b P) < 1 := by
    rw [hY, hPb, ← htr, div_sub_div_same, map_div₀, div_lt_one hg, Valuation.map_sub_swap]
    exact htail.trans_lt (hbs ▸ hTg)
  have hPb1 : absVal (aeval b P) ≤ 1 := by
    rw [show aeval b P = Y - (Y - aeval b P) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hY1.le hYP.le)
  -- the top term of `P` is at some `D ≥ N`
  have hw : ∀ d, absVal ((P.map (algebraMap L Ω)).coeff d) * ρ ^ d =
      if d < T then absVal (seriesCoeff L α d g) * ρ ^ d / absVal (g : Ω) else 0 := fun d => by
    rw [hPc]
    split_ifs
    · rw [map_div₀, div_mul_eq_mul_div]
    · simp
  set S := (Finset.range T).filter fun d => absVal (seriesCoeff L α d g) * ρ ^ d = absVal (g : Ω)
  have hNS : N ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hN⟩
  set D := S.max' ⟨N, hNS⟩
  have hDS : D ∈ S := S.max'_mem _
  have hDT : D < T := Finset.mem_range.1 (Finset.mem_filter.1 hDS).1
  have hND : N ≤ D := S.le_max' N hNS
  have hTop : IsTopAt ρ D (P.map (algebraMap L Ω)) := by
    refine ⟨fun d => ?_, ?_, fun d hd => ?_⟩
    · rw [hw]
      split_ifs
      · exact (div_le_one hg).2 (hn ⟨g, hRL g⟩ d)
      · exact zero_le_one
    · rw [hw]
      split_ifs
      · rw [(Finset.mem_filter.1 hDS).2, div_self hg.ne']
    · rw [hw]
      split_ifs with hdT
      · refine (div_lt_one hg).2 (lt_of_le_of_ne (hn ⟨g, hRL g⟩ d) fun heq => ?_)
        have : d ≤ D := S.le_max' d (Finset.mem_filter.2 ⟨Finset.mem_range.2 hdT, heq⟩)
        omega
      · exact zero_lt_one
  -- the residue relation for `G = g^m z^p` and `H = z^q`
  obtain ⟨m, hm, p, q, hpq⟩ := hC.exists_absVal_pow_mul_eq (hRL g) hg0
  set zR : Fin C.r → C.ring := fun i => ⟨C.z i, hR.z_mem i⟩
  have hQz : ∀ i, Q (zR i) = C.z i := fun i =>
    point_coord_of_ne hR h hb (m := Sum.inl i) Sum.inl_ne_inr (hR.z_mem i)
  have hQw : ∀ l, Q ⟨C.w l, hC.w_mem l⟩ = C.w l := fun l =>
    point_coord_of_ne hR h hb (m := Sum.inr (Sum.inr l)) (by simp) (hR.w_mem l)
  have hcoe : ∀ e : Fin C.r → ℕ, ((∏ i, zR i ^ e i : C.ring) : Ω) = ∏ i, C.z i ^ e i := fun e => by
    change C.ring.val _ = _
    simp only [map_prod, map_pow]
    rfl
  have hQprod : ∀ e : Fin C.r → ℕ, Q (∏ i, zR i ^ e i) = ∏ i, C.z i ^ e i := fun e => by
    simp only [map_prod, map_pow, hQz]
  have hH : ((∏ i, zR i ^ q i : C.ring) : Ω) ≠ 0 := by
    rw [hcoe]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hR.z_ne_zero i)
  obtain ⟨ψ, n, hψ, hψn, hψn', hψV⟩ := hC.exists_absVal_aeval_lt_one Q hQ hQw hH
    (G := g ^ m * ∏ i, zR i ^ p i) (V := Y ^ m)
    (by
      have e : ((g ^ m * ∏ i, zR i ^ p i : C.ring) : Ω) =
          (g : Ω) ^ m * ((∏ i, zR i ^ p i : C.ring) : Ω) := rfl
      rw [e, hcoe, hcoe]
      exact hpq)
    (by rw [map_mul, map_pow, hQprod, hQgY, ← hcoe]; push_cast; ring) (by rw [hQprod, hcoe])
  -- but `Y^m` is near `P(b)^m`, whose top term is at `D m ≥ 1`
  have hQP : IsTopAt (absVal b) (D * m) ((P ^ m).map (algebraMap L Ω)) := by
    rw [Polynomial.map_pow, hbs]
    exact hTop.pow m
  refine (one_le_absVal_aeval_of_isTopAt hG hQP (Nat.mul_pos (by omega) hm) hψ hψn hψn'
    (by rw [map_pow, hY1, one_pow]) ?_).not_gt hψV
  rw [map_pow]
  exact (absVal_pow_sub_pow_le hY1.le hPb1 m).trans_lt hYP

/-- **No element of the ring is a witness**, when `trdeg_k κ` exceeds `ℵ₀` and `#k`: the case of `Charts.IsCoordinateTranslation.not_isTightWitness_of_mem_ring_of_hasGaussElements` with the Gauss elements of Theorem 5.2.6. -/
theorem not_isTightWitness_of_mem_ring (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hC : IsMonomialChart L C) {j : Fin C.c}
    {α : L →ₐ[k] PowerSeries L} (h : IsCoordinateTranslation L C (Sum.inr (Sum.inl j)) α)
    {ρ : ℝ≥0} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hn : IsNormNonincreasingAt L α ρ) (g : C.ring)
    (hg0 : (g : Ω) ≠ 0) : ¬ IsTightWitness L α ρ g :=
  h.not_isTightWitness_of_mem_ring_of_hasGaussElements (hasGaussElements_of_trdeg h0 h1) hC
    hρ0 hρ1 hn g hg0

end IsCoordinateTranslation

/-- **The good radius** (item SC9). Let `F` be a formal flow of `L` that is a translation along the coordinate `y_j` of a monomial chart `C` of `L`, with `|y_j|` below the cap. If `Ω` has Gauss elements of all radii over its finitely generated subfields, then the radius of `F` is below the cap and `F` is not tight at its radius. -/
theorem FormalFlow.not_isTightAt_radius_of_isCoordinateTranslation_of_hasGaussElements
    (hgauss : HasGaussElements k κ) (hC : IsMonomialChart L C) (j : Fin C.c) (F : FormalFlow L)
    (hF : IsCoordinateTranslation L C (Sum.inr (Sum.inl j)) F.toAlgHom)
    (hcap : absVal (C.y j) < F.cap) :
    F.radius < F.cap ∧ ¬ IsTightAt L F.toAlgHom F.radius := by
  have hR := hC.toIsRegularLocalChart
  have hn := F.isNormNonincreasingAt_radius
  refine ⟨(by simpa [Chart.coord, Chart.normalizer] using
    hF.le_div_of_isNormNonincreasingAt hR hn : F.radius ≤ absVal (C.y j)).trans_lt hcap, ?_⟩
  rw [F.not_isTightAt_radius_iff]
  intro f hf e he
  rcases eq_or_ne F.radius 0 with hr | hr
  · rw [hr, zero_pow (by omega), mul_zero]
    exact (Valuation.pos_iff absVal).2 fun h => hf (Subtype.ext h)
  set α : L →+* PowerSeries L := F.toAlgHom.toRingHom
  have hslack : ∀ g : C.ring, (g : Ω) ≠ 0 →
      IsSlackAt α F.radius ⟨g, hR.model.localRing_subset g.2⟩ := fun g hg =>
    (isSlackAt_iff_not_isTightWitness hn _).2 (hF.not_isTightWitness_of_mem_ring_of_hasGaussElements hgauss hC
      (pos_iff_ne_zero.2 hr) F.radius_lt_one hn g hg)
  obtain ⟨a, ha, s, hs, hs0, hfas⟩ := hR.model.2.2.1 f f.2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_div] at hfas
    exact hf (Subtype.ext hfas)
  obtain ⟨x, hx, rfl⟩ : ∃ x : L, IsSlackAt α F.radius x ∧ x = f :=
    ⟨_, (hslack ⟨a, mem_localRing_of_mem ha⟩ ha0).mul hn
      ((hslack ⟨s, mem_localRing_of_mem hs⟩ hs0).inv F.constantCoeff_eq hn), Subtype.ext (by
        simp only [IntermediateField.coe_mul, IntermediateField.coe_inv, hfas, div_eq_mul_inv])⟩
  rw [FormalFlow.seriesCoeff_coe]
  exact hx e he

/-- **The good radius** (item SC9), when `trdeg_k κ` exceeds `ℵ₀` and `#k`: the case of `Charts.FormalFlow.not_isTightAt_radius_of_isCoordinateTranslation_of_hasGaussElements` with the Gauss elements of Theorem 5.2.6. -/
theorem FormalFlow.not_isTightAt_radius_of_isCoordinateTranslation (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hC : IsMonomialChart L C) (j : Fin C.c) (F : FormalFlow L)
    (hF : IsCoordinateTranslation L C (Sum.inr (Sum.inl j)) F.toAlgHom)
    (hcap : absVal (C.y j) < F.cap) :
    F.radius < F.cap ∧ ¬ IsTightAt L F.toAlgHom F.radius :=
  F.not_isTightAt_radius_of_isCoordinateTranslation_of_hasGaussElements
    (hasGaussElements_of_trdeg h0 h1) hC j hF hcap

end Singularity.Charts
