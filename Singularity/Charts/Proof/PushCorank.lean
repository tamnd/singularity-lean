/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushBase
import Singularity.Charts.Proof.CorankDrop

/-!
# The corank drops under the push

Move 2 of the corank step pushes `K` along a tower record `R` at `τ = s′ / u`, for a Gauss tuple
`(u, s′)` of radii `(r, 1, …, 1)` over `K`. The push `Q` keeps the monomial chart `C₃` of `K`, and
the letter action is not near the identity, so some element of the ring of `C₃` goes to an element
whose order is off the `ℚ`-span of the orders of `K`. Hence `cork Q(K) < cork K`.

## Main statements

* `Charts.IsSeriesSum.absVal_sub_coeff_zero_le`: on the closed unit polydisc, a series moves its
  constant term by at most the largest absolute value of its other coefficients.
* `Charts.Tower.pointNear_of_chartSub`: nearness on the ring of a chart gives nearness on `K`.
* `Charts.neg_log_inv_not_mem_span`: no power of `r` is an absolute value of `K`, so `log r` is off
  the `ℚ`-span of the orders of `K`.
* `Charts.Tower.TowerData.corank_lt_of_pushQ`: the push lowers the corank.

## The proofs

The action at a point `s` of the polydisc that is not near the identity is not near the action at
`0` either, so on the ring of `C₃` some `x` has a series in `s` with a coefficient `b_n`, `n ≠ 0`,
larger than `r |b_0|`. At `τ`, of radius `1 / r`, that term beats `|b_0|`, and the order of `Q x`
is off the span since `log r` is.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **A series bound.** If `v` is the sum of `Σ_n b_n σ^n` with `|σ_i| ≤ 1` and `|b_n| ≤ c` for
every `n ≠ 0`, then `|v - b_0| ≤ c`. -/
theorem IsSeriesSum.absVal_sub_coeff_zero_le {e : ℕ} {b : (Fin e → ℕ) → HahnSeries ℝ κ}
    {σ : Fin e → HahnSeries ℝ κ} {v : HahnSeries ℝ κ} (hv : IsSeriesSum b σ v)
    (hσ : ∀ i, absVal (σ i) ≤ 1) {c : ℝ≥0} (hc : ∀ n, n ≠ 0 → absVal (b n) ≤ c) :
    absVal (v - b 0) ≤ c := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨M, hM⟩ := hv _ (zero_le.trans_lt hlt)
  have hS : absVal (∑ n ∈ insert 0 M \ {0}, b n * ∏ i, σ i ^ n i) ≤ c := by
    refine Valuation.map_sum_le _ fun n hn => ?_
    have hn0 : n ≠ 0 := fun h => (Finset.mem_sdiff.1 hn).2 (Finset.mem_singleton.2 h)
    rw [map_mul, map_prod]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans (hc n hn0)
    rw [map_pow]
    exact pow_le_one₀ zero_le (hσ i)
  have key := hM _ (Finset.subset_insert 0 M)
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_insert_self 0 M)] at key
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at key
  have h := Valuation.map_add_lt _ key (hS.trans_lt hlt)
  rw [sub_add_eq_sub_sub, sub_add_cancel] at h
  exact lt_irrefl _ h

/-- **No power of `r` is a value of `K`.** If no positive power of `r` is the absolute value of an
element of `K`, then `-log r⁻¹ = log r` is off the `ℚ`-span of the orders of `K`. -/
theorem neg_log_inv_not_mem_span {K : IntermediateField k (HahnSeries ℝ κ)} {r : ℝ≥0} (hr : 0 < r)
    (hlog : ∀ m : ℕ, 0 < m → ∀ h ∈ K, r ^ m ≠ absVal h) :
    -Real.log ((r⁻¹ : ℝ≥0) : ℝ) ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ K, f ≠ 0 ∧ f.order = x} := by
  intro hmem
  rw [NNReal.coe_inv, Real.log_inv, neg_neg] at hmem
  obtain ⟨d, hd, f, hf, hf0, hdf⟩ :=
    Monomialization.exists_mul_eq_order_of_mem_span (Submodule.neg_mem _ hmem)
  have he : Real.exp (-f.order) = (r : ℝ) ^ d := by
    rw [← hdf, mul_neg, neg_neg, ← Real.log_pow, Real.exp_log (pow_pos (NNReal.coe_pos.2 hr) d)]
  exact hlog d hd f hf (by rw [absVal_of_ne_zero hf0, he, ← NNReal.coe_pow, Real.toNNReal_coe])

namespace Tower

/-- **Nearness from the chart ring.** If `P'` is `ϑ`-near `P` on `chartSub K C`, `ϑ < 1`, then it
is `ϑ`-near `P` on `K`, the fraction field of `chartSub K C`. -/
theorem pointNear_of_chartSub {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart K C) {ϑ : ℝ≥0} (hϑ : ϑ < 1) {P P' : K →+* HahnSeries ℝ κ}
    (h : ∀ f : chartSub K C, absVal (P' (f : K) - P (f : K)) ≤ ϑ * absVal (P (f : K))) :
    PointNear K ϑ P P' := by
  have := isFractionRing_chartSub hC
  intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (chartSub K C) x
  have ha := h a
  have hb' := h b
  have hb0 : (b : K) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
  change absVal (P' ((a : K) / b) - P ((a : K) / b)) ≤ ϑ * absVal (P ((a : K) / b))
  generalize (a : K) = A at ha ⊢
  generalize (b : K) = B at hb' hb0 ⊢
  have hβ : P B ≠ 0 := (map_ne_zero P).2 hb0
  have hβa : absVal (P B) ≠ 0 := (absVal (κ := κ)).ne_zero_iff.2 hβ
  have hβ' : absVal (P' B) = absVal (P B) := absVal_eq_of_sub_le_mul hϑ hb'
  have hβ'0 : P' B ≠ 0 := (absVal (κ := κ)).ne_zero_iff.1 (by rw [hβ']; exact hβa)
  have hnum : absVal (P' A * P B - P' B * P A) ≤ ϑ * absVal (P A) * absVal (P B) := by
    rw [show P' A * P B - P' B * P A = (P' A - P A) * P B - P A * (P' B - P B) by ring]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_right ha zero_le
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_left hb' zero_le).trans_eq (by ring)
  simp only [map_div₀]
  rw [div_sub_div _ _ hβ'0 hβ, map_div₀, map_mul, hβ']
  calc absVal (P' A * P B - P' B * P A) / (absVal (P B) * absVal (P B))
      ≤ ϑ * absVal (P A) * absVal (P B) / (absVal (P B) * absVal (P B)) :=
        div_le_div_of_nonneg_right hnum zero_le
    _ = ϑ * (absVal (P A) / absVal (P B)) := by rw [mul_div_mul_right _ _ hβa, mul_div_assoc]

namespace TowerData

variable {K : IntermediateField k (HahnSeries ℝ κ)} {p N : ℕ} {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1}

/-- **The push lowers the corank.** Let `(u, s′)` be Gauss of radii `(r, 1, …, 1)` over `K`
finitely generated, with `0 < r < 1 < ρ r` and no positive power of `r` a value of `K`. A
`k`-embedding `Q` of `K(u)` that is the top lift of `R` at `ν₄ s′ / u` on the ring of `C₃` has
`cork Q(K) < cork K`. -/
theorem corank_lt_of_pushQ (R : TowerData p K a FF ℓA) (hK : K.FG) {u : HahnSeries ℝ κ}
    {s' : Fin R.e → HahnSeries ℝ κ} {r : ℝ≥0} (hr : 0 < r) (hr1 : r < 1) (hρr : 1 < R.ρ * r)
    (hlog : ∀ m : ℕ, 0 < m → ∀ h ∈ K, r ^ m ≠ absVal h)
    (hus : IsGaussTuple K (Fin.cons (α := fun _ => HahnSeries ℝ κ) u s')
      (Fin.cons (α := fun _ => ℝ≥0) r 1))
    (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ)
    (hQ : ∀ (f : chartSub K R.C₃) (g : adjoinTuple K ![u]),
      (g : HahnSeries ℝ κ) = ((f : K) : HahnSeries ℝ κ) →
      Q g = R.T₄ (extendPt (restrictPt K.val R.C₄)
        fun i => ((R.ν₄ : K) : HahnSeries ℝ κ) * (s' i / u)) f) :
    Monomialization.corank (Q.comp (IntermediateField.inclusion (le_adjoinTuple K ![u]))).fieldRange
      < Monomialization.corank K := by
  classical
  set QK := Q.comp (IntermediateField.inclusion (le_adjoinTuple K ![u]))
  have hC := R.mono.2.2.1
  have hR := absVal_le_one_of_mem_chartSub R.mono.2.2.2.toIsRegularLocalChart
  have hτ := isGaussTuple_div hr hus
  have hν : absVal ((R.ν₄ : K) : HahnSeries ℝ κ) ≤ r :=
    le_of_mul_le_mul_left (R.ν_le.2.2.trans hρr.le) (zero_lt_one.trans R.one_lt_ρ)
  have hντ (i : Fin R.e) : absVal (((R.ν₄ : K) : HahnSeries ℝ κ) * (s' i / u)) ≤ 1 := by
    have hτi : absVal (s' i / u) = r⁻¹ := hτ.absVal_eq i
    rw [map_mul, hτi]
    calc absVal ((R.ν₄ : K) : HahnSeries ℝ κ) * r⁻¹ ≤ r * r⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hr.ne'
  set π := extendPt (restrictPt K.val R.C₄)
    fun i => ((R.ν₄ : K) : HahnSeries ℝ κ) * (s' i / u) with hπ
  have hπa : IsAdmissiblePoint (HenselFun.ballCIdeal (chartSub K R.C₄) R.e) π :=
    HenselFun.isAdmissiblePoint_evalPt hR (P := restrictPt K.val R.C₄) (fun _ => rfl) hντ
  have hπC (f : chartSub K R.C₃) :
      π (MvPolynomial.C (chartSubIncl K R.h₄.dom.ring_le f)) = ((f : K) : HahnSeries ℝ κ) := by
    rw [hπ]
    simp [extendPt]
  have hQK (f : chartSub K R.C₃) : QK (f : K) = R.T₄ π f :=
    hQ f (IntermediateField.inclusion (le_adjoinTuple K ![u]) (f : K)) rfl
  -- A point of the polydisc where the action is not near the action at `0`.
  obtain ⟨s, hs1, hns⟩ := R.notNull
  have hnear : ¬ IsNear K (R.Θ.act K.val 0 : K →+* HahnSeries ℝ κ)
      (R.Θ.act K.val s : K →+* HahnSeries ℝ κ) := fun hn => by
    obtain ⟨ϑ, hϑ, h⟩ := (R.zero K.val fun _ => rfl).1.trans hn
    exact hns ϑ hϑ h
  obtain ⟨x, hx⟩ : ∃ x : chartSub K R.C₃, r * absVal (R.Θ.act K.val 0 (x : K)) <
      absVal (R.Θ.act K.val s (x : K) - R.Θ.act K.val 0 (x : K)) := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    exact hnear ⟨r, hr1, pointNear_of_chartSub hC.toIsRegularLocalChart hr1 hall⟩
  -- The series of `x` at `s` and at `τ`.
  obtain ⟨b, hb0, hbK, hsum⟩ := R.h₄.exists_isSeriesSum_mul hR x
  have hvs : IsSeriesSum b s (R.Θ.act K.val s (x : K)) := by
    have e : R.T₄ (extendPt (restrictPt K.val R.C₄)
        fun i => ((R.ν₄ : K) : HahnSeries ℝ κ) * s i) x = R.Θ.act K.val s (x : K) :=
      R.h₄.act K.val s (fun _ => rfl) hs1 x
    rw [← e]
    refine hsum s fun i => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hs1 i)).trans (hν.trans hr1.le)
  have hvτ : IsSeriesSum b (fun i => s' i / u) (QK (x : K)) := by
    rw [hQK x]
    exact hsum _ hντ
  obtain ⟨m, hm0, hm⟩ : ∃ m, m ≠ 0 ∧ r * absVal (b 0) < absVal (b m) := by
    by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    have h := hvs.absVal_sub_coeff_zero_le hs1 hall
    rw [hb0] at h
    exact (not_le.2 hx) h
  have hb : ∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ K, absVal (b n - y) < ε :=
    fun n => mem_limitClosure.1 (hbK n)
  have hdeg : ∑ i, m i ≠ 0 := fun h0 =>
    hm0 (funext fun i => Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ i))
  have hlt : absVal (b 0) < absVal (QK (x : K)) :=
    calc absVal (b 0) = r * absVal (b 0) * r⁻¹ := by
          rw [mul_comm r, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
      _ < absVal (b m) * r⁻¹ := mul_lt_mul_of_pos_right hm (inv_pos.2 hr)
      _ ≤ absVal (b m) * r⁻¹ ^ (∑ i, m i) :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ ((one_le_inv₀ hr).2 hr1.le) hdeg) zero_le
      _ ≤ absVal (QK (x : K)) := (hτ.absVal_of_tendsto_sum hb hvτ).1 m
  have hQx : QK (x : K) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hlt
    exact (not_lt.2 zero_le) hlt
  have hgo := hτ.order_not_mem_span_of_tendsto_sum hb hvτ hlt (neg_log_inv_not_mem_span hr hlog)
  refine corank_lt_of_isMonomialChart hK hC QK (fun i h => ?_) (fun l h => ?_) (x : K) hQx hgo
  · -- The top lift moves the monomial `z_i` by a unit of residue `1`.
    set m : chartSub K R.C₃ := ⟨⟨_, h⟩, mem_chartSub.mpr (hC.z_mem i)⟩
    obtain ⟨y, hy, hTy⟩ := R.h₄.unit m (Monomialization.isMonomial_z (C := R.C₃) i)
    have h1 := (hy.absVal_sub_lt_and_le_one hπa).1
    rw [map_one] at h1
    rw [show QK ⟨_, h⟩ = QK (m : K) from rfl, hQK, hTy π hπa, hπC]
    change absVal (R.C₃.z i * y π - R.C₃.z i) < absVal (R.C₃.z i)
    rw [show R.C₃.z i * y π - R.C₃.z i = R.C₃.z i * (y π - 1) by ring, map_mul]
    exact mul_lt_of_lt_one_right ((absVal (κ := κ)).pos_iff.2 (hC.z_ne_zero i)) h1
  · -- The top lift moves the residue coordinate `w_l` by less than `1`.
    set m : chartSub K R.C₃ := ⟨⟨_, h⟩, mem_chartSub.mpr (hC.w_mem l)⟩
    have h1 := ((R.h₄.hens m).absVal_sub_lt_and_le_one hπa).1
    rw [hπC] at h1
    rw [show QK ⟨_, h⟩ = QK (m : K) from rfl, hQK]
    exact h1

end TowerData

end Tower

end Singularity.Charts
