/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5AlgMaxSplit

/-!
# Target T5, Part T5-R: Theorem 9.21.9 for `C_Δ`

This module is part of Target T5 (issue #678), Part T5-R. It proves the open statement
`Singularity.T5AlgMaxSplit.NoImmediateSqrt k Δ` for each `Δ` of odd index: the closure `C_Δ` of
`B_Δ` has no immediate purely inseparable extension of degree `2`. This is Theorem 9.21.9 of the
handbook for `C_Δ`.

We work in `HahnSeries ℝ k` over a perfect field `k` of characteristic `2`, with the valuation
`ν = HahnSeries.orderTop`. Put `s₁ = u^{1/2}`, `s₂ = u^{√2/2}` and `V = Y^{1/2}`. The proof has
these steps.

* `sqrtHahn_Y`: `V = s₁ P + s₁ s₂ Q` with `P = ∑ₙ u^{(-λ^{2n+2} - 1)/2}` and
  `Q = ∑ₙ u^{(-λ^{2n+1} - 1 - √2)/2}`. The supports of `P` and `Q` lie in `Γ₀`, and they converge
  to `-1/2` and `-(1 + √2)/2`, which are not in `Δ`.
* `distGE_ser` and `distLE_ser`: the distance from such a series to `C_Δ` is exactly its limit.
  The upper bound uses Lemma 9.21.6 (`isGood_support_of_isInClosure_BD`).
* `sqrtHahn_mem_tower`: the square root of each element of `B_Δ` lies in the ring
  `B_Δ[V, s₂, s₁]`. This uses Lemma 9.21.5: `Δ/2 = Δ ∪ (Δ + 1/2) ∪ (Δ + √2/2) ∪ (Δ + (1 + √2)/2)`.
* `exists_decomp`: each element of `B_Δ[V, s₂, s₁]` is `x₀ + s₁ x₁ + s₂ x₂ + s₁ s₂ x₃` with
  `x₀ = a + n₀ P + n₁ u^{√2} Q` and `x₂ = a' + n₀ Q + n₁ P` for `a, a', n₀, n₁ ∈ B_Δ`.
* `not_noBestApprox_sqrtHahn`: a comparison of the distances of `x₀` and `x₂` to `C_Δ` (the two
  cases of Step 4 of the proof of Theorem 9.21.9) gives a best approximation of `√c` for `c ∈ B_Δ`.
* `noImmediateSqrt`: **Theorem 9.21.9 for `C_Δ`.** Replace `η² ∈ C_Δ` by a close element of
  `B_Δ`.

## Main results

* `noImmediateSqrt`: `NoImmediateSqrt k Δ` for each `Δ` of odd index.
* `noImmediateSqrtAllOdd`: `NoImmediateSqrtAllOdd k`.
* `algMaxStatement_of_artinSchreierReduction`: Corollary 9.31.7 from the one open statement
  `ArtinSchreierReduction` (Proposition 9.21.12).

Target T5 is not proved.
-/

namespace Singularity.T5NoImmediateSqrt

open Set HahnSeries
open Singularity.T5TestTwoExponents Singularity.T5TestTwoHahn Singularity.T5TestTwoAlgMax
  Singularity.T5HenselInClosure Singularity.T5AlgMaxSplit

variable {k : Type*} [Field k]

/-! ### Distances to a subfield -/

section Dist

variable {F : Subfield (HahnSeries ℝ k)}

/-- `dist(y, F) ≥ D`: for each `R < D` some `e ∈ F` has `ν(y - e) > R`. -/
def DistGE (F : Subfield (HahnSeries ℝ k)) (y : HahnSeries ℝ k) (D : ℝ) : Prop :=
  ∀ R : ℝ, R < D → ∃ e ∈ F, (R : WithTop ℝ) < (y - e).orderTop

/-- `dist(y, F) ≤ D`: each `e ∈ F` has `ν(y - e) ≤ D`. -/
def DistLE (F : Subfield (HahnSeries ℝ k)) (y : HahnSeries ℝ k) (D : ℝ) : Prop :=
  ∀ e ∈ F, (y - e).orderTop ≤ (D : WithTop ℝ)

theorem distGE_of_mem {y : HahnSeries ℝ k} (hy : y ∈ F) (D : ℝ) : DistGE F y D :=
  fun _ _ => ⟨y, hy, by simp⟩

theorem DistGE.mono {y : HahnSeries ℝ k} {D D' : ℝ} (h : DistGE F y D) (hD : D' ≤ D) :
    DistGE F y D' :=
  fun R hR => h R (hR.trans_le hD)

theorem DistGE.add {y z : HahnSeries ℝ k} {D : ℝ} (hy : DistGE F y D) (hz : DistGE F z D) :
    DistGE F (y + z) D := by
  intro R hR
  obtain ⟨e, he, h1⟩ := hy R hR
  obtain ⟨e', he', h2⟩ := hz R hR
  refine ⟨e + e', add_mem he he', ?_⟩
  have h : y + z - (e + e') = (y - e) + (z - e') := by abel
  rw [h]
  exact lt_orderTop_add h1 h2

theorem DistGE.mul {t y : HahnSeries ℝ k} {o D : ℝ} (ht : t ∈ F) (hto : t.orderTop = o)
    (hy : DistGE F y D) : DistGE F (t * y) (o + D) := by
  intro R hR
  obtain ⟨e, he, h1⟩ := hy (R - o) (by linarith)
  refine ⟨t * e, mul_mem ht he, ?_⟩
  rw [← mul_sub]
  have h := coe_lt_orderTop_mul hto.symm.le h1
  rwa [show o + (R - o) = R by ring] at h

theorem DistLE.add_mem {y a : HahnSeries ℝ k} {D : ℝ} (hy : DistLE F y D) (ha : a ∈ F) :
    DistLE F (a + y) D := by
  intro e he
  have h : a + y - e = y - (e - a) := by abel
  rw [h]
  exact hy _ (sub_mem he ha)

theorem DistLE.add_of_lt {y z : HahnSeries ℝ k} {D D' : ℝ} (hy : DistLE F y D)
    (hz : DistGE F z D') (hD : D < D') : DistLE F (y + z) D := by
  intro e he
  by_contra hlt
  push Not at hlt
  obtain ⟨e', he', h2⟩ := hz D hD
  have h3 : y - (e - e') = (y + z - e) - (z - e') := by abel
  have h4 := hy _ (sub_mem he he')
  rw [h3] at h4
  exact absurd (lt_orderTop_sub hlt h2) (not_lt.2 h4)

theorem DistLE.mul {t y : HahnSeries ℝ k} {o D : ℝ} (ht : t ∈ F) (hto : t.orderTop = o)
    (hy : DistLE F y D) : DistLE F (t * y) (o + D) := by
  intro e he
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at hto
  have h1 : t * y - e = t * (y - t⁻¹ * e) := by
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
  rw [h1, orderTop_mul, hto, WithTop.coe_add]
  exact add_le_add le_rfl (hy _ (mul_mem (inv_mem ht) he))

/-- Lemma 9.21.8, part 3: if `y ∈ H_Δ`, `dist(y, F) ≤ D` and `D ∉ Δ`, then `y ≠ 0` and
`ν(y) < D`. -/
theorem DistLE.order_lt {Δ : AddSubgroup ℝ} {y : HahnSeries ℝ k} {D : ℝ} (hy : DistLE F y D)
    (hyH : y ∈ HD k Δ) (hD : D ∉ Δ) : y ≠ 0 ∧ y.order < D := by
  have h0 := hy 0 (zero_mem _)
  rw [sub_zero] at h0
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at h0
  refine ⟨hy0, ?_⟩
  rw [← order_eq_orderTop_of_ne_zero hy0, WithTop.coe_le_coe] at h0
  refine lt_of_le_of_ne h0 fun h => hD ?_
  rw [← h]
  exact mem_HD.1 hyH (order_mem_support hy0)

end Dist

/-! ### Cosets of `Δ` in `Δ/2` (Lemma 9.21.5) -/

section Cosets

variable {Δ : AddSubgroup ℝ}

theorem coeff_eq_zero_of_not_mem {x : HahnSeries ℝ k} (hx : x ∈ HD k Δ) {g : ℝ} (hg : g ∉ Δ) :
    x.coeff g = 0 := by
  by_contra h
  exact hg (mem_HD.1 hx ((HahnSeries.mem_support _ _).2 h))

theorem half_not_mem (hΔ : IsOddIndex Δ) {a b : ℤ} (h : ¬(Even a ∧ Even b)) :
    ((a : ℝ) + b * √2) / 2 ∉ Δ := by
  intro hm
  apply h
  have h1 : ((a : ℝ) + b * √2) / 2 - (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * √2) / 2 ∈ Δ := by
    simpa using hm
  simpa using (hΔ.half_sub_half_mem_iff a b 0 0).1 h1

theorem one_half_not_mem (hΔ : IsOddIndex Δ) : (1 / 2 : ℝ) ∉ Δ := by
  have h := half_not_mem hΔ (a := 1) (b := 0) fun h => Int.not_even_one h.1
  convert h using 1
  push_cast
  ring_nf

theorem sqrt_two_half_not_mem (hΔ : IsOddIndex Δ) : √2 / 2 ∉ Δ := by
  have h := half_not_mem hΔ (a := 0) (b := 1) fun h => Int.not_even_one h.2
  convert h using 1
  push_cast
  ring_nf

theorem one_add_sqrt_two_half_not_mem (hΔ : IsOddIndex Δ) : 1 / 2 + √2 / 2 ∉ Δ := by
  have h := half_not_mem hΔ (a := 1) (b := 1) fun h => Int.not_even_one h.2
  convert h using 1
  push_cast
  ring_nf

theorem sqrt_two_half_sub_half_not_mem (hΔ : IsOddIndex Δ) : √2 / 2 - 1 / 2 ∉ Δ := by
  have h := half_not_mem hΔ (a := -1) (b := 1) fun h => Int.not_even_one h.2
  convert h using 1
  push_cast
  ring_nf

theorem not_mem_of_sub {c o z : ℝ} (hc : c ∉ Δ) (ho : o ∈ Δ) (h : z - o = c) : z ∉ Δ :=
  fun hz => hc (h ▸ sub_mem hz ho)

theorem not_mem_of_sub' {c o z : ℝ} (hc : c ∉ Δ) (ho : o ∈ Δ) (h : o - z = c) : z ∉ Δ :=
  fun hz => hc (h ▸ sub_mem ho hz)

/-- Lemma 9.21.5: each `g ∈ Δ` has `g/2 = h + r/2 + t√2/2` with `h ∈ Δ` and `r, t ∈ {0, 1}`. -/
theorem exists_half (hΔ : IsOddIndex Δ) {g : ℝ} (hg : g ∈ Δ) :
    ∃ h ∈ Δ, ∃ r t : ℤ, (r = 0 ∨ r = 1) ∧ (t = 0 ∨ t = 1) ∧
      g / 2 = h + r / 2 + t * (√2 / 2) := by
  obtain ⟨m, hm⟩ := hΔ.2
  obtain ⟨z, hz⟩ := mem_gamma0.1 (IsOddIndex.natCast_mul_mem hg)
  rw [hm, toR_apply] at hz
  obtain ⟨p, hp⟩ := Int.even_or_odd' z.re
  obtain ⟨q, hq⟩ := Int.even_or_odd' z.im
  have hh : (p : ℝ) + q * √2 - (m : ℝ) * g ∈ Δ := by
    refine sub_mem (hΔ.1 ?_) ?_
    · refine mem_gamma0.2 ⟨⟨p, q⟩, ?_⟩
      rw [toR_mk]
    · rw [← nsmul_eq_mul]
      exact Δ.nsmul_mem hg m
  refine ⟨_, hh, z.re - 2 * p, z.im - 2 * q, by omega, by omega, ?_⟩
  push_cast at hz ⊢
  linear_combination (-1 / 2 : ℝ) * hz

end Cosets

/-! ### Series along increasing sequences -/

section Series

theorem isPWO_range {f : ℕ → ℝ} (hf : StrictMono f) : (range f).IsPWO := by
  rw [← Set.image_univ]
  exact (Set.isPWO_of_wellQuasiOrderedLE _).image_of_monotone hf.monotone

variable (k) in
/-- The Hahn series `∑ₙ u^{f n}` for a strictly increasing sequence `f`. -/
noncomputable def ser (f : ℕ → ℝ) (hf : StrictMono f) : HahnSeries ℝ k where
  coeff := (range f).indicator fun _ => (1 : k)
  isPWO_support' := (isPWO_range hf).mono Set.support_indicator_subset

theorem coeff_ser {f : ℕ → ℝ} (hf : StrictMono f) (g : ℝ) :
    (ser k f hf).coeff g = (range f).indicator (fun _ => (1 : k)) g :=
  rfl

theorem ser_mem_HD {Δ : AddSubgroup ℝ} {f : ℕ → ℝ} (hf : StrictMono f) (hfΔ : ∀ n, f n ∈ Δ) :
    ser k f hf ∈ HD k Δ := by
  rw [mem_HD]
  intro g hg
  rw [HahnSeries.mem_support, coeff_ser] at hg
  obtain ⟨n, rfl⟩ : g ∈ range f := by
    by_contra h
    exact hg (indicator_of_notMem h _)
  exact hfΔ n

theorem coeff_sum_single (f : ℕ → ℝ) (N : ℕ) (g : ℝ) :
    (∑ i ∈ Finset.range N, single (f i) (1 : k)).coeff g =
      ∑ i ∈ Finset.range N, if g = f i then (1 : k) else 0 := by
  rw [coeff_sum]
  simp only [coeff_single]

/-- The distance from `∑ₙ u^{f n}` to `C_Δ` is at least the limit `α` of `f`: the partial sums
lie in `K_Δ`. -/
theorem distGE_ser {Δ : AddSubgroup ℝ} {f : ℕ → ℝ} (hf : StrictMono f) (hfΔ : ∀ n, f n ∈ Δ)
    {α : ℝ} (hα : ∀ R, R < α → ∃ n, R < f n) : DistGE (CD k Δ) (ser k f hf) α := by
  intro R hR
  obtain ⟨N, hN⟩ := hα R hR
  refine ⟨∑ i ∈ Finset.range N, single (f i) (1 : k),
    sum_mem fun i _ => single_mem_CD (hfΔ i) 1, ?_⟩
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 hN) ?_
  rw [le_orderTop_iff_forall]
  intro g hg
  have hg' : g < f N := by exact_mod_cast hg
  rw [coeff_sub, coeff_ser, coeff_sum_single]
  by_cases hgr : g ∈ range f
  · obtain ⟨n, rfl⟩ := hgr
    have hn : n < N := hf.lt_iff_lt.1 hg'
    rw [indicator_of_mem (mem_range_self n)]
    simp only [hf.injective.eq_iff, Finset.sum_ite_eq, Finset.mem_range, hn, ↓reduceIte, sub_self]
  · rw [indicator_of_notMem hgr, Finset.sum_eq_zero, sub_self]
    intro i _
    exact ite_eq_right_iff.2 fun h => (hgr ⟨i, h.symm⟩).elim

/-- The distance from `∑ₙ u^{f n}` to `C_Δ` is at most the limit `α ∉ Δ` of `f`. If some `e ∈ C_Δ`
had `ν(∑ₙ u^{f n} - e) > α`, then `α` would be a left accumulation point of the support of `e`,
so `α ∈ Δ` by Lemma 9.21.6. -/
theorem distLE_ser {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) {f : ℕ → ℝ} (hf : StrictMono f) {α : ℝ}
    (hlt : ∀ n, f n < α) (hα : ∀ R, R < α → ∃ n, R < f n) (hαΔ : α ∉ Δ) :
    DistLE (CD k Δ) (ser k f hf) α := by
  intro e he
  by_contra hcon
  push Not at hcon
  apply hαΔ
  refine (isGood_support_of_isInClosure_BD hΔ (mem_closureField.1 he)).2 α fun ε hε => ?_
  obtain ⟨n, hn⟩ := hα (α - ε) (by linarith)
  refine ⟨f n, ?_, hn, hlt n⟩
  have h0 := coeff_eq_zero_of_lt_orderTop (lt_trans (WithTop.coe_lt_coe.2 (hlt n)) hcon)
  rw [coeff_sub, coeff_ser, indicator_of_mem (mem_range_self n), sub_eq_zero] at h0
  rw [HahnSeries.mem_support, ← h0]
  exact one_ne_zero

/-- The exponents `(-λ^{2n+2} - 1)/2` of `P`. -/
noncomputable def fP (n : ℕ) : ℝ := (-lam ^ (2 * n + 2) - 1) / 2

/-- The exponents `(-λ^{2n+1} - 1 - √2)/2` of `Q`. -/
noncomputable def fQ (n : ℕ) : ℝ := (-lam ^ (2 * n + 1) - 1 - √2) / 2

theorem fP_strictMono : StrictMono fP := by
  intro m n h
  have := lam_pow_lt_lam_pow (show 2 * m + 2 < 2 * n + 2 by omega)
  unfold fP
  linarith

theorem fQ_strictMono : StrictMono fQ := by
  intro m n h
  have := lam_pow_lt_lam_pow (show 2 * m + 1 < 2 * n + 1 by omega)
  unfold fQ
  linarith

theorem fP_mem (n : ℕ) : fP n ∈ Gamma0 := by
  obtain ⟨y, hy, hy2⟩ := mem_two.1 (lam_pow_sub_mem_two (2 * n + 2))
  have h : fP n = -y - 1 - (((n : ℤ) + 1 : ℤ) : ℝ) * √2 := by
    unfold fP
    push_cast at hy2 ⊢
    linear_combination (1 / 2 : ℝ) * hy2
  rw [h]
  exact sub_mem (sub_mem (neg_mem hy) one_mem_gamma0) (gamma0_zsmul_mem sqrt_two_mem_gamma0 _)

theorem fQ_mem (n : ℕ) : fQ n ∈ Gamma0 := by
  obtain ⟨y, hy, hy2⟩ := mem_two.1 (lam_pow_sub_mem_two (2 * n + 1))
  have h : fQ n = -y - 1 - (((n : ℤ) + 1 : ℤ) : ℝ) * √2 := by
    unfold fQ
    push_cast at hy2 ⊢
    linear_combination (1 / 2 : ℝ) * hy2
  rw [h]
  exact sub_mem (sub_mem (neg_mem hy) one_mem_gamma0) (gamma0_zsmul_mem sqrt_two_mem_gamma0 _)

theorem fP_lt (n : ℕ) : fP n < -(1 / 2) := by
  have := lam_pow_pos (2 * n + 2)
  unfold fP
  linarith

theorem fQ_lt (n : ℕ) : fQ n < -(1 / 2 + √2 / 2) := by
  have := lam_pow_pos (2 * n + 1)
  unfold fQ
  linarith

theorem fP_tendsto (R : ℝ) (hR : R < -(1 / 2)) : ∃ n, R < fP n := by
  obtain ⟨K, hK⟩ := exists_lam_pow_lt (show 0 < -1 - 2 * R by linarith)
  refine ⟨K, ?_⟩
  have := hK (2 * K + 2) (by omega)
  unfold fP
  linarith

theorem fQ_tendsto (R : ℝ) (hR : R < -(1 / 2 + √2 / 2)) : ∃ n, R < fQ n := by
  obtain ⟨K, hK⟩ := exists_lam_pow_lt (show 0 < -1 - √2 - 2 * R by linarith)
  refine ⟨K, ?_⟩
  have := hK (2 * K + 1) (by omega)
  unfold fQ
  linarith

variable (k) in
/-- The series `P = ∑ₙ u^{(-λ^{2n+2} - 1)/2}`. -/
noncomputable def serP : HahnSeries ℝ k := ser k fP fP_strictMono

variable (k) in
/-- The series `Q = ∑ₙ u^{(-λ^{2n+1} - 1 - √2)/2}`. -/
noncomputable def serQ : HahnSeries ℝ k := ser k fQ fQ_strictMono

theorem serP_mem_HD {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) : serP k ∈ HD k Δ :=
  ser_mem_HD _ fun n => hΔ (fP_mem n)

theorem serQ_mem_HD {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) : serQ k ∈ HD k Δ :=
  ser_mem_HD _ fun n => hΔ (fQ_mem n)

theorem distGE_serP {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) : DistGE (CD k Δ) (serP k) (-(1 / 2)) :=
  distGE_ser _ (fun n => hΔ (fP_mem n)) fP_tendsto

theorem distGE_serQ {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) :
    DistGE (CD k Δ) (serQ k) (-(1 / 2 + √2 / 2)) :=
  distGE_ser _ (fun n => hΔ (fQ_mem n)) fQ_tendsto

theorem distLE_serP {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) : DistLE (CD k Δ) (serP k) (-(1 / 2)) :=
  distLE_ser hΔ.1 _ fP_lt fP_tendsto fun h => one_half_not_mem hΔ (by simpa using neg_mem h)

theorem distLE_serQ {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) :
    DistLE (CD k Δ) (serQ k) (-(1 / 2 + √2 / 2)) :=
  distLE_ser hΔ.1 _ fQ_lt fQ_tendsto fun h =>
    one_add_sqrt_two_half_not_mem hΔ (by simpa using neg_mem h)

end Series

/-! ### Square roots -/

section SqrtAlg

variable [CharP k 2] [PerfectRing k 2]

theorem sqrtHahn_eq_of_sq {x y : HahnSeries ℝ k} (h : y ^ 2 = x) : sqrtHahn x = y := by
  have h1 : (sqrtHahn x - y) ^ 2 = 0 := by
    linear_combination sqrtHahn_sq x - h + (y * (y - sqrtHahn x)) * two_eq_zero_hahn (k := k)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)

theorem sqrtHahn_add (x y : HahnSeries ℝ k) : sqrtHahn (x + y) = sqrtHahn x + sqrtHahn y :=
  sqrtHahn_eq_of_sq (by
    linear_combination sqrtHahn_sq x + sqrtHahn_sq y +
      (sqrtHahn x * sqrtHahn y) * two_eq_zero_hahn (k := k))

theorem sqrtHahn_mul (x y : HahnSeries ℝ k) : sqrtHahn (x * y) = sqrtHahn x * sqrtHahn y :=
  sqrtHahn_eq_of_sq (by rw [mul_pow, sqrtHahn_sq, sqrtHahn_sq])

theorem sqrtHahn_neg (x : HahnSeries ℝ k) : sqrtHahn (-x) = sqrtHahn x :=
  sqrtHahn_eq_of_sq (by linear_combination sqrtHahn_sq x + x * two_eq_zero_hahn (k := k))

theorem sqrtHahn_inv (x : HahnSeries ℝ k) : sqrtHahn x⁻¹ = x⁻¹ * sqrtHahn x := by
  refine sqrtHahn_eq_of_sq ?_
  rw [mul_pow, sqrtHahn_sq]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp

theorem sqrtHahn_zero : sqrtHahn (0 : HahnSeries ℝ k) = 0 :=
  sqrtHahn_eq_of_sq (by simp)

theorem sqrtHahn_one : sqrtHahn (1 : HahnSeries ℝ k) = 1 :=
  sqrtHahn_eq_of_sq (by simp)

theorem sqrtHahn_C (a : k) : sqrtHahn (C a) = C ((frobeniusEquiv k 2).symm a) :=
  sqrtHahn_eq_of_sq (by rw [← map_pow, frobeniusEquiv_symm_pow_p])

theorem sqrtHahn_single (g : ℝ) : sqrtHahn (single g (1 : k)) = single (g / 2) 1 :=
  sqrtHahn_eq_of_sq (by
    rw [single_pow, one_pow, nsmul_eq_mul]
    congr 1
    push_cast
    ring_nf)

/-- `Y^{1/2} = s₁ P + s₁ s₂ Q`. The support `{-λ^{m+1}/2}` of `Y^{1/2}` splits by the parity of
`m`, and `-λ^{m+1}/2 = 1/2 + fP n` for `m + 1 = 2n + 2`, `-λ^{m+1}/2 = (1 + √2)/2 + fQ n` for
`m + 1 = 2n + 1`. -/
theorem sqrtHahn_Y :
    sqrtHahn (Y k) = single (1 / 2) 1 * serP k + single (1 / 2) 1 * single (√2 / 2) 1 * serQ k := by
  rw [single_mul_single, one_mul]
  ext g
  rw [coeff_sqrtHahn, coeff_Y, coeff_add, coeff_single_mul, coeff_single_mul, one_mul, one_mul,
    serP, serQ, coeff_ser, coeff_ser]
  have hP : g - 1 / 2 ∈ range fP ↔ ∃ n, 2 * g = -lam ^ (2 * n + 2) :=
    ⟨fun ⟨n, hn⟩ => ⟨n, by unfold fP at hn; linarith⟩,
      fun ⟨n, hn⟩ => ⟨n, by unfold fP; linarith⟩⟩
  have hQ : g - (1 / 2 + √2 / 2) ∈ range fQ ↔ ∃ n, 2 * g = -lam ^ (2 * n + 1) :=
    ⟨fun ⟨n, hn⟩ => ⟨n, by unfold fQ at hn; linarith⟩,
      fun ⟨n, hn⟩ => ⟨n, by unfold fQ; linarith⟩⟩
  have hY : 2 * g ∈ ySupp ↔ ∃ n, 2 * g = -lam ^ (n + 1) :=
    ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩
  have hne : ∀ m n : ℕ, -lam ^ (2 * m + 2) ≠ -lam ^ (2 * n + 1) := by
    intro m n h
    have := lam_pow_injective (neg_inj.1 h)
    omega
  by_cases h1 : ∃ n, 2 * g = -lam ^ (2 * n + 2)
  · obtain ⟨n, hn⟩ := h1
    have hy : 2 * g ∈ ySupp := hY.2 ⟨2 * n + 1, hn⟩
    have hp : g - 1 / 2 ∈ range fP := hP.2 ⟨n, hn⟩
    have hq : g - (1 / 2 + √2 / 2) ∉ range fQ := by
      rw [hQ]
      rintro ⟨m, hm⟩
      exact hne n m (hn.symm.trans hm)
    rw [indicator_of_mem hy, indicator_of_mem hp, indicator_of_notMem hq, map_one, add_zero]
  · by_cases h2 : ∃ n, 2 * g = -lam ^ (2 * n + 1)
    · obtain ⟨n, hn⟩ := h2
      have hy : 2 * g ∈ ySupp := hY.2 ⟨2 * n, hn⟩
      have hp : g - 1 / 2 ∉ range fP := by
        rw [hP]
        exact h1
      have hq : g - (1 / 2 + √2 / 2) ∈ range fQ := hQ.2 ⟨n, hn⟩
      rw [indicator_of_mem hy, indicator_of_notMem hp, indicator_of_mem hq, map_one, zero_add]
    · have hy : 2 * g ∉ ySupp := by
        rw [hY]
        rintro ⟨m, hm⟩
        obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' m
        · exact h2 ⟨j, by rw [hm, hj]⟩
        · exact h1 ⟨j, by rw [hm, hj]⟩
      have hp : g - 1 / 2 ∉ range fP := by
        rw [hP]
        exact h1
      have hq : g - (1 / 2 + √2 / 2) ∉ range fQ := by
        rw [hQ]
        exact h2
      rw [indicator_of_notMem hy, indicator_of_notMem hp, indicator_of_notMem hq, map_zero,
        add_zero]

end SqrtAlg

/-! ### The ring `B_Δ[V, s₂, s₁]` -/

section Tower

/-- The ring `N + tN` for `t² ∈ N`. -/
def adjRing (N : Subring (HahnSeries ℝ k)) (t : HahnSeries ℝ k) (ht : t * t ∈ N) :
    Subring (HahnSeries ℝ k) where
  carrier := {x | ∃ a ∈ N, ∃ b ∈ N, x = a + t * b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a * a' + t * t * (b * b'), add_mem (mul_mem ha ha') (mul_mem ht (mul_mem hb hb')),
      a * b' + b * a', add_mem (mul_mem ha hb') (mul_mem hb ha'), by ring⟩
  one_mem' := ⟨1, one_mem _, 0, zero_mem _, by ring⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by ring⟩
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by ring⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, neg_mem ha, -b, neg_mem hb, by ring⟩

theorem mem_adjRing {N : Subring (HahnSeries ℝ k)} {t : HahnSeries ℝ k} {ht : t * t ∈ N}
    {x : HahnSeries ℝ k} : x ∈ adjRing N t ht ↔ ∃ a ∈ N, ∃ b ∈ N, x = a + t * b :=
  Iff.rfl

theorem le_adjRing (N : Subring (HahnSeries ℝ k)) (t : HahnSeries ℝ k) (ht : t * t ∈ N) :
    N ≤ adjRing N t ht :=
  fun a ha => ⟨a, ha, 0, zero_mem _, by ring⟩

theorem self_mem_adjRing (N : Subring (HahnSeries ℝ k)) (t : HahnSeries ℝ k) (ht : t * t ∈ N) :
    t ∈ adjRing N t ht :=
  ⟨0, zero_mem _, 1, one_mem _, by ring⟩

theorem single_half_sq_mem {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) {g : ℝ} (hg : g ∈ Gamma0) :
    single (g / 2) (1 : k) * single (g / 2) 1 ∈ BD k Δ := by
  rw [single_mul_single, one_mul, add_halves]
  exact KD_le_BD Δ (single_one_mem_KD (hΔ hg))

variable [CharP k 2] [PerfectRing k 2]

theorem sqrtHahn_Y_sq_mem (Δ : AddSubgroup ℝ) :
    sqrtHahn (Y k) * sqrtHahn (Y k) ∈ (BD k Δ).toSubring := by
  rw [← sq, sqrtHahn_sq]
  exact Y_mem_BD Δ

variable (k) in
/-- The ring `B_Δ[V]` with `V = Y^{1/2}`. -/
noncomputable def ring1 (Δ : AddSubgroup ℝ) : Subring (HahnSeries ℝ k) :=
  adjRing (BD k Δ).toSubring (sqrtHahn (Y k)) (sqrtHahn_Y_sq_mem Δ)

theorem BD_le_ring1 (Δ : AddSubgroup ℝ) {x : HahnSeries ℝ k} (hx : x ∈ BD k Δ) :
    x ∈ ring1 k Δ :=
  le_adjRing _ _ _ hx

variable (k) in
/-- The ring `B_Δ[V, s₂]` with `s₂ = u^{√2/2}`. -/
noncomputable def ring2 {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) : Subring (HahnSeries ℝ k) :=
  adjRing (ring1 k Δ) (single (√2 / 2) 1)
    (BD_le_ring1 Δ (single_half_sq_mem hΔ sqrt_two_mem_gamma0))

theorem BD_le_ring2 {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) {x : HahnSeries ℝ k}
    (hx : x ∈ BD k Δ) : x ∈ ring2 k hΔ :=
  le_adjRing _ _ _ (BD_le_ring1 Δ hx)

variable (k) in
/-- The ring `M = B_Δ[V, s₂, s₁]` with `s₁ = u^{1/2}`. -/
noncomputable def tower {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) : Subring (HahnSeries ℝ k) :=
  adjRing (ring2 k hΔ) (single (1 / 2) 1) (BD_le_ring2 hΔ (single_half_sq_mem hΔ one_mem_gamma0))

theorem BD_le_tower {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) {x : HahnSeries ℝ k}
    (hx : x ∈ BD k Δ) : x ∈ tower k hΔ :=
  le_adjRing _ _ _ (BD_le_ring2 hΔ hx)

theorem V_mem_tower {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) : sqrtHahn (Y k) ∈ tower k hΔ :=
  le_adjRing _ _ _ (le_adjRing _ _ _ (self_mem_adjRing _ _ _))

theorem s2_mem_tower {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) :
    single (√2 / 2) (1 : k) ∈ tower k hΔ :=
  le_adjRing _ _ _ (self_mem_adjRing _ _ _)

theorem s1_mem_tower {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) :
    single (1 / 2) (1 : k) ∈ tower k hΔ :=
  self_mem_adjRing _ _ _

/-- `u^{g/2} ∈ M` for `g ∈ Δ`, by Lemma 9.21.5 (`exists_half`). -/
theorem single_half_mem_tower {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) {g : ℝ} (hg : g ∈ Δ) :
    single (g / 2) (1 : k) ∈ tower k hΔ.1 := by
  obtain ⟨h, hh, r, t, hr, ht, he⟩ := exists_half hΔ hg
  have hsplit : single (g / 2) (1 : k) =
      single h 1 * single ((r : ℝ) / 2) 1 * single ((t : ℝ) * (√2 / 2)) 1 := by
    rw [single_mul_single, single_mul_single, one_mul, one_mul, he]
  rw [hsplit]
  refine mul_mem (mul_mem (BD_le_tower hΔ.1 (KD_le_BD Δ (single_one_mem_KD hh))) ?_) ?_
  · rcases hr with rfl | rfl
    · simp only [Int.cast_zero, zero_div, single_zero_one]
      exact one_mem _
    · simp only [Int.cast_one]
      exact s1_mem_tower hΔ.1
  · rcases ht with rfl | rfl
    · simp only [Int.cast_zero, zero_mul, single_zero_one]
      exact one_mem _
    · simp only [Int.cast_one, one_mul]
      exact s2_mem_tower hΔ.1

/-- The elements `c ∈ B_Δ` with `√c ∈ M`, as a subfield. -/
noncomputable def sqrtSub {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) : Subfield (HahnSeries ℝ k) where
  carrier := {c | c ∈ BD k Δ ∧ sqrtHahn c ∈ tower k hΔ}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [sqrtHahn_mul]; exact mul_mem ha' hb'⟩
  one_mem' := ⟨one_mem _, by rw [sqrtHahn_one]; exact one_mem _⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [sqrtHahn_add]; exact add_mem ha' hb'⟩
  zero_mem' := ⟨zero_mem _, by rw [sqrtHahn_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨neg_mem ha, by rw [sqrtHahn_neg]; exact ha'⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨inv_mem ha, by rw [sqrtHahn_inv]; exact mul_mem (BD_le_tower hΔ (inv_mem ha)) ha'⟩

/-- The square root of each element of `B_Δ` lies in `M = B_Δ[V, s₂, s₁]`. -/
theorem sqrtHahn_mem_tower {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) {c : HahnSeries ℝ k}
    (hc : c ∈ BD k Δ) : sqrtHahn c ∈ tower k hΔ.1 := by
  have hK : KD k Δ ≤ sqrtSub hΔ.1 := by
    rw [KD, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨g, hg, rfl⟩)
    · refine ⟨KD_le_BD Δ (C_mem_KD a), ?_⟩
      rw [sqrtHahn_C]
      exact BD_le_tower hΔ.1 (KD_le_BD Δ (C_mem_KD _))
    · refine ⟨KD_le_BD Δ (single_one_mem_KD hg), ?_⟩
      rw [sqrtHahn_single]
      exact single_half_mem_tower hΔ hg
  have hB : BD k Δ ≤ sqrtSub hΔ.1 := by
    rw [BD, Subfield.closure_le]
    refine Set.insert_subset ⟨Y_mem_BD Δ, V_mem_tower hΔ.1⟩ hK
  exact (hB hc).2

/-- Each element of `M` is `x₀ + s₁ x₁ + s₂ x₂ + s₁ s₂ x₃` with `x₁, x₃ ∈ H_Δ`,
`x₀ = a + n₀ P + n₁ s₂² Q` and `x₂ = a' + n₀ Q + n₁ P` for `a, a', n₀, n₁ ∈ B_Δ`. -/
theorem exists_decomp {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) {η : HahnSeries ℝ k}
    (hη : η ∈ tower k hΔ) :
    ∃ a ∈ BD k Δ, ∃ a' ∈ BD k Δ, ∃ n0 ∈ BD k Δ, ∃ n1 ∈ BD k Δ, ∃ x1 ∈ HD k Δ, ∃ x3 ∈ HD k Δ,
      η = (a + n0 * serP k + n1 * (single (√2 / 2) 1 * single (√2 / 2) 1) * serQ k) +
        single (1 / 2) 1 * x1 +
        single (√2 / 2) 1 * (a' + n0 * serQ k + n1 * serP k) +
        single (1 / 2) 1 * single (√2 / 2) 1 * x3 := by
  obtain ⟨p, hp, q, hq, rfl⟩ := hη
  obtain ⟨p0, hp0, p1, hp1, rfl⟩ := hp
  obtain ⟨q0, hq0, q1, hq1, rfl⟩ := hq
  obtain ⟨a00, h00, b00, g00, rfl⟩ := hp0
  obtain ⟨a01, h01, b01, g01, rfl⟩ := hp1
  obtain ⟨a10, h10, b10, g10, rfl⟩ := hq0
  obtain ⟨a11, h11, b11, g11, rfl⟩ := hq1
  have hu1 : single (1 / 2) (1 : k) * single (1 / 2) 1 ∈ BD k Δ :=
    single_half_sq_mem hΔ one_mem_gamma0
  have hu2 : single (√2 / 2) (1 : k) * single (√2 / 2) 1 ∈ BD k Δ :=
    single_half_sq_mem hΔ sqrt_two_mem_gamma0
  have hBH := BD_le_HD (k := k) hΔ
  have hP := serP_mem_HD (k := k) hΔ
  have hQ := serQ_mem_HD (k := k) hΔ
  refine ⟨a00, h00, a01, h01, single (1 / 2) 1 * single (1 / 2) 1 * b10, mul_mem hu1 g10,
    single (1 / 2) 1 * single (1 / 2) 1 * b11, mul_mem hu1 g11,
    a10 + b00 * serP k + single (√2 / 2) 1 * single (√2 / 2) 1 * b01 * serQ k,
    add_mem (add_mem (hBH h10) (mul_mem (hBH g00) hP))
      (mul_mem (mul_mem (hBH hu2) (hBH g01)) hQ),
    a11 + b00 * serQ k + b01 * serP k,
    add_mem (add_mem (hBH h11) (mul_mem (hBH g00) hQ)) (mul_mem (hBH g01) hP), ?_⟩
  rw [sqrtHahn_Y]
  ring

end Tower

/-! ### The best approximation -/

section Best

variable {Δ : AddSubgroup ℝ}

/-- Let `x₀ ∈ H_Δ`, and let `w` have no support point in `Δ`. If some `d ∈ C_Δ` has
`ν(x₀ - d) ≥ ν(w)`, then `d` is a best approximation of `x₀ + w` in `C_Δ`. -/
theorem not_noBestApprox_of_split (hΔ : Gamma0 ≤ Δ) {x0 w : HahnSeries ℝ k} (hx0 : x0 ∈ HD k Δ)
    (hw : ∀ g ∈ Δ, w.coeff g = 0) (hd : ∃ d ∈ CD k Δ, w.orderTop ≤ (x0 - d).orderTop) :
    ¬NoBestApprox (CD k Δ) (x0 + w) := by
  intro h
  obtain ⟨d, hd, hle⟩ := hd
  obtain ⟨e', he', hlt⟩ := h d hd
  have h1 : w.orderTop ≤ (x0 + w - d).orderTop := by
    rw [show x0 + w - d = (x0 - d) + w by abel]
    exact le_orderTop_add hle le_rfl
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [orderTop_zero, top_le_iff] at h1
    rw [h1] at hlt
    exact not_top_lt hlt
  · have hc : w.coeff w.order ≠ 0 := fun h0 => hw0 (coeff_order_eq_zero.1 h0)
    have hg : w.order ∉ Δ := fun hg => hc (hw _ hg)
    have h2 : (x0 + w - e').orderTop ≤ w.order := by
      apply orderTop_le_of_coeff_ne_zero
      rw [show x0 + w - e' = (x0 - e') + w by abel, coeff_add,
        coeff_eq_zero_of_not_mem (sub_mem hx0 (CD_le_HD hΔ he')) hg, zero_add]
      exact hc
    rw [← order_eq_orderTop_of_ne_zero hw0] at h1
    exact absurd (hlt.trans_le h2) (not_lt.2 h1)

theorem coeff_rest (x1 x2 x3 : HahnSeries ℝ k) (g : ℝ) :
    (single (1 / 2) 1 * x1 + single (√2 / 2) 1 * x2 +
      single (1 / 2) 1 * single (√2 / 2) 1 * x3).coeff g =
      x1.coeff (g - 1 / 2) + x2.coeff (g - √2 / 2) + x3.coeff (g - (1 / 2 + √2 / 2)) := by
  rw [single_mul_single, one_mul, coeff_add, coeff_add, coeff_single_mul, coeff_single_mul,
    coeff_single_mul, one_mul, one_mul, one_mul]

theorem orderTop_of_ne_zero' {x : HahnSeries ℝ k} (hx : x ≠ 0) : x.orderTop = x.order :=
  (order_eq_orderTop_of_ne_zero hx).symm

theorem orderTop_mul_u2 {x : HahnSeries ℝ k} (hx : x ≠ 0) :
    (x * (single (√2 / 2) (1 : k) * single (√2 / 2) 1)).orderTop =
      ((x.order + √2 : ℝ) : WithTop ℝ) := by
  rw [single_mul_single, one_mul, add_halves, orderTop_mul, orderTop_single one_ne_zero,
    orderTop_of_ne_zero' hx, WithTop.coe_add]

/-- Step 4 of the proof of Theorem 9.21.9. Let `x₀ = a + n₀ P + n₁ u^{√2} Q` and
`x₂ = a' + n₀ Q + n₁ P` with `a, a', n₀, n₁ ∈ C_Δ` and `(n₀, n₁) ≠ 0`. Then `x₂ ≠ 0`, and some
`d ∈ C_Δ` has `ν(x₀ - d) > √2/2 + ν(x₂)`. -/
theorem exists_close (hΔ : IsOddIndex Δ) {a a' n0 n1 : HahnSeries ℝ k} (ha : a ∈ CD k Δ)
    (ha' : a' ∈ CD k Δ) (hn0 : n0 ∈ CD k Δ) (hn1 : n1 ∈ CD k Δ) (hn : n0 ≠ 0 ∨ n1 ≠ 0) :
    a' + n0 * serQ k + n1 * serP k ≠ 0 ∧ ∃ d ∈ CD k Δ,
      ((√2 / 2 + (a' + n0 * serQ k + n1 * serP k).order : ℝ) : WithTop ℝ) <
        (a + n0 * serP k + n1 * (single (√2 / 2) 1 * single (√2 / 2) 1) * serQ k - d).orderTop := by
  set u2 : HahnSeries ℝ k := single (√2 / 2) 1 * single (√2 / 2) 1 with hu2def
  have hu2 : u2 ∈ CD k Δ := le_closureField _ (single_half_sq_mem hΔ.1 sqrt_two_mem_gamma0)
  have hCH := CD_le_HD (k := k) hΔ.1
  have hx2H : a' + n0 * serQ k + n1 * serP k ∈ HD k Δ :=
    add_mem (add_mem (hCH ha') (mul_mem (hCH hn0) (serQ_mem_HD hΔ.1)))
      (mul_mem (hCH hn1) (serP_mem_HD hΔ.1))
  have hord : ∀ n ∈ CD k Δ, n ≠ 0 → n.order ∈ Δ := fun n hn h0 =>
    mem_HD.1 (hCH hn) (order_mem_support h0)
  -- the conclusion from two distance bounds
  suffices H : ∃ D1 D2 : ℝ,
      DistGE (CD k Δ) (a + n0 * serP k + n1 * u2 * serQ k) D1 ∧
      DistLE (CD k Δ) (a' + n0 * serQ k + n1 * serP k) D2 ∧ D2 ∉ Δ ∧ √2 / 2 + D2 = D1 by
    obtain ⟨D1, D2, hGE, hLE, hD2, hD⟩ := H
    obtain ⟨hx0, hlt⟩ := hLE.order_lt hx2H hD2
    refine ⟨hx0, ?_⟩
    exact hGE _ (by linarith)
  have hzero : ∀ D : ℝ, DistGE (CD k Δ) (0 : HahnSeries ℝ k) D := fun D =>
    distGE_of_mem (zero_mem _) D
  by_cases hA : n0 ≠ 0 ∧ (n1 = 0 ∨ n0.order - 1 / 2 < n1.order + √2 / 2 - 1 / 2)
  · obtain ⟨h0, h1⟩ := hA
    refine ⟨n0.order + -(1 / 2), n0.order + -(1 / 2 + √2 / 2), ?_, ?_, ?_, by ring⟩
    · refine (DistGE.add (DistGE.add (distGE_of_mem ha _)
        (DistGE.mul hn0 (orderTop_of_ne_zero' h0) (distGE_serP hΔ.1))) ?_)
      by_cases h1z : n1 = 0
      · rw [h1z, zero_mul, zero_mul]
        exact hzero _
      · have h1' := h1.resolve_left h1z
        refine (DistGE.mul (mul_mem hn1 hu2) (orderTop_mul_u2 h1z) (distGE_serQ hΔ.1)).mono ?_
        linarith
    · obtain ⟨D', hD', hGE'⟩ : ∃ D' : ℝ, n0.order + -(1 / 2 + √2 / 2) < D' ∧
          DistGE (CD k Δ) (n1 * serP k) D' := by
        by_cases h1z : n1 = 0
        · refine ⟨n0.order + -(1 / 2 + √2 / 2) + 1, by linarith, ?_⟩
          rw [h1z, zero_mul]
          exact hzero _
        · have h1' := h1.resolve_left h1z
          exact ⟨_, by linarith, DistGE.mul hn1 (orderTop_of_ne_zero' h1z) (distGE_serP hΔ.1)⟩
      rw [add_assoc]
      exact DistLE.add_mem (DistLE.add_of_lt
        (DistLE.mul hn0 (orderTop_of_ne_zero' h0) (distLE_serQ hΔ)) hGE' hD') ha'
    · exact not_mem_of_sub' (one_add_sqrt_two_half_not_mem hΔ) (hord n0 hn0 h0) (by ring)
  · by_cases hB : n1 ≠ 0 ∧ (n0 = 0 ∨ n1.order + √2 / 2 - 1 / 2 < n0.order - 1 / 2)
    · obtain ⟨h1, h0⟩ := hB
      refine ⟨n1.order + √2 + -(1 / 2 + √2 / 2), n1.order + -(1 / 2), ?_, ?_, ?_, by ring⟩
      · refine DistGE.add (DistGE.add (distGE_of_mem ha _) ?_)
          (DistGE.mul (mul_mem hn1 hu2) (orderTop_mul_u2 h1) (distGE_serQ hΔ.1))
        by_cases h0z : n0 = 0
        · rw [h0z, zero_mul]
          exact hzero _
        · have h0' := h0.resolve_left h0z
          refine (DistGE.mul hn0 (orderTop_of_ne_zero' h0z) (distGE_serP hΔ.1)).mono ?_
          linarith
      · obtain ⟨D', hD', hGE'⟩ : ∃ D' : ℝ, n1.order + -(1 / 2) < D' ∧
            DistGE (CD k Δ) (n0 * serQ k) D' := by
          by_cases h0z : n0 = 0
          · refine ⟨n1.order + -(1 / 2) + 1, by linarith, ?_⟩
            rw [h0z, zero_mul]
            exact hzero _
          · have h0' := h0.resolve_left h0z
            exact ⟨_, by linarith, DistGE.mul hn0 (orderTop_of_ne_zero' h0z) (distGE_serQ hΔ.1)⟩
        rw [add_assoc, add_comm (n0 * serQ k)]
        exact DistLE.add_mem (DistLE.add_of_lt
          (DistLE.mul hn1 (orderTop_of_ne_zero' h1) (distLE_serP hΔ)) hGE' hD') ha'
      · exact not_mem_of_sub' (one_half_not_mem hΔ) (hord n1 hn1 h1) (by ring)
    · exfalso
      have h0 : n0 ≠ 0 := by
        rintro rfl
        exact hB ⟨hn.resolve_left (not_not.2 rfl), Or.inl rfl⟩
      have h1 : n1 ≠ 0 := by
        rintro rfl
        exact hA ⟨h0, Or.inl rfl⟩
      have hlt1 : ¬(n0.order - 1 / 2 < n1.order + √2 / 2 - 1 / 2) := fun h => hA ⟨h0, Or.inr h⟩
      have hlt2 : ¬(n1.order + √2 / 2 - 1 / 2 < n0.order - 1 / 2) := fun h => hB ⟨h1, Or.inr h⟩
      have h3 := not_lt.1 hlt1
      have h4 := not_lt.1 hlt2
      exact sqrt_two_half_not_mem hΔ
        (by convert sub_mem (hord n0 hn0 h0) (hord n1 hn1 h1) using 1; linarith)

end Best

/-! ### Theorem 9.21.9 for `C_Δ` -/

section Main

variable [CharP k 2] [PerfectRing k 2] {Δ : AddSubgroup ℝ}

/-- **Theorem 9.21.9 for the square roots of `B_Δ`.** For `c ∈ B_Δ`, the set `ν(√c - C_Δ)` has a
largest element. -/
theorem not_noBestApprox_sqrtHahn (hΔ : IsOddIndex Δ) {c : HahnSeries ℝ k} (hc : c ∈ BD k Δ) :
    ¬NoBestApprox (CD k Δ) (sqrtHahn c) := by
  obtain ⟨a, ha, a', ha', n0, hn0, n1, hn1, x1, hx1, x3, hx3, he⟩ :=
    exists_decomp hΔ.1 (sqrtHahn_mem_tower hΔ hc)
  have hCH := CD_le_HD (k := k) hΔ.1
  have hBC : ∀ x ∈ BD k Δ, x ∈ CD k Δ := fun x hx => le_closureField _ hx
  have hu2 : single (√2 / 2) (1 : k) * single (√2 / 2) 1 ∈ CD k Δ :=
    hBC _ (single_half_sq_mem hΔ.1 sqrt_two_mem_gamma0)
  rw [he, add_assoc, add_assoc, ← add_assoc (single (1 / 2) 1 * x1)]
  set x2 := a' + n0 * serQ k + n1 * serP k with hx2
  have hx2H : x2 ∈ HD k Δ :=
    add_mem (add_mem (hCH (hBC _ ha')) (mul_mem (hCH (hBC _ hn0)) (serQ_mem_HD hΔ.1)))
      (mul_mem (hCH (hBC _ hn1)) (serP_mem_HD hΔ.1))
  refine not_noBestApprox_of_split hΔ.1 ?_ ?_ ?_
  · exact add_mem (add_mem (hCH (hBC _ ha)) (mul_mem (hCH (hBC _ hn0)) (serP_mem_HD hΔ.1)))
      (mul_mem (mul_mem (hCH (hBC _ hn1)) (hCH hu2)) (serQ_mem_HD hΔ.1))
  · intro g hg
    rw [coeff_rest, coeff_eq_zero_of_not_mem hx1 (not_mem_of_sub' (one_half_not_mem hΔ) hg
      (by ring)), coeff_eq_zero_of_not_mem hx2H (not_mem_of_sub' (sqrt_two_half_not_mem hΔ) hg
      (by ring)), coeff_eq_zero_of_not_mem hx3 (not_mem_of_sub' (one_add_sqrt_two_half_not_mem hΔ)
      hg (by ring)), add_zero, add_zero]
  · by_cases hn : n0 = 0 ∧ n1 = 0
    · refine ⟨a, hBC _ ha, ?_⟩
      rw [hn.1, hn.2]
      simp
    · obtain ⟨hx20, d, hd, hlt⟩ := exists_close hΔ (hBC _ ha) (hBC _ ha') (hBC _ hn0)
        (hBC _ hn1) (not_and_or.1 hn)
      refine ⟨d, hd, le_trans ?_ hlt.le⟩
      apply orderTop_le_of_coeff_ne_zero
      have ho := mem_HD.1 hx2H (order_mem_support hx20)
      rw [coeff_rest, coeff_eq_zero_of_not_mem hx1
          (not_mem_of_sub (sqrt_two_half_sub_half_not_mem hΔ) ho (by ring)),
        coeff_eq_zero_of_not_mem hx3 (not_mem_of_sub' (one_half_not_mem hΔ) ho (by ring)),
        zero_add, add_zero, add_sub_cancel_left]
      exact fun h0 => hx20 (coeff_order_eq_zero.1 h0)

/-- **Theorem 9.21.9 for `C_Δ`.** For `Δ` of odd index, no `η` with `η² ∈ C_Δ` has
`NoBestApprox C_Δ η`. Let `ν(η - e) ≤ R₀` for all `e ∈ C_Δ` (else `η ∈ C_Δ`, since `C_Δ` is
closed). Take `c' ∈ B_Δ` with `ν(η² - c') > 2R₀` and put `η' = √c'`. Then `ν(η - η') > R₀`, so
`ν(η' - e) = ν(η - e)` for each `e ∈ C_Δ`. This contradicts `not_noBestApprox_sqrtHahn`. -/
theorem noImmediateSqrt (hΔ : IsOddIndex Δ) : NoImmediateSqrt k Δ := by
  intro η hη hnb
  have hηC : η ∉ CD k Δ := not_mem_of_noBestApprox hnb
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, ∀ e ∈ CD k Δ, (η - e).orderTop ≤ R0 := by
    by_contra hcon
    push Not at hcon
    exact hηC (mem_closureField_of_isInClosure hcon)
  obtain ⟨c', hc', hcc⟩ := mem_closureField.1 hη (2 * R0)
  have hsq : (η - sqrtHahn c') ^ 2 = η ^ 2 - c' := by
    linear_combination sqrtHahn_sq c' + (c' - η * sqrtHahn c') * two_eq_zero_hahn (k := k)
  have hclose : (R0 : WithTop ℝ) < (η - sqrtHahn c').orderTop := by
    by_contra hle
    push Not at hle
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have h2 := orderTop_pow hr.symm 2
    rw [hsq] at h2
    rw [h2] at hcc
    rw [← hr] at hle
    have h3 : 2 * R0 < (2 : ℕ) * r := by exact_mod_cast hcc
    have h4 : r ≤ R0 := by exact_mod_cast hle
    push_cast at h3
    linarith
  have hkey : ∀ e ∈ CD k Δ, (sqrtHahn c' - e).orderTop = (η - e).orderTop := by
    intro e he
    have h : sqrtHahn c' - e = (η - e) + (sqrtHahn c' - η) := by abel
    rw [h]
    refine orderTop_add_eq_left ((hR0 e he).trans_lt ?_)
    rwa [orderTop_sub_comm]
  refine not_noBestApprox_sqrtHahn hΔ hc' fun e he => ?_
  obtain ⟨e', he', hlt⟩ := hnb e he
  exact ⟨e', he', by rw [hkey e he, hkey e' he']; exact hlt⟩

end Main

/-- **Theorem 9.21.9 for `C_Δ`, for each `Δ` of odd index.** -/
theorem noImmediateSqrtAllOdd [CharP k 2] [PerfectRing k 2] : NoImmediateSqrtAllOdd k :=
  fun _ hΔ => noImmediateSqrt hΔ

/-- **Corollary 9.31.7 from Proposition 9.21.12.** With `noImmediateSqrtAllOdd`, the only open
statement left is `ArtinSchreierReduction`. -/
theorem algMaxStatement_of_artinSchreierReduction
    (h : ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k], ArtinSchreierReduction k) :
    AlgMaxStatement :=
  algMaxStatement_of_open fun k _ _ _ => ⟨h k, noImmediateSqrtAllOdd⟩

end Singularity.T5NoImmediateSqrt
