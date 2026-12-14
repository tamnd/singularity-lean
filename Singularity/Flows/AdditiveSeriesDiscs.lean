/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.AdditiveDiscs

/-!
# Additive power series on discs

Theorem 5.4.5 of Volume 10 of the handbook. Let `κ` be algebraically closed of characteristic `p`, let `Ω̂ = κ((t^ℝ))` with the absolute value `|f| = exp(-ord f)` (`Singularity.Charts.absVal`), and let `S = ∑_i a_i T^{p^i}` be an additive power series over `Ω̂` that converges on `D(0, r)`, with `a_0 ≠ 0` and `r > 0`. Let `p^N` be the largest `p^i` with `|a_i| r^{p^i} = ρ_S(r)`.

* (a) `S(D(0, r)) = D(0, ρ_S(r))` and `S(D^-(0, r)) = D^-(0, ρ_S(r))`.
* (b) The zeros of `S` in `D(0, r)` form an additive group, so an `𝔽_p`-vector space, of `p^N` elements, and for `|c| ≤ ρ_S(r)` the solutions of `S(z) = c` in `D(0, r)` form a coset of it.

## Main definitions

* `Singularity.AdditiveSeries.truncation p a M`: the truncation `A_M = ∑_{i ≤ M} a_i T^{p^i}`.

## Main results

* `Singularity.AdditiveSeries.ConvergesOn.absVal_eval_sub_partialSum_lt`: if `|a_i| r^{p^i} < ε` for all `i ≥ m`, then `|S(z) - ∑_{i < m} a_i z^{p^i}| < ε` on `D(0, r)`.
* `Singularity.AdditiveSeries.ConvergesOn.exists_dom`, `Singularity.AdditiveSeries.ConvergesOn.absVal_eval_eq` and `Singularity.AdditiveSeries.ConvergesOn.exists_eval_eq_of_dom`: Step 1, a small disc `D(0, s)` that `S` maps onto `D(0, |a_0| s)` by the dilation `|S(u)| = |a_0| |u|`.
* `Singularity.AdditiveSeries.ConvergesOn.image_closedDisc` and `Singularity.AdditiveSeries.ConvergesOn.image_openDisc`: Theorem 5.4.5(a).
* `Singularity.AdditiveSeries.ConvergesOn.exists_addSubgroup`, `Singularity.AdditiveSeries.ConvergesOn.ncard_zeros` and `Singularity.AdditiveSeries.ConvergesOn.exists_eq_image_add`: Theorem 5.4.5(b).

## The proof

The proof is the book's, except in Step 1. Choose `0 < s ≤ r` with `|a_0| s > |a_i| s^{p^i}` for all `i ≥ 1`. Then `|S(u)| = |a_0| |u|` on `D(0, s)`. The book solves `S(u) = d` for `|d| ≤ |a_0| s` by a contraction. Here every truncation `A_M` maps `D(0, s)` onto `D(0, |a_0| s)` by Theorem 5.4.4(c), and the solutions `u_M` of `A_M(u_M) = d` form a Cauchy sequence, since `|S(u_M) - d| = |(S - A_M)(u_M)|` tends to `0` and `S` is a dilation on `D(0, s)`. Its limit (Theorem 5.1.5(b), `Singularity.Charts.exists_limit_absVal`) solves `S(u) = d`.

For (a), take `M` so large that `A_M` has the radius function of `S` at `r` and `|a_i| r^{p^i} < |a_0| s` for `i > M`. Theorem 5.4.4(a) gives `A_M(z₀) = c` with `z₀ ∈ D(0, r)`, and `|c - S(z₀)| < |a_0| s`, so Step 1 corrects `z₀` by some `u ∈ D(0, s)`. For (b), the zeros of `A_M` in `D(0, r)` are `p^N` by Theorem 5.4.4(b), and the map `w ↦ w + u_w`, with `u_w ∈ D(0, s)` and `S(u_w) = -S(w)`, is a bijection onto the zeros of `S` in `D(0, r)`: two zeros of `S`, or of `A_M`, at distance at most `s` are equal, since both maps are dilations on `D(0, s)`.
-/

open Polynomial NNReal Filter Topology Singularity.Charts

namespace Singularity.AdditiveSeries

variable {κ : Type*} [Field κ] (p : ℕ)

/-- **Theorem 5.4.5, Step 2.** The truncation `A_M = ∑_{i ≤ M} a_i T^{p^i}` of the additive power series `S = ∑_i a_i T^{p^i}`. -/
noncomputable def truncation (a : ℕ → HahnSeries ℝ κ) (M : ℕ) : (HahnSeries ℝ κ)[X] :=
  ∑ i ∈ Finset.range (M + 1), C (a i) * X ^ p ^ i

variable {p} [hp : Fact p.Prime] {a : ℕ → HahnSeries ℝ κ} {r : ℝ≥0}

/-! ### Truncations -/

omit hp in
/-- The coefficients of the truncation `A_M`. -/
theorem coeff_truncation (M n : ℕ) :
    (truncation p a M).coeff n = ∑ i ∈ Finset.range (M + 1), if n = p ^ i then a i else 0 := by
  simp [truncation, finsetSum_coeff]

omit hp in
/-- The truncation `A_M` is a `p`-polynomial. -/
theorem isPPolynomial_truncation (M : ℕ) : IsPPolynomial p (truncation p a M) := fun n hn => by
  rw [coeff_truncation] at hn
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  split_ifs at hi with hni
  · exact ⟨i, hni⟩
  · exact absurd rfl hi

/-- The coefficient of `T^{p^i}` in the truncation `A_M` is `a_i` for `i ≤ M`, and `0` otherwise. -/
theorem coeff_truncation_pow (M i : ℕ) :
    (truncation p a M).coeff (p ^ i) = if i ≤ M then a i else 0 := by
  rw [coeff_truncation]
  simp only [pow_right_inj₀ hp.out.pos hp.out.one_lt.ne', Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_add_one_iff]

/-- The linear coefficient of the truncation `A_M` is `a_0`. -/
theorem coeff_truncation_one (M : ℕ) : (truncation p a M).coeff 1 = a 0 := by
  simpa using coeff_truncation_pow (a := a) M 0

omit hp in
/-- The value of the truncation `A_M` at `z` is the partial sum `∑_{i ≤ M} a_i z^{p^i}`. -/
theorem eval_truncation (M : ℕ) (z : HahnSeries ℝ κ) :
    (truncation p a M).eval z = partialSum p a z (M + 1) := by
  simp [truncation, partialSum, eval_finsetSum]

/-- **Theorem 5.4.5, Step 2.** If `ρ_S(r) = |a_{i₀}| r^{p^{i₀}}` and `i₀ ≤ M`, then the truncation `A_M` has the same radius function at `r` as `S`. -/
theorem radius_truncation (h : ConvergesOn p a r) {i₀ M : ℕ}
    (hi₀ : radius p a r = absVal (a i₀) * r ^ p ^ i₀) (hM : i₀ ≤ M) :
    radius p (fun i => (truncation p a M).coeff (p ^ i)) r = radius p a r := by
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · beta_reduce
    rw [coeff_truncation_pow]
    split_ifs
    · exact h.le_radius i
    · rw [map_zero, zero_mul]
      exact zero_le
  · have hle := (convergesOn_coeff_pow (p := p) (truncation p a M) r).le_radius i₀
    beta_reduce at hle
    rw [coeff_truncation_pow] at hle
    rw [hi₀]
    simpa [hM] using hle

/-- **Theorem 5.4.5, Step 1.** If `|a_0| s > |a_i| s^{p^i}` for all `i ≥ 1`, then the same holds for every truncation `A_M`, whose coefficients are among those of `S`. -/
theorem truncation_dom {s : ℝ≥0}
    (hdom : ∀ i, i ≠ 0 → absVal (a i) * s ^ p ^ i < absVal (a 0) * s) (M : ℕ) :
    ∀ i, i ≠ 0 → absVal ((truncation p a M).coeff (p ^ i)) * s ^ p ^ i <
      absVal ((truncation p a M).coeff 1) * s := fun i hi => by
  rw [coeff_truncation_one, coeff_truncation_pow]
  split_ifs
  · exact hdom i hi
  · rw [map_zero, zero_mul]
    exact zero_le.trans_lt (hdom i hi)

/-! ### Values of the series -/

omit hp in
/-- **Theorem 5.4.5, Step 2**, the tail bound. If `S` converges on `D(0, r)` and `|a_i| r^{p^i} < ε` for all `i ≥ m`, then `|S(z) - ∑_{i < m} a_i z^{p^i}| < ε` for `z ∈ D(0, r)`. -/
theorem ConvergesOn.absVal_eval_sub_partialSum_lt (h : ConvergesOn p a r) {m : ℕ} {ε : ℝ≥0}
    (hε : ∀ i, m ≤ i → absVal (a i) * r ^ p ^ i < ε) {z : HahnSeries ℝ κ} (hz : absVal z ≤ r) :
    absVal (eval p a z - partialSum p a z m) < ε := by
  have hε0 : 0 < ε := zero_le.trans_lt (hε m le_rfl)
  obtain ⟨N, hN⟩ := h.hasValue_eval hz ε hε0
  have h1 : absVal (partialSum p a z (max N m) - eval p a z) < ε := hN _ (le_max_left _ _)
  have h2 : absVal (partialSum p a z (max N m) - partialSum p a z m) < ε := by
    unfold partialSum
    rw [← Finset.sum_Ico_eq_sub _ (le_max_right N m)]
    refine Valuation.map_sum_lt _ hε0.ne' fun k hk => ?_
    rw [map_mul, map_pow]
    exact (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hz _)).trans_lt
      (hε k (Finset.mem_Ico.1 hk).1)
  have key := Valuation.map_sub absVal (partialSum p a z (max N m) - partialSum p a z m)
    (partialSum p a z (max N m) - eval p a z)
  rw [sub_sub_sub_cancel_left] at key
  exact key.trans_lt (max_lt h2 h1)

/-- A convergent additive power series vanishes at `0`. -/
theorem ConvergesOn.eval_zero [CharP κ p] (h : ConvergesOn p a r) : eval p a 0 = 0 := by
  have h0 := h.eval_add (z := 0) (w := 0) (by simp) (by simp)
  rw [add_zero] at h0
  linear_combination -h0

/-- A convergent additive power series commutes with the subtraction on `D(0, r)`. -/
theorem ConvergesOn.eval_sub [CharP κ p] (h : ConvergesOn p a r) {z w : HahnSeries ℝ κ}
    (hz : absVal z ≤ r) (hw : absVal w ≤ r) : eval p a (z - w) = eval p a z - eval p a w := by
  have h0 := h.eval_add ((Valuation.map_sub _ _ _).trans (max_le hz hw)) hw
  rw [sub_add_cancel] at h0
  rw [h0, add_sub_cancel_right]

/-! ### Step 1: a small disc on which `S` is a dilation -/

/-- **Theorem 5.4.5, Step 1**, the choice of `s`. If `S` converges on `D(0, r)`, `a_0 ≠ 0` and `r > 0`, then some `0 < s ≤ r` has `|a_0| s > |a_i| s^{p^i}` for all `i ≥ 1`. It suffices that `ρ_S(r) s^{p - 1} < |a_0| r^p`, since `|a_i| s^{p^i} r^p ≤ |a_i| r^{p^i} s^p ≤ ρ_S(r) s^p`. -/
theorem ConvergesOn.exists_dom (h : ConvergesOn p a r) (ha : a 0 ≠ 0) (hr : 0 < r) :
    ∃ s, 0 < s ∧ s ≤ r ∧ ∀ i, i ≠ 0 → absVal (a i) * s ^ p ^ i < absVal (a 0) * s := by
  set ρ := radius p a r
  have hc : 0 < absVal (a 0) * r ^ p := mul_pos ((Valuation.pos_iff _).2 ha) (pow_pos hr p)
  have hp1 : p - 1 ≠ 0 := by
    have := hp.out.two_le
    omega
  have ht : Tendsto (fun s : ℝ≥0 => ρ * s ^ (p - 1)) (𝓝 0) (𝓝 0) := by
    have := ((continuous_pow (p - 1)).tendsto (0 : ℝ≥0)).const_mul ρ
    rwa [zero_pow hp1, mul_zero] at this
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ρ * s ^ (p - 1) < absVal (a 0) * r ^ p :=
    (ht.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), s ∈ Set.Ioo 0 r := Ioo_mem_nhdsGT hr
  obtain ⟨s, hs, hs'⟩ := (h1.and h2).exists
  refine ⟨s, hs'.1, hs'.2.le, fun i hi => ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_self_pow hi p)
  refine lt_of_mul_lt_mul_right ?_ (zero_le : (0 : ℝ≥0) ≤ r ^ p)
  calc absVal (a i) * s ^ p ^ i * r ^ p = absVal (a i) * s ^ p * (s ^ k * r ^ p) := by
        rw [hk, pow_add]
        ring
    _ ≤ absVal (a i) * s ^ p * (r ^ k * r ^ p) := by
        gcongr
        exact hs'.2.le
    _ = absVal (a i) * r ^ p ^ i * s ^ p := by
        rw [hk, pow_add]
        ring
    _ ≤ ρ * s ^ p := by
        gcongr
        exact h.le_radius i
    _ = ρ * s ^ (p - 1) * s := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    _ < absVal (a 0) * r ^ p * s := mul_lt_mul_of_pos_right hs hs'.1
    _ = absVal (a 0) * s * r ^ p := by ring

/-- **Theorem 5.4.5, Step 1**, the dilation. If `S` converges on `D(0, s)` and `|a_0| s > |a_i| s^{p^i}` for all `i ≥ 1`, then `|S(u)| = |a_0| |u|` for `u ∈ D(0, s)`: the term `a_0 u` dominates the others. -/
theorem ConvergesOn.absVal_eval_eq [CharP κ p] {s : ℝ≥0} (h : ConvergesOn p a s)
    (hdom : ∀ i, i ≠ 0 → absVal (a i) * s ^ p ^ i < absVal (a 0) * s) {u : HahnSeries ℝ κ}
    (hu : absVal u ≤ s) : absVal (eval p a u) = absVal (a 0) * absVal u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [h.eval_zero, map_zero, mul_zero]
  have hpos : 0 < absVal u := (Valuation.pos_iff _).2 hu0
  have hlt := (h.mono hu).absVal_eval_sub_partialSum_lt (m := 1)
    (fun i hi => mul_pow_lt_mul_of_le (pow_ne_zero _ hp.out.ne_zero) (hdom i (by omega)) hpos hu)
    le_rfl
  have he : partialSum p a u 1 = a 0 * u := by simp [partialSum]
  rw [he, ← map_mul] at hlt
  rw [← add_sub_cancel (a 0 * u) (eval p a u), Valuation.map_add_eq_of_lt_left, map_mul]
  exact hlt

/-- **Theorem 5.4.5, Step 1**, the surjection. Let `κ` be algebraically closed of characteristic `p`, let `S` converge on `D(0, s)` with `|a_0| s > |a_i| s^{p^i}` for all `i ≥ 1`, and let `|d| ≤ |a_0| s`. Then `S(u) = d` for some `u ∈ D(0, s)`. The truncations `A_M` map `D(0, s)` onto `D(0, |a_0| s)` by Theorem 5.4.4(c), the solutions of `A_M(u_M) = d` form a Cauchy sequence, and its limit solves `S(u) = d`. -/
theorem ConvergesOn.exists_eval_eq_of_dom [IsAlgClosed κ] [CharP κ p] {s : ℝ≥0}
    (h : ConvergesOn p a s)
    (hdom : ∀ i, i ≠ 0 → absVal (a i) * s ^ p ^ i < absVal (a 0) * s) {d : HahnSeries ℝ κ}
    (hd : absVal d ≤ absVal (a 0) * s) : ∃ u, absVal u ≤ s ∧ eval p a u = d := by
  have hpos : 0 < absVal (a 0) * s := zero_le.trans_lt (hdom 1 one_ne_zero)
  have ha0 : 0 < absVal (a 0) := pos_of_ne_zero (left_ne_zero_of_mul hpos.ne')
  have hu : ∀ M, ∃ u, absVal u ≤ s ∧ partialSum p a u (M + 1) = d := fun M => by
    have hd' : d ∈ {c | absVal c ≤ absVal ((truncation p a M).coeff 1) * s} := by
      show absVal d ≤ _
      rw [coeff_truncation_one]
      exact hd
    obtain ⟨u, hu, hud⟩ :=
      ((isPPolynomial_truncation M).bijOn_closedDisc (truncation_dom hdom M)).2.2 hd'
    exact ⟨u, hu, by rw [← eval_truncation]; exact hud⟩
  choose u hus hud using hu
  have key : ∀ δ : ℝ≥0, 0 < δ → ∃ N, ∀ M, N ≤ M → absVal (eval p a (u M) - d) < δ :=
    fun δ hδ => by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hδ))
      refine ⟨N, fun M hM => ?_⟩
      rw [← hud M]
      exact h.absVal_eval_sub_partialSum_lt (fun i hi => hN i (by omega)) (hus M)
  have hdist : ∀ x y, absVal x ≤ s → absVal y ≤ s →
      absVal (a 0) * absVal (x - y) = absVal (eval p a x - eval p a y) := fun x y hx hy => by
    rw [← h.eval_sub hx hy, h.absVal_eval_eq hdom ((Valuation.map_sub _ _ _).trans (max_le hx hy))]
  obtain ⟨x, hx⟩ := exists_limit_absVal u fun ε hε => by
    obtain ⟨N, hN⟩ := key _ (mul_pos ha0 hε)
    refine ⟨N, fun i j hi hj => lt_of_mul_lt_mul_left ?_ (zero_le : 0 ≤ absVal (a 0))⟩
    rw [hdist _ _ (hus i) (hus j), ← sub_sub_sub_cancel_right _ _ d]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt (hN i hi) (hN j hj))
  have hxs : absVal x ≤ s := by
    by_contra hlt
    have hlt : s < absVal x := not_le.1 hlt
    obtain ⟨N, hN⟩ := hx _ (zero_le.trans_lt hlt)
    have h1 := Valuation.map_add absVal (x - u N) (u N)
    rw [sub_add_cancel] at h1
    have h2 : absVal (x - u N) < absVal x := by
      rw [Valuation.map_sub_swap]
      exact hN N le_rfl
    exact lt_irrefl _ (h1.trans_lt (max_lt h2 ((hus N).trans_lt hlt)))
  refine ⟨x, hxs, ?_⟩
  by_contra hne
  have hδ : 0 < absVal (eval p a x - d) := (Valuation.pos_iff _).2 (sub_ne_zero.2 hne)
  obtain ⟨N₁, hN₁⟩ := key _ hδ
  obtain ⟨N₂, hN₂⟩ := hx _ (div_pos hδ ha0)
  have h1 : absVal (eval p a x - eval p a (u (max N₁ N₂))) < absVal (eval p a x - d) := by
    rw [← hdist _ _ hxs (hus _), Valuation.map_sub_swap]
    have h3 := mul_lt_mul_of_pos_left (hN₂ _ (le_max_right N₁ N₂)) ha0
    rwa [mul_div_cancel₀ _ ha0.ne'] at h3
  have h2 := Valuation.map_add absVal (eval p a x - eval p a (u (max N₁ N₂)))
    (eval p a (u (max N₁ N₂)) - d)
  rw [sub_add_sub_cancel] at h2
  exact lt_irrefl _ (h2.trans_lt (max_lt h1 (hN₁ _ (le_max_left N₁ N₂))))

/-! ### Theorem 5.4.5 -/

/-- **Theorem 5.4.5(a)**, the main step. Let `κ` be algebraically closed of characteristic `p`, let `S` converge on `D(0, r)` with `a_0 ≠ 0` and `r > 0`, and let `|c| ≤ ρ_S(r)`. Then `S(z) = c` for some `z ∈ D(0, r)`. Theorem 5.4.4(a) solves `A_M(z₀) = c` for a long truncation `A_M`, and Step 1 corrects `z₀` by an element of `D(0, s)`. -/
theorem ConvergesOn.exists_eval_eq [IsAlgClosed κ] [CharP κ p] (h : ConvergesOn p a r)
    (ha : a 0 ≠ 0) (hr : 0 < r) {c : HahnSeries ℝ κ} (hc : absVal c ≤ radius p a r) :
    ∃ z, absVal z ≤ r ∧ eval p a z = c := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  obtain ⟨s, hs, hsr, hdom⟩ := h.exists_dom ha hr
  obtain ⟨i₀, hi₀⟩ := h.exists_radius_eq
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (mul_pos ((Valuation.pos_iff _).2 ha) hs)))
  obtain ⟨M, hM1, hM2⟩ : ∃ M, i₀ ≤ M ∧ M₀ ≤ M := ⟨max i₀ M₀, le_max_left _ _, le_max_right _ _⟩
  have hA := isPPolynomial_truncation (p := p) (a := a) M
  have hsep : (truncation p a M).Separable :=
    (hA.separable_iff p).2 (by rw [coeff_truncation_one]; exact ha)
  obtain ⟨z₀, hz₀, hz₀c⟩ := hA.exists_eval_eq hsep.ne_zero hr (c := c)
    (by rw [hA.gaussNorm_eq_radius, radius_truncation h hi₀ hM1]; exact hc)
  rw [eval_truncation] at hz₀c
  have hd : absVal (c - eval p a z₀) ≤ absVal (a 0) * s := by
    rw [← hz₀c, Valuation.map_sub_swap]
    exact (h.absVal_eval_sub_partialSum_lt (fun i hi => hM₀ i (by omega)) hz₀).le
  obtain ⟨u, hu, hud⟩ := (h.mono hsr).exists_eval_eq_of_dom hdom hd
  refine ⟨z₀ + u, (Valuation.map_add _ _ _).trans (max_le hz₀ (hu.trans hsr)), ?_⟩
  rw [h.eval_add hz₀ (hu.trans hsr), hud, add_sub_cancel]

/-- **Theorem 5.4.5(a)**, closed discs. Let `κ` be algebraically closed of characteristic `p` and let `S = ∑_i a_i T^{p^i}` converge on `D(0, r)`, with `a_0 ≠ 0` and `r > 0`. Then `S(D(0, r)) = D(0, ρ_S(r))`. -/
theorem ConvergesOn.image_closedDisc [IsAlgClosed κ] [CharP κ p] (h : ConvergesOn p a r)
    (ha : a 0 ≠ 0) (hr : 0 < r) :
    eval p a '' {z | absVal z ≤ r} = {c | absVal c ≤ radius p a r} :=
  h.image_closedDisc_eq (fun _ hz => h.absVal_eval_le hz) fun _ hc => h.exists_eval_eq ha hr hc

/-- **Theorem 5.4.5(a)**, open discs. Let `κ` be algebraically closed of characteristic `p` and let `S = ∑_i a_i T^{p^i}` converge on `D(0, r)`, with `a_0 ≠ 0` and `r > 0`. Then `S(D^-(0, r)) = D^-(0, ρ_S(r))`, since `ρ_S` is continuous and strictly increasing. -/
theorem ConvergesOn.image_openDisc [IsAlgClosed κ] [CharP κ p] (h : ConvergesOn p a r)
    (ha : a 0 ≠ 0) (hr : 0 < r) :
    eval p a '' {z | absVal z < r} = {c | absVal c < radius p a r} :=
  h.image_openDisc_eq ha hr (fun _ hz => h.absVal_eval_le hz) fun _ hs hsr _ hc =>
    (h.mono hsr).exists_eval_eq ha hs hc

/-- **Theorem 5.4.5(b)**, the group of zeros. If `κ` has characteristic `p` and `S` converges on `D(0, r)`, then the zeros of `S` in `D(0, r)` form an additive subgroup of `Ω̂`, so an `𝔽_p`-vector space. -/
theorem ConvergesOn.exists_addSubgroup [CharP κ p] (h : ConvergesOn p a r) :
    ∃ W : AddSubgroup (HahnSeries ℝ κ), (W : Set (HahnSeries ℝ κ)) =
      {z | eval p a z = 0 ∧ absVal z ≤ r} := by
  have h0 : absVal (0 : HahnSeries ℝ κ) ≤ r := by simp
  refine ⟨{ carrier := {z | eval p a z = 0 ∧ absVal z ≤ r}
            add_mem' := fun {z w} hz hw => ?_
            zero_mem' := ⟨h.eval_zero, h0⟩
            neg_mem' := fun {z} hz => ?_ }, rfl⟩
  · obtain ⟨hz, hzr⟩ := hz
    obtain ⟨hw, hwr⟩ := hw
    exact ⟨by rw [h.eval_add hzr hwr, hz, hw, add_zero],
      (Valuation.map_add _ _ _).trans (max_le hzr hwr)⟩
  · obtain ⟨hz, hzr⟩ := hz
    refine ⟨?_, by rw [Valuation.map_neg]; exact hzr⟩
    rw [← zero_sub, h.eval_sub h0 hzr, h.eval_zero, hz, sub_zero]

/-- **Theorem 5.4.5(b)**, the cosets. Let `κ` be algebraically closed of characteristic `p`, let `S = ∑_i a_i T^{p^i}` converge on `D(0, r)`, with `a_0 ≠ 0` and `r > 0`, and let `|c| ≤ ρ_S(r)`. Then the solutions of `S(z) = c` in `D(0, r)` are a coset `z₀ + (ker S ∩ D(0, r))`. The solution `z₀` exists by (a), and `S` is additive on `D(0, r)`. -/
theorem ConvergesOn.exists_eq_image_add [IsAlgClosed κ] [CharP κ p] (h : ConvergesOn p a r)
    (ha : a 0 ≠ 0) (hr : 0 < r) {c : HahnSeries ℝ κ} (hc : absVal c ≤ radius p a r) :
    ∃ z₀, absVal z₀ ≤ r ∧ {z | eval p a z = c ∧ absVal z ≤ r} =
      (z₀ + ·) '' {z | eval p a z = 0 ∧ absVal z ≤ r} := by
  obtain ⟨z₀, hz₀, hc₀⟩ := h.exists_eval_eq ha hr hc
  exact ⟨z₀, hz₀, setOf_eq_image_add (fun _ _ hz hw => h.eval_add hz hw) hz₀ hc₀⟩

/-- **Theorem 5.4.5(b)**, the number of zeros. Let `κ` be algebraically closed of characteristic `p`, let `S = ∑_i a_i T^{p^i}` converge on `D(0, r)`, with `a_0 ≠ 0` and `r > 0`, and let `p^N` be the largest `p^i` with `|a_i| r^{p^i} = ρ_S(r)`. Then `S` has `p^N` zeros in `D(0, r)`. Step 4 of the book: the zeros of `S` and of a long truncation `A_M` in `D(0, r)` match one to one, each zero of `A_M` being corrected by Step 1 within a small disc `D(0, s)`. -/
theorem ConvergesOn.ncard_zeros [IsAlgClosed κ] [CharP κ p] (h : ConvergesOn p a r)
    (ha : a 0 ≠ 0) (hr : 0 < r) {N : ℕ} (hN : absVal (a N) * r ^ p ^ N = radius p a r)
    (hN' : ∀ i, N < i → absVal (a i) * r ^ p ^ i < radius p a r) :
    {z | eval p a z = 0 ∧ absVal z ≤ r}.ncard = p ^ N := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have ha0 : 0 < absVal (a 0) := (Valuation.pos_iff _).2 ha
  obtain ⟨s, hs, hsr, hdom⟩ := h.exists_dom ha hr
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (mul_pos ha0 hs)))
  obtain ⟨M, hM1, hM2⟩ : ∃ M, N ≤ M ∧ M₀ ≤ M := ⟨max N M₀, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨A, hAdef⟩ : ∃ A, A = truncation p a M := ⟨_, rfl⟩
  have hA : IsPPolynomial p A := by subst hAdef; exact isPPolynomial_truncation M
  have hA1 : A.coeff 1 = a 0 := by subst hAdef; exact coeff_truncation_one M
  have hpow : ∀ i, A.coeff (p ^ i) = if i ≤ M then a i else 0 := by
    subst hAdef
    exact coeff_truncation_pow M
  have hrad : radius p (fun i => A.coeff (p ^ i)) r = radius p a r := by
    subst hAdef
    exact radius_truncation h hN.symm hM1
  have hdA : ∀ i, i ≠ 0 → absVal (A.coeff (p ^ i)) * s ^ p ^ i < absVal (A.coeff 1) * s := by
    subst hAdef
    exact truncation_dom hdom M
  have hG : ∀ z, absVal z ≤ r → absVal (eval p a z - A.eval z) < absVal (a 0) * s :=
    fun z hz => by
      rw [hAdef, eval_truncation]
      exact h.absVal_eval_sub_partialSum_lt (fun i hi => hM₀ i (by omega)) hz
  have hρ : 0 < radius p a r := (mul_pos ha0 hr).trans_le (by simpa using h.le_radius 0)
  have hcount := hA.ncard_zeros ((hA.separable_iff p).2 (by rw [hA1]; exact ha)) hr (N := N)
    (by rw [hrad, hpow]; simpa [hM1] using hN) fun i hi => by
      rw [hrad, hpow]
      split_ifs
      · exact hN' i hi
      · rw [map_zero, zero_mul]
        exact hρ
  rw [← hcount]
  have hs' := h.mono hsr
  have hadd := eval_add_of_coeff_ne_zero hA
  have hsmall : ∀ z w : HahnSeries ℝ κ, absVal (a 0) * absVal (z - w) = 0 → z = w := fun z w h0 =>
    sub_eq_zero.1 ((map_eq_zero _).1 ((mul_eq_zero.1 h0).resolve_left ha0.ne'))
  have hinjS : ∀ z w, eval p a z = 0 → absVal z ≤ r → eval p a w = 0 → absVal w ≤ r →
      absVal (z - w) ≤ s → z = w := fun z w hz hzr hw hwr hzw =>
    hsmall z w (by rw [← hs'.absVal_eval_eq hdom hzw, h.eval_sub hzr hwr, hz, hw, sub_self,
      map_zero])
  have hinjA : ∀ z w, A.eval z = 0 → A.eval w = 0 → absVal (z - w) ≤ s → z = w :=
    fun z w hz hw hzw => hsmall z w (by
      rw [← hA1, ← hA.absVal_eval_eq hdA hzw, eval_sub_of_additive hadd, hz, hw, sub_self,
        map_zero])
  have hcorr : ∀ w ∈ {z | A.eval z = 0 ∧ absVal z ≤ r},
      ∃ u, absVal u ≤ s ∧ eval p a u = -eval p a w := fun w hw => by
    refine hs'.exists_eval_eq_of_dom hdom ?_
    have := hG w hw.2
    rw [hw.1, sub_zero] at this
    rw [Valuation.map_neg]
    exact this.le
  choose g hgs hge using hcorr
  have hzero : ∀ w (hw : w ∈ {z | A.eval z = 0 ∧ absVal z ≤ r}),
      w + g w hw ∈ {z | eval p a z = 0 ∧ absVal z ≤ r} := fun w hw =>
    ⟨by rw [h.eval_add hw.2 ((hgs w hw).trans hsr), hge, add_neg_cancel],
      (Valuation.map_add _ _ _).trans (max_le hw.2 ((hgs w hw).trans hsr))⟩
  refine (Set.ncard_congr (fun w hw => w + g w hw) hzero (fun w w' hw hw' heq => ?_)
    fun z hz => ?_).symm
  · refine hinjA w w' hw.1 hw'.1 ?_
    rw [show w - w' = g w' hw' - g w hw by linear_combination heq]
    exact (Valuation.map_sub _ _ _).trans (max_le (hgs w' hw') (hgs w hw))
  · have hAz : A.eval z ∈ {c | absVal c ≤ absVal (A.coeff 1) * s} := by
      have := hG z hz.2
      rw [hz.1, zero_sub, Valuation.map_neg] at this
      show absVal (A.eval z) ≤ _
      rw [hA1]
      exact this.le
    obtain ⟨u, hu, hAu⟩ := (hA.bijOn_closedDisc hdA).2.2 hAz
    have hAu' : A.eval u = A.eval z := hAu
    have hw : z - u ∈ {z | A.eval z = 0 ∧ absVal z ≤ r} :=
      ⟨by rw [eval_sub_of_additive hadd, hAu', sub_self],
        (Valuation.map_sub _ _ _).trans (max_le hz.2 (hu.trans hsr))⟩
    refine ⟨z - u, hw, ?_⟩
    show z - u + g (z - u) hw = z
    refine hinjS _ _ (hzero _ hw).1 (hzero _ hw).2 hz.1 hz.2 ?_
    rw [show z - u + g (z - u) hw - z = g (z - u) hw - u by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le (hgs _ hw) hu)

end Singularity.AdditiveSeries
