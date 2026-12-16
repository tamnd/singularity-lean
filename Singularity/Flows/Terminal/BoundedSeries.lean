/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Bounded power series and Newton's method

This file is the analytic engine of the answer to Question 19.3.5 of Volume 10 (overconvergence of approximate additive flows). Let `K` be a field with a valuation `v` with values in `ℝ≥0`. A power series `f` in the variables `σ` over `K` is bounded by `B` at the radius `ρ` when `|f_α| ρ^{|α|} ≤ B` for every exponent `α`, where `|α|` is the total degree. It is overconvergent at `Λ` when it is bounded at some radius `ρ > Λ`.

Let `Φ : K → K[[σ]]` be a ring map with `Φ(g)(0) = g` which is a contraction at the radius `Λ`: for `g ≠ 0` the series `Φ(g) - g` is bounded at `Λ` by a number `s < |g|`, and the terms `|Φ(g)_α| Λ^{|α|}` are small for `|α|` large. The main result is Newton's method: if `F(g) = 0` for a polynomial `F` over `K` with `F'(g) ≠ 0`, and the series `Φ(c)` are overconvergent at `Λ` for the coefficients `c` of `F`, then `Φ(g)` is overconvergent at `Λ`.

The proof splits `Φ(g) = H + W`, where `H` keeps the terms of degree below a large `n`. Expanding `G = F^Φ` in Taylor series at `H` gives `∑ G_i W^i = 0`, where `G_0 = G(H)` is small, `G_1 = G'(H)` has constant term `u = F'(g)` and `G_1 - u` is small. The coefficient of `W` in degree `d` is then determined by the coefficients of degree below `d`, through the identity `u W_α = -(G_0 + (G_1 - u) T + ∑ G_{i+2} T^{i+2})_α`, with `T` the truncation of `W` below degree `d`. Bounds at `Λ` with a strict margin pass to radii slightly larger than `Λ` (`Singularity.eventually_seriesBdd`), and the identity then bounds `W` by induction on the degree. The same identity, with `H = g`, shows that the coefficients of `Φ(g)` lie in a subring `S` of `K` when those of `Φ(c)` do, `g ∈ S` and `F'(g)⁻¹ ∈ S`.

## Main results

* `Singularity.SeriesBdd`: the coefficients of `f` are bounded by `B` at the radius `ρ`, with the algebra of bounds (`SeriesBdd.add`, `SeriesBdd.mul`, `SeriesBdd.pow`, `SeriesBdd.sum`).
* `Singularity.eventually_seriesBdd`: a bound `a` at `Λ` and some bound at `ρ₁ > Λ` give the bound `b` at every radius close to `Λ` on the right, for any `b > a`.
* `Singularity.coeff_eq_of_sum_eq_zero`: the coefficient recursion of a root `W` of `∑ G_i W^i = 0`.
* `Singularity.seriesBdd_of_sum_eq_zero`, `Singularity.mem_coeffSubring_of_sum_eq_zero`: the recursion bounds `W` and keeps its coefficients in a subring.
* `Singularity.IsSeriesContraction`: the contraction property of a ring map `K → K[[σ]]` at a radius.
* `Singularity.IsSeriesContraction.isOverconvergent_of_eval_eq_zero`: Newton's method for overconvergence.
* `Singularity.mem_coeffSubring_of_eval_eq_zero`: Newton's method for the coefficients in a subring.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Filter Topology NNReal

noncomputable section

namespace Singularity

variable {K : Type*} [Field K] {σ : Type*}

section Bound

variable (v : Valuation K ℝ≥0)

/-- The power series `f` is bounded by `B` at the radius `ρ`: `|f_α| ρ^{|α|} ≤ B` for every exponent `α`, where `|α|` is the total degree. -/
def SeriesBdd (ρ B : ℝ≥0) (f : MvPowerSeries σ K) : Prop :=
  ∀ α : σ →₀ ℕ, v (coeff α f) * ρ ^ α.degree ≤ B

/-- The power series `f` is overconvergent at the radius `Λ`: it is bounded at some radius `ρ > Λ`. -/
def IsOverconvergent (Λ : ℝ≥0) (f : MvPowerSeries σ K) : Prop :=
  ∃ ρ > Λ, ∃ B, SeriesBdd v ρ B f

variable {v}

/-- A sum of elements of valuation at most `B / r` has valuation at most `B / r`. -/
theorem valuation_sum_mul_le_of_le {ι : Type*} (s : Finset ι) (a : ι → K) {r B : ℝ≥0}
    (h : ∀ i ∈ s, v (a i) * r ≤ B) : v (∑ i ∈ s, a i) * r ≤ B := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hr' : 0 < r := pos_iff_ne_zero.2 hr
    rw [← le_div_iff₀ hr']
    exact v.map_sum_le fun i hi => (le_div_iff₀ hr').2 (h i hi)

namespace SeriesBdd

variable {ρ B B' : ℝ≥0} {f g : MvPowerSeries σ K}

theorem mono (hf : SeriesBdd v ρ B f) (h : B ≤ B') : SeriesBdd v ρ B' f :=
  fun α => (hf α).trans h

theorem mono_radius {ρ' : ℝ≥0} (hf : SeriesBdd v ρ B f) (h : ρ' ≤ ρ) : SeriesBdd v ρ' B f :=
  fun α => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h _) zero_le) (hf α)

theorem zero : SeriesBdd v ρ B (0 : MvPowerSeries σ K) :=
  fun α => by simp

theorem one : SeriesBdd v ρ 1 (1 : MvPowerSeries σ K) := by
  classical
  intro α
  rw [coeff_one]
  split_ifs with h
  · simp [h]
  · simp

theorem add (hf : SeriesBdd v ρ B f) (hg : SeriesBdd v ρ B' g) :
    SeriesBdd v ρ (max B B') (f + g) := by
  intro α
  rw [map_add]
  calc v (coeff α f + coeff α g) * ρ ^ α.degree
      ≤ max (v (coeff α f)) (v (coeff α g)) * ρ ^ α.degree :=
        mul_le_mul_of_nonneg_right (v.map_add _ _) zero_le
    _ = max (v (coeff α f) * ρ ^ α.degree) (v (coeff α g) * ρ ^ α.degree) :=
        max_mul_of_nonneg _ _ zero_le
    _ ≤ max B B' := max_le_max (hf α) (hg α)

theorem neg_iff : SeriesBdd v ρ B (-f) ↔ SeriesBdd v ρ B f := by
  simp only [SeriesBdd, map_neg, Valuation.map_neg]

theorem neg (hf : SeriesBdd v ρ B f) : SeriesBdd v ρ B (-f) :=
  neg_iff.2 hf

theorem sub (hf : SeriesBdd v ρ B f) (hg : SeriesBdd v ρ B' g) :
    SeriesBdd v ρ (max B B') (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : SeriesBdd v ρ B f) (hg : SeriesBdd v ρ B' g) :
    SeriesBdd v ρ (B * B') (f * g) := by
  classical
  intro α
  rw [coeff_mul]
  refine valuation_sum_mul_le_of_le _ _ fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [v.map_mul, ← hx, map_add, pow_add]
  calc v (coeff x.1 f) * v (coeff x.2 g) * (ρ ^ x.1.degree * ρ ^ x.2.degree)
      = (v (coeff x.1 f) * ρ ^ x.1.degree) * (v (coeff x.2 g) * ρ ^ x.2.degree) := by ring
    _ ≤ B * B' := mul_le_mul' (hf _) (hg _)

theorem pow (hf : SeriesBdd v ρ B f) (n : ℕ) : SeriesBdd v ρ (B ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using (one : SeriesBdd v ρ 1 (1 : MvPowerSeries σ K))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ K}
    (h : ∀ i ∈ s, SeriesBdd v ρ B (F i)) : SeriesBdd v ρ B (∑ i ∈ s, F i) := by
  intro α
  rw [map_sum]
  exact valuation_sum_mul_le_of_le _ _ fun i hi => h i hi α

theorem natCast_mul (hf : SeriesBdd v ρ B f) (n : ℕ) :
    SeriesBdd v ρ B ((n : MvPowerSeries σ K) * f) := by
  rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const]
  exact sum _ fun _ _ => hf

end SeriesBdd

theorem seriesBdd_C (ρ : ℝ≥0) (a : K) : SeriesBdd v ρ (v a) (C a : MvPowerSeries σ K) := by
  classical
  intro α
  rw [coeff_C]
  split_ifs with h
  · simp [h]
  · simp

/-- On the degrees `d ≤ M`, a bound at `Λ` gives a bound at `ρ ≥ Λ` up to the factor `(ρ / Λ)^M`. -/
theorem mul_pow_le_of_le {Λ ρ a x : ℝ≥0} {d M : ℕ} (h : x * Λ ^ d ≤ a) (hΛ : 0 < Λ)
    (hρ : Λ ≤ ρ) (hd : d ≤ M) : x * ρ ^ d ≤ a * (ρ / Λ) ^ M := by
  have ht : ρ / Λ * Λ = ρ := div_mul_cancel₀ ρ hΛ.ne'
  have h1 : 1 ≤ ρ / Λ := (le_div_iff₀ hΛ).2 (by rwa [one_mul])
  calc x * ρ ^ d = x * Λ ^ d * (ρ / Λ) ^ d := by
        conv_lhs => rw [← ht]
        rw [mul_pow]
        ring
    _ ≤ a * (ρ / Λ) ^ d := mul_le_mul_of_nonneg_right h zero_le
    _ ≤ a * (ρ / Λ) ^ M := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hd) zero_le

/-- A bound `a` at `Λ > 0` and some bound `B` at `ρ₁ > Λ` give the bound `b` at every radius close enough to `Λ` on the right, for any `b > a`. The neighbourhood does not depend on the series. -/
theorem eventually_seriesBdd {Λ ρ₁ a b : ℝ≥0} (B : ℝ≥0) (hΛ : 0 < Λ) (hρ₁ : Λ < ρ₁)
    (hab : a < b) : ∀ᶠ ρ in 𝓝[>] Λ, ∀ f : MvPowerSeries σ K,
      SeriesBdd v Λ a f → SeriesBdd v ρ₁ B f → SeriesBdd v ρ b f := by
  obtain ⟨ρ', hΛρ', hρ'⟩ := exists_between hρ₁
  have hρ₁0 : 0 < ρ₁ := hΛ.trans hρ₁
  obtain ⟨q, hq1, hqρ⟩ : ∃ q : ℝ≥0, q < 1 ∧ q * ρ₁ = ρ' :=
    ⟨ρ' / ρ₁, (div_lt_one hρ₁0).2 hρ', div_mul_cancel₀ ρ' hρ₁0.ne'⟩
  have hb : 0 < b := zero_le.trans_lt hab
  obtain ⟨M, hM⟩ : ∃ M : ℕ, B * q ^ M < b := by
    have h := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1).const_mul B
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds hb)).exists
  have hc : ∀ᶠ ρ in 𝓝 Λ, a * (ρ / Λ) ^ M < b := by
    have hcont : Continuous fun ρ : ℝ≥0 => a * (ρ / Λ) ^ M :=
      continuous_const.mul ((continuous_id.div_const Λ).pow M)
    have hval : a * (Λ / Λ) ^ M < b := by rwa [div_self hΛ.ne', one_pow, mul_one]
    exact (hcont.tendsto Λ).eventually (gt_mem_nhds hval)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hc,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hΛρ'), self_mem_nhdsWithin]
    with ρ hρc hρle hρΛ f ha hB α
  have hρΛ : Λ < ρ := hρΛ
  rcases le_or_gt M α.degree with hd | hd
  · calc v (coeff α f) * ρ ^ α.degree ≤ v (coeff α f) * ρ' ^ α.degree :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hρle _) zero_le
      _ = v (coeff α f) * ρ₁ ^ α.degree * q ^ α.degree := by rw [← hqρ, mul_pow]; ring
      _ ≤ B * q ^ α.degree := mul_le_mul_of_nonneg_right (hB α) zero_le
      _ ≤ B * q ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hq1.le hd) zero_le
      _ ≤ b := hM.le
  · exact (mul_pow_le_of_le (ha α) hΛ hρΛ.le hd.le).trans hρc.le

/-- A finite family of overconvergent series is bounded at one common radius `ρ > Λ` by one common bound. -/
theorem IsOverconvergent.exists_finset {Λ : ℝ≥0} {ι : Type*} (s : Finset ι)
    {F : ι → MvPowerSeries σ K} (h : ∀ i ∈ s, IsOverconvergent v Λ (F i)) :
    ∃ ρ > Λ, ∃ B, ∀ i ∈ s, SeriesBdd v ρ B (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Λ + 1, lt_add_one Λ, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ρ, hρ, B, hB⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨ρ', hρ', B', hB'⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨min ρ ρ', lt_min hρ hρ', max B B', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (hB'.mono_radius (min_le_right _ _)).mono (le_max_right _ _)
    · exact ((hB i hi).mono_radius (min_le_left _ _)).mono (le_max_left _ _)

variable (v) in
/-- The overconvergent series at the radius `Λ` form a subring. -/
def overconvergentSubring (Λ : ℝ≥0) : Subring (MvPowerSeries σ K) where
  carrier := {f | IsOverconvergent v Λ f}
  mul_mem' := by
    rintro f g ⟨ρ, hρ, B, hf⟩ ⟨ρ', hρ', B', hg⟩
    exact ⟨min ρ ρ', lt_min hρ hρ', B * B',
      (hf.mono_radius (min_le_left _ _)).mul (hg.mono_radius (min_le_right _ _))⟩
  one_mem' := ⟨Λ + 1, lt_add_one Λ, 1, SeriesBdd.one⟩
  add_mem' := by
    rintro f g ⟨ρ, hρ, B, hf⟩ ⟨ρ', hρ', B', hg⟩
    exact ⟨min ρ ρ', lt_min hρ hρ', max B B',
      (hf.mono_radius (min_le_left _ _)).add (hg.mono_radius (min_le_right _ _))⟩
  zero_mem' := ⟨Λ + 1, lt_add_one Λ, 0, SeriesBdd.zero⟩
  neg_mem' := by
    rintro f ⟨ρ, hρ, B, hf⟩
    exact ⟨ρ, hρ, B, hf.neg⟩

theorem mem_overconvergentSubring {Λ : ℝ≥0} {f : MvPowerSeries σ K} :
    f ∈ overconvergentSubring v Λ ↔ IsOverconvergent v Λ f :=
  Iff.rfl

end Bound

section Order

/-- The power series `f` has order at least `n`: its coefficients of total degree below `n` vanish. -/
def HasOrd (n : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ α : σ →₀ ℕ, α.degree < n → coeff α f = 0

/-- The truncation of `f` below the total degree `n`. -/
def truncDeg (n : ℕ) (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun α => if α.degree < n then coeff α f else 0

theorem coeff_truncDeg (n : ℕ) (f : MvPowerSeries σ K) (α : σ →₀ ℕ) :
    coeff α (truncDeg n f) = if α.degree < n then coeff α f else 0 :=
  rfl

variable {m n : ℕ} {f g : MvPowerSeries σ K}

theorem hasOrd_zero (f : MvPowerSeries σ K) : HasOrd 0 f :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem HasOrd.mono (hf : HasOrd n f) (h : m ≤ n) : HasOrd m f :=
  fun α hα => hf α (lt_of_lt_of_le hα h)

theorem HasOrd.mul (hf : HasOrd m f) (hg : HasOrd n g) : HasOrd (m + n) (f * g) := by
  classical
  intro α hα
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  have hdeg : (x.1 + x.2).degree = x.1.degree + x.2.degree := map_add _ _ _
  rw [hx] at hdeg
  rcases lt_or_ge x.1.degree m with h | h
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem HasOrd.pow (hf : HasOrd n f) (k : ℕ) : HasOrd (k * n) (f ^ k) := by
  induction k with
  | zero => rw [Nat.zero_mul]; exact hasOrd_zero _
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hf

theorem HasOrd.sum {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ K}
    (h : ∀ i ∈ s, HasOrd n (F i)) : HasOrd n (∑ i ∈ s, F i) := by
  intro α hα
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi α hα

theorem hasOrd_one_iff : HasOrd 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact h 0 (by rw [map_zero]; exact Nat.one_pos)
  · intro h α hα
    have : α = 0 := (Finsupp.degree_eq_zero_iff α).1 (by omega)
    rw [this, coeff_zero_eq_constantCoeff_apply, h]

theorem hasOrd_sub_truncDeg (n : ℕ) (f : MvPowerSeries σ K) : HasOrd n (f - truncDeg n f) := by
  intro α hα
  simp [coeff_truncDeg, hα]

variable {v : Valuation K ℝ≥0}

/-- The truncation below the degree `n` of a series bounded by `a` at `Λ` is bounded by `a (ρ / Λ)^n` at `ρ ≥ Λ`. -/
theorem seriesBdd_truncDeg {Λ ρ a : ℝ≥0} (n : ℕ) (hf : SeriesBdd v Λ a f) (hΛ : 0 < Λ)
    (hρ : Λ ≤ ρ) : SeriesBdd v ρ (a * (ρ / Λ) ^ n) (truncDeg n f) := by
  intro α
  rw [coeff_truncDeg]
  split_ifs with h
  · exact mul_pow_le_of_le (hf α) hΛ hρ h.le
  · simp

end Order

section CoeffSubring

/-- The power series whose coefficients lie in the subring `S`. -/
def coeffSubring (S : Subring K) : Subring (MvPowerSeries σ K) where
  carrier := {f | ∀ α, coeff α f ∈ S}
  mul_mem' {f g} hf hg α := by
    classical
    rw [coeff_mul]
    exact S.sum_mem fun x _ => S.mul_mem (hf _) (hg _)
  one_mem' α := by
    classical
    rw [coeff_one]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  add_mem' {f g} hf hg α := by
    rw [map_add]
    exact S.add_mem (hf α) (hg α)
  zero_mem' α := by
    rw [map_zero]
    exact S.zero_mem
  neg_mem' {f} hf α := by
    rw [map_neg]
    exact S.neg_mem (hf α)

variable {S : Subring K}

theorem mem_coeffSubring {f : MvPowerSeries σ K} : f ∈ coeffSubring S ↔ ∀ α, coeff α f ∈ S :=
  Iff.rfl

theorem C_mem_coeffSubring {a : K} (ha : a ∈ S) : (C a : MvPowerSeries σ K) ∈ coeffSubring S := by
  classical
  refine mem_coeffSubring.2 fun α => ?_
  rw [coeff_C]
  split_ifs
  exacts [ha, S.zero_mem]

/-- A polynomial with coefficients in a subring takes values in it at its points. -/
theorem eval_mem_of_coeff_mem {R : Type*} [CommRing R] (T : Subring R) {P : Polynomial R} {x : R}
    (hP : ∀ j, P.coeff j ∈ T) (hx : x ∈ T) : P.eval x ∈ T := by
  rw [Polynomial.eval_eq_sum_range]
  exact T.sum_mem fun j _ => T.mul_mem (hP j) (T.pow_mem hx j)

end CoeffSubring

section Recursion

variable {N : ℕ} {G : ℕ → MvPowerSeries σ K} {W : MvPowerSeries σ K} {u : K}

/-- The coefficient recursion of a root `W` of `∑_{i ≤ N + 1} G_i W^i = 0`, where `W` and `G_1 - u` have no constant term: the coefficient of `W` at `α` is determined by the truncation `T` of `W` below the degree of `α`. -/
theorem coeff_eq_of_sum_eq_zero (hsum : ∑ i ∈ Finset.range (N + 2), G i * W ^ i = 0)
    (hW : HasOrd 1 W) (hG : HasOrd 1 (G 1 - C u)) (α : σ →₀ ℕ) :
    u * coeff α W = -(coeff α (G 0) + coeff α ((G 1 - C u) * truncDeg α.degree W) +
      ∑ i ∈ Finset.range N, coeff α (G (i + 2) * truncDeg α.degree W ^ (i + 2))) := by
  obtain ⟨T, hTdef⟩ : ∃ T, truncDeg α.degree W = T := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E, W - T = E := ⟨_, rfl⟩
  rw [hTdef]
  have hE : HasOrd α.degree E := by
    rw [← hEdef, ← hTdef]
    exact hasOrd_sub_truncDeg _ _
  have hT : HasOrd 1 T := fun β hβ => by
    rw [← hTdef, coeff_truncDeg]
    split_ifs
    · exact hW β hβ
    · rfl
  have h1 : coeff α (G 1 * W) = u * coeff α W + coeff α ((G 1 - C u) * T) := by
    have : G 1 * W = C u * W + (G 1 - C u) * T + (G 1 - C u) * E := by rw [← hEdef]; ring
    rw [this, map_add, map_add, coeff_C_mul, (hG.mul hE) α (by omega), add_zero]
  have h2 : ∀ i, coeff α (G (i + 2) * W ^ (i + 2)) = coeff α (G (i + 2) * T ^ (i + 2)) := by
    intro i
    have hS : HasOrd 1 (∑ j ∈ Finset.range (i + 2), W ^ j * T ^ (i + 2 - 1 - j)) := by
      refine HasOrd.sum _ fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      exact ((hW.pow j).mul (hT.pow (i + 2 - 1 - j))).mono (by omega)
    have : G (i + 2) * W ^ (i + 2) = G (i + 2) * T ^ (i + 2) +
        G (i + 2) * ((∑ j ∈ Finset.range (i + 2), W ^ j * T ^ (i + 2 - 1 - j)) * E) := by
      rw [← hEdef, geom_sum₂_mul]
      ring
    rw [this, map_add, ((hasOrd_zero _).mul (hS.mul hE)) α (by omega), add_zero]
  have h := congrArg (coeff α) hsum
  rw [map_sum, map_zero] at h
  have e : ∑ i ∈ Finset.range (N + 2), coeff α (G i * W ^ i) =
      ∑ i ∈ Finset.range N, coeff α (G (i + 2) * W ^ (i + 2)) + coeff α (G 1 * W ^ 1) +
        coeff α (G 0 * W ^ 0) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
  rw [e, pow_one, pow_zero, mul_one, h1, Finset.sum_congr rfl fun i _ => h2 i] at h
  linear_combination h

variable {v : Valuation K ℝ≥0}

/-- The recursion bounds the root: if `G_0` is bounded by `|u| r`, `G_1 - u` by `|u|` and the `G_{i+2}` by `M` with `M r ≤ |u|`, at the same radius, then `W` is bounded by `r ≤ 1`. -/
theorem seriesBdd_of_sum_eq_zero {ρ r M : ℝ≥0}
    (hsum : ∑ i ∈ Finset.range (N + 2), G i * W ^ i = 0) (hW : HasOrd 1 W)
    (hG : HasOrd 1 (G 1 - C u)) (hu : u ≠ 0) (hr : r ≤ 1) (h0 : SeriesBdd v ρ (v u * r) (G 0))
    (h1 : SeriesBdd v ρ (v u) (G 1 - C u)) (h2 : ∀ i, SeriesBdd v ρ M (G (i + 2)))
    (hM : M * r ≤ v u) : SeriesBdd v ρ r W := by
  have hvu : 0 < v u := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hu)
  suffices H : ∀ d, ∀ α : σ →₀ ℕ, α.degree = d → v (coeff α W) * ρ ^ α.degree ≤ r from
    fun α => H _ α rfl
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih α hα
  have hT : SeriesBdd v ρ r (truncDeg α.degree W) := by
    intro β
    rw [coeff_truncDeg]
    split_ifs with hβ
    · exact ih _ (by omega) β rfl
    · simp
  have hQ : SeriesBdd v ρ (v u * r) (G 0 + (G 1 - C u) * truncDeg α.degree W +
      ∑ i ∈ Finset.range N, G (i + 2) * truncDeg α.degree W ^ (i + 2)) := by
    refine ((h0.add (h1.mul hT)).add (SeriesBdd.sum (B := v u * r) _ fun i _ => ((h2 i).mul (hT.pow _)).mono ?_)).mono
      (by simp)
    calc M * r ^ (i + 2) = M * r * r ^ (i + 1) := by ring
      _ ≤ v u * r ^ (i + 1) := mul_le_mul_of_nonneg_right hM zero_le
      _ ≤ v u * r := mul_le_mul_of_nonneg_left (pow_le_of_le_one zero_le hr (by omega))
          zero_le
  have hX := hQ α
  simp only [map_add, map_sum] at hX
  have key := coeff_eq_of_sum_eq_zero hsum hW hG α
  have : v u * (v (coeff α W) * ρ ^ α.degree) ≤ v u * r := by
    rw [← mul_assoc, ← v.map_mul, key, v.map_neg]
    exact hX
  exact le_of_mul_le_mul_left this hvu

/-- The recursion keeps the coefficients of the root in a subring `S` containing those of the `G_i`, `u` and `u⁻¹`. -/
theorem mem_coeffSubring_of_sum_eq_zero (S : Subring K)
    (hsum : ∑ i ∈ Finset.range (N + 2), G i * W ^ i = 0) (hW : HasOrd 1 W)
    (hG : HasOrd 1 (G 1 - C u)) (hu : u ≠ 0) (hGS : ∀ i, G i ∈ coeffSubring S) (huS : u ∈ S)
    (hu' : u⁻¹ ∈ S) : W ∈ coeffSubring S := by
  suffices H : ∀ d, ∀ α : σ →₀ ℕ, α.degree = d → coeff α W ∈ S from
    mem_coeffSubring.2 fun α => H _ α rfl
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih α hα
  have hT : truncDeg α.degree W ∈ coeffSubring S := by
    refine mem_coeffSubring.2 fun β => ?_
    rw [coeff_truncDeg]
    split_ifs with hβ
    · exact ih _ (by omega) β rfl
    · exact S.zero_mem
  have hQ : G 0 + (G 1 - C u) * truncDeg α.degree W +
      ∑ i ∈ Finset.range N, G (i + 2) * truncDeg α.degree W ^ (i + 2) ∈ coeffSubring S :=
    add_mem (add_mem (hGS 0) (mul_mem (sub_mem (hGS 1) (C_mem_coeffSubring huS)) hT))
      (sum_mem fun i _ => mul_mem (hGS _) (pow_mem hT _))
  have hX := mem_coeffSubring.1 hQ α
  rw [map_add, map_add, map_sum] at hX
  rw [← inv_mul_cancel_left₀ hu (coeff α W), coeff_eq_of_sum_eq_zero hsum hW hG α]
  exact S.mul_mem hu' (S.neg_mem hX)

end Recursion

section Newton

variable {v : Valuation K ℝ≥0} {Φ : K →+* MvPowerSeries σ K}

variable (v) in
/-- The ring map `Φ : K → K[[σ]]` is a contraction at the radius `Λ > 0`: it keeps constant terms, for `g ≠ 0` the series `Φ(g) - g` is bounded at `Λ` by some `s < |g|`, and the terms `|Φ(g)_α| Λ^{|α|}` are at most any `ε > 0` for `|α|` large. -/
structure IsSeriesContraction (Φ : K →+* MvPowerSeries σ K) (Λ : ℝ≥0) : Prop where
  pos : 0 < Λ
  constantCoeff_eq : ∀ g, constantCoeff (Φ g) = g
  strict : ∀ g, g ≠ 0 → ∃ s < v g, SeriesBdd v Λ s (Φ g - C g)
  tail : ∀ g (ε : ℝ≥0), 0 < ε → ∃ n : ℕ, ∀ α : σ →₀ ℕ, n ≤ α.degree →
    v (coeff α (Φ g)) * Λ ^ α.degree ≤ ε

/-- The value of a polynomial with coefficients bounded by `B` at a series bounded by `R ≥ 1`. -/
theorem seriesBdd_eval {ρ B R : ℝ≥0} {P : Polynomial (MvPowerSeries σ K)} {N : ℕ}
    (hN : P.natDegree ≤ N) (hR : 1 ≤ R) (hP : ∀ j, SeriesBdd v ρ B (P.coeff j))
    {Z : MvPowerSeries σ K} (hZ : SeriesBdd v ρ R Z) : SeriesBdd v ρ (B * R ^ N) (P.eval Z) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
  refine SeriesBdd.sum _ fun j hj => ?_
  have hj : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact ((hP j).mul (hZ.pow j)).mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hj) zero_le)

theorem seriesBdd_derivative_coeff {ρ B : ℝ≥0} {P : Polynomial (MvPowerSeries σ K)}
    (hP : ∀ j, SeriesBdd v ρ B (P.coeff j)) (j : ℕ) : SeriesBdd v ρ B (P.derivative.coeff j) := by
  rw [Polynomial.coeff_derivative, mul_comm, ← Nat.cast_succ]
  exact (hP _).natCast_mul _

theorem seriesBdd_hasseDeriv_coeff {ρ B : ℝ≥0} {P : Polynomial (MvPowerSeries σ K)}
    (hP : ∀ j, SeriesBdd v ρ B (P.coeff j)) (k j : ℕ) :
    SeriesBdd v ρ B ((Polynomial.hasseDeriv k P).coeff j) := by
  rw [Polynomial.hasseDeriv_coeff]
  exact (hP _).natCast_mul _

/-- The Taylor coefficients at a series bounded by `R ≥ 1` of a polynomial with coefficients bounded by `B`. -/
theorem seriesBdd_taylor_coeff {ρ B R : ℝ≥0} {P : Polynomial (MvPowerSeries σ K)} {N : ℕ}
    (hN : P.natDegree ≤ N) (hR : 1 ≤ R) (hP : ∀ j, SeriesBdd v ρ B (P.coeff j))
    {Z : MvPowerSeries σ K} (hZ : SeriesBdd v ρ R Z) (k : ℕ) :
    SeriesBdd v ρ (B * R ^ N) ((Polynomial.taylor Z P).coeff k) := by
  rw [Polynomial.taylor_coeff]
  exact seriesBdd_eval ((Polynomial.natDegree_hasseDeriv_le P k).trans ((Nat.sub_le _ _).trans hN))
    hR (seriesBdd_hasseDeriv_coeff hP k) hZ

/-- The difference `P(Z + E) - P(Z)` for `Z` and `Z + E` bounded by `R ≥ 1` and `E` bounded by `η`. -/
theorem seriesBdd_eval_add_sub_eval {ρ B R η : ℝ≥0} {P : Polynomial (MvPowerSeries σ K)} {N : ℕ}
    (hN : P.natDegree ≤ N) (hR : 1 ≤ R) (hP : ∀ j, SeriesBdd v ρ B (P.coeff j))
    {Z E : MvPowerSeries σ K} (hZ : SeriesBdd v ρ R Z) (hZE : SeriesBdd v ρ R (Z + E))
    (hE : SeriesBdd v ρ η E) : SeriesBdd v ρ (B * R ^ N * η) (P.eval (Z + E) - P.eval Z) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN), ← Finset.sum_sub_distrib]
  refine SeriesBdd.sum _ fun j hj => ?_
  have hj : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hS : SeriesBdd v ρ (R ^ N) (∑ i ∈ Finset.range j, (Z + E) ^ i * Z ^ (j - 1 - i)) := by
    refine SeriesBdd.sum _ fun i hi => ((hZE.pow i).mul (hZ.pow _)).mono ?_
    have hi := Finset.mem_range.1 hi
    rw [← pow_add]
    exact pow_le_pow_right₀ hR (by omega)
  have hE' : SeriesBdd v ρ η (Z + E - Z) := by
    convert hE using 1
    ring
  rw [← mul_sub, ← geom_sum₂_mul]
  exact ((hP j).mul (hS.mul hE')).mono (le_of_eq (mul_assoc _ _ _).symm)

/-- The value at `Φ(g)` of the polynomial `F^Φ`, expanded in Taylor series at `H`, vanishes when `F(g) = 0`. -/
theorem sum_taylor_mul_pow_eq_zero {F : Polynomial K} {g : K} (hF : F.eval g = 0)
    (H : MvPowerSeries σ K) :
    ∑ i ∈ Finset.range (F.natDegree + 2),
      (Polynomial.taylor H (F.map Φ)).coeff i * (Φ g - H) ^ i = 0 := by
  have hlt : (Polynomial.taylor H (F.map Φ)).natDegree < F.natDegree + 2 := by
    rw [Polynomial.natDegree_taylor]
    exact Polynomial.natDegree_map_le.trans_lt (by omega)
  rw [← Polynomial.eval_eq_sum_range' hlt, Polynomial.taylor_eval, sub_add_cancel,
    Polynomial.eval_map, Polynomial.eval₂_at_apply, hF, map_zero]

theorem constantCoeff_eval_map (hΦ : ∀ c, constantCoeff (Φ c) = c) (P : Polynomial K)
    (H : MvPowerSeries σ K) : constantCoeff ((P.map Φ).eval H) = P.eval (constantCoeff H) := by
  rw [Polynomial.eval_map, Polynomial.hom_eval₂]
  have : (constantCoeff (σ := σ) (R := K)).comp Φ = RingHom.id K := RingHom.ext hΦ
  rw [this, Polynomial.eval₂_id]

theorem hasOrd_taylor_coeff_one_sub (hΦ : ∀ c, constantCoeff (Φ c) = c) (F : Polynomial K)
    {g : K} (H : MvPowerSeries σ K) (hH : constantCoeff H = g) :
    HasOrd 1 ((Polynomial.taylor H (F.map Φ)).coeff 1 - C (F.derivative.eval g)) := by
  rw [hasOrd_one_iff, map_sub, constantCoeff_C, Polynomial.taylor_coeff_one,
    Polynomial.derivative_map, constantCoeff_eval_map hΦ, hH, sub_self]

/-- **Newton's method for the coefficients.** If `F(g) = 0` and `F'(g) ≠ 0`, the coefficients of the series `Φ(c)` lie in a subring `S` for the coefficients `c` of `F`, `g ∈ S` and `F'(g)⁻¹ ∈ S`, then the coefficients of `Φ(g)` lie in `S`. -/
theorem mem_coeffSubring_of_eval_eq_zero (hΦ : ∀ c, constantCoeff (Φ c) = c) (S : Subring K)
    {F : Polynomial K} {g : K} (hF : F.eval g = 0) (hF' : F.derivative.eval g ≠ 0) (hg : g ∈ S)
    (hc : ∀ j, Φ (F.coeff j) ∈ coeffSubring S) (hu : (F.derivative.eval g)⁻¹ ∈ S) :
    Φ g ∈ coeffSubring S := by
  have hcS : ∀ j, F.coeff j ∈ S := fun j => by
    have := mem_coeffSubring.1 (hc j) 0
    rwa [coeff_zero_eq_constantCoeff_apply, hΦ] at this
  have huS : F.derivative.eval g ∈ S := by
    refine eval_mem_of_coeff_mem S (fun j => ?_) hg
    rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
    exact S.mul_mem (hcS _) (natCast_mem S _)
  have hW1 : HasOrd 1 (Φ g - C g) := by
    rw [hasOrd_one_iff, map_sub, hΦ, constantCoeff_C, sub_self]
  have hGS : ∀ i, (Polynomial.taylor (C g) (F.map Φ)).coeff i ∈ coeffSubring S := by
    intro i
    rw [Polynomial.taylor_coeff]
    refine eval_mem_of_coeff_mem _ (fun j => ?_) (C_mem_coeffSubring hg)
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map]
    exact mul_mem (natCast_mem _ _) (hc _)
  have hW := mem_coeffSubring_of_sum_eq_zero (G := fun i => (Polynomial.taylor (C g) (F.map Φ)).coeff i)
    S (sum_taylor_mul_pow_eq_zero hF (C g)) hW1
    (hasOrd_taylor_coeff_one_sub hΦ F (C g) (constantCoeff_C _)) hF' hGS huS hu
  have := add_mem hW (C_mem_coeffSubring (σ := σ) hg)
  rwa [sub_add_cancel] at this

/-- A small positive number `x ≤ 1` with `M x < c`. -/
theorem exists_pos_le_one_mul_lt (M : ℝ≥0) {c : ℝ≥0} (hc : 0 < c) :
    ∃ x : ℝ≥0, 0 < x ∧ x ≤ 1 ∧ M * x < c := by
  have hM1 : (0 : ℝ≥0) < M + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  refine ⟨min 1 (c / (M + 1)), lt_min one_pos (div_pos hc hM1), min_le_left _ _, ?_⟩
  calc M * min 1 (c / (M + 1)) ≤ M * (c / (M + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le
    _ < (M + 1) * (c / (M + 1)) := mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hc hM1)
    _ = c := mul_div_cancel₀ c hM1.ne'

theorem IsSeriesContraction.seriesBdd {Λ : ℝ≥0} (hΦ : IsSeriesContraction v Φ Λ) (g : K) :
    SeriesBdd v Λ (v g) (Φ g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simpa using (SeriesBdd.zero (v := v) (ρ := Λ) (B := 0) (σ := σ))
  · obtain ⟨s, hs, h⟩ := hΦ.strict g hg
    have := (seriesBdd_C Λ g).add h
    have e : C g + (Φ g - C g) = Φ g := by ring
    rw [e] at this
    exact this.mono (max_le le_rfl hs.le)

/-- **Newton's method for overconvergence.** Let `Φ` be a contraction at `Λ`. If `F(g) = 0` and `F'(g) ≠ 0` for a polynomial `F` over `K`, and the series `Φ(c)` are overconvergent at `Λ` for the coefficients `c` of `F`, then `Φ(g)` is overconvergent at `Λ`. -/
theorem IsSeriesContraction.isOverconvergent_of_eval_eq_zero {Λ : ℝ≥0}
    (hΦ : IsSeriesContraction v Φ Λ) {F : Polynomial K} {g : K} (hF : F.eval g = 0)
    (hF' : F.derivative.eval g ≠ 0) (hc : ∀ j, IsOverconvergent v Λ (Φ (F.coeff j))) :
    IsOverconvergent v Λ (Φ g) := by
  classical
  have hΛ := hΦ.pos
  obtain ⟨N, hN⟩ : ∃ N, F.natDegree = N := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, F.derivative.eval g = u := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := hu ▸ hF'
  have hvu : 0 < v u := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hu0)
  have hNG : (F.map Φ).natDegree ≤ N := hN ▸ Polynomial.natDegree_map_le
  have hNG' : (F.map Φ).derivative.natDegree ≤ N :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have hGY : (F.map Φ).eval (Φ g) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hF, map_zero]
  have hG'Y : (F.map Φ).derivative.eval (Φ g) = Φ u := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, hu]
  -- the coefficients at `Λ`
  obtain ⟨B₀, hB₀⟩ : ∃ B : ℝ≥0, ∀ j, SeriesBdd v Λ B ((F.map Φ).coeff j) := by
    refine ⟨F.support.sup fun j => v (F.coeff j), fun j => ?_⟩
    rw [Polynomial.coeff_map]
    refine (hΦ.seriesBdd _).mono ?_
    by_cases hj : j ∈ F.support
    · exact Finset.le_sup (f := fun j => v (F.coeff j)) hj
    · rw [Polynomial.notMem_support_iff.1 hj, v.map_zero]
      exact zero_le
  -- the coefficients at some `ρ₁ > Λ`
  obtain ⟨ρ₁, hρ₁, B₁, hB₁⟩ : ∃ ρ₁ > Λ, ∃ B, ∀ j, SeriesBdd v ρ₁ B ((F.map Φ).coeff j) := by
    obtain ⟨ρ₁, hρ₁, B, hB⟩ := IsOverconvergent.exists_finset (Finset.range (N + 1))
      (fun j _ => hc j)
    refine ⟨ρ₁, hρ₁, B, fun j => ?_⟩
    rw [Polynomial.coeff_map]
    by_cases hj : j < N + 1
    · exact hB j (Finset.mem_range.2 hj)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact SeriesBdd.zero
  -- the constants
  obtain ⟨R, hR, hY⟩ : ∃ R : ℝ≥0, 1 ≤ R ∧ SeriesBdd v Λ R (Φ g) :=
    ⟨max 1 (v g), le_max_left _ _, (hΦ.seriesBdd g).mono (le_max_right _ _)⟩
  obtain ⟨r, hr0, hr1, hMr⟩ := exists_pos_le_one_mul_lt (B₀ * R ^ N) hvu
  obtain ⟨η, hη0, hη1, hMη⟩ := exists_pos_le_one_mul_lt (B₀ * R ^ N) (mul_pos hvu hr0)
  have hMη' : B₀ * R ^ N * η < v u :=
    hMη.trans_le (mul_le_of_le_one_right zero_le hr1)
  obtain ⟨s, hs, hsΦ⟩ := hΦ.strict u hu0
  obtain ⟨n₀, hn₀⟩ := hΦ.tail g η hη0
  -- the splitting `Φ(g) = H + W`
  obtain ⟨n, hn⟩ : ∃ n, max n₀ 1 = n := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, truncDeg n (Φ g) = H := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, Φ g - H = W := ⟨_, rfl⟩
  have hHW : H + W = Φ g := by rw [← hWdef]; ring
  have hW1 : HasOrd 1 W := by
    rw [← hWdef, ← hHdef]
    exact (hasOrd_sub_truncDeg n (Φ g)).mono (by omega)
  have hWη : SeriesBdd v Λ η W := by
    intro α
    rw [← hWdef, ← hHdef, map_sub, coeff_truncDeg]
    split_ifs with h
    · simp
    · rw [sub_zero]
      exact hn₀ α (by omega)
  have hH : SeriesBdd v Λ R H := by
    intro α
    rw [← hHdef, coeff_truncDeg]
    split_ifs
    · exact hY α
    · simp
  have hHg : constantCoeff H = g := by
    have h0 : (0 : σ →₀ ℕ).degree < n := by rw [map_zero]; omega
    rw [← hHdef, ← coeff_zero_eq_constantCoeff_apply]
    simp only [coeff_truncDeg, h0, ↓reduceIte]
    rw [coeff_zero_eq_constantCoeff_apply, hΦ.constantCoeff_eq]
  have hsum : ∑ i ∈ Finset.range (N + 2), (Polynomial.taylor H (F.map Φ)).coeff i * W ^ i = 0 := by
    rw [← hN, ← hWdef]
    exact sum_taylor_mul_pow_eq_zero hF H
  have hG1 : HasOrd 1 ((Polynomial.taylor H (F.map Φ)).coeff 1 - C u) := by
    rw [← hu]
    exact hasOrd_taylor_coeff_one_sub hΦ.constantCoeff_eq F H hHg
  -- the bounds at `Λ`
  have h0Λ : SeriesBdd v Λ (B₀ * R ^ N * η) ((Polynomial.taylor H (F.map Φ)).coeff 0) := by
    have hd := seriesBdd_eval_add_sub_eval hNG hR hB₀ hH (by rwa [hHW]) hWη
    rw [hHW, hGY, zero_sub, SeriesBdd.neg_iff] at hd
    rwa [Polynomial.taylor_coeff_zero]
  have h1Λ : SeriesBdd v Λ (max (B₀ * R ^ N * η) s)
      ((Polynomial.taylor H (F.map Φ)).coeff 1 - C u) := by
    have hd := seriesBdd_eval_add_sub_eval hNG' hR (seriesBdd_derivative_coeff hB₀) hH
      (by rwa [hHW]) hWη
    rw [hHW, hG'Y] at hd
    have e : (Polynomial.taylor H (F.map Φ)).coeff 1 - C u =
        -(Φ u - (F.map Φ).derivative.eval H) + (Φ u - C u) := by
      rw [Polynomial.taylor_coeff_one]
      ring
    rw [e]
    exact hd.neg.add hsΦ
  have hkΛ : ∀ k, SeriesBdd v Λ (B₀ * R ^ N) ((Polynomial.taylor H (F.map Φ)).coeff k) :=
    seriesBdd_taylor_coeff hNG hR hB₀ hH
  -- the bounds at `ρ₁`
  obtain ⟨R₁, hR₁, hH₁⟩ : ∃ R₁ : ℝ≥0, 1 ≤ R₁ ∧ SeriesBdd v ρ₁ R₁ H :=
    ⟨max 1 (R * (ρ₁ / Λ) ^ n), le_max_left _ _, by
      rw [← hHdef]
      exact (seriesBdd_truncDeg n hY hΛ hρ₁.le).mono (le_max_right _ _)⟩
  have hkρ₁ : ∀ k, SeriesBdd v ρ₁ (B₁ * R₁ ^ N) ((Polynomial.taylor H (F.map Φ)).coeff k) :=
    seriesBdd_taylor_coeff hNG hR₁ hB₁ hH₁
  -- a radius `ρ > Λ` where the bounds hold
  have e0 := eventually_seriesBdd (v := v) (σ := σ) (B₁ * R₁ ^ N) hΛ hρ₁ hMη
  have e1 := eventually_seriesBdd (v := v) (σ := σ) (max (B₁ * R₁ ^ N) (v u)) hΛ hρ₁
    (max_lt hMη' hs)
  have e2 := eventually_seriesBdd (v := v) (σ := σ) (B₁ * R₁ ^ N) hΛ hρ₁
    ((lt_div_iff₀ hr0).2 hMr)
  have e3 : ∀ᶠ ρ in 𝓝[>] Λ, ρ ≤ ρ₁ :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hρ₁)
  have e4 : ∀ᶠ ρ in 𝓝[>] Λ, Λ < ρ := self_mem_nhdsWithin
  obtain ⟨ρ, h0, h1, h2, h3, h4⟩ := (e0.and (e1.and (e2.and (e3.and e4)))).exists
  have hWρ : SeriesBdd v ρ r W :=
    seriesBdd_of_sum_eq_zero (G := fun i => (Polynomial.taylor H (F.map Φ)).coeff i) hsum hW1
      hG1 hu0 hr1 (h0 _ h0Λ (hkρ₁ 0)) (h1 _ h1Λ ((hkρ₁ 1).sub (seriesBdd_C ρ₁ u)))
      (fun i => h2 _ (hkΛ (i + 2)) (hkρ₁ (i + 2))) (le_of_eq (div_mul_cancel₀ _ hr0.ne'))
  refine ⟨ρ, h4, max R₁ r, ?_⟩
  have := (hH₁.mono_radius h3).add hWρ
  rwa [hHW] at this

end Newton

end Singularity
