/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TranslationPoint
import Singularity.Monomialization.Chart.Gauss

/-!
# Polynomials with a top term, at a Gauss element

Part 1 of the proof that a coordinate translation along a non-monomial coordinate is not tight at its radius (item SC9 of #1435, the good radius of the induction step of Statement C). This file has the estimates on polynomials and on the point `Q_b` of a translation. Part 2 (`Charts.Proof.GoodRadius`) uses them.

**Top terms.** Fix `ρ ≥ 0` and weigh the coefficient `A_d` of a polynomial `A` over `Ω` by `|A_d| ρ^d`. The polynomial `A` has its top term at `D` (`Charts.IsTopAt`) when every weight is at most `1`, the weight at `D` is `1`, and every weight above `D` is below `1`. Top terms multiply: if `A` has its top term at `D` and `B` at `E`, then `AB` has its top term at `D + E`. Indeed `(AB)_d = Σ_{i + j = d} A_i B_j`, and for `d ≥ D + E` every pair except `(D, E)` has `i > D` or `j > E`. So `A^n` has its top term at `D n`.

**Composition.** Let `Q` have its top term at `D ≥ 1`, and let `ψ` have coefficients `|ψ_i| ≤ 1`, with `|ψ_n| = 1` and `|ψ_i| < 1` for `i > n`. Then the coefficient of `X^{D n}` in `ψ(Q) = Σ_i ψ_i Q^i` has weight `1`. For `i < n` the term `ψ_i Q^i` has weight below `1` at `D n > D i`, for `i > n` the factor `|ψ_i| < 1` makes it small, and the term `i = n` has weight `1`.

**At a Gauss element.** If `b` is a Gauss element over `F` and `ψ`, `Q` have coefficients in `F`, then `|ψ(Q(b))| ≥ 1`, by Proposition 13.2.4 at the index `D n`. The same holds at every `u` with `|u| ≤ 1` and `|u - Q(b)| < 1`, since `|u^i - v^i| ≤ |u - v|` on the closed unit ball.

**The point.** For a coordinate translation `α` of a regular local chart that is norm-nonincreasing at `|b|`, the point `Q_b` does not increase absolute values on the ring `R` of the chart: `Q_b(f)` is a limit of the truncations `Σ_{e < N} coeff_e α(f) b^e`, each of absolute value at most `|f|`.

## Main definitions and results

* `Charts.IsTopAt`, `Charts.IsTopAt.mul`, `Charts.IsTopAt.pow`: top terms of polynomials.
* `Charts.IsTopAt.absVal_coeff_comp`: the coefficient of `X^{D n}` in a composition.
* `Charts.one_le_absVal_aeval_of_isTopAt`: the bound `|ψ(u)| ≥ 1` near `Q(b)` for a Gauss element `b`.
* `Charts.IsCoordinateTranslation.absVal_point_le`: `|Q_b(f)| ≤ |f|` on the ring of the chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-! ### Weighted sums -/

/-- A sum of terms of weight below `g` has weight below `g`. -/
theorem absVal_sum_mul_lt {ι : Type*} (s : Finset ι) (t : ι → HahnSeries ℝ κ) {c g : ℝ≥0}
    (hg : 0 < g) (h : ∀ i ∈ s, absVal (t i) * c < g) : absVal (∑ i ∈ s, t i) * c < g := by
  refine Finset.sum_induction t (fun x => absVal x * c < g) (fun a b ha hb => ?_)
    (by simpa using hg) h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add absVal a b) zero_le) ?_
  rcases le_total (absVal a) (absVal b) with hab | hab
  · rwa [max_eq_right hab]
  · rwa [max_eq_left hab]

/-- A sum of terms of weight at most `g` has weight at most `g`. -/
theorem absVal_sum_mul_le {ι : Type*} (s : Finset ι) (t : ι → HahnSeries ℝ κ) {c g : ℝ≥0}
    (h : ∀ i ∈ s, absVal (t i) * c ≤ g) : absVal (∑ i ∈ s, t i) * c ≤ g := by
  refine Finset.sum_induction t (fun x => absVal x * c ≤ g) (fun a b ha hb => ?_)
    (by simp) h
  refine (mul_le_mul_of_nonneg_right (Valuation.map_add absVal a b) zero_le).trans ?_
  rcases le_total (absVal a) (absVal b) with hab | hab
  · rwa [max_eq_right hab]
  · rwa [max_eq_left hab]

/-- A sum with one term of weight `1` and all others of weight below `1` has weight `1`. -/
theorem absVal_sum_mul_eq_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {t : ι → HahnSeries ℝ κ}
    {c : ℝ≥0} {a : ι} (ha : a ∈ s) (h1 : absVal (t a) * c = 1)
    (h : ∀ i ∈ s, i ≠ a → absVal (t i) * c < 1) : absVal (∑ i ∈ s, t i) * c = 1 := by
  rw [← Finset.add_sum_erase s t ha]
  have hr := absVal_sum_mul_lt (s.erase a) t one_pos fun i hi =>
    h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [← h1] at hr
  rw [Valuation.map_add_eq_of_lt_left _ (lt_of_mul_lt_mul_right hr zero_le), h1]

/-! ### Top terms -/

/-- The polynomial `A` over `Ω` has its top term at `D` for the weight `ρ`: `|A_d| ρ^d ≤ 1` for every `d`, with equality at `d = D` and strict inequality for `d > D`. -/
def IsTopAt (ρ : ℝ≥0) (D : ℕ) (A : (HahnSeries ℝ κ)[X]) : Prop :=
  (∀ d, absVal (A.coeff d) * ρ ^ d ≤ 1) ∧ absVal (A.coeff D) * ρ ^ D = 1 ∧
    ∀ d, D < d → absVal (A.coeff d) * ρ ^ d < 1

variable {ρ : ℝ≥0}

theorem isTopAt_one : IsTopAt ρ 0 (1 : (HahnSeries ℝ κ)[X]) := by
  refine ⟨fun d => ?_, by simp, fun d hd => ?_⟩
  · rcases eq_or_ne d 0 with rfl | hd
    · simp
    · simp [coeff_one, hd]
  · simp [coeff_one, hd.ne']

private theorem absVal_mul_mul_pow (x y : HahnSeries ℝ κ) (i j : ℕ) :
    absVal (x * y) * ρ ^ (i + j) = (absVal x * ρ ^ i) * (absVal y * ρ ^ j) := by
  rw [map_mul, pow_add, mul_mul_mul_comm]

/-- Top terms multiply. -/
theorem IsTopAt.mul {D E : ℕ} {A B : (HahnSeries ℝ κ)[X]} (hA : IsTopAt ρ D A)
    (hB : IsTopAt ρ E B) : IsTopAt ρ (D + E) (A * B) := by
  have hle : ∀ x : ℕ × ℕ, absVal (A.coeff x.1 * B.coeff x.2) * ρ ^ (x.1 + x.2) ≤ 1 := fun x => by
    rw [absVal_mul_mul_pow]
    exact (mul_le_mul' (hA.1 _) (hB.1 _)).trans (one_mul 1).le
  have hlt : ∀ x : ℕ × ℕ, (D < x.1 ∨ E < x.2) →
      absVal (A.coeff x.1 * B.coeff x.2) * ρ ^ (x.1 + x.2) < 1 := fun x hx => by
    rw [absVal_mul_mul_pow]
    rcases hx with hx | hx
    · exact (mul_le_of_le_one_right zero_le (hB.1 _)).trans_lt (hA.2.2 _ hx)
    · exact (mul_le_of_le_one_left zero_le (hA.1 _)).trans_lt (hB.2.2 _ hx)
  refine ⟨fun d => ?_, ?_, fun d hd => ?_⟩
  · rw [coeff_mul]
    exact absVal_sum_mul_le _ _ fun x hx => by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      exact hle x
  · rw [coeff_mul]
    refine absVal_sum_mul_eq_one (a := (D, E)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)
      (by rw [absVal_mul_mul_pow, hA.2.1, hB.2.1, one_mul]) fun x hx hxa => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [← hx']
    refine hlt x ?_
    by_contra hno
    push Not at hno
    exact hxa (Prod.ext (by omega) (by omega))
  · rw [coeff_mul]
    exact absVal_sum_mul_lt _ _ one_pos fun x hx => by
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [← hx']
      refine hlt x ?_
      by_contra hno
      push Not at hno
      omega

/-- Powers of a polynomial with a top term at `D` have their top terms at the multiples of `D`. -/
theorem IsTopAt.pow {D : ℕ} {A : (HahnSeries ℝ κ)[X]} (hA : IsTopAt ρ D A) (n : ℕ) :
    IsTopAt ρ (D * n) (A ^ n) := by
  induction n with
  | zero => simpa using isTopAt_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hA

/-- **The coefficient of `X^{D n}` in a composition.** If `Q` has its top term at `D ≥ 1` and `ψ` has `|ψ_i| ≤ 1`, `|ψ_n| = 1` and `|ψ_i| < 1` for `i > n`, then the coefficient of `X^{D n}` in `ψ(Q)` has weight `1`. -/
theorem IsTopAt.absVal_coeff_comp {D : ℕ} {Q : (HahnSeries ℝ κ)[X]} (hQ : IsTopAt ρ D Q)
    (hD : 1 ≤ D) {ψ : (HahnSeries ℝ κ)[X]} {n : ℕ} (hψ : ∀ i, absVal (ψ.coeff i) ≤ 1)
    (hn : absVal (ψ.coeff n) = 1) (hn' : ∀ i, n < i → absVal (ψ.coeff i) < 1) :
    absVal ((ψ.comp Q).coeff (D * n)) * ρ ^ (D * n) = 1 := by
  classical
  have hterm : ∀ i, absVal (ψ.coeff i * (Q ^ i).coeff (D * n)) * ρ ^ (D * n) =
      absVal (ψ.coeff i) * (absVal ((Q ^ i).coeff (D * n)) * ρ ^ (D * n)) := fun i => by
    rw [map_mul, mul_assoc]
  rw [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff]
  simp only [coeff_C_mul]
  have hnmem : n ∈ ψ.support := mem_support_iff.2 fun h0 => by simp [h0] at hn
  refine absVal_sum_mul_eq_one hnmem (by rw [hterm, hn, one_mul, (hQ.pow n).2.1]) fun i _ hin => ?_
  rw [hterm]
  rcases lt_or_gt_of_ne hin with hi | hi
  · exact (mul_le_of_le_one_left zero_le (hψ i)).trans_lt
      ((hQ.pow i).2.2 _ (Nat.mul_lt_mul_of_pos_left hi (by omega)))
  · exact (mul_le_of_le_one_right zero_le ((hQ.pow i).1 _)).trans_lt (hn' i hi)

/-! ### At a Gauss element -/

/-- `|u^i - v^i| ≤ |u - v|` on the closed unit ball. -/
theorem absVal_pow_sub_pow_le {u v : HahnSeries ℝ κ} (hu : absVal u ≤ 1) (hv : absVal v ≤ 1)
    (i : ℕ) : absVal (u ^ i - v ^ i) ≤ absVal (u - v) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he : u ^ (i + 1) - v ^ (i + 1) = u * (u ^ i - v ^ i) + (u - v) * v ^ i := by ring
    rw [he]
    refine (Valuation.map_add absVal _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hu).trans ih
    · rw [map_mul, map_pow]
      exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hv)

variable {F : IntermediateField k (HahnSeries ℝ κ)}

/-- **The bound at a Gauss element.** Let `b` be a Gauss element over `F`, let `Q` over `F` have its top term at `D ≥ 1` for the weight `|b|`, and let `ψ` over `F` have `|ψ_i| ≤ 1`, `|ψ_n| = 1` and `|ψ_i| < 1` for `i > n`. Then `|ψ(u)| ≥ 1` for every `u` with `|u| ≤ 1` and `|u - Q(b)| < 1`. -/
theorem one_le_absVal_aeval_of_isTopAt {b : HahnSeries ℝ κ}
    (hG : IsGaussTuple F (fun _ : Unit => b) fun _ => absVal b) {D : ℕ} {Q : F[X]}
    (hQ : IsTopAt (absVal b) D (Q.map (algebraMap F (HahnSeries ℝ κ)))) (hD : 1 ≤ D) {ψ : F[X]}
    {n : ℕ} (hψ : ∀ i, absVal (ψ.coeff i : HahnSeries ℝ κ) ≤ 1)
    (hn : absVal (ψ.coeff n : HahnSeries ℝ κ) = 1)
    (hn' : ∀ i, n < i → absVal (ψ.coeff i : HahnSeries ℝ κ) < 1) {u : HahnSeries ℝ κ}
    (hu : absVal u ≤ 1) (huQ : absVal (u - aeval b Q) < 1) : 1 ≤ absVal (aeval u ψ) := by
  set φ := ψ.map (algebraMap F (HahnSeries ℝ κ))
  have hc := hQ.absVal_coeff_comp hD (ψ := φ) (n := n) (fun i => by simpa [φ] using hψ i)
    (by simpa [φ] using hn) fun i hi => by simpa [φ] using hn' i hi
  have hGa := absVal_coeff_mul_le_of_isGaussTuple hG (ψ.comp Q) (D * n)
  rw [← Polynomial.map_comp, coeff_map] at hc
  rw [aeval_comp] at hGa
  have h1 : 1 ≤ absVal (aeval (aeval b Q) ψ) := hc.symm.le.trans hGa
  set v := aeval b Q
  have hv : absVal v ≤ 1 := by
    have : v = u - (u - v) := by ring
    rw [this]
    exact (Valuation.map_sub absVal _ _).trans (max_le hu huQ.le)
  have hdiff : absVal (aeval u ψ - aeval v ψ) < 1 := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt absVal one_ne_zero fun i _ => ?_
    rw [← smul_sub, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left zero_le (hψ i)).trans_lt
      ((absVal_pow_sub_pow_le hu hv i).trans_lt huQ)
  by_contra hlt
  push Not at hlt
  have : aeval v ψ = aeval u ψ - (aeval u ψ - aeval v ψ) := by ring
  rw [this] at h1
  exact (lt_of_le_of_lt (Valuation.map_sub absVal _ _) (max_lt hlt hdiff)).not_ge h1

/-! ### The point does not increase absolute values -/

namespace IsCoordinateTranslation

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {l : C.Idx}
  {α : L →ₐ[k] PowerSeries L} (hC : IsRegularLocalChart L C) (h : IsCoordinateTranslation L C l α)
  {b : HahnSeries ℝ κ} (hb : absVal b < 1)

/-- **`|Q_b(f)| ≤ |f|` on the ring of the chart**, when `α` is norm-nonincreasing at `|b|`. -/
theorem absVal_point_le (hn : IsNormNonincreasingAt L α (absVal b)) (f : C.ring) :
    absVal (point hC h hb f) ≤ absVal (f : HahnSeries ℝ κ) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have hf : 0 < absVal (f : HahnSeries ℝ κ) :=
    (Valuation.pos_iff absVal).2 fun h0 => hf0 (Subtype.ext h0)
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hf hb
  have hRL : (C.ring : Set (HahnSeries ℝ κ)) ⊆ L := hC.model.localRing_subset
  have htail : absVal (truncEval b (ringSeries hC h f) N - point hC h hb f) ≤ absVal b ^ N :=
    absVal_truncEval_sub_seriesEval_le (fun _ hs => hC.model.absVal_le_one hs) hb
      (ringSeries hC h f) N
  have htrunc : absVal (truncEval b (ringSeries hC h f) N) ≤ absVal (f : HahnSeries ℝ κ) := by
    rw [truncEval_eq_sum]
    refine Valuation.map_sum_le absVal fun d _ => ?_
    rw [coe_coeff_ringSeries, map_mul, map_pow]
    exact hn ⟨_, hRL f.2⟩ d
  have : point hC h hb f = truncEval b (ringSeries hC h f) N -
      (truncEval b (ringSeries hC h f) N - point hC h hb f) := by ring
  rw [this]
  exact (Valuation.map_sub absVal _ _).trans (max_le htrunc (htail.trans hN.le))

end IsCoordinateTranslation

end Singularity.Charts
