/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.GaussNorm
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# The Gauss norm of a power series with one radius in every variable

Let `R` be a commutative ring with a multiplicative nonarchimedean seminorm `v`, let `σ` be a finite set of variables and `r > 0`. For a power series `F = ∑ F_d t^d` over `R` in the variables `σ`, the Gauss norm of radius `r` is `N_r(F) = sup_d v(F_d) r^|d|`, where `|d|` is the total degree of the monomial `t^d`. It is finite when the terms `v(F_d) r^|d|` are bounded. This file proves the facts of Lemma 14.7 of the reference proof of P4 used for Statement P, item PC.7b.1 (Proposition 11.4.1 of Volume 10 of the handbook): on the series with finite norm, `N_r` is a multiplicative seminorm, its unit ball is integrally closed, and a series whose constant term has the largest term is a unit with `N_r(F⁻¹) = N_r(F)⁻¹`.

## The proof of multiplicativity

The bound `N_r(F G) ≤ N_r(F) N_r(G)` holds for any submultiplicative nonarchimedean `v`. For the converse take first a radius `0 < s < r`. The terms `v(F_d) s^|d|` are at most `N_r(F) (s / r)^|d|`, so they tend to `0` and the supremum `N_s(F)` is attained. Fix a monomial order and let `i` and `j` be the least monomials at which `N_s(F)` and `N_s(G)` are attained. In the coefficient `(F G)_(i + j) = ∑_(p + q = i + j) F_p G_q` every term other than `F_i G_j` is strictly smaller, since `p < i` or `q < j`. So `v((F G)_(i + j)) = v(F_i) v(G_j)` and `N_s(F) N_s(G) ≤ N_s(F G) ≤ N_r(F G)`. Letting `s` tend to `r` gives `v(F_d) r^|d| v(G_e) r^|e| ≤ N_r(F G)` for all `d` and `e`.

## Main results

* `Singularity.GaussSeries.gaussNorm_mul`: `N_r(F G) = N_r(F) N_r(G)` for series with finite norm.
* `Singularity.GaussSeries.gaussNorm_pow`: `N_r(F^n) = N_r(F)^n`.
* `Singularity.GaussSeries.gaussNorm_le_one_of_isIntegral`: if `F` has finite norm and satisfies a monic equation whose other coefficients have norm at most `1`, then `N_r(F) ≤ 1`.
* `Singularity.GaussSeries.gaussNorm_eq_inv_of_mul_eq_one`: if `F H = 1` and every term of `F` is at most `v(F_0)`, then `H` has finite norm and `N_r(H) = v(F_0)⁻¹ = N_r(F)⁻¹`.
* `Singularity.GaussSeries.exists_mul_eq_one_gaussNorm`: the same when `F_0` is a unit of `R`, with the inverse of `F`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Filter Topology

namespace Singularity

namespace GaussSeries

variable {σ R : Type*} [CommRing R] (v : MulRingSeminorm R)

theorem prod_const_pow (d : σ →₀ ℕ) (r : ℝ) : d.prod (fun _ e => r ^ e) = r ^ d.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

/-- The Gauss norm of radius `r` in every variable is the supremum of the terms `v(F_d) r^|d|`. -/
theorem gaussNorm_const (r : ℝ) (F : MvPowerSeries σ R) :
    gaussNorm v (fun _ => r) F = ⨆ d, v (coeff d F) * r ^ d.degree := by
  simp only [gaussNorm, prod_const_pow]

theorem hasGaussNorm_iff (r : ℝ) (F : MvPowerSeries σ R) :
    HasGaussNorm v (fun _ => r) F ↔
      BddAbove (Set.range fun d : σ →₀ ℕ => v (coeff d F) * r ^ d.degree) := by
  simp only [HasGaussNorm, prod_const_pow]

theorem hasGaussNorm_of_le {r : ℝ} {F : MvPowerSeries σ R} {a : ℝ}
    (h : ∀ d, v (coeff d F) * r ^ d.degree ≤ a) : HasGaussNorm v (fun _ => r) F := by
  rw [hasGaussNorm_iff]
  exact ⟨a, by rintro _ ⟨d, rfl⟩; exact h d⟩

theorem term_le_gaussNorm {r : ℝ} {F : MvPowerSeries σ R} (hF : HasGaussNorm v (fun _ => r) F)
    (d : σ →₀ ℕ) : v (coeff d F) * r ^ d.degree ≤ gaussNorm v (fun _ => r) F := by
  have := le_gaussNorm (v : R → ℝ) (fun _ => r) F hF d
  rwa [prod_const_pow] at this

theorem gaussNorm_nonneg' (r : ℝ) (F : MvPowerSeries σ R) : 0 ≤ gaussNorm v (fun _ => r) F :=
  gaussNorm_nonneg _ _ F fun a => apply_nonneg v a

theorem term_nonneg {r : ℝ} (hr : 0 ≤ r) (F : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    0 ≤ v (coeff d F) * r ^ d.degree :=
  mul_nonneg (apply_nonneg v _) (pow_nonneg hr _)

theorem gaussNorm_le {r a : ℝ} {F : MvPowerSeries σ R} (ha : 0 ≤ a)
    (h : ∀ d, v (coeff d F) * r ^ d.degree ≤ a) : gaussNorm v (fun _ => r) F ≤ a := by
  rw [gaussNorm_const]
  exact Real.iSup_le h ha

theorem term_one_le {r : ℝ} (d : σ →₀ ℕ) : v (coeff d (1 : MvPowerSeries σ R)) * r ^ d.degree ≤ 1 := by
  classical
  rw [coeff_one]
  split_ifs with h
  · subst h
    simp
  · simp

theorem gaussNorm_one {r : ℝ} : gaussNorm v (fun _ => r) (1 : MvPowerSeries σ R) = 1 := by
  refine le_antisymm (gaussNorm_le v zero_le_one fun d => term_one_le v d) ?_
  have h1 : HasGaussNorm v (fun _ => r) (1 : MvPowerSeries σ R) :=
    hasGaussNorm_of_le v fun d => term_one_le v d
  simpa using term_le_gaussNorm v h1 0

theorem hasGaussNorm_of_lt {r s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) {F : MvPowerSeries σ R}
    (hF : HasGaussNorm v (fun _ => r) F) : HasGaussNorm v (fun _ => s) F :=
  hasGaussNorm_of_le v fun d => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsr _)
    (apply_nonneg v _)).trans (term_le_gaussNorm v hF d)

theorem gaussNorm_le_of_le {r s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) {F : MvPowerSeries σ R}
    (hF : HasGaussNorm v (fun _ => r) F) :
    gaussNorm v (fun _ => s) F ≤ gaussNorm v (fun _ => r) F :=
  gaussNorm_le v (gaussNorm_nonneg' v r F) fun d => (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs hsr _) (apply_nonneg v _)).trans (term_le_gaussNorm v hF d)

section Finite

variable [Finite σ]

/-- At a radius `0 ≤ s < r`, only finitely many terms of a series with finite norm at `r` are at least `ε > 0`. -/
theorem finite_setOf_le_term {r s ε : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hε : 0 < ε)
    {F : MvPowerSeries σ R} (hF : HasGaussNorm v (fun _ => r) F) :
    {d : σ →₀ ℕ | ε ≤ v (coeff d F) * s ^ d.degree}.Finite := by
  have hr : 0 < r := hs.trans_lt hsr
  set K := gaussNorm v (fun _ => r) F
  set q := s / r
  have hq0 : 0 ≤ q := div_nonneg hs hr.le
  have hq1 : q < 1 := (div_lt_one hr).2 hsr
  have hlim : Tendsto (fun n : ℕ => K * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine (Finsupp.finite_of_degree_lt n₀).subset fun d hd => ?_
  simp only [Set.mem_ofPred_eq] at hd ⊢
  by_contra hlt
  have hs' : s = r * q := by rw [mul_div_cancel₀ s hr.ne']
  have hterm : v (coeff d F) * s ^ d.degree ≤ K * q ^ d.degree := by
    rw [hs', mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (term_le_gaussNorm v hF d) (pow_nonneg hq0 _)
  exact (hd.trans hterm).not_gt (hn₀ _ (not_lt.1 hlt))

/-- At a radius `0 ≤ s < r`, the Gauss norm of a series with finite norm at `r` is attained, and among the monomials where it is attained there is a least one for any monomial order. -/
theorem exists_least_achieves (m : MonomialOrder σ) {r s : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    {F : MvPowerSeries σ R} (hF : HasGaussNorm v (fun _ => r) F)
    (hpos : 0 < gaussNorm v (fun _ => s) F) :
    ∃ i, v (coeff i F) * s ^ i.degree = gaussNorm v (fun _ => s) F ∧
      ∀ d, m.toSyn d < m.toSyn i → v (coeff d F) * s ^ d.degree < gaussNorm v (fun _ => s) F := by
  classical
  have hFs := hasGaussNorm_of_lt v hs hsr.le hF
  set N := gaussNorm v (fun _ => s) F with hN
  -- the norm is attained
  have hB := finite_setOf_le_term v hs hsr (half_pos hpos) hF
  obtain ⟨d₁, hd₁⟩ : ∃ d, N / 2 < v (coeff d F) * s ^ d.degree := by
    have h : N / 2 < ⨆ d, v (coeff d F) * s ^ d.degree := by
      rw [← gaussNorm_const, ← hN]
      linarith
    exact exists_lt_of_lt_ciSup h
  obtain ⟨d₀, hd₀B, hd₀⟩ := hB.toFinset.exists_max_image (fun d => v (coeff d F) * s ^ d.degree)
    ⟨d₁, by simpa using hd₁.le⟩
  have hd₀N : v (coeff d₀ F) * s ^ d₀.degree = N := by
    refine le_antisymm (term_le_gaussNorm v hFs d₀) (gaussNorm_le v (term_nonneg v hs F d₀) ?_)
    intro d
    by_cases hd : N / 2 ≤ v (coeff d F) * s ^ d.degree
    · exact hd₀ d (by simpa using hd)
    · exact (not_le.1 hd).le.trans (by simpa using hd₀B)
  -- the least monomial where it is attained
  have hA := finite_setOf_le_term v hs hsr hpos hF
  obtain ⟨i, hiA, hi⟩ := hA.toFinset.exists_min_image m.toSyn ⟨d₀, by simp [hd₀N]⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hiA hi
  refine ⟨i, le_antisymm (term_le_gaussNorm v hFs i) hiA, fun d hd => ?_⟩
  refine lt_of_le_of_ne (term_le_gaussNorm v hFs d) fun h => ?_
  exact (hi d h.ge).not_gt hd

end Finite

section Nonarchimedean

variable {v} (hna : IsNonarchimedean (v : R → ℝ))
include hna

/-- A nonarchimedean bound for a finite sum, scaled by `t ≥ 0`. -/
theorem map_sum_mul_le {ι : Type*} (s : Finset ι) (f : ι → R) {t a : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (h : ∀ i ∈ s, v (f i) * t ≤ a) : v (∑ i ∈ s, f i) * t ≤ a := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simpa using ha) ?_
  intro j s hj ih h
  rw [Finset.sum_insert hj]
  calc v (f j + ∑ i ∈ s, f i) * t ≤ max (v (f j)) (v (∑ i ∈ s, f i)) * t :=
        mul_le_mul_of_nonneg_right (hna _ _) ht
    _ ≤ a := by
      rw [max_mul_of_nonneg _ _ ht]
      exact max_le (h j (Finset.mem_insert_self j s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Termwise bounds `a` for `F` and `b` for `G` give the termwise bound `a b` for `F G`. -/
theorem term_mul_le {r a b : ℝ} (hr : 0 ≤ r) {F G : MvPowerSeries σ R}
    (hF : ∀ d, v (coeff d F) * r ^ d.degree ≤ a) (hG : ∀ d, v (coeff d G) * r ^ d.degree ≤ b)
    (d : σ →₀ ℕ) : v (coeff d (F * G)) * r ^ d.degree ≤ a * b := by
  classical
  have ha : 0 ≤ a := (term_nonneg v hr F 0).trans (hF 0)
  have hb : 0 ≤ b := (term_nonneg v hr G 0).trans (hG 0)
  rw [coeff_mul]
  refine map_sum_mul_le hna _ _ (pow_nonneg hr _) (mul_nonneg ha hb) fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hd : d.degree = p.1.degree + p.2.degree := by rw [← hp, map_add]
  calc v (coeff p.1 F * coeff p.2 G) * r ^ d.degree =
        (v (coeff p.1 F) * r ^ p.1.degree) * (v (coeff p.2 G) * r ^ p.2.degree) := by
          rw [map_mul, hd, pow_add]; ring
    _ ≤ a * b := mul_le_mul (hF _) (hG _) (term_nonneg v hr G _) ha

theorem hasGaussNorm_mul {r : ℝ} (hr : 0 ≤ r) {F G : MvPowerSeries σ R}
    (hF : HasGaussNorm v (fun _ => r) F) (hG : HasGaussNorm v (fun _ => r) G) :
    HasGaussNorm v (fun _ => r) (F * G) :=
  hasGaussNorm_of_le v (term_mul_le hna hr (term_le_gaussNorm v hF) (term_le_gaussNorm v hG))

/-- The Gauss norm is submultiplicative. -/
theorem gaussNorm_mul_le {r : ℝ} (hr : 0 ≤ r) {F G : MvPowerSeries σ R}
    (hF : HasGaussNorm v (fun _ => r) F) (hG : HasGaussNorm v (fun _ => r) G) :
    gaussNorm v (fun _ => r) (F * G) ≤ gaussNorm v (fun _ => r) F * gaussNorm v (fun _ => r) G :=
  gaussNorm_le v (mul_nonneg (gaussNorm_nonneg' v r F) (gaussNorm_nonneg' v r G))
    (term_mul_le hna hr (term_le_gaussNorm v hF) (term_le_gaussNorm v hG))

theorem term_pow_le {r : ℝ} (hr : 0 ≤ r) {F : MvPowerSeries σ R}
    (hF : HasGaussNorm v (fun _ => r) F) (n : ℕ) (d : σ →₀ ℕ) :
    v (coeff d (F ^ n)) * r ^ d.degree ≤ gaussNorm v (fun _ => r) F ^ n := by
  induction n generalizing d with
  | zero => simpa using term_one_le (v := v) (r := r) d
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact term_mul_le hna hr ih (term_le_gaussNorm v hF) d

theorem hasGaussNorm_pow {r : ℝ} (hr : 0 ≤ r) {F : MvPowerSeries σ R}
    (hF : HasGaussNorm v (fun _ => r) F) (n : ℕ) : HasGaussNorm v (fun _ => r) (F ^ n) :=
  hasGaussNorm_of_le v (term_pow_le hna hr hF n)

section Finite

variable [Finite σ]

/-- Multiplicativity at a radius `0 < s < r` for series with finite norm at `r`. -/
theorem gaussNorm_mul_le_of_lt (m : MonomialOrder σ) {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    {F G : MvPowerSeries σ R} (hF : HasGaussNorm v (fun _ => r) F)
    (hG : HasGaussNorm v (fun _ => r) G) :
    gaussNorm v (fun _ => s) F * gaussNorm v (fun _ => s) G ≤ gaussNorm v (fun _ => s) (F * G) := by
  classical
  have hFs := hasGaussNorm_of_lt v hs.le hsr.le hF
  have hGs := hasGaussNorm_of_lt v hs.le hsr.le hG
  rcases (gaussNorm_nonneg' v s F).eq_or_lt with hF0 | hF0
  · rw [← hF0, zero_mul]
    exact gaussNorm_nonneg' v s _
  rcases (gaussNorm_nonneg' v s G).eq_or_lt with hG0 | hG0
  · rw [← hG0, mul_zero]
    exact gaussNorm_nonneg' v s _
  obtain ⟨i, hi, hil⟩ := exists_least_achieves v m hs.le hsr hF hF0
  obtain ⟨j, hj, hjl⟩ := exists_least_achieves v m hs.le hsr hG hG0
  refine gaussNorm_le_mul (v : R → ℝ) (fun _ => s) F G (map_mul v) hna
    (fun a => (map_neg_eq_map v a).symm) (hasGaussNorm_mul hna hs.le hFs hGs)
    ⟨i, j, ?_, ?_, ?_⟩
  · show v (coeff i F) * i.prod (fun _ e => s ^ e) = _
    rw [prod_const_pow, hi]
  · show v (coeff j G) * j.prod (fun _ e => s ^ e) = _
    rw [prod_const_pow, hj]
  intro p hp hne
  rw [Finset.mem_antidiagonal] at hp
  have hS : 0 < s ^ (i + j).degree := pow_pos hs _
  have hdeg : (i + j).degree = p.1.degree + p.2.degree := by rw [← hp, map_add]
  have hsyn : m.toSyn p.1 + m.toSyn p.2 = m.toSyn i + m.toSyn j := by
    rw [← map_add, ← map_add, hp]
  have hlt : (v (coeff p.1 F) * s ^ p.1.degree) * (v (coeff p.2 G) * s ^ p.2.degree) <
      gaussNorm v (fun _ => s) F * gaussNorm v (fun _ => s) G := by
    rcases lt_trichotomy (m.toSyn p.1) (m.toSyn i) with h | h | h
    · calc _ ≤ (v (coeff p.1 F) * s ^ p.1.degree) * gaussNorm v (fun _ => s) G :=
            mul_le_mul_of_nonneg_left (term_le_gaussNorm v hGs _) (term_nonneg v hs.le F _)
        _ < _ := mul_lt_mul_of_pos_right (hil _ h) hG0
    · have h1 : p.1 = i := m.toSyn.injective h
      have h2 : p.2 = j := by
        rw [h1] at hp
        exact add_left_cancel hp
      exact absurd (Prod.ext h1 h2) hne
    · have h2 : m.toSyn p.2 < m.toSyn j := by
        by_contra h2
        have := add_lt_add_of_lt_of_le h (not_lt.1 h2)
        rw [hsyn] at this
        exact lt_irrefl _ this
      calc _ ≤ gaussNorm v (fun _ => s) F * (v (coeff p.2 G) * s ^ p.2.degree) :=
            mul_le_mul_of_nonneg_right (term_le_gaussNorm v hFs _) (term_nonneg v hs.le G _)
        _ < _ := mul_lt_mul_of_pos_left (hjl _ h2) hF0
  rw [map_mul]
  refine lt_of_mul_lt_mul_right ?_ hS.le
  calc v (coeff p.1 F) * v (coeff p.2 G) * s ^ (i + j).degree =
        (v (coeff p.1 F) * s ^ p.1.degree) * (v (coeff p.2 G) * s ^ p.2.degree) := by
          rw [hdeg, pow_add]; ring
    _ < gaussNorm v (fun _ => s) F * gaussNorm v (fun _ => s) G := hlt
    _ = v (coeff i F) * v (coeff j G) * s ^ (i + j).degree := by
          rw [← hi, ← hj, map_add, pow_add]; ring

/-- The Gauss norm of radius `r > 0` is multiplicative on series with finite norm. -/
theorem gaussNorm_mul {r : ℝ} (hr : 0 < r) {F G : MvPowerSeries σ R}
    (hF : HasGaussNorm v (fun _ => r) F) (hG : HasGaussNorm v (fun _ => r) G) :
    gaussNorm v (fun _ => r) (F * G) = gaussNorm v (fun _ => r) F * gaussNorm v (fun _ => r) G := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  let m : MonomialOrder σ := MonomialOrder.lex
  have hFG := hasGaussNorm_mul hna hr.le hF hG
  refine le_antisymm (gaussNorm_mul_le hna hr.le hF hG) ?_
  have key : ∀ d e, (v (coeff d F) * r ^ d.degree) * (v (coeff e G) * r ^ e.degree) ≤
      gaussNorm v (fun _ => r) (F * G) := by
    intro d e
    have hc : Continuous fun s : ℝ =>
        (v (coeff d F) * s ^ d.degree) * (v (coeff e G) * s ^ e.degree) := by fun_prop
    refine le_of_tendsto ((hc.tendsto r).mono_left (nhdsWithin_le_nhds (s := Set.Iio r))) ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with s hs
    calc (v (coeff d F) * s ^ d.degree) * (v (coeff e G) * s ^ e.degree) ≤
          gaussNorm v (fun _ => s) F * gaussNorm v (fun _ => s) G :=
          mul_le_mul (term_le_gaussNorm v (hasGaussNorm_of_lt v hs.1.le hs.2.le hF) d)
            (term_le_gaussNorm v (hasGaussNorm_of_lt v hs.1.le hs.2.le hG) e)
            (term_nonneg v hs.1.le G e) (gaussNorm_nonneg' v s F)
      _ ≤ gaussNorm v (fun _ => s) (F * G) := gaussNorm_mul_le_of_lt hna m hs.1 hs.2 hF hG
      _ ≤ gaussNorm v (fun _ => r) (F * G) := gaussNorm_le_of_le v hs.1.le hs.2.le hFG
  rw [gaussNorm_const v r F, Real.iSup_mul_of_nonneg (gaussNorm_nonneg' v r G)]
  refine Real.iSup_le (fun d => ?_) (gaussNorm_nonneg' v r _)
  rw [gaussNorm_const v r G, Real.mul_iSup_of_nonneg (term_nonneg v hr.le F d)]
  exact Real.iSup_le (fun e => key d e) (gaussNorm_nonneg' v r _)

theorem gaussNorm_pow {r : ℝ} (hr : 0 < r) {F : MvPowerSeries σ R}
    (hF : HasGaussNorm v (fun _ => r) F) (n : ℕ) :
    gaussNorm v (fun _ => r) (F ^ n) = gaussNorm v (fun _ => r) F ^ n := by
  induction n with
  | zero => simp [gaussNorm_one]
  | succ n ih =>
    rw [pow_succ, gaussNorm_mul hna hr (hasGaussNorm_pow hna hr.le hF n) hF, ih, pow_succ]

/-- The unit ball of the Gauss norm is integrally closed among the series with finite norm: if `F^n + ∑_(i < n) a_i F^i = 0` with `n > 0` and `N_r(a_i) ≤ 1` for all `i < n`, then `N_r(F) ≤ 1`. -/
theorem gaussNorm_le_one_of_isIntegral {r : ℝ} (hr : 0 < r) {F : MvPowerSeries σ R}
    (hF : HasGaussNorm v (fun _ => r) F) {n : ℕ} (hn : 0 < n) (a : ℕ → MvPowerSeries σ R)
    (ha : ∀ i < n, HasGaussNorm v (fun _ => r) (a i) ∧ gaussNorm v (fun _ => r) (a i) ≤ 1)
    (h : F ^ n + ∑ i ∈ Finset.range n, a i * F ^ i = 0) : gaussNorm v (fun _ => r) F ≤ 1 := by
  set X := gaussNorm v (fun _ => r) F
  by_contra hX
  rw [not_le] at hX
  have hX0 : 0 ≤ X := zero_le_one.trans hX.le
  have hsum : ∀ d, v (coeff d (∑ i ∈ Finset.range n, a i * F ^ i)) * r ^ d.degree ≤ X ^ (n - 1) := by
    intro d
    rw [map_sum]
    refine map_sum_mul_le hna _ _ (pow_nonneg hr.le _) (pow_nonneg hX0 _) fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    calc v (coeff d (a i * F ^ i)) * r ^ d.degree ≤ 1 * X ^ i :=
          term_mul_le hna hr.le (fun d => (term_le_gaussNorm v (ha i hi').1 d).trans (ha i hi').2)
            (term_pow_le hna hr.le hF i) d
      _ ≤ X ^ (n - 1) := by
          rw [one_mul]
          exact pow_le_pow_right₀ hX.le (Nat.le_sub_one_of_lt hi')
  have hpow : gaussNorm v (fun _ => r) (F ^ n) ≤ X ^ (n - 1) := by
    refine gaussNorm_le v (pow_nonneg hX0 _) fun d => ?_
    rw [eq_neg_of_add_eq_zero_left h, map_neg, map_neg_eq_map]
    exact hsum d
  rw [gaussNorm_pow hna hr hF] at hpow
  have : X ^ (n - 1) < X ^ n := pow_lt_pow_right₀ hX (Nat.sub_lt hn zero_lt_one)
  linarith

omit [Finite σ] in
/-- If `F H = 1` and every term of `F` is at most `v(F_0)`, then every term of `H` is at most `v(F_0)⁻¹`. -/
theorem term_le_of_mul_eq_one {r : ℝ} (hr : 0 ≤ r) {F H : MvPowerSeries σ R} (hFH : F * H = 1)
    (hF : ∀ d, v (coeff d F) * r ^ d.degree ≤ v (coeff 0 F)) (d : σ →₀ ℕ) :
    v (coeff d H) * r ^ d.degree ≤ (v (coeff 0 F))⁻¹ := by
  classical
  set c := v (coeff 0 F)
  have h0 : coeff 0 F * coeff 0 H = 1 := by
    simp only [coeff_zero_eq_constantCoeff_apply]
    rw [← map_mul, hFH, map_one]
  have hc1 : c * v (coeff 0 H) = 1 := by rw [← map_mul, h0, map_one]
  have hc : 0 < c := lt_of_le_of_ne (apply_nonneg v _) fun h => by
    rw [← h, zero_mul] at hc1
    exact zero_ne_one hc1
  suffices ∀ n, ∀ d : σ →₀ ℕ, d.degree = n → v (coeff d H) * r ^ d.degree ≤ c⁻¹ from this _ d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0
    rw [map_zero, pow_zero, mul_one]
    exact (eq_inv_of_mul_eq_one_right hc1).le
  have hcoeff : coeff d (F * H) = 0 := by simp [hFH, coeff_one, hd0]
  have hmem : ((0 : σ →₀ ℕ), d) ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.2 (zero_add d)
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem] at hcoeff
  have heq := eq_neg_of_add_eq_zero_left hcoeff
  have hbound : c * (v (coeff d H) * r ^ d.degree) ≤ 1 := by
    rw [← mul_assoc]
    change v (coeff 0 F) * v (coeff d H) * r ^ d.degree ≤ 1
    rw [← map_mul, heq, map_neg_eq_map]
    refine map_sum_mul_le hna _ _ (pow_nonneg hr _) zero_le_one fun p hp => ?_
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    rw [Finset.mem_antidiagonal] at hp
    have h1 : p.1 ≠ 0 := by
      rintro h1
      apply hne
      rw [h1, zero_add] at hp
      exact Prod.ext h1 hp
    have hdeg : d.degree = p.1.degree + p.2.degree := by rw [← hp, map_add]
    have hlt : p.2.degree < n := by
      have : 0 < p.1.degree := Nat.pos_of_ne_zero fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
      omega
    calc v (coeff p.1 F * coeff p.2 H) * r ^ d.degree =
          (v (coeff p.1 F) * r ^ p.1.degree) * (v (coeff p.2 H) * r ^ p.2.degree) := by
            rw [map_mul, hdeg, pow_add]; ring
      _ ≤ c * c⁻¹ := mul_le_mul (hF _) (ih _ hlt _ rfl) (term_nonneg v hr H _) hc.le
      _ = 1 := mul_inv_cancel₀ hc.ne'
  calc v (coeff d H) * r ^ d.degree = c⁻¹ * (c * (v (coeff d H) * r ^ d.degree)) := by
        field_simp
    _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hc.le)
    _ = c⁻¹ := mul_one _

/-- A series `F` whose constant term has the largest term is a unit of the series with finite norm: if `F H = 1` and every term of `F` is at most `v(F_0)`, then `H` has finite norm and `N_r(H) = v(F_0)⁻¹ = N_r(F)⁻¹`. -/
theorem gaussNorm_eq_inv_of_mul_eq_one {r : ℝ} (hr : 0 < r) {F H : MvPowerSeries σ R}
    (hFH : F * H = 1) (hF : ∀ d, v (coeff d F) * r ^ d.degree ≤ v (coeff 0 F)) :
    HasGaussNorm v (fun _ => r) H ∧ gaussNorm v (fun _ => r) F = v (coeff 0 F) ∧
      gaussNorm v (fun _ => r) H = (v (coeff 0 F))⁻¹ := by
  have hH := hasGaussNorm_of_le v (term_le_of_mul_eq_one hna hr.le hFH hF)
  have hFn := hasGaussNorm_of_le v hF
  have hNF : gaussNorm v (fun _ => r) F = v (coeff 0 F) := by
    refine le_antisymm (gaussNorm_le v (apply_nonneg v _) hF) ?_
    simpa using term_le_gaussNorm v hFn 0
  refine ⟨hH, hNF, ?_⟩
  have h := gaussNorm_mul hna hr hFn hH
  rw [hFH, gaussNorm_one, hNF] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The units criterion of the Gauss norm: if the constant term of `F` is a unit of `R` and every term of `F` is at most `v(F_0)`, then `F` has an inverse `H` of finite norm with `N_r(H) = v(F_0)⁻¹ = N_r(F)⁻¹`. -/
theorem exists_mul_eq_one_gaussNorm {r : ℝ} (hr : 0 < r) {F : MvPowerSeries σ R}
    (hu : IsUnit (coeff 0 F)) (hF : ∀ d, v (coeff d F) * r ^ d.degree ≤ v (coeff 0 F)) :
    ∃ H, F * H = 1 ∧ HasGaussNorm v (fun _ => r) H ∧ gaussNorm v (fun _ => r) F = v (coeff 0 F) ∧
      gaussNorm v (fun _ => r) H = (v (coeff 0 F))⁻¹ := by
  obtain ⟨u, hu⟩ := hu
  have hFH : F * F.invOfUnit u = 1 :=
    mul_invOfUnit F u (by rw [← coeff_zero_eq_constantCoeff_apply, hu])
  exact ⟨_, hFH, gaussNorm_eq_inv_of_mul_eq_one hna hr hFH hF⟩

end Finite

end Nonarchimedean

end GaussSeries

end Singularity
