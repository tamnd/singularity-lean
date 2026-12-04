/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Singularity.Valuation.Uniformization.LexWeights

/-!
# The moment curve of a lexicographic weight

Target T8, milestone S16, issue #686. This file proves the statement (∗) and Lemma 3.2 (a positivity test) of Section 3.2 of the research note "LU^reg for Abhyankar valuations of rank 3 and rank 4" (`plans/research-lureg-rank34.md`), and the constant sign argument of step 3 of the proof of Lemma 3.3. The result goes into Section 12.18 of the handbook (Volume 9). The numbers here are the numbers of the note.

## The setting

Let `λ_1, ..., λ_h ∈ ℝ^r` be a lexicographic weight. For `ε > 0` the note puts `λ(ε) = λ_1 + ε λ_2 + ... + ε^{h-1} λ_h`, a point of the moment curve of the weight (`momentCurve`). For `v ∈ ℝ^r` the number `λ(ε) · v` is the value at `ε` of the polynomial `p_v = Σ_j (λ_j · v) X^{j-1}` (`momentPoly`, `momentCurve_dotProduct`). The statement (∗) of the note says that `(λ_j · v)_j > 0` lexicographically if and only if `p_v(ε) > 0` for all small `ε > 0`. Here the indices start at `0`: the entry `j` of `c : Fin h → ℝ` is the coefficient of `X^j`.

## Main definitions

* `Singularity.MomentCurve.momentCurve lam ε`: the point `λ(ε)` of the moment curve.
* `Singularity.MomentCurve.momentPoly c`: the polynomial `Σ_j c_j X^j`.

## Main results

* `Singularity.MomentCurve.eventually_pos_of_lowest_coeff_pos`: a real polynomial with a positive lowest coefficient (`trailingCoeff`) is positive on an interval `(0, ε_1]`.
* `Singularity.MomentCurve.constant_sign_near_zero`: finitely many nonzero real polynomials have no root on an interval `(0, ε_1]`.
* `Singularity.MomentCurve.exists_pos_of_nonneg`: the constant sign argument of step 3 of the proof of Lemma 3.3. Below each `ε_0 > 0` there is `ε_1` such that each of the polynomials that is at least `0` at `ε_1` is positive on `(0, ε_1]`.
* `Singularity.MomentCurve.exists_eval_momentPoly_pos_iff`: the statement (∗) of the note.
* `Singularity.MomentCurve.pos_dotProduct_of_mem_interior`: a nonzero linear form that is at least `0` on a set is positive on its interior.
* `Singularity.MomentCurve.toLex_pos_of_momentCurve_mem_interior`: Lemma 3.2 of the note.

## The check of the note

The statement (∗) and Lemma 3.2 are correct. In (∗) the injectivity of the weight is not needed: the statement holds for each coefficient vector, and both sides are false for the zero vector. In Lemma 3.2 the set `τ` need not be a cone, and `d` need not be an integer vector: the proof uses only that `x · d ≥ 0` on `τ` and that the curve lies in the interior of `τ`. The polynomial statements are those proposed in Section 5.2 of the note, with one change that the referee report on the note asks for: `eventually_pos_of_lowest_coeff_pos` assumes `0 < p.trailingCoeff`, and the hypothesis `p ≠ 0` of the note is dropped, because it follows.

## References

* The research note `plans/research-lureg-rank34.md`, Section 3.2 (the statement (∗), Lemma 3.2, Lemma 3.3) and Section 5.2.
* The handbook, Volume 9, Section 12.18.
-/

namespace Singularity.MomentCurve

open Polynomial Filter Topology Set

/-! ### Signs of real polynomials near `0` -/

/-- **Small positive numbers.** A property that holds eventually in `𝓝[>] 0` holds on an interval `(0, ε_1]`. -/
theorem exists_Ioc_of_eventually {P : ℝ → Prop} (hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁, P ε := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hP
  exact ⟨u, hu, fun ε hε => hsub hε⟩

/-- **A polynomial whose lowest coefficient is positive is positive near `0`.** The coefficients of `X^m` with `m < n` vanish and the coefficient of `X^n` is positive. -/
theorem eventually_pos_of_coeff (p : ℝ[X]) (n : ℕ) (hlow : ∀ m < n, p.coeff m = 0)
    (hn : 0 < p.coeff n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < p.eval ε := by
  obtain ⟨q, hq⟩ := Polynomial.X_pow_dvd_iff.2 hlow
  have hq0 : 0 < q.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have := hn
    rw [hq, Polynomial.coeff_X_pow_mul'] at this
    simpa using this
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), q.eval x ∈ Ioi 0 := q.continuousAt (Ioi_mem_nhds hq0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with x hx hx0
  rw [hq, eval_mul, eval_pow, eval_X]
  exact mul_pos (pow_pos hx0 _) hx

/-- **A polynomial whose lowest coefficient is positive is positive on `(0, ε_1]`** (Section 5.2 of the note). -/
theorem eventually_pos_of_lowest_coeff_pos (p : Polynomial ℝ) (h : 0 < p.trailingCoeff) :
    ∃ ε₁ > 0, ∀ ε ∈ Set.Ioc 0 ε₁, 0 < p.eval ε :=
  exists_Ioc_of_eventually <| eventually_pos_of_coeff p p.natTrailingDegree
    (fun _ hm => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm) h

/-- **A nonzero polynomial has no root near `0` on the right.** -/
theorem eventually_ne_zero (p : ℝ[X]) (hp : p ≠ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p.eval ε ≠ 0 := by
  have hlow : ∀ m < p.natTrailingDegree, p.coeff m = 0 :=
    fun _ hm => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm
  have hne : p.coeff p.natTrailingDegree ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp
  rcases hne.lt_or_gt with hneg | hpos
  · have := eventually_pos_of_coeff (-p) p.natTrailingDegree
      (fun m hm => by rw [coeff_neg, hlow m hm, neg_zero]) (by rw [coeff_neg]; linarith)
    filter_upwards [this] with x hx
    rw [eval_neg] at hx
    linarith
  · filter_upwards [eventually_pos_of_coeff p _ hlow hpos] with x hx
    exact hx.ne'

/-- **Finitely many nonzero polynomials have no root on `(0, ε_1]`** (Section 5.2 of the note). -/
theorem constant_sign_near_zero (ps : Finset (Polynomial ℝ)) (h : ∀ p ∈ ps, p ≠ 0) :
    ∃ ε₁ > 0, ∀ p ∈ ps, ∀ ε ∈ Set.Ioc 0 ε₁, p.eval ε ≠ 0 := by
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ ps, p.eval ε ≠ 0 :=
    (Filter.eventually_all_finset ps).2 fun p hp => eventually_ne_zero p (h p hp)
  obtain ⟨ε₁, hε₁, hP⟩ := exists_Ioc_of_eventually hall
  exact ⟨ε₁, hε₁, fun p hp ε hε => hP ε hε p hp⟩

/-- **The constant sign argument** (step 3 of the proof of Lemma 3.3 of the note). Let `ps` be a finite set of nonzero real polynomials and `ε_0 > 0`. There is `ε_1 ∈ (0, ε_0]` such that each `p ∈ ps` with `p(ε_1) ≥ 0` is positive on `(0, ε_1]`. -/
theorem exists_pos_of_nonneg (ps : Finset (Polynomial ℝ)) (h : ∀ p ∈ ps, p ≠ 0) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) : ∃ ε₁ > 0, ε₁ ≤ ε₀ ∧
      ∀ p ∈ ps, 0 ≤ p.eval ε₁ → ∀ ε ∈ Set.Ioc 0 ε₁, 0 < p.eval ε := by
  obtain ⟨ε₂, hε₂, hne⟩ := constant_sign_near_zero ps h
  refine ⟨min ε₀ ε₂, lt_min hε₀ hε₂, min_le_left _ _, fun p hp hnonneg ε hε => ?_⟩
  have hsub : ∀ x ∈ Ioc 0 (min ε₀ ε₂), x ∈ Ioc 0 ε₂ :=
    fun x hx => ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hε.2 p.continuousOn ⟨hle, hnonneg⟩
  exact hne p hp c (hsub c ⟨hε.1.trans_le hc.1, hc.2⟩) hc0

/-! ### The moment curve -/

/-- **The point `λ(ε) = λ_1 + ε λ_2 + ... + ε^{h-1} λ_h` of the moment curve** (Section 3.2 of the note). -/
def momentCurve {h : ℕ} {ι : Type*} (lam : Fin h → ι → ℝ) (ε : ℝ) : ι → ℝ :=
  ∑ j : Fin h, ε ^ (j : ℕ) • lam j

/-- **The polynomial `Σ_j c_j X^j`.** For `c_j = λ_j · v` it is the polynomial `p_v` of the note. -/
noncomputable def momentPoly {h : ℕ} (c : Fin h → ℝ) : ℝ[X] :=
  ∑ j : Fin h, C (c j) * X ^ (j : ℕ)

theorem eval_momentPoly {h : ℕ} (c : Fin h → ℝ) (ε : ℝ) :
    (momentPoly c).eval ε = ∑ j, c j * ε ^ (j : ℕ) := by
  simp [momentPoly, eval_finsetSum]

/-- **`λ(ε) · v = p_v(ε)`** (Section 3.2 of the note). -/
theorem momentCurve_dotProduct {h : ℕ} {ι : Type*} [Fintype ι] (lam : Fin h → ι → ℝ)
    (v : ι → ℝ) (ε : ℝ) :
    momentCurve lam ε ⬝ᵥ v = (momentPoly fun j => lam j ⬝ᵥ v).eval ε := by
  rw [eval_momentPoly, momentCurve, sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_dotProduct, smul_eq_mul, mul_comm]

theorem coeff_momentPoly {h : ℕ} (c : Fin h → ℝ) (j : Fin h) :
    (momentPoly c).coeff j = c j := by
  rw [momentPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp only [ite_eq_right_iff]
    intro hjb
    exact absurd (Fin.ext hjb.symm) hb
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **The lowest coefficient of `p_v` decides its sign near `0`.** If `c` is lexicographically positive, then `Σ_j c_j ε^j > 0` for all small `ε > 0`. -/
theorem eventually_pos_of_toLex_pos {h : ℕ} {c : Fin h → ℝ} (hc : 0 < toLex c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (momentPoly c).eval ε := by
  obtain ⟨i, hbefore, hpos⟩ := (LexWeights.toLex_pos_iff c).1 hc
  refine eventually_pos_of_coeff _ i (fun m hm => ?_) (by rwa [coeff_momentPoly])
  have hmh : m < h := hm.trans i.2
  have := coeff_momentPoly c ⟨m, hmh⟩
  simp only at this
  rw [this]
  exact hbefore ⟨m, hmh⟩ hm

/-- **The statement (∗) of the note.** The vector `c` is lexicographically positive if and only if `Σ_j c_j ε^j > 0` for all `ε` in an interval `(0, ε_1]`. -/
theorem exists_eval_momentPoly_pos_iff {h : ℕ} (c : Fin h → ℝ) :
    (∃ ε₁ > 0, ∀ ε ∈ Set.Ioc 0 ε₁, 0 < (momentPoly c).eval ε) ↔ 0 < toLex c := by
  constructor
  · rintro ⟨ε₁, hε₁, hpos⟩
    rcases lt_trichotomy (toLex c) 0 with hneg | hzero | hgt
    · -- The vector `-c` is positive, so `p_{-c} > 0` near `0`.
      have hnc : 0 < toLex (-c) := by
        rw [LexWeights.toLex_pos_iff]
        obtain ⟨i, hbefore, hlt⟩ := (LexWeights.toLex_lt_toLex_iff c 0).1 hneg
        exact ⟨i, fun j hj => by simp [hbefore j hj], by simpa using hlt⟩
      obtain ⟨ε₂, hε₂, hneg'⟩ := exists_Ioc_of_eventually (eventually_pos_of_toLex_pos hnc)
      have hε : min ε₁ ε₂ ∈ Ioc 0 ε₁ := ⟨lt_min hε₁ hε₂, min_le_left _ _⟩
      have h1 := hpos _ hε
      have h2 := hneg' _ ⟨lt_min hε₁ hε₂, min_le_right _ _⟩
      rw [eval_momentPoly] at h1 h2
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h2
      linarith
    · have hc0 : c = 0 := by
        have := congrArg ofLex hzero
        simpa using this
      have := hpos ε₁ ⟨hε₁, le_rfl⟩
      simp [hc0, eval_momentPoly] at this
    · exact hgt
  · intro hc
    exact exists_Ioc_of_eventually (eventually_pos_of_toLex_pos hc)

/-! ### The positivity test -/

/-- **A nonzero linear form that is at least `0` on a set is positive on its interior.** -/
theorem pos_dotProduct_of_mem_interior {ι : Type*} [Fintype ι] {τ : Set (ι → ℝ)} {d : ι → ℝ}
    (hd : d ≠ 0) (hτ : ∀ x ∈ τ, 0 ≤ x ⬝ᵥ d) {x : ι → ℝ} (hx : x ∈ interior τ) :
    0 < x ⬝ᵥ d := by
  have hcont : Continuous fun t : ℝ => x - t • d := by fun_prop
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), x - t • d ∈ τ := by
    have := hcont.tendsto 0
    simp only [zero_smul, sub_zero] at this
    exact this (mem_interior_iff_mem_nhds.1 hx)
  have hmem' : ∀ᶠ t in 𝓝[>] (0 : ℝ), x - t • d ∈ τ := nhdsWithin_le_nhds hmem
  obtain ⟨t, ht, htpos⟩ := (hmem'.and self_mem_nhdsWithin).exists
  have h1 := hτ _ ht
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h1
  have hdd : 0 < d ⬝ᵥ d := by
    have hne : d ⬝ᵥ d ≠ 0 := fun h0 => hd (dotProduct_self_eq_zero.1 h0)
    have hnonneg : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun i _ => mul_self_nonneg (d i)
    exact lt_of_le_of_ne hnonneg hne.symm
  have : 0 < t * (d ⬝ᵥ d) := mul_pos htpos hdd
  linarith

/-- **Lemma 3.2 of the note (a positivity test).** Let `τ ⊆ ℝ^r` be a set, and `d ≠ 0` with `x · d ≥ 0` on `τ` (for a cone `τ`: `d ∈ τ^∨`). If the moment curve `λ(ε)` lies in the interior of `τ` for all `ε ∈ (0, ε_1]`, then `(λ_j · d)_j > 0` lexicographically, that is, `ω(T^d) > 0` for the monomial valuation `ω` with the lexicographic weight `(λ_1, ..., λ_h)`. -/
theorem toLex_pos_of_momentCurve_mem_interior {h : ℕ} {ι : Type*} [Fintype ι]
    (lam : Fin h → ι → ℝ) {τ : Set (ι → ℝ)} {d : ι → ℝ} (hd : d ≠ 0)
    (hτ : ∀ x ∈ τ, 0 ≤ x ⬝ᵥ d) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hcurve : ∀ ε ∈ Set.Ioc 0 ε₁, momentCurve lam ε ∈ interior τ) :
    0 < toLex fun j => lam j ⬝ᵥ d := by
  rw [← exists_eval_momentPoly_pos_iff]
  refine ⟨ε₁, hε₁, fun ε hε => ?_⟩
  rw [← momentCurve_dotProduct]
  exact pos_dotProduct_of_mem_interior hd hτ (hcurve ε hε)

end Singularity.MomentCurve
