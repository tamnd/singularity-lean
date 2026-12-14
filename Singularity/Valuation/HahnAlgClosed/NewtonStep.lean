/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.HahnAlgClosed.GaussValue
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Newton step over a Hahn field

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It is the second step of the proof of Lemma 9.9.1, part 1, of the handbook (Volume 9): the Hahn field `HahnSeries ℝ K` over an algebraically closed field `K` is algebraically closed ([Kap42], MacLane).

Let `Q ∈ H[X]` with `Q(0) ≠ 0` and `deg Q ≥ 1`, and let `m = v(Q_0)`. The first slope of the Newton polygon of `Q` is `g = max (m - v(Q_i)) / i` over the indices `i ≥ 1` of the nonzero coefficients. The field `ℝ` is divisible, so `g ∈ ℝ`. Then `m ≤ v(Q_i) + ig` for each `i`, with equality at `i = 0` and at an index `i ≥ 1`. The residual polynomial `R(Z) = ∑ (Q_i)_{m - ig} Z^i` over `K` has a nonzero constant term and degree at least `1`. The field `K` is algebraically closed, so `R` has a root `z ≠ 0`. Then `v(Q(z t^g)) > m`.

## Main results

* `exists_newton_step`: there are `g ∈ ℝ` and `z ∈ K`, `z ≠ 0`, with `v(Q_0) ≤ v(Q_i) + ig` for each `i` and `v(Q_0) < v(Q(z t^g))`.

## References

* The handbook, Volume 9, Lemma 9.9.1.
* S. MacLane, The universality of formal power series fields, Bull. Amer. Math. Soc. 45 (1939).
* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
-/

open Polynomial

namespace Singularity

namespace T5HahnAlgClosed

variable {K : Type*} [Field K]

/-- If `m ≤ v(x)` and the coefficient of `x` at `m` is `0`, then `m < v(x)`. -/
theorem lt_orderTop_of_le_of_coeff_eq_zero {x : HahnSeries ℝ K} {m : ℝ}
    (h : (m : WithTop ℝ) ≤ x.orderTop) (h0 : x.coeff m = 0) : (m : WithTop ℝ) < x.orderTop := by
  refine lt_of_le_of_ne h fun he => ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at he
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_eq_coe] at he
  exact (mt HahnSeries.coeff_order_eq_zero.1 hx) (he ▸ h0)

/-- The coefficient of `x * single b r` at `c` is the coefficient of `x` at `c - b` times `r`. -/
theorem coeff_mul_single_sub (x : HahnSeries ℝ K) (b c : ℝ) (r : K) :
    (x * HahnSeries.single b r).coeff c = x.coeff (c - b) * r := by
  have h := HahnSeries.coeff_mul_single_add (x := x) (r := r) (a := c - b) (b := b)
  rwa [sub_add_cancel] at h

/-- **The Newton step.** Let `K` be algebraically closed and let `Q ∈ H[X]` with `Q(0) ≠ 0` and `deg Q ≥ 1`. Then there are `g ∈ ℝ` and `z ∈ K`, `z ≠ 0`, with `v(Q_0) ≤ v(Q_i) + ig` for each `i` and `v(Q_0) < v(Q(z t^g))`. -/
theorem exists_newton_step [IsAlgClosed K] (Q : (HahnSeries ℝ K)[X]) (h0 : Q.coeff 0 ≠ 0)
    (hd : 1 ≤ Q.natDegree) :
    ∃ g : ℝ, ∃ z : K, z ≠ 0 ∧
      (∀ i : ℕ, (Q.coeff 0).orderTop ≤ (Q.coeff i).orderTop + ((i * g : ℝ) : WithTop ℝ)) ∧
      (Q.coeff 0).orderTop < (Q.eval (HahnSeries.single g z)).orderTop := by
  classical
  set n := Q.natDegree with hn
  set m : ℝ := (Q.coeff 0).order with hm
  have hm' : (Q.coeff 0).orderTop = (m : WithTop ℝ) :=
    (HahnSeries.order_eq_orderTop_of_ne_zero h0).symm
  have hQ : Q ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  set S := (Finset.range (n + 1)).filter (fun i => 1 ≤ i ∧ Q.coeff i ≠ 0) with hS
  have hnS : n ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.self_mem_range_succ n, hd, leadingCoeff_ne_zero.2 hQ⟩
  have hSne : S.Nonempty := ⟨n, hnS⟩
  set r : ℕ → ℝ := fun i => (m - (Q.coeff i).order) / i with hr
  set g := S.sup' hSne r with hg
  obtain ⟨i₀, hi₀S, hi₀⟩ := Finset.exists_mem_eq_sup' hSne r
  rw [hS, Finset.mem_filter] at hi₀S
  obtain ⟨-, hi₀1, hi₀0⟩ := hi₀S
  have hi₀pos : (0 : ℝ) < i₀ := by exact_mod_cast hi₀1
  -- the main inequality
  have hA : ∀ i : ℕ, (m : WithTop ℝ) ≤ (Q.coeff i).orderTop + ((i * g : ℝ) : WithTop ℝ) := by
    intro i
    by_cases hi0 : Q.coeff i = 0
    · simp [hi0]
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · simp [hm']
    have hiS : i ∈ S := by
      rw [hS, Finset.mem_filter]
      exact ⟨Finset.mem_range_succ_iff.2 (le_natDegree_of_ne_zero hi0), hi1, hi0⟩
    have hle : r i ≤ g := Finset.le_sup' r hiS
    have hipos : (0 : ℝ) < i := by exact_mod_cast hi1
    rw [hr, div_le_iff₀ hipos] at hle
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hi0, ← WithTop.coe_add, WithTop.coe_le_coe]
    linarith
  -- the residual polynomial
  set R : K[X] := ∑ i ∈ Finset.range (n + 1), monomial i ((Q.coeff i).coeff (m - i * g)) with hR
  have hRcoeff : ∀ j, j ≤ n → R.coeff j = (Q.coeff j).coeff (m - j * g) := by
    intro j hj
    rw [hR, finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [coeff_monomial, hb]
    · intro hj'
      exact absurd (Finset.mem_range_succ_iff.2 hj) hj'
  have hR0 : R.coeff 0 ≠ 0 := by
    rw [hRcoeff 0 (Nat.zero_le _)]
    simpa [hm] using mt HahnSeries.coeff_order_eq_zero.1 h0
  have hi₀n : i₀ ≤ n := le_natDegree_of_ne_zero hi₀0
  have hRi₀ : R.coeff i₀ ≠ 0 := by
    rw [hRcoeff i₀ hi₀n]
    have hi₀ne : (i₀ : ℝ) ≠ 0 := hi₀pos.ne'
    have hmul : (i₀ : ℝ) * r i₀ = m - (Q.coeff i₀).order := by
      simp only [hr]
      field_simp
    have : m - i₀ * g = (Q.coeff i₀).order := by
      rw [hg, hi₀]
      linarith
    rw [this]
    exact mt HahnSeries.coeff_order_eq_zero.1 hi₀0
  have hRdeg : R.degree ≠ 0 := by
    intro h
    have h1 := le_natDegree_of_ne_zero hRi₀
    have h2 : R.natDegree = 0 := natDegree_eq_of_degree_eq_some h
    rw [h2] at h1
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root R hRdeg
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hR0
    rw [coeff_zero_eq_eval_zero]
    exact hz
  refine ⟨g, z, hz0, fun i => hm' ▸ hA i, ?_⟩
  -- the value of `Q(z t^g)`
  rw [hm', eval_eq_sum_range]
  have hterm : ∀ i : ℕ, Q.coeff i * HahnSeries.single g z ^ i =
      Q.coeff i * HahnSeries.single (i * g) (z ^ i) := by
    intro i
    rw [HahnSeries.single_pow, nsmul_eq_mul]
  simp_rw [hterm]
  refine lt_orderTop_of_le_of_coeff_eq_zero ?_ ?_
  · refine le_orderTop_sum fun i _ => ?_
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single (pow_ne_zero i hz0)]
    exact hA i
  · rw [HahnSeries.coeff_sum]
    simp_rw [coeff_mul_single_sub]
    have hev : R.eval z = ∑ i ∈ Finset.range (n + 1), (Q.coeff i).coeff (m - i * g) * z ^ i := by
      rw [hR, eval_finsetSum]
      simp_rw [eval_monomial]
    rw [← hev]
    exact hz

end T5HahnAlgClosed

end Singularity
