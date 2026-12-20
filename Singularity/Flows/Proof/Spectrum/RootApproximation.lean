/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.PBasis.AlmostOrthogonal

/-!
# Roots near an algebraically closed subfield

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. Let `K ⊆ M` with `K` algebraically closed, and let each nonzero `x ∈ M` have an
element of `K` at distance less than `|x|`: the extension `M / K` is immediate. Let `M` map
into `S` keeping the values. Then each root `u ∈ S` with `|u| ≤ 1` of a nonzero polynomial over
`M` lies at distance less than 1 from the image of `K`.

Let `A` be the largest value of a coefficient of the polynomial `P`, taken at the index `k₀`.
Move each coefficient of `P` to a point of `K` at distance less than `A`. The new polynomial
`Q` over `K` has `|Q(u)| < A`, as `P(u) = 0` and `|u| ≤ 1`, and its coefficient at `k₀` still
has the value `A`. Since `K` is algebraically closed, `Q` is a constant `a` times the product
of the factors `X - r` over its roots `r`. If `u` keeps distance at least 1 from every point of
`K`, then `|u - r| ≥ max 1 |r|` for each root. The bound on the coefficients of a product of
linear factors (`Singularity.valuation_coeff_prod_X_sub_C_mul_pow_le`) then gives
`A ≤ |a| ∏ max 1 |r| ≤ |a| ∏ |u - r| = |Q(u)|`, against `|Q(u)| < A`.

## Main results

* `Singularity.Spectrum.exists_sub_lt_one_of_eval₂_eq_zero`: a root of value at most 1 lies
  at distance less than 1 from `K`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.Spectrum

variable {K M S : Type*} [Field K] [Field M] [Field S] [Algebra K M] [IsAlgClosed K]
  {w : Valuation M ℝ≥0} {v : Valuation S ℝ≥0}

/-- **A root near `K`.** Let `M` be an immediate extension of the algebraically closed field
`K`, and let `f : M →+* S` keep the values. Then a root `u ∈ S` with `|u| ≤ 1` of a nonzero
polynomial over `M` has an element `r ∈ K` with `|u - f r| < 1`. -/
theorem exists_sub_lt_one_of_eval₂_eq_zero
    (him : ∀ x : M, x ≠ 0 → ∃ c : K, w (x - algebraMap K M c) < w x) (f : M →+* S)
    (hf : ∀ x, v (f x) = w x) {u : S} (hu : v u ≤ 1) {P : M[X]} (hP : P ≠ 0)
    (hPu : P.eval₂ f u = 0) : ∃ r : K, v (u - f (algebraMap K M r)) < 1 := by
  have happrox : ∀ x : M, ∃ c : K, ∀ B : ℝ≥0, w x ≤ B → 0 < B →
      w (x - algebraMap K M c) < B := by
    intro x
    by_cases hx : x = 0
    · refine ⟨0, fun B _ hB => ?_⟩
      rwa [hx, map_zero, sub_zero, map_zero]
    · obtain ⟨c, hc⟩ := him x hx
      exact ⟨c, fun B hB _ => hc.trans_le hB⟩
  choose c hc using fun k => happrox (P.coeff k)
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (P.natDegree + 1))
    (fun k => w (P.coeff k)) Finset.nonempty_range_add_one
  have hlead : P.coeff P.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hP
  have hA : 0 < w (P.coeff k₀) :=
    (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hlead)).trans_le
      (hmax _ (Finset.self_mem_range_succ _))
  have hck₀ : w (algebraMap K M (c k₀)) = w (P.coeff k₀) := by
    have hlt := hc k₀ _ le_rfl hA
    rw [Valuation.map_sub_swap] at hlt
    exact Valuation.map_eq_of_sub_lt w hlt
  obtain ⟨g, hg⟩ : ∃ g : K →+* S, ∀ r, g r = f (algebraMap K M r) := ⟨f.comp _, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : K[X], q = ∑ k ∈ Finset.range (P.natDegree + 1), C (c k) * X ^ k :=
    ⟨_, rfl⟩
  have hqk₀ : q.coeff k₀ = c k₀ := by
    rw [hq, finsetSum_coeff, Finset.sum_eq_single k₀]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hk
      rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hk)]
    · intro h
      exact absurd hk₀ h
  have hsum : q.eval₂ g u = ∑ k ∈ Finset.range (P.natDegree + 1),
      f (algebraMap K M (c k)) * u ^ k := by
    rw [hq, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, hg]
  have hdiff : q.eval₂ g u - P.eval₂ f u = ∑ k ∈ Finset.range (P.natDegree + 1),
      f (algebraMap K M (c k) - P.coeff k) * u ^ k := by
    rw [hsum, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    simp only [map_sub, sub_mul]
  rw [hPu, sub_zero] at hdiff
  have hlt : v (q.eval₂ g u) < w (P.coeff k₀) := by
    rw [hdiff]
    refine Valuation.map_sum_lt v hA.ne' fun k hk => ?_
    rw [map_mul, map_pow, hf, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hu)).trans_lt
      (hc k _ (hmax k hk) hA)
  by_contra hne
  push Not at hne
  have hsplit := (IsAlgClosed.splits q).eq_prod_roots
  have hval : v (q.eval₂ g u) = w (algebraMap K M q.leadingCoeff) *
      (q.roots.map fun r => v (u - g r)).prod := by
    conv_lhs => rw [hsplit]
    rw [eval₂_mul, eval₂_C, map_mul, hg, hf, eval₂_multiset_prod, map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    simp [Function.comp_def]
  have hcoeff : q.coeff k₀ =
      q.leadingCoeff * ((q.roots.map fun r => X - C r).prod).coeff k₀ := by
    conv_lhs => rw [hsplit]
    rw [coeff_C_mul]
  have hbound := valuation_coeff_prod_X_sub_C_mul_pow_le (w.comap (algebraMap K M)) 1
    (fun r => max 1 (w (algebraMap K M r))) q.roots
    (fun r _ => ⟨by rw [map_one]; exact le_max_left _ _,
      by rw [Valuation.comap_apply]; exact le_max_right _ _⟩) k₀
  rw [map_one, one_pow, mul_one, Valuation.comap_apply] at hbound
  have hroot : ∀ r : K, max 1 (w (algebraMap K M r)) ≤ v (u - g r) := by
    intro r
    have hr := hne r
    rw [← hg] at hr
    have hsub := v.map_sub u (u - g r)
    rw [sub_sub_cancel] at hsub
    rw [← hf, ← hg]
    exact max_le hr (hsub.trans (max_le (hu.trans hr) le_rfl))
  have hprod : (q.roots.map fun r => max 1 (w (algebraMap K M r))).prod ≤
      (q.roots.map fun r => v (u - g r)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun r _ => hroot r
  have hge : w (P.coeff k₀) ≤ v (q.eval₂ g u) := by
    rw [← hck₀, ← hqk₀, hcoeff, map_mul, map_mul, hval]
    exact mul_le_mul_of_nonneg_left (hbound.trans hprod) zero_le
  exact absurd hlt (not_lt.2 hge)

end Singularity.Spectrum
