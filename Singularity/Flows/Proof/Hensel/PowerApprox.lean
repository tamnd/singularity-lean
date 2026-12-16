/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Hensel.Closure
import Singularity.Monomialization.Valuation.KaplanskyDominant
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Power approximation

Let `Ω` be an algebraically closed field with a valuation `w` in `ℝ≥0` that is trivial on a field
`k` of characteristic `p`, let `E` be an intermediate field of `Ω / k` and let `T, τ ∈ Ω` with `τ`
integral over `E`. Suppose that each conjugate `τ'` of `τ` over `E` is closer to `T` than `E` is:
`w (T - τ') < distTo w T E`. Then some power `T^(p^j)` with `j ≥ 1` and `p^j ≤ [E(τ) : E]` is
closer to `E` than `distTo w T E ^ p^j`.

Write `n = p^j m` with `p ∤ m` for the degree of the minimal polynomial `f` of `τ`, and `N = p^j`.
Choose `c ∈ E` close to `T` and put `T' = T - c`. The coefficient of `X^(n - N)` in `f (X + c)`
lies in `E`, and it is `binom(n, N) (-T')^N` up to terms of value below `distTo w T E ^ N`, by
the formula of Vieta for the differences `T - τ'`. In characteristic `p`, `binom(n, N) = m` is a
unit of value `1` and `T'^N = T^N - c^N`.

## Main results

* `Singularity.Hensel.valuation_esymm_le`: the elementary symmetric functions of elements of
  value at most `r` have value at most a power of `r`.
* `Singularity.Hensel.valuation_coeff_prod_sub_le`: the coefficient estimate near a point.
* `Singularity.Hensel.exists_pow_sub_lt_of_roots_lt_distTo`: the power approximation.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial
open scoped NNReal

namespace Singularity.Hensel

section Estimates

variable {Ω : Type*} [Field Ω] {w : Valuation Ω ℝ≥0}

/-- A sum of elements of value at most `r` has value at most `r`. -/
theorem valuation_multiset_sum_le {t : Multiset Ω} {r : ℝ≥0} (h : ∀ x ∈ t, w x ≤ r) :
    w t.sum ≤ r := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact w.map_add_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

variable (w) in
/-- The image of a natural number has value at most `1`. -/
theorem valuation_natCast_le_one (n : ℕ) : w n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact w.map_add_le ih w.map_one.le

/-- If each element of `s` has value at most `r`, then `w (e_i(s)) ≤ r ^ i`. -/
theorem valuation_esymm_le {s : Multiset Ω} {r : ℝ≥0} (hs : ∀ x ∈ s, w x ≤ r) (i : ℕ) :
    w (s.esymm i) ≤ r ^ i := by
  rw [Multiset.esymm]
  refine valuation_multiset_sum_le fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
  rw [Multiset.mem_powersetCard] at ht
  rw [map_multiset_prod, ← ht.2, ← Multiset.card_map w]
  refine Multiset.prod_le_pow_card _ _ fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
  exact hs z (Multiset.mem_of_le ht.1 hz)

/-- **The coefficient estimate.** Let `s` have `n ≥ N ≥ 1` elements, each within `r` of `T`,
with `w T ≤ R` and `r ≤ R`. Then the coefficient of `X^(n - N)` in `∏ (X - σ)` is
`binom(n, N) (-T)^N` up to an error of value at most `r R^(N - 1)`. -/
theorem valuation_coeff_prod_sub_le {s : Multiset Ω} {T : Ω} {N : ℕ} {r R : ℝ≥0} (hN : 0 < N)
    (hNs : N ≤ s.card) (hs : ∀ σ ∈ s, w (T - σ) ≤ r) (hT : w T ≤ R) (hrR : r ≤ R) :
    w ((s.map (X - C ·)).prod.coeff (s.card - N) - (s.card.choose N : Ω) * (-T) ^ N) ≤
      r * R ^ (N - 1) := by
  have hδ : ∀ x ∈ s.map (T - ·), w x ≤ r := fun x hx => by
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hx; exact hs σ hσ
  -- `∏ (X - σ)` is `∏ (Y + (T - σ))` in the variable `Y = X - T`.
  have hprod : (s.map (X - C ·)).prod = (((s.map (T - ·)).map (X + C ·)).prod).comp (X - C T) := by
    rw [multiset_prod_comp, Multiset.map_map, Multiset.map_map]
    refine congr_arg _ (Multiset.map_congr rfl fun σ _ => ?_)
    simp only [Function.comp_apply]; rw [add_comp, X_comp, C_comp, C_sub]; ring
  -- Vieta for the differences `T - σ`; the term `i = 0` is `binom(n, N) (-T)^N`.
  have hsplit : (s.map (X - C ·)).prod.coeff (s.card - N) - (s.card.choose N : Ω) * (-T) ^ N =
      ∑ i ∈ Finset.range s.card, (s.map (T - ·)).esymm (i + 1) *
        ((-T) ^ (s.card - (i + 1) - (s.card - N)) *
          ((s.card - (i + 1)).choose (s.card - N) : Ω)) := by
    rw [sub_eq_iff_eq_add, hprod, Multiset.prod_X_add_C_eq_sum_esymm, sum_comp, finsetSum_coeff,
      Multiset.card_map, Finset.sum_range_succ']
    simp only [mul_comp, C_comp, X_pow_comp, coeff_C_mul, sub_eq_add_neg (X : Polynomial Ω),
      ← C_neg, coeff_X_add_C_pow, Multiset.esymm_zero, one_mul, Nat.sub_zero,
      Nat.sub_sub_self hNs, Nat.choose_symm hNs]
    ring
  rw [hsplit]
  refine w.map_sum_le fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rcases lt_or_ge N (i + 1) with hNi | hNi
  · rw [Nat.choose_eq_zero_of_lt (show s.card - (i + 1) < s.card - N by omega), Nat.cast_zero,
      mul_zero, mul_zero, map_zero]
    positivity
  rw [map_mul, map_mul, map_pow, Valuation.map_neg,
    show s.card - (i + 1) - (s.card - N) = N - (i + 1) by omega]
  calc _ ≤ r ^ (i + 1) * (R ^ (N - (i + 1)) * 1) := by
        gcongr
        exacts [valuation_esymm_le hδ _, valuation_natCast_le_one w _]
    _ = r * (r ^ i * R ^ (N - (i + 1))) := by ring
    _ ≤ r * (R ^ i * R ^ (N - (i + 1))) := by gcongr
    _ = r * R ^ (N - 1) := by rw [← pow_add]; congr 2; omega

end Estimates

section PowerApprox

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}

/-- **Power approximation.** Let `w` be trivial on `k` of characteristic `p`, and let each
conjugate of `τ` over `E` be closer to `T` than `E` is. Then for some `j ≥ 1` with `p^j` at most
the degree of `τ`, the power `T^(p^j)` is within `distTo w T E ^ p^j` of an element of `E`. -/
theorem exists_pow_sub_lt_of_roots_lt_distTo (p : ℕ) [Fact p.Prime] [CharP k p]
    (hw : IsTrivialOn k w) {E : IntermediateField k Ω} {T τ : Ω} (hτ : IsIntegral E τ)
    (h : ∀ τ', aeval τ' (minpoly E τ) = 0 → w (T - τ') < distTo w T E) :
    ∃ j, 0 < j ∧ p ^ j ≤ (minpoly E τ).natDegree ∧
      ∃ a ∈ E, w (T ^ p ^ j - a) < distTo w T E ^ p ^ j := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hn0 := minpoly.natDegree_pos hτ
  set f := minpoly E τ
  set n := f.natDegree
  set ρ := distTo w T E
  set s := (f.map (algebraMap E Ω)).roots
  have hf : f.map (algebraMap E Ω) = (s.map (X - C ·)).prod :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic ((minpoly.monic hτ).map _)
  have hcard : s.card = n :=
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective f (algebraMap E Ω).injective
  have hroot : ∀ x ∈ s, w (T - x) < ρ := fun x hx =>
    h x (by rw [aeval_def]; exact (mem_roots_map (minpoly.ne_zero hτ)).1 hx)
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ s := Multiset.card_pos_iff_exists_mem.1 (by rwa [hcard])
  have hρ0 : 0 < ρ := pos_of_gt (hroot x₀ hx₀)
  -- `ρ'`: the largest distance from `T` to a conjugate of `τ`.
  obtain ⟨y, hy, hymax⟩ :=
    s.toFinset.exists_max_image (fun x => w (T - x)) ⟨x₀, Multiset.mem_toFinset.2 hx₀⟩
  have hρ' : w (T - y) < ρ := hroot y (Multiset.mem_toFinset.1 hy)
  -- `n = p^j m` with `p ∤ m`, and `binom(n, p^j) = m` has value `1`.
  obtain ⟨j, m, hnm, hm⟩ : ∃ j m, n = p ^ j * m ∧ ¬p ∣ m :=
    ⟨_, _, (Nat.ordProj_mul_ordCompl_eq_self n p).symm, Nat.not_dvd_ordCompl hp hn0.ne'⟩
  have hN : 0 < p ^ j := pow_pos hp.pos j
  have hNn : p ^ j ≤ n := Nat.le_of_dvd hn0 ⟨m, hnm⟩
  set u : Ω := (n.choose (p ^ j) : Ω) * (-1) ^ p ^ j with hu_def
  have hu : w u = 1 := by
    rw [hu_def, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, mul_one,
      ← map_natCast (algebraMap k Ω)]
    refine hw _ ?_
    rw [hnm]; exact Monomialization.natCast_choose_pow_mul_ne_zero k p hm
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  -- A radius `R > ρ` with `ρ' R^(p^j - 1) < ρ^(p^j)`, and `c ∈ E` with `w (T - c) < R`.
  obtain ⟨R, hR, hρR⟩ : ∃ R, w (T - y) * R ^ (p ^ j - 1) < ρ ^ p ^ j ∧ ρ < R := by
    have h0 : w (T - y) * ρ ^ (p ^ j - 1) < ρ ^ p ^ j := by
      rw [← pow_sub_one_mul hN.ne' ρ, mul_comm]; exact mul_lt_mul_of_pos_left hρ' (pow_pos hρ0 _)
    have hc : Continuous fun R : ℝ≥0 => w (T - y) * R ^ (p ^ j - 1) := by fun_prop
    exact ((((hc.tendsto ρ).eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi ρ) (a := ρ))).exists
  obtain ⟨c, hc, hTc⟩ := exists_lt_of_distTo_lt hρR
  -- The coefficient `b` of `X^(n - p^j)` in `f (X + c)` lies in `E`, close to `u (T - c)^(p^j)`.
  have hg : (f.map (algebraMap E Ω)).comp (X + C c) = ((s.map (· - c)).map (X - C ·)).prod := by
    rw [hf, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
    refine congr_arg _ (Multiset.map_congr rfl fun x _ => ?_)
    simp only [Function.comp_apply, sub_comp, X_comp, C_comp, C_sub]; ring
  have hE : ∀ i, ((f.map (algebraMap E Ω)).comp (X + C c)).coeff i ∈ E := fun i => by
    have hX : (X + C c : Polynomial Ω) = (X + C (⟨c, hc⟩ : E)).map (algebraMap E Ω) := by simp
    rw [hX, ← Polynomial.map_comp, coeff_map]; exact SetLike.coe_mem _
  have hb := valuation_coeff_prod_sub_le (s := s.map (· - c)) (T := T - c) (r := w (T - y)) hN
    (by rwa [Multiset.card_map, hcard]) (fun σ hσ => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hσ
      rw [sub_sub_sub_cancel_right]; exact hymax x (Multiset.mem_toFinset.2 hx))
    hTc.le (hρ'.le.trans hρR.le)
  rw [← hg, Multiset.card_map, hcard] at hb
  set b := ((f.map (algebraMap E Ω)).comp (X + C c)).coeff (n - p ^ j)
  -- `a = b / u + c^(p^j)`, using `(T - c)^(p^j) = T^(p^j) - c^(p^j)`.
  obtain ⟨a, ha, hlt⟩ : ∃ a ∈ E, w (T ^ p ^ j - a) < ρ ^ p ^ j := by
    refine ⟨b / u + c ^ p ^ j, add_mem (E.div_mem (hE _) (mul_mem (E.natCast_mem _)
      (pow_mem (neg_mem (one_mem E)) _))) (pow_mem hc _), ?_⟩
    have hTa : T ^ p ^ j - (b / u + c ^ p ^ j) =
        -(b - (n.choose (p ^ j) : Ω) * (-(T - c)) ^ p ^ j) / u := by
      rw [eq_div_iff hu0, neg_pow, sub_pow_char_pow, sub_mul, add_mul, div_mul_cancel₀ _ hu0,
        hu_def]
      ring
    rw [hTa, map_div₀, Valuation.map_neg, hu, div_one]; exact hb.trans_lt hR
  refine ⟨j, Nat.pos_of_ne_zero fun hj => ?_, hNn, a, ha, hlt⟩
  simp only [hj, pow_zero, pow_one] at hlt
  exact (distTo_le ha).not_gt hlt

end PowerApprox

end Singularity.Hensel
