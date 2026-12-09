/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.InsideDefectCount

/-!
# The worked example of the `q`-adic count

The worked example of Section 16.3 of Volume 10 of the handbook and Figure 16.3.1. Let `u = t` in `Ω = κ((t^ℝ))`, `l = E_0 = k(u, w)` as in Example 16.1.2, `q = p`, `a = u^{p-1}` and `ψ = Y^p - u^p Y - u^{p-1}`, the polynomial of the state `D^∞` of Example 16.6.5 (`defectExamplePoly`). Then `ψ = (Y^p - a) - u^p Y`, so the `p`-adic expansion of `ψ` at `a` has `P_0 = -u^p Y`, `P_1 = 1` and `P_k = 0` for `k ≥ 2`. For `b_0^p = a` the weights `|P_k(b_0)| r^{pk}` of the MacLane degree are `|u|^p |b_0|`, `r^p` and then `0`, so `m(ψ, a, r) = 1` when `|u|^p |b_0| ≤ r^p` and `m(ψ, a, r) = 0` otherwise: this is the table of Figure 16.3.1, in multiplicative form. The only root of a non-zero `P_k` is `0`, at distance `|b_0|` from `b_0`, so for `0 < r < |b_0|` Theorem 16.3.2 counts `p` roots of `ψ` in `D(b_0, r)` in the first case and none in the second.

The remark after the figure: for `p ≠ 2` the expansion of `ψ^2` at `a` has `P_0 = u^{2p} Y^2`, `P_1 = -2u^p Y` and `P_2 = 1`, the MacLane degree is `2` in the same range and `0` outside it, and the count is `2p` or `0`.

## Main results

* `qAdicCoeff_defectExamplePoly`, `macLaneWeight_defectExamplePoly`, `macLaneDegree_defectExamplePoly` and `card_roots_filter_absVal_sub_le_defectExamplePoly`: the expansion, the weights, the MacLane degree and the count for `ψ`.
* `qAdicCoeff_sq_defectExamplePoly`, `macLaneWeight_sq_defectExamplePoly`, `macLaneDegree_sq_defectExamplePoly` and `card_roots_filter_absVal_sub_le_sq_defectExamplePoly`: the same for `ψ^2`, for `p ≠ 2`.
* `macLaneDegree_eq_of_forall`: the MacLane degree is any index `m` whose weight is at least every weight and larger than every later one.

## Choices

The book states the range in additive terms, `ν(r) ≤ 1 + 1/p - 1/p^2`; here it is `|u|^p |b_0| ≤ r^p`, and `|b_0|^p = |u|^{p-1}` gives back the book's form. The direct computation of the roots of `ψ` that the book compares with is Example 16.6.5, steps 2 to 4, in `OneVariable/InsideDefectState.lean` and `OneVariable/InsideDefectCount.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts KuhlmannBase

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The MacLane degree `m(ψ, a, r)` is any index `m` whose weight is at least every weight and larger than every later weight. -/
theorem macLaneDegree_eq_of_forall {F : IntermediateField k (HahnSeries ℝ κ)} {a : F} {q : ℕ}
    (hq : 0 < q) {b₀ : HahnSeries ℝ κ} {r : ℝ≥0} {ψ : Polynomial F} {m : ℕ}
    (hle : ∀ n, macLaneWeight a q b₀ r ψ n ≤ macLaneWeight a q b₀ r ψ m)
    (hlt : ∀ n, m < n → macLaneWeight a q b₀ r ψ n < macLaneWeight a q b₀ r ψ m) :
    macLaneDegree a q b₀ r ψ = m := by
  obtain ⟨hle', hlt'⟩ := macLaneWeight_le_macLaneDegree a q b₀ hq r ψ
  have hpos : 0 < macLaneWeight a q b₀ r ψ m := zero_le.trans_lt (hlt (m + 1) m.lt_succ_self)
  have heq := le_antisymm (hle' m) (hle _)
  rcases lt_trichotomy (macLaneDegree a q b₀ r ψ) m with h | h | h
  · exact absurd (hlt' (heq ▸ hpos) m h) (not_lt.2 (hle _))
  · exact h
  · exact absurd heq (hlt _ h).ne'

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP κ p]

omit [CharP κ p] in
/-- `u^p ≠ 0` for the coefficient `u^p` of `ψ`, as an element of `E_0`. -/
theorem algebraMap_single_pow_ne_zero :
    algebraMap (kuhlmannBase k κ p) (HahnSeries ℝ κ)
      ⟨single 1 1 ^ p, pow_mem single_one_mem_kuhlmannBase _⟩ ≠ 0 :=
  pow_ne_zero _ (single_ne_zero one_ne_zero)

omit [CharP κ p] in
/-- `|u^p| = |u|^p` for the coefficient `u^p` of `ψ`, as an element of `E_0`. -/
theorem absVal_algebraMap_single_pow :
    absVal (algebraMap (kuhlmannBase k κ p) (HahnSeries ℝ κ)
      ⟨single 1 1 ^ p, pow_mem single_one_mem_kuhlmannBase _⟩) =
      absVal (single (1 : ℝ) (1 : κ)) ^ p :=
  map_pow absVal (single (1 : ℝ) (1 : κ)) p

omit [CharP κ p] in
/-- The worked example of Section 16.3 of Volume 10: the `p`-adic expansion of `ψ = Y^p - u^p Y - u^{p-1}` at `a = u^{p-1}` is `ψ = -u^p Y + 1 · (Y^p - a)`, so `P_0 = -u^p Y`, `P_1 = 1` and `P_k = 0` for `k ≥ 2`. -/
theorem qAdicCoeff_defectExamplePoly (n : ℕ) :
    qAdicCoeff (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ :
      kuhlmannBase k κ p) p n (defectExamplePoly k κ p) =
      if n = 0 then -(Polynomial.C (⟨single 1 1 ^ p, pow_mem single_one_mem_kuhlmannBase _⟩ :
        kuhlmannBase k κ p) * X) else if n = 1 then 1 else 0 := by
  refine qAdicCoeff_eq_of_eq_sum hp.out.pos (n := 2) (Q := fun n => if n = 0 then
    -(Polynomial.C (⟨single 1 1 ^ p, pow_mem single_one_mem_kuhlmannBase _⟩ :
      kuhlmannBase k κ p) * X) else if n = 1 then 1 else 0) (fun n => ?_) (fun n hn => ?_) ?_ n
  · split_ifs
    · rw [degree_neg]
      exact degree_C_mul_X_le _ |>.trans_lt (by exact_mod_cast hp.out.one_lt)
    · rw [degree_one]
      exact_mod_cast hp.out.pos
    · rw [degree_zero]
      exact WithBot.bot_lt_coe _
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, reduceIte, one_ne_zero,
      zero_add, pow_zero, mul_one, pow_one, one_mul]
    rw [defectExamplePoly]
    ring

omit [CharP κ p] in
/-- Figure 16.3.1 of Volume 10: the weights `|P_k(b_0)| r^{pk}` of the MacLane degree of `ψ` at `a = u^{p-1}` are `|u|^p |b_0|` for `k = 0`, `r^p` for `k = 1` and `0` for `k ≥ 2`. -/
theorem macLaneWeight_defectExamplePoly (b₀ : HahnSeries ℝ κ) (r : ℝ≥0) (n : ℕ) :
    macLaneWeight (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ :
      kuhlmannBase k κ p) p b₀ r (defectExamplePoly k κ p) n =
      if n = 0 then absVal (single (1 : ℝ) (1 : κ)) ^ p * absVal b₀
      else if n = 1 then r ^ p else 0 := by
  rw [macLaneWeight, qAdicCoeff_defectExamplePoly]
  split_ifs with h0 h1
  · subst h0
    rw [map_neg, map_mul, aeval_C, aeval_X, Valuation.map_neg, map_mul, mul_zero, pow_zero,
      mul_one, absVal_algebraMap_single_pow]
  · subst h1
    rw [map_one, map_one, one_mul, mul_one]
  · rw [map_zero, map_zero, zero_mul]

omit [CharP κ p] in
/-- **Figure 16.3.1 of Volume 10, the MacLane degree.** For `r > 0`, `m(ψ, u^{p-1}, r) = 1` when `|u|^p |b_0| ≤ r^p`, that is `ν(r) ≤ 1 + 1/p - 1/p^2` when `b_0^p = u^{p-1}`, and `m(ψ, u^{p-1}, r) = 0` otherwise. -/
theorem macLaneDegree_defectExamplePoly (b₀ : HahnSeries ℝ κ) {r : ℝ≥0} (hr : 0 < r) :
    macLaneDegree (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ :
      kuhlmannBase k κ p) p b₀ r (defectExamplePoly k κ p) =
      if absVal (single (1 : ℝ) (1 : κ)) ^ p * absVal b₀ ≤ r ^ p then 1 else 0 := by
  have hrp : 0 < r ^ p := pow_pos hr p
  split_ifs with h
  · refine macLaneDegree_eq_of_forall hp.out.pos (fun n => ?_) (fun n hn => ?_) <;>
      simp only [macLaneWeight_defectExamplePoly, one_ne_zero, reduceIte]
    · split_ifs
      · exact h
      · exact le_rfl
      · exact zero_le
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hrp
  · rw [not_le] at h
    refine macLaneDegree_eq_of_forall hp.out.pos (fun n => ?_) (fun n hn => ?_) <;>
      simp only [macLaneWeight_defectExamplePoly, reduceIte]
    · split_ifs
      · exact le_rfl
      · exact h.le
      · exact zero_le
    · rw [ite_eq_right (by omega)]
      split_ifs
      · exact h
      · exact hrp.trans h

omit [CharP κ p] in
/-- **The worked example of Section 16.3 of Volume 10, the count.** Let `b_0^p = u^{p-1}` and `0 < r < |b_0|`. The only root of a non-zero `P_k` is `0`, at distance `|b_0| > r` from `b_0`, so Theorem 16.3.2 applies: `ψ` has `p` roots in `D(b_0, r)` when `|u|^p |b_0| ≤ r^p` and none otherwise. -/
theorem card_roots_filter_absVal_sub_le_defectExamplePoly [IsAlgClosed (HahnSeries ℝ κ)]
    {b₀ : HahnSeries ℝ κ} (hb : b₀ ^ p = single 1 1 ^ (p - 1)) {r : ℝ≥0} (hr : 0 < r)
    (hrb : r < absVal b₀) :
    Multiset.card (((defectExamplePoly k κ p).map
      (algebraMap (kuhlmannBase k κ p) (HahnSeries ℝ κ))).roots.filter
        fun z => absVal (z - b₀) ≤ r) =
      if absVal (single (1 : ℝ) (1 : κ)) ^ p * absVal b₀ ≤ r ^ p then p else 0 := by
  have h := card_roots_filter_absVal_sub_le (j := 1)
    (a := (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ : kuhlmannBase k κ p))
    (by rw [pow_one]; exact hb) defectExamplePoly_ne_zero hr (fun n τ hτ => ?_)
  · rw [h, pow_one, macLaneDegree_defectExamplePoly b₀ hr, mul_ite, mul_one, mul_zero]
  · rw [pow_one] at hτ
    obtain ⟨hne, hroot⟩ := mem_roots'.1 hτ
    rw [qAdicCoeff_defectExamplePoly] at hne hroot
    split_ifs at hne hroot with h0 h1
    · rw [IsRoot.def, eval_map_algebraMap, map_neg, map_mul, aeval_C, aeval_X, neg_eq_zero,
        mul_eq_zero] at hroot
      rcases hroot with h | h
      · exact absurd h algebraMap_single_pow_ne_zero
      · rwa [h, zero_sub, Valuation.map_neg]
    · rw [Polynomial.map_one] at hroot
      exact absurd hroot (by simp)
    · exact absurd (Polynomial.map_zero _) hne

omit [CharP κ p] in
/-- The remark after Figure 16.3.1 of Volume 10: for `p ≠ 2`, the `p`-adic expansion of `ψ^2` at `a = u^{p-1}` is `ψ^2 = u^{2p} Y^2 - 2u^p Y (Y^p - a) + (Y^p - a)^2`, so `P_0 = u^{2p} Y^2`, `P_1 = -2u^p Y`, `P_2 = 1` and `P_k = 0` for `k ≥ 3`. -/
theorem qAdicCoeff_sq_defectExamplePoly (hp2 : p ≠ 2) (n : ℕ) :
    qAdicCoeff (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ :
      kuhlmannBase k κ p) p n (defectExamplePoly k κ p ^ 2) =
      if n = 0 then (Polynomial.C (⟨single 1 1 ^ p, pow_mem single_one_mem_kuhlmannBase _⟩ :
        kuhlmannBase k κ p) * X) ^ 2
      else if n = 1 then -(2 * (Polynomial.C (⟨single 1 1 ^ p,
        pow_mem single_one_mem_kuhlmannBase _⟩ : kuhlmannBase k κ p) * X))
      else if n = 2 then 1 else 0 := by
  have h2 : (2 : WithBot ℕ) < p := by
    exact_mod_cast lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
  refine qAdicCoeff_eq_of_eq_sum hp.out.pos (n := 3) (Q := fun n => if n = 0 then
    (Polynomial.C (⟨single 1 1 ^ p, pow_mem single_one_mem_kuhlmannBase _⟩ :
      kuhlmannBase k κ p) * X) ^ 2 else if n = 1 then -(2 * (Polynomial.C (⟨single 1 1 ^ p,
        pow_mem single_one_mem_kuhlmannBase _⟩ : kuhlmannBase k κ p) * X))
      else if n = 2 then 1 else 0) (fun n => ?_) (fun n hn => ?_) ?_ n
  · split_ifs
    · exact lt_of_le_of_lt (b := 2) (by compute_degree) h2
    · exact lt_of_le_of_lt (b := 1) (by compute_degree) (by exact_mod_cast hp.out.one_lt)
    · rw [degree_one]
      exact_mod_cast hp.out.pos
    · rw [degree_zero]
      exact WithBot.bot_lt_coe _
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, reduceIte, one_ne_zero,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, zero_add, pow_zero, mul_one, pow_one, one_mul]
    rw [defectExamplePoly]
    ring

/-- `|2| = 1` in `Ω` for `p ≠ 2`. -/
theorem absVal_two_of_ne_two (hp2 : p ≠ 2) : absVal (2 : HahnSeries ℝ κ) = 1 := by
  have h2 : (2 : κ) ≠ 0 := fun h => hp2 <| by
    have := (CharP.cast_eq_zero_iff κ p 2).1 (by exact_mod_cast h)
    exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this
  rw [← map_ofNat (HahnSeries.C (Γ := ℝ) (R := κ)) 2]
  exact absVal_C h2

/-- The remark after Figure 16.3.1 of Volume 10: for `p ≠ 2` and `A = |u|^p |b_0|`, the weights of the MacLane degree of `ψ^2` at `a = u^{p-1}` are `A^2`, `A r^p`, `(r^p)^2` and then `0`. -/
theorem macLaneWeight_sq_defectExamplePoly (hp2 : p ≠ 2) (b₀ : HahnSeries ℝ κ) (r : ℝ≥0)
    (n : ℕ) :
    macLaneWeight (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ :
      kuhlmannBase k κ p) p b₀ r (defectExamplePoly k κ p ^ 2) n =
      if n = 0 then (absVal (single (1 : ℝ) (1 : κ)) ^ p * absVal b₀) ^ 2
      else if n = 1 then absVal (single (1 : ℝ) (1 : κ)) ^ p * absVal b₀ * r ^ p
      else if n = 2 then (r ^ p) ^ 2 else 0 := by
  rw [macLaneWeight, qAdicCoeff_sq_defectExamplePoly hp2]
  split_ifs with h0 h1 h2
  · subst h0
    rw [map_pow, map_mul, aeval_C, aeval_X, map_pow, map_mul, mul_zero, pow_zero, mul_one,
      absVal_algebraMap_single_pow]
  · subst h1
    rw [map_neg, map_mul, map_mul, aeval_C, aeval_X, Valuation.map_neg, map_ofNat, map_mul,
      map_mul, absVal_two_of_ne_two hp2, one_mul, mul_one, absVal_algebraMap_single_pow]
  · subst h2
    rw [map_one, map_one, one_mul, pow_mul]
  · rw [map_zero, map_zero, zero_mul]

/-- **The remark after Figure 16.3.1 of Volume 10, the MacLane degree of `ψ^2`.** For `p ≠ 2` and `r > 0`, `m(ψ^2, u^{p-1}, r) = 2` when `|u|^p |b_0| ≤ r^p`, the range where `m(ψ, u^{p-1}, r) = 1`, and `0` otherwise. -/
theorem macLaneDegree_sq_defectExamplePoly (hp2 : p ≠ 2) (b₀ : HahnSeries ℝ κ) {r : ℝ≥0}
    (hr : 0 < r) :
    macLaneDegree (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ :
      kuhlmannBase k κ p) p b₀ r (defectExamplePoly k κ p ^ 2) =
      if absVal (single (1 : ℝ) (1 : κ)) ^ p * absVal b₀ ≤ r ^ p then 2 else 0 := by
  have hrp : 0 < r ^ p := pow_pos hr p
  set A := absVal (single (1 : ℝ) (1 : κ)) ^ p * absVal b₀
  split_ifs with h
  · refine macLaneDegree_eq_of_forall hp.out.pos (fun n => ?_) (fun n hn => ?_) <;>
      simp only [macLaneWeight_sq_defectExamplePoly hp2, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, reduceIte]
    · split_ifs
      · exact pow_le_pow_left₀ zero_le h 2
      · rw [sq]
        exact mul_le_mul_of_nonneg_right h zero_le
      · exact le_rfl
      · exact zero_le
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact pow_pos hrp 2
  · rw [not_le] at h
    have hA : 0 < A := hrp.trans h
    refine macLaneDegree_eq_of_forall hp.out.pos (fun n => ?_) (fun n hn => ?_) <;>
      simp only [macLaneWeight_sq_defectExamplePoly hp2, reduceIte]
    · split_ifs
      · exact le_rfl
      · rw [sq]
        exact mul_le_mul_of_nonneg_left h.le zero_le
      · exact pow_le_pow_left₀ zero_le h.le 2
      · exact zero_le
    · rw [ite_eq_right (by omega)]
      split_ifs
      · rw [sq]
        exact mul_lt_mul_of_pos_left h hA
      · exact pow_lt_pow_left₀ h zero_le two_ne_zero
      · exact pow_pos hA 2

/-- **The remark after Figure 16.3.1 of Volume 10, the count for `ψ^2`.** For `p ≠ 2`, `b_0^p = u^{p-1}` and `0 < r < |b_0|`, `ψ^2` has `2p` roots in `D(b_0, r)` when `|u|^p |b_0| ≤ r^p` and none otherwise: the count does not see that every root is counted twice. -/
theorem card_roots_filter_absVal_sub_le_sq_defectExamplePoly [IsAlgClosed (HahnSeries ℝ κ)]
    (hp2 : p ≠ 2) {b₀ : HahnSeries ℝ κ} (hb : b₀ ^ p = single 1 1 ^ (p - 1)) {r : ℝ≥0}
    (hr : 0 < r) (hrb : r < absVal b₀) :
    Multiset.card (((defectExamplePoly k κ p ^ 2).map
      (algebraMap (kuhlmannBase k κ p) (HahnSeries ℝ κ))).roots.filter
        fun z => absVal (z - b₀) ≤ r) =
      if absVal (single (1 : ℝ) (1 : κ)) ^ p * absVal b₀ ≤ r ^ p then 2 * p else 0 := by
  have h2 : (2 : HahnSeries ℝ κ) ≠ 0 := fun h => by
    simpa [h] using absVal_two_of_ne_two (κ := κ) hp2
  have h := card_roots_filter_absVal_sub_le (j := 1)
    (a := (⟨single 1 1 ^ (p - 1), pow_mem single_one_mem_kuhlmannBase _⟩ : kuhlmannBase k κ p))
    (by rw [pow_one]; exact hb) (pow_ne_zero 2 defectExamplePoly_ne_zero) hr (fun n τ hτ => ?_)
  · rw [h, pow_one, macLaneDegree_sq_defectExamplePoly hp2 b₀ hr, mul_ite, mul_zero, mul_comm p 2]
  · rw [pow_one] at hτ
    obtain ⟨hne, hroot⟩ := mem_roots'.1 hτ
    rw [qAdicCoeff_sq_defectExamplePoly hp2] at hne hroot
    have hτ0 : τ = 0 → r < absVal (τ - b₀) := fun h => by
      rwa [h, zero_sub, Valuation.map_neg]
    split_ifs at hne hroot with h0 h1 h2'
    · rw [IsRoot.def, eval_map_algebraMap, map_pow, map_mul, aeval_C, aeval_X,
        pow_eq_zero_iff two_ne_zero, mul_eq_zero] at hroot
      rcases hroot with h | h
      · exact absurd h algebraMap_single_pow_ne_zero
      · exact hτ0 h
    · rw [IsRoot.def, eval_map_algebraMap, map_neg, map_mul, map_mul, aeval_C, aeval_X,
        neg_eq_zero, map_ofNat, mul_eq_zero, mul_eq_zero] at hroot
      rcases hroot with h | h | h
      · exact absurd h h2
      · exact absurd h algebraMap_single_pow_ne_zero
      · exact hτ0 h
    · rw [Polynomial.map_one] at hroot
      exact absurd hroot (by simp)
    · exact absurd (Polynomial.map_zero _) hne

end Singularity.Monomialization
