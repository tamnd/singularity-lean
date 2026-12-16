/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Taylor
import Singularity.Charts.Henselization

/-!
# Hensel roots over a Hensel closed ring

This file proves three facts about the Hensel closed subrings of `Ω = κ((t^ℝ))` (Definition 20.2.5, `Charts.IsHenselClosed`), used for the stable charts of Statement C in corank `0` (Proposition 20.4.7 of Volume 10).

* `Charts.IsHenselClosed.mem_of_add_sum_eq_zero`: if `S` is Hensel closed, `b, q_0, ..., q_{n-1} ∈ S` with `|b| < 1` and `|q_i| ≤ 1`, and `y ∈ Ω` with `|y| < 1` solves `b + y + ∑ q_i y^{i+2} = 0`, then `y ∈ S`.
* `Charts.IsHenselClosed.mem_of_eval_eq_zero`: the form of Newton's lemma. If `P` has coefficients in `S ∩ 𝒪`, `c ∈ S ∩ 𝒪`, `d = P'(c) ≠ 0`, `P(c)/d^2 ∈ S` and `|P(c)| < |d|^2`, then every root `x` of `P` with `|x - c| < |d|` lies in `S`.
* `Charts.exists_finset_of_mem_henselization`: an element `e` of the henselization `F^h` with `|e| ≤ 1` lies in every Hensel closed ring that contains a certain finite set `T ⊆ F ∩ 𝒪`.
* `Charts.hensClosure_inf_integer`: the Hensel closure of `F ∩ 𝒪` is `F^h ∩ 𝒪`.

## The proofs

For the first, write `v = -(1 + ∑ q_i y^{i+1})`, so that `|v| = 1`, `|v + 1| < 1` and `b = y v`. Then `v` is a root of the monic polynomial `W = X^{n+2} + X^{n+1} + ∑ q_i b^{i+1} X^{n-i}` with coefficients in `S`, and `W'(v) = v^n ((n + 2)(v + 1) - 1) + (terms of absolute value < 1)` has absolute value `1`. So `v` is a Hensel root over `S` near `-1`, it lies in `S`, and so do `v⁻¹` and `y = b v⁻¹`.

For the second, Taylor expansion at `c` with `x = c + d y` gives `0 = P(c) + d^2 y + ∑_{i ≥ 2} T_i d^i y^i`, where `T_i` is the value at `c` of the `i`-th Hasse derivative of `P`, and the first applies to `y` with `b = P(c)/d^2` and `q_i = T_{i+2} d^i`.

For the third, scale the minimal polynomial of `e` over `F` so that its largest coefficient is `1`, call it `P`, and let `δ = |P'(e)|`, which is not `0` because `e` is separable over `F`. Choose `c ∈ F` with `|e - c| < δ^2`. Then `|P'(c)| = δ`, `|P(c)| < δ^2`, and the second applies with `T` the coefficients of `P`, `c` and `P(c)/P'(c)^2`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.

-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

/-- A polynomial with coefficients in a subring takes values in the subring at its points. -/
theorem eval_mem_of_coeff_mem {R : Type*} [SetLike R (HahnSeries ℝ κ)] [SubringClass R (HahnSeries ℝ κ)]
    (s : R) {P : (HahnSeries ℝ κ)[X]} (hP : ∀ i, P.coeff i ∈ s) {c : HahnSeries ℝ κ} (hc : c ∈ s) :
    P.eval c ∈ s := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hc i)

/-- The Taylor coefficients `P^{[i]}(c)` of a polynomial with coefficients in a subring, at a point of the subring, lie in the subring. -/
theorem taylor_coeff_mem {R : Type*} [SetLike R (HahnSeries ℝ κ)] [SubringClass R (HahnSeries ℝ κ)]
    (s : R) {P : (HahnSeries ℝ κ)[X]} (hP : ∀ i, P.coeff i ∈ s) {c : HahnSeries ℝ κ} (hc : c ∈ s)
    (i : ℕ) : (taylor c P).coeff i ∈ s := by
  rw [taylor_coeff]
  refine eval_mem_of_coeff_mem s (fun n => ?_) hc
  rw [hasseDeriv_coeff]
  exact mul_mem (natCast_mem s _) (hP _)

/-- The integers have absolute value at most `1`. -/
theorem absVal_natCast_le_one (n : ℕ) : absVal (n : HahnSeries ℝ κ) ≤ 1 :=
  natCast_mem (absVal (κ := κ)).integer n

/-- If `S` is Hensel closed, `b, q_i ∈ S` with `|b| < 1` and `|q_i| ≤ 1`, and `y ∈ Ω` with `|y| < 1` solves `b + y + ∑_{i < n} q_i y^{i+2} = 0`, then `y ∈ S`. -/
theorem IsHenselClosed.mem_of_add_sum_eq_zero {S : Subring (HahnSeries ℝ κ)} (hS : IsHenselClosed S)
    {b : HahnSeries ℝ κ} (hb : b ∈ S) (hb1 : absVal b < 1) {n : ℕ} {q : ℕ → HahnSeries ℝ κ}
    (hq : ∀ i, q i ∈ S) (hq1 : ∀ i, absVal (q i) ≤ 1) {y : HahnSeries ℝ κ} (hy1 : absVal y < 1)
    (hy : b + y + ∑ i ∈ Finset.range n, q i * y ^ (i + 2) = 0) : y ∈ S := by
  obtain ⟨s, hs_def⟩ : ∃ s, s = ∑ i ∈ Finset.range n, q i * y ^ (i + 1) := ⟨_, rfl⟩
  have hs : absVal s < 1 := by
    rw [hs_def]
    refine Valuation.map_sum_lt' _ one_pos fun i _ => ?_
    rw [map_mul, map_pow]
    calc absVal (q i) * absVal y ^ (i + 1) ≤ 1 * absVal y ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (hq1 i) zero_le
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le hy1 (Nat.succ_ne_zero i)
  obtain ⟨v, hv_def⟩ : ∃ v, v = -(1 + s) := ⟨_, rfl⟩
  have hvs : v + 1 + s = 0 := by rw [hv_def]; ring
  have hv1 : absVal (v + 1) < 1 := by
    rw [show v + 1 = -s by linear_combination hvs, Valuation.map_neg]
    exact hs
  have hv : absVal v = 1 := by
    rw [hv_def, Valuation.map_neg, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hv0 : v ≠ 0 := fun h => by rw [h, map_zero] at hv; exact zero_ne_one hv
  have hbv : b = y * v := by
    have hsum : y * s = ∑ i ∈ Finset.range n, q i * y ^ (i + 2) := by
      rw [hs_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    linear_combination hy - y * hvs + hsum
  -- The polynomial `W` and its value at `v`.
  set W : (HahnSeries ℝ κ)[X] :=
    X ^ (n + 2) + X ^ (n + 1) + ∑ i ∈ Finset.range n, C (q i * b ^ (i + 1)) * X ^ (n - i) with hW
  have hWv : W.eval v = 0 := by
    simp only [hW, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    have hterm : ∀ i ∈ Finset.range n,
        q i * b ^ (i + 1) * v ^ (n - i) = v ^ (n + 1) * (q i * y ^ (i + 1)) := fun i hi => by
      have hi' : n - i + (i + 1) = n + 1 := by have := Finset.mem_range.1 hi; omega
      rw [hbv, mul_pow, ← hi', pow_add v (n - i) (i + 1)]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hs_def]
    linear_combination v ^ (n + 1) * hvs
  have hWS : ∀ j, W.coeff j ∈ S := by
    have hmem : W ∈ lifts S.subtype := by
      refine add_mem (add_mem (X_pow_mem_lifts _ _) (X_pow_mem_lifts _ _))
        (sum_mem fun i _ => mul_mem ?_ (X_pow_mem_lifts _ _))
      exact C_mem_lifts S.subtype ⟨q i * b ^ (i + 1), S.mul_mem (hq i) (S.pow_mem hb _)⟩
    intro j
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts W).1 hmem j
    rw [← hx]
    exact x.2
  have hWmonic : W.Monic := by
    rw [hW, add_assoc]
    refine monic_X_pow_add ((degree_add_le _ _).trans_lt (max_lt ?_ ?_))
    · rw [degree_X_pow]
      exact_mod_cast (show n + 1 < n + 2 by omega)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (show n - i < n + 2 by omega))
  have hA : (X ^ (n + 2) + X ^ (n + 1) : (HahnSeries ℝ κ)[X]).derivative.eval v =
      v ^ n * (((n : HahnSeries ℝ κ) + 2) * (v + 1) - 1) := by
    simp only [derivative_add, derivative_X_pow, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
    push_cast
    ring
  have hA1 : absVal (v ^ n * (((n : HahnSeries ℝ κ) + 2) * (v + 1) - 1)) = 1 := by
    have hn2 : absVal ((n : HahnSeries ℝ κ) + 2) ≤ 1 := by
      have := absVal_natCast_le_one (κ := κ) (n + 2)
      push_cast at this
      exact this
    have hlt : absVal (((n : HahnSeries ℝ κ) + 2) * (v + 1)) < absVal (1 : HahnSeries ℝ κ) := by
      rw [map_mul, map_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hn2) hv1
    rw [map_mul, map_pow, hv, one_pow, one_mul, Valuation.map_sub_eq_of_lt_right _ hlt, map_one]
  have hB : absVal ((∑ i ∈ Finset.range n, C (q i * b ^ (i + 1)) * X ^ (n - i) :
      (HahnSeries ℝ κ)[X]).derivative.eval v) < 1 := by
    rw [derivative_sum, eval_finsetSum]
    refine Valuation.map_sum_lt' _ one_pos fun i _ => ?_
    rw [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, hv, one_pow,
      mul_one, map_mul, map_mul, map_pow]
    calc absVal (q i) * absVal b ^ (i + 1) * absVal ((n - i : ℕ) : HahnSeries ℝ κ)
        ≤ 1 * absVal b ^ (i + 1) * 1 := by
          gcongr
          all_goals first | exact hq1 i | exact absVal_natCast_le_one _
      _ < 1 := by rw [one_mul, mul_one]; exact pow_lt_one₀ zero_le hb1 (Nat.succ_ne_zero i)
  have hW' : absVal (W.derivative.eval v) = 1 := by
    rw [hW, derivative_add, eval_add, hA, Valuation.map_add_eq_of_lt_left _ (by rw [hA1]; exact hB), hA1]
  have hvS : v ∈ S := hS.2 W hWmonic hWS v hWv hW'
    ⟨-1, S.neg_mem S.one_mem, by rw [sub_neg_eq_add]; exact hv1⟩
  have hy' : y = b * v⁻¹ := by rw [hbv, mul_inv_cancel_right₀ hv0]
  rw [hy']
  exact S.mul_mem hb (hS.1 v hvS hv)

/-- **Newton's lemma over a Hensel closed ring.** Let `P` have coefficients in `S ∩ 𝒪`, `c ∈ S ∩ 𝒪`, `d = P'(c) ≠ 0`, `P(c)/d^2 ∈ S` and `|P(c)| < |d|^2`. Then every root `x` of `P` with `|x - c| < |d|` lies in `S`. -/
theorem IsHenselClosed.mem_of_eval_eq_zero {S : Subring (HahnSeries ℝ κ)} (hS : IsHenselClosed S)
    {P : (HahnSeries ℝ κ)[X]} (hPS : ∀ i, P.coeff i ∈ S) (hP1 : ∀ i, absVal (P.coeff i) ≤ 1)
    {c : HahnSeries ℝ κ} (hcS : c ∈ S) (hc1 : absVal c ≤ 1) (hd : P.derivative.eval c ≠ 0)
    (hbS : P.eval c / P.derivative.eval c ^ 2 ∈ S)
    (hb1 : absVal (P.eval c) < absVal (P.derivative.eval c) ^ 2)
    {x : HahnSeries ℝ κ} (hx : P.eval x = 0) (hxc : absVal (x - c) < absVal (P.derivative.eval c)) :
    x ∈ S := by
  obtain ⟨d, hd_def⟩ : ∃ d, d = P.derivative.eval c := ⟨_, rfl⟩
  rw [← hd_def] at hd hbS hb1 hxc
  have hTS : ∀ i, (taylor c P).coeff i ∈ S := taylor_coeff_mem S hPS hcS
  have hT1 : ∀ i, absVal ((taylor c P).coeff i) ≤ 1 := taylor_coeff_mem (absVal (κ := κ)).integer hP1 hc1
  have hdS : d ∈ S := by rw [hd_def, ← taylor_coeff_one]; exact hTS 1
  have hd1 : absVal d ≤ 1 := by rw [hd_def, ← taylor_coeff_one]; exact hT1 1
  have hdpos : 0 < absVal d := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 hd)
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  obtain ⟨b, hb_def⟩ : ∃ b, b = P.eval c / d ^ 2 := ⟨_, rfl⟩
  rw [← hb_def] at hbS
  have hPc : P.eval c = b * d ^ 2 := by rw [hb_def, div_mul_cancel₀ _ hd2]
  obtain ⟨y, hy_def⟩ : ∃ y, y = (x - c) / d := ⟨_, rfl⟩
  have hxy : x = c + d * y := by rw [hy_def, mul_div_cancel₀ _ hd, add_sub_cancel]
  have hy1 : absVal y < 1 := by
    rw [hy_def, map_div₀, div_lt_one hdpos]
    exact hxc
  have hb1' : absVal b < 1 := by
    rw [hb_def, map_div₀, map_pow, div_lt_one (pow_pos hdpos 2)]
    exact hb1
  have h0 : (taylor c P).eval (d * y) = 0 := by rw [taylor_eval, add_comm, ← hxy, hx]
  rw [eval_eq_sum_range' (n := P.natDegree + 2) (by rw [natDegree_taylor]; omega),
    Finset.sum_range_succ', Finset.sum_range_succ'] at h0
  simp only [zero_add, pow_one, pow_zero, mul_one] at h0
  rw [taylor_coeff_zero, taylor_coeff_one, ← hd_def, hPc] at h0
  have hsum : d ^ 2 * ∑ i ∈ Finset.range P.natDegree, (taylor c P).coeff (i + 2) * d ^ i * y ^ (i + 2) =
      ∑ i ∈ Finset.range P.natDegree, (taylor c P).coeff (i + 1 + 1) * (d * y) ^ (i + 1 + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : d ^ 2 * (b + y + ∑ i ∈ Finset.range P.natDegree,
      (taylor c P).coeff (i + 2) * d ^ i * y ^ (i + 2)) = 0 := by
    linear_combination h0 + hsum
  have hyS : y ∈ S := hS.mem_of_add_sum_eq_zero hbS hb1'
    (q := fun i => (taylor c P).coeff (i + 2) * d ^ i) (fun i => S.mul_mem (hTS _) (S.pow_mem hdS _))
    (fun i => by rw [map_mul, map_pow]; exact mul_le_one' (hT1 _) (pow_le_one₀ zero_le hd1)) hy1
    ((mul_eq_zero.1 key).resolve_left hd2)
  rw [hxy]
  exact S.add_mem hcS (S.mul_mem hdS hyS)

variable {k : Type u} [Field k] [Algebra k κ]

/-- **The henselization is finitary.** An element `e` of the henselization `F^h` with `|e| ≤ 1` lies in every Hensel closed ring that contains a certain finite set `T` of elements of `F` of absolute value at most `1`. -/
theorem exists_finset_of_mem_henselization {F : IntermediateField k (HahnSeries ℝ κ)}
    {e : HahnSeries ℝ κ} (he : e ∈ henselization F) (he1 : absVal e ≤ 1) :
    ∃ T : Finset (HahnSeries ℝ κ), (∀ t ∈ T, t ∈ F ∧ absVal t ≤ 1) ∧
      ∀ S : Subring (HahnSeries ℝ κ), IsHenselClosed S → (∀ t ∈ T, t ∈ S) → e ∈ S := by
  classical
  obtain ⟨hsep, hlim⟩ := he
  -- A polynomial over `F` with the simple root `e`.
  obtain ⟨G, hGF, hG0, hGe, hG'e⟩ : ∃ G : (HahnSeries ℝ κ)[X], (∀ i, G.coeff i ∈ F) ∧ G ≠ 0 ∧
      G.eval e = 0 ∧ G.derivative.eval e ≠ 0 := by
    refine ⟨(minpoly F e).map (algebraMap F (HahnSeries ℝ κ)), fun i => ?_,
      map_ne_zero (minpoly.ne_zero hsep.isIntegral), ?_, ?_⟩
    · rw [coeff_map]
      exact ((minpoly F e).coeff i).2
    · rw [eval_map_algebraMap]
      exact minpoly.aeval F e
    · rw [derivative_map, eval_map_algebraMap]
      exact Polynomial.Separable.aeval_derivative_ne_zero hsep (minpoly.aeval F e)
  -- Scale `G` so that its largest coefficient is `1`.
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image G.support (fun i => absVal (G.coeff i))
    (nonempty_support_iff.2 hG0)
  have ha0 : G.coeff j ≠ 0 := mem_support_iff.1 hj
  have hapos : 0 < absVal (G.coeff j) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 ha0)
  set P : (HahnSeries ℝ κ)[X] := C (G.coeff j)⁻¹ * G with hP
  have hPF : ∀ i, P.coeff i ∈ F := fun i => by
    rw [hP, coeff_C_mul]
    exact F.mul_mem (F.inv_mem (hGF j)) (hGF i)
  have hP1 : ∀ i, absVal (P.coeff i) ≤ 1 := fun i => by
    rw [hP, coeff_C_mul, map_mul, map_inv₀, inv_mul_le_one₀ hapos]
    by_cases hi : i ∈ G.support
    · exact hjmax i hi
    · rw [notMem_support_iff.1 hi, map_zero]
      exact zero_le
  have hPe : P.eval e = 0 := by rw [hP, eval_mul, eval_C, hGe, mul_zero]
  have hP'e : P.derivative.eval e ≠ 0 := by
    rw [hP, derivative_C_mul, eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero ha0) hG'e
  set δ := absVal (P.derivative.eval e) with hδ
  have hδpos : 0 < δ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 hP'e)
  have hδ1 : δ ≤ 1 := by
    rw [hδ, ← taylor_coeff_one]
    exact taylor_coeff_mem (absVal (κ := κ)).integer hP1 he1 1
  obtain ⟨c, hcF, hec⟩ := hlim (δ ^ 2) (pow_pos hδpos 2)
  have hce : absVal (c - e) < δ ^ 2 := by rwa [Valuation.map_sub_swap]
  have hce1 : absVal (c - e) ≤ 1 := hce.le.trans (pow_le_one₀ zero_le hδ1)
  have hc1 : absVal c ≤ 1 := by
    rw [show c = e + (c - e) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le he1 hce1)
  obtain ⟨q, r, hq1, hr1, hPc, hP'c⟩ := exists_taylor_integer hP1 he1 hce1
  rw [add_sub_cancel] at hPc hP'c
  have hP'c1 : absVal (P.derivative.eval c) = δ := by
    rw [hP'c, Valuation.map_add_eq_of_lt_left]
    rw [map_mul]
    calc absVal r * absVal (c - e) ≤ absVal (c - e) := mul_le_of_le_one_left zero_le hr1
      _ < δ ^ 2 := hce
      _ ≤ δ := pow_le_of_le_one zero_le hδ1 two_ne_zero
  have hP'c0 : P.derivative.eval c ≠ 0 := fun h => by
    rw [h, map_zero] at hP'c1
    exact hδpos.ne hP'c1
  have hPc1 : absVal (P.eval c) < absVal (P.derivative.eval c) ^ 2 := by
    rw [hP'c1, hPc, hPe, zero_add]
    refine lt_of_le_of_lt ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) hce
    · rw [map_mul]
      exact mul_le_of_le_one_left zero_le hδ1
    · rw [map_mul, map_pow]
      calc absVal q * absVal (c - e) ^ 2 ≤ absVal (c - e) ^ 2 := mul_le_of_le_one_left zero_le hq1
        _ ≤ absVal (c - e) := pow_le_of_le_one zero_le hce1 two_ne_zero
  have hPcF : P.eval c ∈ F := eval_mem_of_coeff_mem F hPF hcF
  have hP'cF : P.derivative.eval c ∈ F := by
    rw [← taylor_coeff_one]
    exact taylor_coeff_mem F hPF hcF 1
  refine ⟨insert c (insert (P.eval c / P.derivative.eval c ^ 2) P.coeffs), fun t ht => ?_, fun S hS hT => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨hcF, hc1⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · refine ⟨F.div_mem hPcF (F.pow_mem hP'cF 2), ?_⟩
      rw [map_div₀, map_pow]
      exact (div_lt_one (pow_pos (hP'c1 ▸ hδpos) 2)).2 hPc1 |>.le
    · obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 ht
      exact ⟨hPF n, hP1 n⟩
  · have hPS : ∀ i, P.coeff i ∈ S := fun i => by
      by_cases hi : P.coeff i = 0
      · rw [hi]
        exact S.zero_mem
      · exact hT _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (coeff_mem_coeffs hi)))
    refine hS.mem_of_eval_eq_zero hPS hP1 (hT c (Finset.mem_insert_self _ _)) hc1 hP'c0
      (hT _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hPc1 hPe ?_
    rw [hP'c1, Valuation.map_sub_swap]
    exact hce.trans_le (pow_le_of_le_one zero_le hδ1 two_ne_zero)

/-- **The Hensel closure of `F ∩ 𝒪` is `F^h ∩ 𝒪`.** The Hensel closure lies in `F^h ∩ 𝒪` by Lemma 20.2.6(e) (`Charts.hensClosure_le_henselization`), and each element of `F^h ∩ 𝒪` lies in it by `Charts.exists_finset_of_mem_henselization`. -/
theorem hensClosure_inf_integer (F : IntermediateField k (HahnSeries ℝ κ)) :
    hensClosure (F.toSubalgebra.toSubring ⊓ (absVal (κ := κ)).integer) =
      (henselizationField F).toSubalgebra.toSubring ⊓ (absVal (κ := κ)).integer := by
  refine le_antisymm (hensClosure_le_henselization (fun x hx => (Subring.mem_inf.1 hx).1)
    inf_le_right) fun e he => ?_
  obtain ⟨heF, he1⟩ := Subring.mem_inf.1 he
  have heF' : e ∈ henselization F := by
    rw [← coe_henselizationField]
    exact heF
  obtain ⟨T, hT, hmem⟩ := exists_finset_of_mem_henselization heF' he1
  exact hmem _ (isHenselClosed_hensClosure _) fun t ht =>
    le_hensClosure _ (Subring.mem_inf.2 ⟨(hT t ht).1, (hT t ht).2⟩)

end Singularity.Charts
