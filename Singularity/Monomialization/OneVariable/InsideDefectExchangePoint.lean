/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.InsideDefectRoots

/-!
# The exchange point of the dependent defect example

Example 16.6.5 of Volume 10 of the handbook, the state `D^∞`, step 12, and the second row of Figure 16.6.1. Let `Φ_u = ψ' = U^p - U Y^p - Y^{p-1}` be the exchange polynomial of step 9 (`defectExchangePoly`), over an algebraically closed field `K` of characteristic `p` with an absolute value `v`, and assume `v(U)^p = v(u)^{p-1}` with `0 < v(u) < 1`. The exchange points are the roots `Y_0` of `Y^{p-1} = U^p`.

* The roots `Y_0`. Each has `v(Y_0) = v(u)` (`absVal_exchangePoint_defectExample`), and two different ones are `v(u)` apart, since their quotient `ζ` has `ζ^p = ζ` and so `(ζ - 1)^{p-1} = 1` (`absVal_sub_of_pow_sub_one_eq`).
* The Newton polygon of `Φ_u(Y_0 + Z)`. Since `Φ_u(Y_0) = -U Y_0^p` (`eval_exchangePoint_defectExchangePoly`), step 10 applied at `Y_0` gives exactly one zero `τ` of `Φ_u` with `v(Y_0 - τ) = v(U) v(u)^2`, that is at value `3 - 1/p` from `Y_0` in the example, while every other zero `τ'` has `v(Y_0 - τ') = v(u)` or `v(U) v(Y_0 - τ') = 1` (`exists_root_absVal_sub_exchangePoint_defectExchangePoly`). This is the second row of Figure 16.6.1.
* The exchange point `w_0`. The product of `u - Y_0` over the `p - 1` roots `Y_0` is `u^{p-1} - U^p = -Φ_u(u) - U u^p`. When `v(Φ_u(u)) < v(U) v(u)^p`, exactly one root `w_0` has `v(u - w_0) < v(u)`, and then `v(u - w_0) = v(U) v(u)^2`, while `v(u - Y_0) = v(u)` for the other roots (`exists_exchangePoint_defectExchangePoly`). The general fact behind both counts is `exists_absVal_sub_lt_of_prod_lt`.
* In the example, `|Φ_u(u)| = |u|^{p+1} |χ|` for `ν(χ) ≥ 2`, so `ν(u - w_0) = 3 - 1/p` and `ν(u - Y_0) = 1` for the other roots, and the zero `τ_0` of step 10, with `ν(u - τ_0) = 3 + ν(χ)`, is the zero near `w_0`: `ν(τ_0 - w_0) = 3 - 1/p` (`exists_exchangePoint_defectExample`, `exists_root_absVal_sub_exchangePoint_defectExample`).

## Main results

* `exists_absVal_sub_lt_of_prod_lt`: the count behind steps 10 and 12.
* `absVal_sub_of_pow_sub_one_eq`: two roots of `Y^{p-1} = U^p` are `v(U^p)^{1/(p-1)}` apart.
* `exists_root_absVal_sub_exchangePoint_defectExchangePoly` and `exists_root_absVal_sub_exchangePoint_defectExample`: the second row of Figure 16.6.1.
* `exists_exchangePoint_defectExchangePoly` and `exists_exchangePoint_defectExample`: the exchange point `w_0` of step 12.

## Choices

As in `OneVariable/InsideDefectRoots.lean`, the book's Newton polygon is replaced by products of distances to the zeros, over any algebraically closed field with a valuation to `ℝ≥0`. The book finds `w_0` as the root `Y_0` that corresponds to `τ_0`; here `w_0` is found from the product of `u - Y_0` over the roots, and `ν(τ_0 - w_0) = 3 - 1/p` shows that it corresponds to `τ_0`. The facts about `s` from Example 16.1.5 are hypotheses, and `ν(χ) ≥ 2`, as in step 10.

## What is not proved

Step 13 for `p = 2`, `τ_0 ∈ k(U)^h` and the new potential `0`, is in `OneVariable/InsideDefectHenselization.lean`. For `p ≥ 3` the book leaves step 13 open.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

section Count

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

/-- If the elements of a multiset `S` without repetitions are pairwise at distance `r`, `x` is within `r` of each of them, and `∏_{z ∈ S} v(x - z) < r^{|S|}`, then exactly one `z_0 ∈ S` has `v(x - z_0) < r`: `v(x - z_0) r^{|S| - 1} = ∏_{z ∈ S} v(x - z)` and `v(x - z) = r` for the other `z ∈ S`. -/
theorem exists_absVal_sub_lt_of_prod_lt {S : Multiset K} (hnd : S.Nodup) {x : K} {r : ℝ≥0}
    (hS : ∀ y ∈ S, ∀ z ∈ S, z ≠ y → v (y - z) = r) (hle : ∀ z ∈ S, v (x - z) ≤ r)
    (hlt : (S.map fun z => v (x - z)).prod < r ^ Multiset.card S) :
    ∃ z₀ ∈ S, v (x - z₀) * r ^ (Multiset.card S - 1) = (S.map fun z => v (x - z)).prod ∧
      ∀ z ∈ S, z ≠ z₀ → v (x - z) = r := by
  classical
  obtain ⟨z₀, hz₀S, hz₀⟩ : ∃ z₀ ∈ S, v (x - z₀) < r := by
    by_contra hcon
    push Not at hcon
    exact hlt.ne (prod_map_eq_pow_of_forall_eq (f := fun z => v (x - z)) fun z hz =>
      le_antisymm (hle z hz) (hcon z hz))
  have hother : ∀ z ∈ S, z ≠ z₀ → v (x - z) = r := fun z hz hne => by
    have hd : v (z₀ - z) = r := hS z₀ hz₀S z hz hne
    have hlt' : v (x - z₀) < v (z₀ - z) := by rw [hd]; exact hz₀
    rw [show x - z = (x - z₀) + (z₀ - z) by ring, v.map_add_eq_of_lt_right hlt', hd]
  refine ⟨z₀, hz₀S, ?_, hother⟩
  rw [← Multiset.prod_map_erase hz₀S, prod_map_eq_pow_of_forall_eq
    (f := fun z => v (x - z)) (b := r) fun z hz =>
      hother z (Multiset.mem_of_mem_erase hz) ((hnd.mem_erase_iff).1 hz).1,
    Multiset.card_erase_of_mem hz₀S, Nat.pred_eq_sub_one]

end Count

section Exchange

variable {K : Type*} [Field K] {p : ℕ} (v : Valuation K ℝ≥0) {u U Y₀ : K}

/-- Example 16.6.5 of Volume 10, step 12: at a root `Y_0` of `Y^{p-1} = U^p`, `Φ_u(Y_0) = -U Y_0^p`. -/
theorem eval_exchangePoint_defectExchangePoly (hY : Y₀ ^ (p - 1) = U ^ p) :
    (defectExchangePoly U p).eval Y₀ = -U * Y₀ ^ p := by
  rw [eval_defectExchangePoly, hY]
  ring

/-- Example 16.6.5 of Volume 10, step 12: if `v(U)^p = v(u)^{p-1}`, a root `Y_0` of `Y^{p-1} = U^p` has `v(Y_0) = v(u)`. -/
theorem absVal_exchangePoint_defectExample [hp : Fact p.Prime] (hUu : v U ^ p = v u ^ (p - 1))
    (hY : Y₀ ^ (p - 1) = U ^ p) : v Y₀ = v u := by
  have h := congrArg v hY
  rw [map_pow, map_pow, hUu] at h
  exact (pow_left_inj₀ zero_le zero_le (Nat.sub_ne_zero_of_lt hp.out.one_lt)).1 h

/-- Example 16.6.5 of Volume 10, step 12: in characteristic `p`, two different roots `Y_0, Y_1` of `Y^{p-1} = U^p`, `U ≠ 0`, have `v(Y_0 - Y_1) = v(Y_0)`. The quotient `ζ = Y_1 / Y_0` has `ζ^p = ζ`, so `(ζ - 1)^p = ζ - 1 ≠ 0` and `v(ζ - 1) = 1`. -/
theorem absVal_sub_of_pow_sub_one_eq [hp : Fact p.Prime] [CharP K p] {Y₁ : K} (hU : U ≠ 0)
    (hY₀ : Y₀ ^ (p - 1) = U ^ p) (hY₁ : Y₁ ^ (p - 1) = U ^ p) (hne : Y₁ ≠ Y₀) :
    v (Y₀ - Y₁) = v Y₀ := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hY0 : Y₀ ≠ 0 := fun h => by
    rw [h, zero_pow hp1] at hY₀
    exact pow_ne_zero p hU hY₀.symm
  have hζ : (Y₁ / Y₀) ^ (p - 1) = 1 := by rw [div_pow, hY₀, hY₁, div_self (pow_ne_zero p hU)]
  have hζp : (Y₁ / Y₀) ^ p = Y₁ / Y₀ := by rw [← pow_sub_one_mul hp0, hζ, one_mul]
  have hd : (Y₁ / Y₀ - 1) ^ p = Y₁ / Y₀ - 1 := by rw [sub_pow_char, hζp, one_pow]
  have hd0 : Y₁ / Y₀ - 1 ≠ 0 := fun h => hne ((div_eq_one_iff_eq hY0).1 (sub_eq_zero.1 h))
  have hd1 : (Y₁ / Y₀ - 1) ^ (p - 1) = 1 :=
    mul_right_cancel₀ hd0 (by rw [pow_sub_one_mul hp0, hd, one_mul])
  have hv : v (Y₁ / Y₀ - 1) = 1 := by
    have h := congrArg v hd1
    rw [map_pow, map_one] at h
    exact (pow_left_inj₀ zero_le zero_le hp1).1 (h.trans (one_pow _).symm)
  rw [show Y₀ - Y₁ = -((Y₁ / Y₀ - 1) * Y₀) by rw [sub_mul, div_mul_cancel₀ _ hY0, one_mul]; ring,
    Valuation.map_neg, map_mul, hv, one_mul]

private theorem absVal_lt_one_of_pow_eq' [hp : Fact p.Prime]
    (hUu : v U ^ p = v u ^ (p - 1)) (hu1 : v u < 1) : v U < 1 :=
  not_le.1 fun h1 => not_lt.2 (one_le_pow₀ h1 : 1 ≤ v U ^ p)
    (by rw [hUu]; exact pow_lt_one₀ zero_le hu1 (Nat.sub_ne_zero_of_lt hp.out.one_lt))

private theorem ne_zero_of_pow_eq' [hp : Fact p.Prime]
    (hUu : v U ^ p = v u ^ (p - 1)) (hu0 : 0 < v u) : U ≠ 0 := by
  rintro rfl
  rw [map_zero, zero_pow hp.out.ne_zero] at hUu
  exact (pow_pos hu0 _).ne' hUu.symm

/-- **Example 16.6.5 of Volume 10, step 12, the second row of Figure 16.6.1.** If `v(U)^p = v(u)^{p-1}` and `0 < v(u) < 1`, then for every root `Y_0` of `Y^{p-1} = U^p` exactly one zero `τ` of `Φ_u` has `v(Y_0 - τ) = v(U) v(u)^2`, and every other zero `τ'` has `v(Y_0 - τ') = v(u)` or `v(U) v(Y_0 - τ') = 1`. -/
theorem exists_root_absVal_sub_exchangePoint_defectExchangePoly [hp : Fact p.Prime] [CharP K p]
    [IsAlgClosed K] (hUu : v U ^ p = v u ^ (p - 1)) (hu0 : 0 < v u) (hu1 : v u < 1)
    (hY : Y₀ ^ (p - 1) = U ^ p) :
    ∃ τ ∈ (defectExchangePoly U p).roots, v (Y₀ - τ) = v U * v u ^ 2 ∧
      ∀ τ' ∈ (defectExchangePoly U p).roots, τ' ≠ τ →
        v (Y₀ - τ') = v u ∨ v U * v (Y₀ - τ') = 1 := by
  have hU0 := ne_zero_of_pow_eq' v hUu hu0
  have hU1 := absVal_lt_one_of_pow_eq' v hUu hu1
  have hYv := absVal_exchangePoint_defectExample v hUu hY
  have hev : v ((defectExchangePoly U p).eval Y₀) = v U * v Y₀ ^ p := by
    rw [eval_exchangePoint_defectExchangePoly hY, map_mul, Valuation.map_neg, map_pow]
  have hUY : v U ^ p = v Y₀ ^ (p - 1) := by rw [hYv]; exact hUu
  have hY0 : 0 < v Y₀ := hYv ▸ hu0
  have hY1 : v Y₀ < 1 := hYv ▸ hu1
  obtain ⟨τ, hτ, h1, h2⟩ := exists_root_absVal_sub_lt_defectExchangePoly v hUY hY0 hY1 (by
    rw [hev]
    calc v U * v Y₀ ^ p < v Y₀ ^ p := mul_lt_of_lt_one_left (pow_pos hY0 _) hU1
      _ < v Y₀ ^ (p - 1) := pow_lt_pow_right_of_lt_one₀ hY0 hY1 (by have := hp.out.two_le; omega))
  refine ⟨τ, hτ, ?_, fun τ' hτ' hne => ?_⟩
  · have hpow : v Y₀ ^ p = v Y₀ ^ 2 * v Y₀ ^ (p - 2) := by
      rw [← pow_add]
      congr 1
      have := hp.out.two_le
      omega
    rw [hev, hpow, ← mul_assoc] at h1
    rw [← hYv]
    exact mul_right_cancel₀ (pow_ne_zero _ hY0.ne') h1
  · have hge := h2 τ' hτ' hne
    rcases absVal_root_defectExchangePoly v hUu hu1
        ((mem_roots (defectExchangePoly_ne_zero hU0)).1 hτ') with h | h
    · right
      have hlt : v Y₀ < v τ' := not_le.1 fun hle =>
        ((mul_le_of_le_one_left zero_le hU1.le).trans_lt (hle.trans_lt hY1)).ne h
      rw [v.map_sub_eq_of_lt_right hlt]
      exact h
    · left
      refine le_antisymm (v.map_sub_le hYv.le h.le) ?_
      rw [← hYv]
      exact hge

/-- **Example 16.6.5 of Volume 10, step 12, the exchange point.** If `v(U)^p = v(u)^{p-1}`, `0 < v(u) < 1` and `v(Φ_u(u)) < v(U) v(u)^p`, exactly one root `w_0` of `Y^{p-1} = U^p` has `v(u - w_0) < v(u)`: `v(u - w_0) = v(U) v(u)^2`, and `v(u - Y_0) = v(u)` for the other roots `Y_0`. The product of `u - Y_0` over the roots is `u^{p-1} - U^p = -Φ_u(u) - U u^p`. -/
theorem exists_exchangePoint_defectExchangePoly [hp : Fact p.Prime] [CharP K p] [IsAlgClosed K]
    (hUu : v U ^ p = v u ^ (p - 1)) (hu0 : 0 < v u) (hu1 : v u < 1)
    (hψ : v ((defectExchangePoly U p).eval u) < v U * v u ^ p) :
    ∃ w₀, w₀ ^ (p - 1) = U ^ p ∧ v (u - w₀) = v U * v u ^ 2 ∧
      ∀ Y₀, Y₀ ^ (p - 1) = U ^ p → Y₀ ≠ w₀ → v (u - Y₀) = v u := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hU0 := ne_zero_of_pow_eq' v hUu hu0
  have hU1 := absVal_lt_one_of_pow_eq' v hUu hu1
  have hmonic : (X ^ (p - 1) - Polynomial.C (U ^ p) : K[X]).Monic := monic_X_pow_sub_C _ hp1
  have hmem : ∀ Y, Y ∈ (X ^ (p - 1) - Polynomial.C (U ^ p) : K[X]).roots ↔
      Y ^ (p - 1) = U ^ p := fun Y => by
    rw [mem_roots hmonic.ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  have hnd : (X ^ (p - 1) - Polynomial.C (U ^ p) : K[X]).roots.Nodup := by
    refine nodup_roots (separable_X_pow_sub_C _ ?_ (pow_ne_zero p hU0))
    rw [Nat.cast_sub hp.out.one_lt.le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  have hcard : Multiset.card (X ^ (p - 1) - Polynomial.C (U ^ p) : K[X]).roots = p - 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
  have hprod : u ^ (p - 1) - U ^ p =
      ((X ^ (p - 1) - Polynomial.C (U ^ p) : K[X]).roots.map fun Y => u - Y).prod := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := (X ^ (p - 1) - Polynomial.C (U ^ p) : K[X])))
    rw [hmonic.leadingCoeff, Polynomial.C_1, one_mul] at h
    have h2 := congrArg (eval u) h
    rw [eval_multiset_prod, Multiset.map_map] at h2
    simp only [Function.comp_def, eval_sub, eval_X, eval_C, eval_pow] at h2
    exact h2.symm
  have hval : v (u ^ (p - 1) - U ^ p) = v U * v u ^ p := by
    have he : u ^ (p - 1) - U ^ p = -((defectExchangePoly U p).eval u + U * u ^ p) := by
      rw [eval_defectExchangePoly]
      ring
    rw [he, Valuation.map_neg, v.map_add_eq_of_lt_right (by rwa [map_mul, map_pow]), map_mul,
      map_pow]
  rw [hprod, map_multiset_prod, Multiset.map_map, Function.comp_def] at hval
  obtain ⟨w₀, hw₀, h1, h2⟩ := exists_absVal_sub_lt_of_prod_lt v hnd (r := v u)
    (fun y hy z hz hne => by
      rw [absVal_sub_of_pow_sub_one_eq v hU0 ((hmem y).1 hy) ((hmem z).1 hz) hne,
        absVal_exchangePoint_defectExample v hUu ((hmem y).1 hy)])
    (fun z hz => v.map_sub_le le_rfl (absVal_exchangePoint_defectExample v hUu ((hmem z).1 hz)).le)
    (by
      rw [hval, hcard]
      calc v U * v u ^ p < v u ^ p := mul_lt_of_lt_one_left (pow_pos hu0 _) hU1
        _ < v u ^ (p - 1) := pow_lt_pow_right_of_lt_one₀ hu0 hu1 (by omega))
  refine ⟨w₀, (hmem w₀).1 hw₀, ?_, fun Y₀ hY hne => h2 Y₀ ((hmem Y₀).2 hY) hne⟩
  have hpow : v u ^ p = v u ^ 2 * v u ^ (p - 2) := by
    rw [← pow_add]
    congr 1
    have := hp.out.two_le
    omega
  rw [hval, hcard, show p - 1 - 1 = p - 2 by omega, hpow, ← mul_assoc] at h1
  exact mul_right_cancel₀ (pow_ne_zero _ hu0.ne') h1

end Exchange

variable {κ : Type u} [Field κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
  {u s χ U : HahnSeries ℝ κ}

omit [CharP κ p] in
/-- Example 16.6.5 of Volume 10, step 12: `|U| |u|^2 = |u^{3 - 1/p}|`, that is `ν(U) + 2 ν(u) = 3 - 1/p`. -/
theorem absVal_mul_sq_defectExample (hu : u = single 1 1) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 0 < χ.order) :
    absVal U * absVal u ^ 2 = absVal (single (3 - (p : ℝ)⁻¹) (1 : κ)) := by
  rw [absVal_defectExample hso hU hχ, absVal_sigma_defectExample hu hso, hu, ← map_pow absVal,
    ← map_mul, single_pow, single_mul_single, one_pow, mul_one]
  congr 2
  rw [nsmul_eq_mul]
  push_cast
  ring_nf

/-- **Example 16.6.5 of Volume 10, step 12, the second row of Figure 16.6.1.** For every root `Y_0` of `Y^{p-1} = U^p`, exactly one zero `τ` of `ψ' = Φ_u` has `ν(Y_0 - τ) = 3 - 1/p`, and every other zero `τ'` has `ν(Y_0 - τ') = 1` or `ν(Y_0 - τ') = -(1 - 1/p)`. -/
theorem exists_root_absVal_sub_exchangePoint_defectExample [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hso : s.order = -(p : ℝ)⁻¹) (hU : U = u * (s + χ))
    (hχ : 0 < χ.order) {Y₀ : HahnSeries ℝ κ} (hY : Y₀ ^ (p - 1) = U ^ p) :
    ∃ τ ∈ (defectExchangePoly U p).roots,
      absVal (Y₀ - τ) = absVal (single (3 - (p : ℝ)⁻¹) (1 : κ)) ∧
      ∀ τ' ∈ (defectExchangePoly U p).roots, τ' ≠ τ →
        absVal (Y₀ - τ') = absVal u ∨ absVal U * absVal (Y₀ - τ') = 1 := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have hu1 : absVal u < 1 :=
    absVal_lt_one_of_order_pos (by rw [hu, order_single one_ne_zero]; exact one_pos)
  obtain ⟨τ, hτ, h1, h2⟩ := exists_root_absVal_sub_exchangePoint_defectExchangePoly absVal
    (absVal_pow_eq_defectExample hu hso hU hχ) ((Valuation.pos_iff _).2 hu0) hu1 hY
  exact ⟨τ, hτ, h1.trans (absVal_mul_sq_defectExample hu hso hU hχ), h2⟩

/-- **Example 16.6.5 of Volume 10, step 12, the exchange point `w_0`.** For `ν(χ) ≥ 2`, exactly one root `w_0` of `Y^{p-1} = U^p` has `ν(u - w_0) > 1`: `ν(u - w_0) = 3 - 1/p`, and `ν(u - Y_0) = 1` for the other roots `Y_0`. The zero `τ_0` of `ψ'` of step 10, with `ν(u - τ_0) = 3 + ν(χ)`, has `ν(τ_0 - w_0) = 3 - 1/p`, so it is the zero of `ψ'` near `w_0`. -/
theorem exists_exchangePoint_defectExample [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 2 ≤ χ.order) :
    ∃ w₀, w₀ ^ (p - 1) = U ^ p ∧
      absVal (u - w₀) = absVal (single (3 - (p : ℝ)⁻¹) (1 : κ)) ∧
      (∀ Y₀, Y₀ ^ (p - 1) = U ^ p → Y₀ ≠ w₀ → absVal (u - Y₀) = absVal u) ∧
      ∃ τ₀ ∈ (defectExchangePoly U p).roots, absVal (u - τ₀) = absVal u ^ 3 * absVal χ ∧
        absVal (τ₀ - w₀) = absVal (single (3 - (p : ℝ)⁻¹) (1 : κ)) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have hupos : 0 < absVal u := (Valuation.pos_iff _).2 hu0
  have hu1 : absVal u < 1 :=
    absVal_lt_one_of_order_pos (by rw [hu, order_single one_ne_zero]; exact one_pos)
  have hχ0 : 0 < χ.order := by linarith
  have hχ1 : absVal χ < 1 := absVal_lt_one_of_order_pos hχ0
  have hUu := absVal_pow_eq_defectExample hu hso hU hχ0
  have huU : absVal u < absVal U := by
    refine lt_of_pow_lt_pow_left₀ p zero_le ?_
    rw [hUu]
    exact pow_lt_pow_right_of_lt_one₀ hupos hu1 (by have := hp.out.two_le; omega)
  have hχu : absVal u * absVal χ < absVal U := (mul_lt_of_lt_one_right hupos hχ1).trans huU
  have hev := absVal_eval_defectExchangePoly hu hs hU hχ
  have hsq := absVal_mul_sq_defectExample hu hso hU hχ0
  obtain ⟨w₀, hw₀, h1, h2⟩ := exists_exchangePoint_defectExchangePoly absVal hUu hupos hu1 (by
    rw [hev]
    calc absVal u ^ (p + 1) * absVal χ = absVal u * absVal χ * absVal u ^ p := by ring
      _ < absVal U * absVal u ^ p := mul_lt_mul_of_pos_right hχu (pow_pos hupos _))
  obtain ⟨τ₀, hτ₀, h3, -⟩ := exists_root_absVal_sub_defectExample hu hs hso hU hχ
  refine ⟨w₀, hw₀, h1.trans hsq, h2, τ₀, hτ₀, h3, ?_⟩
  have hlt : absVal (u - τ₀) < absVal (u - w₀) := by
    rw [h3, h1]
    calc absVal u ^ 3 * absVal χ = absVal u * absVal χ * absVal u ^ 2 := by ring
      _ < absVal U * absVal u ^ 2 := mul_lt_mul_of_pos_right hχu (pow_pos hupos _)
  rw [show τ₀ - w₀ = (u - w₀) + -(u - τ₀) by ring,
    absVal.map_add_eq_of_lt_left (by rwa [Valuation.map_neg]), h1, hsq]

end Singularity.Monomialization
