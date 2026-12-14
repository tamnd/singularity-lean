/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Valuation.Chevalley

/-!
# Real valuations on algebraic extensions

Step 1 of the proof of Theorem 5.2.5(a) in Volume 10 of the handbook: a real valuation `v` of a field `K` extends to a real valuation of every algebraic extension `L` of `K`, for example an algebraic closure. The book extends `v` by Theorem 4.1.5 and notes that the value group of the extension lies in the divisible hull of the value group of `v`.

## Main results

* `Charts.exists_ne_valuation_eq_of_aeval_eq_zero`: if a polynomial vanishes at a nonzero element, two of its nonzero terms have the same value.
* `Charts.exists_pow_valuation_eq_of_isAlgebraic`: the value of a nonzero algebraic element has a positive power in the value group of the base field.
* `Charts.exists_comap_eq_of_isAlgebraic`: a real valuation extends to a real valuation of an algebraic extension.

## The proof

Chevalley's theorem (`Singularity.ValuationSubring.exists_comap_eq`) gives a valuation ring `W` of `L` with `W ∩ K = O_v`; write `u` for its valuation. The valuations `u` and `v` are equivalent on `K`. Let `x ∈ L` be nonzero, and let `∑ a_i x^i = 0` with the `a_i` in `K`, not all zero. If one term had a value larger than all others, the sum would have this value and would not be `0`. So two terms `a_i x^i` and `a_j x^j` with `i < j` have the same value, and then `u(x^(j - i)) = u(a_i / a_j)`. So `u(x^n) = u(c)` for some `n ≥ 1` and `c ∈ K`, and the book's extension is `w(x) = v(c)^(1/n)`. This does not depend on the choice of `n` and `c`, it is multiplicative, and `w(x) ≤ w(y)` if and only if `u(x) ≤ u(y)`, since both sides can be compared after raising `x` and `y` to a common power. The ultrametric inequality of `w` is then that of `u`.
-/

open NNReal Polynomial

namespace Singularity

namespace Charts

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

section Terms

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (u : Valuation L Γ₀)

/-- If a nonzero polynomial `p` over `K` vanishes at a nonzero element `x` of `L`, then two different nonzero terms `a_i x^i` and `a_j x^j` of `p(x)` have the same value. -/
theorem exists_ne_valuation_eq_of_aeval_eq_zero {p : K[X]} (hp : p ≠ 0) {x : L} (hx : x ≠ 0)
    (h : aeval x p = 0) : ∃ i ∈ p.support, ∃ j ∈ p.support, i ≠ j ∧
      u (algebraMap K L (p.coeff i) * x ^ i) = u (algebraMap K L (p.coeff j) * x ^ j) := by
  classical
  set f : ℕ → L := fun i => algebraMap K L (p.coeff i) * x ^ i
  obtain ⟨j, hj, hmax⟩ := p.support.exists_max_image (fun i => u (f i))
    (Finset.nonempty_iff_ne_empty.2 (mt Polynomial.support_eq_empty.1 hp))
  by_contra hne
  push Not at hne
  have hf0 : u (f j) ≠ 0 := by
    simp only [f, map_mul, map_pow]
    refine mul_ne_zero ?_ (pow_ne_zero _ (u.ne_zero_iff.2 hx))
    exact u.ne_zero_iff.2 ((_root_.map_ne_zero _).2 (Polynomial.mem_support_iff.1 hj))
  have hsum : aeval x p = ∑ i ∈ p.support, f i := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_self _)]
    rw [Finset.sum_subset (fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le
      (Polynomial.le_natDegree_of_mem_supp i hi)))]
    · exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
    · intro i _ hi
      simp only [f, Polynomial.notMem_support_iff.1 hi, map_zero, zero_mul]
  have hlt : ∀ i ∈ p.support \ {j}, u (f i) < u (f j) := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    exact lt_of_le_of_ne (hmax i hi.1) (hne i hi.1 j hj hi.2)
  have := u.map_sum_eq_of_lt hj hlt
  rw [← hsum, h, map_zero] at this
  exact hf0 this.symm

/-- The value of a nonzero element `x` of `L` that is algebraic over `K` has a positive power in the value group of `K`: `u(x^n) = u(c)` for some `n ≥ 1` and some nonzero `c ∈ K`. -/
theorem exists_pow_valuation_eq_of_isAlgebraic {x : L} (hx : IsAlgebraic K x) (hx0 : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : K, c ≠ 0 ∧ u (x ^ n) = u (algebraMap K L c) := by
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨i, hi, j, hj, hij, heq⟩ := exists_ne_valuation_eq_of_aeval_eq_zero u hp hx0 hpx
  have key : ∀ i ∈ p.support, ∀ j ∈ p.support, i < j →
      u (algebraMap K L (p.coeff i) * x ^ i) = u (algebraMap K L (p.coeff j) * x ^ j) →
      ∃ n : ℕ, 0 < n ∧ ∃ c : K, c ≠ 0 ∧ u (x ^ n) = u (algebraMap K L c) := by
    intro i hi j hj hlt heq
    have hai := Polynomial.mem_support_iff.1 hi
    have haj := Polynomial.mem_support_iff.1 hj
    refine ⟨j - i, Nat.sub_pos_of_lt hlt, p.coeff i / p.coeff j, div_ne_zero hai haj, ?_⟩
    have hxi : u (x ^ i) ≠ 0 := u.ne_zero_iff.2 (pow_ne_zero _ hx0)
    have hj0 : u (algebraMap K L (p.coeff j)) ≠ 0 :=
      u.ne_zero_iff.2 ((_root_.map_ne_zero _).2 haj)
    rw [map_div₀, map_div₀, eq_div_iff hj0]
    refine mul_right_cancel₀ hxi ?_
    rw [map_mul, map_mul] at heq
    have hxj : x ^ j = x ^ (j - i) * x ^ i := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [heq, hxj, map_mul]
    ac_rfl
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i hi j hj h heq
  · exact key j hj i hi h heq.symm

end Terms

section Extension

variable (v : Valuation K ℝ≥0) (W : ValuationSubring L)

/-- The valuation of a valuation ring `W` of `L` with `W ∩ K = O_v`, pulled back to `K`, is equivalent to `v`: `u(a) ≤ u(b)` if and only if `v(a) ≤ v(b)`. -/
theorem valuation_algebraMap_le_iff (hW : W.comap (algebraMap K L) = v.valuationSubring)
    (a b : K) : W.valuation (algebraMap K L a) ≤ W.valuation (algebraMap K L b) ↔ v a ≤ v b := by
  have h : (W.valuation.comap (algebraMap K L)).IsEquiv v := by
    rw [Valuation.isEquiv_iff_valuationSubring, ← hW]
    ext x
    simp only [Valuation.mem_valuationSubring_iff, ValuationSubring.mem_comap,
      Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
  exact h a b

variable [Algebra.IsAlgebraic K L]

open Classical in
/-- The extension `w(x) = v(c)^(1/n)` of `v` to the algebraic extension `L`, where `u(x^n) = u(c)` with `n ≥ 1` and `c ∈ K` for the valuation `u` of a valuation ring `W` of `L` over `O_v`. It is `0` at `0`. -/
noncomputable def realExtensionFun (x : L) : ℝ≥0 :=
  if hx : x = 0 then 0 else
    let h := exists_pow_valuation_eq_of_isAlgebraic W.valuation
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x) hx
    v h.choose_spec.2.choose ^ ((h.choose : ℝ)⁻¹)

variable {v W}

/-- Two powers of nonnegative reals: if `a^n = b^m` with `n, m ≥ 1`, then `a^(1/m) = b^(1/n)`. -/
theorem rpow_inv_eq_of_pow_eq {a b : ℝ≥0} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : a ^ n = b ^ m) : a ^ ((m : ℝ)⁻¹) = b ^ ((n : ℝ)⁻¹) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have e1 : a ^ ((m : ℝ)⁻¹) = (a ^ n) ^ (((n : ℝ) * m)⁻¹) := by
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    congr 1
    field_simp
  have e2 : b ^ ((n : ℝ)⁻¹) = (b ^ m) ^ (((n : ℝ) * m)⁻¹) := by
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    congr 1
    field_simp
  rw [e1, e2, h]

/-- The extension is computed by any pair `(n, c)` with `n ≥ 1` and `u(x^n) = u(c)`: then `w(x) = v(c)^(1/n)`. -/
theorem realExtensionFun_eq (hW : W.comap (algebraMap K L) = v.valuationSubring) {x : L}
    (hx : x ≠ 0) {n : ℕ} (hn : 0 < n) {c : K}
    (hc : W.valuation (x ^ n) = W.valuation (algebraMap K L c)) :
    realExtensionFun v W x = v c ^ ((n : ℝ)⁻¹) := by
  rw [realExtensionFun, dite_eq_right_of_eq_false (eq_false hx)]
  set h := exists_pow_valuation_eq_of_isAlgebraic W.valuation
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x) hx
  obtain ⟨-, hc₀⟩ := h.choose_spec.2.choose_spec
  set n₀ := h.choose
  set c₀ := h.choose_spec.2.choose
  have hpow : W.valuation (algebraMap K L (c₀ ^ n)) = W.valuation (algebraMap K L (c ^ n₀)) := by
    rw [map_pow, map_pow, map_pow, map_pow, ← hc₀, ← hc, ← map_pow, ← map_pow, ← pow_mul,
      ← pow_mul, mul_comm]
  have hv : v (c₀ ^ n) = v (c ^ n₀) := le_antisymm
    ((valuation_algebraMap_le_iff v W hW _ _).1 hpow.le)
    ((valuation_algebraMap_le_iff v W hW _ _).1 hpow.ge)
  rw [map_pow, map_pow] at hv
  exact rpow_inv_eq_of_pow_eq hn h.choose_spec.1 hv

/-- A power of `x` and a power of `y` with the same exponent lie in the value group of `K`. -/
theorem exists_common_pow {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ c d : K, W.valuation (x ^ N) = W.valuation (algebraMap K L c) ∧
      W.valuation (y ^ N) = W.valuation (algebraMap K L d) := by
  obtain ⟨n, hn, c, -, hc⟩ := exists_pow_valuation_eq_of_isAlgebraic W.valuation
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x) hx
  obtain ⟨m, hm, d, -, hd⟩ := exists_pow_valuation_eq_of_isAlgebraic W.valuation
    (Algebra.IsAlgebraic.isAlgebraic (R := K) y) hy
  refine ⟨n * m, Nat.mul_pos hn hm, c ^ m, d ^ n, ?_, ?_⟩
  · rw [pow_mul, map_pow, hc, ← map_pow, ← map_pow]
  · rw [mul_comm, pow_mul, map_pow, hd, ← map_pow, ← map_pow]

/-- The extension is positive at nonzero elements. -/
theorem realExtensionFun_pos (hW : W.comap (algebraMap K L) = v.valuationSubring) {x : L}
    (hx : x ≠ 0) : 0 < realExtensionFun v W x := by
  obtain ⟨n, hn, c, hc0, hc⟩ := exists_pow_valuation_eq_of_isAlgebraic W.valuation
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x) hx
  rw [realExtensionFun_eq hW hx hn hc]
  exact NNReal.rpow_pos (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hc0))

/-- The extension compares as the valuation `u` of `W`: `w(x) ≤ w(y)` if and only if `u(x) ≤ u(y)`. -/
theorem realExtensionFun_le_iff (hW : W.comap (algebraMap K L) = v.valuationSubring) (x y : L) :
    realExtensionFun v W x ≤ realExtensionFun v W y ↔ W.valuation x ≤ W.valuation y := by
  by_cases hx : x = 0
  · simp [hx, realExtensionFun]
  by_cases hy : y = 0
  · simp only [hy, realExtensionFun, dite_true, map_zero, le_zero_iff,
      W.valuation.ne_zero_iff.2 hx, iff_false]
    exact (realExtensionFun_pos hW hx).ne'
  obtain ⟨N, hN, c, d, hc, hd⟩ := exists_common_pow (K := K) (W := W) hx hy
  rw [realExtensionFun_eq hW hx hN hc, realExtensionFun_eq hW hy hN hd,
    NNReal.rpow_le_rpow_iff (inv_pos.2 (Nat.cast_pos.2 hN)), ← valuation_algebraMap_le_iff v W hW,
    ← hc, ← hd, map_pow, map_pow]
  exact pow_le_pow_iff_left₀ zero_le zero_le hN.ne'

/-- The extension is multiplicative. -/
theorem realExtensionFun_mul (hW : W.comap (algebraMap K L) = v.valuationSubring) (x y : L) :
    realExtensionFun v W (x * y) = realExtensionFun v W x * realExtensionFun v W y := by
  by_cases hx : x = 0
  · simp [hx, realExtensionFun]
  by_cases hy : y = 0
  · simp [hy, realExtensionFun]
  obtain ⟨N, hN, c, d, hc, hd⟩ := exists_common_pow (K := K) (W := W) hx hy
  have hcd : W.valuation ((x * y) ^ N) = W.valuation (algebraMap K L (c * d)) := by
    rw [mul_pow, map_mul, hc, hd, map_mul, map_mul]
  rw [realExtensionFun_eq hW (mul_ne_zero hx hy) hN hcd, realExtensionFun_eq hW hx hN hc,
    realExtensionFun_eq hW hy hN hd, map_mul, NNReal.mul_rpow]

variable (v W) in
/-- **Theorem 5.2.5(a), Step 1**, the extension of `v` to the algebraic extension `L` along a valuation ring `W` of `L` with `W ∩ K = O_v`, as a real valuation. -/
noncomputable def realExtension (hW : W.comap (algebraMap K L) = v.valuationSubring) :
    Valuation L ℝ≥0 where
  toFun := realExtensionFun v W
  map_zero' := by simp [realExtensionFun]
  map_one' := by
    rw [realExtensionFun_eq hW one_ne_zero Nat.one_pos (c := 1) (by simp)]
    simp
  map_mul' := realExtensionFun_mul hW
  map_add_le_max' x y := by
    rcases le_total (W.valuation x) (W.valuation y) with h | h
    · have h' := (W.valuation.map_add x y).trans (max_le h le_rfl)
      exact ((realExtensionFun_le_iff hW _ _).2 h').trans (le_max_right _ _)
    · have h' := (W.valuation.map_add x y).trans (max_le le_rfl h)
      exact ((realExtensionFun_le_iff hW _ _).2 h').trans (le_max_left _ _)

/-- The extension `realExtension` restricts to `v` on `K`. -/
theorem realExtension_algebraMap (hW : W.comap (algebraMap K L) = v.valuationSubring) (a : K) :
    realExtension v W hW (algebraMap K L a) = v a := by
  by_cases ha : a = 0
  · simp [ha]
  change realExtensionFun v W _ = _
  rw [realExtensionFun_eq hW ((_root_.map_ne_zero _).2 ha) Nat.one_pos (c := a) (by rw [pow_one])]
  simp

variable (v L) in
/-- **Theorem 5.2.5(a), Step 1.** A real valuation `v` of `K` extends to a real valuation `w` of every algebraic extension `L` of `K`: `w(a) = v(a)` for `a ∈ K`. -/
theorem exists_comap_eq_of_isAlgebraic : ∃ w : Valuation L ℝ≥0, w.comap (algebraMap K L) = v := by
  obtain ⟨W, hW⟩ := ValuationSubring.exists_comap_eq (L := L) v.valuationSubring
  exact ⟨realExtension v W hW, Valuation.ext fun a => realExtension_algebraMap hW a⟩

end Extension

end Charts

end Singularity
