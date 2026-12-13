/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.KeyChain

/-!
# Digits along a key chain

Part (a) of item LC4b-iii of the proof of Statement C. Uniqueness of `Q`-adic digits, and two facts about a step `Q_i, Q_{i+1}` of a key chain: the constant digit of `Q_{i+1}` along `Q_i` and the power `Q_i^d` with `d = deg Q_{i+1} / deg Q_i` both carry the truncated value of `Q_{i+1}`.

## Main results

* `Charts.qAdicDigit_sum_mul_pow`: an expansion with digits of degree below `deg Q` is the `Q`-adic expansion.
* `Charts.IsKeyLink.natDegree_pos`, `Charts.IsKeyLink.absVal_digit_zero_eq`, `Charts.IsKeyLink.absVal_pow_eq`: the same facts for one key link.
* `Charts.IsKeyChain.natDegree_pos`: every polynomial of a key chain has positive degree.
* `Charts.IsKeyChain.absVal_digit_zero_eq`: the constant digit of `Q_{i+1}` along `Q_i` has the truncated value.
* `Charts.IsKeyChain.absVal_pow_eq`: so has `Q_i(x)^d`.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Dividing by `Q^{j+1}` is dividing by `Q` and then by `Q^j`. -/
theorem divByMonic_pow_succ' {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic)
    (P : Polynomial (HahnSeries ℝ κ)) (j : ℕ) : P /ₘ Q ^ (j + 1) = (P /ₘ Q) /ₘ Q ^ j := by
  induction j with
  | zero => rw [zero_add, pow_one, pow_zero, divByMonic_one]
  | succ j ih => rw [divByMonic_pow_succ hQ, ih, ← divByMonic_pow_succ hQ]

/-- The constant digit is the remainder. -/
theorem qAdicDigit_zero (Q P : Polynomial (HahnSeries ℝ κ)) : qAdicDigit Q P 0 = P %ₘ Q := by
  rw [qAdicDigit, pow_zero, divByMonic_one]

/-- The digits of `P /ₘ Q` are the digits of `P` shifted by one. -/
theorem qAdicDigit_succ {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic)
    (P : Polynomial (HahnSeries ℝ κ)) (t : ℕ) : qAdicDigit Q P (t + 1) = qAdicDigit Q (P /ₘ Q) t := by
  rw [qAdicDigit, qAdicDigit, divByMonic_pow_succ' hQ]

/-- Uniqueness of the `Q`-adic expansion: if every `d_j` has degree below `deg Q`, the digits of `Σ_{j < M} d_j Q^j` are the `d_j`. -/
theorem qAdicDigit_sum_mul_pow {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic) {M : ℕ}
    {d : ℕ → Polynomial (HahnSeries ℝ κ)} (hd : ∀ j < M, (d j).degree < Q.degree) (t : ℕ) :
    qAdicDigit Q (∑ j ∈ Finset.range M, d j * Q ^ j) t = if t < M then d t else 0 := by
  induction M generalizing d t with
  | zero => simp [qAdicDigit]
  | succ M ih =>
    have hu := div_modByMonic_unique (f := ∑ j ∈ Finset.range (M + 1), d j * Q ^ j)
      (∑ j ∈ Finset.range M, d (j + 1) * Q ^ j) (d 0) hQ
      ⟨by
        rw [Finset.sum_range_succ' (fun j => d j * Q ^ j), Finset.mul_sum, pow_zero, mul_one,
          add_comm (d 0)]
        exact congrArg (· + d 0) (Finset.sum_congr rfl fun j _ => by ring),
        hd 0 (Nat.succ_pos M)⟩
    cases t with
    | zero =>
      rw [qAdicDigit_zero, hu.2]
      simp
    | succ t =>
      rw [qAdicDigit_succ hQ, hu.1, ih (fun j hj => hd (j + 1) (Nat.succ_lt_succ hj))]
      simp only [Nat.add_lt_add_iff_right]

/-- A digit vanishes past the degree of `P`. -/
theorem qAdicDigit_eq_zero_of_lt {Q P : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic) {j : ℕ}
    (h : P.natDegree < j * Q.natDegree) : qAdicDigit Q P j = 0 := by
  rw [qAdicDigit, (divByMonic_eq_zero_iff (hQ.pow j)).2 (degree_lt_degree ?_), zero_modByMonic]
  rwa [hQ.natDegree_pow]

/-- For `Q` of positive degree, `1 %ₘ Q = 1`. -/
theorem one_modByMonic {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic) (hQ1 : 0 < Q.natDegree) :
    (1 : Polynomial (HahnSeries ℝ κ)) %ₘ Q = 1 :=
  (modByMonic_eq_self_iff hQ).2 (by rw [degree_one]; exact natDegree_pos_iff_degree_pos.1 hQ1)

/-- Every term of the truncated value is at most the truncated value. -/
theorem absVal_digit_mul_le_qAdicAbs {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic)
    (hQ1 : 0 < Q.natDegree) {x : HahnSeries ℝ κ} (P : Polynomial (HahnSeries ℝ κ)) (j : ℕ) :
    absVal ((qAdicDigit Q P j).eval x) * absVal (Q.eval x) ^ j ≤ qAdicAbs x Q P := by
  by_cases hj : j ≤ P.natDegree
  · unfold qAdicAbs
    exact Finset.le_sup (f := fun j => absVal ((qAdicDigit Q P j).eval x) * absVal (Q.eval x) ^ j)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · rw [qAdicDigit_eq_zero_of_lt hQ (by have := not_le.1 hj; nlinarith), eval_zero, map_zero, zero_mul]
    exact zero_le

/-- The truncated value is attained at some digit. -/
theorem exists_qAdicAbs_eq (x : HahnSeries ℝ κ) (Q P : Polynomial (HahnSeries ℝ κ)) :
    ∃ j, qAdicAbs x Q P = absVal ((qAdicDigit Q P j).eval x) * absVal (Q.eval x) ^ j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    fun j => absVal ((qAdicDigit Q P j).eval x) * absVal (Q.eval x) ^ j
  exact ⟨j, hj⟩

/-- For monic `A`, `B` with `d deg A = deg B`, the difference `B - A^d` has lower degree. -/
theorem degree_sub_pow_lt {A B : Polynomial (HahnSeries ℝ κ)} (hA : A.Monic) (hB : B.Monic) {d : ℕ}
    (h : d * A.natDegree = B.natDegree) : (B - A ^ d).degree < (A ^ d).degree := by
  have hd : B.degree = (A ^ d).degree := by
    rw [degree_eq_natDegree hB.ne_zero, degree_eq_natDegree (hA.pow d).ne_zero, hA.natDegree_pow, h]
  rw [← hd]
  exact degree_sub_lt_left hd hB.ne_zero (hB.leadingCoeff.trans (hA.pow d).leadingCoeff.symm)

/-- For monic `A`, `B` with `d deg A = deg B`, the quotient of `B` by `A^d` is `1`. -/
theorem divByMonic_pow_eq_one {A B : Polynomial (HahnSeries ℝ κ)} (hA : A.Monic) (hB : B.Monic)
    {d : ℕ} (h : d * A.natDegree = B.natDegree) : B /ₘ A ^ d = 1 :=
  (div_modByMonic_unique 1 (B - A ^ d) (hA.pow d) ⟨by ring, degree_sub_pow_lt hA hB h⟩).1

/-- The top digit of a monic `B` along a monic `A` of positive degree with `d deg A = deg B` is `1`. -/
theorem qAdicDigit_eq_one {A B : Polynomial (HahnSeries ℝ κ)} (hA : A.Monic) (hA1 : 0 < A.natDegree)
    (hB : B.Monic) {d : ℕ} (h : d * A.natDegree = B.natDegree) : qAdicDigit A B d = 1 := by
  rw [qAdicDigit, divByMonic_pow_eq_one hA hB h, one_modByMonic hA hA1]

section Coefficients

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- A polynomial with coefficients in `L` lifts to `L[X]`. -/
theorem lifts_algebraMap_of_coeff_mem {P : Polynomial (HahnSeries ℝ κ)} (hP : ∀ j, P.coeff j ∈ L) :
    P ∈ lifts (algebraMap L (HahnSeries ℝ κ)) :=
  (lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hP j⟩, rfl⟩

/-- A polynomial that lifts to `L[X]` has coefficients in `L`. -/
theorem coeff_mem_of_lifts_algebraMap {P : Polynomial (HahnSeries ℝ κ)}
    (hP : P ∈ lifts (algebraMap L (HahnSeries ℝ κ))) (j : ℕ) : P.coeff j ∈ L := by
  obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts P).1 hP j
  rw [← hc]
  exact c.2

/-- Dividing by a monic polynomial with coefficients in `L` keeps the coefficients in `L`. -/
theorem coeff_divByMonic_mem {A B : Polynomial (HahnSeries ℝ κ)} (hA : A.Monic)
    (hAL : ∀ j, A.coeff j ∈ L) (hBL : ∀ j, B.coeff j ∈ L) (j : ℕ) : (B /ₘ A).coeff j ∈ L := by
  obtain ⟨a, rfl⟩ := (mem_lifts _).1 (lifts_algebraMap_of_coeff_mem hAL)
  obtain ⟨b, rfl⟩ := (mem_lifts _).1 (lifts_algebraMap_of_coeff_mem hBL)
  rw [← map_divByMonic _ (monic_of_injective (algebraMap L _).injective hA), coeff_map]
  exact ((b /ₘ a).coeff j).2

end Coefficients

namespace IsKeyLink

variable {L : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
  {A B : Polynomial (HahnSeries ℝ κ)}

/-- The upper polynomial of a key link `A → B` of monic polynomials has positive degree: `B = 1` would have `|B(x)| = 1` equal to its truncated value. -/
theorem natDegree_pos (hl : IsKeyLink L x A B) (hA : A.Monic) (hA1 : 0 < A.natDegree)
    (hB : B.Monic) : 0 < B.natDegree := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h := hl.absVal_eval_lt
  rw [eq_one_of_monic_natDegree_zero hB h0] at h
  simp [qAdicAbs, qAdicDigit, one_modByMonic hA hA1] at h

/-- The constant digit of `B` along `A` has the truncated value of `B`, for a key link `A → B` of monic polynomials over `L`. Otherwise the maximum sits at a digit `j + 1`, and dominance for `B /ₘ A` bounds it by `|B(x) - digit_0(x)|`, which is below the truncated value by augmentation. -/
theorem absVal_digit_zero_eq (hl : IsKeyLink L x A B) (hA : A.Monic) (hA1 : 0 < A.natDegree)
    (hB : B.Monic) (hAL : ∀ j, A.coeff j ∈ L) (hBL : ∀ j, B.coeff j ∈ L) :
    absVal ((qAdicDigit A B 0).eval x) = qAdicAbs x A B := by
  have hB1 : 0 < B.natDegree := hl.natDegree_pos hA hA1 hB
  have hle := absVal_digit_mul_le_qAdicAbs (x := x) hA hA1 B 0
  rw [pow_zero, mul_one] at hle
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  obtain ⟨j, hj⟩ := exists_qAdicAbs_eq x A B
  cases j with
  | zero =>
    rw [hj, pow_zero, mul_one] at hlt
    exact lt_irrefl _ hlt
  | succ j =>
    have hRdeg : (B /ₘ A).natDegree < B.natDegree := by rw [natDegree_divByMonic _ hA]; omega
    have hRdom := hl.absVal_eval_eq _ (coeff_divByMonic_mem hA hAL hBL) hRdeg
    have hle2 := absVal_digit_mul_le_qAdicAbs (x := x) hA hA1 (B /ₘ A) j
    have hAR : A * (B /ₘ A) = B - qAdicDigit A B 0 := by
      rw [qAdicDigit_zero]
      linear_combination modByMonic_add_div B A
    have hlt2 : absVal ((A * (B /ₘ A)).eval x) < qAdicAbs x A B := by
      rw [hAR, eval_sub]
      exact absVal.map_sub_lt (hl.absVal_eval_lt) hlt
    rw [eval_mul, map_mul, hRdom] at hlt2
    have h3 : qAdicAbs x A B ≤ absVal (A.eval x) * qAdicAbs x A (B /ₘ A) := by
      rw [hj, qAdicDigit_succ hA, pow_succ]
      calc _ = absVal (A.eval x) *
            (absVal ((qAdicDigit A (B /ₘ A) j).eval x) * absVal (A.eval x) ^ j) := by ring
        _ ≤ _ := by gcongr
    exact lt_irrefl _ (h3.trans_lt hlt2)

/-- With `d = deg B / deg A`, the power `|A(x)|^d` is the truncated value of `B`, for a key link `A → B` of monic polynomials over `L`. The top digit is `1`, digits past `d` vanish, and a maximum at a digit below `d` is bounded by `|B(x) - A(x)^d|` through dominance for `B - A^d`, whose digits are those of `B` below `d`. -/
theorem absVal_pow_eq (hl : IsKeyLink L x A B) (hA : A.Monic) (hA1 : 0 < A.natDegree)
    (hB : B.Monic) (hAL : ∀ j, A.coeff j ∈ L) (hBL : ∀ j, B.coeff j ∈ L) :
    absVal (A.eval x) ^ (B.natDegree / A.natDegree) = qAdicAbs x A B := by
  have hB1 : 0 < B.natDegree := hl.natDegree_pos hA hA1 hB
  obtain ⟨d, hd⟩ := hl.natDegree_dvd
  have hdA : d * A.natDegree = B.natDegree := by rw [hd, mul_comm]
  rw [show B.natDegree / A.natDegree = d by rw [hd, Nat.mul_div_cancel_left _ hA1]]
  have htop := qAdicDigit_eq_one hA hA1 hB hdA
  have hle := absVal_digit_mul_le_qAdicAbs (x := x) hA hA1 B d
  rw [htop, eval_one, map_one, one_mul] at hle
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  obtain ⟨j, hj⟩ := exists_qAdicAbs_eq x A B
  rcases lt_trichotomy j d with hjd | rfl | hjd
  · have hS : B - A ^ d = ∑ t ∈ Finset.range d, qAdicDigit A B t * A ^ t := by
      have h := sum_qAdicDigit_add hA B d
      rw [divByMonic_pow_eq_one hA hB hdA, mul_one] at h
      linear_combination h
    have hSdig : qAdicDigit A (B - A ^ d) j = qAdicDigit A B j := by
      rw [hS, qAdicDigit_sum_mul_pow (d := qAdicDigit A B) hA
        (fun t _ => degree_modByMonic_lt _ hA)]
      simp [hjd]
    have hSdeg : (B - A ^ d).natDegree < B.natDegree := by
      by_cases hS0 : B - A ^ d = 0
      · rw [hS0, Polynomial.natDegree_zero]
        exact hB1
      · rw [← hdA, ← hA.natDegree_pow]
        exact natDegree_lt_natDegree hS0 (degree_sub_pow_lt hA hB hdA)
    have hSL : ∀ t, (B - A ^ d).coeff t ∈ L := fun t => by
      rw [coeff_sub]
      exact sub_mem (hBL t) (coeff_mem_of_lifts_algebraMap (pow_mem (lifts_algebraMap_of_coeff_mem hAL) d) t)
    have hle2 := absVal_digit_mul_le_qAdicAbs (x := x) hA hA1 (B - A ^ d) j
    rw [hSdig, ← hj, ← hl.absVal_eval_eq _ hSL hSdeg, eval_sub, eval_pow] at hle2
    exact lt_irrefl _ (hle2.trans_lt
      (absVal.map_sub_lt (hl.absVal_eval_lt) (by rwa [map_pow])))
  · rw [hj, htop, eval_one, map_one, one_mul] at hlt
    exact lt_irrefl _ hlt
  · have h0 : qAdicDigit A B j = 0 := qAdicDigit_eq_zero_of_lt hA (by rw [← hdA]; nlinarith)
    rw [hj, h0, eval_zero, map_zero, zero_mul] at hlt
    exact not_lt.2 zero_le hlt

end IsKeyLink

namespace IsKeyChain

variable {L : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ} {n : ℕ}
  {Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)}

/-- Every polynomial of a key chain has positive degree. -/
theorem natDegree_pos (hQ : IsKeyChain L x n Q) (i : Fin (n + 1)) : 0 < (Q i).natDegree := by
  induction i using Fin.induction with
  | zero => rw [hQ.natDegree_zero]; exact one_pos
  | succ i ih => exact (hQ.isKeyLink i).natDegree_pos (hQ.monic _) ih (hQ.monic _)

/-- The constant digit of `Q_{i+1}` along `Q_i` has the truncated value of `Q_{i+1}`. -/
theorem absVal_digit_zero_eq (hQ : IsKeyChain L x n Q) (i : Fin n) :
    absVal ((qAdicDigit (Q i.castSucc) (Q i.succ) 0).eval x) =
      qAdicAbs x (Q i.castSucc) (Q i.succ) :=
  (hQ.isKeyLink i).absVal_digit_zero_eq (hQ.monic _) (hQ.natDegree_pos _) (hQ.monic _)
    (hQ.coeff_mem _) (hQ.coeff_mem _)

/-- With `d = deg Q_{i+1} / deg Q_i`, the power `|Q_i(x)|^d` is the truncated value of `Q_{i+1}`. -/
theorem absVal_pow_eq (hQ : IsKeyChain L x n Q) (i : Fin n) :
    absVal ((Q i.castSucc).eval x) ^ ((Q i.succ).natDegree / (Q i.castSucc).natDegree) =
      qAdicAbs x (Q i.castSucc) (Q i.succ) :=
  (hQ.isKeyLink i).absVal_pow_eq (hQ.monic _) (hQ.natDegree_pos _) (hQ.monic _)
    (hQ.coeff_mem _) (hQ.coeff_mem _)

end IsKeyChain

end Singularity.Charts
