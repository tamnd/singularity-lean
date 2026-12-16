/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting

/-!
# The q-adic expansion and the MacLane degree

Definition 16.3.1 of Volume 10 of the handbook. Let `a ∈ F` and `q = p^j`. A non-zero `ψ ∈ F[X]` has a unique `q`-adic expansion `ψ = ∑_k P_k (X^q - a)^k` with `deg P_k < q`: divide `ψ` by the monic `X^q - a` with remainder `P_0`, divide the quotient again, and so on. For `r > 0` and `b_0 = a^{1/q}`, the MacLane degree `m(ψ, a, r)` is the largest `k` that maximizes `|P_k(b_0)| r^{qk}`.

## Main definitions

* `qAdicQuotient a q n ψ`: the quotient after `n` divisions of `ψ` by `X^q - a`.
* `qAdicCoeff a q k ψ`: Definition 16.3.1, the coefficient `P_k` of the `q`-adic expansion of `ψ` at `a`.
* `macLaneDegree a q b₀ r ψ`: Definition 16.3.1, the MacLane degree `m(ψ, a, r)`.

## Main results

* `qAdicCoeff_degree_lt`: `deg P_k < q`.
* `eq_sum_qAdicCoeff`: the expansion `ψ = ∑_{k ≤ deg ψ} P_k (X^q - a)^k`.
* `qAdicCoeff_eq_of_eq_sum`: the expansion is unique.
* `qAdicCoeff_X_pow_sub_C`: the example after the definition, `X^q - a = (X^q - a)^1`. The MacLane degree `m(X^q - a, a, r) = 1` is `macLaneDegree_X_pow_sub_C` in `OneVariable/QAdicCount.lean`.

## Choices

The expansion is defined over any field `F`; its properties need `0 < q`. The `q`-th root `b_0` of `a` is a parameter `b₀ ∈ Ω` with `b₀^q = a` in the uses; in characteristic `p` it is unique. Since `P_k = 0` for `k > deg ψ`, the maximum in the MacLane degree is taken over `k ≤ deg ψ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

section Expansion

variable {F : Type*} [Field F] (a : F) (q : ℕ)

/-- The quotient after `n` divisions of `ψ` by `X^q - a`: `ψ`, then `ψ /ₘ (X^q - a)`, and so on. -/
noncomputable def qAdicQuotient (n : ℕ) (ψ : F[X]) : F[X] :=
  (fun f => f /ₘ (X ^ q - C a))^[n] ψ

/-- Definition 16.3.1, the coefficient `P_k` of the `q`-adic expansion `ψ = ∑_k P_k (X^q - a)^k` of `ψ` at `a`: the remainder of the `k`-th quotient on division by `X^q - a`. -/
noncomputable def qAdicCoeff (k : ℕ) (ψ : F[X]) : F[X] :=
  qAdicQuotient a q k ψ %ₘ (X ^ q - C a)

variable {a q}

theorem qAdicQuotient_succ (n : ℕ) (ψ : F[X]) :
    qAdicQuotient a q (n + 1) ψ = qAdicQuotient a q n ψ /ₘ (X ^ q - C a) :=
  Function.iterate_succ_apply' _ _ _

/-- Definition 16.3.1, the coefficients of the `q`-adic expansion have degree less than `q`. -/
theorem qAdicCoeff_degree_lt (hq : 0 < q) (k : ℕ) (ψ : F[X]) :
    (qAdicCoeff a q k ψ).degree < q := by
  have hm : (X ^ q - C a).Monic := monic_X_pow_sub_C a hq.ne'
  have := degree_modByMonic_lt (qAdicQuotient a q k ψ) hm
  rwa [degree_X_pow_sub_C hq] at this

/-- The partial expansion `ψ = ∑_{k < n} P_k (X^q - a)^k + (X^q - a)^n Q_n`, with `Q_n` the `n`-th quotient. -/
theorem eq_sum_qAdicCoeff_add (ψ : F[X]) (n : ℕ) :
    ψ = ∑ k ∈ Finset.range n, qAdicCoeff a q k ψ * (X ^ q - C a) ^ k +
      (X ^ q - C a) ^ n * qAdicQuotient a q n ψ := by
  induction n with
  | zero => simp [qAdicQuotient]
  | succ n ih =>
    rw [Finset.sum_range_succ, qAdicQuotient_succ]
    conv_lhs => rw [ih]
    have h := modByMonic_add_div (qAdicQuotient a q n ψ) (X ^ q - C a)
    unfold qAdicCoeff
    linear_combination (X ^ q - C a) ^ n * h.symm

/-- The degree of the `n`-th quotient is at most `deg ψ - n`. -/
theorem natDegree_qAdicQuotient_le (hq : 0 < q) (ψ : F[X]) (n : ℕ) :
    (qAdicQuotient a q n ψ).natDegree ≤ ψ.natDegree - n := by
  induction n with
  | zero => simp [qAdicQuotient]
  | succ n ih =>
    rw [qAdicQuotient_succ, natDegree_divByMonic _ (monic_X_pow_sub_C a hq.ne'), natDegree_X_pow_sub_C]
    omega

/-- The quotient vanishes after more than `deg ψ` divisions. -/
theorem qAdicQuotient_eq_zero (hq : 0 < q) (ψ : F[X]) {n : ℕ} (hn : ψ.natDegree < n) :
    qAdicQuotient a q n ψ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [show ψ.natDegree + m + 1 = (ψ.natDegree + m) + 1 by rfl, qAdicQuotient_succ,
    divByMonic_eq_zero_iff (monic_X_pow_sub_C a hq.ne'), degree_X_pow_sub_C hq]
  have h := natDegree_qAdicQuotient_le (a := a) hq ψ (ψ.natDegree + m)
  have h0 : (qAdicQuotient a q (ψ.natDegree + m) ψ).natDegree = 0 := by omega
  calc _ ≤ ((qAdicQuotient a q (ψ.natDegree + m) ψ).natDegree : WithBot ℕ) := degree_le_natDegree
    _ < q := by rw [h0]; exact_mod_cast hq

/-- Definition 16.3.1, the `q`-adic expansion `ψ = ∑_{k ≤ deg ψ} P_k (X^q - a)^k`. -/
theorem eq_sum_qAdicCoeff (hq : 0 < q) (ψ : F[X]) :
    ψ = ∑ k ∈ Finset.range (ψ.natDegree + 1), qAdicCoeff a q k ψ * (X ^ q - C a) ^ k := by
  conv_lhs => rw [eq_sum_qAdicCoeff_add (a := a) (q := q) ψ (ψ.natDegree + 1),
    qAdicQuotient_eq_zero (a := a) hq ψ (Nat.lt_succ_self _)]
  simp

theorem qAdicCoeff_succ (k : ℕ) (ψ : F[X]) :
    qAdicCoeff a q (k + 1) ψ = qAdicCoeff a q k (ψ /ₘ (X ^ q - C a)) := by
  rw [qAdicCoeff, qAdicCoeff, qAdicQuotient, qAdicQuotient, Function.iterate_succ_apply]

/-- Definition 16.3.1, uniqueness of the `q`-adic expansion: if `ψ = ∑_{k < n} Q_k (X^q - a)^k` with `deg Q_k < q` and `Q_k = 0` for `k ≥ n`, then `Q_k = P_k` for every `k`. -/
theorem qAdicCoeff_eq_of_eq_sum (hq : 0 < q) {Q : ℕ → F[X]} (hQ : ∀ k, (Q k).degree < q)
    {n : ℕ} (hn : ∀ k, n ≤ k → Q k = 0) {ψ : F[X]}
    (hψ : ψ = ∑ k ∈ Finset.range n, Q k * (X ^ q - C a) ^ k) (k : ℕ) :
    qAdicCoeff a q k ψ = Q k := by
  induction n generalizing ψ Q k with
  | zero =>
    rw [hψ, Finset.sum_range_zero, hn k k.zero_le, qAdicCoeff, qAdicQuotient,
      Function.iterate_fixed (f := fun f : F[X] => f /ₘ (X ^ q - C a)) (zero_divByMonic _) k,
      zero_modByMonic]
  | succ n ih =>
    have hdiv := div_modByMonic_unique (∑ i ∈ Finset.range n, Q (i + 1) * (X ^ q - C a) ^ i)
      (Q 0) (monic_X_pow_sub_C a hq.ne') (f := ψ) ⟨by
        rw [hψ, Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
        exact congrArg (· + Q 0) (Finset.sum_congr rfl fun i _ => by ring), by
        rw [degree_X_pow_sub_C hq]
        exact hQ 0⟩
    cases k with
    | zero => rw [qAdicCoeff, qAdicQuotient, Function.iterate_zero_apply, hdiv.2]
    | succ k =>
      rw [qAdicCoeff_succ, hdiv.1]
      exact ih (fun i => hQ (i + 1)) (fun i hi => hn (i + 1) (by omega)) rfl k

/-- Definition 16.3.1, the example after it: the `q`-adic expansion of `X^q - a` at `a` is `(X^q - a)^1`, so `P_1 = 1` and `P_k = 0` for `k ≠ 1`. -/
theorem qAdicCoeff_X_pow_sub_C (hq : 0 < q) (k : ℕ) :
    qAdicCoeff a q k (X ^ q - C a) = if k = 1 then 1 else 0 := by
  refine qAdicCoeff_eq_of_eq_sum hq (Q := fun i => if i = 1 then 1 else 0) (n := 2) (fun i => ?_)
    (fun i hi => ite_eq_right_iff.2 fun h => absurd h (by omega)) (by simp) k
  split_ifs
  · rw [degree_one]
    exact_mod_cast hq
  · rw [degree_zero]
    exact WithBot.bot_lt_coe q

end Expansion

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The term `|P_k(b_0)| r^{qk}` of Definition 16.3.1 that the MacLane degree maximizes. -/
noncomputable def macLaneWeight {F : IntermediateField k (HahnSeries ℝ κ)} (a : F) (q : ℕ)
    (b₀ : HahnSeries ℝ κ) (r : ℝ≥0) (ψ : Polynomial F) (k : ℕ) : ℝ≥0 :=
  Charts.absVal (aeval b₀ (qAdicCoeff a q k ψ)) * r ^ (q * k)

open scoped Classical in
/-- Definition 16.3.1, the MacLane degree `m(ψ, a, r)`: the largest index `k` that maximizes `|P_k(b_0)| r^{qk}`, where `ψ = ∑_k P_k (X^q - a)^k` is the `q`-adic expansion of `ψ` at `a` and `b₀` is the `q`-th root of `a` in `Ω`. -/
noncomputable def macLaneDegree {F : IntermediateField k (HahnSeries ℝ κ)} (a : F) (q : ℕ)
    (b₀ : HahnSeries ℝ κ) (r : ℝ≥0) (ψ : Polynomial F) : ℕ :=
  ((Finset.range (ψ.natDegree + 1)).filter fun k =>
    ∀ i ∈ Finset.range (ψ.natDegree + 1), macLaneWeight a q b₀ r ψ i ≤ macLaneWeight a q b₀ r ψ k).sup id

end Singularity.Monomialization
