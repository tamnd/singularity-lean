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

## Choices

The expansion is defined over any field `F`; its properties need `0 < q`. The `q`-th root `b_0` of `a` is a parameter `b₀ ∈ Ω` with `b₀^q = a` in the uses; in characteristic `p` it is unique. Since `P_k = 0` for `k > deg ψ`, the maximum in the MacLane degree is taken over `k ≤ deg ψ`. Uniqueness of the expansion is not proved here.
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
