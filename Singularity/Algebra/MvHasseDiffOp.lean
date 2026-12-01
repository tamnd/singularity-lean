/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DifferentialOperator
import Singularity.Algebra.MvHasse

/-!
# The Hasse derivatives are differential operators

This file proves the last claim of Volume 1, Lemma 6.3.4 of the handbook. Let `k` be a ring and let `A = k[x_i : i ∈ σ]`. For each multi-index `β`, the Hasse derivative `∂^(β)` is a differential operator of order at most `|β|` on `A` over `k`. The set `σ` can be infinite.

The proof is an induction on `|β|`. The Leibniz rule `Singularity.Algebra.MvHasse.hasseDeriv_mul` gives `[∂^(β), a] = ∑ ∂^(γ)(a) ∂^(δ)`, where the sum is over the pairs `(γ, δ)` with `γ + δ = β` and `γ ≠ 0`. In each term `|δ| < |β|`.

## Main results

* `Singularity.Algebra.MvHasse.isDiffOp_hasseDeriv`: the operator `∂^(β)` on `k[x_i : i ∈ σ]` has order at most `|β|`.
* `Singularity.Algebra.isDiffOp_polynomial_hasseDeriv`: the operator `∂^(n)` on `k[x]` has order at most `n`.
-/

open Finset

namespace Singularity.Algebra

variable {k : Type*} [CommRing k]

namespace MvHasse

variable {σ : Type*}

/-- Volume 1, Lemma 6.3.4 of the handbook, the last claim. For each multi-index `β`, the Hasse derivative `∂^(β)` is a differential operator of order at most `|β|` on `k[x_i : i ∈ σ]` over `k`. Here `|β|` is `Finsupp.degree β`, the sum of the entries of `β`. -/
theorem isDiffOp_hasseDeriv (β : σ →₀ ℕ) :
    IsDiffOp (k := k) β.degree (hasseDeriv β : Module.End k (MvPolynomial σ k)) := by
  classical
  induction hn : β.degree using Nat.strong_induction_on generalizing β with
  | _ n ih =>
    rcases n with _ | n
    · rw [(Finsupp.degree_eq_zero_iff β).1 hn, hasseDeriv_zero]
      exact isDiffOp_one
    · intro a
      have hmem : ((0 : σ →₀ ℕ), β) ∈ antidiagonal β := mem_antidiagonal.2 (zero_add β)
      have hc : diffComm (hasseDeriv β : Module.End k (MvPolynomial σ k)) a =
          ∑ x ∈ (antidiagonal β).erase (0, β),
            LinearMap.mulLeft k (hasseDeriv x.1 a) * (hasseDeriv x.2 : Module.End k _) := by
        refine LinearMap.ext fun b => ?_
        rw [LinearMap.sum_apply]
        simp only [diffComm, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply]
        rw [hasseDeriv_mul, ← Finset.add_sum_erase _ _ hmem, hasseDeriv_zero_apply,
          add_sub_cancel_left]
      rw [hc]
      refine IsDiffOp.sum _ fun x hx => ?_
      obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      rw [mem_antidiagonal] at hx
      have h1 : x.1 ≠ 0 := by
        intro h
        apply hne
        refine Prod.ext h ?_
        rw [← hx, h, zero_add]
      have hdeg : x.1.degree + x.2.degree = n + 1 := by
        rw [← map_add, hx, hn]
      have hpos : x.1.degree ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
      exact ((ih x.2.degree (by omega) x.2 rfl).mulLeft_mul _).mono (by omega)

end MvHasse

/-- Volume 1, Lemma 6.3.4 of the handbook, the last claim in one variable. The Hasse derivative `∂^(n)` of Mathlib is a differential operator of order at most `n` on `k[x]` over `k`. -/
theorem isDiffOp_polynomial_hasseDeriv (n : ℕ) :
    IsDiffOp (k := k) n (Polynomial.hasseDeriv n : Module.End k (Polynomial k)) :=
  IsDiffOp.of_hasseSchmidt (k := k) (A := Polynomial k)
    (fun n => (Polynomial.hasseDeriv n : Module.End k (Polynomial k))) Polynomial.hasseDeriv_zero
    (fun n a b => by
      change Polynomial.hasseDeriv n (a * b) = _
      rw [Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;> rfl) n

end Singularity.Algebra
