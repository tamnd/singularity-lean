/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Singularity.Flows.Proof.Wound.SeparableClosureLift

/-!
# `p`-independent families are algebraically independent over perfect subfields

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input SEP-AI
of Route E. Let `K` be a field of characteristic `p` and `u` a finite family whose monomials
`u^α` with exponents below `p` are linearly independent over `K^p`. Then `u` is algebraically
independent over every perfect subfield `k₀` of `K`.

## Main results

* `Singularity.algebraicIndependent_of_linearIndependent_frobenius`: the statement above.

## The proof

Let `f(u) = 0` with `f` over `k₀`. Group the monomials `X^m` of `f` by the residues `α` of their
exponents modulo `p`, and write `m = p q + α`. Since `k₀` is perfect, each coefficient is a `p`-th
power, so `f = ∑_α X^α g_α^p`, where `g_α` collects the `p`-th roots of the coefficients at the
exponents `q`. Then `0 = f(u) = ∑_α u^α g_α(u)^p`, so every `g_α(u)` is `0`. The total degree of
`g_α` is at most that of `f` divided by `p`, so induction on the total degree gives `g_α = 0`, and
then `f = 0`.
-/

open MvPolynomial

noncomputable section

namespace Singularity

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]

/-- The digits of an exponent below `p`. -/
private def digit (p : ℕ) [Fact p.Prime] (m : ι →₀ ℕ) : ι → Fin p :=
  fun i => ⟨m i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

/-- The exponent divided by `p`. -/
private def quot (p : ℕ) (m : ι →₀ ℕ) : ι →₀ ℕ :=
  m.mapRange (· / p) (Nat.zero_div p)

private theorem quot_digit (m : ι →₀ ℕ) (i : ι) :
    p * quot p m i + (digit p m i : ℕ) = m i := by
  simp only [quot, digit, Finsupp.mapRange_apply]
  exact Nat.div_add_mod (m i) p

private theorem eq_of_quot_digit {m m' : ι →₀ ℕ} (hq : quot p m = quot p m')
    (hd : digit p m = digit p m') : m = m' := by
  ext i
  rw [← quot_digit (p := p) m i, ← quot_digit (p := p) m' i, hq, hd]

/-- **`p`-independence gives algebraic independence over a perfect subfield.** If the monomials
`u^α` with exponents below `p` are linearly independent over `K^p`, then `u` is algebraically
independent over every perfect subfield `k₀` of `K`. -/
theorem algebraicIndependent_of_linearIndependent_frobenius (k₀ : Subfield K)
    [PerfectRing k₀ p] {u : ι → K}
    (hu : LinearIndependent (frobenius K p).fieldRange
      (fun α : ι → Fin p => ∏ i, u i ^ (α i : ℕ))) :
    AlgebraicIndependent k₀ u := by
  classical
  have hp := (Fact.out : p.Prime)
  rw [algebraicIndependent_iff]
  intro f hf
  induction hd : f.totalDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
  let r : k₀ → k₀ := (frobeniusEquiv k₀ p).symm
  let g : (ι → Fin p) → MvPolynomial ι k₀ := fun α =>
    ∑ m ∈ f.support with digit p m = α, monomial (quot p m) (r (f.coeff m))
  -- The value of `f` is the sum of `u^α g_α(u)^p`.
  have hsum : aeval u f = ∑ α, (∏ i, u i ^ (α i : ℕ)) * aeval u (g α) ^ p := by
    have hterm : ∀ m : ι →₀ ℕ, (∏ i, u i ^ (digit p m i : ℕ)) *
        aeval u (monomial (quot p m) (r (f.coeff m))) ^ p = aeval u (monomial m (f.coeff m)) := by
      intro m
      simp only [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), mul_pow,
        ← map_pow]
      rw [show r (f.coeff m) ^ p = f.coeff m from (frobeniusEquiv k₀ p).apply_symm_apply _]
      rw [mul_left_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add, mul_comm (quot p m i) p, add_comm, quot_digit]
    conv_lhs => rw [f.as_sum, map_sum]
    rw [← Finset.sum_fiberwise f.support (digit p)]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [g, map_sum]
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← (Finset.mem_filter.1 hm).2, hterm]
  have hg : ∀ α, aeval u (g α) = 0 := fun α =>
    congrFun (eq_zero_of_sum_prod_mul_pow_eq_zero hu (fun α => aeval u (g α)) (hsum ▸ hf)) α
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · have hf0 := totalDegree_eq_zero_iff_eq_C.1 (hd.trans h0)
    rw [hf0, aeval_C, map_eq_zero] at hf
    rw [hf0, hf, map_zero]
  have hdeg : ∀ α, (g α).totalDegree < d := fun α => by
    refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
    refine lt_of_le_of_lt (Finset.sup_le fun m hm => ?_) (Nat.div_lt_self hpos hp.one_lt)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [← hd, Nat.le_div_iff_mul_le hp.pos]
    refine le_trans ?_ (le_totalDegree (Finset.mem_filter.1 hm).1)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      (mul_comm _ _).trans_le ((Nat.le_add_right _ _).trans_eq (quot_digit (p := p) m i))
  have hg0 : ∀ α, g α = 0 := fun α => ih _ (hdeg α) (g α) (hg α) rfl
  refine MvPolynomial.ext _ _ fun m => ?_
  show f.coeff m = 0
  by_contra hm
  have hc : (g (digit p m)).coeff (quot p m) = 0 := by
    rw [hg0 (digit p m)]
    rfl
  simp only [g, coeff_sum, coeff_monomial] at hc
  have hmem : m ∈ f.support.filter fun x => digit p x = digit p m :=
    Finset.mem_filter.2 ⟨mem_support_iff.2 hm, rfl⟩
  rw [Finset.sum_eq_single_of_mem m hmem fun m' hm' hne => ite_eq_right_iff.2 fun h =>
      (hne (eq_of_quot_digit h (Finset.mem_filter.1 hm').2)).elim, if_pos rfl] at hc
  exact hm ((frobeniusEquiv k₀ p).symm.map_eq_zero_iff.1 hc)

end Singularity
