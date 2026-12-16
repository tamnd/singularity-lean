/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.MvPolynomial.Basic
import Singularity.Flows.Proof.Large.PowerSpan

/-!
# Power span families over a field with a finite `p`-spanning family

For the proof of Statement F (issue #1434). Let `κ` be a field of characteristic `p` and `w` a
finite family with `κ = ∑ⱼ wⱼ κ ^ p`. The field need not be perfect. For each `d` we build a
finite family `b` in `κ[X_1, …, X_e]` such that every polynomial `r` is `∑ᵢ bᵢ cᵢ ^ p ^ d` with
`deg cᵢ ≤ deg r / p ^ d`. This is the hypothesis on `b` in
`Singularity.LargeField.exists_denominator_totalDegree_le`. Over a perfect field the monomials of
`Large/PowerSpan.lean` give it; here every coefficient stays in `κ`.

## Main definitions

* `Singularity.LargeField.spanWeight`: the weight `∏ₖ w (I k) ^ p ^ k` of a word `I` in `J`.
* `Singularity.LargeField.powerSpanFamily`: the monomials `X ^ m` with every `m k < p ^ d`,
  with the weights of the words of length `d` as coefficients.

## Main results

* `Singularity.LargeField.exists_eq_sum_spanWeight_mul_pow`: every `x` is
  `∑_I spanWeight I * a_I ^ p ^ d` over the words `I` of length `d`.
* `Singularity.LargeField.exists_eq_sum_powerSpanFamily_mul_pow`: every polynomial `r` is
  `∑ᵢ bᵢ cᵢ ^ p ^ d` with `deg cᵢ ≤ deg r / p ^ d`.

## Proof

The weights come by induction on `d`. Write each `a_I` as `∑ⱼ wⱼ bⱼ ^ p` and raise it to the
power `p ^ d`, which is additive in characteristic `p`; the word `I` followed by `j` has weight
`spanWeight I * wⱼ ^ p ^ d`. For a monomial `a X ^ s`, split each exponent as
`s k = s k % p ^ d + p ^ d * (s k / p ^ d)`. Then `a X ^ s` is
`∑_I spanWeight I X ^ m (a_I X ^ t) ^ p ^ d` with `m` the remainders and `t` the quotients. A
polynomial is the sum of its monomials, and the power `p ^ d` of a sum is the sum of the powers,
so the coefficient polynomials add up.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity.LargeField

variable {κ : Type*} [Field κ] (p : ℕ) {J : Type*} [Fintype J] (w : J → κ)

/-- The weight `∏ₖ w (I k) ^ p ^ k` of a word `I` of length `d` in the letters `J`. -/
def spanWeight {d : ℕ} (I : Fin d → J) : κ :=
  ∏ k : Fin d, w (I k) ^ p ^ (k : ℕ)

omit [Fintype J] in
/-- Appending the letter `j` to a word of length `d` multiplies its weight by `w j ^ p ^ d`. -/
theorem spanWeight_snoc {d : ℕ} (I : Fin d → J) (j : J) :
    spanWeight p w (Fin.snoc I j : Fin (d + 1) → J) = spanWeight p w I * w j ^ p ^ d := by
  simp [spanWeight, Fin.prod_univ_castSucc]

/-- The power span family: for a word `I` of length `d` and exponents `m k < p ^ d`, the monomial
`spanWeight I * X ^ m` in `e` variables. -/
noncomputable def powerSpanFamily (d e : ℕ) (i : (Fin d → J) × (Fin e → Fin (p ^ d))) :
    MvPolynomial (Fin e) κ :=
  monomial (Finsupp.equivFunOnFinite.symm fun k => (i.2 k : ℕ)) (spanWeight p w i.1)

variable [Fact p.Prime] [CharP κ p]

/-- **Iterated span.** If every element of `κ` is `∑ⱼ wⱼ cⱼ ^ p`, then every element is
`∑_I spanWeight I * a_I ^ p ^ d`, the sum over the words `I` of length `d`. -/
theorem exists_eq_sum_spanWeight_mul_pow (hw : ∀ x : κ, ∃ c : J → κ, x = ∑ j, w j * c j ^ p)
    (d : ℕ) (x : κ) : ∃ a : (Fin d → J) → κ, x = ∑ I, spanWeight p w I * a I ^ p ^ d := by
  induction d with
  | zero => exact ⟨fun _ => x, by simp [spanWeight]⟩
  | succ d ih =>
    obtain ⟨a, ha⟩ := ih
    choose b hb using fun I => hw (a I)
    have hsnoc : ∀ (j : J) (I : Fin d → J), (Fin.snocEquiv fun _ => J) (j, I) = Fin.snoc I j :=
      fun _ _ => rfl
    refine ⟨fun I => b (Fin.init I) (I (Fin.last d)), ?_⟩
    rw [ha, ← (Fin.snocEquiv fun _ => J).sum_comp, Fintype.sum_prod_type_right]
    refine Fintype.sum_congr _ _ fun I => ?_
    rw [hb I, sum_pow_char_pow, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun j => ?_
    simp only [hsnoc, Fin.init_snoc, Fin.snoc_last, spanWeight_snoc]
    rw [mul_pow, ← pow_mul, ← pow_succ', mul_assoc]

/-- **One monomial.** Every monomial `a X ^ s` is `∑ᵢ bᵢ cᵢ ^ p ^ d` over the power span family
`b`, with every `cᵢ` of total degree at most `deg s / p ^ d`. -/
theorem exists_monomial_eq_sum_powerSpanFamily
    (hw : ∀ x : κ, ∃ c : J → κ, x = ∑ j, w j * c j ^ p) {e : ℕ} (d : ℕ) (s : Fin e →₀ ℕ)
    (a : κ) : ∃ c : (Fin d → J) × (Fin e → Fin (p ^ d)) → MvPolynomial (Fin e) κ,
      monomial s a = ∑ i, powerSpanFamily p w d e i * c i ^ p ^ d ∧
        ∀ i, (c i).totalDegree ≤ s.degree / p ^ d := by
  classical
  have hq : 0 < p ^ d := pow_pos (Fact.out : p.Prime).pos d
  let m : Fin e → Fin (p ^ d) := fun k => ⟨s k % p ^ d, Nat.mod_lt _ hq⟩
  let t : Fin e →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => s k / p ^ d
  obtain ⟨α, hα⟩ := exists_eq_sum_spanWeight_mul_pow p w hw d a
  have hs : Finsupp.equivFunOnFinite.symm (fun k => (m k : ℕ)) + p ^ d • t = s := by
    ext k
    simp [m, t, Nat.mod_add_div]
  refine ⟨fun i => if i.2 = m then monomial t (α i.1) else 0, ?_, fun i => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [powerSpanFamily, ite_pow, zero_pow hq.ne', mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, monomial_pow, monomial_mul_monomial, hs]
    rw [hα, map_sum]
  · dsimp only
    split_ifs
    · refine (totalDegree_monomial_le _ _).trans ((Nat.le_div_iff_mul_le hq).2 ?_)
      change t.degree * p ^ d ≤ s.degree
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => Nat.div_mul_le_self (s k) (p ^ d)
    · rw [totalDegree_zero]
      exact Nat.zero_le _

/-- **The power span family spans.** If every element of `κ` is `∑ⱼ wⱼ cⱼ ^ p`, then every
polynomial `r` in `e` variables is `∑ᵢ bᵢ cᵢ ^ p ^ d` over `b = powerSpanFamily p w d e`, with
every `cᵢ` of total degree at most `deg r / p ^ d`. This is the hypothesis `hb` of
`exists_denominator_totalDegree_le`. -/
theorem exists_eq_sum_powerSpanFamily_mul_pow
    (hw : ∀ x : κ, ∃ c : J → κ, x = ∑ j, w j * c j ^ p) {e : ℕ} (d : ℕ)
    (r : MvPolynomial (Fin e) κ) :
    ∃ c : (Fin d → J) × (Fin e → Fin (p ^ d)) → MvPolynomial (Fin e) κ,
      r = ∑ i, powerSpanFamily p w d e i * c i ^ p ^ d ∧
        ∀ i, (c i).totalDegree ≤ r.totalDegree / p ^ d := by
  choose c hc hcd using fun s : Fin e →₀ ℕ =>
    exists_monomial_eq_sum_powerSpanFamily p w hw d s (r.coeff s)
  refine ⟨fun i => ∑ s ∈ r.support, c s i, ?_, fun i => ?_⟩
  · conv_lhs => rw [r.as_sum]
    simp only [sum_pow_char_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => hc s
  · exact totalDegree_finsetSum_le fun s hs =>
      (hcd s i).trans (Nat.div_le_div_right (le_totalDegree hs))

end Singularity.LargeField
