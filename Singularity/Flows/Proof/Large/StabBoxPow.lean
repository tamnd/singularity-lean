/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.GaussPoint

/-!
# Independent boxes at a Gauss point

For route B of the stability step, let `s = (s_1, …, s_e)` be a Gauss point over a subfield `K'` of a valued field `Ω`,
and let `t ∈ Ω` be such that `1, t, …, t ^ (n - 1)` are linearly independent over `K'(s)`. For a finite set `D` of
exponents, the box of products `s ^ I t ^ k` with `I ∈ D` and `k < n` is linearly independent over `K'`.

At a Gauss point every coefficient of a polynomial `G` over `K'` is at most `|G(s)|`, so `G(s) = 0` forces `G = 0` and
the monomials `s ^ I` are independent over `K'`. A relation `∑ a_{I,k} s ^ I t ^ k = 0` regroups as
`∑_k G_k(s) t ^ k = 0` with `G_k = ∑_I a_{I,k} X ^ I`. Each `G_k(s)` lies in `K'(s)`, so the hypothesis on `t` gives
`G_k(s) = 0`, and then every `a_{I,k}` is `0`.

## Main results

* `Singularity.LargeField.Stab.aeval_boxPoly_eq_sum`: the value at `s` of `∑_{I ∈ D} c_I X ^ I` is `∑_I c_I s ^ I`.
* `Singularity.LargeField.Stab.linearIndependent_prod_pow_of_isGaussPoint`: the monomials at a Gauss point are linearly
  independent over `K'`.
* `Singularity.LargeField.Stab.linearIndependent_prod_pow_mul_pow`: the box `s ^ I t ^ k` is linearly independent over
  `K'`.
-/

open NNReal MvPolynomial

namespace Singularity.LargeField.Stab

variable {Ω : Type*} [Field Ω] {v : Valuation Ω ℝ≥0} {K' : Subfield Ω} {e n : ℕ} {s : Fin e → Ω} {t : Ω}

/-- The value at `s` of the polynomial `∑_{I ∈ D} c_I X ^ I` is `∑_{I ∈ D} c_I s ^ I`. -/
theorem aeval_boxPoly_eq_sum (s : Fin e → Ω) {D : Finset (Fin e →₀ ℕ)} (c : D → K') :
    aeval s (∑ I : D, monomial (I : Fin e →₀ ℕ) (c I)) =
      ∑ I : D, (c I : Ω) * ∏ i, s i ^ (I : Fin e →₀ ℕ) i := by
  simp only [map_sum, aeval_monomial, Finsupp.prod_pow]
  rfl

/-- **Monomials at a Gauss point.** If `s` is a Gauss point over `K'`, the monomials `s ^ I` are linearly independent
over `K'`: a polynomial `G` with `G(s) = 0` has every coefficient of absolute value at most `|G(s)| = 0`. -/
theorem linearIndependent_prod_pow_of_isGaussPoint (H : IsGaussPoint v K' s) :
    LinearIndependent K' fun I : Fin e →₀ ℕ => ∏ i, s i ^ I i := by
  rw [linearIndependent_iff']
  intro S g hg I hI
  have h := H (∑ J ∈ S, monomial J (g J)) I
  simp only [Algebra.smul_def] at hg
  simp only [map_sum, aeval_monomial, Finsupp.prod_pow, hg, coeff_sum, coeff_monomial, Finset.sum_ite_eq', hI,
    ite_true, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
  exact_mod_cast h

/-- **The box is independent.** If `s` is a Gauss point over `K'` and `1, t, …, t ^ (n - 1)` are linearly independent
over `K'(s)`, then the elements `s ^ I t ^ k` with `I ∈ D` and `k < n` are linearly independent over `K'`.

In the stability step the hypothesis on `t` comes from the primitive element: the minimal polynomial of `t` over the
closure of `K'(s)` has degree `n`, so the powers of `t` below `n` are independent over that closure, hence over
`K'(s)`. -/
theorem linearIndependent_prod_pow_mul_pow (H : IsGaussPoint v K' s)
    (ht : LinearIndependent (K' ⊔ Subfield.closure (Set.range s) : Subfield Ω) fun k : Fin n => t ^ (k : ℕ))
    (D : Finset (Fin e →₀ ℕ)) :
    LinearIndependent K' fun p : D × Fin n => (∏ i, s i ^ (p.1 : Fin e →₀ ℕ) i) * t ^ (p.2 : ℕ) := by
  classical
  set E : Subfield Ω := K' ⊔ Subfield.closure (Set.range s)
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  let G : Fin n → MvPolynomial (Fin e) K' := fun k => ∑ I : D, monomial (I : Fin e →₀ ℕ) (g (I, k))
  have hGE : ∀ k, aeval s (G k) ∈ E := fun k => by
    rw [aeval_boxPoly_eq_sum]
    refine E.sum_mem fun I _ => E.mul_mem (le_sup_left (a := K') (g (I, k)).2)
      (E.prod_mem fun i _ => E.pow_mem ?_ _)
    exact le_sup_right (a := K') (Subfield.subset_closure ⟨i, rfl⟩)
  have hsum : ∑ k, (⟨aeval s (G k), hGE k⟩ : E) • t ^ (k : ℕ) = 0 := by
    refine Eq.trans ?_ hg
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    show aeval s (G k) * t ^ (k : ℕ) = ∑ I : D, (g (I, k) : Ω) * ((∏ i, s i ^ (I : Fin e →₀ ℕ) i) * t ^ (k : ℕ))
    rw [aeval_boxPoly_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have h0 : aeval s (G p.2) = 0 := congrArg Subtype.val (Fintype.linearIndependent_iff.1 ht _ hsum p.2)
  rw [aeval_boxPoly_eq_sum] at h0
  exact Fintype.linearIndependent_iff.1
    ((linearIndependent_prod_pow_of_isGaussPoint H).comp _ Subtype.val_injective) (fun I => g (I, p.2)) h0 p.1

end Singularity.LargeField.Stab
