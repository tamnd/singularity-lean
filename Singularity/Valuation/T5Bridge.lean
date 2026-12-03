/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.TranscendenceDefectTwo
import Singularity.Valuation.T1DominanceInputs

/-!
# The bridges of Target T5

This file is Level 1 of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678). It proves the boxes B1 to B5 of the plan. These are the bridges between the Lean statement `Singularity.PropertyMSecondLevel` of Part T5-R and the paper (Volume 9, Sections 3.57 to 3.59 of the handbook). The file `Singularity.Valuation.T5Assembly` uses them.

Let `k` be a field, let `F` be a field over `k` with a valuation subring `V` that contains `k`, and let `(x, t₁, t₂)` be the data of Part T5-R (`Singularity.IsRationalSecondLevel`). Let `K₀ = k(x)` and `E₁ = k(x, t₁)`. In multiplicative notation, a smaller value means that the element is nearer to `0`.

1. **Box B5, the values of `K₀`.** The nonzero constants have the value 1 (`valuation_algebraMap_eq_one`). The values of `x` are free, so the value of a polynomial in `x` is the largest value of its monomials (`IsValueIndependent.exists_valuation_aeval_eq`, the dominant monomial of `Singularity.exists_valuation_aeval_eq_dominant`). So `x` is algebraically independent over `k`, each nonzero element of `K₀` has the value of a Laurent monomial in `x`, and each element of `K₀` with the value 1 has the residue of a constant. The field `F` is immediate over `K₀`, so each nonzero element of `F` has the value of a Laurent monomial in `x` (`exists_valuation_eq_monomial`).
2. **Box B1, the function field.** The family `(x, t₁, t₂)` is algebraically independent over `k` by `AlgebraicIndependent.option_iff` (`algebraicIndependent`), and it generates `F`. So `F` is a function field (`isFunctionField`), and `trdeg_k F = m + 2` (`trdeg_eq`). The family stays independent if `t₁` and `t₂` are exchanged, so `t₂` is transcendental over `K₀` and `t₁` is transcendental over `k(x, t₂)` (`transcendental_adjoin_range`, `transcendental_swap`). The case `λ₁ = ∞` of `Singularity.Valuation.T5Assembly` uses these two facts.
3. **Box B3, the case `m = 0`.** If `m = 0`, then each nonzero element of `F` has the value 1 by step 1. So `V = F` is a field, and its Krull dimension is 0, not 1 (`not_isRationalSecondLevel_zero`). So `m > 0` (`pos_of_isRationalSecondLevel`).
4. **Box B4, the case `m = 1`.** If `m = 1`, then each nonzero value is a power `g ^ n` with `g < 1` and `n ∈ ℤ`. The values `v(t₂ - c)` for `c ∈ E₁` are bounded below by the finite distance `λ₂`. So the exponents are bounded above, and there is a best approximation of `t₂` in `E₁`. This is not possible, because `F` is immediate over `E₁`. So the data of Part T5-R do not hold for `m = 1` (`not_isRationalSecondLevel_one`): for `m = 1` both distances are infinite (Theorem 9.2.4 of Part 9 of the handbook), and Part T5-R has no case to prove in dimension 3. In particular the approximation type is not algebraic (`not_isAlgebraicApproximationType_one`).
5. **Box B2, the sequence of transcendental type.** A value group of rank 1 is archimedean (`mulArchimedean_valueGroup`). If the values `v(t - c)`, `c ∈ E`, have no smallest element, then there is a sequence `c n ∈ E` whose values `v(t - c n)` decrease strictly and are cofinal (`exists_strictAnti_cofinal`, the proof of `Singularity.ImmediateOver.exists_pseudoLimit`). If the approximation type is not algebraic, then for each `f ∈ E[X]` there is a ball around `t` on which `v(f(c))` is constant, and the sequence enters this ball. So the sequence is of transcendental type (`exists_isTranscendentalType`). For the data of Part T5-R the values `v(t₂ - c)` have no smallest element because `F/E₁` is immediate (`exists_valuation_sub_lt_of_isImmediateOver`), and `F = E₁(t₂)` (`adjoin_eq_top`). These are the hypotheses of Target T9 (`exists_isTranscendentalType_secondLevel`).

## Main definitions

* `HasTranscendentalApproximationType`: the approximation type of `t` over `E` is transcendental. The values `v(t - c)` have no smallest element, and the type is not algebraic.

## Main results

* `valuation_algebraMap_eq_one`, `IsValueIndependent.algebraicIndependent`, `IsValueIndependent.exists_valuation_aeval_eq`, `IsValueIndependent.exists_valuation_eq`, `IsValueIndependent.exists_valuation_sub_lt` and `exists_valuation_eq_monomial`: box B5.
* `algebraicIndependent`, `algebraicIndependent_swap`, `transcendental_adjoin_range`, `transcendental_swap`, `isFunctionField` and `trdeg_eq`: box B1.
* `exists_strictAnti_cofinal`, `exists_isTranscendentalType`, `exists_valuation_sub_lt_of_isImmediateOver`, `hasTranscendentalApproximationType_secondLevel`, `adjoin_eq_top` and `exists_isTranscendentalType_secondLevel`: box B2.
* `not_isRationalSecondLevel_zero` and `pos_of_isRationalSecondLevel`: box B3.
* `not_isRationalSecondLevel_one` and `not_isAlgebraicApproximationType_one`: box B4.
* `mulArchimedean_valueGroup`: the value group of a valuation ring of Krull dimension 1 is archimedean.

## The choices

* The box B5 of the plan asks that the value group of `K₀` is generated by the values of `x`, that the residue field of `K₀` is `k`, and that the value of a Laurent polynomial is the least value of its terms in additive notation. The file proves the value group statement as `IsValueIndependent.exists_valuation_eq`, the residue field statement as `IsValueIndependent.exists_valuation_sub_lt`, and the statement on the terms for polynomials as `IsValueIndependent.exists_valuation_aeval_eq`. A Laurent polynomial is a polynomial times a Laurent monomial, so the polynomial case is enough.
* Box B2 of the plan asks for the hypothesis that the values `v(t - c)` have no largest element in additive notation. The file states it as `∀ c₀ ∈ E, ∃ c ∈ E, v(t - c) < v(t - c₀)`, the first conjunct of `Singularity.IsAlgebraicApproximationType`. The handbook calls the approximation type transcendental if this holds and the type is not algebraic (Volume 9, Definition 3.58.2). This is `HasTranscendentalApproximationType`. The name `Singularity.IsTranscendentalApproximationType` is in use in the library for the elements of a henselization in Target T1.
* The sequence of box B2 is indexed by `ℕ`, as in `Singularity.IsTranscendentalType` and `Singularity.PropertyMPseudoLimitStep`. A value group of rank 1 embeds in the real numbers, so a strictly decreasing sequence of values that comes near the infimum of the values is cofinal.
* Box B3 does not use that `k` is algebraically closed. The proof shows that `V` is a field.
* Box B4 of the plan asks that `m = 1` and a finite distance exclude the algebraic type. The file proves more: the data of Part T5-R, which include `λ₂ < ∞`, do not hold for `m = 1`. The proof does not use the rank of `V` or that `k` is algebraically closed.

## What is not proved

* Target T5 is not proved. The file proves only the bridges B1 to B5.
* Box B2 does not prove the converse: a sequence of transcendental type that is cofinal does not give the negation of the algebraic type in this file.

## References

* The handbook, Volume 9, Definition 3.58.2 and Lemma 3.58.4 (approximation types and the sequences of transcendental type), Lemma 3.57.3 and Proposition 3.59.24 (the case of a discrete value group), and the text before Theorem 3.52.13 (the values of `k(x)`).
* The handbook, Part 9, Theorem 9.2.4 (the case `m = 1`).
* The plan of Target T5 (issue #678), Part 3.1 (boxes B1 to B4) and Part 4, box B5.
-/

open IntermediateField
open scoped NNReal

namespace Singularity

namespace T5Bridge

universe u

/-! ### The vocabulary -/

section Vocabulary

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **An approximation type of transcendental type** (Volume 9, Definition 3.58.2 of the handbook). The values `v(t - c)` for `c ∈ E` have no smallest element in multiplicative notation, and the approximation type of `t` over `E` is not algebraic. -/
def HasTranscendentalApproximationType (V : ValuationSubring F) (E : IntermediateField k F)
    (t : F) : Prop :=
  (∀ c₀ : E, ∃ c : E, V.valuation (t - (c : F)) < V.valuation (t - (c₀ : F))) ∧
    ¬ IsAlgebraicApproximationType V E t

end Vocabulary

/-! ### The values of `k(x)` (box B5) -/

section Values

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- **The constants have the value 1.** If `V` contains `k`, then each nonzero element of `k` is a unit of `V`, so its value is 1. -/
theorem valuation_algebraMap_eq_one (hk : ∀ a : k, algebraMap k F a ∈ V) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k F c) = 1 := by
  have h0 : 0 < V.valuation (algebraMap k F c) :=
    zero_lt_iff.2 ((V.valuation.ne_zero_iff).2 ((map_ne_zero (algebraMap k F)).2 hc))
  have h1 : V.valuation (algebraMap k F c) ≤ 1 := (V.valuation_le_one_iff _).2 (hk c)
  have h2 : V.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.valuation_le_one_iff _).2 (hk c⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

variable {m : ℕ} {x : Fin m → F}

/-- Distinct monomials have distinct values. -/
theorem IsValueIndependent.eq_of_valuation_eq (hx : IsValueIndependent V x) {d d' : Fin m →₀ ℕ}
    (h : V.valuation (laurentMonomial x fun i => (d i : ℤ)) =
      V.valuation (laurentMonomial x fun i => (d' i : ℤ))) : d = d' := by
  have h0 : V.valuation (laurentMonomial x fun i => (d' i : ℤ)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero hx.1 _)
  have h1 : V.valuation (laurentMonomial x ((fun i => (d i : ℤ)) - fun i => (d' i : ℤ))) = 1 := by
    rw [laurentMonomial_sub hx.1, map_div₀]
    exact (div_eq_one_iff_eq h0).2 h
  have h2 := hx.2 _ h1
  ext i
  have h3 := congrFun h2 i
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h3
  exact_mod_cast h3

/-- **The dominant monomial** (box B5, the value of a polynomial). Let `V` contain `k`, and let the values of `x` be free. Then each polynomial `f ≠ 0` has a monomial `x ^ d` of largest value, and `f(x)` has the value of `x ^ d`. In additive notation the value of `f(x)` is the least value of its terms. -/
theorem IsValueIndependent.exists_valuation_aeval_eq (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hx : IsValueIndependent V x) {f : MvPolynomial (Fin m) k} (hf : f ≠ 0) :
    ∃ d ∈ f.support, (∀ d' ∈ f.support,
        V.valuation (laurentMonomial x fun i => (d' i : ℤ)) ≤
          V.valuation (laurentMonomial x fun i => (d i : ℤ))) ∧
      V.valuation (MvPolynomial.aeval x f) = V.valuation (laurentMonomial x fun i => (d i : ℤ)) :=
  exists_valuation_aeval_eq_dominant V hx.1 (fun _ hc => valuation_algebraMap_eq_one hk hc) hx.2 hf

/-- **Independent values give independent elements** (box B5). If `V` contains `k` and the values of `x` are free, then `x` is algebraically independent over `k`. -/
theorem IsValueIndependent.algebraicIndependent (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hx : IsValueIndependent V x) : AlgebraicIndependent k x :=
  T1DominanceInputs.algebraicIndependent_of_hasFreeValues
    (fun _ hc => valuation_algebraMap_eq_one hk hc) hx.1 hx.2

/-- **The value group of `k(x)`** (box B5). If `V` contains `k` and the values of `x` are free, then each nonzero element of `k(x)` has the value of a Laurent monomial in `x`. -/
theorem IsValueIndependent.exists_valuation_eq (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hx : IsValueIndependent V x) {c : F} (hc : c ∈ adjoin k (Set.range x)) (hc0 : c ≠ 0) :
    ∃ n : Fin m → ℤ, V.valuation c = V.valuation (∏ i, x i ^ n i) :=
  T1DominanceInputs.exists_valuation_eq_laurentMonomial_of_mem_adjoin
    (fun _ hc => valuation_algebraMap_eq_one hk hc) hx.1 hx.2 hc hc0

/-- **The residue field of `k(x)`** (box B5). If `V` contains `k` and the values of `x` are free, then each element `c` of `k(x)` with `v c = 1` has a constant `a ∈ k` with `v(c - a) < 1`. So the residue field of `k(x)` is the image of `k`.

The proof writes `c = P(x) / Q(x)`. The dominant monomials of `P` and `Q` have the same value, so they are the same monomial `x ^ d`. Let `a` be the quotient of the coefficients of `x ^ d` in `P` and `Q`. The polynomial `P - a Q` has no term in `x ^ d`, so its dominant monomial has a smaller value than `x ^ d`. -/
theorem IsValueIndependent.exists_valuation_sub_lt (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hx : IsValueIndependent V x) {c : F} (hc : c ∈ adjoin k (Set.range x))
    (hc1 : V.valuation c = 1) : ∃ a : k, V.valuation (c - algebraMap k F a) < 1 := by
  classical
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff k x c).1 hc
  have hQ0 : MvPolynomial.aeval x Q ≠ 0 := by
    intro h0
    rw [h0, div_zero, map_zero] at hc1
    exact zero_ne_one hc1
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hQ0 (map_zero _)
  have hP : P ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div, map_zero] at hc1
    exact zero_ne_one hc1
  obtain ⟨d, -, hdle, hd⟩ := IsValueIndependent.exists_valuation_aeval_eq hk hx hP
  obtain ⟨e, heQ, hele, he⟩ := IsValueIndependent.exists_valuation_aeval_eq hk hx hQ
  have hQv : V.valuation (MvPolynomial.aeval x Q) ≠ 0 := (Valuation.ne_zero_iff _).2 hQ0
  have hPQ : V.valuation (MvPolynomial.aeval x P) = V.valuation (MvPolynomial.aeval x Q) := by
    rw [map_div₀, div_eq_one_iff_eq hQv] at hc1
    exact hc1
  have hde : d = e := IsValueIndependent.eq_of_valuation_eq hx (hd.symm.trans (hPQ.trans he))
  subst hde
  have hQd : Q.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 heQ
  refine ⟨P.coeff d / Q.coeff d, ?_⟩
  set R : MvPolynomial (Fin m) k := P - MvPolynomial.C (P.coeff d / Q.coeff d) * Q with hR
  have hrw : MvPolynomial.aeval x P / MvPolynomial.aeval x Q -
      algebraMap k F (P.coeff d / Q.coeff d) = MvPolynomial.aeval x R / MvPolynomial.aeval x Q := by
    rw [hR, map_sub, map_mul, MvPolynomial.aeval_C, sub_div, mul_div_cancel_right₀ _ hQ0]
  rw [hrw]
  by_cases hR0 : R = 0
  · rw [hR0, map_zero, zero_div, map_zero]
    exact zero_lt_one
  obtain ⟨d', hd'R, -, hd'⟩ := IsValueIndependent.exists_valuation_aeval_eq hk hx hR0
  have hcoeff : R.coeff d' = P.coeff d' - P.coeff d / Q.coeff d * Q.coeff d' := by
    rw [hR, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
  have hd'ne : d' ≠ d := by
    rintro rfl
    rw [MvPolynomial.mem_support_iff, hcoeff, div_mul_cancel₀ _ hQd, sub_self] at hd'R
    exact hd'R rfl
  have hle : V.valuation (laurentMonomial x fun i => (d' i : ℤ)) ≤
      V.valuation (laurentMonomial x fun i => (d i : ℤ)) := by
    by_cases hP' : d' ∈ P.support
    · exact hdle d' hP'
    by_cases hQ' : d' ∈ Q.support
    · exact hele d' hQ'
    rw [MvPolynomial.mem_support_iff, hcoeff, MvPolynomial.notMem_support_iff.1 hP',
      MvPolynomial.notMem_support_iff.1 hQ', mul_zero, sub_zero] at hd'R
    exact absurd rfl hd'R
  have hlt := lt_of_le_of_ne hle fun h => hd'ne (IsValueIndependent.eq_of_valuation_eq hx h)
  have h0 : 0 < V.valuation (laurentMonomial x fun i => (d i : ℤ)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (laurentMonomial_ne_zero hx.1 _))
  rw [map_div₀, hd', he]
  exact (div_lt_one₀ h0).2 hlt

variable {t₁ t₂ : F}

/-- **The value group of `F`** (box B5). In the data of Part T5-R, each nonzero element of `F` has the value of a Laurent monomial in `x`, because `F` is immediate over `k(x, t₁)` and `k(x, t₁)` is immediate over `k(x)`. -/
theorem exists_valuation_eq_monomial (hk : ∀ a : k, algebraMap k F a ∈ V)
    (h : IsRationalSecondLevel k V x t₁ t₂) {z : F} (hz : z ≠ 0) :
    ∃ n : Fin m → ℤ, V.valuation z = V.valuation (∏ i, x i ^ n i) := by
  obtain ⟨c, hc, hzc⟩ := h.2.2.2.1.1 z IntermediateField.mem_top
  obtain ⟨c', hc', hcc'⟩ := h.2.1.1 c hc
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hcc'
    rw [hcc', Valuation.zero_iff] at hzc
    exact hz hzc
  obtain ⟨n, hn⟩ := IsValueIndependent.exists_valuation_eq hk h.1 hc' hc'0
  exact ⟨n, hzc.trans (hcc'.trans hn)⟩

end Values

/-! ### The function field (box B1) -/

section FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The field `F` is a function field** (box B1). In the data of Part T5-R, the field `F` is generated over `k` by the finite set `{x₁, ..., xₘ, t₁, t₂}`. -/
theorem isFunctionField (h : IsRationalSecondLevel k V x t₁ t₂) : IsFunctionField k F := by
  classical
  refine ⟨insert t₂ (insert t₁ (Finset.univ.image x)), ?_⟩
  rw [← h.2.2.2.2.2.2]
  congr 1
  simp [Set.image_univ]

/-- **The family `(x, t₁, t₂)` is algebraically independent** (box B1). In the data of Part T5-R, the family `(t₂, t₁, x₁, ..., xₘ)`, indexed by `Option (Option (Fin m))`, is algebraically independent over `k`. -/
theorem algebraicIndependent (hk : ∀ a : k, algebraMap k F a ∈ V)
    (h : IsRationalSecondLevel k V x t₁ t₂) :
    AlgebraicIndependent k fun o : Option (Option (Fin m)) => o.elim t₂ fun o' => o'.elim t₁ x := by
  have hx : AlgebraicIndependent k x := IsValueIndependent.algebraicIndependent hk h.1
  have h1 : AlgebraicIndependent k fun o : Option (Fin m) => o.elim t₁ x := by
    refine AlgebraicIndependent.option_iff.2 ⟨hx, ?_⟩
    exact Transcendental.of_tower_top_of_subalgebra_le
      (IntermediateField.algebra_adjoin_le_adjoin k _) h.2.2.1
  refine AlgebraicIndependent.option_iff.2 ⟨h1, ?_⟩
  rw [Option.range_elim t₁ x]
  exact Transcendental.of_tower_top_of_subalgebra_le
    (IntermediateField.algebra_adjoin_le_adjoin k _) h.2.2.2.2.1

/-- **The family `(x, t₂, t₁)` is algebraically independent** (box B1). The same family as in `algebraicIndependent`, with `t₁` and `t₂` exchanged. -/
theorem algebraicIndependent_swap (hk : ∀ a : k, algebraMap k F a ∈ V)
    (h : IsRationalSecondLevel k V x t₁ t₂) :
    AlgebraicIndependent k fun o : Option (Option (Fin m)) => o.elim t₁ fun o' => o'.elim t₂ x := by
  have heq : (fun o : Option (Option (Fin m)) => o.elim t₁ fun o' => o'.elim t₂ x) =
      (fun o : Option (Option (Fin m)) => o.elim t₂ fun o' => o'.elim t₁ x) ∘
        Equiv.swap none (some none) := by
    funext o
    rcases o with _ | (_ | i)
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
  rw [heq]
  exact (algebraicIndependent hk h).comp _ (Equiv.injective _)

/-- **The element `t₂` is transcendental over `K₀`** (box B1). In the data of Part T5-R, `t₂` is transcendental over `k(x)`. -/
theorem transcendental_adjoin_range (hk : ∀ a : k, algebraMap k F a ∈ V)
    (h : IsRationalSecondLevel k V x t₁ t₂) : Transcendental (adjoin k (Set.range x)) t₂ := by
  have hw := (AlgebraicIndependent.option_iff.1 (algebraicIndependent_swap hk h)).1
  rw [IntermediateField.transcendental_adjoin_iff]
  exact (AlgebraicIndependent.option_iff.1 hw).2

/-- **The element `t₁` is transcendental over `k(x, t₂)`** (box B1). In the data of Part T5-R, the roles of `t₁` and `t₂` in the transcendence basis can be exchanged. -/
theorem transcendental_swap (hk : ∀ a : k, algebraMap k F a ∈ V)
    (h : IsRationalSecondLevel k V x t₁ t₂) :
    Transcendental (adjoin k (insert t₂ (Set.range x))) t₁ := by
  rw [IntermediateField.transcendental_adjoin_iff, ← Option.range_elim t₂ x]
  exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_swap hk h)).2

/-- **The transcendence degree** (box B1). In the data of Part T5-R, the family `(x, t₁, t₂)` is a transcendence basis of `F` over `k`, so `trdeg_k F = m + 2`. -/
theorem trdeg_eq (hk : ∀ a : k, algebraMap k F a ∈ V) (h : IsRationalSecondLevel k V x t₁ t₂) :
    Algebra.trdeg k F = (m + 2 : ℕ) := by
  classical
  have h2 := algebraicIndependent hk h
  have hr2 : Set.range (fun o : Option (Option (Fin m)) => o.elim t₂ fun o' => o'.elim t₁ x) =
      insert t₂ (insert t₁ (Set.range x)) := by
    rw [Option.range_elim, Option.range_elim]
  have hb : IsTranscendenceBasis k
      (fun o : Option (Option (Fin m)) => o.elim t₂ fun o' => o'.elim t₁ x) := by
    rw [h2.isTranscendenceBasis_iff_isAlgebraic, hr2,
      ← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun z => ?_⟩
    have hz : z ∈ adjoin k (insert t₂ (insert t₁ (Set.range x))) :=
      h.2.2.2.2.2.2 ▸ IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : adjoin k (insert t₂ (insert t₁ (Set.range x))))
  have hc := hb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.lift_uzero, Cardinal.mk_option, Cardinal.mk_fin] at hc
  rw [← hc]
  simp only [Cardinal.lift_add, Cardinal.lift_natCast, Cardinal.lift_one]
  push_cast
  ring

end FunctionField

/-! ### The case `m = 0` (box B3) -/

section Zero

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- **The case `m = 0` is empty** (box B3). If `m = 0`, then the data of Part T5-R give the value 1 to each nonzero element of `F`. So `V = F` is a field, and its Krull dimension is 0. So the data of Part T5-R and `ringKrullDim V = 1` do not hold together. -/
theorem not_isRationalSecondLevel_zero (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (x : Fin 0 → F) (t₁ t₂ : F) :
    ¬ IsRationalSecondLevel k V x t₁ t₂ := by
  intro h
  have h1 : ∀ z : F, z ≠ 0 → V.valuation z = 1 := by
    intro z hz
    obtain ⟨n, hn⟩ := exists_valuation_eq_monomial hk h hz
    simpa using hn
  have hfield : IsField V := by
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
    have ha' : (a : F) ≠ 0 := fun h0 => ha (Subtype.ext h0)
    refine ⟨⟨(a : F)⁻¹, (V.valuation_le_one_iff _).1 (h1 _ (inv_ne_zero ha')).le⟩, ?_⟩
    apply Subtype.ext
    show (a : F) * (a : F)⁻¹ = 1
    exact mul_inv_cancel₀ ha'
  have h0 := ringKrullDim_eq_zero_of_isField hfield
  rw [hV] at h0
  exact one_ne_zero h0

/-- **The number of monomials is positive** (box B3). The data of Part T5-R and `ringKrullDim V = 1` give `m > 0`. -/
theorem pos_of_isRationalSecondLevel (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (h : IsRationalSecondLevel k V x t₁ t₂) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact absurd h (not_isRationalSecondLevel_zero hk hV x t₁ t₂)
  · exact hm

end Zero

/-! ### The value group of rank 1 -/

section Archimedean

variable {F : Type*} [Field F] {V : ValuationSubring F}

/-- **A valuation ring of dimension 1 has an archimedean value group.** If `ringKrullDim V = 1`, then for each value `γ` and each value `g > 1` there is `n` with `γ ≤ g ^ n`. -/
theorem mulArchimedean_valueGroup (hV : ringKrullDim V = 1) : MulArchimedean V.ValueGroup := by
  refine ⟨fun γ g hg => ?_⟩
  obtain ⟨a, rfl⟩ := V.valuation_surjective γ
  obtain ⟨b, rfl⟩ := V.valuation_surjective g
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by simp⟩
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hg
  have hb' : V.valuation b⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hg
  obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV hb' (inv_ne_zero ha)
  refine ⟨n, ?_⟩
  rw [map_inv₀, map_inv₀, inv_pow] at hn
  have ha0 : 0 < V.valuation a := zero_lt_iff.2 ((V.valuation.ne_zero_iff).2 ha)
  have hbn : 0 < V.valuation b ^ n := pow_pos (zero_lt_one.trans hg) n
  exact ((inv_lt_inv₀ hbn ha0).1 hn).le

end Archimedean

/-! ### The sequence of transcendental type (box B2) -/

section Sequence

variable {F : Type*} [Field F] {V : ValuationSubring F} {t : F}

/-- **A cofinal sequence** (Volume 9, Lemma 3.58.4, part 2 of the handbook, the choice of the sequence). Let the value group be archimedean, and let the values `v(t - a)` for `a ∈ K` have no smallest element. Then there is a sequence `c n ∈ K` such that the values `v(t - c n)` decrease strictly and are cofinal in the values `v(t - a)`. The proof is the proof of `Singularity.ImmediateOver.exists_pseudoLimit`, with the hypothesis on the smallest element in place of the immediacy. -/
theorem exists_strictAnti_cofinal [MulArchimedean V.ValueGroup] {K : Type*} [Field K]
    [Algebra K F]
    (hbest : ∀ a : K, ∃ a' : K,
      V.valuation (t - algebraMap K F a') < V.valuation (t - algebraMap K F a)) :
    ∃ c : ℕ → K, StrictAnti (fun n => V.valuation (t - algebraMap K F (c n))) ∧
      ∀ a : K, ∃ n, V.valuation (t - algebraMap K F (c n)) < V.valuation (t - algebraMap K F a) := by
  obtain ⟨φ, hφ⟩ := exists_strictMono_nnreal V.ValueGroup
  set S := Set.range fun a : K => V.valuation (t - algebraMap K F a)
  have hS : S.Nonempty := ⟨_, 0, rfl⟩
  have hmin : ∀ s ∈ S, ∃ s' ∈ S, s' < s := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨a', h⟩ := hbest a
    exact ⟨_, ⟨a', rfl⟩, h⟩
  have hd : ∀ n : ℕ, ∃ a : K,
      φ (V.valuation (t - algebraMap K F a)) < realEndpoint φ S + 1 / ((n : ℝ≥0) + 1) := by
    intro n
    have hlt : sInf (φ '' S) < realEndpoint φ S + 1 / ((n : ℝ≥0) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hS.image φ) hlt
    exact ⟨a, h⟩
  choose d hd using hd
  obtain ⟨c, hc, hcd⟩ := exists_strictAnti_le (fun a : K => V.valuation (t - algebraMap K F a))
    hbest d
  refine ⟨c, hc, fun a => ?_⟩
  have he : realEndpoint φ S < φ (V.valuation (t - algebraMap K F a)) :=
    realEndpoint_lt hφ hmin ⟨a, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt he)
  have hdn : φ (V.valuation (t - algebraMap K F (d n))) <
      φ (V.valuation (t - algebraMap K F a)) :=
    (hd n).trans (lt_tsub_iff_left.mp hn)
  exact ⟨n + 1, (hc (Nat.lt_succ_self n)).trans_le ((hcd n).trans (hφ.lt_iff_lt.mp hdn).le)⟩

variable {k : Type*} [Field k] [Algebra k F]

/-- **The sequence of transcendental type** (box B2, Volume 9, Lemma 3.58.4, part 2 of the handbook). Let the value group be archimedean, and let the approximation type of `t` over `E` be transcendental. Then there is a sequence `c n ∈ E` such that `c` is a pseudo Cauchy sequence with the limit `t`, the values `v(t - c n)` decrease strictly and are cofinal in the values `v(t - a)`, and `c` is of transcendental type.

For `f ∈ E[X]`, the negation of the algebraic type gives `c₀ ∈ E` such that `v(f(c))` is constant on the ball `v(t - c) ≤ v(t - c₀)`. The sequence enters this ball, so `v(f(c n))` is constant from some index on. -/
theorem exists_isTranscendentalType {E : IntermediateField k F} [MulArchimedean V.ValueGroup]
    (ht : HasTranscendentalApproximationType V E t) :
    ∃ c : ℕ → E, IsPseudoCauchySeq V (fun n => algebraMap E F (c n)) ∧
      IsPseudoLimit V (fun n => algebraMap E F (c n)) t ∧
      StrictAnti (fun n => V.valuation (t - algebraMap E F (c n))) ∧
      (∀ a : E, ∃ n, V.valuation (t - algebraMap E F (c n)) < V.valuation (t - algebraMap E F a)) ∧
      IsTranscendentalType V c := by
  obtain ⟨hbest, hnot⟩ := ht
  obtain ⟨c, hc, hcof⟩ := exists_strictAnti_cofinal (K := E) hbest
  refine ⟨c, isPseudoCauchySeq_of_strictAnti hc, isPseudoLimit_of_strictAnti hc, hc, hcof,
    fun f => ?_⟩
  have hball : ∃ c₀ : E, ∀ c c' : E, V.valuation (t - (c : F)) ≤ V.valuation (t - (c₀ : F)) →
      V.valuation (t - (c' : F)) ≤ V.valuation (t - (c₀ : F)) →
        V.valuation ((f.eval c : E) : F) = V.valuation ((f.eval c' : E) : F) := by
    by_contra hno
    push Not at hno
    exact hnot ⟨hbest, f, hno⟩
  obtain ⟨c₀, hc₀⟩ := hball
  obtain ⟨N, hN⟩ := hcof c₀
  exact ⟨N, fun n hn => hc₀ _ _ ((hc.antitone hn).trans hN.le) hN.le⟩

/-- **No best approximation in an immediate extension.** Let `F` be immediate over `E`, and let `t ∉ E`. Then for each `c₀ ∈ E` there is `c ∈ E` with `v(t - c) < v(t - c₀)`. Take `d ∈ E` with `v d = v(t - c₀)`, and take `e ∈ E` with the residue of `(t - c₀) / d`. Then `c = c₀ + d e` is nearer to `t`. -/
theorem exists_valuation_sub_lt_of_isImmediateOver {E : IntermediateField k F}
    (hL : IsImmediateOver V E ⊤) (htE : t ∉ E) (c₀ : E) :
    ∃ c : E, V.valuation (t - (c : F)) < V.valuation (t - (c₀ : F)) := by
  have hz : t - (c₀ : F) ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    exact htE (h0 ▸ c₀.2)
  obtain ⟨d, hdE, hd⟩ := hL.1 (t - c₀) IntermediateField.mem_top
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.zero_iff] at hd
    exact hz hd
  have hw : V.valuation ((t - c₀) / d) = 1 := by
    rw [map_div₀, hd, div_self ((Valuation.ne_zero_iff _).2 hd0)]
  obtain ⟨e, heE, he⟩ := hL.2 _ IntermediateField.mem_top hw
  refine ⟨⟨c₀ + d * e, add_mem c₀.2 (mul_mem hdE heE)⟩, ?_⟩
  have hrw : t - ((c₀ : F) + d * e) = d * ((t - c₀) / d - e) := by
    rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hd0]
    ring
  show V.valuation (t - ((c₀ : F) + d * e)) < _
  rw [hrw, map_mul, ← hd]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)) he

variable {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}

/-- In the data of Part T5-R, the element `t₂` is not in `k(x, t₁)`. -/
theorem not_mem_secondLevel (h : IsRationalSecondLevel k V x t₁ t₂) :
    t₂ ∉ adjoin k (insert t₁ (Set.range x)) := fun ht =>
  h.2.2.2.2.1 (isAlgebraic_algebraMap (⟨t₂, ht⟩ : adjoin k (insert t₁ (Set.range x))))

/-- **The second level is generated by `t₂`.** In the data of Part T5-R, `F = E₁(t₂)` with `E₁ = k(x, t₁)`. This is the hypothesis `F = E(t)` of Target T9. -/
theorem adjoin_eq_top (h : IsRationalSecondLevel k V x t₁ t₂) :
    IntermediateField.adjoin (adjoin k (insert t₁ (Set.range x))) {t₂} = ⊤ := by
  rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
    IntermediateField.adjoin_adjoin_left, Set.union_singleton]
  exact h.2.2.2.2.2.2

/-- **The transcendental case of Part T5-R** (box B2). In the data of Part T5-R, if the approximation type of `t₂` over `k(x, t₁)` is not algebraic, then it is transcendental. -/
theorem hasTranscendentalApproximationType_secondLevel (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) :
    HasTranscendentalApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ :=
  ⟨exists_valuation_sub_lt_of_isImmediateOver h.2.2.2.1 (not_mem_secondLevel h), hnot⟩

/-- **The hypotheses of Target T9 in Part T5-R** (box B2). In the data of Part T5-R with `ringKrullDim V = 1`, if the approximation type of `t₂` over `E₁ = k(x, t₁)` is not algebraic, then `t₂` is the limit of a pseudo Cauchy sequence in `E₁` of transcendental type, indexed by `ℕ`. -/
theorem exists_isTranscendentalType_secondLevel (hV : ringKrullDim V = 1)
    (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) :
    ∃ c : ℕ → adjoin k (insert t₁ (Set.range x)),
      IsPseudoCauchySeq V (fun n => algebraMap (adjoin k (insert t₁ (Set.range x))) F (c n)) ∧
      IsPseudoLimit V (fun n => algebraMap (adjoin k (insert t₁ (Set.range x))) F (c n)) t₂ ∧
      IsTranscendentalType V c := by
  have := mulArchimedean_valueGroup hV
  obtain ⟨c, h1, h2, -, -, h5⟩ :=
    exists_isTranscendentalType (hasTranscendentalApproximationType_secondLevel h hnot)
  exact ⟨c, h1, h2, h5⟩

end Sequence

/-! ### The case `m = 1` (box B4) -/

section One

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {t₁ t₂ : F}

/-- **The case `m = 1` is empty** (box B4, compare Volume 9, Proposition 3.59.24 of the handbook, and Theorem 9.2.4 of Part 9). If `m = 1`, then the data of Part T5-R do not hold. For `m = 1` both distances are infinite, so Part T5-R has no case to prove in dimension 3.

Each nonzero value is a power `g ^ n` with `g < 1` and `n ∈ ℤ` (box B5). The values `v(t₂ - c)` for `c ∈ k(x, t₁)` are at least `v y` for some `y ≠ 0`, because the distance `λ₂` is finite in the data. So their exponents are bounded above, and there is a largest exponent. Its element `c` is a best approximation of `t₂`. But `F` is immediate over `k(x, t₁)`, so there is no best approximation (`exists_valuation_sub_lt_of_isImmediateOver`). -/
theorem not_isRationalSecondLevel_one (hk : ∀ a : k, algebraMap k F a ∈ V) (x : Fin 1 → F) :
    ¬ IsRationalSecondLevel k V x t₁ t₂ := by
  intro h
  have hbest := exists_valuation_sub_lt_of_isImmediateOver h.2.2.2.1 (not_mem_secondLevel h)
  have hγ0 : 0 < V.valuation (x 0) := zero_lt_iff.2 ((V.valuation.ne_zero_iff).2 (h.1.1 0))
  have hγ1 : V.valuation (x 0) ≠ 1 := by
    intro h1
    have h2 := h.1.2 1 (by simpa using h1)
    exact one_ne_zero (congrFun h2 0)
  have hval : ∀ z : F, z ≠ 0 → ∃ n : ℤ, V.valuation z = V.valuation (x 0) ^ n := by
    intro z hz
    obtain ⟨n, hn⟩ := exists_valuation_eq_monomial hk h hz
    exact ⟨n 0, by simpa using hn⟩
  obtain ⟨g, hg0, hg1, hgval⟩ : ∃ g : V.ValueGroup, 0 < g ∧ g < 1 ∧
      ∀ z : F, z ≠ 0 → ∃ n : ℤ, V.valuation z = g ^ n := by
    rcases lt_or_gt_of_ne hγ1 with hlt | hgt
    · exact ⟨_, hγ0, hlt, hval⟩
    · refine ⟨(V.valuation (x 0))⁻¹, zero_lt_iff.2 (inv_ne_zero hγ0.ne'),
        inv_lt_one_of_one_lt₀ hgt, fun z hz => ?_⟩
      obtain ⟨n, hn⟩ := hval z hz
      exact ⟨-n, by rw [inv_zpow', neg_neg]; exact hn⟩
  have ht : ∀ c : adjoin k (insert t₁ (Set.range x)), t₂ - (c : F) ≠ 0 := by
    intro c h0
    rw [sub_eq_zero] at h0
    exact not_mem_secondLevel h (h0 ▸ c.2)
  obtain ⟨y, hy0, hy⟩ := h.2.2.2.2.2.1
  obtain ⟨N, hN⟩ := hgval y hy0
  have hbdd : ∃ b : ℤ, ∀ n : ℤ, (∃ c : adjoin k (insert t₁ (Set.range x)),
      V.valuation (t₂ - (c : F)) = g ^ n) → n ≤ b := by
    refine ⟨N, fun n ⟨c, hc⟩ => ?_⟩
    have hyc := hy c c.2
    rw [hN, hc] at hyc
    exact (zpow_le_zpow_iff_right_of_lt_one₀ hg0 hg1).1 hyc
  have hinh : ∃ n : ℤ, ∃ c : adjoin k (insert t₁ (Set.range x)),
      V.valuation (t₂ - (c : F)) = g ^ n := by
    obtain ⟨n, hn⟩ := hgval _ (ht 0)
    exact ⟨n, 0, hn⟩
  obtain ⟨n₀, ⟨c₀, hc₀⟩, hmax⟩ := Int.exists_greatest_of_bdd hbdd hinh
  obtain ⟨c, hc⟩ := hbest c₀
  obtain ⟨n, hn⟩ := hgval _ (ht c)
  have hle := hmax n ⟨c, hn⟩
  rw [hn, hc₀] at hc
  exact absurd ((zpow_lt_zpow_iff_right_of_lt_one₀ hg0 hg1).1 hc) (not_lt.2 hle)

/-- **A discrete value group excludes the algebraic type** (box B4, Volume 9, Proposition 3.59.24 of the handbook). If `m = 1`, then the approximation type of `t₂` over `k(x, t₁)` is not algebraic. This holds because the data of Part T5-R do not hold for `m = 1` (`not_isRationalSecondLevel_one`). -/
theorem not_isAlgebraicApproximationType_one (hk : ∀ a : k, algebraMap k F a ∈ V)
    (x : Fin 1 → F) (h : IsRationalSecondLevel k V x t₁ t₂) :
    ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ :=
  fun _ => not_isRationalSecondLevel_one hk x h

end One

end T5Bridge

end Singularity
