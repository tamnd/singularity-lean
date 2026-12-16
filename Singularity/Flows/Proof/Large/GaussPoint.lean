/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Gauss

/-!
# Gauss points and their residues

For the distance reduction for additive systems (item F33 of the plan for the proof of Statement F,
track T-D), a tuple `s` of a valued field `P` is a Gauss point over a subfield `K'` when no
coefficient of a polynomial `G` over `K'` is larger than `G(s)`. This file reduces polynomial
expressions in such a point to the residue field of `P`: the residue of `G(s)`, for `G` with
coefficients of absolute value at most `1`, is the reduced polynomial evaluated at the residues of
`s`. It follows that the residues of `s` are algebraically independent over the residues of `K'`.
With `Singularity.LargeField.valuation_eval₂_eq_sup_of_res` this is equivalent to the Gauss
formula, so a Gauss point over `K'` is the same as a tuple of absolute value at most `1` with
residues independent over the residues of `K'`.

The residue field of `K'(s)` is then the rational function field over the residues of `K'` in the
residues of `s`. The distance reduction works in this residue field instead of an abstract field of
fractions.

## Main definitions

* `Singularity.LargeField.IsGaussPoint`: `|G_I| ≤ |G(s)|` for every polynomial `G` over `K'` and
  every multi-index `I`.

## Main results

* `Singularity.LargeField.valuation_aeval_le_one`: `|G(s)| ≤ 1` when `s` and the coefficients of `G`
  have absolute value at most `1`.
* `Singularity.LargeField.res_aeval_eq_sum`: the residue of `G(s)` is
  `∑ res(G_d) ∏ res(s_i)^(d_i)`, the sum taken over any finite set of multi-indices containing the
  support of `G`.
* `Singularity.LargeField.IsGaussPoint.valuation_aeval_eq_one`: if moreover some coefficient has
  absolute value `1`, then `|G(s)| = 1`.
* `Singularity.LargeField.IsGaussPoint.algebraicIndependent_res`: at a Gauss point of absolute value
  at most `1`, the residues of `s` are algebraically independent over the residues of `K'`.
* `Singularity.LargeField.IsGaussPoint.valuation_aeval_eq_sup`: the Gauss formula
  `|G(s)| = max_d |G_d|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

namespace Singularity.LargeField

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) (K' : Subfield P) {e : ℕ}

/-- **A Gauss point.** The tuple `s` is a Gauss point over the subfield `K'` if every coefficient of
every polynomial `G` over `K'` has absolute value at most `|G(s)|`. -/
def IsGaussPoint (s : Fin e → P) : Prop :=
  ∀ (G : MvPolynomial (Fin e) K') (I : Fin e →₀ ℕ), w (G.coeff I : P) ≤ w (aeval s G)

variable {w K'} {s : Fin e → P}

theorem aeval_eq_sum_of_support_subset (G : MvPolynomial (Fin e) K') {S : Finset (Fin e →₀ ℕ)}
    (hS : G.support ⊆ S) : aeval s G = ∑ d ∈ S, (G.coeff d : P) * ∏ i, s i ^ d i := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_subset hS fun d _ hd => ?_
  rw [notMem_support_iff.1 hd]
  simp

/-- A polynomial with coefficients of absolute value at most `1`, evaluated at a tuple of absolute
value at most `1`, has absolute value at most `1`. -/
theorem valuation_aeval_le_one (hs : ∀ i, w (s i) ≤ 1) {G : MvPolynomial (Fin e) K'}
    (hG : ∀ d, w (G.coeff d : P) ≤ 1) : w (aeval s G) ≤ 1 := by
  rw [aeval_eq_sum_of_support_subset G subset_rfl]
  refine Valuation.map_sum_le _ fun d _ => ?_
  rw [map_mul, map_prod]
  exact mul_le_one' (hG d) (Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hs i) _)

/-- **The residue of a polynomial expression.** For `s` and the coefficients of `G` of absolute
value at most `1`, the residue of `G(s)` is `∑_d res(G_d) ∏ res(s_i)^(d_i)`, over any finite set of
multi-indices containing the support of `G`. -/
theorem res_aeval_eq_sum (hs : ∀ i, w (s i) ≤ 1) {G : MvPolynomial (Fin e) K'}
    (hG : ∀ d, w (G.coeff d : P) ≤ 1) {S : Finset (Fin e →₀ ℕ)} (hS : G.support ⊆ S) :
    res w (aeval s G) = ∑ d ∈ S, res w (G.coeff d : P) * ∏ i, res w (s i) ^ d i := by
  have hp : ∀ d : Fin e →₀ ℕ, w (∏ i, s i ^ d i) ≤ 1 := fun d => by
    rw [map_prod]
    exact Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hs i) _
  rw [aeval_eq_sum_of_support_subset G hS, res_sum _ fun d _ => by
    rw [map_mul]; exact mul_le_one' (hG d) (hp d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [res_mul (hG d) (hp d), res_prod _ fun i _ => by rw [map_pow]; exact pow_le_one' (hs i) _]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => res_pow (hs i) _)

/-- At a Gauss point of absolute value at most `1`, a polynomial with coefficients of absolute
value at most `1`, one of them of absolute value `1`, has `|G(s)| = 1`. -/
theorem IsGaussPoint.valuation_aeval_eq_one (H : IsGaussPoint w K' s) (hs : ∀ i, w (s i) ≤ 1)
    {G : MvPolynomial (Fin e) K'} (hG : ∀ d, w (G.coeff d : P) ≤ 1) {d₀ : Fin e →₀ ℕ}
    (hd₀ : w (G.coeff d₀ : P) = 1) : w (aeval s G) = 1 :=
  le_antisymm (valuation_aeval_le_one hs hG) (hd₀ ▸ H G d₀)

/-- **Residues of a Gauss point are independent.** At a Gauss point `s` over `K'` with
`|s_i| ≤ 1`, the residues of the `s_i` are algebraically independent over the residues of `K'`.
Lift a relation `Q` coefficientwise to `G` over `K'` with integral coefficients. Then `G(s)` has
residue `Q(res s) = 0`, so `|G(s)| < 1`, while a nonzero coefficient of `Q` lifts to a coefficient
of `G` of absolute value `1`. -/
theorem IsGaussPoint.algebraicIndependent_res (H : IsGaussPoint w K' s) (hs : ∀ i, w (s i) ≤ 1) :
    AlgebraicIndependent (resSubfield w K') fun i => res w (s i) := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hQ0
  have hl : ∀ d, ∃ c ∈ K', w c ≤ 1 ∧ res w c = (Q.coeff d : ResidueField w) :=
    fun d => (Q.coeff d).2
  choose c hcK hc1 hcr using hl
  set G : MvPolynomial (Fin e) K' := ∑ d ∈ Q.support, monomial d ⟨c d, hcK d⟩
  have hGc : ∀ d, (G.coeff d : P) = if d ∈ Q.support then c d else 0 := fun d => by
    simp only [G, coeff_sum, coeff_monomial, Finset.sum_ite_eq', apply_ite Subtype.val,
      ZeroMemClass.coe_zero]
  have hG1 : ∀ d, w (G.coeff d : P) ≤ 1 := fun d => by
    rw [hGc]; split_ifs
    · exact hc1 d
    · rw [map_zero]; exact zero_le
  have hGS : G.support ⊆ Q.support := fun d hd => by
    by_contra h
    exact (mem_support_iff.1 hd) (Subtype.ext (by rw [hGc]; simp only [h, ↓reduceIte]; rfl))
  have hres : res w (aeval s G) = 0 := by
    rw [res_aeval_eq_sum hs hG1 hGS, ← hQ, aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hGc]
    simp only [hd, ↓reduceIte]
    rw [hcr]
    rfl
  obtain ⟨d₀, hd₀⟩ := ne_zero_iff.1 hQ0
  have h1 : w (G.coeff d₀ : P) = 1 := by
    rw [hGc]
    simp only [mem_support_iff.2 hd₀, ↓reduceIte]
    rw [← res_ne_zero_iff (hc1 d₀), hcr d₀]
    exact fun h => hd₀ (Subtype.ext h)
  have hlt := (res_eq_zero_iff (valuation_aeval_le_one hs hG1)).1 hres
  rw [H.valuation_aeval_eq_one hs hG1 h1] at hlt
  exact lt_irrefl _ hlt

/-- **The Gauss formula at a Gauss point.** At a Gauss point `s` over `K'` with `|s_i| ≤ 1`, the
absolute value of `G(s)` is the largest absolute value of a coefficient of `G`. -/
theorem IsGaussPoint.valuation_aeval_eq_sup (H : IsGaussPoint w K' s) (hs : ∀ i, w (s i) ≤ 1)
    (G : MvPolynomial (Fin e) K') : w (aeval s G) = G.support.sup fun d => w (G.coeff d : P) := by
  have hind : AlgebraicIndependent (resSubfield w K'.subtype.fieldRange) fun i => res w (s i) := by
    rw [Subfield.fieldRange_subtype]
    exact H.algebraicIndependent_res hs
  rw [aeval_def]
  exact valuation_eval₂_eq_sup_of_res K'.subtype hs hind G

end Singularity.LargeField
