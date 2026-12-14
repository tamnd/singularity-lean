/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Germs of type D and E: the finite algebra of handbook Section 12.43

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the
concrete and checkable algebra of handbook Section 12.43 (germs of type D and E). The coordinates
are `(r, s, t, e)`, and for a polynomial in `r, s, t` we use the variables `X 0 = r`, `X 1 = s`,
`X 2 = t` of `MvPolynomial (Fin 3) R`.

**Remark 12.43.2.** `(e^4 g^2)^3 = g (e^5 g)^2 (e^2 g^3)` (`remark_12_43_2_identity`), so
`(e^4 g^2)^3` lies in the cube of the ideal `(e^5 g, e^2 g^3)` (`remark_12_43_2_mem`).

**Lemma 12.43.3 and Theorem 12.43.10, the ideal algebra.** If `e` and `g` are coprime, then so are
`e^3` and `g^2`, and `e^7` and `g^5` (`isCoprime_I_gens`, `isCoprime_M_gens`). If `g = e^2 g'`,
then `I = (e^3, g^2) = (e^3)` and `M = (e^7)` (`idealI_eq_of_eq_mul`, `idealM_eq_of_eq_mul`), the
case (b) of the proof of Theorem 12.43.10.

**Weights (Proposition 12.43.6).** The weighted degrees of the monomials of the representatives
(`e8_weights`, `e8_extra_weights`, `e6_weights`, `d4_weights`), and the quasi-homogeneity of
`r^2 + s^3 + t^5`, `r^2 + s^3 + t^4`, `r^2 + s^3 + t^3` and `r^2 + s^3 + s^2 t + t^3` for the
weights `(15, 10, 6)`, `(6, 4, 3)` and `(3, 2, 2)` (`e8_isWeightedHomogeneous` and the following).

**The remark of the Conventions.** An exponent that lies strictly above a convex combination of
exponents of `g` is not of minimal weight for any positive weight (`exists_dot_lt_of_strictlyAbove`).
So it lies on no compact face. The dominance facts of the proof of Proposition 12.43.6 are
`e6two_rst_above`, `e6two_st4_above`, `d4two_rst_above` and the following.

**The substitutions at `p = 2`.** In characteristic 2, `r ↦ r + t^3` carries Artin's forms of
`E_6` to the representatives (`e6two_subst`), and `s ↦ s + t^3`, `t ↦ t + s^3` carries Artin's
forms of `D_4` to the representatives (`d4two_subst`). The partial derivatives used for (T3) are
`pderiv_e6twoFace` and `pderiv_d4twoFace`, and those for `D_4` at `p = 3` are
`pderiv_d4threeFace`. Exercises 1 and 2 are `d4three_cube` and `e6two_square`.

**Lemma 12.43.14, part 2.** For the chart `r = π r₂`, `s = π`, `t = s₁ t₂`, `e = π e₂`,
`T = π T₂` with `π = s₁^2 t₂`, a monomial `r^a s^b t^c` with `2a + 2b + c ≥ 4` and `a + b + c ≥ 2`
becomes `π^2 r₂^a s₁^(2a+2b+c-4) t₂^(a+b+c-2)` (`chart_monomial`). For a polynomial `g` all of
whose exponents satisfy these bounds, `e T - g = π^2 (e₂ T₂ - h₂)` with `h₂` given by the rule
(`chart_aeval`, `chart_identity`). The chart is the composite of the two blowup charts
(`chart_composite`).

**The data for the representatives.** For the `E_8` forms with all the extra monomials of Artin's
list (`e8Form`), `h₂ = r₂^2 + s₁ β + s₁^2 γ` (`e8_chart`) with `β(0, t₂) = t₂^3` (`e8Beta_zero`)
and `h₂(s₁ = 0) = r₂^2` (`e8H2_s_zero`). For `E_8^0`, `h₂ = r₂^2 + s₁^2 t₂ + s₁ t₂^3`
(`e8H2_zero`). For the `E_6` forms, `h₂` is given by `e6_chart` and `e6two_chart`, and it
satisfies (D1) and (D2) of Proposition 12.43.19 (`e6H2_mod_t`, `e6H2_s_zero`, `e6twoH2_mod_t`,
`e6twoH2_s_zero`). Over a field with `2 ≠ 0`, `r₂^2 + t₂^2` is not a multiple of a square of a
linear form (`not_sq_form`).

**Lemma 12.43.14, part 3, and Proposition 12.43.18.** `I = π^3 e₂^2 (e₂, π T₂^2)` on the chart
(`chart_I_gens`), and `(e₂, π T₂^2) = (h₂, π)` when `e₂ T₂ = h₂` and `T₂` is a unit
(`span_e2_eq`). With `u ψ = -1`, `h₂ = r₂^2 + u s₁` is `u s₁'` for `s₁' = s₁ - ψ r₂^2`
(`h2_eq_mul_s1'`, `span_h2_eq`), `(s₁', s₁^2) = (s₁', r₂^4)` (`span_s1'_sq`), and the expansion of
`f` in the proof holds (`prop_12_43_18_expansion`).

**Example 12.43.12.** The rays of the fan for `E_6`, the star subdivision identities
(`star_identities`), the orders of `g` on the rays (`ordE6_l`, `ordE6_rays`), the indices `6, 6, 4, 3`
of the four cones of `Φ₀` (`det_Phi0`), the six determinants stated in the example
(`det_stated`) and the determinants `± 1` of all 21 cones of the subdivision (`det_cones`). The two
charts of the example are `exampleChart_Re` and `exampleChart_t4`.

**Proposition 12.43.21.** The chart identities of Step 2 for `F = e T - r^2 - c(s, t)` with a
binary cubic `c` (`d4Chart_e`, `d4Chart_T`, `d4Chart_r`, `d4Chart_s`, `d4Chart_t`), the derivative
`σ' = 2 s₁` at `p = 3` (`sigma_three_derivative`), and, for Step 4, the gradient of
`Φ = x₄ x₅ - x₁^2 - x₂ x₃` (`pderiv_quadPhi`), Euler's identity (`euler_Phi`) and the vanishing of
the gradient only at `0` when `2 ≠ 0` (`grad_Phi_eq_zero`). The form of `I` in the chart `t` in
Step 3 is `chart_I_gens` with `π = t`.

## What is not here

The geometric statements of the section are not formalized: Lemmas 12.43.3, 12.43.5, 12.43.7 to
12.43.9 as statements about schemes, Theorem 12.43.10, Corollary 12.43.11, the Rees valuation
lemmas 12.43.15 to 12.43.17, Propositions 12.43.18, 12.43.19 and 12.43.21 and Theorem 12.43.20 as
statements about local rings, the classification part of Proposition 12.43.6, the Newton
non-degeneracy of the representatives over all faces, and the open Problem 12.43.23. Nothing here
says that a germ of type `D` or `E` has a repair.

## References

* The handbook, Section 12.43 (Remark 12.43.2, Lemmas 12.43.3, 12.43.14, Propositions 12.43.6,
  12.43.18, 12.43.19, 12.43.21, Theorem 12.43.10, Example 12.43.12 and the exercises).
-/

namespace Singularity.T8GermsDE

open MvPolynomial

section RemarkTwo

variable {R : Type*} [CommRing R]

/-- **Remark 12.43.2.** The identity `(e^4 g^2)^3 = g (e^5 g)^2 (e^2 g^3)`. -/
theorem remark_12_43_2_identity (e g : R) :
    (e ^ 4 * g ^ 2) ^ 3 = g * (e ^ 5 * g) ^ 2 * (e ^ 2 * g ^ 3) := by
  ring

/-- **Remark 12.43.2.** The cube of `e^4 g^2` lies in the cube of the ideal `(e^5 g, e^2 g^3)`,
two of the generators of `M'`. So `e^4 g^2` is integral over `M'`. -/
theorem remark_12_43_2_mem (e g : R) :
    (e ^ 4 * g ^ 2) ^ 3 ∈ Ideal.span ({e ^ 5 * g, e ^ 2 * g ^ 3} : Set R) ^ 3 := by
  set J := Ideal.span ({e ^ 5 * g, e ^ 2 * g ^ 3} : Set R)
  have h1 : e ^ 5 * g ∈ J := Ideal.subset_span (by simp)
  have h2 : e ^ 2 * g ^ 3 ∈ J := Ideal.subset_span (by simp)
  rw [remark_12_43_2_identity, mul_assoc, pow_succ]
  exact Ideal.mul_mem_left _ g (Ideal.mul_mem_mul (Ideal.pow_mem_pow h1 2) h2)

end RemarkTwo

section IdealAlgebra

variable {R : Type*} [CommRing R]

/-- **Lemma 12.43.3, (H1).** If `e` and `g` are coprime, then so are `e^3` and `g^2`. -/
theorem isCoprime_I_gens {e g : R} (h : IsCoprime e g) : IsCoprime (e ^ 3) (g ^ 2) :=
  h.pow

/-- **Lemma 12.43.3, (H1).** If `e` and `g` are coprime, then so are `e^7` and `g^5`. -/
theorem isCoprime_M_gens {e g : R} (h : IsCoprime e g) : IsCoprime (e ^ 7) (g ^ 5) :=
  h.pow

/-- The ideal `I = (e^3, g^2)` of Definition 12.43.1. -/
def idealI (e g : R) : Ideal R := Ideal.span {e ^ 3, g ^ 2}

/-- The ideal `M = (e^7, e^5 g, e^3 g^2 m, e^2 g^3, e g^4, g^5)` of Definition 12.43.1, for an
ideal `m`. -/
def idealM (e g : R) (m : Ideal R) : Ideal R :=
  Ideal.span {e ^ 7, e ^ 5 * g, e ^ 2 * g ^ 3, e * g ^ 4, g ^ 5} ⊔
    Ideal.span {e ^ 3 * g ^ 2} * m

/-- **Theorem 12.43.10, case (b).** If `g = e^2 g'`, then `I = (e^3)`. -/
theorem idealI_eq_of_eq_mul {e g g' : R} (hg : g = e ^ 2 * g') :
    idealI e g = Ideal.span {e ^ 3} := by
  apply le_antisymm
  · rw [idealI, Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.subset_span rfl
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨e * g' ^ 2, by rw [hg]; ring⟩
  · rw [idealI, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span (by simp)

/-- **Theorem 12.43.10, case (b).** If `g = e^2 g'`, then `M = (e^7)`. -/
theorem idealM_eq_of_eq_mul {e g g' : R} (m : Ideal R) (hg : g = e ^ 2 * g') :
    idealM e g m = Ideal.span {e ^ 7} := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
        Ideal.mem_span_singleton]
      subst hg
      exact ⟨dvd_rfl, ⟨g', by ring⟩, ⟨e * g' ^ 3, by ring⟩, ⟨e ^ 2 * g' ^ 4, by ring⟩,
        ⟨e ^ 3 * g' ^ 5, by ring⟩⟩
    · refine le_trans (Ideal.mul_mono_right le_top) ?_
      rw [Ideal.mul_top, Ideal.span_singleton_le_span_singleton]
      exact ⟨g' ^ 2, by rw [hg]; ring⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_sup_left (Ideal.subset_span (by simp))

end IdealAlgebra

section Weights

/-- The weighted degree `⟨w, m⟩` of an exponent `m` of a monomial in `r, s, t`. -/
def wdeg (w m : Fin 3 → ℕ) : ℕ := ∑ i, w i * m i

/-- **Proposition 12.43.6, `E_8`.** For the weights `(15, 10, 6)` the monomials `r^2`, `s^3`, `t^5`
have weight `30`. -/
theorem e8_weights :
    wdeg ![15, 10, 6] ![2, 0, 0] = 30 ∧ wdeg ![15, 10, 6] ![0, 3, 0] = 30 ∧
      wdeg ![15, 10, 6] ![0, 0, 5] = 30 := by
  decide

/-- **Proposition 12.43.6, `E_8`.** The extra monomials of Artin's forms, `r s t^3`, `r s t^2`,
`r t^3`, `r s t` at `p = 2`, `s^2 t^3`, `s^2 t^2` at `p = 3` and `s t^4` at `p = 5`, have the
weights `43, 37, 33, 31, 38, 32, 34`, all larger than `30`. -/
theorem e8_extra_weights :
    wdeg ![15, 10, 6] ![1, 1, 3] = 43 ∧ wdeg ![15, 10, 6] ![1, 1, 2] = 37 ∧
      wdeg ![15, 10, 6] ![1, 0, 3] = 33 ∧ wdeg ![15, 10, 6] ![1, 1, 1] = 31 ∧
      wdeg ![15, 10, 6] ![0, 2, 3] = 38 ∧ wdeg ![15, 10, 6] ![0, 2, 2] = 32 ∧
      wdeg ![15, 10, 6] ![0, 1, 4] = 34 := by
  decide

/-- **Proposition 12.43.6, `E_6`.** For the weights `(6, 4, 3)` the monomials `r^2`, `s^3`, `t^4`
have weight `12`, and `s^2 t^2` has weight `14`. -/
theorem e6_weights :
    wdeg ![6, 4, 3] ![2, 0, 0] = 12 ∧ wdeg ![6, 4, 3] ![0, 3, 0] = 12 ∧
      wdeg ![6, 4, 3] ![0, 0, 4] = 12 ∧ wdeg ![6, 4, 3] ![0, 2, 2] = 14 := by
  decide

/-- **Proposition 12.43.6, `D_4`.** For the weights `(3, 2, 2)` the monomials `r^2`, `s^3`, `t^3`
and `s^2 t` have weight `6`. -/
theorem d4_weights :
    wdeg ![3, 2, 2] ![2, 0, 0] = 6 ∧ wdeg ![3, 2, 2] ![0, 3, 0] = 6 ∧
      wdeg ![3, 2, 2] ![0, 0, 3] = 6 ∧ wdeg ![3, 2, 2] ![0, 2, 1] = 6 := by
  decide

variable {R : Type*} [CommSemiring R]

/-- A power `X i ^ k` is weighted homogeneous of degree `k w_i`. -/
theorem isWeightedHomogeneous_X_pow (w : Fin 3 → ℕ) (i : Fin 3) (k n : ℕ) (h : k * w i = n) :
    IsWeightedHomogeneous w (X i ^ k : MvPolynomial (Fin 3) R) n := by
  have := (isWeightedHomogeneous_X R w i).pow k
  rwa [smul_eq_mul, h] at this

/-- `r^2 + s^3 + t^5` is quasi-homogeneous of degree `30` for the weights `(15, 10, 6)`. -/
theorem e8_isWeightedHomogeneous :
    IsWeightedHomogeneous ![15, 10, 6]
      ((X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 5 : MvPolynomial (Fin 3) R)) 30 :=
  ((isWeightedHomogeneous_X_pow _ 0 2 30 rfl).add (isWeightedHomogeneous_X_pow _ 1 3 30 rfl)).add
    (isWeightedHomogeneous_X_pow _ 2 5 30 rfl)

/-- `r^2 + s^3 + t^4` is quasi-homogeneous of degree `12` for the weights `(6, 4, 3)`. -/
theorem e6_isWeightedHomogeneous :
    IsWeightedHomogeneous ![6, 4, 3]
      ((X 0 ^ 2 + X 1 ^ 3 + X 2 ^ 4 : MvPolynomial (Fin 3) R)) 12 :=
  ((isWeightedHomogeneous_X_pow _ 0 2 12 rfl).add (isWeightedHomogeneous_X_pow _ 1 3 12 rfl)).add
    (isWeightedHomogeneous_X_pow _ 2 4 12 rfl)

/-- `r^2 + s^3 + s^2 t + t^3` is quasi-homogeneous of degree `6` for the weights `(3, 2, 2)`. With
the term `s^2 t` removed this is the `D_4` form for `p ≠ 2, 3`. -/
theorem d4_isWeightedHomogeneous :
    IsWeightedHomogeneous ![3, 2, 2]
      ((X 0 ^ 2 + X 1 ^ 3 + X 1 ^ 2 * X 2 + X 2 ^ 3 : MvPolynomial (Fin 3) R)) 6 := by
  have h : IsWeightedHomogeneous ![3, 2, 2] (X 1 ^ 2 * X 2 : MvPolynomial (Fin 3) R) (4 + 2) :=
    (isWeightedHomogeneous_X_pow _ 1 2 4 rfl).mul (isWeightedHomogeneous_X R ![3, 2, 2] 2)
  exact (((isWeightedHomogeneous_X_pow _ 0 2 6 rfl).add
    (isWeightedHomogeneous_X_pow _ 1 3 6 rfl)).add h).add (isWeightedHomogeneous_X_pow _ 2 3 6 rfl)

end Weights

section Dominance

/-- `m` lies strictly above a point of the convex hull of the points `v i`: there are
coefficients `c i ≥ 0` with sum `1` such that `∑ c i v i ≤ m` and `∑ c i v i ≠ m`. -/
def StrictlyAbove {n : ℕ} (v : Fin n → Fin 3 → ℚ) (m : Fin 3 → ℚ) : Prop :=
  ∃ c : Fin n → ℚ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ (∑ i, c i • v i) ≤ m ∧
    (∑ i, c i • v i) ≠ m

/-- **The remark of the Conventions of Section 12.43.** If `m` lies strictly above a convex
combination of the points `v i`, then for every weight `w` with positive entries some `v i` has
smaller weight than `m`. So `m` is not of minimal weight for any positive weight, and it lies on
no compact face of the Newton polyhedron of a polynomial whose exponents include the `v i`. -/
theorem exists_dot_lt_of_strictlyAbove {n : ℕ} {v : Fin n → Fin 3 → ℚ} {m : Fin 3 → ℚ}
    (h : StrictlyAbove v m) (w : Fin 3 → ℚ) (hw : ∀ j, 0 < w j) :
    ∃ i, w ⬝ᵥ v i < w ⬝ᵥ m := by
  obtain ⟨c, hc0, hc1, hle, hne⟩ := h
  set p := ∑ i, c i • v i with hp
  have hlt : w ⬝ᵥ p < w ⬝ᵥ m := by
    have hpos : 0 < w ⬝ᵥ (m - p) := by
      obtain ⟨j, hj⟩ : ∃ j, p j ≠ m j := by
        by_contra hcon
        push Not at hcon
        exact hne (funext hcon)
      refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · exact mul_nonneg (hw i).le (sub_nonneg.mpr (hle i))
      · exact mul_pos (hw j) (sub_pos.mpr (lt_of_le_of_ne (hle j) hj))
    rw [dotProduct_sub] at hpos
    linarith
  by_contra hcon
  push Not at hcon
  have hge : w ⬝ᵥ m ≤ w ⬝ᵥ p := by
    rw [hp, dotProduct_sum]
    calc w ⬝ᵥ m = ∑ i, c i * w ⬝ᵥ m := by rw [← Finset.sum_mul, hc1, one_mul]
      _ ≤ ∑ i, w ⬝ᵥ (c i • v i) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [dotProduct_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hcon i) (hc0 i)
  linarith

/-- A helper: three-point convex combinations are checked coordinate by coordinate. -/
theorem strictlyAbove_three {a b c : Fin 3 → ℚ} {m : Fin 3 → ℚ} (x y z : ℚ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x + y + z = 1)
    (hle : ∀ j, x * a j + y * b j + z * c j ≤ m j)
    (hne : ∃ j, x * a j + y * b j + z * c j ≠ m j) : StrictlyAbove ![a, b, c] m := by
  refine ⟨![x, y, z], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simpa
  · simp [Fin.sum_univ_three, hs]
  · intro j; simpa [Fin.sum_univ_three] using hle j
  · obtain ⟨j, hj⟩ := hne
    intro h
    exact hj (by simpa [Fin.sum_univ_three] using congrFun h j)

/-- **Proposition 12.43.6, `E_6` at `p = 2`.** The exponent `(1, 1, 1)` of `r s t` lies strictly
above `(11/12, 1, 5/6) = 1/4 (2, 0, 0) + 1/3 (0, 3, 0) + 5/12 (1, 0, 2)`. -/
theorem e6two_rst_above : StrictlyAbove ![![2, 0, 0], ![0, 3, 0], ![1, 0, 2]] ![1, 1, 1] := by
  refine strictlyAbove_three (1 / 4) (1 / 3) (5 / 12) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun j => ?_) ⟨2, by norm_num⟩
  fin_cases j <;> norm_num

/-- **Proposition 12.43.6, `E_6` at `p = 2`.** The exponent `(0, 1, 4)` of `s t^4` lies strictly
above `(0, 1, 10/3) = 1/3 (0, 3, 0) + 2/3 (0, 0, 5)`. -/
theorem e6two_st4_above : StrictlyAbove ![![0, 3, 0], ![0, 0, 5], ![0, 0, 5]] ![0, 1, 4] := by
  refine strictlyAbove_three (1 / 3) (2 / 3) 0 (by norm_num) (by norm_num) le_rfl
    (by norm_num) (fun j => ?_) ⟨2, by norm_num⟩
  fin_cases j <;> norm_num

/-- **Proposition 12.43.6, `E_6` at `p = 2`.** The exponent `(0, 0, 6)` of `t^6` lies strictly
above `(0, 0, 5)`. -/
theorem e6two_t6_above : StrictlyAbove ![![0, 0, 5], ![0, 0, 5], ![0, 0, 5]] ![0, 0, 6] := by
  refine strictlyAbove_three 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) (fun j => ?_)
    ⟨2, by norm_num⟩
  fin_cases j <;> norm_num

/-- **Proposition 12.43.6, `D_4` at `p = 2`.** The exponent `(1, 1, 1)` of `r s t` lies strictly
above `(1, 3/4, 3/4) = 1/2 (2, 0, 0) + 1/4 (0, 2, 1) + 1/4 (0, 1, 2)`. -/
theorem d4two_rst_above : StrictlyAbove ![![2, 0, 0], ![0, 2, 1], ![0, 1, 2]] ![1, 1, 1] := by
  refine strictlyAbove_three (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun j => ?_) ⟨1, by norm_num⟩
  fin_cases j <;> norm_num

/-- **Proposition 12.43.6, `D_4` at `p = 2`.** The exponent `(1, 3, 3)` of `r s^3 t^3` lies
strictly above the same point `(1, 3/4, 3/4)`. -/
theorem d4two_rs3t3_above : StrictlyAbove ![![2, 0, 0], ![0, 2, 1], ![0, 1, 2]] ![1, 3, 3] := by
  refine strictlyAbove_three (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun j => ?_) ⟨1, by norm_num⟩
  fin_cases j <;> norm_num

/-- **Proposition 12.43.6, `D_4` at `p = 2`.** The exponent `(1, 4, 0)` of `r s^4` lies strictly
above `(1, 5/2, 0) = 1/2 (2, 0, 0) + 1/2 (0, 5, 0)`. -/
theorem d4two_rs4_above : StrictlyAbove ![![2, 0, 0], ![0, 5, 0], ![0, 5, 0]] ![1, 4, 0] := by
  refine strictlyAbove_three (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) le_rfl
    (by norm_num) (fun j => ?_) ⟨1, by norm_num⟩
  fin_cases j <;> norm_num

/-- **Proposition 12.43.6, `D_4` at `p = 2`.** The exponent `(1, 0, 4)` of `r t^4` lies strictly
above `(1, 0, 5/2) = 1/2 (2, 0, 0) + 1/2 (0, 0, 5)`. -/
theorem d4two_rt4_above : StrictlyAbove ![![2, 0, 0], ![0, 0, 5], ![0, 0, 5]] ![1, 0, 4] := by
  refine strictlyAbove_three (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) le_rfl
    (by norm_num) (fun j => ?_) ⟨2, by norm_num⟩
  fin_cases j <;> norm_num

/-- **Proposition 12.43.6, `D_4` at `p = 2`.** The exponents of `s^7` and `s^6 t^3` lie strictly
above `(0, 5, 0)`, and those of `t^7` and `s^3 t^6` lie strictly above `(0, 0, 5)`. These are the
checks left to the reader. -/
theorem d4two_high_above :
    StrictlyAbove ![![0, 5, 0], ![0, 5, 0], ![0, 5, 0]] ![0, 7, 0] ∧
      StrictlyAbove ![![0, 5, 0], ![0, 5, 0], ![0, 5, 0]] ![0, 6, 3] ∧
      StrictlyAbove ![![0, 0, 5], ![0, 0, 5], ![0, 0, 5]] ![0, 0, 7] ∧
      StrictlyAbove ![![0, 0, 5], ![0, 0, 5], ![0, 0, 5]] ![0, 3, 6] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine strictlyAbove_three 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) (fun j => ?_)
      ⟨1, by norm_num⟩
    fin_cases j <;> norm_num
  · refine strictlyAbove_three 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) (fun j => ?_)
      ⟨1, by norm_num⟩
    fin_cases j <;> norm_num
  · refine strictlyAbove_three 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) (fun j => ?_)
      ⟨2, by norm_num⟩
    fin_cases j <;> norm_num
  · refine strictlyAbove_three 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) (fun j => ?_)
      ⟨1, by norm_num⟩
    fin_cases j <;> norm_num

/-- **Proposition 12.43.6, `D_4` at `p = 2`.** In the plane of the exponents `(b, c)` of `s^b t^c`,
the point `(2, 3/2)` of the segment from `(5, 0)` to `(1, 2)` lies strictly above `(2, 1)`. So the
vertex `(2, 1)` lies strictly below that segment, and no compact face contains both `s^5` and
`s t^2`. -/
theorem d4two_vertex_below :
    (1 / 4 : ℚ) * 5 + 3 / 4 * 1 = 2 ∧ (1 / 4 : ℚ) * 0 + 3 / 4 * 2 = 3 / 2 ∧ (1 : ℚ) < 3 / 2 := by
  norm_num

end Dominance

section CharTwo

variable {R : Type*} [CommRing R] [CharP R 2]

theorem charTwo_two_eq_zero : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2

/-- **Proposition 12.43.6, `E_6` at `p = 2`.** The substitution `r ↦ r + t^3` carries Artin's
form `r^2 + s^3 + r t^2 + ε r s t` to `r^2 + s^3 + r t^2 + t^5 + t^6 + ε (r s t + s t^4)`. For
`ε = 0` and `ε = 1` these are `E_6^0` rep and `E_6^1` rep. -/
theorem e6two_subst (ε r s t : R) :
    (r + t ^ 3) ^ 2 + s ^ 3 + (r + t ^ 3) * t ^ 2 + ε * ((r + t ^ 3) * s * t) =
      r ^ 2 + s ^ 3 + r * t ^ 2 + t ^ 5 + t ^ 6 + ε * (r * s * t + s * t ^ 4) := by
  linear_combination (r * t ^ 3) * (charTwo_two_eq_zero (R := R))

/-- **Proposition 12.43.6, `D_4` at `p = 2`.** The substitution `s ↦ s + t^3`, `t ↦ t + s^3`
carries Artin's form `r^2 + C(s, t) + ε r s t`, with `C(a, b) = a^2 b + a b^2`, to the displayed
`D_4^0` rep plus `ε r (s t + s^4 + t^4 + s^3 t^3)`. -/
theorem d4two_subst (ε r s t : R) :
    r ^ 2 + ((s + t ^ 3) ^ 2 * (t + s ^ 3) + (s + t ^ 3) * (t + s ^ 3) ^ 2) +
        ε * (r * (s + t ^ 3) * (t + s ^ 3)) =
      r ^ 2 + s ^ 2 * t + s * t ^ 2 + s ^ 5 + t ^ 5 + s ^ 7 + t ^ 7 + s ^ 3 * t ^ 6 +
        s ^ 6 * t ^ 3 + ε * (r * (s * t + s ^ 4 + t ^ 4 + s ^ 3 * t ^ 3)) := by
  linear_combination (s * t ^ 3 * (t + s ^ 3) + t * s ^ 3 * (s + t ^ 3)) * (charTwo_two_eq_zero (R := R))

/-- **Exercise 2.** In characteristic 2, `r^2 + t^4 = (r + t^2)^2`. So `r^2 + s^3 + t^4` is
Newton degenerate at `p = 2`: on the edge `{r^2, t^4}` the face is a square. -/
theorem e6two_square (r t : R) : r ^ 2 + t ^ 4 = (r + t ^ 2) ^ 2 := by
  linear_combination (-(r * t ^ 2)) * (charTwo_two_eq_zero (R := R))

end CharTwo

section CharThree

variable {R : Type*} [CommRing R] [CharP R 3]

theorem charThree_three_eq_zero : (3 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 3

/-- **Exercise 1.** In characteristic 3, `r^2 + s^3 + t^3 = r^2 + (s + t)^3`, so the form is Newton
degenerate on the triangle. -/
theorem d4three_cube (r s t : R) : r ^ 2 + s ^ 3 + t ^ 3 = r ^ 2 + (s + t) ^ 3 := by
  linear_combination (-(s ^ 2 * t + s * t ^ 2)) * (charThree_three_eq_zero (R := R))

end CharThree

section PDeriv

variable {R : Type*} [CommRing R]

/-- A sum of the monomials `r^2, s^3, r t^2, t^5` with coefficients, the faces of `E_6` rep at
`p = 2`. -/
noncomputable def e6twoFace (a b c d : R) : MvPolynomial (Fin 3) R :=
  C a * X 0 ^ 2 + C b * X 1 ^ 3 + C c * (X 0 * X 2 ^ 2) + C d * X 2 ^ 5

/-- A sum of the monomials `r^2, s^2 t, s t^2, s^5, t^5` with coefficients, the faces of `D_4`
rep at `p = 2`. -/
noncomputable def d4twoFace (a b c d e : R) : MvPolynomial (Fin 3) R :=
  C a * X 0 ^ 2 + C b * (X 1 ^ 2 * X 2) + C c * (X 1 * X 2 ^ 2) + C d * X 1 ^ 5 + C e * X 2 ^ 5

/-- The face `r^2 + s^3 + s^2 t + t^3` of `D_4` at `p = 3` with coefficients. -/
noncomputable def d4threeFace (a b c d : R) : MvPolynomial (Fin 3) R :=
  C a * X 0 ^ 2 + C b * X 1 ^ 3 + C c * (X 1 ^ 2 * X 2) + C d * X 2 ^ 3

/-- The partial derivatives of `e6twoFace` in any characteristic. -/
theorem pderiv_e6twoFace_general (a b c d : R) :
    pderiv 0 (e6twoFace a b c d) = 2 * C a * X 0 + C c * X 2 ^ 2 ∧
      pderiv 1 (e6twoFace a b c d) = 3 * C b * X 1 ^ 2 ∧
      pderiv 2 (e6twoFace a b c d) = 2 * C c * X 0 * X 2 + 5 * C d * X 2 ^ 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [e6twoFace, pderiv_X, Derivation.leibniz_pow, Derivation.leibniz] <;>
    ring

/-- The partial derivatives of `d4twoFace` in any characteristic. -/
theorem pderiv_d4twoFace_general (a b c d e : R) :
    pderiv 0 (d4twoFace a b c d e) = 2 * C a * X 0 ∧
      pderiv 1 (d4twoFace a b c d e) =
        2 * C b * X 1 * X 2 + C c * X 2 ^ 2 + 5 * C d * X 1 ^ 4 ∧
      pderiv 2 (d4twoFace a b c d e) =
        C b * X 1 ^ 2 + 2 * C c * X 1 * X 2 + 5 * C e * X 2 ^ 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [d4twoFace, pderiv_X, Derivation.leibniz_pow, Derivation.leibniz] <;>
    ring

/-- The partial derivatives of `d4threeFace` in any characteristic. -/
theorem pderiv_d4threeFace_general (a b c d : R) :
    pderiv 0 (d4threeFace a b c d) = 2 * C a * X 0 ∧
      pderiv 1 (d4threeFace a b c d) = 3 * C b * X 1 ^ 2 + 2 * C c * (X 1 * X 2) ∧
      pderiv 2 (d4threeFace a b c d) = C c * X 1 ^ 2 + 3 * C d * X 2 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [d4threeFace, pderiv_X, Derivation.leibniz_pow, Derivation.leibniz] <;> ring

section CharTwoDeriv

variable [CharP R 2]

theorem two_eq_zero_mv : (2 : MvPolynomial (Fin 3) R) = 0 := by
  rw [← map_ofNat C 2, charTwo_two_eq_zero, C_0]

/-- **Proposition 12.43.6, `E_6` at `p = 2`, the subset argument.** In characteristic 2,
`∂_r g_F = c t^2`, `∂_s g_F = b s^2` and `∂_t g_F = d t^4`. -/
theorem pderiv_e6twoFace (a b c d : R) :
    pderiv 0 (e6twoFace a b c d) = C c * X 2 ^ 2 ∧
      pderiv 1 (e6twoFace a b c d) = C b * X 1 ^ 2 ∧
      pderiv 2 (e6twoFace a b c d) = C d * X 2 ^ 4 := by
  have h := two_eq_zero_mv (R := R)
  obtain ⟨h0, h1, h2⟩ := pderiv_e6twoFace_general a b c d
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; linear_combination (C a * X 0) * h
  · rw [h1]; linear_combination (C b * X 1 ^ 2) * h
  · rw [h2]; linear_combination (C c * X 0 * X 2 + 2 * C d * X 2 ^ 4) * h

/-- **Proposition 12.43.6, `D_4` at `p = 2`, the subset argument.** In characteristic 2,
`∂_r g_F = 0`, `∂_s g_F = c t^2 + d s^4` and `∂_t g_F = b s^2 + e t^4`. -/
theorem pderiv_d4twoFace (a b c d e : R) :
    pderiv 0 (d4twoFace a b c d e) = 0 ∧
      pderiv 1 (d4twoFace a b c d e) = C c * X 2 ^ 2 + C d * X 1 ^ 4 ∧
      pderiv 2 (d4twoFace a b c d e) = C b * X 1 ^ 2 + C e * X 2 ^ 4 := by
  have h := two_eq_zero_mv (R := R)
  obtain ⟨h0, h1, h2⟩ := pderiv_d4twoFace_general a b c d e
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; linear_combination (C a * X 0) * h
  · rw [h1]; linear_combination (C b * X 1 * X 2 + 2 * C d * X 1 ^ 4) * h
  · rw [h2]; linear_combination (C c * X 1 * X 2 + 2 * C e * X 2 ^ 4) * h

end CharTwoDeriv

section CharThreeDeriv

variable [CharP R 3]

theorem charThree_three_eq_zero_mv : (3 : MvPolynomial (Fin 3) R) = 0 := by
  rw [← map_ofNat C 3, charThree_three_eq_zero, C_0]

/-- **Proposition 12.43.6, `D_4` at `p = 3`.** In characteristic 3, `∂_s g_F = 2 c s t` and
`∂_t g_F = c s^2` for `g_F = a r^2 + b s^3 + c s^2 t + d t^3`, and `∂_r g_F = 2 a r`. -/
theorem pderiv_d4threeFace (a b c d : R) :
    pderiv 0 (d4threeFace a b c d) = 2 * C a * X 0 ∧
      pderiv 1 (d4threeFace a b c d) = 2 * C c * (X 1 * X 2) ∧
      pderiv 2 (d4threeFace a b c d) = C c * X 1 ^ 2 := by
  have h := charThree_three_eq_zero_mv (R := R)
  obtain ⟨h0, h1, h2⟩ := pderiv_d4threeFace_general a b c d
  refine ⟨h0, ?_, ?_⟩
  · rw [h1]; linear_combination (C b * X 1 ^ 2) * h
  · rw [h2]; linear_combination (C d * X 2 ^ 2) * h

end CharThreeDeriv

end PDeriv


section Chart

variable {R : Type*} [CommRing R]

/-- **Lemma 12.43.14, part 2, the monomial rule.** In the chart `r = π r₂`, `s = π`, `t = s₁ t₂`
with `π = s₁^2 t₂`, a monomial `r^a s^b t^c` with `2a + 2b + c ≥ 4` and `a + b + c ≥ 2` is
`π^2 r₂^a s₁^(2a+2b+c-4) t₂^(a+b+c-2)`. -/
theorem chart_monomial (r₂ s₁ t₂ : R) (a b c : ℕ) (h1 : 4 ≤ 2 * a + 2 * b + c)
    (h2 : 2 ≤ a + b + c) :
    (s₁ ^ 2 * t₂ * r₂) ^ a * (s₁ ^ 2 * t₂) ^ b * (s₁ * t₂) ^ c =
      (s₁ ^ 2 * t₂) ^ 2 * (r₂ ^ a * s₁ ^ (2 * a + 2 * b + c - 4) * t₂ ^ (a + b + c - 2)) := by
  obtain ⟨i, hi⟩ : ∃ i, 2 * a + 2 * b + c = i + 4 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
  obtain ⟨j, hj⟩ : ∃ j, a + b + c = j + 2 := ⟨_, (Nat.sub_add_cancel h2).symm⟩
  have hl : (s₁ ^ 2 * t₂ * r₂) ^ a * (s₁ ^ 2 * t₂) ^ b * (s₁ * t₂) ^ c =
      r₂ ^ a * s₁ ^ (2 * a + 2 * b + c) * t₂ ^ (a + b + c) := by ring
  rw [hl, hi, hj, Nat.add_sub_cancel, Nat.add_sub_cancel]
  ring

/-- The polynomial `h₂` of Lemma 12.43.14, part 2, evaluated at `(r₂, s₁, t₂)`: the image of `g`
under the rule `r^a s^b t^c ↦ r₂^a s₁^(2a+2b+c-4) t₂^(a+b+c-2)`. -/
noncomputable def h2Eval {S : Type*} [CommRing S] [Algebra R S] (g : MvPolynomial (Fin 3) R)
    (r₂ s₁ t₂ : S) : S :=
  ∑ m ∈ g.support, algebraMap R S (g.coeff m) *
    (r₂ ^ m 0 * s₁ ^ (2 * m 0 + 2 * m 1 + m 2 - 4) * t₂ ^ (m 0 + m 1 + m 2 - 2))

/-- **Lemma 12.43.14, part 2.** If every exponent `(a, b, c)` of `g` has `2a + 2b + c ≥ 4` and
`a + b + c ≥ 2`, then `g(π r₂, π, s₁ t₂) = π^2 h₂(r₂, s₁, t₂)` with `π = s₁^2 t₂`. -/
theorem chart_aeval {S : Type*} [CommRing S] [Algebra R S] (g : MvPolynomial (Fin 3) R)
    (hg : ∀ m ∈ g.support, 4 ≤ 2 * m 0 + 2 * m 1 + m 2 ∧ 2 ≤ m 0 + m 1 + m 2) (r₂ s₁ t₂ : S) :
    aeval ![s₁ ^ 2 * t₂ * r₂, s₁ ^ 2 * t₂, s₁ * t₂] g = (s₁ ^ 2 * t₂) ^ 2 * h2Eval g r₂ s₁ t₂ := by
  rw [aeval_def, eval₂_eq', h2Eval, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [chart_monomial r₂ s₁ t₂ _ _ _ (hg m hm).1 (hg m hm).2]
  ring

/-- **Lemma 12.43.14, part 2, the chart identity.** With `r = π r₂`, `s = π`, `t = s₁ t₂`,
`e = π e₂`, `T = π T₂` and `π = s₁^2 t₂`, `e T - g = π^2 (e₂ T₂ - h₂)`. -/
theorem chart_identity {S : Type*} [CommRing S] [Algebra R S] (g : MvPolynomial (Fin 3) R)
    (hg : ∀ m ∈ g.support, 4 ≤ 2 * m 0 + 2 * m 1 + m 2 ∧ 2 ≤ m 0 + m 1 + m 2)
    (r₂ s₁ t₂ e₂ T₂ : S) :
    (s₁ ^ 2 * t₂ * e₂) * (s₁ ^ 2 * t₂ * T₂) - aeval ![s₁ ^ 2 * t₂ * r₂, s₁ ^ 2 * t₂, s₁ * t₂] g =
      (s₁ ^ 2 * t₂) ^ 2 * (e₂ * T₂ - h2Eval g r₂ s₁ t₂) := by
  rw [chart_aeval g hg]
  ring

/-- **Lemma 12.43.14, proof.** The chart is the composite of the `t`-chart `r = t r₁`,
`s = t s₁`, `e = t e₁`, `T = t T₁` of `Bl_z Q` and the `s₁`-chart `r₁ = s₁ r₂`, `t = s₁ t₂`,
`e₁ = s₁ e₂`, `T₁ = s₁ T₂` of the blowup at `z₁`. -/
theorem chart_composite (r₂ s₁ t₂ e₂ T₂ : R) :
    (s₁ * t₂) * (s₁ * r₂) = s₁ ^ 2 * t₂ * r₂ ∧ (s₁ * t₂) * s₁ = s₁ ^ 2 * t₂ ∧
      (s₁ * t₂) * (s₁ * e₂) = s₁ ^ 2 * t₂ * e₂ ∧ (s₁ * t₂) * (s₁ * T₂) = s₁ ^ 2 * t₂ * T₂ := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Lemma 12.43.14, part 3.** On the chart, `g = e T`, and the generators of `I` are
`e^3 = π^3 e₂^2 e₂` and `g^2 = π^3 e₂^2 (π T₂^2)`. So `I = π^3 e₂^2 (e₂, π T₂^2)`. -/
theorem chart_I_gens (π e₂ T₂ : R) :
    (π * e₂) ^ 3 = π ^ 3 * e₂ ^ 2 * e₂ ∧
      ((π * e₂) * (π * T₂)) ^ 2 = π ^ 3 * e₂ ^ 2 * (π * T₂ ^ 2) := by
  constructor <;> ring

/-- **Lemma 12.43.14, part 3.** If `e₂ T₂ = h₂` and `T₂` is a unit, then
`(e₂, π T₂^2) = (h₂, π)`. -/
theorem span_e2_eq {π e₂ T₂ h₂ : R} (hT : IsUnit T₂) (h : e₂ * T₂ = h₂) :
    Ideal.span {e₂, π * T₂ ^ 2} = Ideal.span {h₂, π} := by
  obtain ⟨u, rfl⟩ := hT
  have hinv : (u : R) * ↑u⁻¹ = 1 := u.mul_inv
  apply le_antisymm <;> rw [Ideal.span_le] <;>
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_span_pair]
  · exact ⟨⟨↑u⁻¹, 0, by linear_combination (-(↑u⁻¹ : R)) * h + e₂ * hinv⟩,
      ⟨0, (u : R) ^ 2, by ring⟩⟩
  · exact ⟨⟨u, 0, by linear_combination h⟩,
      ⟨0, (↑u⁻¹ : R) ^ 2, by linear_combination (π * (↑u * ↑u⁻¹ + 1)) * hinv⟩⟩

end Chart

section Representatives

variable {R : Type*} [CommRing R]

/-- The `E_8` forms `r^2 + s^3 + t^5` plus all the extra monomials of Artin's list, `r s t^3`,
`r s t^2`, `r t^3`, `r s t`, `s^2 t^3`, `s^2 t^2` and `s t^4`, with arbitrary coefficients
`c 0, ..., c 6`. Every `E_8` representative of Proposition 12.43.6 has this form. -/
def e8Form (c : Fin 7 → R) (r s t : R) : R :=
  r ^ 2 + s ^ 3 + t ^ 5 + c 0 * (r * s * t ^ 3) + c 1 * (r * s * t ^ 2) + c 2 * (r * t ^ 3) +
    c 3 * (r * s * t) + c 4 * (s ^ 2 * t ^ 3) + c 5 * (s ^ 2 * t ^ 2) + c 6 * (s * t ^ 4)

/-- The polynomial `β` of the data for `E_8`. -/
def e8Beta (c : Fin 7 → R) (r₂ t₂ : R) : R := t₂ ^ 3 + c 2 * (r₂ * t₂ ^ 2) + c 3 * (r₂ * t₂)

/-- The polynomial `γ` of the data for `E_8`. -/
def e8Gamma (c : Fin 7 → R) (r₂ s₁ t₂ : R) : R :=
  t₂ + c 0 * (r₂ * s₁ * t₂ ^ 3) + c 1 * (r₂ * t₂ ^ 2) + c 4 * (s₁ * t₂ ^ 3) + c 5 * t₂ ^ 2 +
    c 6 * t₂ ^ 3

/-- The polynomial `h₂ = r₂^2 + s₁ β + s₁^2 γ` for `E_8`. -/
def e8H2 (c : Fin 7 → R) (r₂ s₁ t₂ : R) : R :=
  r₂ ^ 2 + s₁ * e8Beta c r₂ t₂ + s₁ ^ 2 * e8Gamma c r₂ s₁ t₂

/-- **Data for the representatives, `E_8`.** On the chart, `e T - g = π^2 (e₂ T₂ - h₂)` with
`h₂ = r₂^2 + s₁ β + s₁^2 γ`. -/
theorem e8_chart (c : Fin 7 → R) (r₂ s₁ t₂ e₂ T₂ : R) :
    (s₁ ^ 2 * t₂ * e₂) * (s₁ ^ 2 * t₂ * T₂) - e8Form c (s₁ ^ 2 * t₂ * r₂) (s₁ ^ 2 * t₂) (s₁ * t₂) =
      (s₁ ^ 2 * t₂) ^ 2 * (e₂ * T₂ - e8H2 c r₂ s₁ t₂) := by
  simp only [e8Form, e8H2, e8Beta, e8Gamma]
  ring

/-- **Data for the representatives, `E_8`.** `β(0, t₂) = t₂^3`. -/
theorem e8Beta_zero (c : Fin 7 → R) (t₂ : R) : e8Beta c 0 t₂ = t₂ ^ 3 := by
  simp [e8Beta]

/-- **Data for the representatives, `E_8`.** `h₂(s₁ = 0) = r₂^2`. -/
theorem e8H2_s_zero (c : Fin 7 → R) (r₂ t₂ : R) : e8H2 c r₂ 0 t₂ = r₂ ^ 2 := by
  simp [e8H2]

/-- **Data for the representatives, `E_8^0`.** For `r^2 + s^3 + t^5`,
`h₂ = r₂^2 + s₁^2 t₂ + s₁ t₂^3`. -/
theorem e8H2_zero (r₂ s₁ t₂ : R) : e8H2 0 r₂ s₁ t₂ = r₂ ^ 2 + s₁ ^ 2 * t₂ + s₁ * t₂ ^ 3 := by
  simp [e8H2, e8Beta, e8Gamma]
  ring

/-- The `E_6` forms `r^2 + s^3 + t^4 + ε s^2 t^2` (`ε = 0` for `E_6^0`, `ε = 1` for `E_6^1` at
`p = 3`). -/
def e6Form (ε r s t : R) : R := r ^ 2 + s ^ 3 + t ^ 4 + ε * (s ^ 2 * t ^ 2)

/-- `h₂ = r₂^2 + s₁^2 t₂ + t₂^2 + ε s₁^2 t₂^2` for the forms `e6Form`. -/
def e6H2 (ε r₂ s₁ t₂ : R) : R := r₂ ^ 2 + s₁ ^ 2 * t₂ + t₂ ^ 2 + ε * (s₁ ^ 2 * t₂ ^ 2)

/-- **Data for the representatives, `E_6` with `p` odd.** The chart identity. -/
theorem e6_chart (ε r₂ s₁ t₂ e₂ T₂ : R) :
    (s₁ ^ 2 * t₂ * e₂) * (s₁ ^ 2 * t₂ * T₂) - e6Form ε (s₁ ^ 2 * t₂ * r₂) (s₁ ^ 2 * t₂) (s₁ * t₂) =
      (s₁ ^ 2 * t₂) ^ 2 * (e₂ * T₂ - e6H2 ε r₂ s₁ t₂) := by
  simp only [e6Form, e6H2]
  ring

/-- **Proposition 12.43.19, (D1).** `h₂ ≡ r₂^2` modulo `t₂`. -/
theorem e6H2_mod_t (ε r₂ s₁ t₂ : R) :
    e6H2 ε r₂ s₁ t₂ = r₂ ^ 2 + t₂ * (s₁ ^ 2 + t₂ + ε * (s₁ ^ 2 * t₂)) := by
  simp only [e6H2]
  ring

/-- **Proposition 12.43.19, (D2), and Exercise 4.** `h₂(s₁ = 0) = r₂^2 + t₂^2`. -/
theorem e6H2_s_zero (ε r₂ t₂ : R) : e6H2 ε r₂ 0 t₂ = r₂ ^ 2 + t₂ ^ 2 := by
  simp [e6H2]

/-- The `E_6` representatives at `p = 2`, `r^2 + s^3 + r t^2 + t^5 + t^6 + ε (r s t + s t^4)`. -/
def e6twoForm (ε r s t : R) : R :=
  r ^ 2 + s ^ 3 + r * t ^ 2 + t ^ 5 + t ^ 6 + ε * (r * s * t + s * t ^ 4)

/-- `h₂` for the forms `e6twoForm`. -/
def e6twoH2 (ε r₂ s₁ t₂ : R) : R :=
  r₂ ^ 2 + r₂ * t₂ + s₁ ^ 2 * t₂ + s₁ * t₂ ^ 3 + s₁ ^ 2 * t₂ ^ 4 +
    ε * (r₂ * s₁ * t₂ + s₁ ^ 2 * t₂ ^ 3)

/-- **Data for the representatives, `E_6` at `p = 2`.** The chart identity. It holds in every
characteristic. -/
theorem e6two_chart (ε r₂ s₁ t₂ e₂ T₂ : R) :
    (s₁ ^ 2 * t₂ * e₂) * (s₁ ^ 2 * t₂ * T₂) -
        e6twoForm ε (s₁ ^ 2 * t₂ * r₂) (s₁ ^ 2 * t₂) (s₁ * t₂) =
      (s₁ ^ 2 * t₂) ^ 2 * (e₂ * T₂ - e6twoH2 ε r₂ s₁ t₂) := by
  simp only [e6twoForm, e6twoH2]
  ring

/-- **Proposition 12.43.19, (D1), at `p = 2`.** `h₂ ≡ r₂^2` modulo `t₂`. -/
theorem e6twoH2_mod_t (ε r₂ s₁ t₂ : R) :
    e6twoH2 ε r₂ s₁ t₂ = r₂ ^ 2 + t₂ * (r₂ + s₁ ^ 2 + s₁ * t₂ ^ 2 + s₁ ^ 2 * t₂ ^ 3 +
      ε * (r₂ * s₁ + s₁ ^ 2 * t₂ ^ 2)) := by
  simp only [e6twoH2]
  ring

/-- **Proposition 12.43.19, (D2), at `p = 2`.** `h₂(s₁ = 0) = r₂ (r₂ + t₂)`. -/
theorem e6twoH2_s_zero (ε r₂ t₂ : R) : e6twoH2 ε r₂ 0 t₂ = r₂ * (r₂ + t₂) := by
  simp [e6twoH2]
  ring

/-- **Proposition 12.43.19, (D2).** Over a field with `2 ≠ 0`, the form `r₂^2 + t₂^2` is not a
multiple `λ l^2` of the square of a linear form `l = ρ r₂ + θ t₂`. -/
theorem not_sq_form {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ ∃ lam ρ θ : K, ∀ x y : K, x ^ 2 + y ^ 2 = lam * (ρ * x + θ * y) ^ 2 := by
  rintro ⟨lam, ρ, θ, h⟩
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have hρ : lam * ρ ^ 2 = 1 := by linear_combination -h10
  have hθ : lam * θ ^ 2 = 1 := by linear_combination -h01
  have hprod : 2 * (lam * ρ * θ) = 0 := by linear_combination -h11 + h10 + h01
  have hz : lam * ρ * θ = 0 := (mul_eq_zero.mp hprod).resolve_left h2
  have : (lam * ρ ^ 2) * (lam * θ ^ 2) = 1 := by rw [hρ, hθ, one_mul]
  have h0 : (lam * ρ ^ 2) * (lam * θ ^ 2) = (lam * ρ * θ) ^ 2 := by ring
  rw [h0, hz] at this
  norm_num at this

end Representatives

section PropEighteen

variable {R : Type*} [CommRing R]

/-- **Proposition 12.43.18, proof.** With `h₂ = r₂^2 + u s₁`, `u ψ = -1` and
`s₁' = s₁ - ψ r₂^2`, we have `h₂ = u s₁'`. -/
theorem h2_eq_mul_s1' {u ψ r₂ s₁ : R} (h : u * ψ = -1) :
    r₂ ^ 2 + u * s₁ = u * (s₁ - ψ * r₂ ^ 2) := by
  linear_combination r₂ ^ 2 * h

/-- **Proposition 12.43.18, proof.** `(h₂) = (s₁')` when `u ψ = -1`. -/
theorem span_h2_eq {u ψ r₂ s₁ : R} (h : u * ψ = -1) :
    Ideal.span {r₂ ^ 2 + u * s₁} = Ideal.span {s₁ - ψ * r₂ ^ 2} := by
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨u, by linear_combination r₂ ^ 2 * h⟩
  · rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨-ψ, by linear_combination s₁ * h⟩

/-- **Proposition 12.43.18 and Exercise 6.** `(s₁', s₁^2) = (s₁', r₂^4)` when `u ψ = -1`. -/
theorem span_s1'_sq {u ψ r₂ s₁ : R} (h : u * ψ = -1) :
    Ideal.span {s₁ - ψ * r₂ ^ 2, s₁ ^ 2} = Ideal.span {s₁ - ψ * r₂ ^ 2, r₂ ^ 4} := by
  apply le_antisymm <;> rw [Ideal.span_le] <;>
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_span_pair]
  · exact ⟨⟨1, 0, by ring⟩, ⟨s₁ + ψ * r₂ ^ 2, ψ ^ 2, by ring⟩⟩
  · exact ⟨⟨1, 0, by ring⟩, ⟨-(u ^ 2 * (s₁ + ψ * r₂ ^ 2)), u ^ 2,
      by linear_combination (r₂ ^ 4 * (u * ψ - 1)) * h⟩⟩

/-- **Proposition 12.43.18, proof.** With `f = γ' r₂ + δ s₁`, `γ' = γ₁ r₂ + γ₂ s₁` and
`s₁ = s₁' + ψ r₂^2`, `f = (δ ψ + γ₁) r₂^2 + δ s₁' + γ₂ r₂ s₁' + γ₂ ψ r₂^3`. -/
theorem prop_12_43_18_expansion (γ₁ γ₂ δ ψ r₂ s₁' : R) :
    (γ₁ * r₂ + γ₂ * (s₁' + ψ * r₂ ^ 2)) * r₂ + δ * (s₁' + ψ * r₂ ^ 2) =
      (δ * ψ + γ₁) * r₂ ^ 2 + δ * s₁' + γ₂ * r₂ * s₁' + γ₂ * ψ * r₂ ^ 3 := by
  ring

/-- **Proposition 12.43.19, Step 6.** With `t_a = λ l₊ + κ s₁`, `l₊ = ρ r₂ + θ t₂` and
`κ = κ₁ r₂ + κ₂ t₂`, `t_a = (λ ρ + κ₁ s₁) r₂ + (λ θ + κ₂ s₁) t₂`. -/
theorem prop_12_43_19_step6 (lam ρ θ κ₁ κ₂ r₂ s₁ t₂ : R) :
    lam * (ρ * r₂ + θ * t₂) + (κ₁ * r₂ + κ₂ * t₂) * s₁ =
      (lam * ρ + κ₁ * s₁) * r₂ + (lam * θ + κ₂ * s₁) * t₂ := by
  ring

end PropEighteen

section ExampleTwelve

/-- The rays of Example 12.43.12, in the coordinates `(r, s, t, e)`. -/
def rayA : Fin 4 → ℤ := ![1, 0, 0, 0]
/-- The ray `b = e_s`. -/
def rayB : Fin 4 → ℤ := ![0, 1, 0, 0]
/-- The ray `c = e_t`. -/
def rayC : Fin 4 → ℤ := ![0, 0, 1, 0]
/-- The ray `d = e_e`. -/
def rayD : Fin 4 → ℤ := ![0, 0, 0, 1]
/-- The ray `l = lift(6, 4, 3) = (6, 4, 3, 6)`. -/
def rayL : Fin 4 → ℤ := ![6, 4, 3, 6]
/-- The ray `v₁ = (2, 2, 1, 2)`. -/
def rayV1 : Fin 4 → ℤ := ![2, 2, 1, 2]
/-- The ray `v₂ = (1, 1, 1, 1)`. -/
def rayV2 : Fin 4 → ℤ := ![1, 1, 1, 1]
/-- The ray `v₃ = (4, 3, 2, 4)`. -/
def rayV3 : Fin 4 → ℤ := ![4, 3, 2, 4]
/-- The ray `v₄ = (3, 2, 2, 3)`. -/
def rayV4 : Fin 4 → ℤ := ![3, 2, 2, 3]
/-- The ray `v₅ = (2, 1, 1, 2)`. -/
def rayV5 : Fin 4 → ℤ := ![2, 1, 1, 2]

/-- The order `min(2 u_r, 3 u_s, 4 u_t)` of `g = r^2 + s^3 + t^4` at a ray. -/
def ordE6 (u : Fin 4 → ℤ) : ℤ := min (2 * u 0) (min (3 * u 1) (4 * u 2))

/-- **Example 12.43.12.** `ord_u g = 12` at `u = (6, 4, 3)`, so `lift(u) = (6, 4, 3, 6)`. -/
theorem ordE6_l : ordE6 rayL = 12 ∧ 2 * rayL 3 = ordE6 rayL := by decide

/-- **Example 12.43.12.** The star subdivision identities in integer form: `3 v₁ = l + 2 b`,
`2 v₂ = v₁ + c`, `2 v₃ = v₁ + l`, `2 v₄ = l + c`, `2 v₅ = v₄ + a + d`, `6 v₂ = l + 2 b + 3 c` and
`4 v₅ = l + 2 a + c + 2 d`. -/
theorem star_identities :
    3 • rayV1 = rayL + 2 • rayB ∧ 2 • rayV2 = rayV1 + rayC ∧ 2 • rayV3 = rayV1 + rayL ∧
      2 • rayV4 = rayL + rayC ∧ 2 • rayV5 = rayV4 + rayA + rayD ∧
      6 • rayV2 = rayL + 2 • rayB + 3 • rayC ∧ 4 • rayV5 = rayL + 2 • rayA + rayC + 2 • rayD := by
  decide

/-- **Example 12.43.12.** The orders on the rays: `0` on `a, b, c, d`, and `12, 4, 2, 8, 6, 3` on
`l, v₁, ..., v₅`. -/
theorem ordE6_rays :
    ordE6 rayA = 0 ∧ ordE6 rayB = 0 ∧ ordE6 rayC = 0 ∧ ordE6 rayD = 0 ∧ ordE6 rayL = 12 ∧
      ordE6 rayV1 = 4 ∧ ordE6 rayV2 = 2 ∧ ordE6 rayV3 = 8 ∧ ordE6 rayV4 = 6 ∧
      ordE6 rayV5 = 3 := by
  decide

/-- The matrix whose rows are four rays. -/
def coneMat (u₁ u₂ u₃ u₄ : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![u₁, u₂, u₃, u₄]

theorem det_coneMat (u₁ u₂ u₃ u₄ : Fin 4 → ℤ) :
    (coneMat u₁ u₂ u₃ u₄).det =
      u₁ 0 * (u₂ 1 * (u₃ 2 * u₄ 3 - u₃ 3 * u₄ 2) - u₂ 2 * (u₃ 1 * u₄ 3 - u₃ 3 * u₄ 1) +
          u₂ 3 * (u₃ 1 * u₄ 2 - u₃ 2 * u₄ 1)) -
        u₁ 1 * (u₂ 0 * (u₃ 2 * u₄ 3 - u₃ 3 * u₄ 2) - u₂ 2 * (u₃ 0 * u₄ 3 - u₃ 3 * u₄ 0) +
          u₂ 3 * (u₃ 0 * u₄ 2 - u₃ 2 * u₄ 0)) +
        u₁ 2 * (u₂ 0 * (u₃ 1 * u₄ 3 - u₃ 3 * u₄ 1) - u₂ 1 * (u₃ 0 * u₄ 3 - u₃ 3 * u₄ 0) +
          u₂ 3 * (u₃ 0 * u₄ 1 - u₃ 1 * u₄ 0)) -
        u₁ 3 * (u₂ 0 * (u₃ 1 * u₄ 2 - u₃ 2 * u₄ 1) - u₂ 1 * (u₃ 0 * u₄ 2 - u₃ 2 * u₄ 0) +
          u₂ 2 * (u₃ 0 * u₄ 1 - u₃ 1 * u₄ 0)) := by
  have e12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have e22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have e32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  simp only [coneMat]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, e12, e22, e32]
  ring


/-- **Example 12.43.12.** The three determinants stated in the example: `det(d, v₂, v₃, l) = 1`,
`det(d, a, v₃, l) = -1` and `det(a, v₅, v₄, l) = -1`, and with the rows in the order of the
cones, `det(d, v₂, l, v₃) = -1`, `det(d, a, l, v₃) = 1` and `det(a, v₄, l, v₅) = -1`. -/
theorem det_stated :
    (coneMat rayD rayV2 rayV3 rayL).det = 1 ∧ (coneMat rayD rayA rayV3 rayL).det = -1 ∧
      (coneMat rayA rayV5 rayV4 rayL).det = -1 ∧ (coneMat rayD rayV2 rayL rayV3).det = -1 ∧
      (coneMat rayD rayA rayL rayV3).det = 1 ∧ (coneMat rayA rayV4 rayL rayV5).det = -1 := by
  simp only [det_coneMat]
  decide

/-- **Example 12.43.12.** The four cones of `Φ₀`, `R_e = (a, b, c, l)`, `cell(r^2) = (d, b, c, l)`,
`cell(s^3) = (d, a, c, l)` and `cell(t^4) = (d, a, b, l)`, have the indices `6, 6, 4, 3`. -/
theorem det_Phi0 :
    (coneMat rayA rayB rayC rayL).det = 6 ∧ (coneMat rayD rayB rayC rayL).det = -6 ∧
      (coneMat rayD rayA rayC rayL).det = 4 ∧ (coneMat rayD rayA rayB rayL).det = -3 := by
  simp only [det_coneMat]
  decide

/-- **Example 12.43.12.** The 21 cones of the subdivision are regular: each has determinant `± 1`.
The rows are listed as in the example: the six cones of `R_e`, the six cones of `cell(r^2)`, the
three cones of `cell(t^4)` and the six cones of `cell(s^3)`. -/
theorem det_cones :
    (coneMat rayA rayC rayV4 rayV2).det = 1 ∧
      (coneMat rayA rayV4 rayL rayV2).det = 1 ∧
      (coneMat rayA rayV2 rayL rayV3).det = 1 ∧
      (coneMat rayA rayV2 rayV1 rayV3).det = -1 ∧
      (coneMat rayA rayB rayC rayV2).det = 1 ∧
      (coneMat rayA rayB rayV2 rayV1).det = 1 ∧
      (coneMat rayD rayC rayV4 rayV2).det = -1 ∧
      (coneMat rayD rayV4 rayL rayV2).det = -1 ∧
      (coneMat rayD rayV2 rayL rayV3).det = -1 ∧
      (coneMat rayD rayV2 rayV1 rayV3).det = 1 ∧
      (coneMat rayD rayB rayC rayV2).det = -1 ∧
      (coneMat rayD rayB rayV2 rayV1).det = -1 ∧
      (coneMat rayD rayA rayL rayV3).det = 1 ∧
      (coneMat rayD rayA rayV1 rayV3).det = -1 ∧
      (coneMat rayD rayA rayB rayV1).det = -1 ∧
      (coneMat rayA rayC rayV4 rayV5).det = -1 ∧
      (coneMat rayD rayC rayV4 rayV5).det = 1 ∧
      (coneMat rayD rayA rayC rayV5).det = 1 ∧
      (coneMat rayA rayV4 rayL rayV5).det = -1 ∧
      (coneMat rayD rayV4 rayL rayV5).det = 1 ∧
      (coneMat rayD rayA rayL rayV5).det = -1 := by
  simp only [det_coneMat]
  decide

/-- **Example 12.43.12.** In the chart of the cone `(a, b, c, v₂)`, with `r = x₁ x₄`, `s = x₂ x₄`,
`t = x₃ x₄` and `e = x₄`, `g = x₄^2 (x₁^2 + x₂^3 x₄ + x₃^4 x₄^2)`. -/
theorem exampleChart_Re {R : Type*} [CommRing R] (x₁ x₂ x₃ x₄ : R) :
    (x₁ * x₄) ^ 2 + (x₂ * x₄) ^ 3 + (x₃ * x₄) ^ 4 =
      x₄ ^ 2 * (x₁ ^ 2 + x₂ ^ 3 * x₄ + x₃ ^ 4 * x₄ ^ 2) := by
  ring

/-- **Example 12.43.12.** In the chart of the cone `(d, a, l, v₃)`, with `r = x₂ x₃^6 x₄^4`,
`s = x₃^4 x₄^3`, `t = x₃^3 x₄^2` and `e = x₁ x₃^6 x₄^4`, `g = x₃^12 x₄^8 (x₂^2 + x₄ + 1)`. -/
theorem exampleChart_t4 {R : Type*} [CommRing R] (x₂ x₃ x₄ : R) :
    (x₂ * x₃ ^ 6 * x₄ ^ 4) ^ 2 + (x₃ ^ 4 * x₄ ^ 3) ^ 3 + (x₃ ^ 3 * x₄ ^ 2) ^ 4 =
      x₃ ^ 12 * x₄ ^ 8 * (x₂ ^ 2 + x₄ + 1) := by
  ring

end ExampleTwelve

section PropTwentyOne

variable {R : Type*} [CommRing R]

/-- A binary cubic form `c(s, t) = c₀ s^3 + c₁ s^2 t + c₂ s t^2 + c₃ t^3`. -/
def cubic (c : Fin 4 → R) (s t : R) : R :=
  c 0 * s ^ 3 + c 1 * (s ^ 2 * t) + c 2 * (s * t ^ 2) + c 3 * t ^ 3

/-- **Proposition 12.43.21, Step 2, chart `e`.** With `r = e r₁`, `s = e s₁`, `t = e t₁` and
`T = e T₁`, `e T - r^2 - c(s, t) = e^2 (T₁ - r₁^2 - e c(s₁, t₁))`. -/
theorem d4Chart_e (c : Fin 4 → R) (e r₁ s₁ t₁ T₁ : R) :
    e * (e * T₁) - (e * r₁) ^ 2 - cubic c (e * s₁) (e * t₁) =
      e ^ 2 * (T₁ - r₁ ^ 2 - e * cubic c s₁ t₁) := by
  simp only [cubic]; ring

/-- **Proposition 12.43.21, Step 2, chart `T`.** `F = T^2 (e₁ - r₁^2 - T c(s₁, t₁))`. -/
theorem d4Chart_T (c : Fin 4 → R) (T e₁ r₁ s₁ t₁ : R) :
    (T * e₁) * T - (T * r₁) ^ 2 - cubic c (T * s₁) (T * t₁) =
      T ^ 2 * (e₁ - r₁ ^ 2 - T * cubic c s₁ t₁) := by
  simp only [cubic]; ring

/-- **Proposition 12.43.21, Step 2, chart `r`.** `F = r^2 (e₁ T₁ - 1 - r c(s₁, t₁))`. -/
theorem d4Chart_r (c : Fin 4 → R) (r e₁ T₁ s₁ t₁ : R) :
    (r * e₁) * (r * T₁) - r ^ 2 - cubic c (r * s₁) (r * t₁) =
      r ^ 2 * (e₁ * T₁ - 1 - r * cubic c s₁ t₁) := by
  simp only [cubic]; ring

/-- **Proposition 12.43.21, Step 2, chart `s`.** `F = s^2 (e₁ T₁ - r₁^2 - s c(1, t₁))`. -/
theorem d4Chart_s (c : Fin 4 → R) (s e₁ T₁ r₁ t₁ : R) :
    (s * e₁) * (s * T₁) - (s * r₁) ^ 2 - cubic c s (s * t₁) =
      s ^ 2 * (e₁ * T₁ - r₁ ^ 2 - s * cubic c 1 t₁) := by
  simp only [cubic]; ring

/-- **Proposition 12.43.21, Step 2, chart `t`.** `F = t^2 (e₁ T₁ - r₁^2 - t σ(s₁))` with
`σ(s₁) = c(s₁, 1)`. -/
theorem d4Chart_t (c : Fin 4 → R) (t e₁ T₁ r₁ s₁ : R) :
    (t * e₁) * (t * T₁) - (t * r₁) ^ 2 - cubic c (t * s₁) t =
      t ^ 2 * (e₁ * T₁ - r₁ ^ 2 - t * cubic c s₁ 1) := by
  simp only [cubic]; ring

/-- The derivative of `σ = X^3 + X^2 + 1` is `3 X^2 + 2 X` in any characteristic. -/
theorem sigma_derivative :
    Polynomial.derivative (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial R) =
      3 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
  simp
  rw [show (Polynomial.C 2 : Polynomial R) = 2 from map_ofNat Polynomial.C 2]
  ring

/-- **Proposition 12.43.21, Step 1.** For `c = s^3 + s^2 t + t^3`, `σ(s₁) = s₁^3 + s₁^2 + 1`, and in
characteristic `3` its derivative is `σ' = 2 s₁`. -/
theorem sigma_three_derivative [CharP R 3] :
    Polynomial.derivative (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial R) =
      2 * Polynomial.X := by
  have h3 : (3 : Polynomial R) = 0 := by
    rw [← map_ofNat Polynomial.C 3, charThree_three_eq_zero (R := R), Polynomial.C_0]
  rw [sigma_derivative]
  linear_combination Polynomial.X ^ 2 * h3

/-- **Proposition 12.43.21, Step 1.** `c(1, 0) = c(0, 1) = 1` for `c = s^3 + t^3` and for
`c = s^3 + s^2 t + t^3`. -/
theorem cubic_one_zero (ε : R) :
    (1 : R) ^ 3 + ε * (1 ^ 2 * 0) + 0 ^ 3 = 1 ∧ (0 : R) ^ 3 + ε * (0 ^ 2 * 1) + 1 ^ 3 = 1 := by
  constructor <;> ring

/-- The quadric `Φ = x₄ x₅ - x₁^2 - x₂ x₃` of Proposition 12.43.21, Step 4, with the variables
`X 0, ..., X 4` for `x₁, ..., x₅`. -/
noncomputable def quadPhi : MvPolynomial (Fin 5) R := X 3 * X 4 - X 0 ^ 2 - X 1 * X 2

/-- **Proposition 12.43.21, Step 4.** The gradient of `Φ` is `(-2 x₁, -x₃, -x₂, x₅, x₄)`. -/
theorem pderiv_quadPhi :
    pderiv 0 (quadPhi : MvPolynomial (Fin 5) R) = -(2 * X 0) ∧
      pderiv 1 (quadPhi : MvPolynomial (Fin 5) R) = -X 2 ∧
      pderiv 2 (quadPhi : MvPolynomial (Fin 5) R) = -X 1 ∧
      pderiv 3 (quadPhi : MvPolynomial (Fin 5) R) = X 4 ∧
      pderiv 4 (quadPhi : MvPolynomial (Fin 5) R) = X 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [quadPhi, pderiv_X, Derivation.leibniz_pow, Derivation.leibniz]

/-- **Proposition 12.43.21, Step 4, Euler's identity.** `∑ x_l ∂_l Φ = 2 Φ`. -/
theorem euler_Phi (x : Fin 5 → R) :
    x 0 * (-(2 * x 0)) + x 1 * (-x 2) + x 2 * (-x 1) + x 3 * x 4 + x 4 * x 3 =
      2 * (x 3 * x 4 - x 0 ^ 2 - x 1 * x 2) := by
  ring

/-- **Proposition 12.43.21, Step 4.** If `2 ≠ 0` in a domain, the gradient of `Φ` vanishes only at
`x = 0`. -/
theorem grad_Phi_eq_zero {K : Type*} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    (x : Fin 5 → K) (h : -(2 * x 0) = 0 ∧ -x 2 = 0 ∧ -x 1 = 0 ∧ x 4 = 0 ∧ x 3 = 0) : x = 0 := by
  obtain ⟨h0, h2', h1, h4, h3⟩ := h
  have h0' : x 0 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left h2
  funext i
  fin_cases i
  · exact h0'
  · exact neg_eq_zero.mp h1
  · exact neg_eq_zero.mp h2'
  · exact h3
  · exact h4

end PropTwentyOne

end Singularity.T8GermsDE
