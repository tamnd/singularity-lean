/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.SetNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Singularity.Valuation.T8KernelOneCrit

/-!
# The algebra of case (R) of the kernel K1

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the Lean items L1 to L8 of Section 9 of the research note on Core R of the kernel K1, in the form that the referee report on that note (Sections 8 and 10) approves.

The coordinates of `A^4_k` are `x, y, w, z`, that is `X 0, X 1, X 2, X 3` in `MvPolynomial (Fin 4) K`, as in `Singularity/Valuation/T8KernelOneCaseS.lean`. The polynomial of case (R) is `F_R = z^p + (w^2 - y^3)^2 + x w^5`. Its part without `x` is `f_0 = z^p + (w^2 - y^3)^2`, so `F_R = f_0 + x w^5`.

## Main definitions and results

* `caseRPoly K p`, `caseRBase K p`: the polynomials `F_R` and `f_0`.
* `caseRPoly_expand`, `coreR_expand`: Item L1. The expansion `F_R = (z^p + y^6) - 2 y^3 w^2 + w^4 + x w^5` (Lemma 3.1, part 2, of the note).
* `pderiv_zero_caseRBase`: the part of `F_R` of `w`-degree at most 4 does not contain `x`.
* `pderiv_caseRPoly_x`, `pderiv_caseRPoly_y`, `pderiv_caseRPoly_w`, `pderiv_caseRPoly_z`: the partial derivatives of `F_R`.
* `iterate_pderiv_w_three`, `iterate_pderiv_w_four`: Item L2. The third `w`-derivative of `F_R` is `12 w (2 + 5 x w)`, and the fourth is `24 + 120 x w` (Lemma 3.1, part 1).
* `eval_iterate_three_eq_zero_iff`, `eval_iterate_four_ne_zero`: Lemma 3.1, parts 1 and 3, in characteristic `p ≥ 5`, at the points where `2 + 5 x w ≠ 0` and on `L = V(y, w, z)`.
* `coreR_tschirnhausen_of_mul`, `coreR_tschirnhausen`: Item L3, the Tschirnhausen form of the second stage (Section 3.3 of the note).
* `coreR_initial_value`, `coreR_initial_nondeg`: Item L4. On the torus the initial forms of the second stage have no common zero (Section 3.3).
* `coreR_crit`, `caseRPoly_sing_iff`: Item L5, and Lemma 2.1, part 1. In characteristic `p ≥ 5` the singular points of `V(F_R)` are the points of `L`.
* `coreR_graph_free`, `forall_add_mul_eq_zero_iff`, `rename_add_X_mul_eq_zero`, `caseRPoly_eq_rename`, `exists_add_smul_eq_zero_iff`: Item L6. The coordinate `x` is a free variable (Lemma 3.2, parts 1 to 3).
* `target2_q_crit`, `g0_q_crit_zmod7`: Item L7, the point `q` of Target 2 for `p = 7` (Section 5 of the note).
* `caseR_weight_eq`, `caseR_weight_lt`: Lemma 4.1 of the note, in the form T5 of the referee report.
* `exists_eq_of_disjoint`, `not_nonempty_of_forall_lt`: Item L8, the combinatorial core of Lemma 6.1 of the note, in the form T8 of the referee report.

## The corrections of the referee report

* Lemma 3.1 holds for `p ≥ 5` (statement T1 of the report). Here the results on Lemma 3.1 have the hypotheses `[CharP K p] (hp : 5 ≤ p)`. The identities themselves hold over each commutative ring.
* Item L4 of the note has the hypothesis `2 ≠ 0`. It is not necessary: in characteristic 2 the hypothesis `2 w^2 + y^9/3 = 0` gives `y = 0`. So `coreR_initial_nondeg` has only the hypothesis `3 ≠ 0`.
* Item L8 of the note is informal. Here it is a statement on sets. Lemma 6.1 is in the form T8 of the report: some component `c` of some center has `v_c(G) = v_c(D)`.

## References

* The research note on Core R of the kernel K1, Lemmas 2.1, 3.1, 3.2, 4.1 and 6.1, Sections 3.3 and 5, and Section 9, Items L1 to L8.
* The referee report on that note, Sections 3, 4.1, 7.1, 8 and 10 (statements T1, T3, T5 and T8).
* The handbook, Volume 9, Section 12.16. The handbook items for these results are not merged yet.
-/

open MvPolynomial

namespace Singularity.T8KernelOneCaseR

section Polys

variable (K : Type*) [CommRing K] (p : ℕ)

/-- The polynomial `F_R = z^p + (w^2 - y^3)^2 + x w^5` of case (R) in `K[x, y, w, z]`, with `x = X 0`, `y = X 1`, `w = X 2` and `z = X 3`. -/
noncomputable def caseRPoly : MvPolynomial (Fin 4) K :=
  X 3 ^ p + (X 2 ^ 2 - X 1 ^ 3) ^ 2 + X 0 * X 2 ^ 5

/-- The part `f_0 = z^p + (w^2 - y^3)^2` of `F_R` without `x`, in `K[x, y, w, z]`. -/
noncomputable def caseRBase : MvPolynomial (Fin 4) K :=
  X 3 ^ p + (X 2 ^ 2 - X 1 ^ 3) ^ 2

/-- `F_R = f_0 + x w^5`. -/
theorem caseRPoly_eq_base_add : caseRPoly K p = caseRBase K p + X 0 * X 2 ^ 5 := rfl

/-- **Item L1 of the note.** The expansion `F_R = (z^p + y^6) + (-2 y^3) w^2 + w^4 + x w^5` in `K[x, y, w, z]`. So, as a polynomial in `w`, the coefficients of `F_R` are `a_0 = z^p + y^6`, `a_1 = 0`, `a_2 = -2 y^3`, `a_3 = 0`, `a_4 = 1` and `a_5 = x` (Lemma 3.1, part 2). -/
theorem caseRPoly_expand :
    caseRPoly K p = (X 3 ^ p + X 1 ^ 6) + (-2 * X 1 ^ 3) * X 2 ^ 2 + X 2 ^ 4 + X 0 * X 2 ^ 5 := by
  unfold caseRPoly
  ring

/-- The part `f_0` of `F_R` does not contain `x`: its partial derivative in `x` is zero. So the coefficients `a_0, ..., a_4` of Item L1 do not contain `x`, and the coefficient ideal of Lemma 3.1, part 2, does not contain `x`. -/
theorem pderiv_zero_caseRBase : pderiv 0 (caseRBase K p) = 0 := by
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  simp only [caseRBase, map_add, map_sub, pderiv_pow, pderiv_X_of_ne h1, pderiv_X_of_ne h2,
    pderiv_X_of_ne h3, mul_zero, sub_zero, add_zero]

end Polys

/-- **Item L1 of the note, in the form of the note.** For elements `x, y, w, z` of a commutative ring, `z^p + (w^2 - y^3)^2 + x w^5 = (z^p + y^6) + (-2 y^3) w^2 + w^4 + x w^5`. -/
theorem coreR_expand {R : Type*} [CommRing R] (p : ℕ) (x y w z : R) :
    z ^ p + (w ^ 2 - y ^ 3) ^ 2 + x * w ^ 5
      = (z ^ p + y ^ 6) + (-2 * y ^ 3) * w ^ 2 + w ^ 4 + x * w ^ 5 := by
  ring

section Derivatives

variable (K : Type*) [CommRing K] (p : ℕ)

/-- The partial derivative of a numeral is zero. -/
theorem pderiv_ofNat {σ : Type*} (i : σ) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat n) : MvPolynomial σ K) = 0 := by
  rw [← map_ofNat (C : K →+* MvPolynomial σ K) n, pderiv_C]

/-- The partial derivative of `F_R` in `x` is `w^5`. -/
theorem pderiv_caseRPoly_x : pderiv 0 (caseRPoly K p) = X 2 ^ 5 := by
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  simp only [caseRPoly, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne h1, pderiv_X_of_ne h2, pderiv_X_of_ne h3]
  ring

/-- The partial derivative of `F_R` in `y` is `-6 y^2 (w^2 - y^3)`. -/
theorem pderiv_caseRPoly_y : pderiv 1 (caseRPoly K p) = -6 * X 1 ^ 2 * (X 2 ^ 2 - X 1 ^ 3) := by
  have h0 : (0 : Fin 4) ≠ 1 := by decide
  have h2 : (2 : Fin 4) ≠ 1 := by decide
  have h3 : (3 : Fin 4) ≠ 1 := by decide
  simp only [caseRPoly, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne h0, pderiv_X_of_ne h2, pderiv_X_of_ne h3]
  push_cast
  ring

/-- The partial derivative of `F_R` in `w` is `4 w (w^2 - y^3) + 5 x w^4`. -/
theorem pderiv_caseRPoly_w :
    pderiv 2 (caseRPoly K p) = 4 * X 2 * (X 2 ^ 2 - X 1 ^ 3) + 5 * X 0 * X 2 ^ 4 := by
  have h0 : (0 : Fin 4) ≠ 2 := by decide
  have h1 : (1 : Fin 4) ≠ 2 := by decide
  have h3 : (3 : Fin 4) ≠ 2 := by decide
  simp only [caseRPoly, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne h0, pderiv_X_of_ne h1, pderiv_X_of_ne h3]
  push_cast
  ring

/-- The partial derivative of `F_R` in `z` is `p z^(p - 1)`. -/
theorem pderiv_caseRPoly_z : pderiv 3 (caseRPoly K p) = (p : MvPolynomial (Fin 4) K) * X 3 ^ (p - 1) := by
  have h0 : (0 : Fin 4) ≠ 3 := by decide
  have h1 : (1 : Fin 4) ≠ 3 := by decide
  have h2 : (2 : Fin 4) ≠ 3 := by decide
  simp only [caseRPoly, map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne h0, pderiv_X_of_ne h1, pderiv_X_of_ne h2]
  ring

/-- In characteristic `p`, the partial derivative of `F_R` in `z` is zero. -/
theorem pderiv_caseRPoly_z_eq_zero [CharP K p] : pderiv 3 (caseRPoly K p) = 0 := by
  rw [pderiv_caseRPoly_z]
  have : (p : MvPolynomial (Fin 4) K) = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial (Fin 4) K), CharP.cast_eq_zero, map_zero]
  rw [this, zero_mul]

/-- **Item L2 of the note.** The third partial derivative of `F_R` in `w` is `24 w + 60 x w^2 = 12 w (2 + 5 x w)` (Lemma 3.1, part 1). This holds over each commutative ring. -/
theorem iterate_pderiv_w_three :
    (pderiv 2)^[3] (caseRPoly K p) = 12 * X 2 * (2 + 5 * X 0 * X 2) := by
  have h0 : (0 : Fin 4) ≠ 2 := by decide
  have h1 : (1 : Fin 4) ≠ 2 := by decide
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [pderiv_caseRPoly_w]
  simp only [map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_X_self, pderiv_X_of_ne h0,
    pderiv_X_of_ne h1, pderiv_ofNat, Derivation.map_natCast, map_zero, pderiv_one]
  push_cast
  ring

/-- The fourth partial derivative of `F_R` in `w` is `24 + 120 x w` (Lemma 3.1, part 1). -/
theorem iterate_pderiv_w_four :
    (pderiv 2)^[4] (caseRPoly K p) = 24 + 120 * X 0 * X 2 := by
  have h0 : (0 : Fin 4) ≠ 2 := by decide
  rw [Function.iterate_succ_apply', iterate_pderiv_w_three]
  simp only [map_add, pderiv_mul, pderiv_X_self, pderiv_X_of_ne h0, pderiv_ofNat]
  ring

end Derivatives

section Field

variable {K : Type*} [Field K] (p : ℕ) [CharP K p]

/-- In a field of characteristic `p ≥ 5`, the element `2` is not zero. -/
theorem two_ne_zero_of_le (hp : 5 ≤ p) : (2 : K) ≠ 0 := by
  exact_mod_cast T8KernelOneCrit.natCast_ne_zero_of_lt (K := K) p (n := 2) (by norm_num) (by omega)

/-- In a field of characteristic `p ≥ 5`, the element `3` is not zero. -/
theorem three_ne_zero_of_le (hp : 5 ≤ p) : (3 : K) ≠ 0 := by
  exact_mod_cast T8KernelOneCrit.natCast_ne_zero_of_lt (K := K) p (n := 3) (by norm_num) (by omega)

/-- **Lemma 3.1, part 1, of the note.** Let `K` be a field of characteristic `p ≥ 5`, and let `v = (x, y, w, z)` be a point with `2 + 5 x w ≠ 0`. Then the third partial derivative of `F_R` in `w` is zero at `v` if and only if `w = 0`. So near `L` the hypersurface `V(∂^3 F_R / ∂w^3)` is `V(w)`. -/
theorem eval_iterate_three_eq_zero_iff (hp : 5 ≤ p) (v : Fin 4 → K) (hu : 2 + 5 * v 0 * v 2 ≠ 0) :
    eval v ((pderiv 2)^[3] (caseRPoly K p)) = 0 ↔ v 2 = 0 := by
  have h2 := two_ne_zero_of_le (K := K) p hp
  have h3 := three_ne_zero_of_le (K := K) p hp
  have h12 : (12 : K) ≠ 0 := by
    have : (12 : K) = 2 * 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  rw [iterate_pderiv_w_three]
  simp only [map_mul, map_add, map_ofNat, eval_X]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact (mul_eq_zero.mp h).resolve_left h12
    · exact absurd h hu
  · intro h
    rw [h, mul_zero, zero_mul]

/-- **Lemma 3.1, parts 1 and 3, of the note.** Let `K` be a field of characteristic `p ≥ 5`. At each point `v` of `L = V(y, w, z)` (and of `V(w)`), the fourth partial derivative of `F_R` in `w` is `24`, and it is not zero. So `F_R` has order at most 4 at each point of `L`. -/
theorem eval_iterate_four_ne_zero (hp : 5 ≤ p) (v : Fin 4 → K) (hv : v 2 = 0) :
    eval v ((pderiv 2)^[4] (caseRPoly K p)) ≠ 0 := by
  have h2 := two_ne_zero_of_le (K := K) p hp
  have h3 := three_ne_zero_of_le (K := K) p hp
  rw [iterate_pderiv_w_four]
  simp only [map_mul, map_add, map_ofNat, eval_X, hv, mul_zero, add_zero]
  have : (24 : K) = 2 * 2 * 2 * 3 := by norm_num
  rw [this]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h3

/-- **Item L5 of the note.** Let `K` be a field with `6 ≠ 0`. If `w^5 = 0` and `-6 y^2 (w^2 - y^3) = 0`, then `y = 0` and `w = 0`. These are the partial derivatives of `F_R` in `x` and in `y` (Lemma 2.1, part 1). -/
theorem coreR_crit {F : Type*} [Field F] (h6 : (6 : F) ≠ 0) (y w : F)
    (hx : w ^ 5 = 0) (hy : -6 * y ^ 2 * (w ^ 2 - y ^ 3) = 0) : y = 0 ∧ w = 0 := by
  have hw : w = 0 := (pow_eq_zero_iff (by norm_num)).mp hx
  refine ⟨?_, hw⟩
  have h5 : 6 * y ^ 5 = 0 := by
    rw [hw] at hy
    linear_combination hy
  exact (pow_eq_zero_iff (by norm_num)).mp ((mul_eq_zero.mp h5).resolve_left h6)

/-- **Lemma 2.1, part 1, of the note.** Let `K` be a field of characteristic `p ≥ 5`. A point `v = (x, y, w, z)` is a zero of `F_R` and of its four partial derivatives if and only if `y = w = z = 0`. So `Sing V(F_R) = L = V(y, w, z)` on the `K`-points. -/
theorem caseRPoly_sing_iff (hp : 5 ≤ p) (v : Fin 4 → K) :
    (eval v (caseRPoly K p) = 0 ∧ ∀ i, eval v (pderiv i (caseRPoly K p)) = 0) ↔
      v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (two_ne_zero_of_le p hp) (three_ne_zero_of_le p hp)
  have hp0 : p ≠ 0 := by omega
  constructor
  · rintro ⟨hF, hd⟩
    have hx := hd 0
    have hy := hd 1
    rw [pderiv_caseRPoly_x] at hx
    rw [pderiv_caseRPoly_y] at hy
    simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat, eval_X] at hx hy
    obtain ⟨hy0, hw0⟩ := coreR_crit h6 (v 1) (v 2) hx hy
    refine ⟨hy0, hw0, ?_⟩
    simp only [caseRPoly, map_add, map_mul, map_sub, map_pow, eval_X, hy0, hw0] at hF
    have hz : v 3 ^ p = 0 := by linear_combination hF
    exact (pow_eq_zero_iff hp0).mp hz
  · rintro ⟨hy0, hw0, hz0⟩
    refine ⟨?_, fun i => ?_⟩
    · simp only [caseRPoly, map_add, map_mul, map_sub, map_pow, eval_X, hy0, hw0, hz0]
      rw [zero_pow hp0]
      ring
    · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
        fin_cases i <;> decide
      · rw [pderiv_caseRPoly_x]
        simp [hw0]
      · rw [pderiv_caseRPoly_y]
        simp [hy0]
      · rw [pderiv_caseRPoly_w]
        simp [hw0]
      · rw [pderiv_caseRPoly_z_eq_zero, map_zero]

end Field

section Tschirnhausen

/-- **Item L3 of the note, over a commutative ring.** Let `t` be an element with `3 t = 1`. With `z~ = z + y^6 t`, the polynomial `F_1 = z^3 + y^6 z^2 + (x w^5 - 2 w^2 y^3) z + w^4` of the second stage (Section 3.3 of the note, `p = 7`) is `z~^3 + c_1 z~ + c_0`, with `c_1 = x w^5 - 2 w^2 y^3 - y^12 t` and `c_0 = w^4 + 2 t w^2 y^9 - t x w^5 y^6 + 2 t^3 y^18`. -/
theorem coreR_tschirnhausen_of_mul {R : Type*} [CommRing R] (t x y w z : R) (ht : 3 * t = 1) :
    z ^ 3 + y ^ 6 * z ^ 2 + (x * w ^ 5 - 2 * w ^ 2 * y ^ 3) * z + w ^ 4
      = (z + y ^ 6 * t) ^ 3 + (x * w ^ 5 - 2 * w ^ 2 * y ^ 3 - y ^ 12 * t) * (z + y ^ 6 * t)
        + (w ^ 4 + 2 * t * w ^ 2 * y ^ 9 - t * x * w ^ 5 * y ^ 6 + 2 * t ^ 3 * y ^ 18) := by
  linear_combination (-(y ^ 6 * z ^ 2 + t * y ^ 12 * z + t ^ 2 * y ^ 18)) * ht

/-- The equality `2/27 = 2 (1/3)^3` in a field. -/
theorem two_div_twentySeven {F : Type*} [Field F] : (2 : F) / 27 = 2 * (1 / 3) ^ 3 := by
  rw [div_pow, one_pow, mul_one_div]
  norm_num

/-- **Item L3 of the note, in the form of the note.** Let `K` be a field with `3 ≠ 0`. Then `z^3 + y^6 z^2 + (x w^5 - 2 w^2 y^3) z + w^4 = z~^3 + c_1 z~ + c_0`, with `z~ = z + y^6/3`, `c_1 = x w^5 - 2 w^2 y^3 - y^12/3` and `c_0 = w^4 + (2/3) w^2 y^9 - (1/3) x w^5 y^6 + (2/27) y^18`. -/
theorem coreR_tschirnhausen {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (x y w z : K) :
    z ^ 3 + y ^ 6 * z ^ 2 + (x * w ^ 5 - 2 * w ^ 2 * y ^ 3) * z + w ^ 4
      = (z + y ^ 6 / 3) ^ 3 + (x * w ^ 5 - 2 * w ^ 2 * y ^ 3 - y ^ 12 / 3) * (z + y ^ 6 / 3)
        + (w ^ 4 + 2 / 3 * w ^ 2 * y ^ 9 - 1 / 3 * x * w ^ 5 * y ^ 6 + 2 / 27 * y ^ 18) := by
  have ht : 3 * (1 / 3 : K) = 1 := mul_one_div_cancel h3
  rw [two_div_twentySeven]
  linear_combination (-(y ^ 6 * z ^ 2 + 1 / 3 * y ^ 12 * z + (1 / 3) ^ 2 * y ^ 18)) * ht

/-- **Item L4 of the note, the value.** Let `K` be a field with `3 ≠ 0`. If `2 w^2 + y^9/3 = 0`, then `108 (w^4 + (2/3) w^2 y^9 + (2/27) y^18) = -y^18`. So the value of the initial form `in_0` on the zero set of `in_1` is `-y^18/108` (Section 3.3 of the note). -/
theorem coreR_initial_value {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (y w : K)
    (h : 2 * w ^ 2 + y ^ 9 / 3 = 0) :
    108 * (w ^ 4 + 2 / 3 * w ^ 2 * y ^ 9 + 2 / 27 * y ^ 18) = -y ^ 18 := by
  have ht : 3 * (1 / 3 : K) = 1 := mul_one_div_cancel h3
  rw [two_div_twentySeven]
  linear_combination (54 * w ^ 2 + 27 * y ^ 9) * h
    + (54 * w ^ 2 * y ^ 9 + (72 * (1 / 3) ^ 2 + 24 * (1 / 3) - 1) * y ^ 18) * ht

/-- **Item L4 of the note.** Let `K` be a field with `3 ≠ 0`, and let `y ≠ 0`. If `2 w^2 + y^9/3 = 0`, then `w^4 + (2/3) w^2 y^9 + (2/27) y^18 ≠ 0`. So the initial forms of the second stage have no common zero on the torus (Section 3.3 of the note). The note also asks for `2 ≠ 0`. This is not necessary. -/
theorem coreR_initial_nondeg {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (y w : K) (hy : y ≠ 0)
    (h : 2 * w ^ 2 + y ^ 9 / 3 = 0) :
    w ^ 4 + 2 / 3 * w ^ 2 * y ^ 9 + 2 / 27 * y ^ 18 ≠ 0 := by
  intro hE
  have hv := coreR_initial_value h3 y w h
  rw [hE, mul_zero] at hv
  have : y ^ 18 = 0 := by linear_combination hv
  exact hy ((pow_eq_zero_iff (by norm_num)).mp this)

end Tschirnhausen

section Graph

/-- **Item L6 of the note.** Let `R` be a commutative ring and `a, b ∈ R`. If `a + X b = 0` in `R[X]`, then `a = 0` and `b = 0`. So the variable `x` is free (Lemma 3.2, parts 1 and 2). -/
theorem coreR_graph_free {R : Type*} [CommRing R] (a b : R)
    (h : Polynomial.C a + Polynomial.X * Polynomial.C b = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrArg (Polynomial.coeff · 0) h
  have h1 := congrArg (Polynomial.coeff · 1) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
    Polynomial.coeff_zero, add_zero] at h0
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero,
    Polynomial.coeff_zero, Polynomial.coeff_C_succ, zero_add] at h1
  exact ⟨h0, h1⟩

/-- **Lemma 3.2, part 2, of the note, at one point.** Let `R` be a commutative ring and `a, b ∈ R`. Then `a + x b = 0` for each `x ∈ R` if and only if `a = 0` and `b = 0`. So the line `A^1 × {v}` lies in `V(A + x B)` if and only if `A(v) = B(v) = 0`. -/
theorem forall_add_mul_eq_zero_iff {R : Type*} [CommRing R] (a b : R) :
    (∀ x : R, a + x * b = 0) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [zero_mul, add_zero] at h0
    rw [h0, one_mul, zero_add] at h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩ x
    rw [mul_zero, add_zero]

variable {R : Type*} [CommRing R]

/-- A polynomial in the variables `X 1, ..., X n` of `R[X 0, ..., X n]` has partial derivative zero in `X 0`. -/
theorem pderiv_zero_rename_succ {n : ℕ} (A : MvPolynomial (Fin n) R) :
    pderiv 0 (rename Fin.succ A) = 0 := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [rename_C, pderiv_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f i hf =>
    rw [map_mul, rename_X, pderiv_mul, hf, pderiv_X_of_ne (Fin.succ_ne_zero i), zero_mul,
      mul_zero, add_zero]

/-- **Item L6 of the note, in `R[x, y, w, z]`.** Let `A` and `B` be polynomials in the variables `y, w, z` (the variables `X 1, X 2, X 3` after `rename Fin.succ`). If `A + x B = 0`, then `A = 0` and `B = 0`. This is the step of the proof of Lemma 3.2, part 1, that uses that `x` is a free variable. -/
theorem rename_add_X_mul_eq_zero {n : ℕ} {A B : MvPolynomial (Fin n) R}
    (h : rename Fin.succ A + X 0 * rename Fin.succ B = 0) : A = 0 ∧ B = 0 := by
  have hd := congrArg (pderiv 0) h
  rw [map_add, pderiv_mul, pderiv_zero_rename_succ, pderiv_zero_rename_succ, pderiv_X_self,
    one_mul, mul_zero, zero_add, add_zero, map_zero] at hd
  have hB : B = 0 := rename_injective _ (Fin.succ_injective n) (by rw [hd, map_zero])
  rw [hB, map_zero, mul_zero, add_zero] at h
  exact ⟨rename_injective _ (Fin.succ_injective n) (by rw [h, map_zero]), hB⟩

/-- The polynomial `A_0 = f_0 = z^p + (w^2 - y^3)^2` of Lemma 3.2 of the note on `V = A^3`, in `R[y, w, z]` with `y = X 0`, `w = X 1` and `z = X 2`. -/
noncomputable def pencilA (R : Type*) [CommRing R] (p : ℕ) : MvPolynomial (Fin 3) R :=
  X 2 ^ p + (X 1 ^ 2 - X 0 ^ 3) ^ 2

/-- The polynomial `B_0 = w^5` of Lemma 3.2 of the note on `V = A^3`, in `R[y, w, z]`. -/
noncomputable def pencilB (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  X 1 ^ 5

/-- **Section 3.4 of the note.** `F_R = A_0 + x B_0`, where `A_0 = f_0` and `B_0 = w^5` are polynomials on `V = A^3` with the coordinates `y, w, z`. -/
theorem caseRPoly_eq_rename (p : ℕ) :
    caseRPoly R p = rename Fin.succ (pencilA R p) + X 0 * rename Fin.succ (pencilB R) := by
  simp only [caseRPoly, pencilA, pencilB, map_add, map_sub, map_pow, rename_X]
  rfl

/-- **Lemma 3.2, part 3, of the note, the linear algebra.** Let `M` be a module over a commutative ring `R`, and let `a, b ∈ M`. There is `x ∈ R` with `a + x b = 0` if and only if `a` is in `R b`. With `a = dA(v)` and `b = dB(v)`, the hypersurface `V(A + x B)` is singular at a point of `A^1 × {v}` if and only if `dA(v)` is in `k · dB(v)`. -/
theorem exists_add_smul_eq_zero_iff {M : Type*} [AddCommGroup M] [Module R M] (a b : M) :
    (∃ x : R, a + x • b = 0) ↔ a ∈ R ∙ b := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨-x, by rw [neg_smul]; exact neg_eq_of_add_eq_zero_left hx⟩
  · rintro ⟨c, rfl⟩
    exact ⟨-c, by rw [neg_smul, add_neg_cancel]⟩

/-- **Lemma 3.2, part 3, of the note.** The element `a + x b` is not zero for each `x ∈ R` if and only if `a` is not in `R b`. -/
theorem forall_add_smul_ne_zero_iff {M : Type*} [AddCommGroup M] [Module R M] (a b : M) :
    (∀ x : R, a + x • b ≠ 0) ↔ a ∉ R ∙ b := by
  rw [← exists_add_smul_eq_zero_iff, not_exists]

end Graph

section TargetTwo

/-- **Item L7 of the note.** In `ZMod 7`, `4 · 2^3 + 5 · 2^4 = 0`, `12 · 2^2 + 20 · 2^3 ≠ 0` and `2^4 + 2^5 = -1`. So on the line `y = 0` the derivative `∂g_0/∂w = 4 w^3 + 5 w^4` is zero at `w = 2`, the second derivative `12 w^2 + 20 w^3` is not zero there, and `g_0(0, 2) = -1`. Thus `z_q = 1`, and `q = (0, 2, 1)` (Section 5 of the note). -/
theorem target2_q_crit : (4 * 2 ^ 3 + 5 * 2 ^ 4 : ZMod 7) = 0 ∧
    (12 * 2 ^ 2 + 20 * 2 ^ 3 : ZMod 7) ≠ 0 ∧ ((2 : ZMod 7) ^ 4 + 2 ^ 5 = -1) := by
  decide

/-- **Item L7 of the note, with the polynomial `g_0`.** Over `ZMod 7`, the two partial derivatives of `g_0 = (w^2 - y^3)^2 + w^5` (with `y = X 0` and `w = X 1`) are zero at `(y, w) = (0, 2)`, and `g_0(0, 2) = -1`. So `(0, 2, 1)` is a singular point of `z^7 + g_0`. -/
theorem g0_q_crit_zmod7 :
    eval ![(0 : ZMod 7), 2] (pderiv 0 ((X 1 ^ 2 - X 0 ^ 3) ^ 2 + X 1 ^ 5)) = 0 ∧
      eval ![(0 : ZMod 7), 2] (pderiv 1 ((X 1 ^ 2 - X 0 ^ 3) ^ 2 + X 1 ^ 5)) = 0 ∧
      eval ![(0 : ZMod 7), 2] ((X 1 ^ 2 - X 0 ^ 3) ^ 2 + X 1 ^ 5) = -1 := by
  obtain ⟨d1, d0⟩ := T8KernelOneCrit.pderiv_g0 (ZMod 7)
  rw [d0, d1]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  decide

end TargetTwo

section Weights

/-- **Lemma 4.1 of the note, in the form T5 of the referee report, the first part.** Let `ω` be a weight with `ω(w) > 0`. Then `ω(x w^5) = ω(x) + 5 ω(w)` is larger than `ω(w^4) = 4 ω(w)`. So the term `x w^5` is not in the `ω`-initial form of `F_R`. -/
theorem caseR_weight_lt (ωx ωw : ℕ) (hw : 0 < ωw) : 4 * ωw < ωx + 5 * ωw := by
  omega

/-- **Lemma 4.1 of the note, in the form T5 of the referee report, the second part.** Let `p ≥ 5` be a prime, and let `a = ω(y)`, `b = ω(w)` and `c = ω(z)` be integer weights. If `z^p`, `w^4`, `w^2 y^3` and `y^6` have the same weight, that is `p c = 4 b = 2 b + 3 a = 6 a`, then `(a, b, c) = m (2p, 3p, 12)` for some `m`. So `ω(y)` and `ω(w)` are divisible by `p`. -/
theorem caseR_weight_eq {p a b c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h1 : p * c = 4 * b)
    (h2 : 4 * b = 2 * b + 3 * a) (h3 : 2 * b + 3 * a = 6 * a) :
    ∃ m, a = 2 * p * m ∧ b = 3 * p * m ∧ c = 12 * m := by
  have h23 := h3
  obtain ⟨n, rfl⟩ : 2 ∣ a := by omega
  have hb : b = 3 * n := by omega
  subst hb
  have hpc : p * c = 12 * n := by rw [h1]; ring
  have hnd : ¬ p ∣ 12 := by
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> first | omega |
      (rcases hp.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega)
  have hcop : Nat.Coprime p 12 := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
  obtain ⟨m, rfl⟩ : p ∣ n := hcop.dvd_of_dvd_mul_left ⟨c, hpc.symm⟩
  refine ⟨m, by ring, by ring, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  rw [hpc]
  ring

end Weights

section ForcedEquality

variable {X ι κ : Type*}

/-- **Item L8 of the note: the combinatorial core of Lemma 6.1, in the form T8 of the referee report.** Let `K` be a set (the strict transform `K_N`), let `S j` be sets (the strict transforms of the components of `G`, which have positive coefficients in `G_N`), and let `E c` be sets (the exceptional divisors, one for each component `c` of a center). By Lemma 12.16.26, part 3, of the handbook, the coefficient of `E c` in `G_N` is `vG c - vD c`, with `vD c ≤ vG c`. Assume that `K` meets the union of the `S j` and the `E c` (the preimage of `Supp G`), and that `K` does not meet `Supp G_N`. Then `K` meets some `E c` with `vG c = vD c`. -/
theorem exists_eq_of_disjoint (K : Set X) (S : κ → Set X) (E : ι → Set X) (vD vG : ι → ℕ)
    (hle : ∀ c, vD c ≤ vG c) (hmeet : (K ∩ ((⋃ j, S j) ∪ ⋃ c, E c)).Nonempty)
    (hdisj : Disjoint K ((⋃ j, S j) ∪ ⋃ c, ⋃ (_ : 0 < vG c - vD c), E c)) :
    ∃ c, (K ∩ E c).Nonempty ∧ vG c = vD c := by
  obtain ⟨q, hqK, hq⟩ := hmeet
  rcases hq with hq | hq
  · exact absurd (Or.inl hq) (Set.disjoint_left.mp hdisj hqK)
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hq
    refine ⟨c, ⟨q, hqK, hc⟩, ?_⟩
    by_contra hne
    have hlt : 0 < vG c - vD c := by
      have := hle c
      omega
    exact Set.disjoint_left.mp hdisj hqK (Or.inr (Set.mem_iUnion₂.mpr ⟨c, hlt, hc⟩))

/-- **Lemma 6.1 of the note, the last claim.** In the setting of `exists_eq_of_disjoint`, assume that `vD c < vG c` for each `c`, as Theorem 12.16.27 of the handbook asks. Then `K` does not meet the preimage of `Supp G`. So, if `K` meets `Supp G`, then no sequence of blowups as in Theorem 12.16.27 exists. -/
theorem not_nonempty_of_forall_lt (K : Set X) (S : κ → Set X) (E : ι → Set X) (vD vG : ι → ℕ)
    (hlt : ∀ c, vD c < vG c)
    (hdisj : Disjoint K ((⋃ j, S j) ∪ ⋃ c, ⋃ (_ : 0 < vG c - vD c), E c)) :
    ¬ (K ∩ ((⋃ j, S j) ∪ ⋃ c, E c)).Nonempty := by
  intro hmeet
  obtain ⟨c, -, hc⟩ :=
    exists_eq_of_disjoint K S E vD vG (fun c => (hlt c).le) hmeet hdisj
  exact (hlt c).ne' hc

end ForcedEquality

end Singularity.T8KernelOneCaseR
