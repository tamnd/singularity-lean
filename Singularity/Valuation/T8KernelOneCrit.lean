/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The critical points of the slice polynomial of case (S) of the kernel K1

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves Items 1 to 4 of Section 11 of the research note on Core S of the kernel K1 (small multiplicities), in the form that the referee report on that note (Sections 9 and 13) approves.

Let `K` be a field of characteristic `p ≥ 7`, and let `c ∈ K`. Write `g_c(y, w) = (w^2 - y^3)^2 + c w^5`. The slice polynomial `g_0` of case (S) in Example 5.2 of the note is `g_1 = (w^2 - y^3)^2 + w^5`. The names `g0_*` below refer to this polynomial of the note, and not to `g_c` with `c = 0`. The partial derivatives of `g_c` are `∂_y g_c = -6 y^2 (w^2 - y^3)` and `∂_w g_c = 4 w (w^2 - y^3) + 5 c w^4`. For `c ≠ 0`, each common zero of the two partial derivatives has `y = 0`, and then `w = 0` or `w = -4/(5c)`. So the critical set is finite and lies on the line `{y = 0}`. For `c = 0`, the two partial derivatives vanish on the cusp `(t^2, t^3)`. This is the obstruction of Proposition 7.1 of the note at the level of slices.

The critical set of `g_1` on `{y = 0}` is the hypothesis of Corollary 5.1, part 1, of the note. The file `Singularity/Valuation/T8KernelOneCaseS.lean` uses Items 1 and 2 to reduce case (S) to the test case of product type.

## Main results

* `pderiv_g0`: Item 2. The partial derivatives of `g_1 = (w^2 - y^3)^2 + w^5` in `K[y, w]`, with `y = X 0` and `w = X 1`, over each commutative ring.
* `pderiv_gc`: the partial derivatives of `g_c = (w^2 - y^3)^2 + c w^5`.
* `g0_crit_y_eq_zero`: Item 1. In characteristic `p ≥ 7`, a common zero of the partial derivatives of `g_1` has `y = 0`.
* `cusp_identity`, `g0_second_crit`: Item 3. The cusp `(t^2, t^3)` lies on `w^2 = y^3`, and `w = -4/5` is a zero of `∂_w g_1` on `{y = 0}`.
* `gc_crit_y_eq_zero`, `gc_crit_w`, `gc_crit_eq`: Item 4. For `c ≠ 0` and `p ≥ 7`, a common zero of the partial derivatives of `g_c` has `y = 0` and `w^3 (4 + 5 c w) = 0`, so `w = 0` or `w = -4/(5c)`.
* `cusp_crit`: Item 4, the case `c = 0`. The partial derivatives of `(w^2 - y^3)^2` vanish at `(t^2, t^3)`.

## The corrections of the referee report

* The note states Item 4 with the hypothesis `5 c ≠ 0` only. This is false in characteristic 2 and 3: take `c = 1`, `w = 0` and `y = 1`. Here Item 4 has the hypotheses `[Fact p.Prime] [CharP K p] (hp : 7 ≤ p) (hc : c ≠ 0)`, as the referee report asks.
* The note says that Item 4 gives a finite critical set. The first statement gives only `y = 0`. The statements `gc_crit_w` and `gc_crit_eq` add the line `w^3 (4 + 5 c w) = 0`, which gives the two points.

## References

* The research note on Core S of the kernel K1, Example 5.2, Proposition 7.1 and Section 11, Items 1 to 4.
* The referee report on that note, Sections 3.1, 9 and 13.
* The handbook, Volume 9, Example 12.16.30, part 1.
-/

open MvPolynomial

namespace Singularity.T8KernelOneCrit

section Units

variable {K : Type*} [Field K] (p : ℕ) [CharP K p]

/-- In a field of characteristic `p`, a natural number `n` with `0 < n < p` is not zero. -/
theorem natCast_ne_zero_of_lt {n : ℕ} (hn : 0 < n) (hnp : n < p) : (n : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro h
  exact absurd (Nat.le_of_dvd hn h) (by omega)

/-- In a field of characteristic `p ≥ 7`, the element `5` is not zero. -/
theorem five_ne_zero_of_le (hp : 7 ≤ p) : (5 : K) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt (K := K) p (n := 5) (by norm_num) (by omega)

/-- In a field of characteristic `p ≥ 7`, the element `6` is not zero. -/
theorem six_ne_zero_of_le (hp : 7 ≤ p) : (6 : K) ≠ 0 := by
  exact_mod_cast natCast_ne_zero_of_lt (K := K) p (n := 6) (by norm_num) (by omega)

end Units

section Derivatives

variable (K : Type*) [CommRing K]

/-- The partial derivatives of `g_c = (w^2 - y^3)^2 + c w^5` in `K[y, w]`, with `y = X 0` and `w = X 1`: `∂_w g_c = 4 w (w^2 - y^3) + 5 c w^4` and `∂_y g_c = -6 y^2 (w^2 - y^3)`. -/
theorem pderiv_gc (c : K) :
    pderiv (1 : Fin 2) ((X 1 ^ 2 - X 0 ^ 3) ^ 2 + C c * X 1 ^ 5 : MvPolynomial (Fin 2) K)
      = 4 * X 1 * (X 1 ^ 2 - X 0 ^ 3) + 5 * C c * X 1 ^ 4 ∧
    pderiv (0 : Fin 2) ((X 1 ^ 2 - X 0 ^ 3) ^ 2 + C c * X 1 ^ 5 : MvPolynomial (Fin 2) K)
      = -6 * X 0 ^ 2 * (X 1 ^ 2 - X 0 ^ 3) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · simp only [map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne h10.symm]
    push_cast
    ring
  · simp only [map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne h10]
    push_cast
    ring

/-- **Item 2 of the note.** The partial derivatives of `g_1 = (w^2 - y^3)^2 + w^5` in `K[y, w]`, with `y = X 0` and `w = X 1`: `∂_w g_1 = 4 w (w^2 - y^3) + 5 w^4` and `∂_y g_1 = -6 y^2 (w^2 - y^3)`. This holds over each commutative ring. -/
theorem pderiv_g0 :
    pderiv (1 : Fin 2) ((X 1 ^ 2 - X 0 ^ 3) ^ 2 + X 1 ^ 5 : MvPolynomial (Fin 2) K)
      = 4 * X 1 * (X 1 ^ 2 - X 0 ^ 3) + 5 * X 1 ^ 4 ∧
    pderiv (0 : Fin 2) ((X 1 ^ 2 - X 0 ^ 3) ^ 2 + X 1 ^ 5 : MvPolynomial (Fin 2) K)
      = -6 * X 0 ^ 2 * (X 1 ^ 2 - X 0 ^ 3) := by
  have h := pderiv_gc K 1
  simp only [map_one, one_mul, mul_one] at h
  exact h

end Derivatives

section Critical

variable {K : Type*} [Field K] (p : ℕ) [CharP K p]

/-- **Item 4 of the note, as corrected by the referee report.** Let `K` be a field of characteristic `p ≥ 7`, and let `c ≠ 0`. If `(y, w)` is a common zero of `∂_y g_c = -6 y^2 (w^2 - y^3)` and `∂_w g_c = 4 w (w^2 - y^3) + 5 c w^4`, then `y = 0`.

Proof: `5`, `6` and `c` are not zero. By the first equation, `y = 0` or `w^2 = y^3`. In the second case the second equation gives `5 c w^4 = 0`, so `w = 0`, and then `y^3 = 0`. The statement is false in characteristic 2 and 3 (take `c = 1`, `w = 0` and `y = 1`). -/
theorem gc_crit_y_eq_zero [Fact p.Prime] (hp : 7 ≤ p) {c y w : K} (hc : c ≠ 0)
    (hy : -6 * y ^ 2 * (w ^ 2 - y ^ 3) = 0)
    (hw : 4 * w * (w ^ 2 - y ^ 3) + 5 * c * w ^ 4 = 0) : y = 0 := by
  have h5 := five_ne_zero_of_le (K := K) p hp
  have h6 := six_ne_zero_of_le (K := K) p hp
  rcases mul_eq_zero.mp hy with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd (neg_eq_zero.mp h) h6
    · exact (pow_eq_zero_iff (by norm_num)).mp h
  · rw [h, mul_zero, zero_add] at hw
    have hw4 : w ^ 4 = 0 := by
      rcases mul_eq_zero.mp hw with h' | h'
      · exact absurd h' (mul_ne_zero h5 hc)
      · exact h'
    have hw0 : w = 0 := (pow_eq_zero_iff (by norm_num)).mp hw4
    have hy3 : y ^ 3 = 0 := by
      rw [hw0] at h
      linear_combination -h
    exact (pow_eq_zero_iff (by norm_num)).mp hy3

/-- **Item 4 of the note, the finite critical set.** Let `K` be a field of characteristic `p ≥ 7`, and let `c ≠ 0`. At a common zero `(y, w)` of the partial derivatives of `g_c`, `w^3 (4 + 5 c w) = 0`.

Proof: `y = 0` by `gc_crit_y_eq_zero`, and then `∂_w g_c = w^3 (4 + 5 c w)`. -/
theorem gc_crit_w [Fact p.Prime] (hp : 7 ≤ p) {c y w : K} (hc : c ≠ 0)
    (hy : -6 * y ^ 2 * (w ^ 2 - y ^ 3) = 0)
    (hw : 4 * w * (w ^ 2 - y ^ 3) + 5 * c * w ^ 4 = 0) : w ^ 3 * (4 + 5 * c * w) = 0 := by
  have hy0 := gc_crit_y_eq_zero p hp hc hy hw
  subst hy0
  linear_combination hw

/-- **Item 4 of the note, the two critical points.** Let `K` be a field of characteristic `p ≥ 7`, and let `c ≠ 0`. A common zero `(y, w)` of the partial derivatives of `g_c` is `(0, 0)` or `(0, -4/(5c))`. So the critical set of `g_c` is finite and lies on `{y = 0}`. -/
theorem gc_crit_eq [Fact p.Prime] (hp : 7 ≤ p) {c y w : K} (hc : c ≠ 0)
    (hy : -6 * y ^ 2 * (w ^ 2 - y ^ 3) = 0)
    (hw : 4 * w * (w ^ 2 - y ^ 3) + 5 * c * w ^ 4 = 0) :
    y = 0 ∧ (w = 0 ∨ w = -4 / (5 * c)) := by
  refine ⟨gc_crit_y_eq_zero p hp hc hy hw, ?_⟩
  rcases mul_eq_zero.mp (gc_crit_w p hp hc hy hw) with h | h
  · exact Or.inl ((pow_eq_zero_iff (by norm_num)).mp h)
  · right
    rw [eq_div_iff (mul_ne_zero (five_ne_zero_of_le (K := K) p hp) hc)]
    linear_combination h

/-- **Item 1 of the note.** Let `K` be a field of characteristic `p ≥ 7`. If `(y, w)` is a common zero of the partial derivatives `∂_y g_1 = -6 y^2 (w^2 - y^3)` and `∂_w g_1 = 4 w (w^2 - y^3) + 5 w^4` of `g_1 = (w^2 - y^3)^2 + w^5`, then `y = 0`. This is the case `c = 1` of `gc_crit_y_eq_zero`. -/
theorem g0_crit_y_eq_zero [Fact p.Prime] (hp : 7 ≤ p) {y w : K}
    (hy : -6 * y ^ 2 * (w ^ 2 - y ^ 3) = 0)
    (hw : 4 * w * (w ^ 2 - y ^ 3) + 5 * w ^ 4 = 0) : y = 0 :=
  gc_crit_y_eq_zero (c := 1) p hp one_ne_zero hy (by linear_combination hw)

end Critical

/-- **Item 3 of the note, the cusp identity.** The point `(y, w) = (t^2, t^3)` lies on the cusp `w^2 = y^3`. -/
theorem cusp_identity {R : Type*} [CommRing R] (t : R) : (t ^ 3) ^ 2 - (t ^ 2) ^ 3 = 0 := by
  ring

/-- **Item 4 of the note, the case `c = 0`.** The partial derivatives `-6 y^2 (w^2 - y^3)` and `4 w (w^2 - y^3)` of `(w^2 - y^3)^2` (the polynomial `g_c` with `c = 0`) vanish at each point `(t^2, t^3)` of the cusp. So the critical set of `(w^2 - y^3)^2` contains the cusp, and it is not finite when the ring is an infinite field. -/
theorem cusp_crit {R : Type*} [CommRing R] (t : R) :
    -6 * (t ^ 2) ^ 2 * ((t ^ 3) ^ 2 - (t ^ 2) ^ 3) = 0 ∧
      4 * t ^ 3 * ((t ^ 3) ^ 2 - (t ^ 2) ^ 3) = 0 := by
  rw [cusp_identity]
  simp

/-- **Item 3 of the note, the second critical point.** Let `K` be a field with `5 ≠ 0`. Then `w = -4/5` is a zero of `∂_w g_1 = 4 w (w^2 - y^3) + 5 w^4` on the line `y = 0`: `4 (-4/5) (16/25) + 5 (256/625) = 0`. -/
theorem g0_second_crit {K : Type*} [Field K] (h5 : (5 : K) ≠ 0) :
    4 * (-4 / 5 : K) * ((-4 / 5 : K) ^ 2 - 0 ^ 3) + 5 * (-4 / 5 : K) ^ 4 = 0 := by
  field_simp
  ring

end Singularity.T8KernelOneCrit
