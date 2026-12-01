/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Valuation.Basic

/-!
# The bound for the value of a derivative

Let `L` be a field with a valuation `v` with values in `Γ₀`, let `u : L` and let `r : Γ₀`. Let `g` be a product of linear factors `X - θ` over `L`, and let `r ≤ v (u - θ)` for each root `θ`. This file proves that `v (g' u) * r ≤ v (g u)`. In words: if `u` is at distance at least `r` from each root of `g`, then the value of the derivative at `u` is at most the value of `g` at `u` divided by `r`. If `r < v (u - θ)` for each root `θ`, then the bound is strict.

The statement is Lemma 6.10.7 of Volume 9 of the handbook (Section 6.10), in abstract form. The handbook uses it for a polynomial over a complete field whose roots are far from a given element. The strict form is the bound in Proposition 6.19.29, part 3, of Section 6.19. The valuations are multiplicative, as in the other files of the repository. So the additive hypothesis `ν (u - θ) < α` of the handbook is the hypothesis `r < v (u - θ)` here, and a larger value here is a smaller additive value of the handbook.

## Main results

* `Singularity.valuation_eval_derivative_multiset_prod_mul_le`: for a finite multiset `s` of elements of `L` with `r ≤ v (u - θ)` for each `θ ∈ s`, and `g = ∏ θ ∈ s, (X - θ)`, the bound `v (g' u) * r ≤ v (g u)`.
* `Singularity.valuation_eval_derivative_mul_le_of_splits`: the same bound for a polynomial `g` that splits over `L`, with the hypothesis on each root of `g` in `L`.
* `Singularity.valuation_eval_derivative_multiset_prod_mul_lt`: the strict form. If `r < v (u - θ)` for each `θ ∈ s`, then `v (g' u) * r < v (g u)`.
* `Singularity.valuation_eval_derivative_mul_lt_of_splits`: the strict form for a nonzero polynomial `g` that splits over `L`.

## The proof

The proof is an induction on the multiset. For `s = 0` the polynomial is `1`, its derivative is `0`, and `0 * r = 0` is at most `v 1 = 1`. For the step, let `g = (X - θ) * h`. The product rule gives `g' u = h u + (u - θ) * h' u`, and `g u = (u - θ) * h u`. By the hypothesis `r ≤ v (u - θ)`, the first term gives `v (h u) * r ≤ v (u - θ) * v (h u) = v (g u)`. By the induction hypothesis `v (h' u) * r ≤ v (h u)`, the second term gives `v (u - θ) * v (h' u) * r ≤ v (u - θ) * v (h u) = v (g u)`. The value of a sum is at most the larger value of the two terms, so `v (g' u) * r ≤ v (g u)`. The strict form is the same proof with strict inequalities. There `v (h u)` and `v (u - θ)` are not zero, because they are larger than a value. For a polynomial that splits, `g = C a * ∏ (X - θ)` over the roots of `g`, with `a` the leading coefficient, and `g' = C a * (∏ (X - θ))'`. The factor `v a` multiplies both sides.

## The choices

* The product is written `(s.map fun a => X - C a).prod` for a multiset `s`, as in Mathlib. A root of multiplicity `m` appears `m` times in `s`.
* The bound is stated as `v (eval u (derivative g)) * r ≤ v (eval u g)`, so that no division is needed and `r = 0` is allowed. The hypothesis `r ≠ 0` of the handbook is not needed.
* For a polynomial that splits, the hypothesis is on each root of `g` in `L`, stated as `∀ θ, g.IsRoot θ → r ≤ v (u - θ)`. The polynomial `g` may be `0`, and then both sides are `0`. The strict form needs `g ≠ 0`.
* The strict form needs no hypothesis that `s` is nonempty. For `s = 0` it says `0 < 1`.

## What is not proved

* The module is algebra. It does not construct a derivation of a complete field, and it does not prove a statement on complete fields or on distances.
* The module does not prove a statement on resolution of singularities. Problem 6.11.13 of the handbook stays open, and this file does not prove a part of a proof of it.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 6.10, Lemma 6.10.7.
* The handbook, Volume 9, Section 6.19, "The norm of the differentials and the distances", Proposition 6.19.29, part 3, for the strict form.
* A. J. Engler and A. Prestel, Valued Fields, Springer (2005), Section 2.1.
-/

namespace Singularity

open Polynomial

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
  {u : L} {r : Γ₀}

/-- **valuation_eval_derivative_X_sub_C_mul_mul_le.** The step of the induction. If `v (h' u) * r ≤ v (h u)` and `r ≤ v (u - θ)`, then the same bound holds for `(X - θ) * h`. -/
theorem valuation_eval_derivative_X_sub_C_mul_mul_le {h : L[X]} {θ : L}
    (hh : v (eval u (derivative h)) * r ≤ v (eval u h)) (hθ : r ≤ v (u - θ)) :
    v (eval u (derivative ((X - C θ) * h))) * r ≤ v (eval u ((X - C θ) * h)) := by
  have hd : eval u (derivative ((X - C θ) * h)) = eval u h + (u - θ) * eval u (derivative h) := by
    rw [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
  have he : eval u ((X - C θ) * h) = (u - θ) * eval u h := by
    rw [eval_mul, eval_sub, eval_X, eval_C]
  rw [hd, he, Valuation.map_mul]
  have h1 : v (eval u h) * r ≤ v (u - θ) * v (eval u h) := by
    rw [mul_comm (v (u - θ))]
    exact mul_le_mul_right hθ (v (eval u h))
  have h2 : v ((u - θ) * eval u (derivative h)) * r ≤ v (u - θ) * v (eval u h) := by
    rw [Valuation.map_mul, mul_assoc]
    exact mul_le_mul_right hh (v (u - θ))
  rcases le_max_iff.1 (Valuation.map_add v (eval u h) ((u - θ) * eval u (derivative h)))
    with h3 | h3
  · exact (mul_le_mul_left h3 r).trans h1
  · exact (mul_le_mul_left h3 r).trans h2

/-- **valuation_eval_derivative_multiset_prod_mul_le.** Lemma 6.10.7 of Volume 9 of the handbook, the product form. Let `s` be a finite multiset of elements of `L` with `r ≤ v (u - θ)` for each `θ ∈ s`, and let `g = ∏ θ ∈ s, (X - θ)`. Then `v (g' u) * r ≤ v (g u)`. -/
theorem valuation_eval_derivative_multiset_prod_mul_le (s : Multiset L)
    (hs : ∀ θ ∈ s, r ≤ v (u - θ)) :
    v (eval u (derivative (s.map fun a => X - C a).prod)) * r ≤
      v (eval u (s.map fun a => X - C a).prod) := by
  revert hs
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    rw [Multiset.map_zero, Multiset.prod_zero, derivative_one, eval_zero, Valuation.map_zero,
      zero_mul]
    exact zero_le
  | cons θ s ih =>
    intro hs
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact valuation_eval_derivative_X_sub_C_mul_mul_le
      (ih fun a ha => hs a (Multiset.mem_cons_of_mem ha)) (hs θ (Multiset.mem_cons_self θ s))

/-- **valuation_eval_derivative_mul_le_of_splits.** Lemma 6.10.7 of Volume 9 of the handbook. Let `g` split over `L`, and let `r ≤ v (u - θ)` for each root `θ` of `g` in `L`. Then `v (g' u) * r ≤ v (g u)`. -/
theorem valuation_eval_derivative_mul_le_of_splits {g : L[X]} (hg : g.Splits)
    (hr : ∀ θ, g.IsRoot θ → r ≤ v (u - θ)) :
    v (eval u (derivative g)) * r ≤ v (eval u g) := by
  rw [hg.eq_prod_roots, derivative_C_mul, eval_mul, eval_mul, eval_C, Valuation.map_mul,
    Valuation.map_mul, mul_assoc]
  exact mul_le_mul_right (valuation_eval_derivative_multiset_prod_mul_le g.roots
    fun θ hθ => hr θ (isRoot_of_mem_roots hθ)) _

/-- **valuation_eval_derivative_X_sub_C_mul_mul_lt.** The step of the induction for the strict form. If `v (h' u) * r < v (h u)` and `r < v (u - θ)`, then the same strict bound holds for `(X - θ) * h`. -/
theorem valuation_eval_derivative_X_sub_C_mul_mul_lt {h : L[X]} {θ : L}
    (hh : v (eval u (derivative h)) * r < v (eval u h)) (hθ : r < v (u - θ)) :
    v (eval u (derivative ((X - C θ) * h))) * r < v (eval u ((X - C θ) * h)) := by
  have hd : eval u (derivative ((X - C θ) * h)) = eval u h + (u - θ) * eval u (derivative h) := by
    rw [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
  have he : eval u ((X - C θ) * h) = (u - θ) * eval u h := by
    rw [eval_mul, eval_sub, eval_X, eval_C]
  rw [hd, he, Valuation.map_mul]
  have hpos : 0 < v (eval u h) := lt_of_le_of_lt zero_le hh
  have hθpos : 0 < v (u - θ) := lt_of_le_of_lt zero_le hθ
  have h1 : v (eval u h) * r < v (u - θ) * v (eval u h) := by
    rw [mul_comm (v (u - θ))]
    exact mul_lt_mul_of_pos_left hθ hpos
  have h2 : v ((u - θ) * eval u (derivative h)) * r < v (u - θ) * v (eval u h) := by
    rw [Valuation.map_mul, mul_assoc]
    exact mul_lt_mul_of_pos_left hh hθpos
  rcases le_max_iff.1 (Valuation.map_add v (eval u h) ((u - θ) * eval u (derivative h)))
    with h3 | h3
  · exact lt_of_le_of_lt (mul_le_mul_left h3 r) h1
  · exact lt_of_le_of_lt (mul_le_mul_left h3 r) h2

/-- **valuation_eval_derivative_multiset_prod_mul_lt.** Proposition 6.19.29, part 3, of Volume 9 of the handbook, the strict form of Lemma 6.10.7. Let `s` be a finite multiset of elements of `L` with `r < v (u - θ)` for each `θ ∈ s`, and let `g = ∏ θ ∈ s, (X - θ)`. Then `v (g' u) * r < v (g u)`. -/
theorem valuation_eval_derivative_multiset_prod_mul_lt (s : Multiset L)
    (hs : ∀ θ ∈ s, r < v (u - θ)) :
    v (eval u (derivative (s.map fun a => X - C a).prod)) * r <
      v (eval u (s.map fun a => X - C a).prod) := by
  revert hs
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    rw [Multiset.map_zero, Multiset.prod_zero, derivative_one, eval_zero, eval_one,
      Valuation.map_zero, Valuation.map_one, zero_mul]
    exact zero_lt_iff.2 one_ne_zero
  | cons θ s ih =>
    intro hs
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact valuation_eval_derivative_X_sub_C_mul_mul_lt
      (ih fun a ha => hs a (Multiset.mem_cons_of_mem ha)) (hs θ (Multiset.mem_cons_self θ s))

/-- **valuation_eval_derivative_mul_lt_of_splits.** The strict form of Lemma 6.10.7 of Volume 9 of the handbook. Let `g ≠ 0` split over `L`, and let `r < v (u - θ)` for each root `θ` of `g` in `L`. Then `v (g' u) * r < v (g u)`. -/
theorem valuation_eval_derivative_mul_lt_of_splits {g : L[X]} (hg : g.Splits) (hg0 : g ≠ 0)
    (hr : ∀ θ, g.IsRoot θ → r < v (u - θ)) :
    v (eval u (derivative g)) * r < v (eval u g) := by
  have hc : 0 < v g.leadingCoeff :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (leadingCoeff_ne_zero.2 hg0))
  rw [hg.eq_prod_roots, derivative_C_mul, eval_mul, eval_mul, eval_C, Valuation.map_mul,
    Valuation.map_mul, mul_assoc]
  exact mul_lt_mul_of_pos_left (valuation_eval_derivative_multiset_prod_mul_lt g.roots
    fun θ hθ => hr θ (isRoot_of_mem_roots hθ)) hc

end Singularity
