/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Lipman.Cores

/-!
# The degree on `P^1` by transition functions: sums and principal divisors

Handbook: Volume 4, Section 2.3 (Examples in characteristic p).

This file proves parts 1 and 3 of Volume 4, Lemma 2.3.9 of the handbook in the model of `Singularity/Surface/Lipman/Cores.lean`. In that model a line bundle on `P^1_κ` with the charts `Spec κ[T]` and `Spec κ[T⁻¹]` is given by a transition function `c T^d` with `c ≠ 0`, and `d` is its degree (`Singularity.IsPOneTransition`).

Part 1 says `(D + D') · C = D · C + D' · C`. The handbook proof uses `O(D + D') ≅ O(D) ⊗ O(D')`. The tensor product of two line bundles has the product of the transition functions, and the degrees add. Part 3 says `div(g) · C = 0`. The handbook proof uses `O(div(g)) ≅ O_V`. The restriction to `C` is trivial, so after a change of the two trivializations its transition function is `1`, of degree `0`.

## Main results

* `Singularity.IsPOneTransition.one`: the trivial line bundle has the transition function `1` of degree `0`.
* `Singularity.IsPOneTransition.mul`: if `g` has degree `d` and `g'` has degree `d'`, then `g g'` has degree `d + d'`. This is part 1 in the model.
* `Singularity.isPOneTransition_principal`: a change of the two trivializations of the trivial line bundle gives a transition function of degree `0`. This is part 3 in the model.
* `Singularity.IsPOneTransition.add_principal`: if `g` has degree `d`, then the product of `g` with such a transition function also has degree `d`. This is `(D + div(g)) · C = D · C`, the form of part 3 that the relation after Lemma 2.3.9 uses.
* `Singularity.IsPOneTransition.eq_zero_of_principal`: each degree of a transition function of the trivial line bundle is `0`.

## What is not proved

There are no line bundles on `P^1_κ` here, and no degree of line bundles on schemes. The facts that a line bundle on `P^1_κ` is given by a transition function `c T^d`, that `O(D + D') ≅ O(D) ⊗ O(D')`, and that `O(div(g)) ≅ O_V`, are not proved. Only the computation with transition functions is proved.

## References

* [Har] R. Hartshorne, Algebraic Geometry, Sections II.6 and V.1.
-/

namespace Singularity

open LaurentPolynomial

section Transition

variable {k : Type*} [Field k]

/-- The trivial line bundle on `P^1` has the transition function `1`, of degree `0` (Volume 4, Lemma 2.3.9, part 3 of the handbook). -/
theorem IsPOneTransition.one : IsPOneTransition (1 : k[T;T⁻¹]) 0 :=
  ⟨1, one_ne_zero, by rw [map_one, T_zero, one_mul]⟩

/-- **Lemma 2.3.9, part 1, in the model** (Volume 4 of the handbook). The tensor product of two line bundles on `P^1` has the product of the transition functions. If `g` has degree `d` and `g'` has degree `d'`, then `g g'` has degree `d + d'`. -/
theorem IsPOneTransition.mul {g g' : k[T;T⁻¹]} {d d' : ℤ} (h : IsPOneTransition g d)
    (h' : IsPOneTransition g' d') : IsPOneTransition (g * g') (d + d') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
  rw [map_mul, T_add]
  ring

/-- **Lemma 2.3.9, part 3, in the model** (Volume 4 of the handbook). The bundle `O(div(g))` is trivial. A change of the two trivializations of the trivial bundle, by a unit `a` of `k[T]` and a unit `b` of `k[T⁻¹]`, gives a transition function of degree `0`. -/
theorem isPOneTransition_principal {a b : Polynomial k} (ha : IsUnit a) (hb : IsUnit b) :
    IsPOneTransition (Polynomial.toLaurent a * invert (Polynomial.toLaurent b)) 0 := by
  have h := (IsPOneTransition.one (k := k)).unit_change ha hb
  rwa [mul_one] at h

/-- Lemma 2.3.9, parts 1 and 3, in the model (Volume 4 of the handbook). If `g` has degree `d`, then the product of `g` with a transition function of the trivial bundle also has degree `d`. This is `(D + div(g)) · C = D · C`. -/
theorem IsPOneTransition.add_principal {g : k[T;T⁻¹]} {d : ℤ} (h : IsPOneTransition g d)
    {a b : Polynomial k} (ha : IsUnit a) (hb : IsUnit b) :
    IsPOneTransition (g * (Polynomial.toLaurent a * invert (Polynomial.toLaurent b))) d := by
  have h2 := h.mul (isPOneTransition_principal ha hb)
  rwa [add_zero] at h2

/-- Lemma 2.3.9, part 3, in the model (Volume 4 of the handbook). Each degree of a transition function of the trivial bundle is `0`. So `div(g) · C = 0`. -/
theorem IsPOneTransition.eq_zero_of_principal {a b : Polynomial k} (ha : IsUnit a)
    (hb : IsUnit b) {d : ℤ}
    (h : IsPOneTransition (Polynomial.toLaurent a * invert (Polynomial.toLaurent b)) d) :
    d = 0 :=
  h.unique (isPOneTransition_principal ha hb)

end Transition

end Singularity
