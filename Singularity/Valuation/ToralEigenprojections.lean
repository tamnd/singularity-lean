/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationGradings

/-!
# The eigenprojections of an element with `x ^ p = x` in characteristic `p`

Let `p` be a prime and let `A` be a commutative ring of characteristic `p`. Let `x ∈ A` with `x ^ p = x`. For `i : ZMod p` write `c i` for the image of `i` in `A`. This file defines the eigenprojection `e i = 1 - (x - c i) ^ (p - 1)` and proves that `x e i = c i e i`, that `e i` is an idempotent, that `e i e j = 0` for `i ≠ j` and that the sum of all `e i` is `1`.

This is the algebra of the multiplicative case of a derivation `E` with `E ^ p = E` on a power series ring of characteristic `p`. The eigenprojections of `E` give the eigen-coordinates, but the geometric use is not in Lean.

## Main definitions

* `Singularity.eigenproj x i`: the eigenprojection `1 - (x - c i) ^ (p - 1)`.

## Main results

* `Singularity.sub_castHom_mul_eigenproj`: if `x ^ p = x`, then `(x - c i) e i = 0`.
* `Singularity.mul_eigenproj`: if `x ^ p = x`, then `x e i = c i e i`.
* `Singularity.eigenproj_mul_self`: if `x ^ p = x`, then `e i e i = e i`.
* `Singularity.eigenproj_mul_eigenproj_of_ne`: if `x ^ p = x` and `i ≠ j`, then `e i e j = 0`.
* `Singularity.sum_eigenproj`: the sum of `e i` over all `i : ZMod p` is `1`.

## The proof

In characteristic `p` the Frobenius map is additive (`sub_pow_char`), and `c i ^ p = c i` (`ZMod.pow_card`). So `(x - c i) ^ p = x ^ p - c i ^ p = x - c i`. Then `(x - c i) e i = (x - c i) - (x - c i) ^ p = 0`. This is the first statement, and the second statement is the same equation in another form.

The exponent `p - 1` is at least `1`. So `(x - c i) ^ (p - 1) e i = 0` by the first statement, and `e i e i = e i - (x - c i) ^ (p - 1) e i = e i`.

For `i ≠ j`, the product `f = e i e j` satisfies `x f = c i f` and `x f = c j f`. So `(c i - c j) f = 0`. The element `i - j` of the field `ZMod p` is not zero, so its image `c i - c j` is a unit of `A`, and `f = 0`.

The identity `Σ_i (1 - (X - i) ^ (p - 1)) = 1` holds in `(ZMod p)[X]` (`Singularity.sum_one_sub_X_sub_C_pow`). The ring homomorphism from `(ZMod p)[X]` to `A` that sends `X` to `x` gives `Σ_i e i = 1`. This statement does not use `x ^ p = x`.

## The choices

The image of `i : ZMod p` in `A` is `ZMod.castHom (dvd_refl p) A i`. This is a ring homomorphism, so the image of `i ^ p` is the `p`-th power of the image of `i`. The element `x` is an element of a commutative ring. An endomorphism `E` with `E ^ p = E` gives such an element in the commutative subring that `E` generates.

## What is not proved

* The file does not treat a derivation `E` with `E ^ p = E` on a power series ring. The eigen-coordinates and the geometric use of the eigenprojections are not in Lean.

## References

* `Singularity/Algebra/DerivationGradings.lean` (the identity `Σ_i (1 - (X - i) ^ (p - 1)) = 1` in `(ZMod p)[X]`).
* Mathlib, `Mathlib.Algebra.CharP.Lemmas` (the Frobenius map in characteristic `p`).
* Mathlib, `Mathlib.FieldTheory.Finite.Basic` (`ZMod.pow_card`, the little theorem of Fermat).
-/

namespace Singularity

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p]

/-- **The eigenprojection.** For `x ∈ A` and `i : ZMod p`, the eigenprojection is `e i = 1 - (x - c i) ^ (p - 1)`, where `c i` is the image of `i` in `A`. -/
def eigenproj (x : A) (i : ZMod p) : A :=
  1 - (x - ZMod.castHom (dvd_refl p) A i) ^ (p - 1)

/-- **The eigenprojection is in the kernel of `x - c i`.** If `x ^ p = x`, then `(x - c i) e i = 0`. -/
theorem sub_castHom_mul_eigenproj {x : A} (hx : x ^ p = x) (i : ZMod p) :
    (x - ZMod.castHom (dvd_refl p) A i) * eigenproj x i = 0 := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hX : (x - ZMod.castHom (dvd_refl p) A i) ^ p = x - ZMod.castHom (dvd_refl p) A i := by
    rw [sub_pow_char, hx, ← map_pow, ZMod.pow_card]
  unfold eigenproj
  rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), hX, sub_self]

/-- **The eigenprojection is an eigenvector.** If `x ^ p = x`, then `x e i = c i e i`. -/
theorem mul_eigenproj {x : A} (hx : x ^ p = x) (i : ZMod p) :
    x * eigenproj x i = ZMod.castHom (dvd_refl p) A i * eigenproj x i := by
  have h := sub_castHom_mul_eigenproj hx i
  rwa [sub_mul, sub_eq_zero] at h

/-- **The eigenprojection is an idempotent.** If `x ^ p = x`, then `e i e i = e i`. -/
theorem eigenproj_mul_self {x : A} (hx : x ^ p = x) (i : ZMod p) :
    eigenproj x i * eigenproj x i = eigenproj x i := by
  have hp2 := (Fact.out : p.Prime).two_le
  have h : (x - ZMod.castHom (dvd_refl p) A i) ^ (p - 1) * eigenproj x i = 0 := by
    obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 := ⟨p - 2, by omega⟩
    rw [hn, pow_succ, mul_assoc, sub_castHom_mul_eigenproj hx i, mul_zero]
  show (1 - (x - ZMod.castHom (dvd_refl p) A i) ^ (p - 1)) * eigenproj x i = eigenproj x i
  rw [sub_mul, one_mul, h, sub_zero]

/-- **Two different eigenprojections are orthogonal.** If `x ^ p = x` and `i ≠ j`, then `e i e j = 0`. -/
theorem eigenproj_mul_eigenproj_of_ne {x : A} (hx : x ^ p = x) {i j : ZMod p} (hij : i ≠ j) :
    eigenproj x i * eigenproj x j = 0 := by
  have h1 : x * (eigenproj x i * eigenproj x j) =
      ZMod.castHom (dvd_refl p) A i * (eigenproj x i * eigenproj x j) := by
    rw [← mul_assoc, mul_eigenproj hx i, mul_assoc]
  have h2 : x * (eigenproj x i * eigenproj x j) =
      ZMod.castHom (dvd_refl p) A j * (eigenproj x i * eigenproj x j) := by
    rw [mul_left_comm, mul_eigenproj hx j, mul_left_comm]
  have h3 : (ZMod.castHom (dvd_refl p) A i - ZMod.castHom (dvd_refl p) A j) *
      (eigenproj x i * eigenproj x j) = 0 := by
    rw [sub_mul, ← h1, ← h2, sub_self]
  have hne : (i - j : ZMod p) ≠ 0 := sub_ne_zero.mpr hij
  have hu : IsUnit (ZMod.castHom (dvd_refl p) A (i - j)) :=
    (isUnit_iff_ne_zero.mpr hne).map (ZMod.castHom (dvd_refl p) A)
  rw [map_sub] at hu
  exact hu.mul_right_eq_zero.mp h3

/-- **The eigenprojections add up to `1`.** For each `x ∈ A`, the sum of `e i` over all `i : ZMod p` is `1`. The hypothesis `x ^ p = x` is not needed. -/
theorem sum_eigenproj (x : A) : ∑ i : ZMod p, eigenproj x i = 1 := by
  let φ := Polynomial.eval₂RingHom' (ZMod.castHom (dvd_refl p) A) x (fun a => Commute.all _ _)
  have h := congrArg φ (sum_one_sub_X_sub_C_pow (p := p))
  have hX : φ Polynomial.X = x := Polynomial.eval₂_X _ _
  have hC : ∀ a, φ (Polynomial.C a) = ZMod.castHom (dvd_refl p) A a := fun a =>
    Polynomial.eval₂_C _ _
  simp only [map_sum, map_sub, map_one, map_pow, hX, hC] at h
  exact h

end Singularity
