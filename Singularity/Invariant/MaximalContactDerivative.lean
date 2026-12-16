/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Singularity.Algebra.DerivationIdealPow
import Singularity.Algebra.Jacobian
import Singularity.Algebra.PurelyInseparableSurface

/-!
# Maximal contact from a derivative

This file proves parts (1) to (3) of Proposition 1.3.3 of Volume 10 of the handbook. Let
`f ∈ k[x_1, ..., x_{n-1}, z]` have order `d ≥ 1` at the origin, let `h = ∂^d f / ∂z^d` and
`g = ∂^(d-1) f / ∂z^(d-1)`, let `U = {h ≠ 0}` and `H = V(g) ∩ U`. Then

1. the order of `f` at every point of `U` is at most `d`;
2. `H` is a regular hypersurface through the origin;
3. every point of `U` at which `f` has order `d` lies in `H`.

Here the polynomial ring is `MvPolynomial σ R` with a variable `z : σ`, and a point is an ideal
`p` (a prime ideal for a point of `Spec`). The order of `f` at `p` is at least `e` when `f ∈ p^e`,
and `p ∈ U` when `h ∉ p`. The proof is the one of the book: a derivation maps `p^(e+1)` into `p^e`
(`Singularity.derivation_mem_pow_succ`, Volume 6, Lemma 1.2.4), so `∂^j/∂z^j` maps `p^(e+j)` into
`p^e` (`Singularity.iterate_derivation_mem_pow`).

For (2) the book uses the Jacobian criterion: `∂g/∂z = h` does not vanish on `H`. Here the
regularity is proved at every point of `H`, closed or not, over a field and with finitely many
variables. Let `p` be a prime ideal with `g ∈ p` and `h ∉ p`. The local ring of `k[X_i]` at `p` is
regular, since `k[X_i]` is a regular ring (`MvPolynomial.isRegularRing_of_isRegularRing` of
Mathlib). The image of `g` in it is not in the square of the maximal ideal, since otherwise
`h = ∂g/∂z ∈ p`. So the local ring of `V(g)` at `p` is regular
(`Singularity.Algebra.isRegularLocalRing_quotient_of_derivation`).

Parts (1) to (3) hold over every commutative ring, in every characteristic: characteristic zero is
used only to arrange the hypothesis `h(0) ≠ 0`. Part (4), that `H` has maximal contact, is not
proved in the book (it cites [Kol07, Chapter 3] and [Wlo05]). It is stated as
`Singularity.MaximalContactCharZero` in `Singularity/Invariant/MaximalContactBook.lean`, with
Definition 1.3.2, and proved by Giraud's lemma in `Singularity/Invariant/MaximalContactProof.lean`,
with Proposition 1.3.3 in the form of the book.

## Main results

* `Singularity.iterate_derivation_mem_pow`: a derivation applied `j` times maps `I^(e+j)` into
  `I^e`.
* `Singularity.notMem_pow_succ_of_iterate_pderiv_notMem`: Proposition 1.3.3(1). If `h ∉ p`, then
  `f ∉ p^(d+1)`.
* `Singularity.iterate_pred_pderiv_mem_of_mem_pow`: Proposition 1.3.3(3). If `f ∈ p^d`, then
  `g ∈ p`.
* `Singularity.eval_iterate_pred_pderiv_eq_zero`: Proposition 1.3.3(2), `H` passes through every
  rational point at which `f` has order at least `d`, in particular the origin.
* `Singularity.pderiv_iterate_pred` and `Singularity.iterate_pred_pderiv_ne_C`: `∂g/∂z = h`, so
  `g` is not a constant.
* `Singularity.isRegularLocalRing_maximalContact`: Proposition 1.3.3(2), `V(g)` is regular at
  every point of `H`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

section Iterate

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B]

/-- A derivation applied `j` times maps `I^(e+j)` into `I^e`. -/
theorem iterate_derivation_mem_pow (D : Derivation R B B) (I : Ideal B) (e : ℕ) :
    ∀ j : ℕ, ∀ x ∈ I ^ (e + j), (⇑D)^[j] x ∈ I ^ e
  | 0 => fun x hx => by simpa using hx
  | j + 1 => fun x hx => by
    rw [Function.iterate_succ_apply]
    exact iterate_derivation_mem_pow D I e j (D x)
      (derivation_mem_pow_succ D I (e + j) x (by rwa [← add_assoc] at hx))

end Iterate

section MaximalContact

variable {σ R : Type*} [CommRing R] (z : σ) (d : ℕ) (f : MvPolynomial σ R)

/-- **The order is at most `d` on `U`** (Proposition 1.3.3(1) of Volume 10). If
`h = ∂^d f / ∂z^d` is not in the ideal `p`, then `f ∉ p^(d+1)`: the order of `f` at every point of
`U = {h ≠ 0}` is at most `d`. -/
theorem notMem_pow_succ_of_iterate_pderiv_notMem {p : Ideal (MvPolynomial σ R)}
    (hh : (⇑(pderiv z))^[d] f ∉ p) : f ∉ p ^ (d + 1) := fun hf =>
  hh (by simpa using iterate_derivation_mem_pow (pderiv z) p 1 d f (by rwa [add_comm]))

/-- **The points of order `d` lie on `V(g)`** (Proposition 1.3.3(3) of Volume 10). If `d ≥ 1`
and `f ∈ p^d`, then `g = ∂^(d-1) f / ∂z^(d-1)` is in `p`. -/
theorem iterate_pred_pderiv_mem_of_mem_pow {p : Ideal (MvPolynomial σ R)} (hd : 1 ≤ d)
    (hf : f ∈ p ^ d) : (⇑(pderiv z))^[d - 1] f ∈ p := by
  simpa using iterate_derivation_mem_pow (pderiv z) p 1 (d - 1) f
    (by rwa [Nat.add_sub_cancel' hd])

/-- **`H` passes through the origin** (Proposition 1.3.3(2) of Volume 10). If `d ≥ 1` and `f` has
order at least `d` at the rational point `a`, then `g(a) = 0`. For `a = 0` this is the origin. -/
theorem eval_iterate_pred_pderiv_eq_zero (hd : 1 ≤ d) (a : σ → R)
    (hf : f ∈ pointIdeal a ^ d) : eval a ((⇑(pderiv z))^[d - 1] f) = 0 :=
  eval_eq_zero_of_mem_pointIdeal (iterate_pred_pderiv_mem_of_mem_pow z d f hd hf)

/-- `∂g/∂z = h` for `d ≥ 1`. -/
theorem pderiv_iterate_pred (hd : 1 ≤ d) :
    pderiv z ((⇑(pderiv z))^[d - 1] f) = (⇑(pderiv z))^[d] f := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, Function.iterate_succ_apply']

/-- If `h ≠ 0`, then `g` is not a constant, since `∂g/∂z = h`. So `V(g)` is a hypersurface. -/
theorem iterate_pred_pderiv_ne_C (hd : 1 ≤ d) (hh : (⇑(pderiv z))^[d] f ≠ 0) (c : R) :
    (⇑(pderiv z))^[d - 1] f ≠ C c := fun h =>
  hh (by rw [← pderiv_iterate_pred z d f hd, h, pderiv_C])

end MaximalContact

/-- **`H` is regular** (Proposition 1.3.3(2) of Volume 10). Let `k` be a field, `σ` finite,
`d ≥ 1`, and let `p` be a prime ideal of `k[X_i : i ∈ σ]`, a point of `H`: `g ∈ p` and `h ∉ p`.
Then the local ring of `V(g)` at `p` is regular. Indeed the local ring of `k[X_i]` at `p` is
regular, and the image of `g` is not in the square of its maximal ideal, since `∂g/∂z = h ∉ p`. -/
theorem isRegularLocalRing_maximalContact {σ k : Type*} [Field k] [Finite σ] (z : σ) {d : ℕ}
    {f : MvPolynomial σ k} (hd : 1 ≤ d) (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    (hg : (⇑(pderiv z))^[d - 1] f ∈ p) (hh : (⇑(pderiv z))^[d] f ∉ p) :
    IsRegularLocalRing (Localization.AtPrime p ⧸ Ideal.span
      {algebraMap (MvPolynomial σ k) (Localization.AtPrime p) ((⇑(pderiv z))^[d - 1] f)}) := by
  have := Algebra.isRegularLocalRing_quotient_of_derivation (pderiv z) p hg
    (by rwa [pderiv_iterate_pred z d f hd])
  rwa [Ideal.map_span, Set.image_singleton] at this

end Singularity
