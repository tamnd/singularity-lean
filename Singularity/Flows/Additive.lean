/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.LinearCombination
import Singularity.Valuation.T1TieAdditive

/-!
# Additive polynomials

This file states Definition 5.4.1 of Volume 10 and proves Theorem 5.4.2(a), (b) and (c) of Ore. A polynomial `A ∈ K[T]` is additive if `A(X + Y) = A(X) + A(Y)` in `K[X, Y]`, and it is a `p`-polynomial if it has the form `∑_i a_i T^{p^i}`. Over a field of characteristic `p` the two notions agree, and over an infinite field `A` is additive as soon as `A(x + y) = A(x) + A(y)` for all `x, y ∈ K`. That a `p`-polynomial is additive as a function is `Singularity.eval_add_of_coeff_ne_zero`. The `p`-polynomials form the ring `K{τ}` of Definition 5.4.1 under addition and composition: a `p`-polynomial `A` satisfies `A(U + V) = A(U) + A(V)` for polynomials `U` and `V`, so composition distributes over addition, and a composite of additive polynomials is additive.

The proof goes through the Hasse derivatives `D_n`. The Taylor expansion `A(X + Y) = ∑_n (D_n A)(X) Y^n` shows that `A` is additive exactly when `A(0) = 0` and `D_n A` is the constant `a_n` for every `n ≥ 1` (`Singularity.isAdditivePoly_iff_hasseDeriv`). The coefficient of `T^j` in `D_n A` is `C(j + n, n) a_{j + n}`. If `m` is a power of `p`, then `p` divides `C(m, n)` for `0 < n < m`. If `m ≥ 1` is not a power of `p`, then some `C(m, n)` with `0 < n < m` is prime to `p`, by Lucas (`Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat`).

For a finite additive subgroup `W` of a field, `P_W = ∏_{w ∈ W} (T - w)` satisfies `P_W(T + s) = P_W(T)` for `s ∈ W`. So `P_W(X + Y) - P_W(X) - P_W(Y)`, a polynomial in `Y` of degree less than `|W|`, vanishes at the `|W|` points of `W` and is zero. For the Galois descent in (c), each `σ ∈ Gal(L / K)` permutes a stable `W`, so it fixes the coefficients of `P_W`, and these lie in `K` by infinite Galois theory (`InfiniteGalois.mem_range_algebraMap_iff_fixed`). A separable closure `K^sep` of `K` is Galois over `K` (`IsSepClosure.isGalois`), so this covers the case of the book.

## Main definitions

* `Singularity.IsAdditivePoly A`: Definition 5.4.1, `A(X + Y) = A(X) + A(Y)` in `K[X][Y]`.
* `Singularity.IsPPolynomial p A`: Definition 5.4.1, every exponent of `A` is a power of `p`.
* `Singularity.pPolynomials K p`: Definition 5.4.1, the ring `K{τ}` of the `p`-polynomials under addition and composition (`Singularity.instRingPPolynomials`), with `τ = T^p` (`Singularity.pPolynomials.tau`) and the constants `a ↦ a T` (`Singularity.pPolynomials.const`).

## Main results

* `Singularity.IsPPolynomial.comp_add` and `Singularity.IsPPolynomial.comp`: a `p`-polynomial is additive under composition, and the `p`-polynomials are closed under composition.
* `Singularity.pPolynomials.tau_mul_const`: the rule `τ ∘ a = a^p τ` of `K{τ}`, and `Singularity.pPolynomials.coe_tau_pow`: `τ^i = T^{p^i}`.
* `Singularity.isAdditivePoly_iff_hasseDeriv`: `A` is additive exactly when `A(0) = 0` and `D_n A = a_n` for `n ≥ 1`.
* `Singularity.isAdditivePoly_iff_isPPolynomial`: Theorem 5.4.2(a), over a field of characteristic `p` a polynomial is additive exactly when it is a `p`-polynomial.
* `Singularity.isAdditivePoly_iff_eval_add`: Theorem 5.4.2(a), over an infinite field of characteristic `p` a polynomial is additive exactly when it is additive as a function.
* `Singularity.IsPPolynomial.separable_iff`: a `p`-polynomial is separable exactly when `a_0 ≠ 0`.
* `Singularity.IsPPolynomial.eq_C_mul_prod_roots`: Theorem 5.4.2(b), a split `p`-polynomial with `a_1 ≠ 0` has `deg A` distinct roots and `A = a_n ∏_w (T - w)`; its roots are closed under addition (`Singularity.IsPPolynomial.add_mem_roots`).
* `Singularity.IsPPolynomial.exists_submodule_eq_rootSet`: Theorem 5.4.2(b) as stated in the book, the roots of a separable `p`-polynomial of degree `p^n` in an algebraically closed field `Ω ⊇ K` form an `𝔽_p`-subspace `W` of `Ω` of dimension `n`, and `A = a_n ∏_{w ∈ W} (T - w)`.
* `Singularity.isAdditivePoly_prod_X_sub_C`, `Singularity.separable_prod_X_sub_C` and `Singularity.isPPolynomial_prod_X_sub_C`: Theorem 5.4.2(c), `P_W` is a separable additive polynomial, a `p`-polynomial in characteristic `p`, and `|W|` is a power of `p`.
* `Singularity.prod_X_sub_C_mem_lifts`: Theorem 5.4.2(c), the Galois descent: if `L / K` is Galois and `W ⊆ L` is stable under `Gal(L / K)`, then `P_W ∈ K[T]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity

section CommRing

variable {K : Type*} [CommRing K]

/-- Definition 5.4.1: a polynomial `A` is additive if `A(X + Y) = A(X) + A(Y)` in `K[X, Y]`. We write `K[X, Y]` as `K[X][Y]`, so `X` is the constant `C X` and `Y` is the variable. -/
def IsAdditivePoly (A : K[X]) : Prop :=
  (A.map C : K[X][X]).comp (X + C X) = A.map C + C A

/-- Definition 5.4.1: `A` is a `p`-polynomial if every exponent of `A` is a power of `p`, that is, `A = ∑_i a_i T^{p^i}`. -/
def IsPPolynomial (p : ℕ) (A : K[X]) : Prop :=
  ∀ m, A.coeff m ≠ 0 → ∃ i, m = p ^ i

/-- The coefficient of `Y^n` in `A(X + Y)` is the Hasse derivative `D_n A`. -/
theorem coeff_taylor_X_map_C (A : K[X]) (n : ℕ) :
    (taylor X (A.map C)).coeff n = hasseDeriv n A := by
  rw [taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X]

/-- By the Taylor expansion `A(X + Y) = ∑_n (D_n A)(X) Y^n`, a polynomial `A` is additive exactly when `A(0) = 0` and its Hasse derivative `D_n A` is the constant `a_n` for every `n ≥ 1`. -/
theorem isAdditivePoly_iff_hasseDeriv {A : K[X]} :
    IsAdditivePoly A ↔ A.coeff 0 = 0 ∧ ∀ n, 0 < n → hasseDeriv n A = C (A.coeff n) := by
  have hl : ∀ n, ((A.map C : K[X][X]).comp (X + C X)).coeff n = hasseDeriv n A := fun n => by
    rw [← taylor_apply, coeff_taylor_X_map_C]
  have hr : ∀ n, (A.map C + C A : K[X][X]).coeff n = C (A.coeff n) + if n = 0 then A else 0 :=
    fun n => by rw [coeff_add, coeff_map, coeff_C]
  rw [IsAdditivePoly, Polynomial.ext_iff]
  simp only [hl, hr]
  constructor
  · intro h
    refine ⟨C_eq_zero.1 ?_, fun n hn => by simpa [hn.ne'] using h n⟩
    have h0 := h 0
    simp only [hasseDeriv_zero', ↓reduceIte] at h0
    linear_combination -h0
  · rintro ⟨h0, h⟩ n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0]
    · simp [h n hn, hn.ne']

/-- The Hasse derivative `D_n A` is the constant `a_n` exactly when `C(j + n, n) a_{j + n} = 0` for every `j ≥ 1`. -/
theorem hasseDeriv_eq_C_coeff_iff {A : K[X]} {n : ℕ} :
    hasseDeriv n A = C (A.coeff n) ↔ ∀ j, 0 < j → ((j + n).choose n : K) * A.coeff (j + n) = 0 := by
  rw [Polynomial.ext_iff]
  refine forall_congr' fun j => ?_
  rw [hasseDeriv_coeff, coeff_C]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · simp [hj.ne', hj]

end CommRing

section Field

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [hK : CharP K p]

/-- Theorem 5.4.2(a) of Ore: over a field of characteristic `p`, a polynomial is additive exactly when it is a `p`-polynomial. -/
theorem isAdditivePoly_iff_isPPolynomial {A : K[X]} : IsAdditivePoly A ↔ IsPPolynomial p A := by
  rw [isAdditivePoly_iff_hasseDeriv]
  simp only [hasseDeriv_eq_C_coeff_iff]
  constructor
  · rintro ⟨h0, h⟩ m hm
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => hm (e ▸ h0)
    refine ⟨multiplicity p m, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hm0 fun i hi => ?_⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    have hc := h i (by omega) (m - i) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hc
    exact Nat.modEq_zero_iff_dvd.2
      ((CharP.cast_eq_zero_iff K p _).1 ((mul_eq_zero.1 hc).resolve_right hm))
  · intro h
    refine ⟨?_, fun n hn j hj => ?_⟩
    · by_contra h0
      obtain ⟨i, hi⟩ := h 0 h0
      exact (pow_pos hp.out.pos i).ne hi
    · by_cases hc : A.coeff (j + n) = 0
      · rw [hc, mul_zero]
      obtain ⟨i, hi⟩ := h _ hc
      have hni : n ≠ p ^ i := by
        rw [← hi]
        omega
      rw [hi, (CharP.cast_eq_zero_iff K p _).2 (hp.out.dvd_choose_pow hn.ne' hni), zero_mul]

/-- Over an infinite field of characteristic `p`, a polynomial that is additive as a function is a `p`-polynomial. For each `y` the polynomials `A(T + y)` and `A(T) + A(y)` agree on `K`, so they are equal, and comparing the coefficients of `T^n` gives `(D_n A)(y) = a_n` for `n ≥ 1`. -/
theorem isPPolynomial_of_eval_add [Infinite K] {A : K[X]}
    (h : ∀ x y, A.eval (x + y) = A.eval x + A.eval y) : IsPPolynomial p A := by
  rw [← isAdditivePoly_iff_isPPolynomial, isAdditivePoly_iff_hasseDeriv]
  refine ⟨?_, fun n hn => Polynomial.funext fun y => ?_⟩
  · rw [coeff_zero_eq_eval_zero, eval_zero_of_additive h]
  · have ht : taylor y A = A + C (A.eval y) := Polynomial.funext fun x => by
      rw [taylor_eval, eval_add, eval_C, h]
    have hn' := Polynomial.ext_iff.1 ht n
    rw [taylor_coeff, coeff_add, coeff_C_of_ne_zero hn.ne', add_zero] at hn'
    rw [eval_C, hn']

include hp hK in
/-- Theorem 5.4.2(a) of Ore: over an infinite field of characteristic `p`, a polynomial is additive exactly when `A(x + y) = A(x) + A(y)` for all `x, y ∈ K`. -/
theorem isAdditivePoly_iff_eval_add [Infinite K] {A : K[X]} :
    IsAdditivePoly A ↔ ∀ x y, A.eval (x + y) = A.eval x + A.eval y :=
  ⟨fun h => eval_add_of_coeff_ne_zero ((isAdditivePoly_iff_isPPolynomial p).1 h),
    fun h => (isAdditivePoly_iff_isPPolynomial p).2 (isPPolynomial_of_eval_add p h)⟩

end Field

section PRing

variable {R : Type*} [CommRing R]

/-- A `p`-polynomial `A` over a commutative ring of characteristic `p` is additive under composition: `A(U + V) = A(U) + A(V)` for all polynomials `U` and `V`. -/
theorem IsPPolynomial.comp_add {p : ℕ} [Fact p.Prime] [CharP R p]
    {A : R[X]} (hA : IsPPolynomial p A) (U V : R[X]) :
    A.comp (U + V) = A.comp U + A.comp V := by
  simp only [Polynomial.comp, eval₂_eq_eval_map]
  refine eval_add_of_coeff_ne_zero (fun n hn => hA n fun h => hn ?_) U V
  rw [coeff_map, h, map_zero]

/-- A `p`-polynomial has no constant term, so `A(0) = 0`. -/
theorem IsPPolynomial.comp_zero {p : ℕ} [hp : Fact p.Prime]
    {A : R[X]} (hA : IsPPolynomial p A) : A.comp 0 = 0 := by
  rw [Polynomial.comp_zero, ← coeff_zero_eq_eval_zero, C_eq_zero]
  by_contra h
  obtain ⟨i, hi⟩ := hA 0 h
  exact (pow_pos hp.out.pos i).ne hi

/-- The polynomial `T = T^{p^0}` is a `p`-polynomial. -/
theorem isPPolynomial_X (p : ℕ) : IsPPolynomial p (X : R[X]) :=
  fun m hm => ⟨0, by rw [pow_zero]; by_contra h; exact hm (coeff_X_of_ne_one h)⟩

variable (R) in
/-- **Definition 5.4.1, the ring `K{τ}`**, as a set: the additive group of the `p`-polynomials `∑_i a_i T^{p^i}` in `R[T]`. Its multiplication is composition, see the `Ring` instance. -/
def pPolynomials (p : ℕ) : AddSubgroup R[X] where
  carrier := {A | IsPPolynomial p A}
  add_mem' {A B} hA hB m hm := by
    rw [coeff_add] at hm
    by_cases h : A.coeff m = 0
    · rw [h, zero_add] at hm
      exact hB m hm
    · exact hA m h
  zero_mem' m hm := (hm (coeff_zero m)).elim
  neg_mem' {A} hA m hm := hA m (by rwa [coeff_neg, neg_ne_zero] at hm)

/-- A polynomial lies in `K{τ}` if and only if it is a `p`-polynomial. -/
theorem mem_pPolynomials {p : ℕ} {A : R[X]} : A ∈ pPolynomials R p ↔ IsPPolynomial p A :=
  Iff.rfl

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [hK : CharP K p]

/-- The `p`-polynomials are closed under composition: if `A` and `B` are additive, then so is `A ∘ B`. -/
theorem IsPPolynomial.comp {A B : K[X]} (hA : IsPPolynomial p A) (hB : IsPPolynomial p B) :
    IsPPolynomial p (A.comp B) := by
  have hA' : IsPPolynomial p (A.map (C : K →+* K[X])) := fun n hn =>
    hA n fun h => hn (by rw [coeff_map, h, map_zero])
  rw [← isAdditivePoly_iff_isPPolynomial p] at hB ⊢
  unfold IsAdditivePoly at hB ⊢
  rw [Polynomial.map_comp, comp_assoc, hB, hA'.comp_add, comp_C, eval_map]
  rfl

/-- **Definition 5.4.1.** The `p`-polynomials form a ring `K{τ}` under addition and composition, with unit `T`. Composition distributes over addition on the left because the `p`-polynomials are additive. -/
noncomputable instance instRingPPolynomials : Ring (pPolynomials K p) where
  __ := (pPolynomials K p).toAddCommGroup
  mul A B := ⟨(A : K[X]).comp B, IsPPolynomial.comp p A.2 B.2⟩
  one := ⟨X, isPPolynomial_X p⟩
  mul_assoc A B C := Subtype.ext (comp_assoc (A : K[X]) B C)
  one_mul _ := Subtype.ext X_comp
  mul_one _ := Subtype.ext comp_X
  left_distrib A B C := Subtype.ext (IsPPolynomial.comp_add A.2 B C)
  right_distrib _ _ _ := Subtype.ext add_comp
  zero_mul _ := Subtype.ext zero_comp
  mul_zero A := Subtype.ext (IsPPolynomial.comp_zero A.2)

namespace pPolynomials

/-- Multiplication in `K{τ}` is composition. -/
theorem coe_mul (A B : pPolynomials K p) : ((A * B : pPolynomials K p) : K[X]) = (A : K[X]).comp B :=
  rfl

/-- The unit of `K{τ}` is `T`. -/
theorem coe_one : ((1 : pPolynomials K p) : K[X]) = X :=
  rfl

variable (K) in
/-- The element `τ = T^p` of `K{τ}`. -/
noncomputable def tau : pPolynomials K p :=
  ⟨X ^ p, fun m hm => ⟨1, by rw [pow_one]; by_contra h; exact hm (by simp [coeff_X_pow, h])⟩⟩

omit hp hK in
/-- `τ = T^p`. -/
theorem coe_tau : ((tau K p : pPolynomials K p) : K[X]) = X ^ p :=
  rfl

variable (K) in
/-- The constants of `K{τ}`: the constant `a` stands for `a T`. This is a ring homomorphism `K → K{τ}`. -/
noncomputable def const : K →+* pPolynomials K p where
  toFun a := ⟨C a * X, fun m hm => ⟨0, by
    rw [pow_zero]; by_contra h; exact hm (by rw [coeff_C_mul, coeff_X_of_ne_one h, mul_zero])⟩⟩
  map_one' := Subtype.ext (show C 1 * X = X by rw [C_1, one_mul])
  map_mul' a b := Subtype.ext (by
    change C (a * b) * X = (C a * X).comp (C b * X)
    rw [mul_comp, C_comp, X_comp, C_mul, mul_assoc])
  map_zero' := Subtype.ext (show C 0 * X = 0 by rw [C_0, zero_mul])
  map_add' a b := Subtype.ext (show C (a + b) * X = C a * X + C b * X by rw [C_add, add_mul])

/-- `τ^i = T^{p^i}`. -/
theorem coe_tau_pow (i : ℕ) : ((tau K p ^ i : pPolynomials K p) : K[X]) = X ^ p ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, pow_one, coe_one]
  | succ i ih => rw [pow_succ (tau K p) i, coe_mul, ih, coe_tau, X_pow_comp, ← pow_mul, ← pow_succ']

/-- **Definition 5.4.1, the rule `τ ∘ a = a^p τ`** in `K{τ}`: `(a T)^p = a^p T^p`. -/
theorem tau_mul_const (a : K) : tau K p * const K p a = const K p (a ^ p) * tau K p :=
  Subtype.ext (by
    change (X ^ p).comp (C a * X) = (C (a ^ p) * X).comp (X ^ p)
    rw [X_pow_comp, mul_comp, C_comp, X_comp, mul_pow, C_pow])

end pPolynomials

end PRing

section Roots

variable {F : Type*} [Field F]

/-- The polynomial `P_W = ∏_{w ∈ W} (T - w)` of a finite additive subgroup `W` is invariant under the translations by `W`: `P_W(T + s) = P_W(T)` for `s ∈ W`. -/
theorem prod_X_sub_C_comp_X_add_C (W : AddSubgroup F) [Fintype W] {s : F} (hs : s ∈ W) :
    (∏ w : W, (X - C (w : F))).comp (X + C s) = ∏ w : W, (X - C (w : F)) := by
  rw [prod_comp]
  exact Fintype.prod_equiv (Equiv.subRight ⟨s, hs⟩) _ _ fun w => by
    simp only [sub_comp, X_comp, C_comp, Equiv.subRight_apply, AddSubgroup.coe_sub, map_sub]
    ring

/-- Theorem 5.4.2(c) of Ore: for a finite additive subgroup `W` of a field, `P_W = ∏_{w ∈ W} (T - w)` is additive. The difference `P_W(X + Y) - P_W(X) - P_W(Y)`, a polynomial in `Y` over `F[X]`, has degree less than `|W|` because `P_W` is monic, and it vanishes at every `Y = w ∈ W` because `P_W(X + w) = P_W(X)` and `P_W(w) = 0`. So it is zero. -/
theorem isAdditivePoly_prod_X_sub_C (W : AddSubgroup F) [Fintype W] :
    IsAdditivePoly (∏ w : W, (X - C (w : F))) := by
  set P : F[X] := ∏ w : W, (X - C (w : F)) with hP
  have hdeg : P.natDegree = Fintype.card W := by
    rw [hP, natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C _]
    simp
  have hM : (P.map C : F[X][X]).Monic := (monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _).map C
  have hMdeg : (P.map C : F[X][X]).natDegree = Fintype.card W := by
    rw [natDegree_map_eq_of_injective C_injective, hdeg]
  have hTm : (taylor X (P.map C)).Monic := by
    rw [Monic, leadingCoeff_taylor]
    exact hM
  set Q : F[X][X] := (P.map C).comp (X + C X) - (P.map C + C P) with hQ
  have hlt : Q.degree < Fintype.card W := by
    have h1 : (taylor X (P.map C) - P.map C).degree < Fintype.card W := by
      have h := degree_sub_lt_left (p := taylor X (P.map C)) (q := P.map C)
        (by rw [degree_eq_natDegree hTm.ne_zero, degree_eq_natDegree hM.ne_zero, natDegree_taylor])
        hTm.ne_zero (by rw [leadingCoeff_taylor])
      rwa [degree_eq_natDegree hTm.ne_zero, natDegree_taylor, hMdeg] at h
    have h2 : (C P : F[X][X]).degree < Fintype.card W :=
      degree_C_le.trans_lt (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card W))
    rw [hQ, ← sub_sub, ← taylor_apply]
    exact (degree_sub_le _ _).trans_lt (max_lt h1 h2)
  have heval : ∀ w : W, Q.eval (C (w : F)) = 0 := by
    intro w
    have hPw : P.eval (w : F) = 0 := by
      rw [hP, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [eval_sub, eval_X, eval_C, sub_self])
    have hc : P.eval₂ C (X + C (w : F)) = P := prod_X_sub_C_comp_X_add_C W w.2
    rw [hQ, eval_sub, eval_add, eval_comp, eval_add, eval_X, eval_C, eval_C, eval_map, eval_map,
      eval₂_hom, hPw, map_zero, add_comm, hc, zero_add, sub_self]
  rw [IsAdditivePoly, ← sub_eq_zero]
  by_contra h
  exact h (eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q (f := fun w : W => C (w : F))
    (fun a b hab => Subtype.ext (C_injective hab)) heval ((natDegree_lt_iff_degree_lt h).2 hlt))

/-- Theorem 5.4.2(c) of Ore: `P_W` has `|W|` distinct roots, so it is separable. -/
theorem separable_prod_X_sub_C (W : AddSubgroup F) [Fintype W] :
    (∏ w : W, (X - C (w : F))).Separable :=
  separable_prod_X_sub_C_iff.2 Subtype.val_injective

/-- **Theorem 5.4.2(c) of Ore, the Galois descent.** Let `L / K` be a Galois extension, for example a separable closure `K^sep` of `K` (`IsSepClosure.isGalois`), and let `W` be a finite additive subgroup of `L` stable under `Gal(L / K)`. Then `P_W = ∏_{w ∈ W} (T - w)` has coefficients in `K`. Each `σ ∈ Gal(L / K)` permutes `W`, so it permutes the factors of `P_W` and fixes its coefficients, and an element of `L` fixed by `Gal(L / K)` lies in `K`. -/
theorem prod_X_sub_C_mem_lifts {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (W : AddSubgroup L) [Fintype W] (hW : ∀ σ : L ≃ₐ[K] L, ∀ w ∈ W, σ w ∈ W) :
    (∏ w : W, (X - C (w : L))) ∈ lifts (algebraMap K L) := by
  refine (lifts_iff_coeff_lifts _).2 fun n => (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => ?_
  have he : Function.Bijective fun w : W => (⟨σ w, hW σ w w.2⟩ : W) :=
    Finite.injective_iff_bijective.mp fun a b h => Subtype.ext (σ.injective (congrArg Subtype.val h))
  have hmap : (∏ w : W, (X - C (w : L))).map (σ : L →+* L) = ∏ w : W, (X - C (w : L)) := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    exact Fintype.prod_bijective _ he _ _ fun w => rfl
  have h := congrArg (fun P : L[X] => P.coeff n) hmap
  rw [coeff_map] at h
  exact h

variable (p : ℕ) [hp : Fact p.Prime] [hF : CharP F p]

/-- Theorem 5.4.2(c) of Ore: in characteristic `p`, `P_W` is a `p`-polynomial, and `|W|` is a power of `p`. -/
theorem isPPolynomial_prod_X_sub_C (W : AddSubgroup F) [Fintype W] :
    IsPPolynomial p (∏ w : W, (X - C (w : F))) ∧ ∃ n, Fintype.card W = p ^ n := by
  have hA := (isAdditivePoly_iff_isPPolynomial p).1 (isAdditivePoly_prod_X_sub_C W)
  have hmonic : (∏ w : W, (X - C (w : F))).Monic := monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _
  have hdeg : (∏ w : W, (X - C (w : F))).natDegree = Fintype.card W := by
    rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C _]
    simp
  refine ⟨hA, ?_⟩
  rw [← hdeg]
  exact hA _ (by rw [← leadingCoeff, hmonic.leadingCoeff]; exact one_ne_zero)

/-- The roots of a `p`-polynomial form an additive subgroup: they contain `0` and are closed under addition. -/
theorem IsPPolynomial.add_mem_roots {A : F[X]} (hA : IsPPolynomial p A) (hA0 : A ≠ 0) {x y : F}
    (hx : x ∈ A.roots) (hy : y ∈ A.roots) : x + y ∈ A.roots := by
  rw [mem_roots hA0, IsRoot] at hx hy ⊢
  rw [eval_add_of_coeff_ne_zero hA, hx, hy, add_zero]

omit hF in
/-- The constant term of a `p`-polynomial is zero, since `0` is not a power of `p`. -/
theorem IsPPolynomial.coeff_zero {A : F[X]} (hA : IsPPolynomial p A) : A.coeff 0 = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := hA 0 h
  exact pow_ne_zero i hp.out.ne_zero hi.symm

/-- A `p`-polynomial `A = ∑_i a_i T^{p^i}` is separable if and only if `a_0 ≠ 0`, where `a_0` is the coefficient of `T`: the derivative of `A` is the constant `a_0`. -/
theorem IsPPolynomial.separable_iff {A : F[X]} (hA : IsPPolynomial p A) :
    A.Separable ↔ A.coeff 1 ≠ 0 := by
  rw [separable_def, derivative_eq_C_coeff_one hA]
  refine ⟨fun h h1 => ?_, fun h1 =>
    isCoprime_one_right.of_isCoprime_of_dvd_right (isUnit_C.2 h1.isUnit).dvd⟩
  rw [h1, C_0, isCoprime_zero_right, Polynomial.isUnit_iff] at h
  obtain ⟨c, hc, hcA⟩ := h
  exact hc.ne_zero (by rw [← hA.coeff_zero p, ← hcA, coeff_C_zero])

omit hp in
/-- Theorem 5.4.2(b) of Ore: a `p`-polynomial `A` with `a_1 ≠ 0` that splits in `F` has `deg A` distinct roots, and `A = a_n ∏_{w} (T - w)` over its roots. The derivative of `A` is the constant `a_1 ≠ 0`, so `A` is separable. -/
theorem IsPPolynomial.eq_C_mul_prod_roots [DecidableEq F] {A : F[X]} (hA : IsPPolynomial p A) (h1 : A.coeff 1 ≠ 0)
    (hs : Multiset.card A.roots = A.natDegree) :
    A.roots.toFinset.card = A.natDegree ∧
      A = C A.leadingCoeff * ∏ w ∈ A.roots.toFinset, (X - C w) := by
  have hsep : A.Separable := by
    rw [separable_def, derivative_eq_C_coeff_one hA]
    exact isCoprime_one_right.of_isCoprime_of_dvd_right (isUnit_C.2 h1.isUnit).dvd
  have hnd : A.roots.Nodup := nodup_roots hsep
  have hval : A.roots.toFinset.val = A.roots := hnd.dedup
  refine ⟨by rw [Multiset.toFinset_card_of_nodup hnd, hs], ?_⟩
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hs]
  rw [Finset.prod_eq_multiset_prod, hval]

end Roots

section Book

variable (p : ℕ) [hp : Fact p.Prime]

/-- **Theorem 5.4.2(b)** of Ore, as stated in the book. Let `K` be a field of characteristic `p`, `Ω` an algebraically closed field containing `K`, and `A ∈ K[T]` a separable `p`-polynomial of degree `p^n`. Then the set of roots of `A` in `Ω` is an `𝔽_p`-vector space `W` of dimension `n`, and `A = a_n ∏_{w ∈ W} (T - w)` in `Ω[T]`, where `a_n` is the leading coefficient of `A` (Volume 10 of the handbook). The `𝔽_p`-vector space structure of `Ω` is any `ZMod p`-module structure, all of which agree. -/
theorem IsPPolynomial.exists_submodule_eq_rootSet {K : Type*} [Field K] [CharP K p] (Ω : Type*)
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Module (ZMod p) Ω] [DecidableEq Ω] {A : K[X]}
    (hA : IsPPolynomial p A) (hsep : A.Separable) {n : ℕ} (hdeg : A.natDegree = p ^ n) :
    ∃ W : Submodule (ZMod p) Ω, (W : Set Ω) = A.rootSet Ω ∧ Module.finrank (ZMod p) W = n ∧
      A.map (algebraMap K Ω) =
        C (algebraMap K Ω A.leadingCoeff) * ∏ w ∈ (A.aroots Ω).toFinset, (X - C w) := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set B := A.map (algebraMap K Ω) with hB
  have hB0 : B ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K Ω).injective).2 hsep.ne_zero
  have hBp : IsPPolynomial p B := fun m hm =>
    hA m ((map_ne_zero_iff _ (algebraMap K Ω).injective).1 (by rwa [hB, coeff_map] at hm))
  have h1 : B.coeff 1 ≠ 0 := (hBp.separable_iff p).1 (hsep.map)
  obtain ⟨hcard, hprod⟩ := hBp.eq_C_mul_prod_roots p h1 IsAlgClosed.card_roots_eq_natDegree
  -- The roots of `B` form an additive subgroup of `Ω`.
  have hzero : (0 : Ω) ∈ B.roots := by
    rw [mem_roots hB0, IsRoot, ← coeff_zero_eq_eval_zero, hBp.coeff_zero p]
  let W₀ : AddSubgroup Ω :=
    { carrier := {x | x ∈ B.roots}
      add_mem' := fun hx hy => hBp.add_mem_roots p hB0 hx hy
      zero_mem' := hzero
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq, mem_roots hB0, IsRoot] at hx ⊢
        have h := eval_add_of_coeff_ne_zero hBp x (-x)
        rw [add_neg_cancel, hx, zero_add, ← coeff_zero_eq_eval_zero, hBp.coeff_zero p] at h
        exact h.symm }
  have hW₀ : (W₀ : Set Ω) = A.rootSet Ω := by
    ext x
    rw [rootSet_def, aroots_def, Finset.mem_coe, Multiset.mem_toFinset]
    exact Iff.rfl
  refine ⟨AddSubgroup.toZModSubmodule p W₀, hW₀, ?_, ?_⟩
  · have hfin : (W₀ : Set Ω).Finite := hW₀ ▸ rootSet_finite A Ω
    have : Finite (AddSubgroup.toZModSubmodule p W₀) := hfin.to_subtype
    have hnat : Nat.card (AddSubgroup.toZModSubmodule p W₀) = p ^ n := by
      rw [← hdeg, ← natDegree_map (algebraMap K Ω), ← hB, ← hcard, ← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Multiset.mem_toFinset.symm)
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at hnat
    exact Nat.pow_right_injective hp.out.two_le hnat
  · rw [aroots_def, ← leadingCoeff_map]
    exact hprod

end Book

end Singularity
