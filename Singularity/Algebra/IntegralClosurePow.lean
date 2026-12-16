/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# The integral closure of the powers of an ideal

Handbook: Volume 10, Section 6.2 (Definition 6.2.1 and its properties (a), (b), (d), (e) and (g)).

Let `I` be an ideal of a commutative ring `A` and let `S = A[It] ⊆ A[t]` be the Rees algebra. An element `a` of `A` is integral over `I ^ n` if `a t^n` is integral over `S`. This is property (a) of Definition 6.2.1 for the ideal `I ^ n`, read with the grading of `S`, and it is how this file defines the integral closure `integralClosurePow I n` of `I ^ n`. With this definition the integral closures of all the powers of `I` are the graded pieces of one ring, the integral closure of `S` in `A[t]`, and their basic properties follow from the fact that the integral elements form a ring.

The elements of `integralClosurePow I n` are the roots of equations `a ^ N + c_{N-1} a ^ (N-1) + ... + c_0 = 0` with `c_j ∈ I ^ (n (N - j))` (`exists_eq_zero_of_mem_integralClosurePow`). Conversely, a root of such an equation whose coefficients `c_j` lie only in `integralClosurePow I (n (N - j))` lies in `integralClosurePow I n` (`mem_integralClosurePow_of_eq_zero`). The second statement contains the idempotence of the integral closure (property (b)).

## Main results

* `Singularity.Algebra.integralClosurePow`: the integral closure of `I ^ n`.
* `Singularity.Algebra.pow_le_integralClosurePow`: `I ^ n` lies in its integral closure.
* `Singularity.Algebra.integralClosurePow_mul_le`: the product of the closures of `I ^ m` and `I ^ n` lies in the closure of `I ^ (m + n)` (property (d)).
* `Singularity.Algebra.exists_eq_zero_of_mem_integralClosurePow` and `Singularity.Algebra.mem_integralClosurePow_of_eq_zero`: the equations of integral dependence.
* `Singularity.Algebra.integralClosurePow_le_of_le`: if `L` lies in the closure of `I ^ d`, then the closure of `L ^ k` lies in the closure of `I ^ (d k)`.
* `Singularity.Algebra.integralClosurePow_pow`: the closure of `(I ^ d) ^ k` is the closure of `I ^ (d k)`.
* `Singularity.Algebra.map_mem_integralClosurePow`: a ring map carries the closure of `I ^ n` into the closure of `(I B) ^ n` (property (e)).
* `Singularity.Algebra.map_integralClosurePow`: the closure commutes with localization (property (e)).
* `Singularity.Algebra.integralClosurePow_map_equiv`: the closure commutes with ring isomorphisms.
* `Singularity.Algebra.integralClosurePow_span_singleton`: in an integrally closed domain the closure of `(h) ^ n` is `(h ^ n)` for `h ≠ 0` (property (g)).
* `Singularity.Algebra.pow_eq_span_singleton_of_mem_integralClosurePow`: in a local domain, if `I ^ d ⊆ (h)` and `h` is integral over `I ^ d` with `h ≠ 0`, then `I ^ d = (h)` (property (g)).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity.Algebra

variable {A : Type*} [CommRing A]

/-- Let `z` be an element of an `R`-algebra `S`. If `z ^ N + d_{N-1} z ^ (N-1) + ... + d_0 = 0` with `d_j ∈ R`, then `z` is integral over `R`. -/
theorem isIntegral_of_pow_add_sum_eq_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {z : S} (N : ℕ) (d : ℕ → R)
    (h : z ^ N + ∑ j ∈ Finset.range N, algebraMap R S (d j) * z ^ j = 0) : IsIntegral R z := by
  refine ⟨X ^ N + ∑ j ∈ Finset.range N, C (d j) * X ^ j, monic_X_pow_add ?_, ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]
    intro hmj
    have := Finset.mem_range.mp hj
    exact absurd hmj (by omega)
  · simpa [eval₂_finsetSum] using h

/-- An element of the Rees algebra `A[It]` is integral over it. -/
theorem isIntegral_of_mem_reesAlgebra {I : Ideal A} {f : A[X]} (hf : f ∈ reesAlgebra I) :
    IsIntegral (reesAlgebra I) f :=
  isIntegral_algebraMap (R := reesAlgebra I) (x := (⟨f, hf⟩ : reesAlgebra I))

/-- The integral closure of `I ^ n`: the elements `a` of `A` such that `a t ^ n` is integral over the Rees algebra `A[It]` in `A[t]` (Volume 10, Definition 6.2.1 of the handbook, with property (a)). -/
def integralClosurePow (I : Ideal A) (n : ℕ) : Ideal A where
  carrier := {a | IsIntegral (reesAlgebra I) (monomial n a : A[X])}
  add_mem' {a b} ha hb := by
    change IsIntegral _ (monomial n (a + b))
    rw [map_add]
    exact ha.add hb
  zero_mem' := by
    change IsIntegral _ (monomial n (0 : A))
    rw [map_zero]
    exact isIntegral_zero
  smul_mem' c a ha := by
    change IsIntegral _ (monomial n (c * a))
    rw [← C_mul_monomial]
    refine IsIntegral.mul (isIntegral_of_mem_reesAlgebra ?_) ha
    rw [← monomial_zero_left]
    exact reesAlgebra.monomial_mem.mpr (by rw [pow_zero, Ideal.one_eq_top]; trivial)

variable {I : Ideal A} {m n : ℕ} {a b : A}

theorem mem_integralClosurePow :
    a ∈ integralClosurePow I n ↔ IsIntegral (reesAlgebra I) (monomial n a : A[X]) :=
  Iff.rfl

variable (I n) in
/-- The ideal `I ^ n` lies in its integral closure. -/
theorem pow_le_integralClosurePow : I ^ n ≤ integralClosurePow I n :=
  fun _ ha => isIntegral_of_mem_reesAlgebra (reesAlgebra.monomial_mem.mpr ha)

variable (I) in
/-- The ideal `I` lies in its integral closure. -/
theorem le_integralClosurePow_one : I ≤ integralClosurePow I 1 := by
  simpa using pow_le_integralClosurePow I 1

variable (I) in
/-- The integral closure of `I ^ 0 = A` is `A`. -/
theorem integralClosurePow_zero : integralClosurePow I 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ =>
    pow_le_integralClosurePow I 0 (by rw [pow_zero, Ideal.one_eq_top]; trivial)

/-- If `a` is integral over `I ^ m` and `b` over `I ^ n`, then `a b` is integral over `I ^ (m + n)` (Volume 10, Definition 6.2.1, property (d) of the handbook). -/
theorem mul_mem_integralClosurePow (ha : a ∈ integralClosurePow I m)
    (hb : b ∈ integralClosurePow I n) : a * b ∈ integralClosurePow I (m + n) := by
  rw [mem_integralClosurePow, ← monomial_mul_monomial]
  exact ha.mul hb

variable (I m n) in
/-- The product of the integral closures of `I ^ m` and `I ^ n` lies in the integral closure of `I ^ (m + n)` (Volume 10, Definition 6.2.1, property (d) of the handbook). -/
theorem integralClosurePow_mul_le :
    integralClosurePow I m * integralClosurePow I n ≤ integralClosurePow I (m + n) :=
  Ideal.mul_le.mpr fun _ ha _ hb => mul_mem_integralClosurePow ha hb

/-- If `L` lies in the integral closure of `I ^ d`, then `L ^ k` lies in the integral closure of `I ^ (d k)`. -/
theorem pow_le_integralClosurePow_mul {L : Ideal A} {d : ℕ} (hL : L ≤ integralClosurePow I d)
    (k : ℕ) : L ^ k ≤ integralClosurePow I (d * k) := by
  induction k with
  | zero => simp [integralClosurePow_zero]
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Ideal.mul_mono ih hL).trans (integralClosurePow_mul_le I _ _)

/-- The equation of integral dependence (Volume 10, Definition 6.2.1 of the handbook). If `a` is integral over `I ^ n`, then `a ^ N + c_{N-1} a ^ (N-1) + ... + c_0 = 0` for some `N` and some `c_j ∈ I ^ (n (N - j))`. -/
theorem exists_eq_zero_of_mem_integralClosurePow (ha : a ∈ integralClosurePow I n) :
    ∃ (N : ℕ) (c : ℕ → A), (∀ j, c j ∈ I ^ (n * (N - j))) ∧
      a ^ N + ∑ j ∈ Finset.range N, c j * a ^ j = 0 := by
  obtain ⟨q, hq, hqa⟩ := ha
  set N := q.natDegree
  refine ⟨N, fun j => ((q.coeff j : reesAlgebra I) : A[X]).coeff (n * (N - j)),
    fun j => (mem_reesAlgebra_iff I _).mp (q.coeff j).2 _, ?_⟩
  have hcoeff := congrArg (fun f : A[X] => f.coeff (n * N)) hqa
  simp only [eval₂_eq_sum_range, finsetSum_coeff, coeff_zero] at hcoeff
  rw [Finset.sum_range_succ, add_comm] at hcoeff
  have hterm : ∀ j ∈ Finset.range (N + 1),
      (algebraMap (reesAlgebra I) A[X] (q.coeff j) * (monomial n a) ^ j).coeff (n * N) =
        ((q.coeff j : reesAlgebra I) : A[X]).coeff (n * (N - j)) * a ^ j := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [monomial_pow, show n * N = n * (N - j) + n * j by
      rw [← Nat.mul_add, Nat.sub_add_cancel hjN], coeff_mul_monomial]
    rfl
  have hN1 : q.coeff N = 1 := hq.coeff_natDegree
  rw [Finset.sum_congr rfl fun j hj => hterm j (Finset.mem_range_succ_iff.mpr
    (Finset.mem_range.mp hj).le), hterm N (Finset.self_mem_range_succ N), hN1,
    Nat.sub_self, Nat.mul_zero] at hcoeff
  simpa using hcoeff

/-- A root of an equation `a ^ N + c_{N-1} a ^ (N-1) + ... + c_0 = 0` with each `c_j` integral over `I ^ (n (N - j))` is integral over `I ^ n` (Volume 10, Definition 6.2.1, property (b) of the handbook). -/
theorem mem_integralClosurePow_of_eq_zero (N : ℕ) (c : ℕ → A)
    (hc : ∀ j < N, c j ∈ integralClosurePow I (n * (N - j)))
    (h : a ^ N + ∑ j ∈ Finset.range N, c j * a ^ j = 0) : a ∈ integralClosurePow I n := by
  classical
  let C' := integralClosure (reesAlgebra I) A[X]
  let d : ℕ → C' := fun j =>
    if hj : j < N then ⟨monomial (n * (N - j)) (c j), hc j hj⟩ else 0
  have hint : IsIntegral C' (monomial n a : A[X]) := by
    refine isIntegral_of_pow_add_sum_eq_zero N d ?_
    have hterm : ∀ j ∈ Finset.range N, algebraMap C' A[X] (d j) * (monomial n a) ^ j =
        monomial (n * N) (c j * a ^ j) := by
      intro j hj
      have hjN := Finset.mem_range.mp hj
      simp only [d, hjN, ↓reduceDIte]
      change monomial (n * (N - j)) (c j) * (monomial n a) ^ j = _
      rw [monomial_pow, monomial_mul_monomial, ← Nat.mul_add, Nat.sub_add_cancel hjN.le]
    rw [Finset.sum_congr rfl hterm, monomial_pow, ← map_sum, ← map_add, h, map_zero]
  exact isIntegral_trans (A := C') _ hint

/-- If each element of `L` is integral over `I ^ d`, then each element integral over `L ^ k` is integral over `I ^ (d k)`. -/
theorem integralClosurePow_le_of_le {L : Ideal A} {d : ℕ} (hL : L ≤ integralClosurePow I d)
    (k : ℕ) : integralClosurePow L k ≤ integralClosurePow I (d * k) := by
  intro a ha
  obtain ⟨N, c, hc, h⟩ := exists_eq_zero_of_mem_integralClosurePow ha
  refine mem_integralClosurePow_of_eq_zero N c (fun j _ => ?_) h
  rw [Nat.mul_assoc]
  exact pow_le_integralClosurePow_mul hL _ (hc j)

variable (I) in
/-- The integral closure of `(I ^ d) ^ k` is the integral closure of `I ^ (d k)`. -/
theorem integralClosurePow_pow (d k : ℕ) :
    integralClosurePow (I ^ d) k = integralClosurePow I (d * k) := by
  refine le_antisymm (integralClosurePow_le_of_le (pow_le_integralClosurePow I d) k) ?_
  intro a ha
  obtain ⟨N, c, hc, h⟩ := exists_eq_zero_of_mem_integralClosurePow ha
  refine mem_integralClosurePow_of_eq_zero N c (fun j _ => ?_) h
  apply pow_le_integralClosurePow
  rw [← pow_mul, ← Nat.mul_assoc]
  exact hc j

/-- If `I ≤ J`, then the integral closure of `I ^ n` lies in that of `J ^ n`. -/
theorem integralClosurePow_mono {J : Ideal A} (hIJ : I ≤ J) (n : ℕ) :
    integralClosurePow I n ≤ integralClosurePow J n := by
  simpa using integralClosurePow_le_of_le
    (hIJ.trans (le_integralClosurePow_one J)) n

/-- A ring map `φ : A → B` carries an element integral over `I ^ n` to an element integral over `(I B) ^ n` (Volume 10, Definition 6.2.1, property (e) of the handbook). -/
theorem map_mem_integralClosurePow {B : Type*} [CommRing B] (φ : A →+* B)
    (ha : a ∈ integralClosurePow I n) : φ a ∈ integralClosurePow (I.map φ) n := by
  obtain ⟨N, c, hc, h⟩ := exists_eq_zero_of_mem_integralClosurePow ha
  refine mem_integralClosurePow_of_eq_zero N (fun j => φ (c j)) (fun j _ => ?_) ?_
  · apply pow_le_integralClosurePow
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem φ (hc j)
  · simpa [map_add, map_sum, map_mul, map_pow] using congrArg φ h

/-- The integral closure commutes with localization: if `B` is a localization of `A`, then the integral closure of `(I B) ^ n` is the extension of the integral closure of `I ^ n` (Volume 10, Definition 6.2.1, property (e) of the handbook). -/
theorem map_integralClosurePow (M : Submonoid A) (B : Type*) [CommRing B] [Algebra A B]
    [IsLocalization M B] (I : Ideal A) (n : ℕ) :
    (integralClosurePow I n).map (algebraMap A B) =
      integralClosurePow (I.map (algebraMap A B)) n := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun a ha =>
    map_mem_integralClosurePow (algebraMap A B) ha) ?_
  intro x hx
  obtain ⟨N, c, hc, h⟩ := exists_eq_zero_of_mem_integralClosurePow hx
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : (1 : B) = 0 := by simpa using h
    rw [show x = 0 by rw [← mul_one x, h1, mul_zero]]
    exact zero_mem _
  -- write each coefficient as a fraction with numerator in `I ^ (n (N - j))`
  have hc' : ∀ j, ∃ (b : A) (u : M), b ∈ I ^ (n * (N - j)) ∧
      c j * algebraMap A B u = algebraMap A B b := by
    intro j
    have := hc j
    rw [← Ideal.map_pow] at this
    obtain ⟨⟨⟨b, hb⟩, u⟩, hbu⟩ := (IsLocalization.mem_map_algebraMap_iff M B).mp this
    exact ⟨b, u, hb, hbu⟩
  choose b u hb hbu using hc'
  obtain ⟨⟨a, w⟩, haw⟩ := IsLocalization.surj M x
  let r : A := (∏ j ∈ Finset.range N, (u j : A)) * w
  have hr : r ∈ M := M.mul_mem (M.prod_mem fun j _ => (u j).2) w.2
  have hxr : x * algebraMap A B r =
      algebraMap A B (a * ∏ j ∈ Finset.range N, (u j : A)) := by
    simp only [r, map_mul]
    rw [← haw]
    ring
  -- the coefficients of the scaled equation lie in the image of `A`
  have hcr : ∀ j < N, ∃ e ∈ I ^ (n * (N - j)),
      algebraMap A B e = c j * algebraMap A B r ^ (N - j) := by
    intro j hj
    obtain ⟨v, hv⟩ : (u j : A) ∣ ∏ i ∈ Finset.range N, (u i : A) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
    refine ⟨b j * v * w * r ^ (N - j - 1), Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hb j))), ?_⟩
    have hR : algebraMap A B r =
        algebraMap A B (u j) * algebraMap A B v * algebraMap A B w := by
      simp only [r, hv, map_mul]
    rw [show algebraMap A B r ^ (N - j) = algebraMap A B r ^ (N - j - 1) * algebraMap A B r by
      rw [← pow_succ]; congr 1; omega]
    rw [map_mul, map_mul, map_mul, map_pow, ← hbu j, hR]
    ring
  choose! e he hee using hcr
  set y := a * ∏ j ∈ Finset.range N, (u j : A)
  have hy : algebraMap A B (y ^ N + ∑ j ∈ Finset.range N, e j * y ^ j) = 0 := by
    have hsum : ∑ j ∈ Finset.range N, algebraMap A B (e j * y ^ j) =
        algebraMap A B r ^ N * ∑ j ∈ Finset.range N, c j * x ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN := Finset.mem_range.mp hj
      rw [map_mul, hee j hjN, map_pow, ← hxr, mul_pow]
      rw [show algebraMap A B r ^ N = algebraMap A B r ^ (N - j) * algebraMap A B r ^ j by
        rw [← pow_add, Nat.sub_add_cancel hjN.le]]
      ring
    rw [map_add, map_sum, hsum, map_pow, ← hxr, mul_pow, mul_comm (x ^ N), ← mul_add, h,
      mul_zero]
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff M B _).mp hy
  have hsy : (s : A) * y ∈ integralClosurePow I n := by
    refine mem_integralClosurePow_of_eq_zero N (fun j => e j * (s : A) ^ (N - j))
      (fun j hj => pow_le_integralClosurePow I _ (Ideal.mul_mem_right _ _ (he j hj))) ?_
    have hsum : ∑ j ∈ Finset.range N, e j * (s : A) ^ (N - j) * ((s : A) * y) ^ j =
        (s : A) ^ N * ∑ j ∈ Finset.range N, e j * y ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN := Finset.mem_range.mp hj
      rw [mul_pow, show (s : A) ^ N = (s : A) ^ (N - j) * (s : A) ^ j by
        rw [← pow_add, Nat.sub_add_cancel hjN.le]]
      ring
    have hsN : (s : A) ^ N = (s : A) ^ (N - 1) * (s : A) := by
      rw [← pow_succ, Nat.sub_add_cancel hN]
    rw [hsum, mul_pow, ← mul_add, hsN, mul_assoc, hs, mul_zero]
  refine (IsLocalization.mem_map_algebraMap_iff M B).mpr
    ⟨(⟨(s : A) * y, hsy⟩, s * ⟨r, hr⟩), ?_⟩
  simp only [Submonoid.coe_mul, map_mul]
  rw [← hxr]
  ring

/-- The integral closure commutes with ring isomorphisms: for `e : A ≃ B`, the integral closure of `(I B) ^ n` is the image of the integral closure of `I ^ n`. -/
theorem integralClosurePow_map_equiv {B : Type*} [CommRing B] (e : A ≃+* B) (I : Ideal A)
    (n : ℕ) : integralClosurePow (I.map (e : A →+* B)) n =
      (integralClosurePow I n).map (e : A →+* B) := by
  refine le_antisymm (fun y hy => ?_)
    (Ideal.map_le_iff_le_comap.2 fun a ha => map_mem_integralClosurePow _ ha)
  have h := map_mem_integralClosurePow (e.symm : B →+* A) hy
  rw [Ideal.map_of_equiv] at h
  rw [← e.apply_symm_apply y]
  exact Ideal.mem_map_of_mem _ h

/-- In an integrally closed domain the integral closure of `(h) ^ n` is `(h ^ n)` for `h ≠ 0` (Volume 10, Definition 6.2.1, property (g) of the handbook). -/
theorem integralClosurePow_span_singleton [IsDomain A] [IsIntegrallyClosed A] {h : A}
    (hh : h ≠ 0) (n : ℕ) : integralClosurePow (Ideal.span {h}) n = Ideal.span {h ^ n} := by
  refine le_antisymm ?_ (by
    rw [← Ideal.span_singleton_pow]
    exact pow_le_integralClosurePow _ n)
  intro x hx
  obtain ⟨N, c, hc, heq⟩ := exists_eq_zero_of_mem_integralClosurePow hx
  have hc' : ∀ j, ∃ d : A, c j = d * h ^ (n * (N - j)) := by
    intro j
    have := hc j
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at this
    obtain ⟨d, hd⟩ := this
    exact ⟨d, hd.symm⟩
  choose d hd using hc'
  let K := FractionRing A
  have hh' : algebraMap A K h ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hh
  set z : K := algebraMap A K x / algebraMap A K h ^ n
  have hxz : algebraMap A K x = z * algebraMap A K h ^ n := by
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hh')]
  have hz : IsIntegral A z := by
    refine isIntegral_of_pow_add_sum_eq_zero N d ?_
    have hpow : algebraMap A K h ^ (n * N) ≠ 0 := pow_ne_zero _ hh'
    refine (mul_eq_zero.mp ?_).resolve_left hpow
    have hsum : ∑ j ∈ Finset.range N, algebraMap A K (c j * x ^ j) =
        algebraMap A K h ^ (n * N) * ∑ j ∈ Finset.range N, algebraMap A K (d j) * z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN := Finset.mem_range.mp hj
      rw [map_mul, hd j, map_mul, map_pow, map_pow, hxz, mul_pow,
        show algebraMap A K h ^ (n * N) = algebraMap A K h ^ (n * (N - j)) *
          (algebraMap A K h ^ n) ^ j by
          rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hjN.le]]
      ring
    have := congrArg (algebraMap A K) heq
    rw [map_add, map_sum, map_zero, hsum, map_pow, hxz, mul_pow, ← pow_mul,
      mul_comm (z ^ N), ← mul_add] at this
    exact this
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
  refine Ideal.mem_span_singleton'.mpr ⟨y, IsFractionRing.injective A K ?_⟩
  rw [map_mul, hy, map_pow, hxz]

/-- Property (g) of Volume 10, Definition 6.2.1 of the handbook, second part. Let `A` be a local domain, `I` an ideal and `h ≠ 0` an element with `I ^ d ⊆ (h)`. If `h` is integral over `I ^ d`, then `I ^ d = (h)`. -/
theorem pow_eq_span_singleton_of_mem_integralClosurePow [IsDomain A] [IsLocalRing A]
    {d : ℕ} {h : A} (hh : h ≠ 0) (hle : I ^ d ≤ Ideal.span {h})
    (hmem : h ∈ integralClosurePow I d) : I ^ d = Ideal.span {h} := by
  refine le_antisymm hle ?_
  rw [Ideal.span_singleton_le_iff_mem]
  -- `𝔟` is the ideal with `I ^ d = h 𝔟`
  let 𝔟 : Ideal A := Submodule.comap (LinearMap.mulLeft A h) (I ^ d)
  have hb : I ^ d ≤ Ideal.span {h} * 𝔟 := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hle hx)
    have hr : r ∈ 𝔟 := by
      change h * r ∈ I ^ d
      rwa [mul_comm]
    rw [mul_comm r h]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self h) hr
  suffices h𝔟 : 𝔟 = ⊤ by
    have h1 : (1 : A) ∈ 𝔟 := h𝔟 ▸ Submodule.mem_top
    have h1' : h * 1 ∈ I ^ d := h1
    simpa using h1'
  by_contra hne
  have h𝔪 : 𝔟 ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hne
  obtain ⟨N, c, hc, heq⟩ := exists_eq_zero_of_mem_integralClosurePow hmem
  have hc' : ∀ j < N, ∃ e ∈ IsLocalRing.maximalIdeal A, c j = h ^ (N - j) * e := by
    intro j hj
    have h1 : c j ∈ Ideal.span {h ^ (N - j)} * 𝔟 ^ (N - j) := by
      have := hc j
      rw [pow_mul] at this
      have := Ideal.pow_right_mono hb (N - j) this
      rwa [mul_pow, Ideal.span_singleton_pow] at this
    obtain ⟨e, he, hce⟩ := Ideal.mem_span_singleton_mul.mp h1
    exact ⟨e, h𝔪 (Ideal.pow_le_self (by omega) he), hce.symm⟩
  choose! e he hce using hc'
  have hsum : h ^ N * (1 + ∑ j ∈ Finset.range N, e j) = 0 := by
    rw [← heq, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN := Finset.mem_range.mp hj
    rw [hce j hjN, show h ^ N = h ^ (N - j) * h ^ j by
      rw [← pow_add, Nat.sub_add_cancel hjN.le]]
    ring
  have h1 : 1 + ∑ j ∈ Finset.range N, e j = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ hh)
  have hmem' : ∑ j ∈ Finset.range N, e j ∈ IsLocalRing.maximalIdeal A :=
    Ideal.sum_mem _ fun j hj => he j (Finset.mem_range.mp hj)
  rw [eq_neg_of_add_eq_zero_right h1, neg_mem_iff] at hmem'
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr hmem')

end Singularity.Algebra
