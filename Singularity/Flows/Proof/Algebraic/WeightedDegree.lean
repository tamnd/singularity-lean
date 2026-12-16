/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Trace.Basic

/-!
# Weighted degree bounds for integral equations over a polynomial ring

Give the variable `X` of a polynomial `Q = ∑ aᵢ Xⁱ` over `κ[σ]` the weight `N`. Then `Q` is
weighted bounded by `N` when `deg aᵢ + i N ≤ n N` for all `i ≤ n = deg Q`, where `deg` is the
total degree. An element of a `κ[σ]`-algebra is weighted integral of weight `N` when it is a root
of a monic `Q` that is weighted bounded by `N`.

The main fact is that a monic factor of a monic weighted bounded polynomial is weighted bounded.
For a domain `κ` the total degree is additive, so the top weights of two monic factors add up in
the product. With the minimal polynomial over the integrally closed ring `κ[σ]`, this bounds the
trace of a weighted integral element of weight `N` over the fraction field of `κ[σ]`: it is a
polynomial of total degree at most `N`.

## Main results

* `Singularity.AlgebraAux.IsWeightedDegreeBounded.of_mul_left`: monic factors of weighted bounded
  monic polynomials are weighted bounded.
* `Singularity.AlgebraAux.isWeightedIntegral_of_sum`: weighted integrality from an equation
  `aˢ + ∑ fᵢ aⁱ = 0` with `deg fᵢ ≤ (s - i) N`.
* `Singularity.AlgebraAux.exists_trace_totalDegree_le`: the trace of a weighted integral element
  of weight `N` is a polynomial of total degree at most `N`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.AlgebraAux

open Polynomial

section Bounded

variable {σ κ : Type*} [CommRing κ]

/-- A polynomial `Q` over `κ[σ]` is weighted bounded by `N` if its coefficient of `Xⁱ` has total
degree at most `(deg Q - i) N` for each `i ≤ deg Q`. -/
def IsWeightedDegreeBounded (N : ℕ) (Q : Polynomial (MvPolynomial σ κ)) : Prop :=
  ∀ i ≤ Q.natDegree, (Q.coeff i).totalDegree + i * N ≤ Q.natDegree * N

/-- A bound by `N` is a bound by every `N' ≥ N`. -/
theorem IsWeightedDegreeBounded.mono {N N' : ℕ} {Q : Polynomial (MvPolynomial σ κ)}
    (h : IsWeightedDegreeBounded N Q) (hN : N ≤ N') : IsWeightedDegreeBounded N' Q := by
  intro i hi
  have h1 := h i hi
  have e : ∀ M, Q.natDegree * M = i * M + (Q.natDegree - i) * M := fun M => by
    rw [← add_mul, Nat.add_sub_cancel' hi]
  have := Nat.mul_le_mul_left (Q.natDegree - i) hN
  rw [e] at h1 ⊢
  omega

/-- A monic `Q` has a nonzero coefficient of largest weight `deg aᵢ + i N`, whose index is the
largest among the coefficients of that weight. -/
theorem exists_max_weight [Nontrivial κ] (N : ℕ) {Q : Polynomial (MvPolynomial σ κ)}
    (hQ : Q.Monic) : ∃ i₀ ≤ Q.natDegree, Q.coeff i₀ ≠ 0 ∧ ∀ i ≤ Q.natDegree,
      (Q.coeff i).totalDegree + i * N ≤ (Q.coeff i₀).totalDegree + i₀ * N ∧
      (i₀ < i → (Q.coeff i).totalDegree + i * N < (Q.coeff i₀).totalDegree + i₀ * N) := by
  obtain ⟨i₀, hi₀, hmax⟩ := (Finset.range (Q.natDegree + 1)).exists_max_image
    (fun i => toLex ((Q.coeff i).totalDegree + i * N, i)) ⟨_, Finset.self_mem_range_succ _⟩
  rw [Finset.mem_range_succ_iff] at hi₀
  have key : ∀ i ≤ Q.natDegree,
      (Q.coeff i).totalDegree + i * N < (Q.coeff i₀).totalDegree + i₀ * N ∨
      ((Q.coeff i).totalDegree + i * N = (Q.coeff i₀).totalDegree + i₀ * N ∧ i ≤ i₀) :=
    fun i hi => Prod.Lex.toLex_le_toLex.1 (hmax i (Finset.mem_range_succ_iff.2 hi))
  refine ⟨i₀, hi₀, fun h0 => ?_, fun i hi => ⟨(key i hi).elim le_of_lt fun h => h.1.le,
    fun hlt => (key i hi).resolve_right fun h => by omega⟩⟩
  -- A zero coefficient has weight `i₀ N ≤ n N`, the weight of the leading coefficient.
  rcases key _ le_rfl with hn | ⟨-, hn⟩
  · rw [hQ.coeff_natDegree, h0, MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_zero] at hn
    have := Nat.mul_le_mul_right N hi₀
    omega
  · obtain rfl : i₀ = Q.natDegree := le_antisymm hi₀ hn
    exact one_ne_zero (hQ.coeff_natDegree.symm.trans h0)

/-- **Monic factors.** Over a domain `κ`, if `Q` and `Q'` are monic and `Q Q'` is weighted bounded
by `N`, then so is `Q`. -/
theorem IsWeightedDegreeBounded.of_mul_left [IsDomain κ] {N : ℕ}
    {Q Q' : Polynomial (MvPolynomial σ κ)} (hQ : Q.Monic) (hQ' : Q'.Monic)
    (h : IsWeightedDegreeBounded N (Q * Q')) : IsWeightedDegreeBounded N Q := by
  classical
  obtain ⟨i₀, hi₀, ha₀, hA⟩ := exists_max_weight N hQ
  obtain ⟨j₀, hj₀, hb₀, hB⟩ := exists_max_weight N hQ'
  -- The other terms of the coefficient of `X^(i₀ + j₀)` in `Q Q'` have smaller total degree.
  have hrest : ∀ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
      (Q.coeff x.1 * Q'.coeff x.2).totalDegree ≤
        (Q.coeff i₀).totalDegree + (Q'.coeff j₀).totalDegree - 1 := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    rw [Finset.mem_antidiagonal] at hx
    rcases le_or_gt x.1 Q.natDegree with h1 | h1
    swap
    · rw [coeff_eq_zero_of_natDegree_lt h1, zero_mul, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    rcases le_or_gt x.2 Q'.natDegree with h2 | h2
    swap
    · rw [coeff_eq_zero_of_natDegree_lt h2, mul_zero, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have e : x.1 * N + x.2 * N = i₀ * N + j₀ * N := by rw [← add_mul, ← add_mul, hx]
    have hx1 : x.1 ≠ i₀ := fun h' => hne (Prod.ext h' (show x.2 = j₀ by omega))
    rcases lt_or_gt_of_ne hx1 with h' | h'
    · have := (hA x.1 h1).1
      have := (hB x.2 h2).2 (by omega)
      omega
    · have := (hA x.1 h1).2 h'
      have := (hB x.2 h2).1
      omega
  -- So that coefficient has total degree `deg a_{i₀} + deg b_{j₀}`.
  have hcoeff : (Q.coeff i₀).totalDegree + (Q'.coeff j₀).totalDegree ≤
      ((Q * Q').coeff (i₀ + j₀)).totalDegree := by
    rcases Nat.eq_zero_or_pos ((Q.coeff i₀).totalDegree + (Q'.coeff j₀).totalDegree) with
      h0 | h0
    · omega
    rw [coeff_mul, ← Finset.add_sum_erase _ _
      (Finset.mem_antidiagonal.2 rfl : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀))]
    dsimp only
    have hlt := (MvPolynomial.totalDegree_finsetSum_le hrest).trans_lt (Nat.sub_lt h0 one_pos)
    rw [← MvPolynomial.totalDegree_mul_of_isDomain ha₀ hb₀] at hlt ⊢
    exact (MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt hlt).ge
  have hW := h (i₀ + j₀) (by rw [hQ.natDegree_mul hQ']; omega)
  rw [hQ.natDegree_mul hQ', add_mul, add_mul] at hW
  -- The leading coefficient `1` of `Q'` bounds the top weight of `Q'` below by `deg Q' N`.
  have hn' := (hB _ le_rfl).1
  rw [hQ'.coeff_natDegree, MvPolynomial.totalDegree_one, zero_add] at hn'
  intro i hi
  have := (hA i hi).1
  omega

end Bounded

section Integral

variable {σ κ L : Type*} [CommRing κ] [CommRing L] [Algebra (MvPolynomial σ κ) L]

variable (σ κ) in
/-- An element `a` of a `κ[σ]`-algebra is weighted integral of weight `N` if it is a root of a
monic polynomial over `κ[σ]` that is weighted bounded by `N`. -/
def IsWeightedIntegral (N : ℕ) (a : L) : Prop :=
  ∃ Q : Polynomial (MvPolynomial σ κ), Q.Monic ∧ IsWeightedDegreeBounded N Q ∧ aeval a Q = 0

/-- Weighted integrality of weight `N` implies weighted integrality of each weight `N' ≥ N`. -/
theorem IsWeightedIntegral.mono {N N' : ℕ} {a : L} (h : IsWeightedIntegral σ κ N a)
    (hN : N ≤ N') : IsWeightedIntegral σ κ N' a :=
  let ⟨Q, hQ, hQN, hQa⟩ := h
  ⟨Q, hQ, hQN.mono hN, hQa⟩

/-- Weighted integrality from an equation `aˢ + ∑_{i < s} fᵢ aⁱ = 0` with coefficients of total
degree `deg fᵢ ≤ (s - i) N`. -/
theorem isWeightedIntegral_of_sum [Nontrivial κ] {N s : ℕ} {a : L} (f : Fin s → MvPolynomial σ κ)
    (hf : ∀ i : Fin s, (f i).totalDegree ≤ (s - i) * N)
    (h : a ^ s + ∑ i, algebraMap _ L (f i) * a ^ (i : ℕ) = 0) : IsWeightedIntegral σ κ N a := by
  classical
  have hlt := degree_sum_fin_lt f
  have hQ := monic_X_pow_add hlt
  have hdeg : (X ^ s + ∑ i : Fin s, C (f i) * X ^ (i : ℕ)).natDegree = s := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨_, hQ, fun i hi => ?_, by simpa [map_add, map_sum, aeval_X_pow] using h⟩
  rcases hi.lt_or_eq with hi | hi
  · rw [hdeg] at hi ⊢
    rw [coeff_add, coeff_X_pow, ite_eq_right hi.ne, zero_add, finsetSum_coeff,
      Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => ?_) (by simp), coeff_C_mul_X_pow,
      ite_eq_left rfl]
    · have : _ ≤ (s - i) * N := hf ⟨i, hi⟩
      have e : s * N = i * N + (s - i) * N := by rw [← add_mul, Nat.add_sub_cancel' hi.le]
      omega
    · rw [coeff_C_mul_X_pow, ite_eq_right fun h' => hj (Fin.ext h'.symm)]
  · refine le_of_eq ?_
    rw [hi, hQ.coeff_natDegree, MvPolynomial.totalDegree_one, zero_add]

end Integral

section Trace

open IntermediateField

variable {σ κ K L : Type*} [Field κ] [Field K] [Field L] [Algebra (MvPolynomial σ κ) K]
  [IsFractionRing (MvPolynomial σ κ) K] [Algebra K L] [Algebra (MvPolynomial σ κ) L]
  [IsScalarTower (MvPolynomial σ κ) K L] [FiniteDimensional K L]

/-- **Trace bound.** If `y ∈ L` is weighted integral of weight `N` over `κ[σ]`, then its trace
over the fraction field `K` of `κ[σ]` is a polynomial of total degree at most `N`. -/
theorem exists_trace_totalDegree_le {N : ℕ} {y : L} (hy : IsWeightedIntegral σ κ N y) :
    ∃ g : MvPolynomial σ κ, algebraMap _ K g = Algebra.trace K L y ∧ g.totalDegree ≤ N := by
  obtain ⟨Q, hQ, hQN, hQy⟩ := hy
  have hint : IsIntegral (MvPolynomial σ κ) y := ⟨Q, hQ, by rwa [← aeval_def]⟩
  have : Module.IsTorsionFree (MvPolynomial σ κ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 <| by
      rw [IsScalarTower.algebraMap_eq _ K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective _ K)
  -- The minimal polynomial `f` over `κ[σ]` divides `Q` with a monic cofactor, so it is bounded.
  obtain ⟨Q', hQ'⟩ := minpoly.isIntegrallyClosed_dvd hint hQy
  have hf := minpoly.monic hint
  have hfN : IsWeightedDegreeBounded N (minpoly _ y) :=
    IsWeightedDegreeBounded.of_mul_left hf (hf.of_mul_monic_left (hQ' ▸ hQ)) (hQ' ▸ hQN)
  -- The trace is `-[L : K(y)]` times the image of the next coefficient of `f`.
  refine ⟨(Module.finrank K⟮y⟯ L : MvPolynomial σ κ) * -(minpoly _ y).nextCoeff, ?_, ?_⟩
  · rw [trace_eq_finrank_mul_minpoly_nextCoeff,
      minpoly.isIntegrallyClosed_eq_field_fractions' K hint,
      nextCoeff_map (IsFractionRing.injective _ K), map_mul, map_neg, map_natCast]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [← map_natCast MvPolynomial.C, MvPolynomial.totalDegree_C, zero_add,
    MvPolynomial.totalDegree_neg]
  rcases Nat.eq_zero_or_pos (minpoly (MvPolynomial σ κ) y).natDegree with h0 | h0
  · rw [nextCoeff, ite_eq_left h0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  rw [nextCoeff_of_natDegree_pos h0]
  have := hfN _ (Nat.sub_le _ 1)
  have e : ((minpoly (MvPolynomial σ κ) y).natDegree - 1) * N + N =
      (minpoly (MvPolynomial σ κ) y).natDegree * N := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  omega

end Trace

end Singularity.AlgebraAux
