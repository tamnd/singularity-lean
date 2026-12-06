/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7PairCriterion
import Singularity.Valuation.ArtinSchreier
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# A step that leaves the rational fields (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the algebraic core of Section 11.46 of Volume 9 of the handbook, "A step that leaves the rational fields".

## Main results

* `hermitian_identity` and `eq_hermitianW_pow_sub`: Lemma 11.46.4, part 2. If `U ^ p = a` and `W = U V ^ p - u₁`, then `W ^ p + W = U ^ p V + U V ^ p` and `u₁ = W ^ p - U ^ p V`.
* `hermitianA_notMem_pSubring`: Lemma 11.46.4, part 1. The element `a = (u₁ ^ p + u₁) / (u₂ ^ (p ^ 2) - u₂)` is not in `k E ^ p`, so it is not a `p`-th power. `derivation_hermitianA` is the formula for `da`, and `finrank_adjoin_hermitian` gives `[E' : E] = p`.
* `adjoin_insert_range_eq`: Lemma 11.46.4, part 3, the field equality `E' = E(U) = k(U, V, W, u_3, ..., u_n)`.
* `irreducible_hermitianG` and `irreducible_hermitianF`: Proposition 11.46.3, part 1, the polynomials `F` and `G` are irreducible. The proof is different from the proof in the handbook. It uses the Gauss lemma and the specialization `u ↦ T`, `v ↦ T ^ 2`.
* `pderiv_hermitianF_zero` to `pderiv_hermitianF_three` and `eval_pderiv_hermitianF_eq_zero_iff`: the partial derivatives of `F` in the proof of Proposition 11.46.3, part 1, and the fact that they vanish together only at `0`. `isHomogeneous_hermitianF` gives the degree `p + 1`, and `aeval_hermitianF_eq_hermitianG` gives `G = F(u, v, w, 1)`.
* `pderiv_hermitianG_zero` to `pderiv_hermitianG_two` and `derivation_hermitian`: Proposition 11.46.3, part 2, the relation `dw = v ^ p du + u ^ p dv`.
* `exists_pair_iff_exists_base_change` and `exists_omega_iff_exists_base_change`: Proposition 11.46.7 at the field level, over a perfect field `k`.
* `adjoin_range_update_inv` and `adjoin_range_update_sub`: the field equality `k(x, t) = k(z)` in Lemma 11.46.1 and Corollary 11.46.2.
* `adjoin_insert_range_eq_update`, `adjoin_simple_inv` and `pow_hermitianRoot`: Exercises 3, 5 and 6.

## What is not proved here

* The kernel of `k[u, v, w] → E'` is `(G)` (Lemma 11.46.4, part 3). This needs the dimension theory of polynomial rings.
* The smoothness of the projective surface as a scheme, the module of differentials of `X`, the `2`-form `du ∧ dv`, and the non-rationality (Proposition 11.46.3, parts 2 to 4, and Theorem 11.46.5, part 2). Mathlib has no birational invariance of `H ^ 0(Ω ^ 2)`.
* The isomorphism `E ⊗_L L' → E'` of Proposition 11.46.7, and the parts of Lemma 11.46.1 and Corollary 11.46.2 that use good rings and valuations.
-/

open Polynomial

namespace Singularity

namespace T7RationalFields

open Singularity.Algebra T7PairCriterion

/-! ### The Hermitian identity -/

section Identity

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

/-- **Lemma 11.46.4, part 2** (Volume 9 of the handbook). Let `U ^ p = a` and `a (V ^ (p ^ 2) - V) = u₁ ^ p + u₁` in characteristic `p`, and put `W = U V ^ p - u₁`. Then `u₁ = W ^ p - U ^ p V`. -/
theorem eq_hermitianW_pow_sub {a U V u₁ : R} (hU : U ^ p = a)
    (ha : a * (V ^ (p ^ 2) - V) = u₁ ^ p + u₁) :
    u₁ = (U * V ^ p - u₁) ^ p - U ^ p * V := by
  have hW : (U * V ^ p - u₁) ^ p = a * V ^ (p ^ 2) - u₁ ^ p := by
    rw [sub_pow_char, mul_pow, ← pow_mul, ← sq, hU]
  rw [hW, hU]
  linear_combination -ha

/-- **Lemma 11.46.4, part 2, the Hermitian identity** (Volume 9 of the handbook). Let `U ^ p = a` and `a (V ^ (p ^ 2) - V) = u₁ ^ p + u₁` in characteristic `p`, and put `W = U V ^ p - u₁`. Then `W ^ p + W = U ^ p V + U V ^ p`. -/
theorem hermitian_identity {a U V u₁ : R} (hU : U ^ p = a)
    (ha : a * (V ^ (p ^ 2) - V) = u₁ ^ p + u₁) :
    (U * V ^ p - u₁) ^ p + (U * V ^ p - u₁) = U ^ p * V + U * V ^ p := by
  have h := eq_hermitianW_pow_sub hU ha
  linear_combination -h

end Identity

/-! ### The element `a` is not a `p`-th power -/

section NotPow

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The element `a = (u₁ ^ p + u₁) / (u₂ ^ (p ^ 2) - u₂)` of Lemma 11.46.4 (Volume 9 of the handbook). -/
noncomputable def hermitianA (p : ℕ) (u₁ u₂ : K) : K :=
  (u₁ ^ p + u₁) / (u₂ ^ (p ^ 2) - u₂)

omit hp [CharP K p] in
/-- The defining relation `a (u₂ ^ (p ^ 2) - u₂) = u₁ ^ p + u₁`. -/
theorem hermitianA_mul {u₁ u₂ : K} (hD : u₂ ^ (p ^ 2) - u₂ ≠ 0) :
    hermitianA p u₁ u₂ * (u₂ ^ (p ^ 2) - u₂) = u₁ ^ p + u₁ :=
  div_mul_cancel₀ _ hD

omit hp in
/-- A derivation kills `p`-th powers in characteristic `p`. -/
theorem derivation_pow_char (D : Derivation k K K) (x : K) : D (x ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit hp in
/-- **The derivative of `a`** (proof of Lemma 11.46.4, part 1, Volume 9 of the handbook). Let `∂` be a derivation of `K` over `k` with `∂ u₁ = 1` and `∂ u₂ = 0`, for example `d / du₁`. Then `∂ a = 1 / (u₂ ^ (p ^ 2) - u₂)`. -/
theorem derivation_hermitianA (D : Derivation k K K) {u₁ u₂ : K} (h1 : D u₁ = 1) (h2 : D u₂ = 0)
    (hD : u₂ ^ (p ^ 2) - u₂ ≠ 0) :
    D (hermitianA p u₁ u₂) = 1 / (u₂ ^ (p ^ 2) - u₂) := by
  have h := congrArg D (hermitianA_mul (p := p) (u₁ := u₁) hD)
  have hp2 : D (u₂ ^ (p ^ 2)) = 0 := by
    rw [pow_two, pow_mul]
    exact derivation_pow_char D _
  rw [Derivation.leibniz, map_sub, hp2, h2, sub_zero, smul_zero, zero_add, map_add,
    derivation_pow_char, h1, zero_add, smul_eq_mul] at h
  rw [eq_div_iff hD, mul_comm, h]

omit hp in
/-- **Lemma 11.46.4, part 1, with a derivation** (Volume 9 of the handbook). If a derivation `∂` of `K` over `k` has `∂ u₁ = 1` and `∂ u₂ = 0`, then `a ∉ k K ^ p`. A derivation kills `k K ^ p`, and `∂ a ≠ 0`. -/
theorem hermitianA_notMem_pSubring_of_derivation (D : Derivation k K K) {u₁ u₂ : K} (h1 : D u₁ = 1)
    (h2 : D u₂ = 0) (hD : u₂ ^ (p ^ 2) - u₂ ≠ 0) :
    hermitianA p u₁ u₂ ∉ pSubring (K := K) k p := by
  intro h
  have h0 := derivation_map_pSubring D h
  rw [derivation_hermitianA D h1 h2 hD, one_div] at h0
  exact inv_ne_zero hD h0

/-- **Lemma 11.46.4, part 1, with a `p`-basis** (Volume 9 of the handbook). If `u₁ ≠ u₂` lie in a finite `p`-basis of `K` over `k` and `u₂ ^ (p ^ 2) ≠ u₂`, then `a ∉ k K ^ p`. The derivation `d / du₁` of the `p`-basis has `∂ u₁ = 1` and `∂ u₂ = 0`. -/
theorem hermitianA_notMem_pSubring_of_isPBasis {B : Finset K} (hB : IsPBasis k p B) {u₁ u₂ : K}
    (h1 : u₁ ∈ B) (h2 : u₂ ∈ B) (hne : u₁ ≠ u₂) (hD : u₂ ^ (p ^ 2) - u₂ ≠ 0) :
    hermitianA p u₁ u₂ ∉ pSubring (K := K) k p := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let f : B → K := fun b => if (b : K) = u₁ then 1 else 0
  refine hermitianA_notMem_pSubring_of_derivation (pBasisDerivation hB f) ?_ ?_ hD
  · have := pBasisDerivation_apply hB f ⟨u₁, h1⟩
    simpa [f] using this
  · have := pBasisDerivation_apply hB f ⟨u₂, h2⟩
    simpa [f, hne.symm] using this

omit [CharP K p] in
/-- A transcendental element `u` has `u ^ (p ^ 2) ≠ u`. -/
theorem pow_sq_sub_ne_zero_of_transcendental {u : K} (hu : Transcendental k u) :
    u ^ (p ^ 2) - u ≠ 0 := by
  intro h
  apply hu
  refine ⟨X ^ (p ^ 2) - X, FiniteField.X_pow_card_sub_X_ne_zero k ?_, ?_⟩
  · calc 1 < p := hp.out.one_lt
      _ ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
  · simpa using h

/-- **Lemma 11.46.4, part 1** (Volume 9 of the handbook). Let `u : σ → K` be algebraically independent over `k`, let `K` be separable algebraic over `k(u)`, for example `K = k(u)`, and let `i₁ ≠ i₂`. Then `a = (u_{i₁} ^ p + u_{i₁}) / (u_{i₂} ^ (p ^ 2) - u_{i₂})` does not lie in `k K ^ p`. In particular `a` is not a `p`-th power in `K`. -/
theorem hermitianA_notMem_pSubring {σ : Type*} [Fintype σ] {u : σ → K}
    (hu : AlgebraicIndependent k u) [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range u)) K]
    {i₁ i₂ : σ} (hne : i₁ ≠ i₂) :
    hermitianA p (u i₁) (u i₂) ∉ pSubring (K := K) k p := by
  classical
  refine hermitianA_notMem_pSubring_of_isPBasis (isPBasis_of_algebraicIndependent (p := p) hu)
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (hu.injective.ne hne) (pow_sq_sub_ne_zero_of_transcendental (hu.transcendental i₂))

omit hp [CharP K p] in
/-- An element outside `k K ^ p` is not a `p`-th power. -/
theorem forall_pow_ne_of_notMem_pSubring {a : K} (ha : a ∉ pSubring (K := K) k p) (b : K) :
    b ^ p ≠ a := fun h => ha (h ▸ pow_mem_pSubring b)

omit [CharP K p] in
/-- **Lemma 11.46.4, part 1, the degree** (Volume 9 of the handbook). If `a ∉ k K ^ p` and `U ^ p = a` in an extension `K'` of `K`, then `[K(U) : K] = p`. -/
theorem finrank_adjoin_hermitian {K' : Type*} [Field K'] [Algebra K K'] {a : K}
    (ha : a ∉ pSubring (K := K) k p) {U : K'} (hU : U ^ p = algebraMap K K' a) :
    Module.finrank K (IntermediateField.adjoin K {U}) = p :=
  T7UnobstructedStep.finrank_adjoin_simple_eq hp.out (forall_pow_ne_of_notMem_pSubring ha) hU

end NotPow

/-! ### The field `E'` -/

section Generators

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}

/-- **Lemma 11.46.4, part 3, the generators** (Volume 9 of the handbook). Let `u : σ → K`, let `i₁ ≠ i₂`, let `U ∈ K`, and put `V = u_{i₂}` and `W = U V ^ p - u_{i₁}`. Then `k(u, U) = k(U, W, u_i : i ≠ i₁)`, which is `k(U, V, W, u_3, ..., u_n)` for `u = (u_1, ..., u_n)`, `i₁ = 1` and `i₂ = 2`. -/
theorem adjoin_insert_range_eq {σ : Type*} (u : σ → K) {i₁ i₂ : σ} (hne : i₁ ≠ i₂) (U : K) :
    IntermediateField.adjoin k (insert U (Set.range u)) =
      IntermediateField.adjoin k (insert U (insert (U * u i₂ ^ p - u i₁) (u '' {i₁}ᶜ))) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hU : U ∈ IntermediateField.adjoin k (insert U (insert (U * u i₂ ^ p - u i₁)
        (u '' {i₁}ᶜ))) := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hU
    by_cases hi : i = i₁
    · subst hi
      have hW : U * u i₂ ^ p - u i ∈ IntermediateField.adjoin k (insert U (insert
          (U * u i₂ ^ p - u i) (u '' {i}ᶜ))) :=
        IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hV : u i₂ ∈ IntermediateField.adjoin k (insert U (insert (U * u i₂ ^ p - u i)
          (u '' {i}ᶜ))) :=
        IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          ⟨i₂, Ne.symm hne, rfl⟩))
      have := sub_mem (mul_mem hU (pow_mem hV p)) hW
      rwa [sub_sub_cancel] at this
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        ⟨i, hi, rfl⟩))
  · rw [IntermediateField.adjoin_le_iff]
    have hU : U ∈ IntermediateField.adjoin k (insert U (Set.range u)) :=
      IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hu : ∀ i, u i ∈ IntermediateField.adjoin k (insert U (Set.range u)) := fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rintro _ (rfl | rfl | ⟨i, -, rfl⟩)
    · exact hU
    · exact sub_mem (mul_mem hU (pow_mem (hu i₂) p)) (hu i₁)
    · exact hu i

end Generators

/-! ### Polynomials `X ^ p + b X - c` -/

section Additive

variable {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

omit [Field F] [CharP F p] in
theorem degree_C_mul_X_sub_C_lt {A : Type*} [CommRing A] (b c : A) :
    (C b * X - C c : A[X]).degree < p := by
  have h : (C b * X - C c : A[X]) = C b * X + C (-c) := by rw [C_neg, sub_eq_add_neg]
  rw [h]
  calc (C b * X + C (-c) : A[X]).degree ≤ 1 := degree_linear_le
    _ < p := by exact_mod_cast hp.out.one_lt

omit [Field F] [CharP F p] in
/-- The polynomial `X ^ p + b X - c` over a commutative ring is monic. -/
theorem monic_X_pow_add_C_mul_X_sub_C' {A : Type*} [CommRing A] (b c : A) :
    (X ^ p + C b * X - C c : A[X]).Monic := by
  rw [add_sub_assoc]
  exact monic_X_pow_add (degree_C_mul_X_sub_C_lt b c)

omit [CharP F p] in
/-- The polynomial `X ^ p + b X - c` is monic. -/
theorem monic_X_pow_add_C_mul_X_sub_C (b c : F) : (X ^ p + C b * X - C c : F[X]).Monic := by
  rw [add_sub_assoc]
  exact monic_X_pow_add (degree_C_mul_X_sub_C_lt b c)

omit [CharP F p] in
theorem natDegree_X_pow_add_C_mul_X_sub_C (b c : F) :
    (X ^ p + C b * X - C c : F[X]).natDegree = p := by
  rw [add_sub_assoc, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_C_mul_X_sub_C_lt b c

/-- Let `g` be a monic factor of `X ^ p + b X - c` over `F`, and let `s = -c'` where `c'` is the coefficient of `X ^ (d - 1)` in `g` and `d = deg g`. So `s` is the sum of the roots of `g`. Then `s ^ p + b s = d c`. -/
theorem neg_nextCoeff_pow_add_of_dvd {b c : F} {g : F[X]} (hg : g.Monic)
    (hdvd : g ∣ X ^ p + C b * X - C c) :
    (-g.nextCoeff) ^ p + b * (-g.nextCoeff) = g.natDegree * c := by
  obtain ⟨i, -⟩ : ∃ i : F →+* AlgebraicClosure F, i = algebraMap F (AlgebraicClosure F) :=
    ⟨_, rfl⟩
  have hs : (g.map i).Splits := IsAlgClosed.splits _
  have hsum : i (-g.nextCoeff) = (g.map i).roots.sum := by
    rw [map_neg, ← nextCoeff_map i.injective, hs.nextCoeff_eq_neg_sum_roots_of_monic (hg.map i),
      neg_neg]
  have hcard : Multiset.card (g.map i).roots = g.natDegree := by
    rw [← hs.natDegree_eq_card_roots, natDegree_map]
  have hd : g.map i ∣ X ^ p + C (i b) * X - C (i c) := by
    have := Polynomial.map_dvd i hdvd
    simpa using this
  have hroot : ∀ r ∈ (g.map i).roots, r ^ p = i c - i b * r := by
    intro r hr
    have h1 : (g.map i).eval r = 0 := isRoot_of_mem_roots hr
    have h2 := eval_eq_zero_of_dvd_of_eval_eq_zero hd h1
    simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C] at h2
    linear_combination h2
  have hpow : ((g.map i).roots.sum) ^ p =
      g.natDegree * i c - i b * (g.map i).roots.sum := by
    rw [multiset_sum_pow_char, Multiset.map_congr rfl hroot, Multiset.sum_map_sub,
      Multiset.sum_map_mul_left, Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul,
      Multiset.map_id']
  apply i.injective
  rw [map_add, map_mul, map_pow, hsum, hpow, map_mul, map_natCast]
  ring

/-- **An additive polynomial with no root is irreducible.** If `X ^ p + b X - c` has no root in `F`, then it is irreducible over `F`. This is the argument of `Singularity.artinSchreierPoly_irreducible` for the additive polynomial `X ^ p + b X`. -/
theorem irreducible_X_pow_add_C_mul_X_sub_C {b c : F} (h : ∀ x : F, x ^ p + b * x - c ≠ 0) :
    Irreducible (X ^ p + C b * X - C c : F[X]) := by
  have hm := monic_X_pow_add_C_mul_X_sub_C (p := p) b c
  rw [hm.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have h2 := congrArg natDegree h1
    rw [natDegree_X_pow_add_C_mul_X_sub_C, natDegree_one] at h2
    exact hp.out.ne_zero h2
  by_contra! hne
  obtain ⟨hf0, hg0⟩ := hne
  have hdeg : f.natDegree + g.natDegree = p := by
    rw [← hf.natDegree_mul hg, hfg, natDegree_X_pow_add_C_mul_X_sub_C]
  have hlt : g.natDegree < p := by omega
  have hpos : 0 < g.natDegree := Nat.pos_of_ne_zero hg0
  have hdvd : g ∣ X ^ p + C b * X - C c := ⟨f, by rw [← hfg, mul_comm]⟩
  have key := neg_nextCoeff_pow_add_of_dvd hg hdvd
  have hd0 : (g.natDegree : F) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff F p] at h0
    exact absurd (Nat.le_of_dvd hpos h0) (not_le.mpr hlt)
  apply h ((-g.nextCoeff) / g.natDegree)
  rw [div_pow, natCast_pow_char p g.natDegree, mul_div_assoc', ← add_div, key,
    mul_div_cancel_left₀ _ hd0, sub_self]

end Additive

/-! ### The polynomials `F` and `G` -/

section Surface

variable (k : Type*) [Field k] (p : ℕ)

/-- The polynomial `G = w ^ p + w - u ^ p v - u v ^ p` of Proposition 11.46.3 (Volume 9 of the handbook), with `w = X 0`, `u = X 1` and `v = X 2`. -/
noncomputable def hermitianG : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 ^ p + MvPolynomial.X 0 - MvPolynomial.X 1 ^ p * MvPolynomial.X 2 -
    MvPolynomial.X 1 * MvPolynomial.X 2 ^ p

/-- The form `F = W ^ p X₃ + W X₃ ^ p - U ^ p V - U V ^ p` of Proposition 11.46.3 (Volume 9 of the handbook), with `W = X 0`, `U = X 1`, `V = X 2` and `X₃ = X 3`. The variable `W` comes first, so that `F` is a polynomial in `W` over `k[U, V, X₃]`. -/
noncomputable def hermitianF : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 ^ p * MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 3 ^ p -
    MvPolynomial.X 1 ^ p * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 2 ^ p

/-- The polynomial `u ^ p v + u v ^ p` in `k[u, v]`, with `u = X 0` and `v = X 1`. -/
noncomputable def hermitianC : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 ^ p * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ p

/-- The polynomial `U ^ p V + U V ^ p` in `k[U, V, X₃]`, with `U = X 0`, `V = X 1` and `X₃ = X 2`. -/
noncomputable def hermitianC₃ : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 ^ p * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ p

/-- `G` as a polynomial in `w` over `k[u, v]`: `w ^ p + w - (u ^ p v + u v ^ p)`. -/
theorem finSuccEquiv_hermitianG :
    MvPolynomial.finSuccEquiv k 2 (hermitianG k p) = X ^ p + X - C (hermitianC k p) := by
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) = MvPolynomial.X (Fin.succ 0) := rfl
  have h2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) = MvPolynomial.X (Fin.succ 1) := rfl
  simp only [hermitianG, hermitianC, h1, h2, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  ring

/-- `F` as a polynomial in `W` over `k[U, V, X₃]`: `X₃ W ^ p + X₃ ^ p W - (U ^ p V + U V ^ p)`. -/
theorem finSuccEquiv_hermitianF :
    MvPolynomial.finSuccEquiv k 3 (hermitianF k p) =
      C (MvPolynomial.X 2) * X ^ p + C (MvPolynomial.X 2 ^ p) * X - C (hermitianC₃ k p) := by
  have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) = MvPolynomial.X (Fin.succ 0) := rfl
  have h2 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) = MvPolynomial.X (Fin.succ 1) := rfl
  have h3 : (MvPolynomial.X 3 : MvPolynomial (Fin 4) k) = MvPolynomial.X (Fin.succ 2) := rfl
  simp only [hermitianF, hermitianC₃, h1, h2, h3, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  ring

end Surface

/-! ### `F` and `G` are irreducible -/

section Irreducibility

variable {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

omit [CharP k p] in
/-- If `q ^ p + q` has positive degree `e`, then `p` divides `e`: either `q` is a constant, or the degree is `p deg q`. -/
theorem dvd_natDegree_pow_add_self (q : k[X]) : p ∣ (q ^ p + q).natDegree := by
  by_cases hq : q.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hq, ← C_pow, ← C_add, natDegree_C]
    exact dvd_zero p
  · have hpow : (q ^ p).natDegree = p * q.natDegree := natDegree_pow q p
    have hlt : q.natDegree < (q ^ p).natDegree := by
      rw [hpow]
      have h1 := hp.out.one_lt
      have h2 := Nat.pos_of_ne_zero hq
      nlinarith
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hpow]
    exact dvd_mul_right p _

omit [CharP k p] in
/-- The polynomial `T ^ (p + 2) + T ^ (2 p + 1)`, the image of `u ^ p v + u v ^ p` under `u ↦ T` and `v ↦ T ^ 2`. -/
theorem natDegree_specialC : (X ^ (p + 2) + X ^ (2 * p + 1) : k[X]).natDegree = 2 * p + 1 := by
  have h1 := hp.out.one_lt
  rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

omit [CharP k p] in
theorem specialC_ne_zero : (X ^ (p + 2) + X ^ (2 * p + 1) : k[X]) ≠ 0 := by
  intro h
  have := natDegree_specialC (k := k) (p := p)
  rw [h, natDegree_zero] at this
  omega

/-- The map `k[u, v] → k[T]` with `u ↦ T` and `v ↦ T ^ 2`. -/
noncomputable def specialize₂ : MvPolynomial (Fin 2) k →ₐ[k] k[X] :=
  MvPolynomial.aeval ![X, X ^ 2]

omit hp [CharP k p] in
theorem specialize₂_hermitianC :
    specialize₂ (hermitianC k p) = (X ^ (p + 2) + X ^ (2 * p + 1) : k[X]) := by
  simp only [specialize₂, hermitianC, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

omit [CharP k p] in
/-- **No polynomial solution.** No `y ∈ k[u, v]` has `y ^ p + y = u ^ p v + u v ^ p`. Under `u ↦ T` and `v ↦ T ^ 2` the right side has the degree `2 p + 1`, which `p` does not divide. -/
theorem pow_add_self_ne_hermitianC (y : MvPolynomial (Fin 2) k) : y ^ p + y ≠ hermitianC k p := by
  intro h
  have h1 := congrArg specialize₂ h
  rw [map_add, map_pow, specialize₂_hermitianC] at h1
  have h2 := dvd_natDegree_pow_add_self (p := p) (specialize₂ y)
  rw [h1, natDegree_specialC] at h2
  exact hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left p 2)).mp h2)

/-- **Proposition 11.46.3, part 1, for `G`, as a polynomial in `w`** (Volume 9 of the handbook). The polynomial `w ^ p + w - (u ^ p v + u v ^ p)` is irreducible over `k[u, v]`. It is monic, `k[u, v]` is integrally closed, and it has no root in `k(u, v)` (`pow_add_self_ne_hermitianC`), so it is irreducible over `k(u, v)` (`irreducible_X_pow_add_C_mul_X_sub_C`). -/
theorem irreducible_hermitianG_poly :
    Irreducible (X ^ p + X - C (hermitianC k p) : (MvPolynomial (Fin 2) k)[X]) := by
  let R := MvPolynomial (Fin 2) k
  let K := FractionRing R
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective R K) p
  have hm : (X ^ p + X - C (hermitianC k p) : R[X]).Monic := by
    have := monic_X_pow_add_C_mul_X_sub_C' (p := p) (1 : R) (hermitianC k p)
    rwa [C_1, one_mul] at this
  rw [hm.irreducible_iff_irreducible_map_fraction_map (K := K)]
  have hmap : (X ^ p + X - C (hermitianC k p) : R[X]).map (algebraMap R K) =
      X ^ p + C 1 * X - C (algebraMap R K (hermitianC k p)) := by
    simp
  rw [hmap]
  refine irreducible_X_pow_add_C_mul_X_sub_C fun x hx => ?_
  have hint : IsIntegral R x := by
    refine ⟨_, hm, ?_⟩
    rw [← aeval_def]
    simp only [map_sub, map_add, map_pow, aeval_X, aeval_C]
    linear_combination hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  apply pow_add_self_ne_hermitianC y
  apply IsFractionRing.injective R K
  rw [map_add, map_pow]
  linear_combination hx

/-- **Proposition 11.46.3, part 1, for `G`** (Volume 9 of the handbook). The polynomial `G = w ^ p + w - u ^ p v - u v ^ p` is irreducible in `k[w, u, v]`. -/
theorem irreducible_hermitianG : Irreducible (hermitianG k p) := by
  rw [← MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv k 2), finSuccEquiv_hermitianG]
  exact irreducible_hermitianG_poly

/-- The map `k[U, V, X₃] → k[T][S]` with `U ↦ T`, `V ↦ T ^ 2` and `X₃ ↦ S`. -/
noncomputable def specialize₃ : MvPolynomial (Fin 3) k →ₐ[k] k[X][X] :=
  MvPolynomial.aeval ![C X, C (X ^ 2), X]

omit hp [CharP k p] in
theorem specialize₃_hermitianC₃ :
    specialize₃ (hermitianC₃ k p) = C (X ^ (p + 2) + X ^ (2 * p + 1) : k[X]) := by
  simp only [specialize₃, hermitianC₃, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

omit hp [CharP k p] in
theorem specialize₃_X_two : specialize₃ (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) = X := by
  simp [specialize₃]

omit [CharP k p] in
/-- `X₃` does not divide `U ^ p V + U V ^ p`. -/
theorem not_X_dvd_hermitianC₃ : ¬ (MvPolynomial.X 2 ∣ hermitianC₃ k p) := by
  intro h
  have h1 := map_dvd (specialize₃ (k := k)) h
  rw [specialize₃_hermitianC₃, specialize₃_X_two, X_dvd_iff, coeff_C_zero] at h1
  exact specialC_ne_zero h1

omit [CharP k p] in
/-- **No polynomial solution for `F`.** Let `p = n + 1`. No `z ∈ k[U, V, X₃]` has `z ^ p + X₃ ^ (2 n) z = X₃ ^ n (U ^ p V + U V ^ p)`. Under `U ↦ T`, `V ↦ T ^ 2` and `X₃ ↦ S`, the variable `S` divides `z ^ p`, so `S` divides `z`, and then `S` divides `T ^ (p + 2) + T ^ (2 p + 1)`, which is false. -/
theorem pow_add_ne_hermitianC₃ {n : ℕ} (hn : p = n + 1) (z : MvPolynomial (Fin 3) k) :
    z ^ p + MvPolynomial.X 2 ^ (2 * n) * z ≠ MvPolynomial.X 2 ^ n * hermitianC₃ k p := by
  intro h
  have hn1 : n ≠ 0 := by
    have := hp.out.one_lt
    omega
  have h1 := congrArg specialize₃ h
  simp only [map_add, map_mul, map_pow, specialize₃_X_two] at h1
  rw [specialize₃_hermitianC₃] at h1
  set z' := specialize₃ z
  set c0 : k[X] := X ^ (p + 2) + X ^ (2 * p + 1)
  have hdvd : (X : k[X][X]) ∣ z' ^ p := by
    have : z' ^ p = X ^ n * C c0 - X ^ (2 * n) * z' := by linear_combination h1
    rw [this]
    exact dvd_sub (Dvd.dvd.mul_right (dvd_pow_self X hn1) _)
      (Dvd.dvd.mul_right (dvd_pow_self X (by omega)) _)
  obtain ⟨w, hw⟩ := prime_X.dvd_of_dvd_pow hdvd
  rw [hw, hn] at h1
  have h2 : (X : k[X][X]) ^ n * (X * (w ^ (n + 1) + X ^ n * w) - C c0) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact X_ne_zero (pow_eq_zero_iff hn1 |>.mp h3)
  · have h4 : (X : k[X][X]) ∣ C c0 := ⟨_, (sub_eq_zero.mp h3).symm⟩
    rw [X_dvd_iff, coeff_C_zero] at h4
    exact specialC_ne_zero h4

/-- The polynomial `X₃ W ^ p + X₃ ^ p W - (U ^ p V + U V ^ p)` in `W` over `k[U, V, X₃]` is primitive. A common divisor of `X₃` and `U ^ p V + U V ^ p` is a unit. -/
theorem isPrimitive_hermitianF_poly :
    (C (MvPolynomial.X 2) * X ^ p + C (MvPolynomial.X 2 ^ p) * X - C (hermitianC₃ k p) :
      (MvPolynomial (Fin 3) k)[X]).IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have hp1 : p ≠ 1 := hp.out.ne_one
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have e1 : (C (MvPolynomial.X 2) * X ^ p + C (MvPolynomial.X 2 ^ p) * X - C (hermitianC₃ k p) :
      (MvPolynomial (Fin 3) k)[X]).coeff p = MvPolynomial.X 2 := by
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simp [hp0, hp1.symm]
  have e0 : (C (MvPolynomial.X 2) * X ^ p + C (MvPolynomial.X 2 ^ p) * X - C (hermitianC₃ k p) :
      (MvPolynomial (Fin 3) k)[X]).coeff 0 = -hermitianC₃ k p := by
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simp [hp0.symm]
  have h1 := hr p
  have h0 := hr 0
  rw [e1] at h1
  rw [e0, dvd_neg] at h0
  obtain ⟨s, hs⟩ := h1
  rcases (MvPolynomial.X_prime (σ := Fin 3) (R := k) (i := 2)).irreducible.isUnit_or_isUnit hs
    with hr' | hs'
  · exact hr'
  · exfalso
    apply not_X_dvd_hermitianC₃ (k := k) (p := p)
    refine dvd_trans ⟨↑hs'.unit⁻¹, ?_⟩ h0
    rw [hs, mul_assoc, IsUnit.mul_val_inv, mul_one]

/-- **Proposition 11.46.3, part 1, for `F`, as a polynomial in `W`** (Volume 9 of the handbook). The polynomial `X₃ W ^ p + X₃ ^ p W - (U ^ p V + U V ^ p)` is irreducible over `k[U, V, X₃]`. It is primitive. Over `k(U, V, X₃)` it is `X₃` times `W ^ p + X₃ ^ (p - 1) W - (U ^ p V + U V ^ p) / X₃`, and a root `x` gives the element `z = X₃ x`, which is integral over `k[U, V, X₃]`, so that `pow_add_ne_hermitianC₃` applies. -/
theorem irreducible_hermitianF_poly :
    Irreducible (C (MvPolynomial.X 2) * X ^ p + C (MvPolynomial.X 2 ^ p) * X -
      C (hermitianC₃ k p) : (MvPolynomial (Fin 3) k)[X]) := by
  let R := MvPolynomial (Fin 3) k
  let K := FractionRing R
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective R K) p
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  rw [isPrimitive_hermitianF_poly.irreducible_iff_irreducible_map_fraction_map (K := K)]
  set a : K := algebraMap R K (MvPolynomial.X 2) with ha_def
  set c : K := algebraMap R K (hermitianC₃ k p) with hc_def
  have ha : a ≠ 0 := by
    rw [ha_def, Ne, IsFractionRing.to_map_eq_zero_iff]
    exact MvPolynomial.X_ne_zero 2
  have hmap : (C (MvPolynomial.X 2) * X ^ p + C (MvPolynomial.X 2 ^ p) * X -
      C (hermitianC₃ k p) : R[X]).map (algebraMap R K) =
      C a * (X ^ p + C (a ^ n) * X - C (a⁻¹ * c)) := by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_C,
      Polynomial.map_pow, map_X]
    rw [map_pow (algebraMap R K), ← ha_def, ← hc_def, mul_sub, mul_add, ← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel_left₀ ha, ← pow_succ',
      ← hn]
  rw [hmap, irreducible_isUnit_mul (isUnit_C.mpr (Ne.isUnit ha))]
  refine irreducible_X_pow_add_C_mul_X_sub_C fun x hx => ?_
  have hx' : a * x ^ p + a ^ p * x = c := by
    have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    rw [hn] at hx ⊢
    linear_combination a * hx + c * hinv
  -- the element `z = X₃ x` is integral over `k[U, V, X₃]`
  have hz : (a * x) ^ p + a ^ (2 * n) * (a * x) - a ^ n * c = 0 := by
    rw [hn] at hx' ⊢
    linear_combination a ^ n * hx'
  have hint : IsIntegral R (a * x) := by
    refine ⟨_, monic_X_pow_add_C_mul_X_sub_C' (p := p) (MvPolynomial.X 2 ^ (2 * n))
      (MvPolynomial.X 2 ^ n * hermitianC₃ k p), ?_⟩
    rw [← aeval_def]
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    exact hz
  obtain ⟨z, hz'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  apply pow_add_ne_hermitianC₃ hn z
  apply IsFractionRing.injective R K
  simp only [map_add, map_mul, map_pow, hz']
  rw [← ha_def, ← hc_def]
  linear_combination hz

/-- **Proposition 11.46.3, part 1, for `F`** (Volume 9 of the handbook). The form `F = W ^ p X₃ + W X₃ ^ p - U ^ p V - U V ^ p` is irreducible in `k[W, U, V, X₃]`. -/
theorem irreducible_hermitianF : Irreducible (hermitianF k p) := by
  rw [← MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv k 3), finSuccEquiv_hermitianF]
  exact irreducible_hermitianF_poly

end Irreducibility

/-! ### Partial derivatives and the relation `dw = v ^ p du + u ^ p dv` -/

section Relation

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M] {p : ℕ} [CharP A p]

/-- A derivation kills `p`-th powers in characteristic `p`. -/
theorem derivation_pow_eq_zero (D : Derivation R A M) (x : A) : D (x ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul]

/-- **Proposition 11.46.3, part 2, the relation** (Volume 9 of the handbook). If `W ^ p + W = U ^ p V + U V ^ p` in a ring of characteristic `p`, then each derivation `d` has `dW = V ^ p dU + U ^ p dV`. With the Kähler differentials of `E'` this is `dw = v ^ p du + u ^ p dv` on the surface `X`. -/
theorem derivation_hermitian (D : Derivation R A M) {U V W : A}
    (h : W ^ p + W = U ^ p * V + U * V ^ p) : D W = V ^ p • D U + U ^ p • D V := by
  have h1 := congrArg D h
  simp only [map_add, Derivation.leibniz, derivation_pow_eq_zero, smul_zero, add_zero,
    zero_add] at h1
  rw [h1, add_comm]

end Relation

section Partials

variable {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

/-- **Proposition 11.46.3, proof of part 1, `∂F / ∂W = X₃ ^ p`** (Volume 9 of the handbook). -/
theorem pderiv_hermitianF_zero :
    MvPolynomial.pderiv 0 (hermitianF k p) = MvPolynomial.X 3 ^ p := by
  simp only [hermitianF, map_add, map_sub, Derivation.leibniz, derivation_pow_eq_zero]
  simp [MvPolynomial.pderiv_X_of_ne]

/-- **Proposition 11.46.3, proof of part 1, `∂F / ∂U = -V ^ p`** (Volume 9 of the handbook). -/
theorem pderiv_hermitianF_one :
    MvPolynomial.pderiv 1 (hermitianF k p) = -MvPolynomial.X 2 ^ p := by
  simp only [hermitianF, map_add, map_sub, Derivation.leibniz, derivation_pow_eq_zero]
  simp [MvPolynomial.pderiv_X_of_ne]

/-- **Proposition 11.46.3, proof of part 1, `∂F / ∂V = -U ^ p`** (Volume 9 of the handbook). -/
theorem pderiv_hermitianF_two :
    MvPolynomial.pderiv 2 (hermitianF k p) = -MvPolynomial.X 1 ^ p := by
  simp only [hermitianF, map_add, map_sub, Derivation.leibniz, derivation_pow_eq_zero]
  simp [MvPolynomial.pderiv_X_of_ne]

/-- **Proposition 11.46.3, proof of part 1, `∂F / ∂X₃ = W ^ p`** (Volume 9 of the handbook). -/
theorem pderiv_hermitianF_three :
    MvPolynomial.pderiv 3 (hermitianF k p) = MvPolynomial.X 0 ^ p := by
  simp only [hermitianF, map_add, map_sub, Derivation.leibniz, derivation_pow_eq_zero]
  simp [MvPolynomial.pderiv_X_of_ne]

/-- **Proposition 11.46.3, proof of part 1, the partial derivatives vanish together only at `0`** (Volume 9 of the handbook). For `x ∈ k ^ 4` all four partial derivatives of `F` vanish at `x` if and only if `x = 0`. So the projective surface `F = 0` is smooth. -/
theorem eval_pderiv_hermitianF_eq_zero_iff (x : Fin 4 → k) :
    (∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i (hermitianF k p)) = 0) ↔ x = 0 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [pderiv_hermitianF_zero] at h0
    rw [pderiv_hermitianF_one] at h1
    rw [pderiv_hermitianF_two] at h2
    rw [pderiv_hermitianF_three] at h3
    simp only [map_pow, map_neg, MvPolynomial.eval_X, neg_eq_zero, pow_eq_zero_iff hp0] at h0 h1 h2
      h3
    funext j
    fin_cases j <;> simp [h0, h1, h2, h3]
  · rintro rfl i
    fin_cases i <;>
      simp [pderiv_hermitianF_zero, pderiv_hermitianF_one, pderiv_hermitianF_two,
        pderiv_hermitianF_three, hp0]

/-- **Proposition 11.46.3, proof of part 2, `∂G / ∂w = 1`** (Volume 9 of the handbook). -/
theorem pderiv_hermitianG_zero : MvPolynomial.pderiv 0 (hermitianG k p) = 1 := by
  simp only [hermitianG, map_add, map_sub, Derivation.leibniz, derivation_pow_eq_zero]
  simp [MvPolynomial.pderiv_X_of_ne]

/-- **Proposition 11.46.3, proof of part 2, `∂G / ∂u = -v ^ p`** (Volume 9 of the handbook). -/
theorem pderiv_hermitianG_one :
    MvPolynomial.pderiv 1 (hermitianG k p) = -MvPolynomial.X 2 ^ p := by
  simp only [hermitianG, map_add, map_sub, Derivation.leibniz, derivation_pow_eq_zero]
  simp [MvPolynomial.pderiv_X_of_ne]

/-- **Proposition 11.46.3, proof of part 2, `∂G / ∂v = -u ^ p`** (Volume 9 of the handbook). -/
theorem pderiv_hermitianG_two :
    MvPolynomial.pderiv 2 (hermitianG k p) = -MvPolynomial.X 1 ^ p := by
  simp only [hermitianG, map_add, map_sub, Derivation.leibniz, derivation_pow_eq_zero]
  simp [MvPolynomial.pderiv_X_of_ne]

omit hp [CharP k p] in
/-- **Proposition 11.46.3, part 1, the degree** (Volume 9 of the handbook). The form `F` is homogeneous of degree `p + 1`. -/
theorem isHomogeneous_hermitianF : (hermitianF k p).IsHomogeneous (p + 1) := by
  have h1 : (MvPolynomial.X 0 ^ p * MvPolynomial.X 3 : MvPolynomial (Fin 4) k).IsHomogeneous
      (p + 1) :=
    (MvPolynomial.isHomogeneous_X_pow (R := k) 0 p).mul (MvPolynomial.isHomogeneous_X (R := k) 3)
  have h2 : (MvPolynomial.X 0 * MvPolynomial.X 3 ^ p : MvPolynomial (Fin 4) k).IsHomogeneous
      (p + 1) := by
    rw [Nat.add_comm p 1]
    exact (MvPolynomial.isHomogeneous_X (R := k) 0).mul (MvPolynomial.isHomogeneous_X_pow 3 p)
  have h3 : (MvPolynomial.X 1 ^ p * MvPolynomial.X 2 : MvPolynomial (Fin 4) k).IsHomogeneous
      (p + 1) :=
    (MvPolynomial.isHomogeneous_X_pow (R := k) 1 p).mul (MvPolynomial.isHomogeneous_X (R := k) 2)
  have h4 : (MvPolynomial.X 1 * MvPolynomial.X 2 ^ p : MvPolynomial (Fin 4) k).IsHomogeneous
      (p + 1) := by
    rw [Nat.add_comm p 1]
    exact (MvPolynomial.isHomogeneous_X (R := k) 1).mul (MvPolynomial.isHomogeneous_X_pow 2 p)
  exact ((h1.add h2).sub h3).sub h4

omit hp [CharP k p] in
/-- **Proposition 11.46.3, `G = F(u, v, w, 1)`** (Volume 9 of the handbook). Put `X₃ = 1` in `F`. The result is `G`. -/
theorem aeval_hermitianF_eq_hermitianG :
    MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 1] :
      Fin 4 → MvPolynomial (Fin 3) k) (hermitianF k p) = hermitianG k p := by
  simp [hermitianF, hermitianG]

end Partials

/-! ### A pair is a base change -/

section PairBaseChange

variable {k L E E' : Type*} [Field k] [Field L] [Field E] [Field E'] [Algebra k L] [Algebra k E]
  [Algebra L E] [IsScalarTower k L E] [Algebra E E'] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  [PerfectRing k p] [CharP L p] [CharP E p] [Algebra.IsSeparable L E] {B : Finset L}

omit [Algebra E E'] in
/-- **Theorem 11.44.4, part 1, with `p`-th powers** (Volume 9 of the handbook). Let `B` be a finite `p`-basis of `L` over the perfect field `k`, and let `E / L` be separable. An element `F ∈ L` is a `p`-th power in `E` if and only if it is a `p`-th power in `L`. -/
theorem forall_pow_ne_algebraMap_iff (hB : IsPBasis k p B) (F : L) :
    (∀ c : E, c ^ p ≠ algebraMap L E F) ↔ ∀ c : L, c ^ p ≠ F := by
  have h := algebraMap_mem_pSubring_iff (E := E) hB F
  rw [mem_pSubring_iff_exists_pow, mem_pSubring_iff_exists_pow] at h
  simpa only [not_exists] using not_congr h

/-- **Proposition 11.46.7, 1 if and only if 2, at the field level** (Volume 9 of the handbook). Let `B` be a finite `p`-basis of `L` over the perfect field `k`, for example `L = k(x, t)`, let `E / L` be separable, and let `a ∈ E \ E ^ p`. Let `E' = E(z)` with `z ^ p = a`. Then some `g ∈ L` lies in `E ^ p (a) \ E ^ p` (a pair for `a`, condition (b) of Theorem 11.44.4, part 2) if and only if there is `F ∈ L \ L ^ p` with `E' = E(F ^ {1 / p})`. The field `L(F ^ {1 / p})` has the degree `p` over `L` by `T7UnobstructedStep.finrank_adjoin_simple_eq`. -/
theorem exists_pair_iff_exists_base_change [CharP E' p] (hB : IsPBasis k p B) {a : E}
    (ha : ∀ c : E, c ^ p ≠ a) {z : E'} (hz : z ^ p = algebraMap E E' a)
    (hE' : Algebra.adjoin E {z} = ⊤) :
    (∃ g : L, T7UnobstructedStep.MemPthAdjoin p a (algebraMap L E g) ∧
      ∀ c : E, c ^ p ≠ algebraMap L E g) ↔
      ∃ F : L, (∀ c : L, c ^ p ≠ F) ∧
        ∃ η : E', η ^ p = algebraMap E E' (algebraMap L E F) ∧ Algebra.adjoin E {η} = ⊤ := by
  constructor
  · rintro ⟨g, hga, hg⟩
    obtain ⟨-, η, hη, htop⟩ :=
      (T7UnobstructedStep.exists_pow_eq_adjoin_eq_top_iff hp.out ha hz hE' _).mpr ⟨hga, hg⟩
    exact ⟨g, (forall_pow_ne_algebraMap_iff hB g).mp hg, η, hη, htop⟩
  · rintro ⟨F, hF, η, hη, htop⟩
    have hF' := (forall_pow_ne_algebraMap_iff (E := E) hB F).mpr hF
    exact ⟨F, ((T7UnobstructedStep.exists_pow_eq_adjoin_eq_top_iff hp.out ha hz hE' _).mp
      ⟨hF', η, hη, htop⟩).1, hF'⟩

/-- **Proposition 11.46.7 with the forms** (Volume 9 of the handbook). In the setting of `exists_pair_iff_exists_base_change`, `E · da ∩ Ω_L ≠ 0` if and only if there is `F ∈ L \ L ^ p` with `E' = E(F ^ {1 / p})`. -/
theorem exists_omega_iff_exists_base_change [CharP E' p] (hB : IsPBasis k p B) {a : E}
    (ha : ∀ c : E, c ^ p ≠ a) {z : E'} (hz : z ^ p = algebraMap E E' a)
    (hE' : Algebra.adjoin E {z} = ⊤) :
    (∃ ω : Ω[E⁄k], ω ≠ 0 ∧ ω ∈ E ∙ KaehlerDifferential.D k E a ∧ ω ∈ omegaImage k L E) ↔
      ∃ F : L, (∀ c : L, c ^ p ≠ F) ∧
        ∃ η : E', η ^ p = algebraMap E E' (algebraMap L E F) ∧ Algebra.adjoin E {η} = ⊤ :=
  (pair_criterion_perfect hB ha).symm.trans (exists_pair_iff_exists_base_change hB ha hz hE')

end PairBaseChange

/-! ### Changes of coordinates -/

section Coordinates

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*} [DecidableEq ι]

/-- Replace the coordinate `z j` by `w`. If `w ∈ k(z)` and `z j` lies in the new field, then the field does not change. -/
theorem adjoin_range_update_eq {z : ι → K} {j : ι} {w : K}
    (h1 : w ∈ IntermediateField.adjoin k (Set.range z))
    (h2 : z j ∈ IntermediateField.adjoin k (Set.range (Function.update z j w))) :
    IntermediateField.adjoin k (Set.range (Function.update z j w)) =
      IntermediateField.adjoin k (Set.range z) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      exact h1
    · rw [Function.update_of_ne hi]
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = j
    · subst hi
      exact h2
    · rw [← Function.update_of_ne hi w z]
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

/-- **Lemma 11.46.1, the field `k(x, t) = k(z)`, the case `z_j ^ {-1}`** (Volume 9 of the handbook). Replacing `z j` by `z j⁻¹` does not change the field `k(z)`. -/
theorem adjoin_range_update_inv (z : ι → K) (j : ι) :
    IntermediateField.adjoin k (Set.range (Function.update z j (z j)⁻¹)) =
      IntermediateField.adjoin k (Set.range z) := by
  have hz : z j ∈ IntermediateField.adjoin k (Set.range z) :=
    IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  refine adjoin_range_update_eq (inv_mem hz) ?_
  have hw : Function.update z j (z j)⁻¹ j ∈
      IntermediateField.adjoin k (Set.range (Function.update z j (z j)⁻¹)) :=
    IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have h := inv_mem hw
  rwa [Function.update_self, inv_inv] at h

/-- **Lemma 11.46.1 and Corollary 11.46.2, the field `k(x, t) = k(z)`, the case `z_j - c`** (Volume 9 of the handbook). Replacing `z j` by `z j - c` with `c ∈ k` does not change the field `k(z)`. -/
theorem adjoin_range_update_sub (z : ι → K) (j : ι) (c : k) :
    IntermediateField.adjoin k (Set.range (Function.update z j (z j - algebraMap k K c))) =
      IntermediateField.adjoin k (Set.range z) := by
  have hz : z j ∈ IntermediateField.adjoin k (Set.range z) :=
    IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  refine adjoin_range_update_eq (sub_mem hz (IntermediateField.algebraMap_mem _ c)) ?_
  have hw : Function.update z j (z j - algebraMap k K c) j ∈
      IntermediateField.adjoin k (Set.range (Function.update z j (z j - algebraMap k K c))) :=
    IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have h := add_mem hw (IntermediateField.algebraMap_mem _ c)
  rwa [Function.update_self, sub_add_cancel] at h

/-- **Exercise 3 of Section 11.46, the generators** (Volume 9 of the handbook). Let `η ^ p = z j`. Then `k(z)(η) = k(z')`, where `z'` is `z` with `z j` replaced by `η`. -/
theorem adjoin_insert_range_eq_update {p : ℕ} (z : ι → K) (j : ι) {η : K} (hη : η ^ p = z j) :
    IntermediateField.adjoin k (insert η (Set.range z)) =
      IntermediateField.adjoin k (Set.range (Function.update z j η)) := by
  have hη' : η ∈ IntermediateField.adjoin k (Set.range (Function.update z j η)) := by
    have h : Function.update z j η j ∈
        IntermediateField.adjoin k (Set.range (Function.update z j η)) :=
      IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    rwa [Function.update_self] at h
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hη'
    · by_cases hi : i = j
      · subst hi
        rw [← hη]
        exact pow_mem hη' p
      · rw [← Function.update_of_ne hi η z]
        exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    · rw [Function.update_of_ne hi]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

end Coordinates

/-! ### Exercises -/

section Exercises

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- **Exercise 5 of Section 11.46** (Volume 9 of the handbook). `F(a⁻¹) = F(a)`. With `F = E ^ p` this is `E ^ p (a) = E ^ p (a⁻¹)`. -/
theorem adjoin_simple_inv (a : K) :
    IntermediateField.adjoin F {a⁻¹} = IntermediateField.adjoin F {a} := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
  · exact inv_mem (IntermediateField.mem_adjoin_simple_self F a)
  · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F a⁻¹)

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Field F] [Algebra F K] in
/-- **Exercise 6 of Section 11.46, the formula for `a ^ {1 / p}`** (Volume 9 of the handbook). If `s₁ ^ p = u₁` and `s₂ ^ p = u₂`, then `U = (u₁ + s₁) / (u₂ ^ p - s₂)` has `U ^ p = a`. So `E' = E(U)` lies in `E ^ {1 / p} = k(s₁, ..., s_n)`. -/
theorem pow_hermitianRoot {s₁ s₂ u₁ u₂ : K} (h1 : s₁ ^ p = u₁) (h2 : s₂ ^ p = u₂) :
    ((u₁ + s₁) / (u₂ ^ p - s₂)) ^ p = hermitianA p u₁ u₂ := by
  rw [hermitianA, div_pow, add_pow_char, sub_pow_char, ← pow_mul, ← sq, h1, h2]

end Exercises

end T7RationalFields

end Singularity
