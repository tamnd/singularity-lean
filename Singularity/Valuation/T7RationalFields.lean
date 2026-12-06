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

TODO
-/

open Polynomial

namespace Singularity

namespace T7RationalFields

open Singularity.Algebra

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

omit hp [CharP k p] in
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

/-- The polynomial `T ^ (p + 2) + T ^ (2 p + 1)`, the image of `u ^ p v + u v ^ p` under `u ↦ T` and `v ↦ T ^ 2`. -/
theorem natDegree_specialC : (X ^ (p + 2) + X ^ (2 * p + 1) : k[X]).natDegree = 2 * p + 1 := by
  have h1 := hp.out.one_lt
  rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

theorem specialC_ne_zero : (X ^ (p + 2) + X ^ (2 * p + 1) : k[X]) ≠ 0 := by
  intro h
  have := natDegree_specialC (k := k) (p := p)
  rw [h, natDegree_zero] at this
  omega

/-- The map `k[u, v] → k[T]` with `u ↦ T` and `v ↦ T ^ 2`. -/
noncomputable def specialize₂ : MvPolynomial (Fin 2) k →ₐ[k] k[X] :=
  MvPolynomial.aeval ![X, X ^ 2]

theorem specialize₂_hermitianC :
    specialize₂ (hermitianC k p) = (X ^ (p + 2) + X ^ (2 * p + 1) : k[X]) := by
  simp only [specialize₂, hermitianC, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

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

theorem specialize₃_hermitianC₃ :
    specialize₃ (hermitianC₃ k p) = C (X ^ (p + 2) + X ^ (2 * p + 1) : k[X]) := by
  simp only [specialize₃, hermitianC₃, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, C_add, C_pow]
  ring

theorem specialize₃_X_two : specialize₃ (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) = X := by
  simp [specialize₃]

/-- `X₃` does not divide `U ^ p V + U V ^ p`. -/
theorem not_X_dvd_hermitianC₃ : ¬ (MvPolynomial.X 2 ∣ hermitianC₃ k p) := by
  intro h
  have h1 := map_dvd (specialize₃ (k := k)) h
  rw [specialize₃_hermitianC₃, specialize₃_X_two, X_dvd_iff, coeff_C_zero] at h1
  exact specialC_ne_zero h1

/-- **No polynomial solution for `F`.** Let `p = n + 1`. No `z ∈ k[U, V, X₃]` has `z ^ p + X₃ ^ (2 n) z = X₃ ^ n (U ^ p V + U V ^ p)`. Under `U ↦ T`, `V ↦ T ^ 2` and `X₃ ↦ S`, the variable `S` divides `z ^ p`, so `S` divides `z`, and then `S` divides `T ^ (p + 2) + T ^ (2 p + 1)`, which is false. -/
theorem pow_add_ne_hermitianC₃ {n : ℕ} (hn : p = n + 1) (z : MvPolynomial (Fin 3) k) :
    z ^ p + MvPolynomial.X 2 ^ (2 * n) * z ≠ MvPolynomial.X 2 ^ n * hermitianC₃ k p := by
  intro h
  have hn1 : n ≠ 0 := by
    have := hp.out.one_lt
    omega
  have h1 := congrArg specialize₃ h
  simp only [map_add, map_mul, map_pow, specialize₃_hermitianC₃, specialize₃_X_two] at h1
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
  have h1 := hr p
  have h0 := hr 0
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, if_true, hp1,
    hp0, if_false, mul_one, mul_zero, add_zero, sub_zero, zero_add] at h1 h0
  simp only [coeff_C_mul, coeff_X_pow, coeff_X, hp0.symm, if_false, mul_zero, zero_add,
    zero_sub, dvd_neg, one_ne_zero, Ne, not_false_eq_true] at h0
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
      C a * (X ^ p + C (a ^ p / a) * X - C (c / a)) := by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_C, map_pow, map_X,
      ← ha_def, ← hc_def]
    rw [C_div, C_div, C_pow]
    field_simp
    ring
  rw [hmap, irreducible_isUnit_mul (isUnit_C.mpr (Ne.isUnit ha))]
  refine irreducible_X_pow_add_C_mul_X_sub_C fun x hx => ?_
  have hx' : a * x ^ p + a ^ p * x = c := by
    field_simp at hx
    linear_combination hx
  -- the element `z = X₃ x` is integral over `k[U, V, X₃]`
  have hz : (a * x) ^ p + algebraMap R K (MvPolynomial.X 2 ^ (2 * n)) * (a * x) -
      algebraMap R K (MvPolynomial.X 2 ^ n * hermitianC₃ k p) = 0 := by
    simp only [map_pow, map_mul, ← ha_def, ← hc_def]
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
  rw [← sub_eq_zero, ← hz, hz']
  simp only [map_sub, map_add, map_mul, map_pow]

/-- **Proposition 11.46.3, part 1, for `F`** (Volume 9 of the handbook). The form `F = W ^ p X₃ + W X₃ ^ p - U ^ p V - U V ^ p` is irreducible in `k[W, U, V, X₃]`. -/
theorem irreducible_hermitianF : Irreducible (hermitianF k p) := by
  rw [← MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv k 3), finSuccEquiv_hermitianF]
  exact irreducible_hermitianF_poly

end Irreducibility

end T7RationalFields

end Singularity
