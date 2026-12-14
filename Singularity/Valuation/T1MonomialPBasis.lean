/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisSeparable
import Singularity.Valuation.GradedPBasis
import Singularity.Valuation.MonomialPBasisValues

/-!
# The monomial `p`-basis of a rational function field

This file is part of the Lean proof of Target T1 (milestone S10). It proves the hypothesis `Singularity.GradedPBasis` of `Singularity/Valuation/GradedPBasis.lean` for the monomials `x^a` with `a ∈ {0, ..., p - 1}^m` in a rational function field `B = k(x_1, ..., x_m)` over a perfect field `k` of characteristic `p`, and for each immediate extension of `B` that is separable algebraic over `B`. This is the spanning half of Lemma A9.1 of the proof of Target T1, and Volume 9, Lemma 4.2.18 of the handbook.

The monomial of `a : σ → Fin p` is `∏ i, x i ^ (a i : ℕ)`. The family of these monomials is indexed by `σ → Fin p`.

## Main results

* `Singularity.isPowSum_mvPolynomial` and `Singularity.existsUnique_sum_pow_mul_monomial_mvPolynomial`: each polynomial `f ∈ k[x_1, ..., x_m]` is `∑ a, b a ^ p * x^a` for exactly one family `b` of polynomials.
* `Singularity.existsUnique_sum_pow_mul_prod_of_isPBasis`: if the image of an injective family `t` is a finite `p`-basis of `K` over a perfect field `k` (`Singularity.Algebra.IsPBasis`), then each `z ∈ K` is `∑ a, b a ^ p * t^a` for exactly one family `b`.
* `Singularity.existsUnique_sum_pow_mul_monomial_fractionRing`: the same for `B = k(x_1, ..., x_m)`, given as a field of fractions of the polynomial ring.
* `Singularity.existsUnique_sum_pow_mul_monomial_of_algebraicIndependent`: the same for a field `K` that is separable algebraic over `k(t_1, ..., t_m)`, with `t` algebraically independent over `k`.
* `Singularity.gradedPBasis_monomial`: the monomials are a graded `p`-basis if they span, and if the value group is the free abelian group on the values `v(t_i)`.
* `Singularity.gradedPBasis_fractionRing`: the monomials are a graded `p`-basis of `B = k(x_1, ..., x_m)` for each valuation whose value group is the free abelian group on the values `v(x_i)`.
* `Singularity.exists_valuation_eq_prod_zpow_fractionRing` and `Singularity.gradedPBasis_fractionRing_of_valuation_eq_one`: if `v` is trivial on `k` and the values `v(x_i)` are independent, then the value group is free on the values `v(x_i)`, and the monomials are a graded `p`-basis of `B`.
* `Singularity.gradedPBasis_of_algebraicIndependent`: the same for a field `K` that is separable algebraic over `k(t_1, ..., t_m)`.
* `Singularity.GradedPBasis.map_of_isSeparable`: a graded `p`-basis of `K` is a graded `p`-basis of each immediate extension `L` of `K` that is separable algebraic over `K`.
* `Singularity.gradedPBasis_of_isSeparable_fractionRing`: the monomials are a graded `p`-basis of each immediate separable algebraic extension of `B = k(x_1, ..., x_m)`. The henselization of `B` is such an extension.

## The proof

For a polynomial, write each exponent `d` as `d = p q + r` with `0 ≤ r_i < p`. Then `c x^d = (c' x^q)^p x^r`, where `c'^p = c` in the perfect field `k`. Sums of terms of the form `b^p x^r` are closed under addition in characteristic `p`.

For the fields, the file uses Volume 1, Proposition 6.2.5 of the handbook, which is in `Singularity/Algebra/PBasisSeparable.lean`: the variables are a `p`-basis of `k(x)` over `k`, and they stay a `p`-basis in a separable algebraic extension. So the monomials are a basis of `K` over the ring `k K^p`. If `k` is perfect, then `k K^p = K^p`, and each coefficient is a `p`-th power. The file moves the index set of the monomials from `B → Fin p`, for the finite set `B` of the variables, to `σ → Fin p`.

For the values, the hypothesis that the value group is free on the values `v(x_i)` gives the different classes modulo `p` times the value group (`Singularity.valuation_monomial_mul_pow_ne`). In an immediate extension `L`, the value of each nonzero element of `L` is the value of an element of `K`. So the classes are different in `L` too. A separable algebraic extension `L` of `K` is spanned over `K` by the `p`-th powers of its elements. With the expansions of the elements of `K` this gives the expansions in `L`.

## What is not proved

* The file does not construct the henselization of `k(x_1, ..., x_m)`. The results for an extension `L` take as hypotheses that `L` is separable algebraic over `k(x)` and that `L` is immediate. The henselization has these two properties, but the file does not prove this.
* For a valuation of `k(x)` that is trivial on `k`, the file takes as a hypothesis that the values `v(x_i)` are independent. A monomial valuation in the sense of the handbook has this property by its definition.
* The other parts of Level 4 of the plan for Target T1 are not proved here: the henselization is defectless and algebraically maximal, the theorems of Kaplansky, and the embedding into a field of Hahn series.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.2, Lemma 4.2.18 (the `p`-basis).
* The handbook, Volume 1, Proposition 6.2.5 (`p`-bases and separable extensions).
-/

open Finset MvPolynomial

namespace Singularity

/-! ### Sums of `p`-th powers times a family -/

section PowSum

variable {R ι : Type*} [CommRing R] [Fintype ι] {p : ℕ} {x : ι → R}

/-- The element `z` is a sum `∑ i, b i ^ p * x i` for some family `b`. -/
def IsPowSum (p : ℕ) (x : ι → R) (z : R) : Prop :=
  ∃ b : ι → R, ∑ i, b i ^ p * x i = z

/-- The element `0` is a sum `∑ i, b i ^ p * x i`. -/
theorem isPowSum_zero (hp : p ≠ 0) : IsPowSum p x 0 :=
  ⟨0, by simp only [Pi.zero_apply, zero_pow hp, zero_mul, sum_const_zero]⟩

/-- In characteristic `p`, the sums `∑ i, b i ^ p * x i` are closed under addition. -/
theorem IsPowSum.add [Fact p.Prime] [CharP R p] {z z' : R} (h : IsPowSum p x z)
    (h' : IsPowSum p x z') : IsPowSum p x (z + z') := by
  obtain ⟨b, rfl⟩ := h
  obtain ⟨b', rfl⟩ := h'
  refine ⟨b + b', ?_⟩
  simp only [Pi.add_apply, add_pow_char, add_mul, sum_add_distrib]

/-- The sums `∑ i, b i ^ p * x i` are closed under multiplication by a `p`-th power. -/
theorem IsPowSum.pow_mul (c : R) {z : R} (h : IsPowSum p x z) : IsPowSum p x (c ^ p * z) := by
  obtain ⟨b, rfl⟩ := h
  refine ⟨fun i => c * b i, ?_⟩
  simp only [mul_pow, mul_sum, mul_assoc]

/-- The element `y ^ p * x j` is a sum `∑ i, b i ^ p * x i`. -/
theorem isPowSum_pow_mul (hp : p ≠ 0) (y : R) (j : ι) : IsPowSum p x (y ^ p * x j) := by
  classical
  refine ⟨Pi.single j y, ?_⟩
  rw [sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_pow hp, zero_mul])
    (fun h => absurd (mem_univ j) h), Pi.single_eq_same]

/-- In characteristic `p`, a finite sum of sums `∑ i, b i ^ p * x i` is again such a sum. -/
theorem isPowSum_sum [Fact p.Prime] [CharP R p] {κ : Type*} (s : Finset κ) (f : κ → R)
    (h : ∀ j ∈ s, IsPowSum p x (f j)) : IsPowSum p x (∑ j ∈ s, f j) :=
  sum_induction f (IsPowSum p x) (fun _ _ ha hb => ha.add hb)
    (isPowSum_zero (Fact.out : p.Prime).ne_zero) h

/-- A ring homomorphism sends a sum `∑ i, b i ^ p * x i` to a sum `∑ i, b' i ^ p * φ (x i)`. -/
theorem IsPowSum.map {S : Type*} [CommRing S] (φ : R →+* S) {z : R} (h : IsPowSum p x z) :
    IsPowSum p (fun i => φ (x i)) (φ z) := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨fun i => φ (b i), by simp only [map_sum, map_mul, map_pow]⟩

/-- Each monomial `∏ i, x i ^ d i` is a sum `∑ a, b a ^ p * x^a` over the monomials `x^a` with `0 ≤ a_i < p`. Write `d i = p (d i / p) + d i % p`. -/
theorem isPowSum_prod_pow [Fact p.Prime] {σ : Type*} [Fintype σ] [DecidableEq σ] (x : σ → R) (d : σ → ℕ) :
    IsPowSum p (fun a : σ → Fin p => ∏ i, x i ^ (a i : ℕ)) (∏ i, x i ^ d i) := by
  have hp := (Fact.out : p.Prime).pos
  let r : σ → Fin p := fun i => ⟨d i % p, Nat.mod_lt _ hp⟩
  have h : ∏ i, x i ^ d i = (∏ i, x i ^ (d i / p)) ^ p * ∏ i, x i ^ (r i : ℕ) := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    exact (Nat.div_add_mod' (d i) p).symm
  rw [h]
  exact isPowSum_pow_mul (Fact.out : p.Prime).ne_zero _ r

end PowSum

/-! ### The polynomial ring -/

section MvPolynomial

variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ] {p : ℕ}

/-- **The monomial expansion of a polynomial.** Let `k` be a perfect field of characteristic `p`. Each polynomial `f ∈ k[x_1, ..., x_m]` is a sum `∑ a, b a ^ p * x^a` over the monomials `x^a` with `0 ≤ a_i < p`, with polynomials `b a`. -/
theorem isPowSum_mvPolynomial [Fact p.Prime] [CharP k p] [PerfectRing k p] (f : MvPolynomial σ k) :
    IsPowSum p (fun a : σ → Fin p => ∏ i, (X i : MvPolynomial σ k) ^ (a i : ℕ)) f := by
  rw [f.as_sum]
  refine isPowSum_sum _ _ fun d _ => ?_
  obtain ⟨c, hc⟩ := surjective_frobenius k p (f.coeff d)
  rw [monomial_eq, Finsupp.prod_pow, ← hc, frobenius_def, C_pow]
  exact (isPowSum_prod_pow _ _).pow_mul _

end MvPolynomial

/-! ### A finite `p`-basis gives unique expansions -/

section Bridge

open Singularity.Algebra

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {p : ℕ}

/-- **Unique expansions from a `p`-basis.** Let `k` be a perfect field of characteristic `p`, and let `t : σ → K` be injective with image a finite `p`-basis of `K` over `k`. Then each `z ∈ K` is `∑ a, b a ^ p * ∏ i, t i ^ a i` for exactly one family `b` indexed by `σ → Fin p`. -/
theorem existsUnique_sum_pow_mul_prod_of_isPBasis [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CharP K p] [DecidableEq K] {t : σ → K} (ht : Function.Injective t)
    (hB : IsPBasis k p (univ.image t)) (z : K) :
    ∃! b : (σ → Fin p) → K, ∑ a, b a ^ p * ∏ i, t i ^ (a i : ℕ) = z := by
  have hp := (Fact.out : p.Prime).ne_zero
  set B := univ.image t
  let e : σ ≃ B := Equiv.ofBijective (fun i => ⟨t i, mem_image_of_mem t (mem_univ i)⟩)
    ⟨fun i j h => ht (congrArg Subtype.val h), fun b => by
      obtain ⟨i, -, hi⟩ := mem_image.mp b.2
      exact ⟨i, Subtype.ext hi⟩⟩
  let E : (σ → Fin p) ≃ (B → Fin p) := e.arrowCongr (Equiv.refl _)
  have hmono : (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) = pMonomial (p := p) B ∘ E := by
    funext a
    simp only [Function.comp_apply, pMonomial]
    refine Fintype.prod_equiv e _ _ fun i => ?_
    simp [E, Equiv.arrowCongr_apply]
    rfl
  have hli : LinearIndependent (pSubring (K := K) k p)
      (fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) := by
    rw [hmono]
    exact hB.1.comp E E.injective
  have hspan : ⊤ ≤ Submodule.span (pSubring (K := K) k p)
      (Set.range fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ)) := by
    rw [hmono, EquivLike.range_comp]
    exact hB.2
  have hroot : ∀ y : K, y ∈ pSubring (K := K) k p → ∃ β : K, β ^ p = y := by
    intro y hy
    rw [pSubring_eq_frobenius_range (k := k)] at hy
    obtain ⟨β, hβ⟩ := hy
    exact ⟨β, by rw [← hβ, frobenius_def]⟩
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun _).mp (hspan (Submodule.mem_top (x := z)))
  choose β hβ using fun a => hroot _ (c a).2
  have hsum : ∑ a, β a ^ p * ∏ i, t i ^ (a i : ℕ) = z := by
    rw [← hc]
    refine sum_congr rfl fun a _ => ?_
    rw [hβ a, Subring.smul_def, smul_eq_mul]
  refine ⟨β, hsum, fun b hb => ?_⟩
  have h0 : ∑ a, (⟨(b a - β a) ^ p, pow_mem_pSubring (k := k) _⟩ : pSubring (K := K) k p) •
      ∏ i, t i ^ (a i : ℕ) = 0 := by
    simp only [Subring.smul_def, smul_eq_mul, sub_pow_char, sub_mul, sum_sub_distrib, hb, hsum,
      sub_self]
  funext a
  have h1 := Fintype.linearIndependent_iff.mp hli _ h0 a
  have h2 : (b a - β a) ^ p = 0 := congrArg Subtype.val h1
  exact sub_eq_zero.mp (pow_eq_zero_iff hp |>.mp h2)

/-- **The monomial `p`-basis of a separable extension.** Let `k` be a perfect field of characteristic `p`, let `t_1, ..., t_m ∈ K` be algebraically independent over `k`, and let `K` be separable algebraic over `k(t_1, ..., t_m)`. Then each `z ∈ K` is `∑ a, b a ^ p * t^a` for exactly one family `b`, with `a ∈ {0, ..., p - 1}^m`. -/
theorem existsUnique_sum_pow_mul_monomial_of_algebraicIndependent [Fact p.Prime] [CharP k p]
    [PerfectRing k p] [CharP K p] {t : σ → K} (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] (z : K) :
    ∃! b : (σ → Fin p) → K, ∑ a, b a ^ p * ∏ i, t i ^ (a i : ℕ) = z := by
  classical
  exact existsUnique_sum_pow_mul_prod_of_isPBasis ht.injective
    (isPBasis_of_algebraicIndependent ht) z

variable (k σ) (E : Type*) [Field E] [Algebra (MvPolynomial σ k) E]
  [IsFractionRing (MvPolynomial σ k) E] [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E]

/-- **The monomial `p`-basis of a rational function field** (Lemma A9.1 for `k(x)`). Let `k` be a perfect field of characteristic `p`, and let `E = k(x_1, ..., x_m)` be the field of fractions of `k[x_1, ..., x_m]`. Then each `z ∈ E` is `∑ a, b a ^ p * x^a` for exactly one family `b`, with `a ∈ {0, ..., p - 1}^m`. -/
theorem existsUnique_sum_pow_mul_monomial_fractionRing [Fact p.Prime] [CharP k p]
    [PerfectRing k p] [CharP E p] (z : E) :
    ∃! b : (σ → Fin p) → E,
      ∑ a, b a ^ p * ∏ i, algebraMap (MvPolynomial σ k) E (X i) ^ (a i : ℕ) = z := by
  classical
  exact existsUnique_sum_pow_mul_prod_of_isPBasis (injective_algebraMap_X k σ E)
    (isPBasis_image_X k σ E) z

omit [Fintype σ] [DecidableEq σ] [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E] in
/-- In `E = k(x_1, ..., x_m)`, the variables are not zero. -/
theorem algebraMap_X_ne_zero (i : σ) : algebraMap (MvPolynomial σ k) E (X i) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial σ k) E)).mpr (X_ne_zero i)

end Bridge

section MvPolynomialUnique

variable {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ] {p : ℕ}

/-- **The coefficients of a polynomial are unique.** Let `k` be a perfect field of characteristic `p`. If `∑ a, b a ^ p * x^a = ∑ a, b' a ^ p * x^a` in `k[x_1, ..., x_m]`, then `b = b'`. -/
theorem eq_of_sum_pow_mul_monomial_eq [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {b b' : (σ → Fin p) → MvPolynomial σ k}
    (h : ∑ a, b a ^ p * ∏ i, (X i : MvPolynomial σ k) ^ (a i : ℕ) =
      ∑ a, b' a ^ p * ∏ i, (X i : MvPolynomial σ k) ^ (a i : ℕ)) : b = b' := by
  set E := FractionRing (MvPolynomial σ k)
  have : CharP E p := (Algebra.charP_iff k E p).mp inferInstance
  have hinj := IsFractionRing.injective (MvPolynomial σ k) E
  have hmap : ∀ c : (σ → Fin p) → MvPolynomial σ k,
      algebraMap (MvPolynomial σ k) E (∑ a, c a ^ p * ∏ i, (X i : MvPolynomial σ k) ^ (a i : ℕ)) =
        ∑ a, (algebraMap (MvPolynomial σ k) E (c a)) ^ p *
          ∏ i, algebraMap (MvPolynomial σ k) E (X i) ^ (a i : ℕ) := by
    intro c
    simp only [map_sum, map_mul, map_pow, map_prod]
  obtain ⟨_, -, huniq⟩ := existsUnique_sum_pow_mul_monomial_fractionRing k σ E (p := p)
    (algebraMap (MvPolynomial σ k) E (∑ a, b a ^ p * ∏ i, (X i : MvPolynomial σ k) ^ (a i : ℕ)))
  have h1 := (huniq _ (hmap b).symm).trans (huniq _ (by rw [h, hmap])).symm
  funext a
  exact hinj (congrFun h1 a)

/-- **The `p`-basis of the polynomial ring.** Let `k` be a perfect field of characteristic `p`. Each polynomial `f ∈ k[x_1, ..., x_m]` is `∑ a, b a ^ p * x^a` for exactly one family `b` of polynomials, with `a ∈ {0, ..., p - 1}^m`. -/
theorem existsUnique_sum_pow_mul_monomial_mvPolynomial [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (f : MvPolynomial σ k) :
    ∃! b : (σ → Fin p) → MvPolynomial σ k,
      ∑ a, b a ^ p * ∏ i, (X i : MvPolynomial σ k) ^ (a i : ℕ) = f := by
  obtain ⟨b, hb⟩ := isPowSum_mvPolynomial (p := p) f
  exact ⟨b, hb, fun b' hb' => eq_of_sum_pow_mul_monomial_eq (hb'.trans hb.symm)⟩

end MvPolynomialUnique

/-! ### The graded `p`-basis -/

section Graded

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Fintype σ] [DecidableEq σ]
  {p : ℕ}

/-- **The monomials are a graded `p`-basis.** Let `t_1, ..., t_m ∈ K` be nonzero, let the monomials `t^a` with `a ∈ {0, ..., p - 1}^m` span `K` in the sense that each `z ∈ K` is `∑ a, b a ^ p * t^a`, let the value group of `v` be generated by the values `v(t_i)` (`hgen`), and let these values be independent (`hinj`). Then the monomials are a graded `p`-basis of `K` for `v`. -/
theorem gradedPBasis_monomial [Fact p.Prime] (v : Valuation K Γ₀) {t : σ → K}
    (ht : ∀ i, t i ≠ 0)
    (hspan : ∀ z : K, ∃ b : (σ → Fin p) → K, ∑ a, b a ^ p * ∏ i, t i ^ (a i : ℕ) = z)
    (hgen : ∀ y : K, y ≠ 0 → ∃ n : σ → ℤ, v y = ∏ i, v (t i) ^ n i)
    (hinj : ∀ n n' : σ → ℤ, ∏ i, v (t i) ^ n i = ∏ i, v (t i) ^ n' i → n = n') :
    GradedPBasis v p fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ) where
  ne_zero a := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ht i)
  exists_eq_one := ⟨fun _ => ⟨0, (Fact.out : p.Prime).pos⟩, by simp⟩
  exists_sum_eq := hspan
  valuation_mul_pow_ne := valuation_monomial_mul_pow_ne v t ht hgen hinj

/-- **The graded `p`-basis of a separable extension of `k(t)`.** Let `k` be a perfect field of characteristic `p`, let `t_1, ..., t_m ∈ K` be algebraically independent over `k`, and let `K` be separable algebraic over `k(t_1, ..., t_m)`. Let the value group of `v` be the free abelian group on the values `v(t_i)`. Then the monomials `t^a` with `a ∈ {0, ..., p - 1}^m` are a graded `p`-basis of `K` for `v`. -/
theorem gradedPBasis_of_algebraicIndependent {k : Type*} [Field k] [Algebra k K] [Fact p.Prime]
    [CharP k p] [PerfectRing k p] [CharP K p] (v : Valuation K Γ₀) {t : σ → K}
    (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K]
    (hgen : ∀ y : K, y ≠ 0 → ∃ n : σ → ℤ, v y = ∏ i, v (t i) ^ n i)
    (hinj : ∀ n n' : σ → ℤ, ∏ i, v (t i) ^ n i = ∏ i, v (t i) ^ n' i → n = n') :
    GradedPBasis v p fun a : σ → Fin p => ∏ i, t i ^ (a i : ℕ) :=
  gradedPBasis_monomial v ht.ne_zero
    (fun z => (existsUnique_sum_pow_mul_monomial_of_algebraicIndependent ht z).exists) hgen hinj

end Graded

/-! ### Immediate separable extensions -/

section Extension

variable {K L Γ₀ ι : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι] {v : Valuation K Γ₀} {w : Valuation L Γ₀}
  {p : ℕ} {x : ι → K}

/-- **A graded `p`-basis goes up to an immediate separable extension.** Let `x` be a graded `p`-basis of `K` for `v`, and let `L` be an immediate extension of `K` of characteristic `p` that is separable algebraic over `K`. Then the image of `x` is a graded `p`-basis of `L` for `w`. -/
theorem GradedPBasis.map_of_isSeparable [Fact p.Prime] [CharP L p] [Algebra.IsSeparable K L]
    (hB : GradedPBasis v p x) (hL : ImmediateOver v w) :
    GradedPBasis w p fun i => algebraMap K L (x i) where
  ne_zero i := (map_ne_zero _).mpr (hB.ne_zero i)
  exists_eq_one := by
    obtain ⟨i, hi⟩ := hB.exists_eq_one
    exact ⟨i, by rw [hi, map_one]⟩
  exists_sum_eq z := by
    suffices hz : IsPowSum p (fun i => algebraMap K L (x i)) z from hz
    have : CharP K p := (Algebra.charP_iff K L p).mpr inferInstance
    have hp := (Fact.out : p.Prime).ne_zero
    have hK : ∀ (c : K) (y : L),
        IsPowSum p (fun i => algebraMap K L (x i)) (algebraMap K L c * y ^ p) := by
      intro c y
      obtain ⟨b, hb⟩ := hB.exists_sum_eq c
      rw [← hb, map_sum, sum_mul]
      refine isPowSum_sum _ _ fun i _ => ?_
      rw [map_mul, map_pow, mul_comm, ← mul_assoc, ← mul_pow]
      exact isPowSum_pow_mul hp _ i
    have h := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1 (F := K)
      (v := fun y : L => y) (by rw [Set.range_id', Submodule.span_univ])
    have hz : z ∈ Submodule.span K (Set.range fun y : L => y ^ p ^ 1) := h ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, rfl⟩ := hy
      have h1 := hK 1 u
      rw [map_one, one_mul] at h1
      simpa only [pow_one] using h1
    | zero => exact isPowSum_zero hp
    | add y y' _ _ hy hy' => exact hy.add hy'
    | smul c y _ hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [Algebra.smul_def, mul_sum]
      refine isPowSum_sum _ _ fun i _ => ?_
      have h1 : algebraMap K L c * (b i ^ p * algebraMap K L (x i)) =
          algebraMap K L (c * x i) * b i ^ p := by
        rw [map_mul]
        ring
      rw [h1]
      exact hK _ _
  valuation_mul_pow_ne i j hij a b ha hb := by
    obtain ⟨c, hc0, hc⟩ := hL.exists_ne_zero ha
    obtain ⟨d, hd0, hd⟩ := hL.exists_ne_zero hb
    show w (algebraMap K L (x i)) * w a ^ p ≠ w (algebraMap K L (x j)) * w b ^ p
    rw [hL.valuation_algebraMap, hL.valuation_algebraMap, hc, hd]
    exact hB.valuation_mul_pow_ne i j hij c d hc0 hd0

end Extension

section MonomialValuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ}
variable (k σ : Type*) [Field k] [Fintype σ] [DecidableEq σ] (E : Type*) [Field E]
  [Algebra (MvPolynomial σ k) E] [IsFractionRing (MvPolynomial σ k) E] [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E]

/-- **The graded `p`-basis of a rational function field** (Lemma A9.1 for `k(x)`). Let `k` be a perfect field of characteristic `p`, and let `E = k(x_1, ..., x_m)` be the field of fractions of `k[x_1, ..., x_m]`. Let `v` be a valuation of `E` whose value group is the free abelian group on the values `v(x_i)`: each nonzero value is `∏ i, v(x_i)^(n_i)` (`hgen`) for exactly one `n ∈ ℤ^m` (`hinj`). Then the monomials `x^a` with `a ∈ {0, ..., p - 1}^m` are a graded `p`-basis of `E` for `v`. -/
theorem gradedPBasis_fractionRing [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP E p]
    (v : Valuation E Γ₀)
    (hgen : ∀ y : E, y ≠ 0 →
      ∃ n : σ → ℤ, v y = ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n i)
    (hinj : ∀ n n' : σ → ℤ, ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n i =
      ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n' i → n = n') :
    GradedPBasis v p fun a : σ → Fin p =>
      ∏ i, algebraMap (MvPolynomial σ k) E (X i) ^ (a i : ℕ) :=
  gradedPBasis_monomial v (algebraMap_X_ne_zero k σ E)
    (fun z => (existsUnique_sum_pow_mul_monomial_fractionRing k σ E z).exists) hgen hinj

omit [DecidableEq σ] [IsFractionRing (MvPolynomial σ k) E] in
/-- **The value of a polynomial for a monomial valuation.** Let `v` be a valuation of `E = k(x_1, ..., x_m)` that is trivial on `k`, with values `v(x_i)` that are independent (`hinj`). Then the value of a nonzero polynomial `f` is the value `∏ i, v(x_i)^(d_i)` of one of its monomials `x^d`. -/
theorem exists_valuation_algebraMap_eq_prod_zpow (v : Valuation E Γ₀)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k E c) = 1)
    (hinj : ∀ n n' : σ → ℤ, ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n i =
      ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n' i → n = n')
    {f : MvPolynomial σ k} (hf : f ≠ 0) :
    ∃ d : σ →₀ ℕ, v (algebraMap (MvPolynomial σ k) E f) =
      ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ (d i : ℤ) := by
  have hterm : ∀ d ∈ f.support,
      v (algebraMap (MvPolynomial σ k) E (monomial d (f.coeff d))) =
        ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ (d i : ℤ) := by
    intro d hd
    rw [monomial_eq, Finsupp.prod_pow, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, hk _ (mem_support_iff.mp hd), one_mul, map_prod,
      map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, zpow_natCast]
  have hdist : ∀ d ∈ f.support, ∀ d' ∈ f.support,
      v (algebraMap (MvPolynomial σ k) E (monomial d (f.coeff d))) =
        v (algebraMap (MvPolynomial σ k) E (monomial d' (f.coeff d'))) →
      v (algebraMap (MvPolynomial σ k) E (monomial d (f.coeff d))) ≠ 0 → d = d' := by
    intro d hd d' hd' h _
    rw [hterm d hd, hterm d' hd'] at h
    have h1 := hinj (fun i => (d i : ℤ)) (fun i => (d' i : ℤ)) h
    ext i
    exact_mod_cast congrFun h1 i
  have hs : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h => hf (support_eq_empty.mp h)
  obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup' hs
    fun d => v (algebraMap (MvPolynomial σ k) E (monomial d (f.coeff d)))
  refine ⟨d, ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [map_sum, valuation_sum_eq_sup' v hs hdist, hdeq, hterm d hd]

omit [DecidableEq σ] in
/-- **The value group of a monomial valuation.** Let `v` be a valuation of `E = k(x_1, ..., x_m)` that is trivial on `k`, with values `v(x_i)` that are independent (`hinj`). Then each nonzero value is a product `∏ i, v(x_i)^(n_i)` with `n ∈ ℤ^m`. So the value group is the free abelian group on the values `v(x_i)`. -/
theorem exists_valuation_eq_prod_zpow_fractionRing (v : Valuation E Γ₀)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k E c) = 1)
    (hinj : ∀ n n' : σ → ℤ, ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n i =
      ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n' i → n = n')
    (z : E) (hz : z ≠ 0) :
    ∃ n : σ → ℤ, v z = ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n i := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ k) z
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hz
    exact hz rfl
  obtain ⟨d, hd⟩ := exists_valuation_algebraMap_eq_prod_zpow k σ E v hk hinj ha
  obtain ⟨e, he⟩ := exists_valuation_algebraMap_eq_prod_zpow k σ E v hk hinj
    (nonZeroDivisors.ne_zero hb)
  refine ⟨fun i => (d i : ℤ) - e i, ?_⟩
  rw [map_div₀, hd, he, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => (zpow_sub₀ ?_ _ _).symm
  exact (Valuation.ne_zero_iff v).mpr (algebraMap_X_ne_zero k σ E i)

/-- **The graded `p`-basis of a rational function field with a monomial valuation** (Lemma A9.1 for `k(x)`). Let `k` be a perfect field of characteristic `p`, and let `v` be a valuation of `E = k(x_1, ..., x_m)` that is trivial on `k`, with values `v(x_i)` that are independent: `∏ i, v(x_i)^(n_i) = ∏ i, v(x_i)^(n'_i)` only for `n = n'`. Then the monomials `x^a` with `a ∈ {0, ..., p - 1}^m` are a graded `p`-basis of `E` for `v`. -/
theorem gradedPBasis_fractionRing_of_valuation_eq_one [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CharP E p] (v : Valuation E Γ₀) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k E c) = 1)
    (hinj : ∀ n n' : σ → ℤ, ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n i =
      ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n' i → n = n') :
    GradedPBasis v p fun a : σ → Fin p =>
      ∏ i, algebraMap (MvPolynomial σ k) E (X i) ^ (a i : ℕ) :=
  gradedPBasis_fractionRing k σ E v (exists_valuation_eq_prod_zpow_fractionRing k σ E v hk hinj)
    hinj

end MonomialValuation

section Henselization

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ}
variable (k σ : Type*) [Field k] [Fintype σ] [DecidableEq σ] (E : Type*) [Field E]
  [Algebra (MvPolynomial σ k) E] [IsFractionRing (MvPolynomial σ k) E] [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E]

/-- **The graded `p`-basis of an immediate separable extension of `k(x)`.** Let `k` be a perfect field of characteristic `p`, let `E = k(x_1, ..., x_m)` with a valuation `v` that is trivial on `k` and has independent values `v(x_i)`, and let `L` be an immediate extension of `E` that is separable algebraic over `E`. Then the monomials `x^a` with `a ∈ {0, ..., p - 1}^m` are a graded `p`-basis of `L` for `w`. The henselization of `E` is such an extension `L`. -/
theorem gradedPBasis_of_isSeparable_fractionRing [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [Algebra E L] [CharP L p] [Algebra.IsSeparable E L] (v : Valuation E Γ₀)
    (w : Valuation L Γ₀) (hL : ImmediateOver v w)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k E c) = 1)
    (hinj : ∀ n n' : σ → ℤ, ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n i =
      ∏ i, v (algebraMap (MvPolynomial σ k) E (X i)) ^ n' i → n = n') :
    GradedPBasis w p fun a : σ → Fin p =>
      algebraMap E L (∏ i, algebraMap (MvPolynomial σ k) E (X i) ^ (a i : ℕ)) := by
  have : CharP E p := (Algebra.charP_iff E L p).mpr inferInstance
  exact (gradedPBasis_fractionRing_of_valuation_eq_one k σ E v hk hinj).map_of_isSeparable hL

end Henselization

end Singularity
