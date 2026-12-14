/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Extension.EtaleGeneratorInertia
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The decomposition field as a finite substitute for the henselization

Volume 5, Lemma 1.3.3 of the handbook ([CP19, Lemma 4.3]) and the defect of Volume 3, Section 3.2 use the henselization `K₀^h` of a valued field. The library does not have the henselization. For a finite Galois extension the standard finite substitute is the decomposition field [ZS2, Chapter VI, Section 12], [EP05, Section 5.2]. Let `L/F` be a finite extension, let `W` be a valuation subring of `L`, let `D` be the decomposition group of `W` (the stabilizer of `W` in the group of `F`-automorphisms of `L`), and let `F^Z` be the fixed field of `D`. This file proves that `W ∩ F^Z` has only one extension to `L` and that the extension `W ∩ F^Z` of `W ∩ F` is immediate when `L/F` is Galois: `e = f = 1`.

(a) `W` is the only extension of `W ∩ F^Z` to `L`. More generally, for each subgroup `H` of the automorphism group, the group `H` acts transitively on the valuation subrings `W'` of `L` with `W' ∩ L^H = W ∩ L^H`. Assume that `σ W ≠ W'` for each `σ ∈ H`. The separation lemma `Singularity.exists_isIntegral_sub_one_of_ne` gives, for each `σ ∈ H`, an element `b_σ` that is integral over `A = W ∩ F`, with `b_σ` in the maximal ideal of `σ W` and `w'(b_σ - 1) < 1`. Let `y = 1 - ∏_σ b_σ` and let `N = ∏_{τ ∈ H} τ(y)`. Then `N ∈ L^H`, `w'(N) < 1` and `w(N) = 1`. This contradicts `W' ∩ L^H = W ∩ L^H`.

(b) The residue field of `W ∩ F^Z` is the residue field of `W ∩ F` (`f = 1`). Let `y ∈ F^Z` with `w(σ y) < γ` for each `σ ∉ D`. The roots of the minimal polynomial of `y` other than `y` are the conjugates `σ y` with `σ ∉ D`, so the sum of the roots is an element `c` of `F` with `w(c - y) < γ`. For `x ∈ F^Z ∩ W`, apply this to `z u x` and `z u` with `γ = 1`, where `z` is the element of `Singularity.exists_mem_fixedField_decompositionSubgroup` and `u` is the Kronecker element of `Singularity.exists_isIntegral_mul_eq_one_of_mem`.

(c) The value group of `W ∩ F^Z` is the value group of `W ∩ F` (`e = 1`). For `x ∈ F^Z`, there is an exponent `k` such that `y = x z^k` has `w(σ y) ≠ w(y)` for each `σ ∉ D`. A Newton polygon argument on the minimal polynomial of `y` gives two consecutive coefficients whose quotient has the value `w(y) = w(x)`.

In the handbook, the transitivity of (a) is Theorem 3.4.4 of Volume 3, Section 3.4 (for finite degree), the Newton polygon step of (c) is Lemma 3.4.7, and (a), (b) and (c) are parts 1, 2 and 3 of Theorem 3.4.8.

## Main results

* `Singularity.exists_mem_smul_eq_of_comap_fixedField_eq`: a subgroup `H` acts transitively on the extensions to `L` of a valuation subring of `L^H`.
* `Singularity.eq_of_comap_decompositionField_eq`: `W` is the only extension of `W ∩ F^Z` to `L`.
* `Singularity.valuation_sum_powersetCard_prod_eq`: the dominant term of an elementary symmetric function, the Newton polygon argument.
* `Singularity.valuation_algebraMap_neg_nextCoeff_sub_lt`: the sum of the conjugates of an element `y` of `F^Z` approximates `y` when the other conjugates are small.
* `Singularity.exists_valuation_sub_lt_one_of_mem_decompositionField`: each element of `F^Z ∩ W` is congruent modulo the maximal ideal of `W` to an element of `W ∩ F`, so `f(W ∩ F^Z | W ∩ F) = 1`.
* `Singularity.exists_valuation_algebraMap_eq_of_mem_decompositionField`: each element of `F^Z` has the value of an element of `F`, so `e(W ∩ F^Z | W ∩ F) = 1`.

## What is not proved

The degree formula `[L : F^Z] = e f d` for `W` over `W ∩ F^Z`, the defect `d`, the number `[G : D]` of extensions of `W ∩ F` to `L`, and the identification of `F^Z` with the henselization of `W ∩ F` inside `L` are not proved. So the passage from the hypotheses `e = d = 1` of Volume 5, Lemma 1.3.3 to its Galois form is still not in the library.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
* [EP05] A. J. Engler and A. Prestel, *Valued Fields*, Springer (2005).
* [ZS2] O. Zariski and P. Samuel, *Commutative Algebra*, Volume II, Chapter VI, Section 12.
-/

open IntermediateField Polynomial
open scoped Pointwise

namespace Singularity

section Transitive

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- **Transitivity over a fixed field.** Let `H` be a group of `F`-automorphisms of `L` and let `W, W'` be valuation subrings of `L` with the same intersection with the fixed field `L^H`. Then `σ W = W'` for an element `σ` of `H`. -/
theorem exists_mem_smul_eq_of_comap_fixedField_eq (H : Subgroup (L ≃ₐ[F] L))
    {W W' : ValuationSubring L}
    (h : W'.comap (algebraMap (fixedField H) L) = W.comap (algebraMap (fixedField H) L)) :
    ∃ σ ∈ H, σ • W = W' := by
  classical
  set A := W.comap (algebraMap F L) with hA
  letI : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hW'A : W'.comap (algebraMap F L) = A := by
    rw [hA, IsScalarTower.algebraMap_eq F (fixedField H) L, ← ValuationSubring.comap_comap,
      ← ValuationSubring.comap_comap, h]
  have hWA : W.comap (algebraMap F L) = A := rfl
  have hcomap : ∀ σ : L ≃ₐ[F] L, (σ • W).comap (algebraMap F L) = A := fun σ =>
    comap_pointwise_smul σ W
  by_contra hne
  push Not at hne
  -- The elements `b σ`.
  have hb : ∀ σ : H, ∃ b : L, IsIntegral A b ∧ ((σ : L ≃ₐ[F] L) • W).valuation b < 1 ∧
      W'.valuation (b - 1) < 1 := by
    intro σ
    obtain ⟨a, ha, ha1, ha2⟩ :=
      exists_isIntegral_sub_one_of_ne (hcomap σ) hW'A (hne σ σ.2)
    refine ⟨1 - a, isIntegral_one.sub ha, ?_, ?_⟩
    · have e : (1 : L) - a = -(a - 1) := by ring
      rw [e, Valuation.map_neg]
      exact ha1
    · have e : (1 : L) - a - 1 = -a := by ring
      rw [e, Valuation.map_neg]
      exact ha2
  choose b hbi hb1 hb2 using hb
  -- The element `y`.
  set y := 1 - ∏ σ, b σ with hy
  have hyi : IsIntegral A y := isIntegral_one.sub (IsIntegral.prod _ fun σ _ => hbi σ)
  have hyW' : W'.valuation y < 1 := by
    have h1 := valuation_prod_sub_one_lt_one W' Finset.univ b fun σ _ => hb2 σ
    have e : y = -(∏ σ, b σ - 1) := by rw [hy]; ring
    rw [e, Valuation.map_neg]
    exact h1
  have hyσ : ∀ σ : H, ((σ : L ≃ₐ[F] L) • W).valuation y = 1 := by
    intro σ
    have hlt : ((σ : L ≃ₐ[F] L) • W).valuation (-∏ τ, b τ) < 1 := by
      rw [Valuation.map_neg, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ σ), map_mul]
      have hrest : ∏ τ ∈ Finset.univ.erase σ, b τ ∈ (σ : L ≃ₐ[F] L) • W :=
        prod_mem fun τ _ => mem_of_isIntegral (hcomap σ) (hbi τ)
      exact lt_of_le_of_lt (mul_le_of_le_one_right'
        ((((σ : L ≃ₐ[F] L) • W).valuation_le_one_iff _).2 hrest)) (hb1 σ)
    have e : y = 1 + -∏ τ, b τ := by rw [hy]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  -- The norm `N` of `y`.
  have hτi : ∀ τ : L ≃ₐ[F] L, IsIntegral A (τ y) := fun τ =>
    hyi.map ((τ : L →ₐ[F] L).restrictScalars A)
  set N := ∏ τ : H, (τ : L ≃ₐ[F] L) y with hN
  have hNH : N ∈ fixedField H := by
    rw [mem_fixedField_iff]
    intro σ hσ
    rw [hN, map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft ⟨σ, hσ⟩) _ _ fun _ => rfl
  have hNW' : W'.valuation N < 1 := by
    rw [hN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : H)), map_mul]
    have hrest : ∏ τ ∈ Finset.univ.erase (1 : H), (τ : L ≃ₐ[F] L) y ∈ W' :=
      prod_mem fun τ _ => mem_of_isIntegral hW'A (hτi τ)
    have e1 : ((1 : H) : L ≃ₐ[F] L) y = y := rfl
    rw [e1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W'.valuation_le_one_iff _).2 hrest)) hyW'
  have hNW : W.valuation N = 1 := by
    rw [hN, map_prod]
    refine Finset.prod_eq_one fun τ _ => ?_
    refine le_antisymm ((W.valuation_le_one_iff _).2 (mem_of_isIntegral hWA (hτi τ))) ?_
    refine not_lt.1 fun hlt => ?_
    rw [← valuation_inv_smul_lt_one_iff] at hlt
    have h1 := hyσ τ⁻¹
    rw [Subgroup.coe_inv] at h1
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  -- The contradiction.
  have e1 := valuation_comap_lt_one_iff W' (algebraMap (fixedField H) L) ⟨N, hNH⟩
  rw [h, valuation_comap_lt_one_iff] at e1
  have e2 : algebraMap (fixedField H) L ⟨N, hNH⟩ = N := rfl
  rw [e2, hNW] at e1
  exact lt_irrefl _ (e1.2 hNW')

/-- **Uniqueness of the extension over the decomposition field.** Let `W` be a valuation subring of `L` and let `F^Z` be the fixed field of its decomposition group. Then `W` is the only valuation subring `W'` of `L` with `W' ∩ F^Z = W ∩ F^Z`. -/
theorem eq_of_comap_decompositionField_eq {W W' : ValuationSubring L}
    (h : W'.comap (algebraMap (fixedField (W.decompositionSubgroup F)) L) =
      W.comap (algebraMap (fixedField (W.decompositionSubgroup F)) L)) : W' = W := by
  obtain ⟨σ, hσ, rfl⟩ := exists_mem_smul_eq_of_comap_fixedField_eq _ h
  exact MulAction.mem_stabilizer_iff.1 hσ

end Transitive

section Newton

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]

/-- **The dominant term of an elementary symmetric function.** Let `v` be a valuation on `L`, let `S` be a finite subset of `L`, and let `T ⊆ S` such that each element of `T` has a larger value than each element of `S \ T`. Then the elementary symmetric function of degree `|T|` of the elements of `S` has the value of `∏_{t ∈ T} t`: the product `∏ T` has a larger value than each other product of `|T|` elements of `S`. This is the Newton polygon argument for the roots of a polynomial. -/
theorem valuation_sum_powersetCard_prod_eq (v : Valuation L Γ₀) {S T : Finset L} (hTS : T ⊆ S)
    (hlt : ∀ t ∈ T, ∀ s ∈ S, s ∉ T → v s < v t) :
    v (∑ U ∈ S.powersetCard T.card, ∏ i ∈ U, i) = v (∏ i ∈ T, i) := by
  classical
  refine Valuation.map_sum_eq_of_lt v (Finset.mem_powersetCard.2 ⟨hTS, rfl⟩) fun U hU => ?_
  show v (∏ i ∈ U, i) < v (∏ i ∈ T, i)
  obtain ⟨hU, hUT⟩ := Finset.mem_sdiff.1 hU
  obtain ⟨hUS, hUc⟩ := Finset.mem_powersetCard.1 hU
  have hne : U ≠ T := fun h => hUT (Finset.mem_singleton.2 h)
  have hUT' : ¬ U ⊆ T := fun h => hne (Finset.eq_of_subset_of_card_le h hUc.symm.le)
  obtain ⟨s₀, hs₀⟩ := Finset.sdiff_nonempty.2 hUT'
  obtain ⟨hs₀U, hs₀T⟩ := Finset.mem_sdiff.1 hs₀
  have hcard : (U \ T).card = (T \ U).card := by
    have h1 := Finset.card_sdiff_add_card_inter U T
    have h2 := Finset.card_sdiff_add_card_inter T U
    rw [Finset.inter_comm] at h2
    omega
  have hTU : (T \ U).Nonempty := by
    rw [← Finset.card_pos, ← hcard, Finset.card_pos]
    exact ⟨s₀, hs₀⟩
  obtain ⟨t₀, ht₀, hmin⟩ := (T \ U).exists_min_image (fun i => v i) hTU
  have ht₀T : t₀ ∈ T := (Finset.mem_sdiff.1 ht₀).1
  have hpos : ∀ t ∈ T, 0 < v t := fun t ht =>
    lt_of_le_of_lt zero_le (hlt t ht s₀ (hUS hs₀U) hs₀T)
  -- The product over `U \ T` is small.
  have hsmall : v (∏ i ∈ U \ T, i) < v t₀ ^ (U \ T).card := by
    rw [map_prod, ← Finset.prod_erase_mul _ _ hs₀, ← Finset.card_erase_add_one hs₀, pow_succ]
    have hrest : ∏ i ∈ (U \ T).erase s₀, v i ≤ v t₀ ^ ((U \ T).erase s₀).card := by
      refine Finset.prod_le_pow_card _ _ _ fun i hi => ?_
      obtain ⟨hiU, hiT⟩ := Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hi)
      exact (hlt t₀ ht₀T i (hUS hiU) hiT).le
    calc (∏ i ∈ (U \ T).erase s₀, v i) * v s₀
        ≤ v t₀ ^ ((U \ T).erase s₀).card * v s₀ := by gcongr
      _ < v t₀ ^ ((U \ T).erase s₀).card * v t₀ :=
        mul_lt_mul_of_pos_left (hlt t₀ ht₀T s₀ (hUS hs₀U) hs₀T) (pow_pos (hpos t₀ ht₀T) _)
  -- The product over `T \ U` is large.
  have hbig : v t₀ ^ (T \ U).card ≤ v (∏ i ∈ T \ U, i) := by
    rw [map_prod]
    exact Finset.pow_card_le_prod _ _ _ fun i hi => hmin i hi
  have hinter : 0 < v (∏ i ∈ U ∩ T, i) := by
    rw [map_prod]
    refine lt_of_le_of_ne zero_le (Ne.symm ?_)
    rw [Finset.prod_ne_zero_iff]
    exact fun i hi => (hpos i (Finset.mem_inter.1 hi).2).ne'
  have e1 : ∏ i ∈ U, i = (∏ i ∈ U ∩ T, i) * ∏ i ∈ U \ T, i :=
    (Finset.prod_inter_mul_prod_sdiff U T _).symm
  have e2 : ∏ i ∈ T, i = (∏ i ∈ U ∩ T, i) * ∏ i ∈ T \ U, i := by
    rw [Finset.inter_comm]
    exact (Finset.prod_inter_mul_prod_sdiff T U _).symm
  rw [e1, e2, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ hinter
  calc v (∏ i ∈ U \ T, i) < v t₀ ^ (U \ T).card := hsmall
    _ = v t₀ ^ (T \ U).card := by rw [hcard]
    _ ≤ v (∏ i ∈ T \ U, i) := hbig

end Newton

section Residue

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] in
/-- **The sum of the conjugates.** Let `L/F` be a finite Galois extension, let `W` be a valuation subring of `L`, and let `y` be an element of the decomposition field of `W`. Assume that `w(σ y) < γ` for each `σ` outside the decomposition group, where `γ ≠ 0`. Then the sum `c = -a_{n-1}` of the roots of the minimal polynomial `X^n + a_{n-1} X^(n-1) + ...` of `y` satisfies `w(c - y) < γ`, because the roots other than `y` are the elements `σ y` with `σ` outside the decomposition group. -/
theorem valuation_algebraMap_neg_nextCoeff_sub_lt {W : ValuationSubring L} {y : L}
    (hyD : y ∈ fixedField (W.decompositionSubgroup F)) {γ : W.ValueGroup} (hγ : γ ≠ 0)
    (hσ : ∀ σ : L ≃ₐ[F] L, σ ∉ W.decompositionSubgroup F → W.valuation (σ y) < γ) :
    W.valuation (algebraMap F L (-(minpoly F y).nextCoeff) - y) < γ := by
  classical
  have hyint : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  set Q := (minpoly F y).map (algebraMap F L) with hQ
  have hQs : Q.Splits := Normal.splits inferInstance y
  have hQm : Q.Monic := (minpoly.monic hyint).map _
  have hQ0 : Q ≠ 0 := hQm.ne_zero
  have hyQ : y ∈ Q.roots := by
    rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap, minpoly.aeval]
  have hnd : Q.roots.Nodup :=
    (nodup_aroots_iff_of_splits (minpoly.ne_zero hyint) hQs).2
      (Algebra.IsSeparable.isSeparable F y)
  have hsum : algebraMap F L (-(minpoly F y).nextCoeff) = Q.roots.sum := by
    rw [map_neg, ← nextCoeff_map (algebraMap F L).injective, ← hQ,
      hQs.nextCoeff_eq_neg_sum_roots_of_monic hQm, neg_neg]
  have key : ∀ s : Multiset L, (∀ b ∈ s, W.valuation b < γ) → W.valuation s.sum < γ := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      rw [Multiset.sum_zero, map_zero]
      exact lt_of_le_of_ne zero_le (Ne.symm hγ)
    | cons a s ih =>
      intro hs
      rw [Multiset.sum_cons]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (hs a (Multiset.mem_cons_self a s))
        (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)))
  rw [hsum, ← Multiset.sum_erase hyQ, add_sub_cancel_left]
  refine key _ fun b hb => ?_
  obtain ⟨hby, hbQ⟩ := hnd.mem_erase_iff.1 hb
  have hb0 : aeval b (minpoly F y) = 0 := by
    rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap] at hbQ
    exact hbQ
  obtain ⟨σ, hσb⟩ := (isConjRoot_of_aeval_eq_zero hyint hb0).symm.exists_algEquiv
  have hσD : σ ∉ W.decompositionSubgroup F := fun hD =>
    hby (by rw [← hσb]; exact (mem_fixedField_iff _ _).1 hyD σ hD)
  rw [← hσb]
  exact hσ σ hσD

/-- **The residue field of the decomposition field** (`f = 1`). Let `L/F` be a finite Galois extension, let `W` be a valuation subring of `L`, and let `F^Z` be the fixed field of the decomposition group of `W`. Each element `x` of `F^Z ∩ W` is congruent modulo the maximal ideal of `W` to an element `c` of `W ∩ F`. So the residue field of `W ∩ F^Z` is the residue field of `W ∩ F`. -/
theorem exists_valuation_sub_lt_one_of_mem_decompositionField {W : ValuationSubring L} {x : L}
    (hxD : x ∈ fixedField (W.decompositionSubgroup F)) (hx : x ∈ W) :
    ∃ c : F, algebraMap F L c ∈ W ∧ W.valuation (x - algebraMap F L c) < 1 := by
  classical
  set A := W.comap (algebraMap F L) with hA
  letI : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hWA : W.comap (algebraMap F L) = A := rfl
  have hmap : ∀ (σ : L ≃ₐ[F] L) {t : L}, IsIntegral A t → IsIntegral A (σ t) := fun σ _ ht =>
    ht.map ((σ : L →ₐ[F] L).restrictScalars A)
  obtain ⟨u, huD, hui, huxi, hu1⟩ := exists_isIntegral_mul_eq_one_of_mem hWA _ hxD hx
  obtain ⟨z, hzD, -, hz1, hzσ⟩ := exists_mem_fixedField_decompositionSubgroup (K := F) W
  have hzv : W.valuation z = 1 := by
    have : z = (z - 1) + 1 := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  -- The approximation of `z t` for an integral element `t` of `F^Z`.
  have hlem : ∀ t : L, t ∈ fixedField (W.decompositionSubgroup F) → IsIntegral A t →
      ∃ c : F, algebraMap F L c ∈ W ∧ W.valuation (algebraMap F L c - z * t) < 1 := by
    intro t htD hti
    have h := valuation_algebraMap_neg_nextCoeff_sub_lt (mul_mem hzD htD) one_ne_zero
      fun σ hσ => by
        rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2
          (mem_of_isIntegral hWA (hmap σ hti)))) (hzσ σ hσ)
    refine ⟨_, ?_, h⟩
    have e : algebraMap F L (-(minpoly F (z * t)).nextCoeff) =
        (algebraMap F L (-(minpoly F (z * t)).nextCoeff) - z * t) + z * t := by ring
    rw [e]
    exact add_mem ((W.valuation_le_one_iff _).1 h.le)
      (mul_mem ((W.valuation_le_one_iff _).1 hzv.le) (mem_of_isIntegral hWA hti))
  obtain ⟨c₁, hc₁W, hc₁⟩ := hlem (u * x) (mul_mem huD hxD) huxi
  obtain ⟨c₂, -, hc₂⟩ := hlem u huD hui
  have hzu : W.valuation (z * u) = 1 := by rw [map_mul, hzv, hu1, one_mul]
  have ha₂ : W.valuation (algebraMap F L c₂) = 1 := by
    have e : algebraMap F L c₂ = (algebraMap F L c₂ - z * u) + z * u := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [hzu]), hzu]
  have ha₂0 : algebraMap F L c₂ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at ha₂
    exact zero_ne_one ha₂
  have hdiv : W.valuation (algebraMap F L c₁ / algebraMap F L c₂) ≤ 1 := by
    rw [map_div₀, ha₂, div_one]
    exact (W.valuation_le_one_iff _).2 hc₁W
  refine ⟨c₁ / c₂, ?_, ?_⟩
  · rw [map_div₀]
    exact (W.valuation_le_one_iff _).1 hdiv
  · rw [map_div₀]
    have e : z * u * (x - algebraMap F L c₁ / algebraMap F L c₂) =
        -(algebraMap F L c₁ - z * (u * x)) +
          algebraMap F L c₁ / algebraMap F L c₂ * (algebraMap F L c₂ - z * u) := by
      linear_combination (-1 : L) * div_mul_cancel₀ (algebraMap F L c₁) ha₂0
    have hlhs : W.valuation (z * u * (x - algebraMap F L c₁ / algebraMap F L c₂)) < 1 := by
      rw [e]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [Valuation.map_neg]
        exact hc₁
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hdiv) hc₂
    rwa [map_mul, hzu, one_mul] at hlhs

/-- **The value group of the decomposition field** (`e = 1`). Let `L/F` be a finite Galois extension, let `W` be a valuation subring of `L`, and let `F^Z` be the fixed field of the decomposition group `D` of `W`. Each element `x` of `F^Z` has the value of an element of `F`. So the value group of `W ∩ F^Z` is the value group of `W ∩ F`.

Let `z` be the element of `Singularity.exists_mem_fixedField_decompositionSubgroup`. For each `σ ∉ D` the values `w(σ x) w(σ z)^k` are distinct for distinct `k`, so there is `k ≤ |G|` such that `y = x z^k` has `w(σ y) ≠ w(y)` for each `σ ∉ D`. Let `T` be the set of the roots of the minimal polynomial of `y` with value larger than `w(y)`. By `Singularity.valuation_sum_powersetCard_prod_eq`, the elementary symmetric functions of degrees `|T|` and `|T| + 1` of the roots have the values of `∏ T` and `y ∏ T`. These functions are the coefficients of the minimal polynomial up to sign, so their quotient is an element of `F` with value `w(y) = w(x)`. -/
theorem exists_valuation_algebraMap_eq_of_mem_decompositionField {W : ValuationSubring L}
    {x : L} (hxD : x ∈ fixedField (W.decompositionSubgroup F)) :
    ∃ c : F, W.valuation (algebraMap F L c) = W.valuation x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  obtain ⟨z, hzD, -, hz1, hzσ⟩ := exists_mem_fixedField_decompositionSubgroup (K := F) W
  have hzv : W.valuation z = 1 := by
    have : z = (z - 1) + 1 := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hz0 : ∀ σ : L ≃ₐ[F] L, W.valuation (σ z) ≠ 0 := by
    intro σ h0
    rw [Valuation.zero_iff, map_eq_zero_iff σ σ.injective] at h0
    rw [h0, map_zero] at hzv
    exact zero_ne_one hzv
  have hx0' : ∀ σ : L ≃ₐ[F] L, W.valuation (σ x) ≠ 0 := fun σ h0 => hx0 (by
    rwa [Valuation.zero_iff, map_eq_zero_iff σ σ.injective] at h0)
  -- The exponent `k`.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ σ : L ≃ₐ[F] L, σ ∉ W.decompositionSubgroup F →
      W.valuation (σ x) * W.valuation (σ z) ^ k ≠ W.valuation x := by
    by_contra hcon
    push Not at hcon
    choose g hgD hg using fun i : Fin (Fintype.card (L ≃ₐ[F] L) + 1) => hcon i
    have hinj : Function.Injective g := by
      intro i j hij
      have h1 := hg i
      have h2 := hg j
      rw [hij, ← h2] at h1
      have h3 := mul_left_cancel₀ (hx0' (g j)) h1
      exact Fin.ext ((pow_right_strictAnti₀ (lt_of_le_of_ne zero_le (hz0 (g j)).symm)
        (hzσ (g j) (hgD j))).injective h3)
    have := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_fin] at this
    omega
  -- The element `y = x z^k`.
  set y := x * z ^ k with hy
  have hyD : y ∈ fixedField (W.decompositionSubgroup F) := mul_mem hxD (pow_mem hzD k)
  have hyv : W.valuation y = W.valuation x := by
    rw [hy, map_mul, map_pow, hzv, one_pow, mul_one]
  have hσy : ∀ σ : L ≃ₐ[F] L, σ ∉ W.decompositionSubgroup F →
      W.valuation (σ y) ≠ W.valuation y := by
    intro σ hσ
    rw [hyv, hy, map_mul, map_pow, map_mul, map_pow]
    exact hk σ hσ
  -- The roots of the minimal polynomial of `y`.
  have hyint : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  set Q := (minpoly F y).map (algebraMap F L) with hQ
  have hQs : Q.Splits := Normal.splits inferInstance y
  have hQm : Q.Monic := (minpoly.monic hyint).map _
  have hQ0 : Q ≠ 0 := hQm.ne_zero
  have hnd : Q.roots.Nodup :=
    (nodup_aroots_iff_of_splits (minpoly.ne_zero hyint) hQs).2
      (Algebra.IsSeparable.isSeparable F y)
  have hroot : ∀ r ∈ Q.roots, r ≠ y → W.valuation r ≠ W.valuation y := by
    intro r hr hry
    have hr0 : aeval r (minpoly F y) = 0 := by
      rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap] at hr
      exact hr
    obtain ⟨σ, hσr⟩ := (isConjRoot_of_aeval_eq_zero hyint hr0).symm.exists_algEquiv
    have hσD : σ ∉ W.decompositionSubgroup F := fun hD =>
      hry (by rw [← hσr]; exact (mem_fixedField_iff _ _).1 hyD σ hD)
    rw [← hσr]
    exact hσy σ hσD
  set S := Q.roots.toFinset with hS
  have hSval : S.val = Q.roots := by
    rw [hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hyS : y ∈ S := Multiset.mem_toFinset.2 (by
    rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap, minpoly.aeval])
  -- The roots of larger value.
  set T := S.filter (fun r => W.valuation y < W.valuation r) with hT
  have hyT : y ∉ T := fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hT'S : insert y T ⊆ S := Finset.insert_subset hyS hTS
  have hN1 := valuation_sum_powersetCard_prod_eq W.valuation hTS fun t ht s hs hsT => by
    have h2 : ¬ W.valuation y < W.valuation s := fun h => hsT (Finset.mem_filter.2 ⟨hs, h⟩)
    exact lt_of_le_of_lt (not_lt.1 h2) (Finset.mem_filter.1 ht).2
  have hN2 := valuation_sum_powersetCard_prod_eq W.valuation hT'S fun t ht s hs hsT => by
    have hsy : s ≠ y := fun h => hsT (by rw [h]; exact Finset.mem_insert_self y T)
    have h2 : ¬ W.valuation y < W.valuation s := fun h =>
      hsT (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hs, h⟩))
    have h3 : W.valuation s < W.valuation y :=
      lt_of_le_of_ne (not_lt.1 h2) (hroot s (Multiset.mem_toFinset.1 hs) hsy)
    rcases Finset.mem_insert.1 ht with h | h
    · rw [h]
      exact h3
    · exact h3.trans (Finset.mem_filter.1 h).2
  rw [Finset.card_insert_of_notMem hyT] at hN2
  -- The coefficients of the minimal polynomial.
  have hcoeff : ∀ m ≤ S.card,
      Q.coeff (S.card - m) = (-1) ^ m * ∑ U ∈ S.powersetCard m, ∏ i ∈ U, i := by
    intro m hm
    have hcardS : Multiset.card Q.roots = S.card := by
      show Multiset.card Q.roots = Multiset.card S.val
      rw [hSval]
    have h := Multiset.prod_X_sub_C_coeff Q.roots (k := S.card - m) (by rw [hcardS]; omega)
    rw [← hQs.eq_prod_roots_of_monic hQm, hcardS, Nat.sub_sub_self hm] at h
    have he := Finset.esymm_map_val (fun i : L => i) S m
    rw [Multiset.map_id'] at he
    rw [h, ← hSval, he]
  have hv : ∀ m ≤ S.card, W.valuation (algebraMap F L ((minpoly F y).coeff (S.card - m))) =
      W.valuation (∑ U ∈ S.powersetCard m, ∏ i ∈ U, i) := by
    intro m hm
    rw [← coeff_map, ← hQ, hcoeff m hm, map_mul, map_pow, Valuation.map_neg, map_one, one_pow,
      one_mul]
  have hTc : T.card + 1 ≤ S.card := by
    have := Finset.card_le_card hT'S
    rwa [Finset.card_insert_of_notMem hyT] at this
  have hPT : W.valuation (∏ i ∈ T, i) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    exact fun i hi => (lt_of_le_of_lt zero_le (Finset.mem_filter.1 hi).2).ne'
  refine ⟨(minpoly F y).coeff (S.card - (T.card + 1)) / (minpoly F y).coeff (S.card - T.card), ?_⟩
  rw [map_div₀, map_div₀, hv _ hTc, hv T.card (by omega), hN1, hN2, Finset.prod_insert hyT,
    map_mul, mul_div_cancel_right₀ _ hPT, hyv]

end Residue

end Singularity
