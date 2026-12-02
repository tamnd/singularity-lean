/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2MonomialSection
import Singularity.Valuation.T1PBasisExists

/-!
# The `p`-basis of Target T2

This file is a step to Target T2 of the milestone HR2 (issue #580). It proves the hypothesis `Singularity.T2Assembly.PBasisExists p r` of `Singularity.T2Assembly.T2Hypotheses`. This is Proposition 3.55.7, part 1, of Volume 9 of the handbook in the setting of Section 5.4. Target T2 is not proved here: the other hypotheses of `Singularity.T2Assembly.T2Hypotheses` stay open.

## The statement

Let `(k, K, V)` be the data of Target T2. Let `x_1, ..., x_r ∈ K` have values `g_1, ..., g_r` that are independent modulo `p`. Then there is `t ∈ K` such that `x_1, ..., x_r, t` are algebraically independent over `k` and `K` is separable over `k(x, t)`.

## The proof

1. **Algebraic independence.** The values `g_i` are linearly independent over `ℤ` (`Singularity.T2MonomialSection.linearIndependent_of_charP`). So the value of a Laurent monomial `x^a` with `a ≠ 0` is not `1`, and the `x_i` are algebraically independent over `k` (`algebraicIndependent_of_isMonomialData`).
2. **The values modulo `p`.** Let `p` be prime. If `∏ v(x_i)^{d_i} = v(a)^p` with `0 ≤ d_i < p`, then `∑ d_i g_i = p v(a)`. So `p` divides each `d_i`, and each `d_i = 0` (`prod_valuation_pow_ne_pow`).
3. **The `p`-basis.** By Lemma 3.55.4 the set of the `x_i` is `p`-independent over `k` (`Singularity.T1PBasisExists.isPIndependent_image_of_valuation`). It extends to a `p`-basis `x_1, ..., x_r, t` of `K` over the perfect field `k`, and `K` is separable over `k(x, t)`. This is the proof of `Singularity.T1PBasisExists.pBasisExists_holds`.
4. **Characteristic zero.** If `p = 0`, then a transcendence basis that contains the `x_i` gives `t`.

## Main results

* `algebraicIndependent_of_isMonomialData`: the `x_i` are algebraically independent over `k`.
* `prod_valuation_pow_ne_pow`: the values of the monomials `x^d` with `0 ≤ d_i < p` and `d ≠ 0` are not `p`-th powers.
* `pBasisExists_holds`: the hypothesis `Singularity.T2Assembly.PBasisExists p r` holds.

## What is not proved

* The other hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Lemma 3.55.4, Lemma 3.55.6 and Proposition 3.55.7.
* The research notes on T2 and T3 (v2), stage T2.2.
-/

namespace Singularity

namespace T2PBasis

universe u

open T2Assembly T1PBasisExists T2MonomialSection

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K} {p r : ℕ}
  {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}

/-- The elements `x_i` of the monomial data are not zero. -/
theorem ne_zero_of_isMonomialData (hM : IsMonomialData p V g x) (i : Fin r) : x i ≠ 0 := by
  intro h
  have := hM.valuation_eq i
  rw [h, map_zero] at this
  exact (Units.ne_zero _) this.symm

/-- The product of the powers of the values is the value of the sum in the additive group of units. -/
theorem prod_valuation_zpow_eq (hM : IsMonomialData p V g x) (a : Fin r → ℤ) :
    ∏ i, V.valuation (x i) ^ a i =
      ((Additive.toMul (∑ i, a i • g i) : V.ValueGroupˣ) : V.ValueGroup) := by
  simp only [hM.valuation_eq, toMul_sum, toMul_zsmul, Units.coe_prod, Units.val_zpow_eq_zpow_val]

/-- **Algebraic independence** (Volume 9, Proposition 3.55.7 of the handbook, the first step). Let `k` have characteristic `p`, and let the values of `x_1, ..., x_r` be independent modulo `p`. Then the value of a Laurent monomial `x^a` with `a ≠ 0` is not `1`. -/
theorem eq_zero_of_valuation_laurentMonomial_eq_one (k : Type*) [Field k] [CharP k p]
    (hM : IsMonomialData p V g x) (a : Fin r → ℤ)
    (ha : V.valuation (laurentMonomial x a) = 1) : a = 0 := by
  rw [valuation_laurentMonomial, prod_valuation_zpow_eq hM] at ha
  have h0 : ∑ i, a i • g i = 0 := by
    apply Additive.toMul.injective
    rw [toMul_zero]
    exact Units.val_eq_one.mp ha
  funext i
  exact Fintype.linearIndependent_iff.mp (linearIndependent_of_charP k hM.independent) a h0 i

/-- **Algebraic independence** (Volume 9, Proposition 3.55.7 of the handbook). Let `k` have characteristic `p`, and let the values of `x_1, ..., x_r` be independent modulo `p`. Then the `x_i` are algebraically independent over `k`. -/
theorem algebraicIndependent_of_isMonomialData [CharP k p] [Algebra k V] [IsScalarTower k V K]
    (hM : IsMonomialData p V g x) : AlgebraicIndependent k x := by
  have hy : AlgebraicIndependent k (fun j : Empty => IsLocalRing.residue V (Empty.elim j : V)) :=
    algebraicIndependent_empty_type
  have := algebraicIndependent_sumElim_of_laurentMonomial (k := k) (V := V)
    (y := (Empty.elim : Empty → V)) (ne_zero_of_isMonomialData hM)
    (eq_zero_of_valuation_laurentMonomial_eq_one k hM) hy
  exact this.comp Sum.inl Sum.inl_injective

/-- **The values modulo `p`** (Volume 9, Lemma 3.55.6 of the handbook). Let the values `g_i` of `x_i` be independent modulo `p`. Let `0 ≤ d_i < p` with some `d_i ≠ 0`. Then `∏ v(x_i)^{d_i}` is not a `p`-th power `v(a)^p`. -/
theorem prod_valuation_pow_ne_pow (hM : IsMonomialData p V g x) (d : Fin r → Fin p)
    (hd : ∃ i, (d i : ℕ) ≠ 0) (a : K) :
    ∏ i, V.valuation (x i) ^ (d i : ℕ) ≠ V.valuation a ^ p := by
  obtain ⟨i, hi⟩ := hd
  intro h
  by_cases ha : a = 0
  · rw [ha, map_zero, zero_pow (Fin.pos (d i)).ne'] at h
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _
      ((Valuation.ne_zero_iff _).mpr (ne_zero_of_isMonomialData hM j))) h
  set u : V.ValueGroupˣ := Units.mk0 (V.valuation a) ((Valuation.ne_zero_iff _).mpr ha)
  have h1 : ∏ i, V.valuation (x i) ^ (((d i : ℕ) : ℤ)) =
      ((Additive.toMul ((p : ℤ) • Additive.ofMul u) : V.ValueGroupˣ) : V.ValueGroup) := by
    simp only [zpow_natCast, h, toMul_zsmul, toMul_ofMul, Units.val_pow_eq_pow_val,
      Units.val_mk0, u]
  rw [prod_valuation_zpow_eq hM] at h1
  have h2 : ∑ i, ((d i : ℕ) : ℤ) • g i = p • Additive.ofMul u := by
    rw [← natCast_zsmul]
    exact Additive.toMul.injective (Units.val_injective h1)
  obtain ⟨c, hc⟩ := hM.independent _ _ h2 i
  have hlt : ((d i : ℕ) : ℤ) < p := by exact_mod_cast (d i).isLt
  have hnn : (0 : ℤ) ≤ ((d i : ℕ) : ℤ) := Int.natCast_nonneg _
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg _
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · nlinarith
  · exact hi (by exact_mod_cast hc.trans (mul_zero _))
  · nlinarith

/-- **The `p`-basis** (Volume 9, Proposition 3.55.7, part 1 of the handbook). The hypothesis `Singularity.T2Assembly.PBasisExists p r` holds. In the setting of Target T2, let the values of `x_1, ..., x_r` be independent modulo `p`. Then there is `t ∈ K` such that `x_1, ..., x_r, t` are algebraically independent over `k` and `K` is separable over `k(x, t)`. -/
theorem pBasisExists_holds (p r : ℕ) : T2Assembly.PBasisExists.{u} p r := by
  intro k K _ _ _ _ _ V _ _ hT g x hM
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hT.isFunctionField
  have hind : AlgebraicIndependent k x := algebraicIndependent_of_isMonomialData hM
  have hinj : Function.Injective x := hind.injective
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · have := Fact.mk hp
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    classical
    have hx0 := ne_zero_of_isMonomialData hM
    have hxp := prod_pow_ne_pow_mul_prod_pow V.valuation
      (fun i => (Valuation.ne_zero_iff _).mpr (hx0 i)) (prod_valuation_pow_ne_pow hM)
    obtain ⟨B, hSB, hB, hcard⟩ := exists_isPBasis_superset_of_perfectField (k := k) hT.trdeg
      (isPIndependent_image_of_valuation (k := k) V.valuation hx0
        (fun e e' he c _ => hxp e e' he c) hinj)
    exact exists_option_elim_of_finset hinj hT.trdeg
      (fun i => hSB (Finset.mem_image_of_mem x (Finset.mem_univ i))) hcard
      (isSeparable_adjoin_of_isPBasis hB)
  · have : CharZero k := CharP.charP_to_charZero k
    obtain ⟨B, hsub, hcard, hsep⟩ := exists_finset_of_charZero hind hT.trdeg
    exact exists_option_elim_of_finset hinj hT.trdeg hsub hcard hsep

end T2PBasis

end Singularity
