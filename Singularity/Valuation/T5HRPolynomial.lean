/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Assembly
import Singularity.Valuation.T5SettingSRoot
import Singularity.Valuation.T9ApproximationType
import Singularity.Valuation.T9Henselization
import Singularity.Valuation.T1DistanceLink

/-!
# Polynomial approximations and dominant indices at the second level

This file is part of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR. It proves the boxes H4 and H5 of the plan: Lemma 4.2.29 (approximation by polynomials) and Lemma 4.2.27 (the dominant indices are powers of `p`) of Volume 9 of the handbook, at the second level.

Let `(x, t₁, t₂)` be the data of Part T5-R (`Singularity.IsRationalSecondLevel`), let `E₁ = k(x, t₁)`, and let the approximation type of `t₂` over `E₁` be transcendental. Let `Ω` be an algebraically closed field that is algebraic over `F`, with a valuation ring `W` over `V` of rank one. Let `E₁'` be the image of `E₁` in `Ω` (`Singularity.T5Assembly.baseIn`), let `N₁ = h(E₁')` and `N₂ = h(F)` be the henselizations in `Ω`, and let `T` be the image of `t₂` in `Ω`. The values are in multiplicative notation: a smaller value means that the element is nearer to `0`.

1. **The sequence over `N₁`.** Box B2 gives a pseudo Cauchy sequence `c` in `E₁` of transcendental type with the limit `t₂` (`Singularity.T5Bridge.exists_isTranscendentalType_secondLevel`). The embedding `F → Ω` keeps the values, so `T` is a limit of the image of `c` in `E₁'` (`exists_isTranscendentalPseudoLimit_baseIn`). The field `E₁'` is dense in `N₁` in rank one (Lemma 4.5.1), so the sequence stays of transcendental type over `N₁` (`exists_isTranscendentalPseudoLimit_henselization`, Lemma 3.58.5, part 3).
2. **A quotient is near a polynomial** (box H4, Lemma 4.2.29). Let `t` be a limit of a pseudo Cauchy sequence in `K` of transcendental type, and let `Q ≠ 0` be a polynomial over `K`. By Kaplansky's lemma there is `d ∈ K` with `v(d - Q(t)) < v(d)` (`exists_valuation_sub_aeval_lt`). With `ε = 1 - Q(t) / d` and `g = P d⁻¹ ∑_{i < n} (1 - d⁻¹ Q) ^ i`, we have `P(t) / Q(t) - g(t) = (P(t) / Q(t)) ε ^ n`, and this is as small as necessary because the value group is archimedean (`exists_valuation_div_sub_aeval_lt_of_sub_lt` and `exists_valuation_div_sub_aeval_lt`). So each limit of elements of `K(t)` is a limit of polynomials in `t` (`exists_valuation_sub_aeval_lt_of_isValuationLimit`).
3. **Box H4 at the second level** (Lemma 9.6.9 of Part 9). The field `F` is dense in `N₂` in rank one, and `F = E₁(t₂)`. So each `u ∈ N₂` is a limit of polynomials in `T` over `E₁'` (`exists_valuation_sub_aeval_lt_baseIn`), and so over `N₁` (`exists_valuation_sub_aeval_lt_henselization`). With Hensel's lemma in `N₂` (Lemma 4.2.19), each Artin-Schreier class of `N₂` has a representative `f(T)` with `f ∈ N₁[X]` (`exists_sub_pow_sub_self_eq_aeval`).
4. **Box H5 at the second level** (Lemma 4.2.27). The lemmas of `Singularity.TranscendentalDistance` and `Singularity.Valuation.T1DistanceLink` hold for each limit of a pseudo Cauchy sequence of transcendental type, over each field of characteristic `p`. Step 1 gives one over `N₁`. Let `h ∈ N₁[X]`, and let `j = p ^ e j'` with `p ∤ j'`, `j' > 1` and `h_j ≠ 0`. Then `h_{p ^ e} ≠ 0`, because `(h_{p ^ e})_{j - p ^ e} = C(j, p ^ e) h_j` and `p ∤ C(j, p ^ e)` by the theorem of Lucas. The term of index `j` is smaller than the term of index `p ^ e` near the endpoint (`hasseDeriv_pow_ne_zero_and_lt`), and at each lower bound of the distance (`endpointWeight_lt`). So the set `M(h)` contains only powers of `p` (`exists_eq_pow_of_isMin`), and near the endpoint the dominant index is a power of `p` (`exists_pow_dominant_index`).

## Main results

* `exists_valuation_div_sub_aeval_lt_of_sub_lt`, `exists_valuation_sub_aeval_lt`, `exists_valuation_div_sub_aeval_lt` and `exists_valuation_sub_aeval_lt_of_isValuationLimit`: Lemma 4.2.29 for a limit of transcendental type over any field.
* `isTranscendentalPseudoLimit_of_comap_equiv` and `isTranscendentalPseudoLimit_equiv`: a limit of transcendental type moves along a valued isomorphism of the bases.
* `exists_isTranscendentalPseudoLimit_baseIn` and `exists_isTranscendentalPseudoLimit_henselization`: the sequence of transcendental type over `E₁'` and over `N₁`.
* `exists_valuation_sub_aeval_lt_baseIn`, `exists_valuation_sub_aeval_lt_henselization` and `exists_sub_pow_sub_self_eq_aeval`: box H4 (Lemma 9.6.9 of Part 9).
* `hasseDeriv_pow_ne_zero_and_lt`, `endpointWeight_lt`, `exists_eq_pow_of_isMin` and `exists_pow_dominant_index`: box H5.

## The choices

* The plan states H4 with polynomials over `N₁`. The file also proves the stronger form with polynomials over `E₁'`, because Kaplansky's lemma is applied over the field of the sequence. A polynomial over `E₁'` is a polynomial over `N₁` by the inclusion `E₁' ⊆ N₁`.
* The precision is a value `v(y)` with `y ≠ 0`. In additive notation this is a real number `Λ` of the handbook.
* The hypothesis "of transcendental type" is the negation of `Singularity.IsAlgebraicApproximationType` over `E₁`, as in box B2. With the data of Part T5-R this is the transcendental approximation type (`Singularity.T5Bridge.hasTranscendentalApproximationType_secondLevel`).
* In box H5 the near endpoint form is the form of Lemma 4.2.26 with `δ = v(T - a)` for each `a ∈ N₁` near `T`. The form with a lower bound `ℓ` of the distance, `endpointWeight_lt`, is the form with `δ = λ₂` in additive notation.

## What is not proved

* Target T5 is not proved. The file proves the boxes H4 and H5 only.
* The dominant index at the second level (Proposition 9.6.10 and Question 9.6.11 of Part 9) is not treated.

## References

* The handbook, Volume 9, Lemmas 4.2.19, 4.2.26, 4.2.27 and 4.2.29, Lemma 4.5.1, Lemma 3.58.3 (Kaplansky) and Lemma 3.58.5.
* The handbook, Part 9, Section 9.6 (Lemma 9.6.9, the density of `N₁[t₂]`).
* The plan of Target T5 (issue #678), boxes H4 and H5.
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5HRPolynomial

open T5Assembly

/-! ### Lemma 4.2.29 for a limit of transcendental type -/

section Generic

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω}

/-- **A quotient is near a polynomial, with a precision** (Volume 9, Lemma 4.2.29 of the handbook). Let the value group be archimedean, let `P, Q ∈ B[X]`, let `d ∈ B` with `w(d - Q(θ₀)) < w(d)`, and let `y ≠ 0`. Then some `g ∈ B[X]` has `w(P(θ₀) / Q(θ₀) - g(θ₀)) < w(y)`. With `ε = 1 - Q(θ₀) / d`, the polynomial `g = P d⁻¹ ∑_{i < n} (1 - d⁻¹ Q) ^ i` has `P(θ₀) / Q(θ₀) - g(θ₀) = (P(θ₀) / Q(θ₀)) ε ^ n`. This is `Singularity.T1DominanceInputs.exists_valuation_div_sub_aeval_lt_one` with the precision `w(y)` in place of `1`. -/
theorem exists_valuation_div_sub_aeval_lt_of_sub_lt [MulArchimedean W.ValueGroup] {B : Type*}
    [Field B] [Algebra B Ω] (θ₀ : Ω) (P Q : B[X]) (d : B)
    (hd : W.valuation (algebraMap B Ω d - aeval θ₀ Q) < W.valuation (algebraMap B Ω d))
    {y : Ω} (hy : y ≠ 0) :
    ∃ g : B[X], W.valuation (aeval θ₀ P / aeval θ₀ Q - aeval θ₀ g) < W.valuation y := by
  have hy0 : W.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hd0 : algebraMap B Ω d ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact absurd hd (not_lt.2 zero_le)
  obtain ⟨ε, hε⟩ : ∃ ε : Ω, ε = 1 - aeval θ₀ Q * (algebraMap B Ω d)⁻¹ := ⟨_, rfl⟩
  have hεv : W.valuation ε < 1 := by
    have h : ε = (algebraMap B Ω d - aeval θ₀ Q) * (algebraMap B Ω d)⁻¹ := by
      rw [hε, sub_mul, mul_inv_cancel₀ hd0]
    rw [h, map_mul, map_inv₀, ← div_eq_mul_inv]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hd0))).2 hd
  rcases eq_or_ne (aeval θ₀ P / aeval θ₀ Q) 0 with hc | hc
  · refine ⟨0, ?_⟩
    rw [hc, map_zero, sub_zero, map_zero]
    exact zero_lt_iff.2 hy0
  have hq : aeval θ₀ Q ≠ 0 := by
    intro h
    rw [h, div_zero] at hc
    exact hc rfl
  have hcv : W.valuation (aeval θ₀ P / aeval θ₀ Q) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hεv
    (Units.mk0 (W.valuation y * (W.valuation (aeval θ₀ P / aeval θ₀ Q))⁻¹)
      (mul_ne_zero hy0 (inv_ne_zero hcv)))
  rw [Units.val_mk0] at hN
  refine ⟨P * (C d⁻¹ * ∑ i ∈ Finset.range N, (1 - C d⁻¹ * Q) ^ i), ?_⟩
  have h1 : aeval θ₀ (1 - C d⁻¹ * Q) = ε := by
    rw [hε, map_sub, map_one, map_mul, aeval_C, map_inv₀, mul_comm]
  have key : aeval θ₀ Q * ((algebraMap B Ω d)⁻¹ * ∑ i ∈ Finset.range N, ε ^ i) = 1 - ε ^ N := by
    rw [← mul_assoc, show aeval θ₀ Q * (algebraMap B Ω d)⁻¹ = 1 - ε by rw [hε, sub_sub_cancel],
      mul_neg_geom_sum]
  have hsum : aeval θ₀ P / aeval θ₀ Q -
      aeval θ₀ (P * (C d⁻¹ * ∑ i ∈ Finset.range N, (1 - C d⁻¹ * Q) ^ i)) =
      aeval θ₀ P / aeval θ₀ Q * ε ^ N := by
    rw [map_mul, map_mul, map_sum, aeval_C, map_inv₀]
    simp only [map_pow, h1]
    have hPQ : aeval θ₀ P / aeval θ₀ Q * aeval θ₀ Q = aeval θ₀ P := div_mul_cancel₀ _ hq
    linear_combination (-(aeval θ₀ P / aeval θ₀ Q)) * key +
      ((algebraMap B Ω d)⁻¹ * ∑ i ∈ Finset.range N, ε ^ i) * hPQ
  rw [hsum, map_mul, map_pow]
  calc W.valuation (aeval θ₀ P / aeval θ₀ Q) * W.valuation ε ^ N
      < W.valuation (aeval θ₀ P / aeval θ₀ Q) *
          (W.valuation y * (W.valuation (aeval θ₀ P / aeval θ₀ Q))⁻¹) :=
        mul_lt_mul_of_pos_left hN (zero_lt_iff.2 hcv)
    _ = W.valuation y := by
        rw [mul_comm (W.valuation y), ← mul_assoc, mul_inv_cancel₀ hcv, one_mul]

variable {K : Type*} [Field K] [Algebra K Ω] {c : ℕ → K} {t : Ω}

/-- **A value of `Q` near `Q(t)`** (Volume 9, Lemma 3.58.3, part 4, of the handbook, Kaplansky). Let `t` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type, and let `Q ≠ 0`. Then there is `d ∈ K` with `v(d - Q(t)) < v(d)`. One can take `d = Q(c n)` for a large `n`: the Taylor terms of index `i ≥ 1` of `Q` at `t` in the direction `c n - t` are smaller than `Q(t)`. -/
theorem exists_valuation_sub_aeval_lt (h : IsTranscendentalPseudoLimit W c t) {Q : K[X]}
    (hQ : Q ≠ 0) :
    ∃ d : K, W.valuation (algebraMap K Ω d - aeval t Q) < W.valuation (algebraMap K Ω d) := by
  obtain ⟨N, hN⟩ := T9Kaplansky.exists_valuation_aeval_hasseDeriv_mul_lt h hQ
  obtain ⟨hA, hB⟩ := hN N le_rfl
  have h0 := hA 0
  rw [hasseDeriv_zero'] at h0
  refine ⟨Q.eval (c N), ?_⟩
  rw [h0, ← aeval_algebraMap_apply_eq_algebraMap_eval,
    T9Kaplansky.aeval_eq_sum_hasseDeriv Q t (algebraMap K Ω (c N)), Finset.sum_range_succ',
    hasseDeriv_zero', pow_zero, mul_one, add_sub_cancel_right]
  refine Valuation.map_sum_lt _ (h.valuation_aeval_ne_zero hQ) fun i _ => ?_
  rw [map_mul, map_pow, Valuation.map_sub_swap]
  exact hB (i + 1) (by omega)

/-- **A quotient is near a polynomial in a limit of transcendental type** (Volume 9, Lemma 4.2.29 of the handbook). Let the value group be archimedean, and let `t` be a limit of a pseudo Cauchy sequence in `K` of transcendental type. For `P, Q ∈ K[X]` and `y ≠ 0` there is `g ∈ K[X]` with `v(P(t) / Q(t) - g(t)) < v(y)`. -/
theorem exists_valuation_div_sub_aeval_lt [MulArchimedean W.ValueGroup]
    (h : IsTranscendentalPseudoLimit W c t) (P Q : K[X]) {y : Ω} (hy : y ≠ 0) :
    ∃ g : K[X], W.valuation (aeval t P / aeval t Q - aeval t g) < W.valuation y := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · refine ⟨0, ?_⟩
    simp only [map_zero, div_zero, sub_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  obtain ⟨d, hd⟩ := exists_valuation_sub_aeval_lt h hQ
  exact exists_valuation_div_sub_aeval_lt_of_sub_lt t P Q d hd hy

/-- **A limit of elements of `K(t)` is a limit of polynomials in `t`** (Volume 9, Lemma 4.2.29 of the handbook). Let the value group be archimedean, let `t` be a limit of a pseudo Cauchy sequence in `K` of transcendental type, and let `u` be a limit of elements of `K(t)`. For each `y ≠ 0` there is `g ∈ K[X]` with `v(u - g(t)) < v(y)`. -/
theorem exists_valuation_sub_aeval_lt_of_isValuationLimit [MulArchimedean W.ValueGroup]
    (h : IsTranscendentalPseudoLimit W c t) {u : Ω}
    (hu : IsValuationLimit (IntermediateField.adjoin K {t}) W u) {y : Ω} (hy : y ≠ 0) :
    ∃ g : K[X], W.valuation (u - aeval t g) < W.valuation y := by
  obtain ⟨z, hz⟩ := hu y hy
  have hz' : W.valuation (u - (z : Ω)) < W.valuation y := hz
  obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff K (z : Ω)).1 z.2
  obtain ⟨g, hg⟩ := exists_valuation_div_sub_aeval_lt h P Q hy
  refine ⟨g, ?_⟩
  rw [← hPQ] at hg
  have h2 := Valuation.map_add_lt W.valuation hz' hg
  rwa [sub_add_sub_cancel] at h2

end Generic

/-! ### Moving a limit of transcendental type -/

section Move

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω}

/-- **A limit of transcendental type moves along a valued isomorphism.** Let `e : K ≃ K'` be an isomorphism of subfields of `Ω` that keeps the elements of `Ω`. If `t` is a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type, then `t` is a limit of the pseudo Cauchy sequence `e ∘ c` in `K'` of transcendental type. -/
theorem isTranscendentalPseudoLimit_equiv {K K' : Type*} [Field K] [Field K'] [Algebra K Ω]
    [Algebra K' Ω] (e : K ≃+* K') (he : ∀ a, algebraMap K' Ω (e a) = algebraMap K Ω a)
    {c : ℕ → K} {t : Ω} (hT : IsTranscendentalPseudoLimit W c t) :
    IsTranscendentalPseudoLimit W (fun n => e (c n)) t := by
  refine ⟨fun ρ σ τ h₁ h₂ => ?_, fun ρ σ h => ?_, fun f => ?_⟩
  · simpa only [he] using hT.pseudoCauchy ρ σ τ h₁ h₂
  · simpa only [he] using hT.pseudoLimit ρ σ h
  · obtain ⟨N, hN⟩ := hT.transcendentalType (f.map e.symm.toRingHom)
    have hf : (f.map e.symm.toRingHom).map e.toRingHom = f := by
      rw [Polynomial.map_map]
      convert Polynomial.map_id
      ext a
      simp
    have hev : ∀ n, algebraMap K' Ω (f.eval (e (c n))) =
        algebraMap K Ω ((f.map e.symm.toRingHom).eval (c n)) := fun n => by
      rw [← he]
      conv_lhs => rw [← hf]
      rw [eval_map]
      exact congrArg _ (eval₂_at_apply (p := f.map e.symm.toRingHom) e.toRingHom (c n))
    refine ⟨N, fun n hn => ?_⟩
    rw [hev, hev]
    exact hN n hn

/-- **A limit of transcendental type goes up from a subfield, along a valued isomorphism.** Let `M` be a field over `K` with an embedding in `Ω`, and let `e : K ≃ K'` be an isomorphism onto a field `K'` over `Ω` that is compatible with the embeddings. If `t ∈ M` is a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type for the restriction of `W` to `M`, then the image of `t` in `Ω` is a limit of the pseudo Cauchy sequence `e ∘ c` in `K'` of transcendental type for `W`. -/
theorem isTranscendentalPseudoLimit_of_comap_equiv {K M K' : Type*} [Field K] [Field M]
    [Field K'] [Algebra K M] [Algebra M Ω] [Algebra K' Ω] (e : K ≃+* K')
    (he : ∀ a, algebraMap K' Ω (e a) = algebraMap M Ω (algebraMap K M a)) {c : ℕ → K} {t : M}
    (hT : IsTranscendentalPseudoLimit (W.comap (algebraMap M Ω)) c t) :
    IsTranscendentalPseudoLimit W (fun n => e (c n)) (algebraMap M Ω t) := by
  refine ⟨fun ρ σ τ h₁ h₂ => ?_, fun ρ σ h => ?_, fun f => ?_⟩
  · have h := (T1DescentAssembly.valuation_lt_iff_of_comap_eq (A := W) (f := algebraMap M Ω) rfl _ _).1
      (hT.pseudoCauchy ρ σ τ h₁ h₂)
    simpa only [map_sub, he] using h
  · have h := (T1DescentAssembly.valuation_eq_iff_of_comap_eq (A := W) (f := algebraMap M Ω) rfl _ _).1
      (hT.pseudoLimit ρ σ h)
    simpa only [map_sub, he] using h
  · obtain ⟨N, hN⟩ := hT.transcendentalType (f.map e.symm.toRingHom)
    have hf : (f.map e.symm.toRingHom).map e.toRingHom = f := by
      rw [Polynomial.map_map]
      convert Polynomial.map_id
      ext a
      simp
    have hev : ∀ n, algebraMap K' Ω (f.eval (e (c n))) =
        algebraMap M Ω (algebraMap K M ((f.map e.symm.toRingHom).eval (c n))) := fun n => by
      rw [← he]
      conv_lhs => rw [← hf]
      rw [eval_map]
      exact congrArg _ (eval₂_at_apply (p := f.map e.symm.toRingHom) e.toRingHom (c n))
    refine ⟨N, fun n hn => ?_⟩
    rw [hev, hev]
    exact (T1DescentAssembly.valuation_eq_iff_of_comap_eq (A := W) (f := algebraMap M Ω) rfl _ _).1
      (hN n hn)

end Move

/-! ### The second level -/

section SecondLevel

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The sequence of transcendental type over `E₁'`** (box B2 in `Ω`). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental. Then the image of `t₂` in `Ω` is a limit of a pseudo Cauchy sequence in the image `E₁'` of `E₁` of transcendental type. -/
theorem exists_isTranscendentalPseudoLimit_baseIn (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) :
    ∃ c : ℕ → baseIn k Ω x t₁, IsTranscendentalPseudoLimit W c (algebraMap F Ω t₂) := by
  obtain ⟨c, h1, h2, h3⟩ := T5Bridge.exists_isTranscendentalType_secondLevel hV h hnot
  subst hW
  have hT : IsTranscendentalPseudoLimit (W.comap (algebraMap F Ω)) c t₂ := ⟨h1, h2, h3⟩
  exact ⟨_, isTranscendentalPseudoLimit_of_comap_equiv
    ((adjoin k (insert t₁ (Set.range x))).equivMap (IsScalarTower.toAlgHom k F Ω)).toRingEquiv
    (fun _ => rfl) hT⟩

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]

/-- **The sequence of transcendental type over `N₁`** (Volume 9, Lemma 3.58.5, part 3, of the handbook, at the second level). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental. Then the image of `t₂` in `Ω` is a limit of a pseudo Cauchy sequence of transcendental type in the henselization `N₁` of `E₁'`. The field `E₁'` is dense in `N₁` in rank one (Lemma 4.5.1). -/
theorem exists_isTranscendentalPseudoLimit_henselization (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) :
    ∃ c : ℕ → henselization W.valuation (baseIn k Ω x t₁),
      IsTranscendentalPseudoLimit W c (algebraMap F Ω t₂) := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_baseIn hW hV h hnot
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by rw [hW]; exact hV
  obtain ⟨-, hd⟩ := T9ApproximationType.mulArchimedean_and_dense W hdim (baseIn k Ω x t₁)
  have : Algebra.IsAlgebraic (baseIn k Ω x t₁)
      (henselizationOver (F := baseIn k Ω x t₁) W.valuation.valuationSubring) :=
    T9Henselization.isAlgebraic_henselizationOver _
  have hd' : ∀ z ∈ henselizationOver (F := baseIn k Ω x t₁) W.valuation.valuationSubring,
      IsValuationLimit (baseIn k Ω x t₁) W z := fun z hz => by
    rw [ValuationSubring.valuationSubring_valuation] at hz
    exact hd z hz
  have hH := T9Henselization.isTranscendentalPseudoLimit_of_dense
    (henselizationOver (F := baseIn k Ω x t₁) W.valuation.valuationSubring) hc hd'
  let e : henselizationOver (F := baseIn k Ω x t₁) W.valuation.valuationSubring ≃+*
      henselization W.valuation (baseIn k Ω x t₁) :=
    { toFun := fun z => ⟨z, z.2⟩
      invFun := fun z => ⟨z, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨_, isTranscendentalPseudoLimit_equiv e (fun _ => rfl) hH⟩

/-! ### Box H4 -/

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **The field `F` lies in `E₁'(T)`.** In the data of Part T5-R, the image of `F` in `Ω` lies in the field `E₁'(T)`, where `T` is the image of `t₂`. -/
theorem fieldRange_le_adjoin (h : IsRationalSecondLevel k V x t₁ t₂) :
    (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      (IntermediateField.adjoin (baseIn k Ω x t₁) {algebraMap F Ω t₂}).restrictScalars k := by
  rw [AlgHom.fieldRange_eq_map, ← h.2.2.2.2.2.2, IntermediateField.adjoin_map, adjoin_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  rw [IsScalarTower.toAlgHom_apply, SetLike.mem_coe, mem_restrictScalars]
  rcases hz with hz | hz
  · rw [hz]
    exact mem_adjoin_simple_self (baseIn k Ω x t₁) (algebraMap F Ω t₂)
  · have hzE : algebraMap F Ω z ∈ baseIn k Ω x t₁ :=
      (IntermediateField.mem_map _).2 ⟨z, subset_adjoin _ _ hz, rfl⟩
    exact IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (baseIn k Ω x t₁) {algebraMap F Ω t₂})
      (⟨algebraMap F Ω z, hzE⟩ : baseIn k Ω x t₁)

/-- **Box H4 over `E₁'`** (Lemma 9.6.9 of Part 9 of the handbook, the first part, with Lemma 4.2.29). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental. For each `u` in the henselization `N₂` of `F` in `Ω` and each `y ≠ 0` there is a polynomial `f` over `E₁'` with `v(u - f(T)) < v(y)`, where `T` is the image of `t₂`. -/
theorem exists_valuation_sub_aeval_lt_baseIn (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) {u : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) {y : Ω}
    (hy : y ≠ 0) :
    ∃ f : (baseIn k Ω x t₁)[X], W.valuation (u - aeval (algebraMap F Ω t₂) f) < W.valuation y := by
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by rw [hW]; exact hV
  obtain ⟨harch, hd⟩ :=
    T9ApproximationType.mulArchimedean_and_dense W hdim (IsScalarTower.toAlgHom k F Ω).fieldRange
  have hu' : u ∈ henselizationOver (F := (IsScalarTower.toAlgHom k F Ω).fieldRange) W := by
    have h' := hu
    rwa [henselization, IntermediateField.mem_restrictScalars,
      ValuationSubring.valuationSubring_valuation] at h'
  have hlim := hd u hu'
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_baseIn hW hV h hnot
  have hle := fieldRange_le_adjoin (Ω := Ω) h
  have hu2 : IsValuationLimit (IntermediateField.adjoin (baseIn k Ω x t₁) {algebraMap F Ω t₂})
      W u := fun y hy => by
    obtain ⟨z, hz⟩ := hlim y hy
    exact ⟨⟨z, hle z.2⟩, hz⟩
  exact exists_valuation_sub_aeval_lt_of_isValuationLimit hc hu2 hy

/-- **Box H4** (Lemma 9.6.9 of Part 9 of the handbook, the first part, with Lemma 4.2.29 of Volume 9). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental. For each `u` in the henselization `N₂` of `F` in `Ω` and each `y ≠ 0` there is a polynomial `f` over the henselization `N₁` of `E₁'` with `v(u - f(T)) < v(y)`, where `T` is the image of `t₂`. -/
theorem exists_valuation_sub_aeval_lt_henselization (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) {u : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) {y : Ω}
    (hy : y ≠ 0) :
    ∃ f : (henselization W.valuation (baseIn k Ω x t₁))[X],
      W.valuation (u - aeval (algebraMap F Ω t₂) f) < W.valuation y := by
  obtain ⟨f, hf⟩ := exists_valuation_sub_aeval_lt_baseIn hW hV h hnot hu hy
  refine ⟨f.map (IntermediateField.inclusion
    (T5SettingS.le_henselization W (baseIn k Ω x t₁))).toRingHom, ?_⟩
  have hcomp : (algebraMap (henselization W.valuation (baseIn k Ω x t₁)) Ω).comp
      (IntermediateField.inclusion
        (T5SettingS.le_henselization W (baseIn k Ω x t₁))).toRingHom =
      algebraMap (baseIn k Ω x t₁) Ω := RingHom.ext fun _ => rfl
  rwa [aeval_def, eval₂_map, hcomp, ← aeval_def]

/-- **The representatives of the Artin-Schreier classes** (Lemma 9.6.9 of Part 9 of the handbook, the second part, with Lemma 4.2.19 of Volume 9). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental. For each `g` in the henselization `N₂` of `F` in `Ω` there are `s ∈ N₂` and a polynomial `f` over the henselization `N₁` of `E₁'` with `g - (s ^ p - s) = f(T)`. So each defect step `℘(θ) = g` over `N₂` has a representative `f(T)` with `f ∈ N₁[X]`. -/
theorem exists_sub_pow_sub_self_eq_aeval {p : ℕ} [Fact p.Prime] [CharP k p]
    (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) {g : Ω}
    (hg : g ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    ∃ s ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      ∃ f : (henselization W.valuation (baseIn k Ω x t₁))[X],
        g - (s ^ p - s) = aeval (algebraMap F Ω t₂) f := by
  set N₂ := henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange
  obtain ⟨f, hf⟩ := exists_valuation_sub_aeval_lt_baseIn hW hV h hnot hg one_ne_zero
  rw [map_one] at hf
  -- The polynomial value `f(T)` is in `N₂`.
  have hFN : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ N₂ := T5SettingS.le_henselization W _
  have hEN : ∀ e : baseIn k Ω x t₁, algebraMap (baseIn k Ω x t₁) Ω e ∈ N₂ := fun e => by
    have he : (e : Ω) ∈ (adjoin k (insert t₁ (Set.range x))).map (IsScalarTower.toAlgHom k F Ω) :=
      e.2
    obtain ⟨z, -, hz⟩ := (IntermediateField.mem_map _).1 he
    exact hFN (AlgHom.mem_fieldRange.2 ⟨z, hz⟩)
  have hTN : algebraMap F Ω t₂ ∈ N₂ := hFN (AlgHom.mem_fieldRange.2 ⟨t₂, rfl⟩)
  have hfN : aeval (algebraMap F Ω t₂) f ∈ N₂ := T1DominanceAtValue.aeval_mem hEN hTN f
  -- Hensel's lemma in `N₂`.
  have hE : g - aeval (algebraMap F Ω t₂) f ∈ N₂ := sub_mem hg hfN
  have hP := T5SettingS.henselianLocalRing_henselization W (IsScalarTower.toAlgHom k F Ω).fieldRange
  have : HenselianLocalRing (W.comap (algebraMap N₂ Ω)).valuation.valuationSubring := by
    rwa [ValuationSubring.valuationSubring_valuation]
  have : CharP N₂ p := charP_of_injective_algebraMap (algebraMap k N₂).injective p
  obtain ⟨s, hs⟩ := exists_pow_sub_self_eq_of_valuation_lt_one
    (W.comap (algebraMap N₂ Ω)).valuation (p := p) (E := ⟨_, hE⟩)
    (T1DominanceAtValue.valuation_comap_lt_one hf)
  have hs' : (s : Ω) ^ p - s = g - aeval (algebraMap F Ω t₂) f := congrArg Subtype.val hs
  refine ⟨s, s.2, f.map (IntermediateField.inclusion
    (T5SettingS.le_henselization W (baseIn k Ω x t₁))).toRingHom, ?_⟩
  have hcomp : (algebraMap (henselization W.valuation (baseIn k Ω x t₁)) Ω).comp
      (IntermediateField.inclusion
        (T5SettingS.le_henselization W (baseIn k Ω x t₁))).toRingHom =
      algebraMap (baseIn k Ω x t₁) Ω := RingHom.ext fun _ => rfl
  have hmap : aeval (algebraMap F Ω t₂) (f.map (IntermediateField.inclusion
      (T5SettingS.le_henselization W (baseIn k Ω x t₁))).toRingHom) =
      aeval (algebraMap F Ω t₂) f := by
    rw [aeval_def, eval₂_map, hcomp, ← aeval_def]
  rw [hs', hmap, sub_sub_cancel]

/-! ### Box H5 -/

variable {p : ℕ} [CharP k p]

/-- **Box H5, the precise form** (Volume 9, Lemma 4.2.27 of the handbook, at the second level). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental, and let `T` be the image of `t₂` in `Ω`. Let `h` be a polynomial over the henselization `N₁` of `E₁'`, and let `j = p ^ e j'` with `p ∤ j'`, `j' > 1` and `h_j ≠ 0`. Then `h_{p ^ e} ≠ 0`, and there is `a₀ ∈ N₁` such that `v(h_j(T)) v(T - a) ^ j < v(h_{p ^ e}(T)) v(T - a) ^ {p ^ e}` for each `a ∈ N₁` with `v(T - a) ≤ v(T - a₀)`. In additive notation, `β_j + jδ > β_{p ^ e} + p ^ e δ` with `δ = ν(T - a)`. -/
theorem hasseDeriv_pow_ne_zero_and_lt (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (f : (henselization W.valuation (baseIn k Ω x t₁))[X]) {e j : ℕ} (hj : ¬ p ∣ j)
    (hj1 : 1 < j) (hf : hasseDeriv (p ^ e * j) f ≠ 0) :
    hasseDeriv (p ^ e) f ≠ 0 ∧ ∃ a₀ : henselization W.valuation (baseIn k Ω x t₁),
      ∀ a : henselization W.valuation (baseIn k Ω x t₁),
        W.valuation (algebraMap F Ω t₂ - a) ≤ W.valuation (algebraMap F Ω t₂ - a₀) →
          W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv (p ^ e * j) f)) *
              W.valuation (algebraMap F Ω t₂ - a) ^ (p ^ e * j) <
            W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv (p ^ e) f)) *
              W.valuation (algebraMap F Ω t₂ - a) ^ (p ^ e) := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_henselization hW hV h hnot
  have : CharP (henselization W.valuation (baseIn k Ω x t₁)) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have hlt : p ^ e < p ^ e * j := lt_mul_of_one_lt_right (pow_pos hp.pos e) hj1
  have hd : ¬ p ∣ (p ^ e * j).choose (p ^ e) := by
    intro hd
    have : Fact p.Prime := ⟨hp⟩
    have hc' := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := e) (a := j) (b := 1)
    rw [mul_one, Nat.choose_one_right] at hc'
    exact hj ((hc'.dvd_iff dvd_rfl).mp hd)
  have hne : hasseDeriv (p ^ e) f ≠ 0 := by
    intro h0
    have hg := hasseDeriv_sub_hasseDeriv_eq f hlt.le
    rw [h0, map_zero, ← C_eq_natCast] at hg
    have hc0 : ((p ^ e * j).choose (p ^ e) : henselization W.valuation (baseIn k Ω x t₁)) ≠ 0 :=
      fun h0 => hd ((CharP.cast_eq_zero_iff _ p _).mp h0)
    exact mul_ne_zero (C_ne_zero.mpr hc0) hf hg.symm
  exact ⟨hne, hc.exists_valuation_hasseDeriv_mul_lt hp f hlt hd hf⟩

/-- **Box H5 at a lower bound of the distance** (Volume 9, Lemma 4.2.27 of the handbook, at the second level). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental, and let `T` be the image of `t₂` in `Ω`. Let `ℓ ≠ 0` be at most each value `v(T - a)` with `a` in the henselization `N₁` of `E₁'`. Let `h ∈ N₁[X]`, let `i < j` with `p ∤ C(j, i)`, and let `h_j ≠ 0`. Then the weight `v(h_j(T)) ℓ ^ j` is smaller than the weight `v(h_i(T)) ℓ ^ i`. In additive notation, `β_i + iλ < β_j + jλ` for `λ` at least the distance `λ₂`. -/
theorem endpointWeight_lt (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    {ℓ : W.ValueGroup} (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : henselization W.valuation (baseIn k Ω x t₁),
      ℓ ≤ W.valuation (algebraMap F Ω t₂ - a))
    (f : (henselization W.valuation (baseIn k Ω x t₁))[X]) {i j : ℕ} (hij : i < j)
    (hd : ¬ p ∣ j.choose i) (hj : hasseDeriv j f ≠ 0) :
    W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv j f)) * ℓ ^ j <
      W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv i f)) * ℓ ^ i := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_henselization hW hV h hnot
  have : CharP (henselization W.valuation (baseIn k Ω x t₁)) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have h' := hc.endpointWeight_lt_of_not_dvd_choose hp hℓ0 hℓ f hij hd hj
  rwa [endpointWeight_map_algebraMap, endpointWeight_map_algebraMap] at h'

/-- **Box H5, the set `M(h)`** (Volume 9, Lemma 4.2.27 of the handbook, at the second level). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental, and let `T` be the image of `t₂` in `Ω`. Let `ev` be a map from the values to the real numbers that turns products into sums and reverses the order, and let `Λ` be an upper bound of the numbers `ev(v(T - a))` with `a` in the henselization `N₁` of `E₁'`. Let `h ∈ N₁[X]`. Then each index `1 ≤ k ≤ deg h` with `h_k ≠ 0` where `ev(v(h_k(T))) + kΛ` has its least value is a power of `p`. With `Λ` the distance `λ₂`, this is `M(h) ⊆ {1, p, p ^ 2, ...}`. -/
theorem exists_eq_pow_of_isMin (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (f : (henselization W.valuation (baseIn k Ω x t₁))[X]) (ev : W.ValueGroup → ℝ)
    (hev : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b)
    (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a) (Λ : ℝ)
    (hΛ : ∀ a : henselization W.valuation (baseIn k Ω x t₁),
      ev (W.valuation (algebraMap F Ω t₂ - a)) ≤ Λ) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 f.natDegree) (hnf : hasseDeriv n f ≠ 0)
    (hmin : ∀ j ∈ Finset.Icc 1 f.natDegree, hasseDeriv j f ≠ 0 →
      ev (W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv n f))) + n * Λ ≤
        ev (W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv j f))) + j * Λ) :
    ∃ a, n = p ^ a := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_henselization hW hV h hnot
  have : CharP (henselization W.valuation (baseIn k Ω x t₁)) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  exact hc.exists_eq_pow_of_isMin hp f ev hev hev' Λ hΛ hn hnf hmin

/-- **Box H5, the dominant index near the endpoint** (Volume 9, Lemma 4.2.27 of the handbook with Lemma 4.2.26, at the second level). In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental, and let `T` be the image of `t₂` in `Ω`. Let `h` be a polynomial over the henselization `N₁` of `E₁'` of degree at least `1`. There are `a₀ ∈ N₁` and `e` with `1 ≤ p ^ e ≤ deg h` such that for each `a ∈ N₁` with `v(T - a) < v(T - a₀)` the term of index `p ^ e` is strictly larger than each other term, and `v(h(T) - h(a)) = v(h_{p ^ e}(T)) v(T - a) ^ {p ^ e}`. -/
theorem exists_pow_dominant_index (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (f : (henselization W.valuation (baseIn k Ω x t₁))[X]) (hf : 0 < f.natDegree) :
    ∃ a₀ : henselization W.valuation (baseIn k Ω x t₁), ∃ e, p ^ e ∈ Finset.Icc 1 f.natDegree ∧
      W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv (p ^ e) f)) ≠ 0 ∧
      ∀ a : henselization W.valuation (baseIn k Ω x t₁),
        W.valuation (algebraMap F Ω t₂ - a) < W.valuation (algebraMap F Ω t₂ - a₀) →
          (∀ j ∈ Finset.Icc 1 f.natDegree, j ≠ p ^ e →
            W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv j f)) *
                W.valuation (algebraMap F Ω t₂ - a) ^ j <
              W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv (p ^ e) f)) *
                W.valuation (algebraMap F Ω t₂ - a) ^ (p ^ e)) ∧
          W.valuation (aeval (algebraMap F Ω t₂) f -
              algebraMap (henselization W.valuation (baseIn k Ω x t₁)) Ω (f.eval a)) =
            W.valuation (aeval (algebraMap F Ω t₂) (hasseDeriv (p ^ e) f)) *
              W.valuation (algebraMap F Ω t₂ - a) ^ (p ^ e) := by
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit_henselization hW hV h hnot
  have : CharP (henselization W.valuation (baseIn k Ω x t₁)) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨a₀, e, he, hβ, hN⟩ := hc.exists_pow_dominant_index hp f hf
  exact ⟨a₀, e, he, hβ, fun a ha => ⟨(hN a ha).1, (hN a ha).2⟩⟩

end SecondLevel

end T5HRPolynomial

end Singularity
