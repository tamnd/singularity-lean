/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalDense

/-!
# The reduction to a polynomial line

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D9 of the plan for (UP_m) when the value group is not finitely generated (box C9 of the blueprint L2, link L1 of the research note A11). It proves Theorem A7.5, the second part of Corollary A7.6 and the rationality claim of Corollary A7.7 of the research note A7. A field `E` with `K^p ⊆ E` that the members of a `p`-basis generate over `K^p` moves under an automorphism of the valued field `K` to a field `E'` that polynomials in a dense rational system generate over `K^p`. The field `E` is rational if and only if `E'` is rational.

## Main results

* `pmon_map`, `T3RationalComplete.IsPBasisFamily.finrank_eq`, `T3RationalComplete.IsPBasisFamily.of_span`: the `p`-monomials under a ring isomorphism, the degree `[K : K^p]`, and a family of the right size whose `p`-monomials span `K` is a `p`-basis.
* `T3RationalComplete.IsPBasisFamily.map`: the image of a `p`-basis under an automorphism of `K` is a `p`-basis.
* `T3RationalComplete.IsPBasisFamily.pow_mul`: if each member of a `p`-basis is multiplied by a nonzero `p`-th power, the result is a `p`-basis.
* `mem_adjoin_map_iff`: an automorphism `φ` of `K` maps `K^p(S)` onto `K^p(φ(S))`.
* `exists_algEquiv_slots`: Theorem A7.5, the many-element conjugacy. Let `ξ` be a finite `p`-basis of a complete field `K` and let `s` be a set of slots. There is a constant such that each family `c'` close enough to `ξ` on `s` is `φ ∘ ξ` on `s` for an automorphism `φ` of `K` over `k` that keeps the values and fixes `ξ` outside `s`. Then `φ` maps `K^p(ξ_i : i ∈ s)` onto `K^p(c'_i : i ∈ s)`, and `c'` on `s` and `ξ` outside `s` is a `p`-basis.
* `exists_mem_algEquiv_slots`: the same with each `c'_i` in a given dense subfield.
* `exists_polynomial_algEquiv`: Corollary A7.6, part 2. If `k(ζ)` is dense, then the `c'_i` can be taken in the ring `k[ζ]`.
* `isRationalCompleteField_map_iff`: Corollary A7.7, the rationality claim. An automorphism of `K` over `k` that keeps the values maps a rational complete field `E ⊆ K` onto a rational complete field, and conversely.
* `exists_polynomial_line`: link L1 of A11. Let `E` be an intermediate field over `k` that is `K^p(ξ_i : i ∈ s)`. There are `c'_i ∈ k[ζ]` for `i ∈ s` such that `c'` on `s` and `ξ` outside `s` is a `p`-basis, and an intermediate field `E' = K^p(c'_i : i ∈ s)` such that `E` is rational if and only if `E'` is rational.
* `exists_polynomial_line_of_isRationalCoordinateSystem`: the same for a rational coordinate system `ζ` of `K`.

## The proof

The automorphism is Theorem 7.4.5 of the handbook (`T3RationalComplete.exists_algEquiv`) for the `p`-basis `ξ` and the shift `δ` that is `c' - ξ` on `s` and `0` outside `s`. An automorphism maps `K^p` onto `K^p`, so it maps `K^p(S)` onto `K^p(φ(S))` (`RingHom.map_field_closure`). The image of the `p`-basis is a family whose `p`-monomials span `K`, and the number of the monomials is `[K : K^p]`, so they are linearly independent.

For Corollary A7.6 the density of `k(ζ)` gives `r_i ∈ k(ζ)` close to `ξ_i`, with the distance of `exists_rate_lt_one`. Write `r_i = f_i / g_i` with `f_i, g_i ∈ k[ζ]` (`IntermediateField.mem_adjoin_iff_div`). Then `g_i ≠ 0`, because `r_i` is a member of a `p`-basis and so `r_i ≠ 0`. Put `c'_i = g_i^p r_i = f_i g_i^(p-1) ∈ k[ζ]`. The fields `K^p(r)` and `K^p(c')` are equal, because `g_i^p ∈ K^p` is not `0`.

For Corollary A7.7 the restriction of `φ` to `E` is an isomorphism of `k`-algebras `E → φ(E)` that keeps the values (`IntermediateField.equivMap`). Rationality is invariant under such an isomorphism (`T3RationalDense.isRationalCompleteField_of_algEquiv` with the exponent `1`).

## The scope of the result

* The constant of Theorem A7.5 is the constant `Kc` of `T3RationalComplete.exists_algEquiv` for the `p`-basis `ξ`. The condition `ν(c'_i - c_i) > C` of A7 is the condition `v (c' i - ξ i) ≤ η * v (ξ i)` with `Kc ^ 2 * (Kc * η) ^ (p - 1) < 1`.
* The `p`-basis `ξ` that contains the elements `c_i` is a hypothesis in this file. Step 1 of A7.5 and part 1 of A7.6 (each `E` with `[K : E] = p` is `K^p(c)` for `p`-independent `c` that extend to a `p`-basis) are in `Singularity/Valuation/T3PolynomialLineTransport.lean`. That file removes the hypothesis.
* The claims of Corollary A7.6, parts 3 and 4, about the minor derivation `D'` and the ring `k[[ζ]]` are not in this file. The minor derivation is box D3 (`Singularity/Valuation/T3MinorDerivation.lean`). The claims of Corollary A7.7 that `E'` is the closure of `k(ζ^p, c')` and that the condition `c ∈ 𝒜(E)` moves to `E'`, and part 4 of A7.6 for the ring `k[ζ]`, are in `Singularity/Valuation/T3PolynomialLineTransport.lean`.
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.5 (Theorem 6.11.5), Lemma 7.4.10 (Lemma 6.11.9) and the remark after Definition 7.4.8 (Definition 6.11.7).
* The research notes on Target T3: A7 (Theorem A7.5, Corollary A7.6, part 2, and Corollary A7.7), A11 (link L1), and the blueprint L2, box C9.
-/

open scoped NNReal

open Module

namespace Singularity

namespace T3PolynomialLine

open T3RationalComplete

section PBasis

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

omit hp [CharP K p] [DecidableEq ι] in
/-- **A monomial under a ring isomorphism.** For a ring isomorphism `φ`, `mon (φ ∘ ξ) γ = φ (mon ξ γ)`. -/
theorem mon_map (φ : K ≃+* K) (ξ : ι → K) (γ : ι → ℕ) : mon (φ ∘ ξ) γ = φ (mon ξ γ) := by
  unfold mon
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => (map_pow φ (ξ i) (γ i)).symm

omit hp [CharP K p] [DecidableEq ι] in
/-- **A `p`-monomial under a ring isomorphism.** -/
theorem pmon_map (φ : K ≃+* K) (ξ : ι → K) (β : ι → Fin p) :
    pmon p (φ ∘ ξ) β = φ (pmon p ξ β) :=
  mon_map φ ξ (pexp β)

omit hp [CharP K p] [DecidableEq ι] in
/-- **A monomial of a family scaled by `p`-th powers.** `mon (u ^ p * ξ) γ = (mon u γ) ^ p * mon ξ γ`. -/
theorem mon_pow_mul (u ξ : ι → K) (γ : ι → ℕ) :
    mon (fun i => u i ^ p * ξ i) γ = mon u γ ^ p * mon ξ γ := by
  unfold mon
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow, pow_right_comm]

omit hp [CharP K p] [DecidableEq ι] in
/-- **A monomial of nonzero elements is not zero.** -/
theorem mon_ne_zero {u : ι → K} (hu : ∀ i, u i ≠ 0) (γ : ι → ℕ) : mon u γ ≠ 0 := by
  unfold mon
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu i)

section Family

variable {ξ : ι → K} (hξ : IsPBasisFamily p ξ)

include hξ

omit hp [CharP K p] in
/-- **The degree `[K : K^p]`.** If `ξ` is a `p`-basis, then `[K : K^p]` is the number of the `p`-monomials of `ξ`. -/
theorem _root_.Singularity.T3RationalComplete.IsPBasisFamily.finrank_eq :
    finrank (pthPowers K p) K = Fintype.card (ι → Fin p) :=
  finrank_eq_card_basis (Basis.mk hξ.1 fun x _ => hξ.2 x)

omit hp [CharP K p] in
/-- **A spanning family of the right size is a `p`-basis.** If `ξ` is a `p`-basis and the `p`-monomials of a family `ξ'` with the same index set span `K` over `K^p`, then `ξ'` is a `p`-basis. -/
theorem _root_.Singularity.T3RationalComplete.IsPBasisFamily.of_span {ξ' : ι → K}
    (h : ∀ g : K, g ∈ Submodule.span (pthPowers K p) (Set.range (pmon p ξ'))) :
    IsPBasisFamily p ξ' :=
  ⟨linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => h x) hξ.finrank_eq.symm, h⟩

/-- **The image of a `p`-basis.** If `ξ` is a `p`-basis and `φ` is an automorphism of `K`, then `φ ∘ ξ` is a `p`-basis. -/
theorem _root_.Singularity.T3RationalComplete.IsPBasisFamily.map (φ : K ≃+* K) :
    IsPBasisFamily p (φ ∘ ξ) := by
  refine hξ.of_span fun g => ?_
  obtain ⟨c, hc⟩ := hξ.exists_expansion (φ.symm g)
  have hg : g = ∑ β, φ (c β) ^ p * pmon p (φ ∘ ξ) β := by
    rw [← φ.apply_symm_apply g, hc, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, map_pow, pmon_map]
  rw [hg]
  exact Submodule.sum_mem _ fun β _ =>
    Submodule.smul_mem _ (⟨φ (c β) ^ p, pow_mem_pthPowers p _⟩ : pthPowers K p)
      (Submodule.subset_span ⟨β, rfl⟩)

/-- **A `p`-basis scaled by `p`-th powers.** If `ξ` is a `p`-basis and each `u i` is not `0`, then the family `u i ^ p * ξ i` is a `p`-basis. -/
theorem _root_.Singularity.T3RationalComplete.IsPBasisFamily.pow_mul {u : ι → K}
    (hu : ∀ i, u i ≠ 0) :
    IsPBasisFamily p (fun i => u i ^ p * ξ i) := by
  refine hξ.of_span fun g => ?_
  obtain ⟨c, hc⟩ := hξ.exists_expansion g
  have hg : g = ∑ β, (c β / mon u (pexp β)) ^ p * pmon p (fun i => u i ^ p * ξ i) β := by
    rw [hc]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h0 : mon u (pexp β) ^ p ≠ 0 := pow_ne_zero _ (mon_ne_zero hu _)
    change c β ^ p * mon ξ (pexp β) =
      (c β / mon u (pexp β)) ^ p * mon (fun i => u i ^ p * ξ i) (pexp β)
    rw [mon_pow_mul, div_pow, ← mul_assoc, div_mul_cancel₀ _ h0]
  rw [hg]
  exact Submodule.sum_mem _ fun β _ =>
    Submodule.smul_mem _ (⟨(c β / mon u (pexp β)) ^ p, pow_mem_pthPowers p _⟩ : pthPowers K p)
      (Submodule.subset_span ⟨β, rfl⟩)

end Family

/-- **An automorphism maps `K^p` onto `K^p`.** -/
theorem image_range_algebraMap (φ : K ≃+* K) :
    φ '' Set.range (algebraMap (pthPowers K p) K) = Set.range (algebraMap (pthPowers K p) K) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers a.2
    refine ⟨⟨φ b ^ p, pow_mem_pthPowers p _⟩, ?_⟩
    change φ b ^ p = φ (a : K)
    rw [← hb, map_pow]
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers a.2
    refine ⟨φ.symm b ^ p, ⟨⟨φ.symm b ^ p, pow_mem_pthPowers p _⟩, rfl⟩, ?_⟩
    change φ (φ.symm b ^ p) = (a : K)
    rw [map_pow, RingEquiv.apply_symm_apply, hb]

/-- **An automorphism maps `K^p(S)` onto `K^p(φ(S))`.** -/
theorem map_adjoin (φ : K ≃+* K) (S : Set K) :
    (IntermediateField.adjoin (pthPowers K p) S).toSubfield.map (φ : K →+* K) =
      (IntermediateField.adjoin (pthPowers K p) (φ '' S)).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield,
    RingHom.map_field_closure, Set.image_union, RingEquiv.coe_toRingHom,
    image_range_algebraMap]

/-- **Membership in `K^p(φ(S))`.** For an automorphism `φ` of `K`, `φ x ∈ K^p(φ(S))` if and only if `x ∈ K^p(S)`. -/
theorem mem_adjoin_map_iff (φ : K ≃+* K) (S : Set K) (x : K) :
    φ x ∈ IntermediateField.adjoin (pthPowers K p) (φ '' S) ↔
      x ∈ IntermediateField.adjoin (pthPowers K p) S := by
  rw [← IntermediateField.mem_toSubfield, ← map_adjoin, Subfield.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [φ.injective hxy] at hy
  · intro hx
    exact ⟨x, hx, rfl⟩

omit hp [CharP K p] [Fintype ι] [DecidableEq ι] in
/-- **Scaling by nonzero `p`-th powers keeps `K^p(S)`.** If each `u i` is not `0`, then `K^p(u_i^p r_i : i ∈ s) = K^p(r_i : i ∈ s)`. -/
theorem adjoin_image_pow_mul {u r : ι → K} (hu : ∀ i, u i ≠ 0) (s : Set ι) :
    IntermediateField.adjoin (pthPowers K p) ((fun i => u i ^ p * r i) '' s) =
      IntermediateField.adjoin (pthPowers K p) (r '' s) := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    exact mul_mem (IntermediateField.algebraMap_mem _
        (⟨u i ^ p, pow_mem_pthPowers p _⟩ : pthPowers K p))
      (IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    rw [← inv_mul_cancel_left₀ (pow_ne_zero p (hu i)) (r i)]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _
        (⟨u i ^ p, pow_mem_pthPowers p _⟩ : pthPowers K p)))
      (IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩)

end PBasis

section Valued

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]
  [Valued K ℝ≥0] [hK : (Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K]

/-- **Theorem A7.5, the many-element conjugacy.** Let `K` be a complete valued field of rank one and characteristic `p` with a finite `p`-basis `ξ`, let `k` be a perfect field with an algebra map into `K`, and let `s` be a set of slots. There is `Kc ≥ 1` with the following property. Let `η` satisfy `Kc ^ 2 * (Kc * η) ^ (p - 1) < 1`, and let `c'` satisfy `v (c' i - ξ i) ≤ η * v (ξ i)` for each `i ∈ s`. Then some automorphism `φ` of `K` over `k` that keeps the values has `φ (ξ i) = c' i` for `i ∈ s` and `φ (ξ i) = ξ i` for `i ∉ s`. It maps `K^p(ξ_i : i ∈ s)` onto `K^p(c'_i : i ∈ s)`, and the family that is `c'` on `s` and `ξ` outside `s` is a `p`-basis. -/
theorem exists_algEquiv_slots (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p] [Algebra k K]
    {ξ : ι → K} (hξ : IsPBasisFamily p ξ) (s : Set ι) [DecidablePred (· ∈ s)] :
    ∃ Kc : ℝ≥0, 1 ≤ Kc ∧ ∀ η : ℝ≥0, Kc ^ 2 * (Kc * η) ^ (p - 1) < 1 → ∀ c' : ι → K,
      (∀ i ∈ s, Valued.v (c' i - ξ i) ≤ η * Valued.v (ξ i)) →
      ∃ φ : K ≃ₐ[k] K, (∀ i, φ (ξ i) = s.piecewise c' ξ i) ∧
        (∀ x, Valued.v (φ x) = Valued.v x) ∧
        (∀ x, x ∈ IntermediateField.adjoin (pthPowers K p) (ξ '' s) ↔
          φ x ∈ IntermediateField.adjoin (pthPowers K p) (c' '' s)) ∧
        IsPBasisFamily p (s.piecewise c' ξ) := by
  obtain ⟨Kc, h1, hKc⟩ := exists_algEquiv hξ k
  refine ⟨Kc, h1, fun η hη c' hc' => ?_⟩
  obtain ⟨φ, hφ, hv, -, -, -⟩ := hKc η hη (s.piecewise (c' - ξ) 0) fun i => by
    by_cases hi : i ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hi, Pi.sub_apply]
      exact hc' i hi
    · rw [Set.piecewise_eq_of_notMem _ _ _ hi, Pi.zero_apply, map_zero]
      exact zero_le
  have hφ' : ∀ i, φ (ξ i) = s.piecewise c' ξ i := fun i => by
    rw [hφ i]
    by_cases hi : i ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hi, Set.piecewise_eq_of_mem _ _ _ hi, Pi.sub_apply]
      ring
    · rw [Set.piecewise_eq_of_notMem _ _ _ hi, Set.piecewise_eq_of_notMem _ _ _ hi,
        Pi.zero_apply, add_zero]
  have himage : φ.toRingEquiv '' (ξ '' s) = c' '' s := by
    rw [Set.image_image]
    refine Set.image_congr fun i hi => ?_
    change φ (ξ i) = c' i
    rw [hφ' i, Set.piecewise_eq_of_mem _ _ _ hi]
  have hfam : s.piecewise c' ξ = φ.toRingEquiv ∘ ξ := funext fun i => (hφ' i).symm
  refine ⟨φ, hφ', hv, fun x => ?_, ?_⟩
  · rw [← himage]
    exact (mem_adjoin_map_iff φ.toRingEquiv _ x).symm
  · rw [hfam]
    exact hξ.map φ.toRingEquiv

/-- **Theorem A7.5 with a dense subfield.** Let `K`, `k`, `ξ` and `s` be as in `exists_algEquiv_slots`, and let `R` be a dense subfield of `K`. Then there are `r i ∈ R` for `i ∈ s` and an automorphism `φ` of `K` over `k` that keeps the values with `φ (ξ i) = r i` for `i ∈ s` and `φ (ξ i) = ξ i` for `i ∉ s`. It maps `K^p(ξ_i : i ∈ s)` onto `K^p(r_i : i ∈ s)`, and the family that is `r` on `s` and `ξ` outside `s` is a `p`-basis. -/
theorem exists_mem_algEquiv_slots (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] {ξ : ι → K} (hξ : IsPBasisFamily p ξ) (s : Set ι) [DecidablePred (· ∈ s)]
    {R : Subfield K} (hR : DenseSubfield (Valued.v : Valuation K ℝ≥0) R) :
    ∃ r : ι → K, (∀ i ∈ s, r i ∈ R) ∧
      ∃ φ : K ≃ₐ[k] K, (∀ i, φ (ξ i) = s.piecewise r ξ i) ∧
        (∀ x, Valued.v (φ x) = Valued.v x) ∧
        (∀ x, x ∈ IntermediateField.adjoin (pthPowers K p) (ξ '' s) ↔
          φ x ∈ IntermediateField.adjoin (pthPowers K p) (r '' s)) ∧
        IsPBasisFamily p (s.piecewise r ξ) := by
  obtain ⟨Kc, h1, hKc⟩ := exists_algEquiv_slots k hξ s
  obtain ⟨y, hy0, hy⟩ := exists_rate_lt_one (K := K) (p := p) h1
  have hex : ∀ i, ∃ c ∈ R, Valued.v (ξ i - c) < Valued.v (y * ξ i) := fun i =>
    hR (ξ i) (y * ξ i) (mul_ne_zero hy0 (hξ.ne_zero i))
  choose r hrR hr using hex
  obtain ⟨φ, hφ, hv, hmem, hb⟩ := hKc _ hy r fun i _ => by
    rw [Valuation.map_sub_swap, ← map_mul]
    exact (hr i).le
  exact ⟨r, fun i _ => hrR i, φ, hφ, hv, hmem, hb⟩

/-- **Corollary A7.6, part 2.** Let `K`, `k`, `ξ` and `s` be as in `exists_algEquiv_slots`, and let `ζ` be a family such that `k(ζ)` is dense in `K`. Then there are `c' i` in the ring `k[ζ]` for `i ∈ s` and an automorphism `φ` of `K` over `k` that keeps the values with `φ (ξ i) = ξ i` for `i ∉ s`. It maps `K^p(ξ_i : i ∈ s)` onto `K^p(c'_i : i ∈ s)`, and the family that is `c'` on `s` and `ξ` outside `s` is a `p`-basis. -/
theorem exists_polynomial_algEquiv (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] {ξ : ι → K} (hξ : IsPBasisFamily p ξ) (s : Set ι) [DecidablePred (· ∈ s)]
    {κ : Type*} {ζ : κ → K}
    (hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield) :
    ∃ c' : ι → K, (∀ i ∈ s, c' i ∈ Algebra.adjoin k (Set.range ζ)) ∧
      ∃ φ : K ≃ₐ[k] K, (∀ i ∉ s, φ (ξ i) = ξ i) ∧ (∀ x, Valued.v (φ x) = Valued.v x) ∧
        (∀ x, x ∈ IntermediateField.adjoin (pthPowers K p) (ξ '' s) ↔
          φ x ∈ IntermediateField.adjoin (pthPowers K p) (c' '' s)) ∧
        IsPBasisFamily p (s.piecewise c' ξ) := by
  obtain ⟨r, hrR, φ, hφ, hv, hmem, hb⟩ := exists_mem_algEquiv_slots k hξ s hd
  have hfrac : ∀ i, ∃ g : K, g ≠ 0 ∧
      (i ∈ s → g ^ p * r i ∈ Algebra.adjoin k (Set.range ζ)) ∧ (i ∉ s → g = 1) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨f, hf, g, hg, hrfg⟩ := IntermediateField.mem_adjoin_iff_div.mp (hrR i hi)
      have hr0 : r i ≠ 0 := by
        have h0 := hb.ne_zero i
        rwa [Set.piecewise_eq_of_mem _ _ _ hi] at h0
      have hg0 : g ≠ 0 := fun h => hr0 (by rw [hrfg, h, div_zero])
      refine ⟨g, hg0, fun _ => ?_, fun h => absurd hi h⟩
      have he : g ^ p * r i = f * g ^ (p - 1) := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
        rw [hrfg, hn, Nat.succ_sub_one, pow_succ, mul_assoc, mul_div_cancel₀ f hg0, mul_comm]
      rw [he]
      exact Subalgebra.mul_mem _ hf (Subalgebra.pow_mem _ hg _)
    · exact ⟨1, one_ne_zero, fun h => absurd h hi, fun _ => rfl⟩
  choose g hg0 hgmem hg1 using hfrac
  refine ⟨fun i => g i ^ p * r i, fun i hi => hgmem i hi, φ, fun i hi => ?_, hv, fun x => ?_, ?_⟩
  · rw [hφ i, Set.piecewise_eq_of_notMem _ _ _ hi]
  · rw [hmem x, adjoin_image_pow_mul hg0 s]
  · have hfam : s.piecewise (fun i => g i ^ p * r i) ξ =
        fun i => g i ^ p * s.piecewise r ξ i := funext fun i => by
      by_cases hi : i ∈ s
      · rw [Set.piecewise_eq_of_mem _ _ _ hi, Set.piecewise_eq_of_mem _ _ _ hi]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hi, Set.piecewise_eq_of_notMem _ _ _ hi, hg1 i hi,
          one_pow, one_mul]
    rw [hfam]
    exact hb.pow_mul hg0

end Valued

section Rational

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Valued K ℝ≥0]

/-- **Corollary A7.7, the rationality claim.** Let `φ` be an automorphism of `K` over `k` that keeps the values, and let `E` be an intermediate field of `K` over `k`. With the restrictions of the valuation of `K`, the field `φ(E)` is a rational complete field of rational rank `m` if and only if `E` is one. -/
theorem isRationalCompleteField_map_iff (φ : K ≃ₐ[k] K)
    (hv : ∀ x, Valued.v (φ x) = Valued.v x) (E : IntermediateField k K) (m : ℕ) :
    IsRationalCompleteField k ((Valued.v : Valuation K ℝ≥0).comap
        (algebraMap (E.map (φ : K →ₐ[k] K)) K)) m ↔
      IsRationalCompleteField k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) m := by
  let σ := E.equivMap (φ : K →ₐ[k] K)
  have hσ : ∀ y : E, ((σ y : E.map (φ : K →ₐ[k] K)) : K) = φ y := fun y => rfl
  constructor
  · refine T3RationalDense.isRationalCompleteField_of_algEquiv σ.symm one_pos fun y => ?_
    rw [NNReal.rpow_one, Valuation.comap_apply, Valuation.comap_apply]
    conv_rhs => rw [← σ.apply_symm_apply y]
    change Valued.v ((σ.symm y : E) : K) = Valued.v ((σ (σ.symm y) : E.map _) : K)
    rw [hσ, hv]
  · refine T3RationalDense.isRationalCompleteField_of_algEquiv σ one_pos fun y => ?_
    rw [NNReal.rpow_one, Valuation.comap_apply, Valuation.comap_apply]
    change Valued.v ((σ y : E.map _) : K) = Valued.v (y : K)
    rw [hσ, hv]

end Rational

section Line

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]
  [Valued K ℝ≥0] [hK : (Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K]

/-- **Link L1 of A11, the reduction to a polynomial line.** Let `K` be a complete valued field of rank one and characteristic `p` with a finite `p`-basis `ξ`, let `k` be a perfect field with an algebra map into `K`, and let `ζ` be a family such that `k(ζ)` is dense in `K`. Let `E` be an intermediate field of `K` over `k` that is `K^p(ξ_i : i ∈ s)`. Then there are `c' i` in the ring `k[ζ]` for `i ∈ s` such that the family that is `c'` on `s` and `ξ` outside `s` is a `p`-basis, and an intermediate field `E'` that is `K^p(c'_i : i ∈ s)`, such that for each `m` the field `E` is a rational complete field of rational rank `m` if and only if `E'` is one. -/
theorem exists_polynomial_line (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] {ξ : ι → K} (hξ : IsPBasisFamily p ξ) (s : Set ι) [DecidablePred (· ∈ s)]
    {κ : Type*} {ζ : κ → K}
    (hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield)
    (E : IntermediateField k K)
    (hE : ∀ x, x ∈ E ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (ξ '' s)) :
    ∃ c' : ι → K, (∀ i ∈ s, c' i ∈ Algebra.adjoin k (Set.range ζ)) ∧
      IsPBasisFamily p (s.piecewise c' ξ) ∧
      ∃ E' : IntermediateField k K,
        (∀ x, x ∈ E' ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (c' '' s)) ∧
        ∀ m : ℕ,
          (IsRationalCompleteField k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) m ↔
            IsRationalCompleteField k
              ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E' K)) m) := by
  obtain ⟨c', hc', φ, -, hv, hmem, hb⟩ := exists_polynomial_algEquiv k hξ s hd
  refine ⟨c', hc', hb, E.map (φ : K →ₐ[k] K), fun x => ?_, fun m =>
    (isRationalCompleteField_map_iff φ hv E m).symm⟩
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hmem y).mp ((hE y).mp hy)
  · intro hx
    refine ⟨φ.symm x, (hE _).mpr ((hmem _).mpr ?_), φ.apply_symm_apply x⟩
    rwa [AlgEquiv.apply_symm_apply]

/-- **Link L1 of A11 for a rational coordinate system.** Let `K` be a complete valued field of rank one and characteristic `p` in the analytic regime, `[K : K^p] = p ^ (m + 1)`, let `k` be a perfect field with an algebra map into `K`, and let `ζ` be a rational coordinate system of `K` over `k`. Let `E` be an intermediate field of `K` over `k` that is `K^p(ζ_i : i ∈ s)` for a set `s` of slots. Then there are `c' i` in the ring `k[ζ]` for `i ∈ s` such that the family that is `c'` on `s` and `ζ` outside `s` is a `p`-basis, and an intermediate field `E'` that is `K^p(c'_i : i ∈ s)`, such that for each `n` the field `E` is a rational complete field of rational rank `n` if and only if `E'` is one. -/
theorem exists_polynomial_line_of_isRationalCoordinateSystem (k : Type*) [Field k] [ExpChar k p]
    [PerfectRing k p] [Algebra k K] {m : ℕ} {ζ : Fin (m + 1) → K}
    (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    (hdeg : IsAnalyticRegime K p m) (s : Set (Fin (m + 1))) [DecidablePred (· ∈ s)]
    (E : IntermediateField k K)
    (hE : ∀ x, x ∈ E ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (ζ '' s)) :
    ∃ c' : Fin (m + 1) → K, (∀ i ∈ s, c' i ∈ Algebra.adjoin k (Set.range ζ)) ∧
      IsPBasisFamily p (s.piecewise c' ζ) ∧
      ∃ E' : IntermediateField k K,
        (∀ x, x ∈ E' ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (c' '' s)) ∧
        ∀ n : ℕ,
          (IsRationalCompleteField k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) n ↔
            IsRationalCompleteField k
              ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E' K)) n) := by
  have hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield := fun z y hy => by
    obtain ⟨c, hc, h⟩ := hζ.2.2.2.2 ⟨z, trivial⟩ ⟨y, trivial⟩
      (fun h => hy (congrArg Subtype.val h))
    exact ⟨c.1, hc, h⟩
  exact exists_polynomial_line k (hζ.isPBasisFamily k hdeg) s hd E hE

end Line

end T3PolynomialLine

end Singularity
