/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionDegree
import Singularity.Valuation.T3PolynomialLine
import Singularity.Valuation.T3StepFiniteGeneration

/-!
# The transport to a polynomial line

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D9 of the plan for (UP_m) when the value group is not finitely generated (box C9 of the blueprint L2, link L1 of the research note A11). It completes the work of `Singularity/Valuation/T3PolynomialLine.lean`. It proves Step 1 of Theorem A7.5, Corollary A7.6, parts 1 and 4, and the closure claim and the claim on the set `𝒜` of Corollary A7.7 of the research note A7. With these results, the reduction to a polynomial line needs no `p`-basis that contains the generators of `E`.

## Main definitions

* `T3RationalComplete.toPth E hE`: an intermediate field `E` over `k` with `K^p ⊆ E`, as an intermediate field over `K^p`.
* `conjDerivation φ D'`: the derivation `D = φ⁻¹ ∘ D' ∘ φ` of Corollary A7.6, part 4.
* `IsDescentElement k v p m c`: the set `𝒜(F)` of Definition R4.4 of the research note R4. The element `c` is not a `p`-th power, and `F^p(c) = F^p(ζ_j)` for a rational coordinate system `ζ` of `F` and an index `j`.

## Main results

* `T3RationalComplete.IsPBasisFamily.mem_adjoin_iff_coeff`: `x ∈ K^p(ξ_i : i ∈ s)` if and only if the coefficients of `x` at the exponents with support outside `s` are `0`.
* `T3RationalComplete.IsPBasisFamily.exists_adjoin_eq`: Step 1 of Theorem A7.5. Each field `E` with `K^p ⊆ E` is `K^p(ξ'_i : i ∈ s)` for a `p`-basis `ξ'` that agrees with the given `p`-basis outside `s`.
* `T3RationalComplete.IsPBasisFamily.finrank_adjoin_compl`: `[K : K^p(ξ_i : i ≠ j)] = p`.
* `T3RationalComplete.IsPBasisFamily.exists_adjoin_compl_eq`, `T3RationalComplete.exists_adjoin_compl_eq_of_finrank_eq`: Corollary A7.6, part 1. Each field `E` with `K^p ⊆ E` and `[K : E] = p` is `K^p(ξ'_i : i ≠ j)` for a `p`-basis `ξ'`.
* `approxSubfield_adjoin_eq`: Corollary A7.7, the closure claim. If `k(ζ)` is dense in `K` and `w` is a `p`-basis, then `K^p(w_i : i ∈ s)` is the closure of `k(ζ^p, w_i : i ∈ s)`.
* `IsRationalCoordinateSystem.map_algEquiv`: an isomorphism of valued fields over `k` maps a rational coordinate system to a rational coordinate system.
* `isDescentElement_algEquiv_iff`, `isDescentElement_map_iff`: Corollary A7.7, the claim on `𝒜`. The condition `c ∈ 𝒜(E)` moves to `E' = φ(E)`.
* `conjDerivation_ne_zero_iff`, `conjDerivation_apply_eq_zero_iff`, `conjDerivation_mem_adjoin`, `exists_conj_line`: Corollary A7.6, part 4, with the ring `k[ζ]` in the place of `k[[ζ]]`.
* `exists_polynomial_transport`: link L1 with the closure, the rationality and the set `𝒜`, for `E = K^p(ξ_i : i ∈ s)`.
* `exists_polynomial_line_of_pow_mem`, `exists_polynomial_line_of_finrank_eq`: link L1 for each field `E` with `K^p ⊆ E`, and for `[K : E] = p` with `s = {j}ᶜ`. No `p`-basis that contains generators of `E` is a hypothesis.

## The proof

For Step 1 of A7.5 the file uses the exchange of Lemma 7.4.10 of the handbook (`T3RationalComplete.IsPBasisFamily.update`). Let `ξ'` be a `p`-basis with `ξ'_i ∈ E` for `i ∈ s`. If `E ⊄ K^p(ξ'_i : i ∈ s)`, take `g ∈ E` outside this field. The coefficients of `g` show that `g ∉ K^p(ξ'_i : i ≠ j)` for some `j ∉ s`. Replace `ξ'_j` by `g` and add `j` to `s`. The number of indices outside `s` goes down, so the process stops.

For A7.6, part 1, the set `s` is not everything, because `E ≠ K`. If `i ≠ j` are both outside `s`, then `E(ξ'_i)` has degree `p` over `E`, so it is `K` (`finrank_adjoin_pow`). But `E(ξ'_i) ⊆ K^p(ξ'_l : l ≠ j)`, which does not contain `ξ'_j`.

For the closure, `K^p(w_i : i ∈ s)` is the span of the `p`-monomials of `w` with the support in `s`. This span has finite dimension over `K^p`, so it is closed (`T3CompletionDegree.isClosed_submodule`). For the density, write `e = Σ_β a_β^p w^β` and take `h_β ∈ k(ζ)` close to `a_β`. Then `h_β^p ∈ k(ζ^p)` (`T3StepFiniteGeneration.pow_mem_adjoin_pow`), and `e - Σ_β h_β^p w^β = Σ_β (a_β - h_β)^p w^β` is small.

For the set `𝒜`, an isomorphism `σ` of valued fields over `k` maps a rational coordinate system `ζ` to the rational coordinate system `σ ∘ ζ`, and it maps `F^p(c)` onto `F'^p(σ c)` (`RingHom.map_field_closure`). The restriction of the automorphism `φ` to `E` is such an isomorphism `E → φ(E)` (`IntermediateField.equivMap`).

## The scope of the result

* The handbook takes the ring `A = k[[ζ]]` in Corollary A7.6, parts 3 and 4. This file proves part 4 for the ring `k[ζ] = Algebra.adjoin k (Set.range ζ)`, the ring that `Singularity.T3MinorDerivation.minorDerivation_map_adjoin` uses for part 3. The embedding of `k[[ζ]]` (Lemma 6.12.3) and the equality `ψ(k[[ζ]]) = k[[ψ ∘ ζ]]` are in `Archive/Singularity/Valuation/T3PowerSeriesEmbedding.lean`. Parts 3 and 4 for `k[[ζ]]` are in `Archive/Singularity/Valuation/T3PowerSeriesLine.lean`.
* The equivalence (i) ⇔ (ii) of Corollary A7.7 is about the ideal `J` of A1, which is not in Lean. This file proves the three claims of A7.7 after the equivalence: the closure, the rationality (`T3PolynomialLine.isRationalCompleteField_map_iff`) and the set `𝒜`.
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.5 (Theorem 6.11.5), Lemma 7.4.10 (Lemma 6.11.9) and the remark after Definition 7.4.8 (Definition 6.11.7).
* The research notes on Target T3: A7 (Theorem A7.5, Step 1, Corollary A7.6, parts 1 and 4, and Corollary A7.7), R4 (Definition R4.4 and the proof of Lemma R4.6, part 2), A11 (link L1), and the blueprint L2, box C9.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped NNReal

open Module

namespace Singularity

namespace T3RationalComplete

/-! ### Step 1 of Theorem A7.5 -/

section Relative

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

omit hp [CharP K p] [DecidableEq ι] in
/-- **A `p`-monomial with the support in `s`.** If `β i = 0` for each `i ∉ s`, then `w^β ∈ K^p(w_i : i ∈ s)`. -/
theorem pmon_mem_adjoin_image (w : ι → K) (s : Set ι) {β : ι → Fin p} (hβ : ∀ i ∉ s, pexp β i = 0) :
    pmon p w β ∈ IntermediateField.adjoin (pthPowers K p) (w '' s) := by
  rw [pmon_def]
  refine prod_mem fun i _ => ?_
  by_cases hi : i ∈ s
  · exact pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem w hi)) _
  · rw [hβ i hi, pow_zero]
    exact one_mem _

namespace IsPBasisFamily

variable {ξ : ι → K} (hξ : IsPBasisFamily p ξ)

include hξ

/-- **Membership in `K^p(ξ_i : i ∈ s)`.** Let `ξ` be a `p`-basis. Then `x ∈ K^p(ξ_i : i ∈ s)` if and only if the coefficient of `x` at each exponent `β` with `β i ≠ 0` for some `i ∉ s` is `0`. -/
theorem mem_adjoin_iff_coeff (s : Set ι) (x : K) :
    x ∈ IntermediateField.adjoin (pthPowers K p) (ξ '' s) ↔
      ∀ β : ι → Fin p, ∀ i ∉ s, pexp β i ≠ 0 → hξ.coeff x β = 0 := by
  constructor
  · intro hx β i hi hβ
    exact hξ.coeff_eq_zero_of_mem_pspan (mem_pspan_of_mem_adjoin ξ s hx) hi hβ
  · intro h
    rw [hξ.coeff_spec x]
    refine sum_mem fun β _ => ?_
    by_cases hβ : ∀ i ∉ s, pexp β i = 0
    · exact mul_mem (IntermediateField.algebraMap_mem _
        (⟨hξ.coeff x β ^ p, pow_mem_pthPowers p _⟩ : pthPowers K p)) (pmon_mem_adjoin_image ξ s hβ)
    · obtain ⟨i, hi, hβi⟩ : ∃ i, i ∉ s ∧ pexp β i ≠ 0 := by
        by_contra h'
        push Not at h'
        exact hβ h'
      rw [h β i hi hβi, zero_pow hp.out.ne_zero, zero_mul]
      exact zero_mem _

/-- **The field of the whole `p`-basis.** `K^p(ξ) = K`. -/
theorem adjoin_univ_eq_top : IntermediateField.adjoin (pthPowers K p) (ξ '' Set.univ) = ⊤ :=
  eq_top_iff.mpr fun x _ =>
    (hξ.mem_adjoin_iff_coeff Set.univ x).mpr fun _ i hi => absurd (Set.mem_univ i) hi

/-- **The exchange with a set of slots.** Volume 9, Lemma 7.4.10, part 2, of the handbook, for a set of slots. Let `ξ` be a `p`-basis and let `g ∉ K^p(ξ_i : i ∈ s)`. Then `g ∉ K^p(ξ_i : i ≠ j)` for some `j ∉ s`. -/
theorem exists_not_mem_adjoin_compl {s : Set ι} {g : K}
    (hg : g ∉ IntermediateField.adjoin (pthPowers K p) (ξ '' s)) :
    ∃ j ∉ s, g ∉ IntermediateField.adjoin (pthPowers K p) (ξ '' {j}ᶜ) := by
  by_contra! h
  refine hg ((hξ.mem_adjoin_iff_coeff s g).mpr fun β i hi hβ => ?_)
  exact (hξ.mem_adjoin_iff_coeff {i}ᶜ g).mp (h i hi) β i (by simp) hβ

/-- **Step 1 of Theorem A7.5, the relative `p`-basis.** Research note A7, Theorem A7.5, Step 1. Let `ξ` be a finite `p`-basis of `K` and let `E` be a field with `K^p ⊆ E ⊆ K`. Then there are a `p`-basis `ξ'` and a set `s` of slots with `ξ'_i = ξ_i` for `i ∉ s` and `E = K^p(ξ'_i : i ∈ s)`. -/
theorem exists_adjoin_eq (E : IntermediateField (pthPowers K p) K) :
    ∃ ξ' : ι → K, IsPBasisFamily p ξ' ∧ ∃ s : Set ι, (∀ i ∉ s, ξ' i = ξ i) ∧
      E = IntermediateField.adjoin (pthPowers K p) (ξ' '' s) := by
  suffices H : ∀ n : ℕ, ∀ (ξ' : ι → K) (s : Finset ι), IsPBasisFamily p ξ' →
      (∀ i ∉ s, ξ' i = ξ i) → (∀ i ∈ s, ξ' i ∈ E) → (Finset.univ \ s).card = n →
      ∃ ξ'' : ι → K, IsPBasisFamily p ξ'' ∧ ∃ s : Set ι, (∀ i ∉ s, ξ'' i = ξ i) ∧
        E = IntermediateField.adjoin (pthPowers K p) (ξ'' '' s) from
    H _ ξ ∅ hξ (fun _ _ => rfl) (fun _ h => absurd h (Finset.notMem_empty _)) rfl
  intro n
  induction n with
  | zero =>
    intro ξ' s hξ' hfix hmem hn
    refine ⟨ξ', hξ', s, fun i hi => hfix i hi, le_antisymm (fun x hx => ?_) ?_⟩
    · by_contra hx'
      obtain ⟨j, hj, -⟩ := hξ'.exists_not_mem_adjoin_compl hx'
      have hj' : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
      rw [Finset.card_eq_zero.mp hn] at hj'
      exact Finset.notMem_empty _ hj'
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      exact hmem i hi
  | succ n ih =>
    intro ξ' s hξ' hfix hmem hn
    have hle' : IntermediateField.adjoin (pthPowers K p) (ξ' '' s) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      exact hmem i hi
    by_cases hle : E ≤ IntermediateField.adjoin (pthPowers K p) (ξ' '' s)
    · exact ⟨ξ', hξ', s, fun i hi => hfix i hi, le_antisymm hle hle'⟩
    obtain ⟨g, hgE, hg⟩ := IsConcreteLE.not_le_iff_exists.mp hle
    obtain ⟨j, hj, hgj⟩ := hξ'.exists_not_mem_adjoin_compl hg
    have hj' : j ∉ s := fun h => hj (Finset.mem_coe.mpr h)
    refine ih (Function.update ξ' j g) (insert j s) (hξ'.update j hgj) (fun i hi => ?_)
      (fun i hi => ?_) ?_
    · have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hij]
      exact hfix i fun h => hi (Finset.mem_insert_of_mem h)
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
        exact hgE
      · have hij : i ≠ j := fun h => hj' (h ▸ hi)
        rw [Function.update_of_ne hij]
        exact hmem i hi
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj'⟩), hn, Nat.add_sub_cancel]

/-- **The degree of `K` over `K^p(ξ_i : i ≠ j)`.** For a `p`-basis `ξ`, `[K : K^p(ξ_i : i ≠ j)] = p`. -/
theorem finrank_adjoin_compl (j : ι) :
    finrank (IntermediateField.adjoin (pthPowers K p) (ξ '' {j}ᶜ)) K = p := by
  set E := IntermediateField.adjoin (pthPowers K p) (ξ '' {j}ᶜ)
  have htop : IntermediateField.adjoin E {ξ j} = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := pthPowers K p),
      IntermediateField.adjoin_adjoin_left, eq_top_iff, ← hξ.adjoin_univ_eq_top]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨i, -, rfl⟩
    by_cases h : i = j
    · exact Or.inr (by rw [h]; exact Set.mem_singleton _)
    · exact Or.inl ⟨i, h, rfl⟩
  have h := finrank_adjoin_pow (hξ.not_mem_adjoin_compl j)
  rw [htop, IntermediateField.finrank_top'] at h
  exact h

/-- **Corollary A7.6, part 1.** Research note A7, Corollary A7.6, part 1. Let `ξ` be a finite `p`-basis of `K` and let `E` be a field with `K^p ⊆ E ⊆ K` and `[K : E] = p`. Then `E = K^p(ξ'_i : i ≠ j)` for a `p`-basis `ξ'` and an index `j`. So `E = K^p(c)` for a `p`-independent family `c` that extends to a `p`-basis by one element. -/
theorem exists_adjoin_compl_eq {E : IntermediateField (pthPowers K p) K} (hE : finrank E K = p) :
    ∃ ξ' : ι → K, IsPBasisFamily p ξ' ∧ ∃ j,
      E = IntermediateField.adjoin (pthPowers K p) (ξ' '' {j}ᶜ) := by
  obtain ⟨ξ', hξ', s, -, rfl⟩ := hξ.exists_adjoin_eq E
  refine ⟨ξ', hξ', ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
    by_contra! h
    rw [Set.eq_univ_of_forall h, hξ'.adjoin_univ_eq_top, IntermediateField.finrank_top] at hE
    exact hp.out.one_lt.ne hE
  have hs : ∀ i, i ≠ j → i ∈ s := by
    intro i hij
    by_contra hi
    set E := IntermediateField.adjoin (pthPowers K p) (ξ' '' s)
    have hxi : ξ' i ∉ E := fun h => hξ'.not_mem_adjoin_compl i
      (IntermediateField.adjoin.mono _ _ _
        (Set.image_mono fun l hl (hli : l = i) => hi (hli ▸ hl)) h)
    have hfin : FiniteDimensional E K :=
      Module.finite_of_finrank_pos (by rw [hE]; exact hp.out.pos)
    have htop : IntermediateField.adjoin E {ξ' i} = ⊤ := by
      refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
      rw [finrank_adjoin_pow hxi, IntermediateField.finrank_top', hE]
    have h2 : (IntermediateField.adjoin E {ξ' i}).restrictScalars (pthPowers K p) = ⊤ := by
      rw [htop, IntermediateField.restrictScalars_top]
    rw [IntermediateField.adjoin_adjoin_left] at h2
    apply hξ'.not_mem_adjoin_compl j
    have hmem : ξ' j ∈ IntermediateField.adjoin (pthPowers K p) (ξ' '' s ∪ {ξ' i}) := by
      rw [h2]
      exact IntermediateField.mem_top
    refine IntermediateField.adjoin.mono _ _ _ ?_ hmem
    rintro _ (⟨l, hl, rfl⟩ | h)
    · exact ⟨l, fun (h' : l = j) => hj (h' ▸ hl), rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨i, hij, rfl⟩
  refine ⟨j, le_antisymm (IntermediateField.adjoin.mono _ _ _
    (Set.image_mono fun l hl (h : l = j) => hj (h ▸ hl))) ?_⟩
  exact IntermediateField.adjoin.mono _ _ _ (Set.image_mono fun l (hl : l ≠ j) => hs l hl)

end IsPBasisFamily

/-- **A field over `k` that contains `K^p`, as a field over `K^p`.** -/
def toPth {k : Type*} [Field k] [Algebra k K] (E : IntermediateField k K)
    (hE : ∀ x : K, x ^ p ∈ E) : IntermediateField (pthPowers K p) K :=
  E.toSubfield.toIntermediateField fun x =>
    (Subfield.closure_le.mpr (by rintro _ ⟨y, rfl⟩; exact hE y) : pthPowers K p ≤ E.toSubfield) x.2

omit hp [CharP K p] in
theorem mem_toPth {k : Type*} [Field k] [Algebra k K] {E : IntermediateField k K}
    {hE : ∀ x : K, x ^ p ∈ E} {x : K} : x ∈ toPth E hE ↔ x ∈ E :=
  Iff.rfl

omit hp [CharP K p] in
/-- **The degree does not depend on the base field of `E`.** -/
theorem finrank_toPth {k : Type*} [Field k] [Algebra k K] (E : IntermediateField k K)
    (hE : ∀ x : K, x ^ p ∈ E) : finrank (toPth E hE) K = finrank E K := by
  let i : E ≃+* toPth E hE :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K) (by ext; rfl)).symm

/-- **Corollary A7.6, part 1, for a field over `k`.** Let `ξ` be a finite `p`-basis of `K` and let `E` be an intermediate field of `K` over `k` with `K^p ⊆ E` and `[K : E] = p`. Then `E = K^p(ξ'_i : i ≠ j)` for a `p`-basis `ξ'` and an index `j`. -/
theorem exists_adjoin_compl_eq_of_finrank_eq {k : Type*} [Field k] [Algebra k K] {ξ : ι → K}
    (hξ : IsPBasisFamily p ξ) {E : IntermediateField k K} (hE : ∀ x : K, x ^ p ∈ E)
    (hfin : finrank E K = p) :
    ∃ ξ' : ι → K, IsPBasisFamily p ξ' ∧ ∃ j,
      ∀ x, x ∈ E ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (ξ' '' {j}ᶜ) := by
  obtain ⟨ξ', hξ', j, hj⟩ := hξ.exists_adjoin_compl_eq (E := toPth E hE)
    (by rw [finrank_toPth, hfin])
  exact ⟨ξ', hξ', j, fun x => by rw [← hj]; exact Iff.rfl⟩

end Relative

end T3RationalComplete

namespace T3PolynomialLine

open T3RationalComplete T3StepCriterion

/-! ### The closure claim of Corollary A7.7 -/

section Closure

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]
  [Valued K ℝ≥0] [hK : (Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K]

/-- **The field `K^p(w_i : i ∈ s)` is closed.** Let `w` be a `p`-basis of a complete field `K` of rank one. Each limit of elements of `K^p(w_i : i ∈ s)` is in `K^p(w_i : i ∈ s)`. -/
theorem approxSubfield_le_adjoin (w : ι → K) (s : Set ι) :
    approxSubfield (Valued.v : Valuation K ℝ≥0)
        (IntermediateField.adjoin (pthPowers K p) (w '' s)).toSubfield ≤
      (IntermediateField.adjoin (pthPowers K p) (w '' s)).toSubfield := by
  intro z hz
  have hsub : (pspan p w s : Set K) ⊆
      (IntermediateField.adjoin (pthPowers K p) (w '' s) : Set K) := by
    have hle : pspan p w s ≤
        (IntermediateField.adjoin (pthPowers K p) (w '' s)).toSubalgebra.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨β, hβ, rfl⟩
      exact pmon_mem_adjoin_image w s hβ
    exact hle
  have hfin : FiniteDimensional (pthPowers K p) (pspan p w s) :=
    FiniteDimensional.span_of_finite (pthPowers K p) (Set.toFinite _)
  have hclosed : IsClosed (pspan p w s : Set K) := T3CompletionDegree.isClosed_submodule _
  refine hsub (hclosed.closure_subset ?_)
  let := T3CompletionDegree.rankOne (Valued.v : Valuation K ℝ≥0)
  let := Valued.toNormedField K ℝ≥0
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_valuation_lt (K := K) (Real.toNNReal_pos.mpr hε)
  obtain ⟨c, hc, hzc⟩ := mem_approxSubfield.mp hz y hy0
  refine ⟨c, mem_pspan_of_mem_adjoin w s hc, ?_⟩
  rw [dist_eq_norm, T3CompletionDegree.norm_eq]
  calc ((Valued.v (z - c) : ℝ≥0) : ℝ) < (Valued.v y : ℝ≥0) := by exact_mod_cast hzc
    _ < ε := Real.lt_toNNReal_iff_coe_lt.mp hy

omit [CompleteSpace K] in
/-- **The field `k(ζ^p, w_i : i ∈ s)` is dense in `K^p(w_i : i ∈ s)`.** Let `k(ζ)` be dense in `K` and let `w` be a `p`-basis. Each element of `K^p(w_i : i ∈ s)` is a limit of elements of `k(ζ_l^p, w_i : i ∈ s)`. -/
theorem adjoin_le_approxSubfield (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [Algebra k K] {κ : Type*} {ζ : κ → K}
    (hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield)
    {w : ι → K} (hw : IsPBasisFamily p w) (s : Set ι) :
    (IntermediateField.adjoin (pthPowers K p) (w '' s)).toSubfield ≤
      approxSubfield (Valued.v : Valuation K ℝ≥0)
        (IntermediateField.adjoin k (Set.range (fun l => ζ l ^ p) ∪ w '' s)).toSubfield := by
  intro e he
  refine mem_approxSubfield.mpr fun y hy => ?_
  have hy' : (0 : ℝ≥0) < Valued.v y := (Valuation.pos_iff _).mpr hy
  have hcoeff := (hw.mem_adjoin_iff_coeff s e).mp he
  have hchoose : ∀ β : ι → Fin p, ∃ h : K, h ∈ IntermediateField.adjoin k (Set.range ζ) ∧
      ((∃ i, i ∉ s ∧ pexp β i ≠ 0) → h = 0) ∧
      Valued.v ((hw.coeff e β - h) ^ p * pmon p w β) < Valued.v y := by
    intro β
    by_cases hβ : ∃ i, i ∉ s ∧ pexp β i ≠ 0
    · obtain ⟨i, hi, hβi⟩ := hβ
      refine ⟨0, zero_mem _, fun _ => rfl, ?_⟩
      rw [hcoeff β i hi hβi, sub_zero, zero_pow hp.out.ne_zero, zero_mul, map_zero]
      exact hy'
    · have hP : Valued.v (pmon p w β) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hw.1.ne_zero β)
      have hP' : (0 : ℝ≥0) < Valued.v (pmon p w β) := pos_iff_ne_zero.mpr hP
      obtain ⟨u, hu0, hu⟩ := exists_ne_zero_valuation_lt (K := K)
        (lt_min one_pos (div_pos hy' hP'))
      obtain ⟨h, hh, hlt⟩ := hd (hw.coeff e β) u hu0
      refine ⟨h, hh, fun h' => absurd h' hβ, ?_⟩
      have h1 : Valued.v (hw.coeff e β - h) < 1 := hlt.trans (hu.trans_le (min_le_left _ _))
      have h2 : Valued.v (hw.coeff e β - h) < Valued.v y / Valued.v (pmon p w β) :=
        hlt.trans (hu.trans_le (min_le_right _ _))
      rw [map_mul, map_pow]
      calc Valued.v (hw.coeff e β - h) ^ p * Valued.v (pmon p w β)
          ≤ Valued.v (hw.coeff e β - h) * Valued.v (pmon p w β) :=
            mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le h1.le hp.out.ne_zero) zero_le
        _ < Valued.v y / Valued.v (pmon p w β) * Valued.v (pmon p w β) :=
            mul_lt_mul_of_pos_right h2 hP'
        _ = Valued.v y := div_mul_cancel₀ _ hP
  choose h hhmem hh0 hhlt using hchoose
  refine ⟨∑ β, h β ^ p * pmon p w β, ?_, ?_⟩
  · refine sum_mem fun β _ => ?_
    by_cases hβ : ∃ i, i ∉ s ∧ pexp β i ≠ 0
    · rw [hh0 β hβ, zero_pow hp.out.ne_zero, zero_mul]
      exact zero_mem _
    · have hβ' : ∀ i ∉ s, pexp β i = 0 := fun i hi => by
        by_contra h'
        exact hβ ⟨i, hi, h'⟩
      refine mul_mem ?_ ?_
      · have h1 := T3StepFiniteGeneration.pow_mem_adjoin_pow (k := k) (p := p) ζ (hhmem β)
        exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left h1
      · rw [pmon_def]
        refine prod_mem fun i _ => ?_
        by_cases hi : i ∈ s
        · exact pow_mem (IntermediateField.subset_adjoin k _ (Set.mem_union_right _ (Set.mem_image_of_mem w hi))) _
        · rw [hβ' i hi, pow_zero]
          exact one_mem _
  · have hsum : e - ∑ β, h β ^ p * pmon p w β = ∑ β, (hw.coeff e β - h β) ^ p * pmon p w β := by
      conv_lhs => rw [hw.coeff_spec e]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [sub_pow_char, sub_mul]
    rw [hsum]
    exact Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).mpr hy) fun β _ => hhlt β

/-- **Corollary A7.7, the closure claim.** Research note A7, Corollary A7.7. Let `K` be a complete valued field of rank one and characteristic `p`, let `k` be a perfect field with an algebra map into `K` such that `k(ζ)` is dense in `K`, and let `w` be a `p`-basis of `K`. Then `K^p(w_i : i ∈ s)` is the closure of the field `k(ζ_l^p, w_i : i ∈ s)`. -/
theorem approxSubfield_adjoin_eq (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [Algebra k K] {κ : Type*} {ζ : κ → K}
    (hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield)
    {w : ι → K} (hw : IsPBasisFamily p w) (s : Set ι) :
    approxSubfield (Valued.v : Valuation K ℝ≥0)
        (IntermediateField.adjoin k (Set.range (fun l => ζ l ^ p) ∪ w '' s)).toSubfield =
      (IntermediateField.adjoin (pthPowers K p) (w '' s)).toSubfield := by
  have : ExpChar k p := ExpChar.prime hp.out
  set E' := (IntermediateField.adjoin (pthPowers K p) (w '' s)).toSubfield
  have hR : (IntermediateField.adjoin k (Set.range (fun l => ζ l ^ p) ∪ w '' s)).toSubfield ≤
      E' := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨l, rfl⟩ | ⟨i, hi, rfl⟩)
    · have hc : algebraMap k K c = algebraMap k K ((frobeniusEquiv k p).symm c) ^ p := by
        rw [← map_pow, frobeniusEquiv_symm_pow_p]
      rw [hc]
      exact (IntermediateField.adjoin (pthPowers K p) (w '' s)).algebraMap_mem
        ⟨_, pow_mem_pthPowers p _⟩
    · exact (IntermediateField.adjoin (pthPowers K p) (w '' s)).algebraMap_mem
        ⟨_, pow_mem_pthPowers p _⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨i, hi, rfl⟩
  refine le_antisymm ?_ (adjoin_le_approxSubfield k hd hw s)
  exact (T3StepFiniteGeneration.approxSubfield_le (hR.trans (le_approxSubfield _ _))).trans
    (approxSubfield_le_adjoin w s)

end Closure

/-! ### The set `𝒜` -/

section Descent

variable {k L L' : Type*} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']
  {w : Valuation L ℝ≥0} {w' : Valuation L' ℝ≥0}

/-- **A rational coordinate system under an isomorphism.** Let `σ : L → L'` be an isomorphism of fields over `k` with `w' ∘ σ = w`. If `ζ` is a rational coordinate system of `L`, then `σ ∘ ζ` is a rational coordinate system of `L'`. -/
theorem _root_.Singularity.IsRationalCoordinateSystem.map_algEquiv (σ : L ≃ₐ[k] L')
    (hσ : ∀ x, w' (σ x) = w x) {m : ℕ} {ζ : Fin (m + 1) → L}
    (h : IsRationalCoordinateSystem k w ⊤ ζ) : IsRationalCoordinateSystem k w' ⊤ (σ ∘ ζ) := by
  obtain ⟨-, hind, hζ0, hfree, hdense⟩ := h
  rw [T3RationalDense.denseSubfield_comap_top_iff] at hdense
  have hσ' : ∀ y, w' y = w (σ.symm y) := fun y => by rw [← hσ, AlgEquiv.apply_symm_apply]
  refine ⟨le_top, hind.map' (f := σ.toAlgHom) σ.injective, fun i => ?_, fun a ha => hfree a ?_,
    ?_⟩
  · rw [Function.comp_apply, hσ]
    exact hζ0 i
  · simpa only [Function.comp_apply, hσ] using ha
  · rw [T3RationalDense.denseSubfield_comap_top_iff]
    intro z y hy
    obtain ⟨e, he, hze⟩ := hdense (σ.symm z) (σ.symm y) ((map_ne_zero σ.symm).mpr hy)
    refine ⟨σ e, ?_, ?_⟩
    · have h1 : σ.toAlgHom e ∈ (IntermediateField.adjoin k (Set.range ζ)).map σ.toAlgHom :=
        ⟨e, he, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at h1
      exact h1
    · rw [hσ', hσ' y, map_sub, AlgEquiv.symm_apply_apply]
      exact hze

omit [Algebra k L] [Algebra k L'] in
/-- **The field `F^p(c)` under an isomorphism.** A ring isomorphism `σ` maps `L^p(c)` onto `L'^p(σ c)`. -/
theorem pthPowerAdjoin_map (σ : L ≃+* L') (p : ℕ) (c : L) :
    (pthPowerAdjoin p c).map (σ : L →+* L') = pthPowerAdjoin p (σ c) := by
  unfold pthPowerAdjoin
  rw [RingHom.map_field_closure, Set.image_insert_eq]
  have himg : (σ : L →+* L') '' Set.range (fun x : L => x ^ p) =
      Set.range (fun x : L' => x ^ p) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨σ y, (map_pow σ y p).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨σ.symm y ^ p, ⟨σ.symm y, rfl⟩, ?_⟩
      change σ (σ.symm y ^ p) = y ^ p
      rw [map_pow, RingEquiv.apply_symm_apply]
  rw [himg]
  rfl

variable (k) in
/-- **The set `𝒜(F)`.** Definition R4.4 of the research note R4 on Target T3. The element `c` is not a `p`-th power, and there are a rational coordinate system `ζ` of `F` with `m + 1` entries and an index `j` with `F^p(c) = F^p(ζ_j)`. -/
def IsDescentElement {F : Type*} [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (p m : ℕ)
    (c : F) : Prop :=
  (∀ b : F, b ^ p ≠ c) ∧ ∃ ζ : Fin (m + 1) → F, IsRationalCoordinateSystem k v ⊤ ζ ∧
    ∃ j, pthPowerAdjoin p c = pthPowerAdjoin p (ζ j)

/-- **The set `𝒜` under an isomorphism.** The proof of Lemma R4.6, part 2, of the research note R4. Let `σ : L → L'` be an isomorphism of fields over `k` with `w' ∘ σ = w`. If `c ∈ 𝒜(L)`, then `σ c ∈ 𝒜(L')`. -/
theorem IsDescentElement.map_algEquiv (σ : L ≃ₐ[k] L') (hσ : ∀ x, w' (σ x) = w x) {p m : ℕ}
    {c : L} (h : IsDescentElement k w p m c) : IsDescentElement k w' p m (σ c) := by
  obtain ⟨hc, ζ, hζ, j, hj⟩ := h
  refine ⟨fun b hb => hc (σ.symm b) ?_, σ ∘ ζ, hζ.map_algEquiv σ hσ, j, ?_⟩
  · rw [← map_pow, hb, AlgEquiv.symm_apply_apply]
  · have h1 : (pthPowerAdjoin p c).map (σ.toRingEquiv : L →+* L') =
        (pthPowerAdjoin p (ζ j)).map (σ.toRingEquiv : L →+* L') := by rw [hj]
    rw [pthPowerAdjoin_map, pthPowerAdjoin_map] at h1
    exact h1

/-- **The set `𝒜` is invariant under an isomorphism.** Let `σ : L → L'` be an isomorphism of fields over `k` with `w' ∘ σ = w`. Then `σ c ∈ 𝒜(L')` if and only if `c ∈ 𝒜(L)`. -/
theorem isDescentElement_algEquiv_iff (σ : L ≃ₐ[k] L') (hσ : ∀ x, w' (σ x) = w x) {p m : ℕ}
    {c : L} : IsDescentElement k w' p m (σ c) ↔ IsDescentElement k w p m c := by
  refine ⟨fun h => ?_, fun h => h.map_algEquiv σ hσ⟩
  have h1 := h.map_algEquiv σ.symm fun x => by rw [← hσ (σ.symm x), AlgEquiv.apply_symm_apply]
  rwa [AlgEquiv.symm_apply_apply] at h1

/-- **Corollary A7.7, the claim on `𝒜`.** Research note A7, Corollary A7.7. Let `φ` be an automorphism of `K` over `k` that keeps the values, let `E` be an intermediate field of `K` over `k`, and let `σ : E → φ(E)` be the restriction of `φ`. With the restrictions of the valuation of `K`, `σ c ∈ 𝒜(φ(E))` if and only if `c ∈ 𝒜(E)`. -/
theorem isDescentElement_map_iff {K : Type*} [Field K] [Algebra k K] [Valued K ℝ≥0]
    (φ : K ≃ₐ[k] K) (hv : ∀ x, Valued.v (φ x) = Valued.v x) (E : IntermediateField k K)
    (p m : ℕ) (c : E) :
    IsDescentElement k ((Valued.v : Valuation K ℝ≥0).comap
        (algebraMap (E.map (φ : K →ₐ[k] K)) K)) p m (E.equivMap (φ : K →ₐ[k] K) c) ↔
      IsDescentElement k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) p m c := by
  refine isDescentElement_algEquiv_iff (E.equivMap (φ : K →ₐ[k] K)) fun y => ?_
  rw [Valuation.comap_apply, Valuation.comap_apply]
  change Valued.v (φ (y : K)) = Valued.v (y : K)
  rw [hv]

end Descent

/-! ### Corollary A7.6, part 4 -/

section Conj

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The conjugate derivation.** Corollary A7.6, part 4, of the research note A7. For an automorphism `φ` of `K` over `k` and a derivation `D'`, the derivation `D = φ⁻¹ ∘ D' ∘ φ`. -/
def conjDerivation (φ : K ≃ₐ[k] K) (D' : Derivation k K K) : Derivation k K K :=
  Derivation.mk' (φ.symm.toLinearMap.comp ((D' : K →ₗ[k] K).comp φ.toLinearMap)) fun a b => by
    change φ.symm (D' (φ (a * b))) = a • φ.symm (D' (φ b)) + b • φ.symm (D' (φ a))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul]

variable (φ : K ≃ₐ[k] K) (D' : Derivation k K K)

theorem conjDerivation_apply (x : K) : conjDerivation φ D' x = φ.symm (D' (φ x)) :=
  rfl

/-- **The conjugate derivation is not `0`.** `D ≠ 0` if and only if `D' ≠ 0`. -/
theorem conjDerivation_ne_zero_iff : conjDerivation φ D' ≠ 0 ↔ D' ≠ 0 := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · ext x
    have h1 : conjDerivation φ D' (φ.symm x) = 0 := by rw [h, Derivation.zero_apply]
    rw [conjDerivation_apply, AlgEquiv.apply_symm_apply,
      map_eq_zero_iff _ φ.symm.injective] at h1
    rw [h1, Derivation.zero_apply]
  · ext x
    rw [conjDerivation_apply, h, Derivation.zero_apply, map_zero, Derivation.zero_apply]

/-- **The conjugate derivation kills `E`.** `D` kills `E` if and only if `D'` kills `φ(E)`. -/
theorem conjDerivation_apply_eq_zero_iff (E : IntermediateField k K) :
    (∀ e ∈ E, conjDerivation φ D' e = 0) ↔ ∀ e ∈ E.map (φ : K →ₐ[k] K), D' e = 0 := by
  constructor
  · intro h e he
    rw [IntermediateField.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact (map_eq_zero_iff _ φ.symm.injective).mp (h x hx)
  · intro h e he
    rw [conjDerivation_apply, h (φ e) ⟨e, he, rfl⟩, map_zero]

/-- **The ring `k[φ⁻¹ ∘ ζ]`.** `x ∈ k[φ⁻¹ ∘ ζ]` if and only if `φ x ∈ k[ζ]`. So `k[φ⁻¹ ∘ ζ] = φ⁻¹(k[ζ])`. -/
theorem mem_adjoin_symm_comp_iff {ι : Type*} (ζ : ι → K) (x : K) :
    x ∈ Algebra.adjoin k (Set.range (φ.symm ∘ ζ)) ↔ φ x ∈ Algebra.adjoin k (Set.range ζ) := by
  have h := Algebra.adjoin_image k (φ.symm : K →ₐ[k] K) (Set.range ζ)
  rw [← Set.range_comp] at h
  change x ∈ Algebra.adjoin k (Set.range ((φ.symm : K →ₐ[k] K) ∘ ζ)) ↔ _
  rw [h, Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change φ (φ.symm y) ∈ _
    rwa [AlgEquiv.apply_symm_apply]
  · intro hx
    exact ⟨φ x, hx, φ.symm_apply_apply x⟩

/-- **The conjugate derivation keeps the ring.** If `D'(k[ζ]) ⊆ k[ζ]`, then `D(k[φ⁻¹ ∘ ζ]) ⊆ k[φ⁻¹ ∘ ζ]`. -/
theorem conjDerivation_mem_adjoin {ι : Type*} {ζ : ι → K}
    (hD' : ∀ f ∈ Algebra.adjoin k (Set.range ζ), D' f ∈ Algebra.adjoin k (Set.range ζ)) {f : K}
    (hf : f ∈ Algebra.adjoin k (Set.range (φ.symm ∘ ζ))) :
    conjDerivation φ D' f ∈ Algebra.adjoin k (Set.range (φ.symm ∘ ζ)) := by
  rw [mem_adjoin_symm_comp_iff, conjDerivation_apply, AlgEquiv.apply_symm_apply]
  exact hD' _ ((mem_adjoin_symm_comp_iff φ ζ f).mp hf)

/-- **Corollary A7.6, part 4.** Research note A7, Corollary A7.6, part 4, with the ring `k[ζ]` in the place of `k[[ζ]]`. Let `φ` be an automorphism of `K` over `k` that keeps the values, let `ζ` be a rational coordinate system of `K`, and let `E` be an intermediate field of `K` over `k`. Let `D' ≠ 0` be a derivation that kills `E' = φ(E)` with `D'(k[ζ]) ⊆ k[ζ]`. Put `ψ = φ⁻¹` and `D = ψ ∘ D' ∘ φ`. Then `ψ ∘ ζ` is a rational coordinate system with `k[ψ ∘ ζ] = ψ(k[ζ])`, `D ≠ 0` kills `E`, and `D(k[ψ ∘ ζ]) ⊆ k[ψ ∘ ζ]`. -/
theorem exists_conj_line [Valued K ℝ≥0] (hv : ∀ x, Valued.v (φ x) = Valued.v x) {m : ℕ}
    {ζ : Fin (m + 1) → K} (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    (E : IntermediateField k K) (hD'0 : D' ≠ 0)
    (hD'E : ∀ e ∈ E.map (φ : K →ₐ[k] K), D' e = 0)
    (hD'A : ∀ f ∈ Algebra.adjoin k (Set.range ζ), D' f ∈ Algebra.adjoin k (Set.range ζ)) :
    IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ (φ.symm ∘ ζ) ∧
      (∀ x, x ∈ Algebra.adjoin k (Set.range (φ.symm ∘ ζ)) ↔
        φ x ∈ Algebra.adjoin k (Set.range ζ)) ∧
      conjDerivation φ D' ≠ 0 ∧ (∀ e ∈ E, conjDerivation φ D' e = 0) ∧
      ∀ f ∈ Algebra.adjoin k (Set.range (φ.symm ∘ ζ)),
        conjDerivation φ D' f ∈ Algebra.adjoin k (Set.range (φ.symm ∘ ζ)) :=
  ⟨hζ.map_algEquiv φ.symm fun x => by rw [← hv (φ.symm x), AlgEquiv.apply_symm_apply],
    mem_adjoin_symm_comp_iff φ ζ, (conjDerivation_ne_zero_iff φ D').mpr hD'0,
    (conjDerivation_apply_eq_zero_iff φ D' E).mpr hD'E,
    fun _ hf => conjDerivation_mem_adjoin φ D' hD'A hf⟩

end Conj

/-! ### Link L1 without a given `p`-basis of `E` -/

section Line

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]
  [Valued K ℝ≥0] [hK : (Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K]

/-- **Link L1 of A11 with the claims of Corollary A7.7.** Let `K` be a complete valued field of rank one and characteristic `p` with a finite `p`-basis `ξ`, let `k` be a perfect field with an algebra map into `K`, and let `ζ` be a family such that `k(ζ)` is dense in `K`. Let `E` be an intermediate field of `K` over `k` that is `K^p(ξ_i : i ∈ s)`. Then there are a `p`-basis `w` with `w_i = ξ_i` for `i ∉ s` and `w_i ∈ k[ζ]` for `i ∈ s`, and an intermediate field `E' = K^p(w_i : i ∈ s)`, such that:
* `E'` is the closure of `k(ζ_l^p, w_i : i ∈ s)`;
* some isomorphism `σ : E → E'` over `k` keeps the values;
* `E` is a rational complete field of rational rank `n` if and only if `E'` is one;
* `c ∈ 𝒜(E)` if and only if `σ c ∈ 𝒜(E')`. -/
theorem exists_polynomial_transport (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [Algebra k K] {ξ : ι → K} (hξ : IsPBasisFamily p ξ) (s : Set ι)
    {κ : Type*} {ζ : κ → K}
    (hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield)
    (E : IntermediateField k K)
    (hE : ∀ x, x ∈ E ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (ξ '' s)) :
    ∃ w : ι → K, IsPBasisFamily p w ∧ (∀ i ∉ s, w i = ξ i) ∧
      (∀ i ∈ s, w i ∈ Algebra.adjoin k (Set.range ζ)) ∧
      ∃ E' : IntermediateField k K,
        (∀ x, x ∈ E' ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (w '' s)) ∧
        E'.toSubfield = approxSubfield (Valued.v : Valuation K ℝ≥0)
          (IntermediateField.adjoin k (Set.range (fun l => ζ l ^ p) ∪ w '' s)).toSubfield ∧
        ∃ σ : E ≃ₐ[k] E', (∀ y : E, Valued.v ((σ y : E') : K) = Valued.v (y : K)) ∧
          (∀ n : ℕ,
            IsRationalCompleteField k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) n ↔
              IsRationalCompleteField k
                ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E' K)) n) ∧
          ∀ (n : ℕ) (c : E),
            IsDescentElement k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) p n c ↔
              IsDescentElement k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E' K)) p n
                (σ c) := by
  classical
  have : ExpChar k p := ExpChar.prime hp.out
  obtain ⟨c', hc', φ, -, hv, hmem, hb⟩ := exists_polynomial_algEquiv k hξ s hd
  set w := s.piecewise c' ξ
  have himg : w '' s = c' '' s := Set.image_congr fun i hi => Set.piecewise_eq_of_mem _ _ _ hi
  have hE' : ∀ x, x ∈ E.map (φ : K →ₐ[k] K) ↔
      x ∈ IntermediateField.adjoin (pthPowers K p) (w '' s) := by
    intro x
    rw [himg, IntermediateField.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmem y).mp ((hE y).mp hy)
    · intro hx
      refine ⟨φ.symm x, (hE _).mpr ((hmem _).mpr ?_), φ.apply_symm_apply x⟩
      rwa [AlgEquiv.apply_symm_apply]
  refine ⟨w, hb, fun i hi => Set.piecewise_eq_of_notMem _ _ _ hi, fun i hi => ?_,
    E.map (φ : K →ₐ[k] K), hE', ?_, E.equivMap (φ : K →ₐ[k] K), fun y => hv y,
    fun n => (isRationalCompleteField_map_iff φ hv E n).symm,
    fun n c => (isDescentElement_map_iff φ hv E p n c).symm⟩
  · change s.piecewise c' ξ i ∈ _
    rw [Set.piecewise_eq_of_mem _ _ _ hi]
    exact hc' i hi
  · rw [approxSubfield_adjoin_eq k hd hb s]
    ext x
    exact hE' x

/-- **Link L1 of A11 for each field `E` with `K^p ⊆ E`.** Let `K`, `k`, `ξ` and `ζ` be as in `exists_polynomial_transport`, and let `E` be an intermediate field of `K` over `k` with `K^p ⊆ E`. Then `E = K^p(ξ'_i : i ∈ s)` for a `p`-basis `ξ'` and a set `s` of slots (Step 1 of Theorem A7.5), and the conclusions of `exists_polynomial_transport` hold for `ξ'` and `s`. -/
theorem exists_polynomial_line_of_pow_mem (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [Algebra k K] {ξ : ι → K} (hξ : IsPBasisFamily p ξ) {κ : Type*} {ζ : κ → K}
    (hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield)
    (E : IntermediateField k K) (hE : ∀ x : K, x ^ p ∈ E) :
    ∃ ξ' : ι → K, IsPBasisFamily p ξ' ∧ ∃ s : Set ι,
      (∀ x, x ∈ E ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (ξ' '' s)) ∧
      ∃ w : ι → K, IsPBasisFamily p w ∧ (∀ i ∉ s, w i = ξ' i) ∧
        (∀ i ∈ s, w i ∈ Algebra.adjoin k (Set.range ζ)) ∧
        ∃ E' : IntermediateField k K,
          (∀ x, x ∈ E' ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (w '' s)) ∧
          E'.toSubfield = approxSubfield (Valued.v : Valuation K ℝ≥0)
            (IntermediateField.adjoin k (Set.range (fun l => ζ l ^ p) ∪ w '' s)).toSubfield ∧
          ∃ σ : E ≃ₐ[k] E', (∀ y : E, Valued.v ((σ y : E') : K) = Valued.v (y : K)) ∧
            (∀ n : ℕ,
              IsRationalCompleteField k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) n ↔
                IsRationalCompleteField k
                  ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E' K)) n) ∧
            ∀ (n : ℕ) (c : E),
              IsDescentElement k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) p n c ↔
                IsDescentElement k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E' K)) p n
                  (σ c) := by
  obtain ⟨ξ', hξ', s, -, hs⟩ := hξ.exists_adjoin_eq (toPth E hE)
  have hEs : ∀ x, x ∈ E ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (ξ' '' s) := fun x => by
    rw [← hs]
    exact Iff.rfl
  exact ⟨ξ', hξ', s, hEs, exists_polynomial_transport k hξ' s hd E hEs⟩

/-- **Link L1 of A11 for a field `E` with `[K : E] = p`.** Corollary A7.6, parts 1 and 2, and Corollary A7.7. Let `K`, `k`, `ξ` and `ζ` be as in `exists_polynomial_transport`, and let `E` be an intermediate field of `K` over `k` with `K^p ⊆ E` and `[K : E] = p`. Then `E = K^p(ξ'_i : i ≠ j)` for a `p`-basis `ξ'` and an index `j`, and the conclusions of `exists_polynomial_transport` hold for `ξ'` and `s = {j}ᶜ`. -/
theorem exists_polynomial_line_of_finrank_eq (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [Algebra k K] {ξ : ι → K} (hξ : IsPBasisFamily p ξ) {κ : Type*} {ζ : κ → K}
    (hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield)
    (E : IntermediateField k K) (hE : ∀ x : K, x ^ p ∈ E) (hfin : finrank E K = p) :
    ∃ ξ' : ι → K, IsPBasisFamily p ξ' ∧ ∃ j : ι,
      (∀ x, x ∈ E ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (ξ' '' {j}ᶜ)) ∧
      ∃ w : ι → K, IsPBasisFamily p w ∧ w j = ξ' j ∧
        (∀ i ≠ j, w i ∈ Algebra.adjoin k (Set.range ζ)) ∧
        ∃ E' : IntermediateField k K,
          (∀ x, x ∈ E' ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (w '' {j}ᶜ)) ∧
          E'.toSubfield = approxSubfield (Valued.v : Valuation K ℝ≥0)
            (IntermediateField.adjoin k
              (Set.range (fun l => ζ l ^ p) ∪ w '' {j}ᶜ)).toSubfield ∧
          ∃ σ : E ≃ₐ[k] E', (∀ y : E, Valued.v ((σ y : E') : K) = Valued.v (y : K)) ∧
            (∀ n : ℕ,
              IsRationalCompleteField k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) n ↔
                IsRationalCompleteField k
                  ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E' K)) n) ∧
            ∀ (n : ℕ) (c : E),
              IsDescentElement k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) p n c ↔
                IsDescentElement k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E' K)) p n
                  (σ c) := by
  obtain ⟨ξ', hξ', j, hj⟩ := exists_adjoin_compl_eq_of_finrank_eq hξ hE hfin
  obtain ⟨w, hw, hfix, hpoly, rest⟩ := exists_polynomial_transport k hξ' {j}ᶜ hd E hj
  exact ⟨ξ', hξ', j, hj, w, hw, hfix j (by simp), fun i hi => hpoly i hi, rest⟩

/-- **Link L1 of A11 for a rational coordinate system and `[K : E] = p`.** Let `K` be a complete valued field of rank one and characteristic `p` in the analytic regime, `[K : K^p] = p ^ (m + 1)`, let `k` be a perfect field with an algebra map into `K`, and let `ζ` be a rational coordinate system of `K` over `k`. Let `E` be an intermediate field of `K` over `k` with `K^p ⊆ E` and `[K : E] = p`. Then `E = K^p(ξ'_i : i ≠ j)` for a `p`-basis `ξ'`, and there are a `p`-basis `w` with `w_i ∈ k[ζ]` for `i ≠ j` and an intermediate field `E' = K^p(w_i : i ≠ j)` that is the closure of `k(ζ^p, w_i : i ≠ j)`, with an isomorphism `E → E'` over `k` that keeps the values, so that rationality and `𝒜` move between `E` and `E'`. -/
theorem exists_polynomial_line_of_isRationalCoordinateSystem_of_finrank_eq (k : Type*) [Field k]
    [CharP k p] [PerfectRing k p] [Algebra k K] {m : ℕ} {ζ : Fin (m + 1) → K}
    (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    (hdeg : IsAnalyticRegime K p m) (E : IntermediateField k K) (hE : ∀ x : K, x ^ p ∈ E)
    (hfin : finrank E K = p) :
    ∃ ξ' : Fin (m + 1) → K, IsPBasisFamily p ξ' ∧ ∃ j : Fin (m + 1),
      (∀ x, x ∈ E ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (ξ' '' {j}ᶜ)) ∧
      ∃ w : Fin (m + 1) → K, IsPBasisFamily p w ∧ w j = ξ' j ∧
        (∀ i ≠ j, w i ∈ Algebra.adjoin k (Set.range ζ)) ∧
        ∃ E' : IntermediateField k K,
          (∀ x, x ∈ E' ↔ x ∈ IntermediateField.adjoin (pthPowers K p) (w '' {j}ᶜ)) ∧
          E'.toSubfield = approxSubfield (Valued.v : Valuation K ℝ≥0)
            (IntermediateField.adjoin k
              (Set.range (fun l => ζ l ^ p) ∪ w '' {j}ᶜ)).toSubfield ∧
          ∃ σ : E ≃ₐ[k] E', (∀ y : E, Valued.v ((σ y : E') : K) = Valued.v (y : K)) ∧
            (∀ n : ℕ,
              IsRationalCompleteField k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) n ↔
                IsRationalCompleteField k
                  ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E' K)) n) ∧
            ∀ (n : ℕ) (c : E),
              IsDescentElement k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E K)) p n c ↔
                IsDescentElement k ((Valued.v : Valuation K ℝ≥0).comap (algebraMap E' K)) p n
                  (σ c) := by
  have : ExpChar k p := ExpChar.prime hp.out
  have hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield := fun z y hy => by
    obtain ⟨c, hc, h⟩ := hζ.2.2.2.2 ⟨z, trivial⟩ ⟨y, trivial⟩
      (fun h => hy (congrArg Subtype.val h))
    exact ⟨c.1, hc, h⟩
  exact exists_polynomial_line_of_finrank_eq k (hζ.isPBasisFamily k hdeg) hd E hE hfin

end Line

end T3PolynomialLine

end Singularity
