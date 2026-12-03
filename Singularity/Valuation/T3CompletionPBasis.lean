/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionDegree
import Singularity.Algebra.PIndependence
import Singularity.Valuation.TameCorankOne

/-!
# The `p`-basis of the completion and the bound `s ≤ d`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), step B3 of the proof tree. It continues `Singularity/Valuation/T3CompletionDegree.lean`. It proves Lemma 7.2.3 of Volume 9 of the handbook (Lemma 6.1.3) in full: the `p`-basis of `F` generates the completion `F̂` over `F̂^p`, a maximal `p`-independent subfamily of it is a `p`-basis of `F̂`, and `s ≤ d ≤ m + 1`. It also proves Remark 7.2.20 (Remark 6.8.15) and the first step of Corollary 7.2.18, items 1 and 5 (Corollary 6.8.14).

The valuations take values in `ℝ≥0`, as in `Singularity/Valuation/T3CompletionDegree.lean`. The `p`-monomials, the `p`-independent sets and the `p`-bases are those of `Singularity/Algebra/PBasis.lean` and `Singularity/Algebra/PIndependence.lean`, over the prime field `⊥ : Subfield K`. Then the ring `L = k K^p` of these files is `K^p` (`pSubring_bot_eq`). The integer `s` is the dimension of `Γ/pΓ` over `F_p`. The condition `s ≥ n` is the existence of `n` values that are independent modulo `p` (`Singularity.IsIndependentModP`), as in `Singularity/Valuation/TameCorankOne.lean`.

## Main definitions

* `Singularity.T3CompletionDegree.valueGroup K`: the value group `Γ_K` of a valued field `K`, as a subgroup of `ℝ≥0ˣ`.
* `Singularity.T3CompletionDegree.valuationUnits K`: the map `Kˣ → Γ_K`.

## Main results

* `Singularity.T3CompletionDegree.pSubring_bot_eq`: the ring `L = k K^p` of `Singularity/Algebra/PBasis.lean` for the prime field `k` is `K^p`. So `p`-independence over the prime field is linear independence of the `p`-monomials over `K^p` (`isPIndependent_bot_iff`, `isPBasis_bot_iff`), and `[K : K^p] = p ^ |B|` for a `p`-basis `B` (`pDegree_eq_of_isPBasis`).
* `Singularity.T3CompletionDegree.isPBasis_of_maximal` and `Singularity.T3CompletionDegree.exists_isPBasis_subset`: Lemma 7.2.2, part 3, the last claim. If the `p`-monomials of a finite set `B` span `K` over `K^p`, then each maximal `p`-independent subset of `B` is a `p`-basis of `K`.
* `Singularity.T3CompletionDegree.pDegree_eq_pow_card_iff`: in this case `[K : K^p] = p ^ |B|` if and only if `B` is `p`-independent.
* `Singularity.T3CompletionDegree.span_pMonomial_image_eq_top`: Lemma 7.2.2, part 2, for the `p`-monomials. If `f : E →+* K` has a dense image in a complete field `K` and `E = E^p(B)`, then `K = K^p(f B)`.
* `Singularity.T3CompletionDegree.pBasis_completion`: Lemma 7.2.3, parts 1 and 2 (Lemma 6.1.3). Let `B` be a `p`-basis of `F`. Then `F̂ = F̂^p(B)`, some subset `C` of `B` is a `p`-basis of `F̂`, `[F̂ : F̂^p] = p ^ |C|`, and `[F̂ : F̂^p] = p ^ |B|` if and only if `B` is `p`-independent in `F̂`.
* `Singularity.T3CompletionDegree.card_pBasis_eq_of_isAnalyticRegime`: in the analytic regime `[F : F^p] = p ^ (m + 1)`, each `p`-basis of `F` has `m + 1` elements.
* `Singularity.T3CompletionDegree.linearIndependent_monomial_of_isIndependentModP` and `Singularity.T3CompletionDegree.pow_card_le_pDegree`: if `n` values of `K` are independent modulo `p`, then `p ^ n ≤ [K : K^p]`. This is the fundamental inequality `[K : K^p] ≥ [Γ_K : pΓ_K]` in the form that Lemma 7.2.3, part 3, uses.
* `Singularity.T3CompletionDegree.valueGroup_completion`: the completion `F̂` has the value group of `F` (fact (F4), second claim).
* `Singularity.T3CompletionDegree.card_le_of_pDegree_completion_eq`: Lemma 7.2.3, part 3 (`s ≤ d`). If `[F̂ : F̂^p] = p ^ d` and `n` values of `F` are independent modulo `p`, then `n ≤ d`.
* `Singularity.T3CompletionDegree.exists_pDegree_completion_eq_pow`: Lemma 7.2.3 in one statement. In the analytic regime `[F : F^p] = p ^ (m + 1)`, there is `d` with `[F̂ : F̂^p] = p ^ d`, `d ≤ m + 1`, and `n ≤ d` for each family of `n` values of `F` that are independent modulo `p`.
* `Singularity.T3CompletionDegree.pDegree_completion_eq_iff_linearIndependent` and `Singularity.T3CompletionDegree.isAnalyticRegime_completion_iff`: Corollary 7.2.18, the first step of the proof that items 1 and 5 are equivalent (Corollary 6.8.14). If `[F : F^p] = p ^ (m + 1)`, then `d = m + 1` if and only if a basis of `F` over `F^p` stays linearly independent over `F̂^p`, that is, `F` and `F̂^p` are linearly disjoint over `F^p`.
* `Singularity.T3CompletionDegree.exists_pDegree_completion_eq_pow_le_of_mem`: Remark 7.2.20 (Remark 6.8.15). If `F ∩ F̂^p ≠ F^p`, then `d ≤ m`.

## The proof

The ring `k K^p` for the prime field `k` contains `K^p`, and the prime field is in `K^p`. So the two are equal, and the results of `Singularity/Algebra/PIndependence.lean` apply to `K^p`. Let the `p`-monomials of `B` span `K` and let `C ⊆ B` be `p`-independent and maximal. If `b ∈ B` is not in `K^p(C)`, then `C ∪ {b}` is `p`-independent (`finrank_adjoin_insert`), which is false. So `B ⊆ K^p(C)`, and `K = K^p(B) = K^p(C)`. For the completion, Lemma 7.2.2, part 2 (`span_image_eq_top`), shows that the images of the `p`-monomials of `B` span `F̂` over `F̂^p`, and each such image is a product of powers of elements of the image of `B`.

For `s ≤ d`, let `x_1, ..., x_n` be elements whose values are independent modulo `p`. If `a, b ∈ K^p` are not zero and `v (a x^α) = v (b x^β)` for exponents `α, β` with entries less than `p`, then `∑ (α_i - β_i) v (x_i)` is `p` times a value, so `p` divides each `α_i - β_i`, and `α = β`. So the nonzero terms of a sum `∑ c_α x^α` with `c_α ∈ K^p` have pairwise different values. The value of the sum is the largest of them, and it is not `0`. So the `p ^ n` monomials `x^α` are linearly independent over `K^p`. The completion has the same value group as `F`, because each nonzero element of `F̂` has the value of an element of `F` (`Valued.exists_coe_eq_v`).

## The scope

* The handbook states Lemma 7.2.3 for a field `F` of the Setting (Definition 7.1.1), and it gets `[F : F^p] = p ^ (m + 1)` from the quoted fact (F3). Here the hypothesis is the analytic regime `[F : F^p] = p ^ (m + 1)` (`IsAnalyticRegime F p m`), or the existence of a finite `p`-basis. The function field and the residue field do not enter.
* The fundamental inequality (F4) is used only in the form `p ^ n ≤ [K : K^p]` for `n` values that are independent modulo `p`. This form is proved here. The general inequality `[L : K] ≥ e f` is not proved here.
* Theorem 7.2.15 (Theorem 6.8.12) and Corollary 7.2.16 (Corollary 6.8.13) are not proved here. They need the analytic bounds of Section 3.52, henselizations in a completion of an algebraic closure, and Theorem 7.2.12.
* Of Corollary 7.2.18 (Corollary 6.8.14), only the first step of the proof that items 1 and 5 are equivalent is proved here. Items 2, 3 and 4 need Theorem 7.3.12, Corollary 7.2.13 and Theorem 7.2.15. The rest of item 5 needs the Frobenius map of an algebraically closed field that contains `F̂`, and the separability criterion of MacLane for extensions that are not algebraic.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: Lemma 7.2.2, parts 2 and 3, Lemma 7.2.3 (Lemma 6.1.3), with the quoted fact (F4), Corollary 7.2.18 (Corollary 6.8.14) and Remark 7.2.20 (Remark 6.8.15).
* The handbook, Volume 1, Definition 6.2.1 and Lemma 6.2.2 (the `p`-bases).
-/

open scoped NNReal

open Module Singularity.Algebra

namespace Singularity

namespace T3CompletionDegree

section PBasis

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **The ring `k K^p` for the prime field is `K^p`.** Let `K` have characteristic `p`. The subring `pSubring (⊥ : Subfield K) p` of `Singularity/Algebra/PBasis.lean`, which the prime field and the `p`-th powers generate, is the subfield `K^p`. -/
theorem pSubring_bot_eq : pSubring (K := K) (⊥ : Subfield K) p = (pthPowers K p).toSubring := by
  refine le_antisymm (Subring.closure_le.mpr ?_) ?_
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (bot_le : (⊥ : Subfield K) ≤ pthPowers K p) a.2
    · exact pow_mem_pthPowers p a
  · intro x hx
    have hx' : x ∈ (pthPowers K p : Set K) := hx
    rw [coe_pthPowers_eq_range] at hx'
    obtain ⟨a, rfl⟩ := hx'
    exact pow_mem_pSubring a

/-- **The degree over `k K^p` is the `p`-degree.** For the prime field `k`, the degree of `K` over `k K^p` is `[K : K^p]`. -/
theorem finrank_pSubring_bot : finrank (pSubring (K := K) (⊥ : Subfield K) p) K = pDegree K p := by
  rw [pSubring_bot_eq]
  rfl

/-- **Linear independence over `k K^p` and over `K^p`.** For the prime field `k`, a family is linearly independent over `k K^p` if and only if it is linearly independent over `K^p`. -/
theorem linearIndependent_pSubring_bot_iff {ι : Type*} (f : ι → K) :
    LinearIndependent (pSubring (K := K) (⊥ : Subfield K) p) f ↔
      LinearIndependent (pthPowers K p) f := by
  rw [pSubring_bot_eq]
  rfl

/-- **The span over `k K^p` and over `K^p`.** For the prime field `k`, the span of a set over `k K^p` and its span over `K^p` have the same elements. -/
theorem mem_span_pSubring_bot_iff (s : Set K) (x : K) :
    x ∈ Submodule.span (pSubring (K := K) (⊥ : Subfield K) p) s ↔
      x ∈ Submodule.span (pthPowers K p) s := by
  rw [pSubring_bot_eq]
  rfl

/-- **A spanning set over `k K^p` and over `K^p`.** For the prime field `k`, a set spans `K` over `k K^p` if and only if it spans `K` over `K^p`. -/
theorem span_pSubring_bot_eq_top_iff (s : Set K) :
    Submodule.span (pSubring (K := K) (⊥ : Subfield K) p) s = ⊤ ↔
      Submodule.span (pthPowers K p) s = ⊤ := by
  simp only [Submodule.eq_top_iff', mem_span_pSubring_bot_iff]

/-- **`p`-independence over the prime field.** A finite set `B` is `p`-independent over the prime field if and only if its `p`-monomials are linearly independent over `K^p`. -/
theorem isPIndependent_bot_iff (B : Finset K) :
    IsPIndependent (⊥ : Subfield K) p B ↔
      LinearIndependent (pthPowers K p) (pMonomial (p := p) B) := by
  unfold IsPIndependent
  exact linearIndependent_pSubring_bot_iff _

/-- **`p`-bases over the prime field.** A finite set `B` is a `p`-basis of `K` over the prime field if and only if its `p`-monomials are a basis of `K` over `K^p`. This is the definition of a `p`-basis in Volume 9, Section 7.2, of the handbook. -/
theorem isPBasis_bot_iff (B : Finset K) :
    IsPBasis (⊥ : Subfield K) p B ↔
      LinearIndependent (pthPowers K p) (pMonomial (p := p) B) ∧
        Submodule.span (pthPowers K p) (Set.range (pMonomial (p := p) B)) = ⊤ := by
  unfold IsPBasis
  rw [top_le_iff, linearIndependent_pSubring_bot_iff, span_pSubring_bot_eq_top_iff]

/-- **The `p`-degree of a field with a `p`-basis.** If `B` is a finite `p`-basis of `K`, then `[K : K^p] = p ^ |B|`. -/
theorem pDegree_eq_of_isPBasis {B : Finset K} (hB : IsPBasis (⊥ : Subfield K) p B) :
    pDegree K p = p ^ B.card :=
  finrank_pSubring_bot.symm.trans (finrank_pSubring_eq hB)

/-- **A maximal `p`-independent subset is a `p`-basis.** Volume 9, Lemma 7.2.2, part 3, the last claim, of the handbook. Let the `p`-monomials of a finite set `B` span `K` over `K^p`, that is `K = K^p(B)`. Let `C ⊆ B` be `p`-independent, such that no `b ∈ B ∖ C` keeps `C ∪ {b}` `p`-independent. Then `C` is a `p`-basis of `K`. -/
theorem isPBasis_of_maximal [DecidableEq K] {B C : Finset K}
    (hB : Submodule.span (pthPowers K p) (Set.range (pMonomial (p := p) B)) = ⊤)
    (hC : IsPIndependent (⊥ : Subfield K) p C)
    (hmax : ∀ b ∈ B, IsPIndependent (⊥ : Subfield K) p (insert b C) → b ∈ C) :
    IsPBasis (⊥ : Subfield K) p C := by
  refine ⟨hC, ?_⟩
  set L := pSubring (K := K) (⊥ : Subfield K) p
  have hsub : (B : Set K) ⊆ IntermediateField.adjoin L (C : Set K) := by
    intro b hb
    by_contra hbC
    have hbC' : b ∉ C := fun h => hbC (IntermediateField.subset_adjoin _ _ h)
    have hins : IsPIndependent (⊥ : Subfield K) p (insert b C) := by
      rw [isPIndependent_iff_finrank] at hC ⊢
      rw [finrank_adjoin_insert hbC, hC, Finset.card_insert_of_notMem hbC', pow_succ']
    exact hbC' (hmax b hb hins)
  have hBtop : Subalgebra.toSubmodule (Algebra.adjoin L (B : Set K)) = ⊤ := by
    rw [← span_pMonomial_eq]
    exact (span_pSubring_bot_eq_top_iff _).mpr hB
  have hle : Algebra.adjoin L (B : Set K) ≤ Algebra.adjoin L (C : Set K) := by
    rw [← adjoin_toSubalgebra_pSubring (S := (C : Set K))]
    exact Algebra.adjoin_le hsub
  rw [span_pMonomial_eq]
  intro x _
  have hx : x ∈ Subalgebra.toSubmodule (Algebra.adjoin L (B : Set K)) := hBtop ▸ Submodule.mem_top
  exact hle hx

omit [CharP K p] in
/-- **The empty set is `p`-independent.** -/
theorem isPIndependent_empty : IsPIndependent (⊥ : Subfield K) p (∅ : Finset K) := by
  rw [isPIndependent_iff_finrank]
  simp [IntermediateField.adjoin_empty]

/-- **A spanning set contains a `p`-basis.** Volume 9, Lemma 7.2.2, part 3, of the handbook. If the `p`-monomials of a finite set `B` span `K` over `K^p`, then some subset `C` of `B` is a `p`-basis of `K`, and `[K : K^p] = p ^ |C|`. -/
theorem exists_isPBasis_subset {B : Finset K}
    (hB : Submodule.span (pthPowers K p) (Set.range (pMonomial (p := p) B)) = ⊤) :
    ∃ C ⊆ B, IsPBasis (⊥ : Subfield K) p C ∧ pDegree K p = p ^ C.card := by
  classical
  have hne : (B.powerset.filter (IsPIndependent (⊥ : Subfield K) p)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset B, isPIndependent_empty⟩⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  have hCB : IsPBasis (⊥ : Subfield K) p C := by
    refine isPBasis_of_maximal hB hC.2 fun b hb hins => ?_
    by_contra hbC
    have h := hmax (insert b C) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hb hC.1), hins⟩)
    rw [Finset.card_insert_of_notMem hbC] at h
    omega
  exact ⟨C, hC.1, hCB, pDegree_eq_of_isPBasis hCB⟩

/-- **The `p`-degree of a field with a finite generating set.** Volume 9, Lemma 7.2.2, part 3, of the handbook. If the `p`-monomials of a finite set `B` span `K` over `K^p`, then `[K : K^p] = p ^ |B|` if and only if `B` is `p`-independent. -/
theorem pDegree_eq_pow_card_iff {B : Finset K}
    (hB : Submodule.span (pthPowers K p) (Set.range (pMonomial (p := p) B)) = ⊤) :
    pDegree K p = p ^ B.card ↔ IsPIndependent (⊥ : Subfield K) p B := by
  classical
  rw [isPIndependent_bot_iff, linearIndependent_iff_card_eq_finrank_span, Set.finrank, hB,
    finrank_top, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact eq_comm

end PBasis

section Dense

variable {K : Type*} [Field K] [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]
  {p : ℕ} [Fact p.Prime] [CharP K p] [CompleteSpace K]
  {E : Type*} [Field E]

/-- **The `p`-monomials of a dense subfield.** Volume 9, Lemma 7.2.2, part 2, of the handbook, for the `p`-monomials. Let `K` be a complete valued field of rank one and characteristic `p`, and let `f : E →+* K` have a dense image. If the `p`-monomials of a finite set `B` span `E` over `E^p`, then the `p`-monomials of `f B` span `K` over `K^p`. -/
theorem span_pMonomial_image_eq_top [DecidableEq K] (f : E →+* K) (hf : DenseRange f)
    {B : Finset E} (hB : Submodule.span (pthPowers E p) (Set.range (pMonomial (p := p) B)) = ⊤) :
    Submodule.span (pthPowers K p) (Set.range (pMonomial (p := p) (B.image f))) = ⊤ := by
  have h := span_image_eq_top f hf (Set.finite_range _) hB
  rw [eq_top_iff, ← h, Submodule.span_le]
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, ← mem_span_pSubring_bot_iff, span_pMonomial_eq, Subalgebra.mem_toSubmodule,
    pMonomial, map_prod]
  refine Subalgebra.prod_mem _ fun b _ => ?_
  rw [map_pow]
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem f b.2))) _

end Dense

section CompletionPBasis

variable {F : Type*} [Field F] [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **The `p`-basis of the completion.** Volume 9, Lemma 7.2.3, parts 1 and 2, of the handbook (Lemma 6.1.3). Let `F` be a valued field of rank one and characteristic `p`, and let `B` be a finite `p`-basis of `F`. Let `B̂` be the image of `B` in the completion `F̂`.
1. The `p`-monomials of `B̂` span `F̂` over `F̂^p`, that is `F̂ = F̂^p(B)`.
2. Some subset `C` of `B̂` is a `p`-basis of `F̂`, and `[F̂ : F̂^p] = p ^ |C|` with `|C| ≤ |B|`.
3. `[F̂ : F̂^p] = p ^ |B|` if and only if `B̂` is `p`-independent in `F̂`. -/
theorem pBasis_completion [DecidableEq (UniformSpace.Completion F)] {B : Finset F}
    (hB : IsPBasis (⊥ : Subfield F) p B) :
    Submodule.span (pthPowers (UniformSpace.Completion F) p)
        (Set.range (pMonomial (p := p) (B.image ((↑) : F → UniformSpace.Completion F)))) = ⊤ ∧
      (∃ C ⊆ B.image ((↑) : F → UniformSpace.Completion F),
        IsPBasis (⊥ : Subfield (UniformSpace.Completion F)) p C ∧
          pDegree (UniformSpace.Completion F) p = p ^ C.card ∧ C.card ≤ B.card) ∧
      (pDegree (UniformSpace.Completion F) p = p ^ B.card ↔
        IsPIndependent (⊥ : Subfield (UniformSpace.Completion F)) p
          (B.image ((↑) : F → UniformSpace.Completion F))) := by
  have hcard : (B.image ((↑) : F → UniformSpace.Completion F)).card = B.card :=
    Finset.card_image_of_injective _ (UniformSpace.Completion.coe_injective F)
  have hspan : Submodule.span (pthPowers (UniformSpace.Completion F) p)
      (Set.range (pMonomial (p := p) (B.image ((↑) : F → UniformSpace.Completion F)))) = ⊤ := by
    have h := span_pMonomial_image_eq_top (UniformSpace.Completion.coeRingHom (α := F))
      UniformSpace.Completion.denseRange_coe ((isPBasis_bot_iff B).mp hB).2
    have hf : ⇑(UniformSpace.Completion.coeRingHom (α := F)) = ((↑) : F → UniformSpace.Completion F) :=
      rfl
    rwa [hf] at h
  obtain ⟨C, hCB, hC, hdeg⟩ := exists_isPBasis_subset hspan
  refine ⟨hspan, ⟨C, hCB, hC, hdeg, hcard ▸ Finset.card_le_card hCB⟩, ?_⟩
  rw [← pDegree_eq_pow_card_iff hspan, hcard]

/-- **The size of a `p`-basis in the analytic regime.** Volume 9, Lemma 7.2.3, part 1, of the handbook. If `[F : F^p] = p ^ (m + 1)`, then each finite `p`-basis of `F` has `m + 1` elements. -/
theorem card_pBasis_eq_of_isAnalyticRegime {K : Type*} [Field K] [CharP K p] {m : ℕ}
    (h : IsAnalyticRegime K p m) {B : Finset K} (hB : IsPBasis (⊥ : Subfield K) p B) :
    B.card = m + 1 :=
  Nat.pow_right_injective hp.out.two_le ((pDegree_eq_of_isPBasis hB).symm.trans h)

/-- **A field of finite `p`-degree has a `p`-basis.** Volume 1, Lemma 6.2.2, part 2, of the handbook, for the prime field. If `[K : K^p]` is finite, then `K` has a finite `p`-basis. -/
theorem exists_isPBasis_bot {K : Type*} [Field K] [CharP K p]
    [FiniteDimensional (pthPowers K p) K] : ∃ B : Finset K, IsPBasis (⊥ : Subfield K) p B := by
  have hfin : FiniteDimensional (pSubring (K := K) (⊥ : Subfield K) p) K := by
    obtain ⟨s, hs⟩ := (inferInstance : FiniteDimensional (pthPowers K p) K).fg_top
    exact ⟨⟨s, (span_pSubring_bot_eq_top_iff _).mpr hs⟩⟩
  exact exists_isPBasis

end CompletionPBasis

section ValueGroup

variable (K : Type*) [Field K] [Valued K ℝ≥0]

/-- **The value group.** The value group `Γ_K` of a valued field `K` with values in `ℝ≥0`: the group of the values `v x` with `x ≠ 0`, as a subgroup of `ℝ≥0ˣ`. -/
noncomputable def valueGroup : Subgroup ℝ≥0ˣ :=
  (Units.map (Valued.v : Valuation K ℝ≥0).toMonoidWithZeroHom.toMonoidHom).range

/-- **The valuation on the units.** The map `Kˣ → Γ_K`, `x ↦ v x`. -/
noncomputable def valuationUnits : Kˣ →* valueGroup K :=
  (Units.map (Valued.v : Valuation K ℝ≥0).toMonoidWithZeroHom.toMonoidHom).rangeRestrict

variable {K}

/-- **The value of a unit.** The element `valuationUnits K x` of `Γ_K` is `v x`. -/
theorem valuationUnits_apply (x : Kˣ) :
    (((valuationUnits K x : valueGroup K) : ℝ≥0ˣ) : ℝ≥0) = Valued.v (x : K) :=
  rfl

/-- **Each element of the value group is a value.** -/
theorem valuationUnits_surjective : Function.Surjective (valuationUnits K) :=
  MonoidHom.rangeRestrict_surjective _

/-- **The elements of the value group.** A unit `γ` of `ℝ≥0` is in `Γ_K` if and only if it is the value of an element of `K`. -/
theorem mem_valueGroup {γ : ℝ≥0ˣ} : γ ∈ valueGroup K ↔ ∃ x : K, Valued.v x = (γ : ℝ≥0) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact γ.ne_zero hx.symm
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **The values of the `p`-monomials are different.** Let the values `v (x i)` be independent modulo `p` in `Γ_K`. Let `α ≠ β` be exponents with entries less than `p`, and let `a, b ∈ K^p` be nonzero. Then `v (a x^α) ≠ v (b x^β)`. -/
theorem valuation_mul_monomial_ne {ι : Type*} [Fintype ι] {g : ι → Additive (valueGroup K)}
    (hg : IsIndependentModP p g) {x : ι → Kˣ}
    (hx : ∀ i, valuationUnits K (x i) = Additive.toMul (g i)) {α β : ι → Fin p} (hαβ : α ≠ β)
    {a b : K} (ha : a ∈ pthPowers K p) (hb : b ∈ pthPowers K p) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    Valued.v (a * ∏ i, (x i : K) ^ (α i : ℕ)) ≠ Valued.v (b * ∏ i, (x i : K) ^ (β i : ℕ)) := by
  obtain ⟨a', rfl⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers ha
  obtain ⟨b', rfl⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers hb
  have ha' : a' ≠ 0 := fun h => ha0 (by rw [h, zero_pow hp.out.ne_zero])
  have hb' : b' ≠ 0 := fun h => hb0 (by rw [h, zero_pow hp.out.ne_zero])
  intro h
  set A := Units.mk0 a' ha'
  set B := Units.mk0 b' hb'
  have key : valuationUnits K (A ^ p * ∏ i, x i ^ (α i : ℕ)) =
      valuationUnits K (B ^ p * ∏ i, x i ^ (β i : ℕ)) := by
    apply Subtype.ext
    apply Units.ext
    rw [valuationUnits_apply, valuationUnits_apply]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod, Units.val_mk0, A, B]
      using h
  simp only [map_mul, map_pow, map_prod, hx] at key
  have hrel : ∑ i, (((α i : ℕ) : ℤ) - ((β i : ℕ) : ℤ)) • g i =
      p • Additive.ofMul (valuationUnits K B / valuationUnits K A) := by
    apply Additive.toMul.injective
    rw [toMul_sum, toMul_nsmul, toMul_ofMul]
    simp only [toMul_zsmul, zpow_sub, zpow_natCast, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [div_pow, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul, mul_comm]
    exact key
  apply hαβ
  funext i
  apply Fin.ext
  have hα := (α i).isLt
  have hβ := (β i).isLt
  have h0 := Int.eq_zero_of_abs_lt_dvd (hg _ _ hrel i) (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

/-- **Monomials with independent values are `p`-independent.** The fundamental inequality (F4) of Volume 9, Section 7.2, of the handbook, for `K / K^p`, in the form that Lemma 7.2.3, part 3, uses. Let `K` be a valued field of characteristic `p`, and let `x_1, ..., x_n` be units of `K` whose values are independent modulo `p` in `Γ_K`. Then the `p ^ n` monomials `x^α`, with entries of `α` less than `p`, are linearly independent over `K^p`. -/
theorem linearIndependent_monomial_of_isIndependentModP {ι : Type*} [Fintype ι]
    {g : ι → Additive (valueGroup K)} (hg : IsIndependentModP p g) {x : ι → Kˣ}
    (hx : ∀ i, valuationUnits K (x i) = Additive.toMul (g i)) :
    LinearIndependent (pthPowers K p) (fun α : ι → Fin p => ∏ i, (x i : K) ^ (α i : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  obtain ⟨α₀, hα₀⟩ := not_forall.mp hne
  set X : (ι → Fin p) → K := fun α => ∏ i, (x i : K) ^ (α i : ℕ) with hXdef
  have hX : ∀ α, X α ≠ 0 := fun α =>
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (x i).ne_zero
  set S := Finset.univ.filter fun α => c α ≠ 0
  have hS : S.Nonempty := ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα₀⟩⟩
  obtain ⟨α, hαS, hmax⟩ := Finset.exists_max_image S (fun α => Valued.v ((c α : K) * X α)) hS
  have hcα : c α ≠ 0 := (Finset.mem_filter.mp hαS).2
  have hcα' : (c α : K) ≠ 0 := fun h => hcα (Subtype.ext h)
  have hpos : Valued.v ((c α : K) * X α) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero hcα' (hX α)
  have hsum : Valued.v (∑ β, c β • X β) = Valued.v ((c α : K) * X α) := by
    refine (Valued.v : Valuation K ℝ≥0).map_sum_eq_of_lt (Finset.mem_univ α) fun β hβ => ?_
    have hβα : β ≠ α := by simpa using hβ
    show Valued.v ((c β : K) * X β) < _
    by_cases hcβ : c β = 0
    · rw [hcβ, ZeroMemClass.coe_zero, zero_mul, map_zero]
      exact pos_iff_ne_zero.mpr hpos
    · have hβS : β ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcβ⟩
      refine lt_of_le_of_ne (hmax β hβS) ?_
      exact valuation_mul_monomial_ne hg hx hβα (c β).2 (c α).2
        (fun h => hcβ (Subtype.ext h)) hcα'
  rw [hc, map_zero] at hsum
  exact hpos hsum.symm

/-- **The bound `p ^ n ≤ [K : K^p]`.** Volume 9, Lemma 7.2.3, part 3, of the handbook, for one field. Let `K` be a valued field of characteristic `p` with `[K : K^p]` finite. If `n` elements of `Γ_K` are independent modulo `p`, then `p ^ n ≤ [K : K^p]`. -/
theorem pow_card_le_pDegree [FiniteDimensional (pthPowers K p) K] {ι : Type*} [Fintype ι]
    {g : ι → Additive (valueGroup K)} (hg : IsIndependentModP p g) :
    p ^ Fintype.card ι ≤ pDegree K p := by
  classical
  choose x hx using fun i => valuationUnits_surjective (K := K) (Additive.toMul (g i))
  have h := (linearIndependent_monomial_of_isIndependentModP hg hx).fintype_card_le_finrank
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact h

end ValueGroup

section CompletionValueGroup

variable {F : Type*} [Field F] [Valued F ℝ≥0]

/-- **Independence modulo `p` under an isomorphism.** An isomorphism of groups keeps the independence modulo `p`. -/
theorem isIndependentModP_map {p : ℕ} {ι : Type*} [Fintype ι] {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (e : G ≃+ H) {g : ι → G} (hg : IsIndependentModP p g) :
    IsIndependentModP p (fun i => e (g i)) := by
  intro c h hc
  refine hg c (e.symm h) (e.injective ?_)
  rw [map_sum, map_nsmul, e.apply_symm_apply]
  simpa only [map_zsmul] using hc

/-- **The completion has the value group of `F`.** Volume 9, Section 7.2, fact (F4), second claim, of the handbook. The value group of the completion `F̂` is the value group of `F`. -/
theorem valueGroup_completion : valueGroup (UniformSpace.Completion F) = valueGroup F := by
  ext γ
  rw [mem_valueGroup, mem_valueGroup]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨r, hr⟩ := Valued.exists_coe_eq_v x
    exact ⟨r, hr ▸ hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [Valued.valuedCompletion_apply]; exact hx⟩

variable [(Valued.v : Valuation F ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **The bound `p ^ n ≤ [F̂ : F̂^p]`.** Volume 9, Lemma 7.2.3, part 3, of the handbook (Lemma 6.1.3). Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p]` finite. If `n` elements of `Γ_F` are independent modulo `p`, then `p ^ n ≤ [F̂ : F̂^p]`. -/
theorem pow_card_le_pDegree_completion [FiniteDimensional (pthPowers F p) F] {ι : Type*}
    [Fintype ι] {g : ι → Additive (valueGroup F)} (hg : IsIndependentModP p g) :
    p ^ Fintype.card ι ≤ pDegree (UniformSpace.Completion F) p := by
  have : FiniteDimensional (pthPowers (UniformSpace.Completion F) p) (UniformSpace.Completion F) :=
    (pDegree_completion_le (F := F) (p := p)).1
  exact pow_card_le_pDegree (isIndependentModP_map
    (MulEquiv.subgroupCongr (valueGroup_completion (F := F)).symm).toAdditive hg)

/-- **The bound `s ≤ d`.** Volume 9, Lemma 7.2.3, part 3, of the handbook (Lemma 6.1.3). Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p]` finite, and let `[F̂ : F̂^p] = p ^ d`. If `n` elements of `Γ_F` are independent modulo `p`, then `n ≤ d`. For `n = s = dim Γ_F / pΓ_F` this is `s ≤ d`. -/
theorem card_le_of_pDegree_completion_eq [FiniteDimensional (pthPowers F p) F] {d : ℕ}
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) {ι : Type*} [Fintype ι]
    {g : ι → Additive (valueGroup F)} (hg : IsIndependentModP p g) : Fintype.card ι ≤ d :=
  (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (hd ▸ pow_card_le_pDegree_completion hg)

/-- **The bounds `s ≤ d ≤ m + 1`.** Volume 9, Lemma 7.2.3 of the handbook (Lemma 6.1.3), in one statement. Let `F` be a valued field of rank one and characteristic `p` in the analytic regime `[F : F^p] = p ^ (m + 1)`. Then there is `d ≤ m + 1` with `[F̂ : F̂^p] = p ^ d`, and `n ≤ d` for each family of `n` elements of `Γ_F` that are independent modulo `p`. -/
theorem exists_pDegree_completion_eq_pow {m : ℕ} (h : IsAnalyticRegime F p m) :
    ∃ d ≤ m + 1, pDegree (UniformSpace.Completion F) p = p ^ d ∧
      ∀ (ι : Type) [Fintype ι] (g : ι → Additive (valueGroup F)), IsIndependentModP p g →
        Fintype.card ι ≤ d := by
  classical
  have : FiniteDimensional (pthPowers F p) F :=
    Module.finite_of_finrank_pos (h.symm ▸ pow_pos hp.out.pos _)
  obtain ⟨B, hB⟩ := exists_isPBasis_bot (K := F) (p := p)
  obtain ⟨-, ⟨C, -, -, hdeg, hC⟩, -⟩ := pBasis_completion hB
  refine ⟨C.card, (card_pBasis_eq_of_isAnalyticRegime h hB) ▸ hC, hdeg, fun ι _ g hg => ?_⟩
  exact card_le_of_pDegree_completion_eq hdeg hg

end CompletionValueGroup

section LinearDisjoint

variable {F : Type*} [Field F] [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **The `p`-degree of the completion and linear disjointness.** Volume 9, Corollary 7.2.18, the first step of the proof that items 1 and 5 are equivalent, of the handbook (Corollary 6.8.14). Let `F` be a valued field of rank one and characteristic `p`, and let `b` be a finite basis of `F` over `F^p`. Then `[F̂ : F̂^p] = [F : F^p]` if and only if the image of `b` in `F̂` is linearly independent over `F̂^p`. This is the basis form of the statement that `F` and `F̂^p` are linearly disjoint over `F^p`. -/
theorem pDegree_completion_eq_iff_linearIndependent {ι : Type*} [Fintype ι]
    (b : Basis ι (pthPowers F p) F) :
    pDegree (UniformSpace.Completion F) p = pDegree F p ↔
      LinearIndependent (pthPowers (UniformSpace.Completion F) p)
        (fun i => ((b i : F) : UniformSpace.Completion F)) := by
  have hspan : Submodule.span (pthPowers (UniformSpace.Completion F) p)
      (Set.range fun i => ((b i : F) : UniformSpace.Completion F)) = ⊤ := by
    have h := span_image_eq_top (UniformSpace.Completion.coeRingHom (α := F))
      UniformSpace.Completion.denseRange_coe (Set.finite_range b) b.span_eq
    have hf : ⇑(UniformSpace.Completion.coeRingHom (α := F)) =
        ((↑) : F → UniformSpace.Completion F) :=
      rfl
    rw [hf, ← Set.range_comp] at h
    exact h
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, finrank_top,
    ← Module.finrank_eq_card_basis b]
  exact eq_comm

/-- **The analytic regime for the completion and linear disjointness.** Volume 9, Corollary 7.2.18, items 1 and 5, the first step, of the handbook (Corollary 6.8.14). Let `[F : F^p] = p ^ (m + 1)` and let `b` be a finite basis of `F` over `F^p`. Then `d = m + 1` if and only if the image of `b` in `F̂` is linearly independent over `F̂^p`, that is, if and only if `F` and `F̂^p` are linearly disjoint over `F^p`. -/
theorem isAnalyticRegime_completion_iff {m : ℕ} (h : IsAnalyticRegime F p m) {ι : Type*}
    [Fintype ι] (b : Basis ι (pthPowers F p) F) :
    IsAnalyticRegime (UniformSpace.Completion F) p m ↔
      LinearIndependent (pthPowers (UniformSpace.Completion F) p)
        (fun i => ((b i : F) : UniformSpace.Completion F)) := by
  rw [isAnalyticRegime_iff, ← pDegree_completion_eq_iff_linearIndependent b,
    (isAnalyticRegime_iff p m).mp h]

/-- **A `p`-th power of the completion that is not a `p`-th power of `F`.** Volume 9, Remark 7.2.20 of the handbook (Remark 6.8.15). Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p] = p ^ (m + 1)`. If some `u ∈ F` is not in `F^p` but is in `F̂^p`, that is `F ∩ F̂^p ≠ F^p`, then `[F̂ : F̂^p] = p ^ d` with `d ≤ m`. -/
theorem exists_pDegree_completion_eq_pow_le_of_mem {m : ℕ} (h : IsAnalyticRegime F p m) {u : F}
    (hu : u ∉ pthPowers F p)
    (hu' : (u : UniformSpace.Completion F) ∈ pthPowers (UniformSpace.Completion F) p) :
    ∃ d ≤ m, pDegree (UniformSpace.Completion F) p = p ^ d := by
  classical
  obtain ⟨d, hd, hdeg, -⟩ := exists_pDegree_completion_eq_pow h
  have hF : pDegree F p = p ^ (m + 1) := h
  have : FiniteDimensional (pthPowers F p) F :=
    Module.finite_of_finrank_pos (h.symm ▸ pow_pos hp.out.pos _)
  have h1u : (1 : F) ≠ u := fun h1 => hu (h1 ▸ one_mem _)
  have hs : LinearIndepOn (pthPowers F p) id ({1, u} : Set F) := by
    refine linearIndepOn_id_pair one_ne_zero fun a ha => hu ?_
    rw [← ha, Subfield.smul_def, smul_eq_mul, mul_one]
    exact a.2
  have : Fintype (hs.extend (Set.subset_univ _)) :=
    FiniteDimensional.fintypeBasisIndex (Basis.extend hs)
  have hind : ¬LinearIndependent (pthPowers (UniformSpace.Completion F) p)
      (fun i => ((Basis.extend hs i : F) : UniformSpace.Completion F)) := by
    intro hli
    have h1 : (1 : F) ∈ hs.extend (Set.subset_univ _) := Basis.subset_extend hs (by simp)
    have h2 : u ∈ hs.extend (Set.subset_univ _) := Basis.subset_extend hs (by simp)
    have hne : (⟨1, h1⟩ : hs.extend (Set.subset_univ _)) ≠ ⟨u, h2⟩ :=
      fun h => h1u (congrArg Subtype.val h)
    rw [linearIndependent_iff'] at hli
    have key := hli {⟨1, h1⟩, ⟨u, h2⟩}
      (fun i => if i = ⟨1, h1⟩ then ⟨_, hu'⟩ else -1) ?_ ⟨u, h2⟩ (by simp)
    · simp only [hne.symm, ↓reduceIte] at key
      exact neg_ne_zero.mpr one_ne_zero key
    · simp only [Finset.sum_pair hne, hne.symm, ↓reduceIte, Basis.extend_apply_self,
        Subfield.smul_def, smul_eq_mul]
      rw [UniformSpace.Completion.coe_one, mul_one, Subfield.coe_neg, OneMemClass.coe_one,
        neg_one_mul, add_neg_cancel]
  have hne : pDegree (UniformSpace.Completion F) p ≠ pDegree F p := fun he =>
    hind ((pDegree_completion_eq_iff_linearIndependent _).mp he)
  refine ⟨d, ?_, hdeg⟩
  by_contra hdm
  have hd' : d = m + 1 := by omega
  exact hne (by rw [hdeg, hF, hd'])

end LinearDisjoint

end T3CompletionDegree

end Singularity
