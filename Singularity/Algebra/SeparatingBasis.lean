/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisSeparable
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Separating transcendence bases and p-bases over a perfect field

This file completes Volume 1, Proposition 6.2.5 of the handbook. Let `k` be a perfect field and let `K` be a finitely generated field extension of `k` of characteristic `p` and of transcendence degree `n`. Then `K` has a `p`-basis over `k` with `n` elements, `[K : K^p] = p^n`, and `dim_K Ω_{K/k} = n`.

The proof has two steps. First, `K` has a separating transcendence basis over `k` [Mat, Section 26]: there are `t_1, ..., t_n` in `K`, algebraically independent over `k`, such that `K` is separable algebraic over `k(t_1, ..., t_n)`. Mathlib proves this as `exists_isTranscendenceBasis_and_isSeparable_of_perfectField`. Here we restate it with the number of elements equal to the transcendence degree. Second, `Singularity.Algebra.isPBasis_of_algebraicIndependent` and `Singularity.Algebra.finrank_frobenius_range_of_algebraicIndependent` show that a separating transcendence basis is a `p`-basis and give `[K : K^p] = p^n`.

The hypothesis "finitely generated" is `Algebra.EssFiniteType k K`. For fields this is the same as `(⊤ : IntermediateField k K).FG`, by `IntermediateField.fg_top_iff`.

## Main results

* `Singularity.Algebra.isSeparable_adjoin_of_eq`: separability of `K` over `k(S)` depends only on the set `S`.
* `Singularity.Algebra.exists_finset_isTranscendenceBasis_isSeparable`: a finitely generated extension `K` of a perfect field `k` has a finite separating transcendence basis, and its number of elements is the transcendence degree.
* `Singularity.Algebra.exists_isTranscendenceBasis_isSeparable`: the same statement with a family `t : Fin n → K`, for `n` the transcendence degree.
* `Singularity.Algebra.exists_isPBasis_of_perfectField`: Proposition 6.2.5. There is a separating transcendence basis `B` that is a `p`-basis of `K` over `k`, with `|B| = n`, `[K : K^p] = p^n` and `dim_K Ω_{K/k} = n`.
* `Singularity.Algebra.exists_isPBasis_of_fg_top`: the same `p`-basis claim with the hypothesis `(⊤ : IntermediateField k K).FG`.
* `Singularity.Algebra.finrank_frobenius_range_of_perfectField`: `[K : K^p] = p^n`.
* `Singularity.Algebra.finrank_kaehler_of_perfectField`: `dim_K Ω_{K/k} = n`.

## References

* [Mat] H. Matsumura, Commutative ring theory, Section 26.
* [Lang] S. Lang, Algebra, Chapter VIII, Section 4.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Algebra

open Module

variable {p : ℕ}

section Existence

/-- Separability over `k(S)` depends only on the set `S`. -/
theorem isSeparable_adjoin_of_eq {k K : Type*} [Field k] [Field K] [Algebra k K] {S T : Set K}
    (h : S = T) [Algebra.IsSeparable (IntermediateField.adjoin k S) K] :
    Algebra.IsSeparable (IntermediateField.adjoin k T) K := by
  subst h
  assumption

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- Let `k` be a perfect field and let `K` be a finitely generated field extension of `k`. Then `K` has a finite separating transcendence basis `s` over `k`: the set `s` is a transcendence basis, and `K` is separable algebraic over `k(s)`. The number of elements of `s` is the transcendence degree of `K` over `k`. -/
theorem exists_finset_isTranscendenceBasis_isSeparable [PerfectField k]
    [Algebra.EssFiniteType k K] :
    ∃ s : Finset K, IsTranscendenceBasis k ((↑) : s → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set K)) K ∧
      Algebra.trdeg k K = s.card := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  refine ⟨s, hs, hsep, ?_⟩
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_coe_finset]

/-- Let `k` be a perfect field, and let `K` be a finitely generated field extension of `k` of transcendence degree `n`. Then there is a family `t : Fin n → K` that is a transcendence basis of `K` over `k`, such that `K` is separable algebraic over `k(t_1, ..., t_n)`. -/
theorem exists_isTranscendenceBasis_isSeparable [PerfectField k] [Algebra.EssFiniteType k K]
    {n : ℕ} (hn : Algebra.trdeg k K = n) :
    ∃ t : Fin n → K, IsTranscendenceBasis k t ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K := by
  obtain ⟨s, hs, hsep, hcard⟩ := exists_finset_isTranscendenceBasis_isSeparable k K
  have hsn : s.card = n := Nat.cast_inj.mp (hcard.symm.trans hn)
  let e : Fin n ≃ s := (Finset.equivFinOfCardEq hsn).symm
  let t : Fin n → K := Subtype.val ∘ e
  have hr : Set.range t = (s : Set K) := by
    ext x
    simp only [t, EquivLike.range_comp, Subtype.range_coe_subtype, Set.mem_ofPred_eq,
      Finset.mem_coe]
  exact ⟨t, hs.comp_equiv e, isSeparable_adjoin_of_eq hr.symm⟩

end Existence

section PBasis

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Volume 1, Proposition 6.2.5 of the handbook. Let `k` be a perfect field and let `K` be a finitely generated field extension of `k` of characteristic `p`. Then there is a finite set `B` in `K` with these properties. The set `B` is a transcendence basis of `K` over `k`, and `K` is separable algebraic over `k(B)`. The set `B` is a `p`-basis of `K` over `k`. The number of elements of `B` is the transcendence degree `n`, `[K : K^p] = p^n`, and `dim_K Ω_{K/k} = n`. -/
theorem exists_isPBasis_of_perfectField [hp : Fact p.Prime] [PerfectField k] [CharP K p]
    [Algebra.EssFiniteType k K] :
    ∃ B : Finset K, IsTranscendenceBasis k ((↑) : B → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (B : Set K)) K ∧ IsPBasis k p B ∧
      Algebra.trdeg k K = B.card ∧ finrank (frobenius K p).range K = p ^ B.card ∧
      finrank K (Ω[K⁄k]) = B.card := by
  classical
  have : CharP k p := (Algebra.charP_iff k K p).mpr inferInstance
  have : ExpChar k p := .prime hp.out
  obtain ⟨s, hs, hsep, hcard⟩ := exists_finset_isTranscendenceBasis_isSeparable k K
  have hr : (s : Set K) = Set.range ((↑) : s → K) := by
    ext x
    simp only [Subtype.range_coe_subtype, Set.mem_ofPred_eq, Finset.mem_coe]
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → K))) K :=
    isSeparable_adjoin_of_eq hr
  have hB := isPBasis_of_algebraicIndependent (p := p) hs.1
  rw [Finset.univ_eq_attach, Finset.attach_image_val] at hB
  refine ⟨s, hs, hsep, hB, hcard, ?_, ?_⟩
  · rw [finrank_frobenius_range_of_algebraicIndependent (k := k) hs.1, Fintype.card_coe]
  · rw [finrank_kaehler_of_algebraicIndependent (p := p) hs.1, Fintype.card_coe]

/-- Volume 1, Proposition 6.2.5 of the handbook, with the hypothesis that `K` is generated as a field over `k` by a finite set. There is a `p`-basis `B` of `K` over `k` whose number of elements is the transcendence degree, and `[K : K^p] = p^|B|`. -/
theorem exists_isPBasis_of_fg_top [Fact p.Prime] [PerfectField k] [CharP K p]
    (hfg : (⊤ : IntermediateField k K).FG) :
    ∃ B : Finset K, IsPBasis k p B ∧ Algebra.trdeg k K = B.card ∧
      finrank (frobenius K p).range K = p ^ B.card := by
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨B, -, -, hB, hcard, hfin, -⟩ := exists_isPBasis_of_perfectField (k := k) (K := K) (p := p)
  exact ⟨B, hB, hcard, hfin⟩

/-- Volume 1, Proposition 6.2.5 of the handbook. Let `k` be a perfect field and let `K` be a finitely generated field extension of `k` of characteristic `p` and of transcendence degree `n`. Then `[K : K^p] = p^n`. -/
theorem finrank_frobenius_range_of_perfectField [Fact p.Prime] [PerfectField k] [CharP K p]
    [Algebra.EssFiniteType k K] {n : ℕ} (hn : Algebra.trdeg k K = n) :
    finrank (frobenius K p).range K = p ^ n := by
  obtain ⟨B, -, -, -, hcard, hfin, -⟩ := exists_isPBasis_of_perfectField (k := k) (K := K) (p := p)
  have hBn : B.card = n := by exact_mod_cast hcard.symm.trans hn
  rw [hfin, hBn]

/-- Volume 1, Proposition 6.2.5 of the handbook. Let `k` be a perfect field and let `K` be a finitely generated field extension of `k` of characteristic `p` and of transcendence degree `n`. Then `dim_K Ω_{K/k} = n`. -/
theorem finrank_kaehler_of_perfectField [Fact p.Prime] [PerfectField k] [CharP K p]
    [Algebra.EssFiniteType k K] {n : ℕ} (hn : Algebra.trdeg k K = n) :
    finrank K (Ω[K⁄k]) = n := by
  obtain ⟨B, -, -, -, hcard, -, hdim⟩ := exists_isPBasis_of_perfectField (k := k) (K := K) (p := p)
  have hBn : B.card = n := by exact_mod_cast hcard.symm.trans hn
  rw [hdim, hBn]

end PBasis

end Singularity.Algebra
