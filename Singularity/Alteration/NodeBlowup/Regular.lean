/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Singularity.Algebra.Regular
import Singularity.Algebra.MonomialParameter
import Singularity.Algebra.CohenRegular
import Singularity.Algebra.CohenWittRegular

/-!
# The node over a regular local ring

This file proves Volume 8, Section 2.1, Lemma 2.1.3 and Corollary 2.1.4 of the handbook, with the regularity of `A[[u, v]]` as a hypothesis. Let `(A, 𝔪_A)` be a local ring, let `h ∈ 𝔪_A`, and let `B = A[[u, v]] / (uv - h)`. If `A[[u, v]]` is a regular local ring, then `B` is a regular local ring if and only if `h ∉ 𝔪_A²`. The last section proves that `A[[u, v]]` is regular when `A` is, so the lemma and the corollary also hold as in the book, with no hypothesis.

## Main results

* `Singularity.Algebra.isRegularLocalRing_quotient_span_singleton_iff`: let `(P, 𝔫)` be a regular local ring and let `f ∈ 𝔫` be nonzero. Then `P / (f)` is regular if and only if `f ∉ 𝔫²`. If `f ∈ 𝔫²`, the maximal ideal of `P / (f)` needs as many generators as `𝔫`, but the dimension goes down by 1.
* `Singularity.Algebra.X_mul_X_sub_C_mem_sq_iff`: in `A[[u, v]]`, the element `uv - h` is in `𝔫²` if and only if `h ∈ 𝔪_A²`. The proof applies the constant coefficient map.
* `Singularity.Algebra.isRegularLocalRing_quotient_X_mul_X_sub_C_iff`: Lemma 2.1.3.
* `Singularity.Algebra.isRegularLocalRing_quotient_X_mul_X_sub_C_monomial_iff`: Corollary 2.1.4 for `h = ε t₁^n₁ ⋯ t_r^n_r`.

The power series are in a type `σ` of variables, and `u` and `v` are `X i` and `X j`. The last theorem uses `Singularity.Algebra.iff_sum_eq_one_of_iff_notMem_sq` of `Singularity/Algebra/MonomialParameter.lean`, the part of Corollary 2.1.4 on `𝔪²`.

## No hypothesis on `A[[u, v]]`

* `Singularity.Algebra.isRegularLocalRing_mvPowerSeries_of_isRegularLocalRing`: if `A` is a regular local ring and `σ` is finite, then `A[[X_σ]]` is a regular local ring [Mat89, Theorem 19.5].
* `Singularity.Algebra.isRegularLocalRing_quotient_X_mul_X_sub_C_iff_of_isRegularLocalRing` and `Singularity.Algebra.isRegularLocalRing_quotient_X_mul_X_sub_C_monomial_iff_of_isRegularLocalRing`: Lemma 2.1.3 and Corollary 2.1.4 for a regular local ring `A`, as in the book, with no hypothesis.
-/

open IsLocalRing Ideal

namespace Singularity.Algebra

universe u

section Hypersurface

variable (P : Type u) [CommRing P] [IsRegularLocalRing P]

/-- The quotient map from a local ring to a local quotient is a local homomorphism. -/
theorem isLocalHom_algebraMap_quotient_span_singleton (f : P)
    [IsLocalRing (P ⧸ span {f})] : IsLocalHom (algebraMap P (P ⧸ span {f})) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal P := (IsLocalRing.mem_maximalIdeal a).mpr hna
  have : algebraMap P (P ⧸ span {f}) a ∈ maximalIdeal (P ⧸ span {f}) := by
    rw [maximalIdeal_quotient_eq_map]
    exact Ideal.mem_map_of_mem _ hm
  exact (IsLocalRing.mem_maximalIdeal _).mp this ha

/-- Let `P` be a regular local ring and let `f ∈ 𝔫²` be nonzero. Then the maximal ideal of
`P / (f)` needs as many generators as the maximal ideal of `P`. -/
theorem spanFinrank_maximalIdeal_quotient_eq_of_mem_sq {f : P} (hf : f ∈ maximalIdeal P ^ 2)
    [IsLocalRing (P ⧸ span {f})] :
    (maximalIdeal (P ⧸ span {f})).spanFinrank = (maximalIdeal P).spanFinrank := by
  have := isLocalHom_algebraMap_quotient_span_singleton P f
  have key := IsLocalRing.spanFinrank_maximalIdeal_add_finrank_eq_of_surjective
    (R := P) (S := P ⧸ span {f}) Ideal.Quotient.mk_surjective
  have hW : (Submodule.comap (maximalIdeal P).subtype
      (RingHom.ker (algebraMap P (P ⧸ span {f})))).map (toCotangentSpace P) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_bot, toCotangentSpace_eq_toCotangent, Ideal.toCotangent_eq_zero]
    have hx' : (x : P) ∈ span {f} := by
      simpa [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] using hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx'
    rw [← ha]
    exact Ideal.mul_mem_left _ a hf
  rw [hW, finrank_bot, add_zero] at key
  exact key

/-- Volume 8, Lemma 2.1.3 of the handbook, the general step. Let `(P, 𝔫)` be a regular local ring
and let `f ∈ 𝔫` be nonzero. Then `P / (f)` is a regular local ring if and only if `f ∉ 𝔫²`. -/
theorem isRegularLocalRing_quotient_span_singleton_iff {f : P} (hf : f ∈ maximalIdeal P)
    (hf0 : f ≠ 0) : IsRegularLocalRing (P ⧸ span {f}) ↔ f ∉ maximalIdeal P ^ 2 := by
  constructor
  · intro hreg hsq
    have := isDomain_of_isRegularLocalRing P
    have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hf0) hf
    have hP : ((maximalIdeal P).spanFinrank : WithBot ℕ∞) = ringKrullDim P :=
      IsRegularLocalRing.spanFinrank_maximalIdeal (R := P)
    have hS : ((maximalIdeal (P ⧸ span {f})).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (P ⧸ span {f}) :=
      IsRegularLocalRing.spanFinrank_maximalIdeal (R := P ⧸ span {f})
    rw [spanFinrank_maximalIdeal_quotient_eq_of_mem_sq P hsq] at hS
    rw [← hS, ← hP] at hdim
    have h1 : (maximalIdeal P).spanFinrank + 1 = (maximalIdeal P).spanFinrank := by
      exact_mod_cast hdim
    omega
  · intro hn
    exact (quotient_span_singleton hf hn).1

end Hypersurface

section PowerSeries

open MvPowerSeries

variable {σ A : Type u} [CommRing A] [IsLocalRing A]

theorem mem_maximalIdeal_mvPowerSeries_iff {φ : MvPowerSeries σ A} :
    φ ∈ maximalIdeal (MvPowerSeries σ A) ↔ constantCoeff φ ∈ maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, isUnit_iff_constantCoeff]

theorem X_mem_maximalIdeal_mvPowerSeries (s : σ) :
    (X s : MvPowerSeries σ A) ∈ maximalIdeal (MvPowerSeries σ A) := by
  rw [mem_maximalIdeal_mvPowerSeries_iff, constantCoeff_X]
  exact zero_mem _

theorem constantCoeff_mem_sq_of_mem_sq {φ : MvPowerSeries σ A}
    (hφ : φ ∈ maximalIdeal (MvPowerSeries σ A) ^ 2) :
    constantCoeff φ ∈ maximalIdeal A ^ 2 := by
  have hmap : (maximalIdeal (MvPowerSeries σ A)).map (constantCoeff (σ := σ) (R := A)) ≤
      maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact mem_maximalIdeal_mvPowerSeries_iff.mp hx
  have : constantCoeff φ ∈ ((maximalIdeal (MvPowerSeries σ A)) ^ 2).map
      (constantCoeff (σ := σ) (R := A)) := Ideal.mem_map_of_mem _ hφ
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hmap 2 this

/-- In `A[[u, v]]` with maximal ideal `𝔫`, the element `uv - h` is in `𝔫²` if and only if
`h ∈ 𝔪_A²`. -/
theorem X_mul_X_sub_C_mem_sq_iff (i j : σ) (h : A) :
    (X i * X j - C h : MvPowerSeries σ A) ∈ maximalIdeal (MvPowerSeries σ A) ^ 2 ↔ h ∈ maximalIdeal A ^ 2 := by
  constructor
  · intro hm
    have := constantCoeff_mem_sq_of_mem_sq hm
    simp only [map_sub, map_mul, constantCoeff_X, constantCoeff_C, zero_mul, zero_sub,
      neg_mem_iff] at this
    exact this
  · intro hm
    refine Ideal.sub_mem _ ?_ ?_
    · rw [pow_two]
      exact Ideal.mul_mem_mul (X_mem_maximalIdeal_mvPowerSeries i)
        (X_mem_maximalIdeal_mvPowerSeries j)
    · have : C h ∈ (maximalIdeal A).map (C (σ := σ) (R := A)) ^ 2 := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hm
      refine Ideal.pow_right_mono ?_ 2 this
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap]
      rw [mem_maximalIdeal_mvPowerSeries_iff, constantCoeff_C]
      exact hx

theorem X_mul_X_sub_C_mem_maximalIdeal (i j : σ) {h : A} (hh : h ∈ maximalIdeal A) :
    (X i * X j - C h : MvPowerSeries σ A) ∈ maximalIdeal (MvPowerSeries σ A) := by
  rw [mem_maximalIdeal_mvPowerSeries_iff]
  simpa using hh

theorem X_mul_X_sub_C_ne_zero (i j : σ) (h : A) : (X i * X j - C h : MvPowerSeries σ A) ≠ 0 := by
  classical
  intro h0
  have hc := congrArg (coeff (Finsupp.single i 1 + Finsupp.single j 1)) h0
  have hne : Finsupp.single i 1 + Finsupp.single j 1 ≠ 0 := by
    intro he
    have := congrArg (fun m => m i) he
    simp at this
  simp only [X_def, monomial_mul_monomial, map_sub, coeff_monomial, coeff_C, hne,
    ↓reduceIte, mul_one, sub_zero, map_zero] at hc
  exact one_ne_zero hc

/-- Volume 8, Lemma 2.1.3 of the handbook, with the regularity of `A[[u, v]]` as a hypothesis.
Let `(A, 𝔪_A)` be a local ring, let `h ∈ 𝔪_A`, and assume that `P = A[[u, v]]` is a regular local
ring. Then `B = P / (uv - h)` is a regular local ring if and only if `h ∉ 𝔪_A²`. -/
theorem isRegularLocalRing_quotient_X_mul_X_sub_C_iff (i j : σ)
    [IsRegularLocalRing (MvPowerSeries σ A)] {h : A} (hh : h ∈ maximalIdeal A) :
    IsRegularLocalRing (MvPowerSeries σ A ⧸ span {(X i * X j - C h : MvPowerSeries σ A)}) ↔
      h ∉ maximalIdeal A ^ 2 := by
  rw [isRegularLocalRing_quotient_span_singleton_iff _ (X_mul_X_sub_C_mem_maximalIdeal i j hh)
    (X_mul_X_sub_C_ne_zero i j h), X_mul_X_sub_C_mem_sq_iff]

/-- Volume 8, Corollary 2.1.4 of the handbook, with the regularity of `A[[u, v]]` as a
hypothesis. Let `t₁, ..., t_r` be a minimal set of generators of `𝔪_A`, let `ε` be a unit, let
`n₁, ..., n_r` be natural numbers, not all 0, and let `h = ε t₁^n₁ ⋯ t_r^n_r`. Then
`A[[u, v]] / (uv - h)` is a regular local ring if and only if `n₁ + ... + n_r = 1`. -/
theorem isRegularLocalRing_quotient_X_mul_X_sub_C_monomial_iff [IsNoetherianRing A] (i j : σ)
    [IsRegularLocalRing (MvPowerSeries σ A)] {r : ℕ} (t : Fin r → A)
    (ht : span (Set.range t) = maximalIdeal A) (hr : (maximalIdeal A).spanFinrank = r)
    {ε : A} (hε : IsUnit ε) (n : Fin r → ℕ) (hn : ∑ k, n k ≠ 0) :
    IsRegularLocalRing (MvPowerSeries σ A ⧸
        span {(X i * X j - C (ε * ∏ k, t k ^ n k) : MvPowerSeries σ A)}) ↔
      ∑ k, n k = 1 := by
  have htm : ∀ k, t k ∈ maximalIdeal A := fun k => ht ▸ subset_span ⟨k, rfl⟩
  have hh : ε * ∏ k, t k ^ n k ∈ maximalIdeal A :=
    Ideal.mul_mem_left _ ε (Ideal.pow_le_self hn
      (prod_pow_mem_ideal_pow_sum _ t (fun k _ => htm k) n))
  exact iff_sum_eq_one_of_iff_notMem_sq t ht hr hε n hn
    (isRegularLocalRing_quotient_X_mul_X_sub_C_iff i j hh)

end PowerSeries

section RegularBase

/-- Let `A` be a local ring whose maximal ideal is generated by a set `S`, and let `σ` be finite.
Then the maximal ideal of `A[[X_σ]]` is generated by the constants in `S` and the variables. -/
theorem maximalIdeal_mvPowerSeries_eq_span_union {A : Type*} [CommRing A] [IsLocalRing A]
    {σ : Type*} [Fintype σ] {S : Set A} (hS : maximalIdeal A = span S) :
    maximalIdeal (MvPowerSeries σ A) =
      span ((MvPowerSeries.C (σ := σ) (R := A)) '' S ∪
        Set.range (MvPowerSeries.X (σ := σ) (R := A))) := by
  classical
  apply le_antisymm
  · intro f hf
    have hc : MvPowerSeries.constantCoeff f ∈ maximalIdeal A := by
      rw [mem_maximalIdeal, mem_nonunits_iff] at hf ⊢
      rwa [MvPowerSeries.isUnit_iff_constantCoeff] at hf
    have hC : MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈
        span ((MvPowerSeries.C (σ := σ) (R := A)) '' S) := by
      rw [← Ideal.map_span]
      exact Ideal.mem_map_of_mem _ (hS ▸ hc)
    have hmem := mem_span_X_image_of_coeff_eq_zero (A := A) Finset.univ
      (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) fun m hm => by
        have hm0 : m = 0 := by
          ext i
          exact hm i (Finset.mem_univ i)
        rw [hm0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
          MvPowerSeries.constantCoeff_C, sub_self]
    rw [Finset.coe_univ, Set.image_univ] at hmem
    have hf' : f = (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) +
        MvPowerSeries.C (MvPowerSeries.constantCoeff f) := (sub_add_cancel _ _).symm
    rw [hf']
    exact add_mem (span_mono Set.subset_union_right hmem) (span_mono Set.subset_union_left hC)
  · rw [span_le]
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · have h : a ∈ maximalIdeal A := hS ▸ subset_span ha
      rw [mem_maximalIdeal, mem_nonunits_iff] at h
      rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff,
        MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C]
      exact h
    · rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff,
        MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
      exact not_isUnit_zero

/-- Let `A` be a regular local ring and let `n` be a natural number. Then `A[[X_1, ..., X_n]]` is a
regular local ring [Mat89, Theorem 19.5]. Its maximal ideal is generated by `dim A` elements of `A`
and the `n` variables, and its dimension is at least `dim A + n`. -/
theorem isRegularLocalRing_mvPowerSeries_fin_of_isRegularLocalRing (A : Type*) [CommRing A]
    [IsRegularLocalRing A] (n : ℕ) : IsRegularLocalRing (MvPowerSeries (Fin n) A) := by
  classical
  obtain ⟨G, hGcard, hGspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal A).fg_of_isNoetherianRing
  have hm : maximalIdeal (MvPowerSeries (Fin n) A) =
      span (Set.range (Sum.elim (fun a : G => MvPowerSeries.C (σ := Fin n) (a : A))
        (MvPowerSeries.X (R := A)))) := by
    rw [maximalIdeal_mvPowerSeries_eq_span_union (S := (G : Set A)) hGspan.symm,
      Set.Sum.elim_range]
    congr 2
    ext x
    simp
  have h1 : (maximalIdeal (MvPowerSeries (Fin n) A)).spanFinrank ≤
      (maximalIdeal A).spanFinrank + n := by
    rw [hm]
    refine (spanFinrank_span_range_le_card _).trans_eq ?_
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, hGcard]
  have h2 := ringKrullDim_add_le_ringKrullDim_mvPowerSeries A n
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)] at h2
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  calc ((maximalIdeal (MvPowerSeries (Fin n) A)).spanFinrank : WithBot ℕ∞)
      ≤ (((maximalIdeal A).spanFinrank + n : ℕ) : WithBot ℕ∞) := by exact_mod_cast h1
    _ = ((maximalIdeal A).spanFinrank : WithBot ℕ∞) + n := Nat.cast_add _ _
    _ ≤ _ := h2

/-- Let `A` be a regular local ring and let `σ` be finite. Then `A[[X_σ]]` is a regular local
ring [Mat89, Theorem 19.5]. -/
theorem isRegularLocalRing_mvPowerSeries_of_isRegularLocalRing (A : Type*) [CommRing A]
    [IsRegularLocalRing A] (σ : Type*) [Fintype σ] : IsRegularLocalRing (MvPowerSeries σ A) :=
  have := isRegularLocalRing_mvPowerSeries_fin_of_isRegularLocalRing A (Fintype.card σ)
  IsRegularLocalRing.of_ringEquiv
    (MvPowerSeries.renameEquiv A (Fintype.equivFin σ).symm).toRingEquiv

open MvPowerSeries

variable {σ A : Type u} [CommRing A] [IsRegularLocalRing A] [Fintype σ]

/-- Volume 8, Lemma 2.1.3 of the handbook, with no hypothesis on `A[[u, v]]`. Let `(A, 𝔪_A)` be a
regular local ring, let `h ∈ 𝔪_A`, and let `B = A[[u, v]] / (uv - h)`. Then `B` is a regular local
ring if and only if `h ∉ 𝔪_A²`. Here `u` and `v` are the variables `X i` and `X j` of `A[[X_σ]]`
for a finite `σ`, and the book's case is `σ = Fin 2`, `i = 0` and `j = 1`. The regularity of
`A[[X_σ]]` is `isRegularLocalRing_mvPowerSeries_of_isRegularLocalRing`. -/
theorem isRegularLocalRing_quotient_X_mul_X_sub_C_iff_of_isRegularLocalRing (i j : σ) {h : A}
    (hh : h ∈ maximalIdeal A) :
    IsRegularLocalRing (MvPowerSeries σ A ⧸ span {(X i * X j - C h : MvPowerSeries σ A)}) ↔
      h ∉ maximalIdeal A ^ 2 :=
  have := isRegularLocalRing_mvPowerSeries_of_isRegularLocalRing A σ
  isRegularLocalRing_quotient_X_mul_X_sub_C_iff i j hh

/-- Volume 8, Corollary 2.1.4 of the handbook, with no hypothesis on `A[[u, v]]`. Let `A` be a
regular local ring, let `t₁, ..., t_r` be a minimal set of generators of `𝔪_A`, let `ε` be a unit,
let `n₁, ..., n_r` be natural numbers, not all 0, and let `h = ε t₁^n₁ ⋯ t_r^n_r`. Then
`A[[u, v]] / (uv - h)` is a regular local ring if and only if `n₁ + ... + n_r = 1`. -/
theorem isRegularLocalRing_quotient_X_mul_X_sub_C_monomial_iff_of_isRegularLocalRing (i j : σ)
    {r : ℕ} (t : Fin r → A) (ht : span (Set.range t) = maximalIdeal A)
    (hr : (maximalIdeal A).spanFinrank = r) {ε : A} (hε : IsUnit ε) (n : Fin r → ℕ)
    (hn : ∑ k, n k ≠ 0) :
    IsRegularLocalRing (MvPowerSeries σ A ⧸
        span {(X i * X j - C (ε * ∏ k, t k ^ n k) : MvPowerSeries σ A)}) ↔
      ∑ k, n k = 1 :=
  have := isRegularLocalRing_mvPowerSeries_of_isRegularLocalRing A σ
  isRegularLocalRing_quotient_X_mul_X_sub_C_monomial_iff i j t ht hr hε n hn

end RegularBase

end Singularity.Algebra
