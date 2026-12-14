/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Singularity.Algebra.Hypersurface
import Singularity.Algebra.HypersurfaceHeight

/-!
# The local ring of a hypersurface at a closed point

Handbook: Volume 4, Section 2.3 (Examples in characteristic p).

This file proves Volume 4, Lemma 2.3.1 of the handbook, for `n` variables. Let `k` be a field, let `F ∈ k[x_1, ..., x_n]` be nonzero, and let `M` be a maximal ideal of `k[x_1, ..., x_n]` with `F ∈ M`. Let `R` be the localization of `k[x_1, ..., x_n]` at `M`, and let `O = R/(F)`. This is the local ring of `X = V(F)` at the closed point of `M`. Then `dim O + 1 = n`, and `O` is regular if and only if `F ∉ M²`. For `n = 3`, the ring `O` has dimension 2.

The ring `k[x_1, ..., x_n]` is a regular ring by Mathlib, so `R` is a regular local ring. The dimension of `R` is the height of `M`, and this height is `n` by `Singularity.height_isMaximal_mvPolynomial`. The ideal `M²` is `M`-primary, because its radical is the maximal ideal `M`. Thus the contraction of `(M R)²` to `k[x_1, ..., x_n]` is `M²`. The result then follows from `Singularity.Algebra.isRegularLocalRing_quotient_iff` (Volume 1, Proposition 1.2.10 of the handbook).

For a rational point, the condition `F ∉ M²` is the condition on the partial derivatives in `Singularity.mem_pointIdeal_sq_iff`.

## Main results

* `Singularity.Algebra.algebraMap_mem_maximalIdeal_pow_iff_of_isMaximal`: for a maximal ideal `M` of a ring `A` and `e ≠ 0`, an element `a ∈ A` has image in the `e`-th power of the maximal ideal of `A_M` if and only if `a ∈ M ^ e`.
* `Singularity.Algebra.ringKrullDim_localization_mvPolynomial`: the localization of `k[x_1, ..., x_n]` at a maximal ideal has dimension `n`.
* `Singularity.Algebra.ringKrullDim_quotient_localization_mvPolynomial_add_one`: `dim O + 1 = n`.
* `Singularity.Algebra.ringKrullDim_quotient_localization_mvPolynomial_three`: for `n = 3`, `dim O = 2`.
* `Singularity.Algebra.isRegularLocalRing_quotient_localization_mvPolynomial_iff`: `O` is regular if and only if `F ∉ M²`.
* `Singularity.Algebra.isRegularLocalRing_quotient_localization_mvPolynomial_three_iff`: the case `n = 3`.

## References

* [AM69] M. F. Atiyah, I. G. Macdonald, Introduction to Commutative Algebra.
* [Mat86] H. Matsumura, Commutative Ring Theory.
-/

open IsLocalRing Ideal

namespace Singularity.Algebra

/-- Let `M` be a maximal ideal of a ring `A` and let `e ≠ 0`. Then an element `a ∈ A` has image in the `e`-th power of the maximal ideal of `A_M` if and only if `a ∈ M ^ e`. This holds because `M ^ e` is `M`-primary. -/
theorem algebraMap_mem_maximalIdeal_pow_iff_of_isMaximal {A : Type*} [CommRing A] (M : Ideal A)
    [M.IsMaximal] {e : ℕ} (he : e ≠ 0) (a : A) :
    algebraMap A (Localization.AtPrime M) a ∈ maximalIdeal (Localization.AtPrime M) ^ e ↔
      a ∈ M ^ e := by
  have hrad : (M ^ e).radical = M := by
    rw [Ideal.radical_pow M he, IsPrime.radical (IsMaximal.isPrime ‹M.IsMaximal›)]
  have hprim : (M ^ e).IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (by rw [hrad]; infer_instance)
  have hdisj : Disjoint (M.primeCompl : Set A) ((M ^ e : Ideal A) : Set A) :=
    Set.disjoint_left.mpr fun x hx hxe =>
      (Ideal.mem_primeCompl_iff.mp hx) (Ideal.pow_le_self he hxe)
  have h := IsLocalization.under_map_of_isPrimary_disjoint M.primeCompl
    (Localization.AtPrime M) hprim hdisj
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M (Localization.AtPrime M), ← Ideal.map_pow]
  exact SetLike.ext_iff.mp h a

variable {k : Type*} [Field k] {n : ℕ}

/-- The localization of `k[x_1, ..., x_n]` at a maximal ideal has dimension `n`. -/
theorem ringKrullDim_localization_mvPolynomial (M : Ideal (MvPolynomial (Fin n) k))
    [M.IsMaximal] : ringKrullDim (Localization.AtPrime M) = n := by
  have h := IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M)
  rw [height_isMaximal_mvPolynomial] at h
  rw [h]
  norm_cast

/-- Let `F ∈ M` be nonzero. Then the image of `F` in the localization at `M` is a nonzero element of the maximal ideal. -/
theorem algebraMap_mem_maximalIdeal_and_ne_zero (M : Ideal (MvPolynomial (Fin n) k))
    [M.IsMaximal] {F : MvPolynomial (Fin n) k} (hF : F ∈ M) (h0 : F ≠ 0) :
    algebraMap _ (Localization.AtPrime M) F ∈ maximalIdeal (Localization.AtPrime M) ∧
      algebraMap _ (Localization.AtPrime M) F ≠ 0 := by
  refine ⟨(IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime M) M F).mpr hF,
    fun h => h0 ?_⟩
  apply IsLocalization.injective (S := Localization.AtPrime M) (M := M.primeCompl)
    M.primeCompl_le_nonZeroDivisors
  rw [h, map_zero]

/-- The dimension part of Volume 4, Lemma 2.3.1 of the handbook, for `n` variables. Let `M` be a maximal ideal of `k[x_1, ..., x_n]` and let `F ∈ M` be nonzero. Let `R` be the localization at `M`. Then `dim R/(F) + 1 = n`. -/
theorem ringKrullDim_quotient_localization_mvPolynomial_add_one
    (M : Ideal (MvPolynomial (Fin n) k)) [M.IsMaximal] {F : MvPolynomial (Fin n) k}
    (hF : F ∈ M) (h0 : F ≠ 0) :
    ringKrullDim (Localization.AtPrime M ⧸
      span {algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime M) F}) + 1 = n := by
  obtain ⟨hm, h0'⟩ := algebraMap_mem_maximalIdeal_and_ne_zero M hF h0
  rw [(isRegularLocalRing_quotient_iff (Localization.AtPrime M) hm h0').1]
  exact ringKrullDim_localization_mvPolynomial M

/-- The dimension part of Volume 4, Lemma 2.3.1 of the handbook. Let `M` be a maximal ideal of `k[x, y, z]` and let `F ∈ M` be nonzero. Let `R` be the localization at `M`. Then `dim R/(F) = 2`. -/
theorem ringKrullDim_quotient_localization_mvPolynomial_three
    (M : Ideal (MvPolynomial (Fin 3) k)) [M.IsMaximal] {F : MvPolynomial (Fin 3) k}
    (hF : F ∈ M) (h0 : F ≠ 0) :
    ringKrullDim (Localization.AtPrime M ⧸
      span {algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime M) F}) = 2 := by
  have h := ringKrullDim_quotient_localization_mvPolynomial_add_one M hF h0
  have hne : span {algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime M) F} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact mem_nonunits_iff.mp
      ((IsLocalRing.mem_maximalIdeal _).mp (algebraMap_mem_maximalIdeal_and_ne_zero M hF h0).1)
  haveI : Nontrivial (Localization.AtPrime M ⧸
      span {algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime M) F}) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  haveI : IsLocalRing (Localization.AtPrime M ⧸
      span {algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime M) F}) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast (Localization.AtPrime M ⧸
    span {algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime M) F})
  rw [hm] at h ⊢
  have h3 : m + 1 = 3 := by exact_mod_cast h
  rw [show m = 2 by omega]
  all_goals first
    | rfl
    | norm_cast
    | simp

/-- The regularity part of Volume 4, Lemma 2.3.1 of the handbook, for `n` variables. Let `M` be a maximal ideal of `k[x_1, ..., x_n]` and let `F ∈ M` be nonzero. Let `R` be the localization at `M`. Then `R/(F)` is regular if and only if `F ∉ M²`. -/
theorem isRegularLocalRing_quotient_localization_mvPolynomial_iff
    (M : Ideal (MvPolynomial (Fin n) k)) [M.IsMaximal] {F : MvPolynomial (Fin n) k}
    (hF : F ∈ M) (h0 : F ≠ 0) :
    IsRegularLocalRing (Localization.AtPrime M ⧸
      span {algebraMap (MvPolynomial (Fin n) k) (Localization.AtPrime M) F}) ↔ F ∉ M ^ 2 := by
  obtain ⟨hm, h0'⟩ := algebraMap_mem_maximalIdeal_and_ne_zero M hF h0
  refine ((isRegularLocalRing_quotient_iff (Localization.AtPrime M) hm h0').2).trans ?_
  exact not_congr (algebraMap_mem_maximalIdeal_pow_iff_of_isMaximal M two_ne_zero F)

/-- The regularity part of Volume 4, Lemma 2.3.1 of the handbook. Let `M` be a maximal ideal of `k[x, y, z]` and let `F ∈ M` be nonzero. Let `R` be the localization at `M`. Then `R/(F)` is regular if and only if `F ∉ M²`. -/
theorem isRegularLocalRing_quotient_localization_mvPolynomial_three_iff
    (M : Ideal (MvPolynomial (Fin 3) k)) [M.IsMaximal] {F : MvPolynomial (Fin 3) k}
    (hF : F ∈ M) (h0 : F ≠ 0) :
    IsRegularLocalRing (Localization.AtPrime M ⧸
      span {algebraMap (MvPolynomial (Fin 3) k) (Localization.AtPrime M) F}) ↔ F ∉ M ^ 2 :=
  isRegularLocalRing_quotient_localization_mvPolynomial_iff M hF h0

end Singularity.Algebra
