/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Main.DerivationExtension
import Singularity.Monomialization.Main.Dichotomy

/-!
# Reduction to partial derivatives

Lemma 17.1.2 of Volume 10 of the handbook. Let `L` be a field over `k` and `t_1, ..., t_n` a separating transcendence basis of `L/k`. The partial derivatives `∂/∂t_i` of `k(t) = k(t_1, ..., t_n)` extend uniquely to derivations `∂_i : L → L`, every derivation `D` of `L` over `k` is `Σ_i D(t_i) ∂_i`, and so `L` has bounded derivations if and only if `∂_1, ..., ∂_n` are bounded.

The proof is the book's. On `k[t]`, which is the polynomial ring over `k` since the `t_i` are algebraically independent, `∂/∂t_i` is `MvPolynomial.pderiv`. It extends to the fraction field `k(t)` and then to `L`, which is separable algebraic over `k(t)`, by (D1) (`Main/DerivationExtension.lean`). A derivation of `L` that vanishes on the `t_i` vanishes on `k[t]`, on `k(t)`, and on `L` by the uniqueness in (D1).

The first part works for any field `L` over `k` and any family `t : ι → L`; the last part is stated for a subfield `L` of `Ω` with a separating transcendence basis `s` (`IsSeparatingBasisIn L s`).

## Main definitions

* `polynomialPartial ht i`: the derivation `∂/∂t_i` of `k[t]`, with values in `L`.
* `partialDerivative hs x`: the derivation `∂_x` of a subfield `L` of `Ω` for `x` in a separating transcendence basis `s`.

## Main results

* `exists_partialDerivative`: Lemma 17.1.2, `∂/∂t_i` extends to a derivation `∂_i` of `L` with `∂_i(t_j) = δ_ij`.
* `derivation_eq_zero_of_map_eq_zero`: a derivation of `L` that vanishes on the `t_i` is `0`.
* `derivation_eq_sum`: Lemma 17.1.2, `D = Σ_i D(t_i) ∂_i`.
* `isThick_iff_of_partial`: Lemma 17.1.2, a valuation of `L` is thick (all derivations are bounded) if and only if the `∂_i` are bounded.
* `hasBoundedDerivations_iff`: Lemma 17.1.2 for a subfield of `Ω`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

section Field

open IntermediateField.algebraAdjoinAdjoin

variable {k L ι : Type*} [Field k] [Field L] [Algebra k L] {t : ι → L}

/-- The partial derivative `∂/∂t_i` of the polynomial ring `k[t]`, for an algebraically independent family `t`, with values in `L`: `P(t) ↦ (∂P/∂X_i)(t)`. -/
noncomputable def polynomialPartial (ht : AlgebraicIndependent k t) (i : ι) :
    Derivation k (Algebra.adjoin k (Set.range t)) L where
  toFun a := MvPolynomial.aeval t (MvPolynomial.pderiv i (ht.repr a))
  map_add' a b := by simp
  map_smul' c a := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      ht.aeval_repr, Subalgebra.smul_def]

theorem polynomialPartial_apply [DecidableEq ι] (ht : AlgebraicIndependent k t) (i j : ι) :
    polynomialPartial ht i ⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ = if j = i then 1 else 0 := by
  have hr : ht.repr ⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ = MvPolynomial.X j :=
    algebraicIndependent_iff_injective_aeval.1 ht (by rw [ht.aeval_repr, MvPolynomial.aeval_X])
  simp only [polynomialPartial, Derivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk, hr,
    MvPolynomial.pderiv_X]
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- Lemma 17.1.2: for a separating transcendence basis `t` of `L/k`, the partial derivative `∂/∂t_i` of `k(t)` extends to a derivation `∂_i` of `L` with `∂_i(t_j) = δ_ij`. -/
theorem exists_partialDerivative [DecidableEq ι] (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) L] (i : ι) :
    ∃ D : Derivation k L L, ∀ j, D (t j) = if j = i then 1 else 0 := by
  obtain ⟨DK, hDK, -⟩ := existsUnique_derivation_of_isLocalization
    (T := IntermediateField.adjoin k (Set.range t)) (nonZeroDivisors _) (polynomialPartial ht i)
  obtain ⟨DL, hDL, -⟩ := existsUnique_derivation_of_isSeparable (F' := L) (M := L) DK
  refine ⟨DL, fun j => ?_⟩
  have h1 := hDL ⟨t j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩
  have h2 := hDK ⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  rw [← polynomialPartial_apply ht i j, ← h2]
  exact h1

/-- A derivation of `L` that vanishes on a separating transcendence basis `t` is `0`. -/
theorem derivation_eq_zero_of_map_eq_zero
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) L] (D : Derivation k L L)
    (h : ∀ j, D (t j) = 0) : D = 0 := by
  have hA : ∀ a ∈ Algebra.adjoin k (Set.range t), D a = 0 := fun a ha =>
    Derivation.eqOn_adjoin (D1 := D) (D2 := 0) (by rintro _ ⟨j, rfl⟩; exact h j) ha
  have hK : ∀ z ∈ IntermediateField.adjoin k (Set.range t), D z = 0 := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    by_cases hb0 : b = 0
    · simp [hb0]
    have hl := D.leibniz (a / b) b
    rw [div_mul_cancel₀ a hb0, hA a ha, hA b hb, smul_zero, zero_add, smul_eq_mul] at hl
    exact (mul_eq_zero.1 hl.symm).resolve_left hb0
  obtain ⟨D0, -, huniq⟩ := existsUnique_derivation_of_isSeparable (R := k)
    (F := IntermediateField.adjoin k (Set.range t)) (F' := L) (M := L) 0
  rw [huniq D (fun z => by simpa using hK z z.2), huniq 0 (fun z => rfl)]

/-- Lemma 17.1.2: if `∂_i(t_j) = δ_ij`, every derivation `D` of `L` is `Σ_i D(t_i) ∂_i`. -/
theorem derivation_eq_sum [Fintype ι] [DecidableEq ι]
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) L]
    (P : ι → Derivation k L L) (hP : ∀ i j, P i (t j) = if j = i then 1 else 0) (D : Derivation k L L) :
    D = ∑ i, D (t i) • P i := by
  rw [← sub_eq_zero]
  refine derivation_eq_zero_of_map_eq_zero (t := t) _ fun j => ?_
  have h := congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => D (t i) • P i) Finset.univ) (t j)
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply, hP,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [Derivation.sub_apply, h, sub_self]

/-- Lemma 17.1.2: if `∂_i(t_j) = δ_ij`, a rank one valuation of `L` is thick (every derivation of `L` is bounded) if and only if each `∂_i` is bounded. -/
theorem isThick_iff_of_partial [Fintype ι] [DecidableEq ι]
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) L]
    (P : ι → Derivation k L L) (hP : ∀ i j, P i (t j) = if j = i then 1 else 0) (v : Valuation L ℝ≥0) :
    IsThick k v ↔ ∀ i, ∃ B : ℝ≥0, ∀ g, v (P i g) ≤ B * v g := by
  refine ⟨fun h i => h (P i), fun h D => ?_⟩
  choose B hB using h
  refine ⟨∑ i, v (D (t i)) * B i, fun g => ?_⟩
  have hg : D g = (∑ i, D (t i) • P i) g := by rw [← derivation_eq_sum P hP D]
  rw [hg]
  simp only [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine v.map_sum_le fun i _ => ?_
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul, map_mul]
  calc v (D (t i)) * v (P i g) ≤ v (D (t i)) * (B i * v g) := mul_le_mul_right (hB i g) _
    _ = v (D (t i)) * B i * v g := (mul_assoc _ _ _).symm
    _ ≤ (∑ i, v (D (t i)) * B i) * v g := by
        gcongr
        exact Finset.single_le_sum (f := fun i => v (D (t i)) * B i) (fun _ _ => zero_le)
          (Finset.mem_univ i)

end Field

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {s : Finset L}

theorem IsSeparatingBasisIn.range_eq (_ : IsSeparatingBasisIn L s) :
    Set.range ((↑) : s → L) = (s : Set L) :=
  Subtype.range_coe

theorem IsSeparatingBasisIn.isSeparable (hs : IsSeparatingBasisIn L s) :
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → L))) L := by
  rw [hs.range_eq]
  exact hs.2

open scoped Classical in
/-- Lemma 17.1.2: the derivation `∂_x` of a subfield `L` of `Ω` for `x` in a separating transcendence basis `s`, the extension of `∂/∂x` on `k(s)`, so that `∂_x(y) = δ_xy` for `y ∈ s`. -/
noncomputable def partialDerivative (hs : IsSeparatingBasisIn L s) (x : s) : Derivation k L L :=
  haveI := hs.isSeparable
  (exists_partialDerivative hs.1.1 x).choose

open scoped Classical in
/-- `∂_x(y) = δ_xy` for `x, y` in the separating transcendence basis `s`. -/
theorem partialDerivative_apply (hs : IsSeparatingBasisIn L s) (x y : s) :
    partialDerivative hs x y = if y = x then 1 else 0 :=
  have := hs.isSeparable
  (exists_partialDerivative hs.1.1 x).choose_spec y

/-- Lemma 17.1.2: every derivation `D` of `L` is `Σ_{x ∈ s} D(x) ∂_x`. -/
theorem derivation_eq_sum_partialDerivative (hs : IsSeparatingBasisIn L s)
    (D : Derivation k L L) : D = ∑ x : s, D x • partialDerivative hs x := by
  classical
  have := hs.isSeparable
  exact derivation_eq_sum _ (partialDerivative_apply hs) D

/-- Lemma 17.1.2: a subfield `L` of `Ω` with a separating transcendence basis `s` has bounded derivations if and only if the derivations `∂_x` for `x ∈ s` are bounded. -/
theorem hasBoundedDerivations_iff (hs : IsSeparatingBasisIn L s) :
    HasBoundedDerivations L ↔ ∀ x : s, ∃ B : ℝ≥0, ∀ g : L,
      absVal (partialDerivative hs x g : HahnSeries ℝ κ) ≤ B * absVal (g : HahnSeries ℝ κ) := by
  classical
  have := hs.isSeparable
  exact isThick_iff_of_partial _ (partialDerivative_apply hs) _

end Singularity.Monomialization
