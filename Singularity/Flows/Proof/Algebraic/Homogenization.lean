/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Algebraic.WeightedDegree

/-!
# Homogenization and products of weighted integral elements

The homogenization map `κ[Option σ] → κ[σ][X]` sends the extra variable to `X` and each `xᵢ` to
`xᵢ X`. The coefficient of `X^D` in an image has total degree at most `D`, and every `f X^D` with
`deg f ≤ D` is an image. Through it, an element `a` of a `κ[σ]`-algebra `L` is weighted integral
of weight `N` exactly when `a X^N ∈ L[X]` is integral over `κ[Option σ]`. Products of integral
elements are integral, so weights add up under products.

## Main results

* `Singularity.AlgebraAux.totalDegree_coeff_homogenization_le`,
  `Singularity.AlgebraAux.C_mul_X_pow_mem_range_homogenization`: the coefficients and the range of
  the homogenization map.
* `Singularity.AlgebraAux.isWeightedIntegral_iff_isIntegralElem`: weighted integrality as
  integrality of `a X^N`.
* `Singularity.AlgebraAux.IsWeightedIntegral.mul`: the product of weighted integral elements of
  weights `N` and `M` is weighted integral of weight `N + M`.
* `Singularity.AlgebraAux.exists_isWeightedIntegral_of_isIntegral`: an integral element is weighted
  integral of some weight.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.AlgebraAux

open Polynomial

section Homogenization

variable {σ κ : Type*} [CommRing κ]

/-- The homogenization map `κ[Option σ] → κ[σ][X]`: the extra variable goes to `X` and the
variable `xᵢ` goes to `xᵢ X`. -/
noncomputable def homogenization : MvPolynomial (Option σ) κ →ₐ[κ] Polynomial (MvPolynomial σ κ) :=
  MvPolynomial.aeval fun o => o.elim X fun i => C (MvPolynomial.X i) * X

/-- The coefficient of `X^D` in the homogenization of any polynomial has total degree at most
`D`. -/
theorem totalDegree_coeff_homogenization_le [Nontrivial κ] (P : MvPolynomial (Option σ) κ)
    (D : ℕ) : ((homogenization P).coeff D).totalDegree ≤ D := by
  induction P using MvPolynomial.induction_on generalizing D with
  | C a =>
    rw [homogenization, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs
    · rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · rw [MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  | add p q hp hq =>
    rw [map_add, coeff_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp D) (hq D))
  | mul_X p o hp =>
    rcases D with _ | D
    · cases o <;> simp [homogenization, ← mul_assoc]
    cases o with
    | none =>
      simp only [homogenization, map_mul, MvPolynomial.aeval_X, Option.elim, coeff_mul_X]
      exact (hp D).trans D.le_succ
    | some i =>
      have e : homogenization (MvPolynomial.X (some i) : MvPolynomial (Option σ) κ) =
          C (MvPolynomial.X i) * X := by
        simp [homogenization]
      rw [map_mul, e, ← mul_assoc, coeff_mul_X, coeff_mul_C]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      exact Nat.add_le_add_right (hp D) 1

/-- The homogenization sends the extra variable to `X`. -/
@[simp]
theorem homogenization_X_none :
    homogenization (MvPolynomial.X (none : Option σ) : MvPolynomial (Option σ) κ) = X := by
  simp [homogenization]

/-- The homogenization of the monomial `c xᵐ` in the old variables is `c xᵐ X^|m|`. -/
theorem homogenization_rename_monomial (m : σ →₀ ℕ) (c : κ) :
    homogenization (MvPolynomial.rename some (MvPolynomial.monomial m c)) =
      C (MvPolynomial.monomial m c) * X ^ (m.sum fun _ e => e) := by
  rw [MvPolynomial.rename_monomial, homogenization, MvPolynomial.aeval_monomial,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod, Finsupp.sum]
  simp only [Option.elim, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul,
    map_prod, map_pow, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact (mul_assoc _ _ _).symm

/-- Every `f X^D` with `deg f ≤ D` is a homogenization. -/
theorem C_mul_X_pow_mem_range_homogenization (f : MvPolynomial σ κ) {D : ℕ}
    (hf : f.totalDegree ≤ D) : C f * X ^ D ∈ (homogenization (σ := σ) (κ := κ)).range := by
  classical
  rw [f.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun m hm => ?_
  have hm := (MvPolynomial.le_totalDegree hm).trans hf
  rw [← Nat.add_sub_cancel' hm, pow_add, ← mul_assoc]
  exact Subalgebra.mul_mem _ ((AlgHom.mem_range _).2 ⟨_, homogenization_rename_monomial m _⟩)
    (Subalgebra.pow_mem _ ((AlgHom.mem_range _).2 ⟨_, homogenization_X_none⟩) _)

end Homogenization

section Integral

variable {σ κ L : Type*} [CommRing κ] [CommRing L] [Algebra (MvPolynomial σ κ) L]

/-- A weighted bound by `N` on `Q` bounds each coefficient: `deg qᵢ ≤ (deg Q - i) N`. -/
theorem IsWeightedDegreeBounded.totalDegree_coeff_le {N : ℕ} {Q : Polynomial (MvPolynomial σ κ)}
    (h : IsWeightedDegreeBounded N Q) {i : ℕ} (hi : i ≤ Q.natDegree) :
    (Q.coeff i).totalDegree ≤ (Q.natDegree - i) * N := by
  have := h i hi
  have e : Q.natDegree * N = i * N + (Q.natDegree - i) * N := by
    rw [← add_mul, Nat.add_sub_cancel' hi]
  omega

variable (σ κ L) in
/-- The homogenization map followed by the coefficient map `κ[σ][X] → L[X]`. -/
noncomputable def homogenizationHom : MvPolynomial (Option σ) κ →+* Polynomial L :=
  (mapRingHom (algebraMap (MvPolynomial σ κ) L)).comp homogenization.toRingHom

/-- The value of `homogenizationHom` is the image of the homogenization in `L[X]`. -/
theorem homogenizationHom_apply (P : MvPolynomial (Option σ) κ) :
    homogenizationHom σ κ L P = (homogenization P).map (algebraMap _ L) :=
  rfl

/-- The power `(a X^N)^i` is `aⁱ X^(N i)`. -/
theorem C_mul_X_pow_pow (a : L) (N i : ℕ) : (C a * X ^ N) ^ i = C (a ^ i) * X ^ (N * i) := by
  rw [mul_pow, ← C_pow, ← pow_mul]

/-- A monic `Q` with `Q(a) = 0` gives the equation `aⁿ + ∑_{i < n} qᵢ aⁱ = 0`. -/
theorem pow_add_sum_eq_zero_of_aeval {Q : Polynomial (MvPolynomial σ κ)} (hQ : Q.Monic) {a : L}
    (h : aeval a Q = 0) :
    a ^ Q.natDegree + ∑ i : Fin Q.natDegree, algebraMap _ L (Q.coeff i) * a ^ (i : ℕ) = 0 := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hQ.coeff_natDegree, one_smul] at h
  refine Eq.trans ?_ h
  rw [add_comm (a ^ _)]
  congr 1
  refine (Fin.sum_univ_eq_sum_range (fun i => algebraMap _ L (Q.coeff i) * a ^ i) _).trans ?_
  exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm

/-- If `a` is weighted integral of weight `N`, then `a X^N` is integral over `κ[Option σ]`
through the homogenization. -/
theorem IsWeightedIntegral.isIntegralElem {N : ℕ} {a : L} (h : IsWeightedIntegral σ κ N a) :
    (homogenizationHom σ κ L).IsIntegralElem (C a * X ^ N) := by
  classical
  obtain ⟨Q, hQ, hQN, hQa⟩ := h
  -- Lift each `qᵢ X^((n - i) N)` to some `gᵢ ∈ κ[Option σ]`.
  choose g hg using fun i : Fin Q.natDegree => (AlgHom.mem_range _).1
    (C_mul_X_pow_mem_range_homogenization _ (hQN.totalDegree_coeff_le i.2.le))
  -- Each lifted term has the same power `X^(n N)`.
  have hterm : ∀ i : Fin Q.natDegree, homogenizationHom σ κ L (g i) * (C a * X ^ N) ^ (i : ℕ) =
      C (algebraMap _ L (Q.coeff i) * a ^ (i : ℕ)) * X ^ (Q.natDegree * N) := fun i => by
    rw [homogenizationHom_apply, hg, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
      C_mul_X_pow_pow, C_mul, show Q.natDegree * N = (Q.natDegree - i) * N + N * i by
        rw [mul_comm N, ← add_mul, Nat.sub_add_cancel i.2.le], pow_add]
    ring
  refine ⟨X ^ Q.natDegree + ∑ i : Fin Q.natDegree, C (g i) * X ^ (i : ℕ),
    monic_X_pow_add (degree_sum_fin_lt g), ?_⟩
  simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, hterm]
  rw [C_mul_X_pow_pow, ← Finset.sum_mul, ← map_sum C, mul_comm N, ← add_mul, ← C_add,
    pow_add_sum_eq_zero_of_aeval hQ hQa, C_0, zero_mul]

/-- Conversely, if `a X^N` is integral over `κ[Option σ]` through the homogenization, then `a` is
weighted integral of weight `N`. -/
theorem isWeightedIntegral_of_isIntegralElem [Nontrivial κ] {N : ℕ} {a : L}
    (h : (homogenizationHom σ κ L).IsIntegralElem (C a * X ^ N)) :
    IsWeightedIntegral σ κ N a := by
  obtain ⟨P, hP, hPa⟩ := h
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul] at hPa
  -- Read off the coefficient of `X^(n N)` in the equation.
  have key := congr_arg (fun q : Polynomial L => q.coeff (P.natDegree * N)) hPa
  simp only [coeff_add, finsetSum_coeff, coeff_zero] at key
  have hterm : ∀ i ∈ Finset.range P.natDegree,
      (homogenizationHom σ κ L (P.coeff i) * (C a * X ^ N) ^ i).coeff (P.natDegree * N) =
        algebraMap _ L ((homogenization (P.coeff i)).coeff ((P.natDegree - i) * N)) * a ^ i :=
    fun i hi => by
      rw [C_mul_X_pow_pow, ← mul_assoc, show P.natDegree * N = (P.natDegree - i) * N + N * i by
          rw [mul_comm N, ← add_mul, Nat.sub_add_cancel (Finset.mem_range.1 hi).le],
        coeff_mul_X_pow, coeff_mul_C, homogenizationHom_apply, coeff_map]
  rw [Finset.sum_congr rfl hterm, C_mul_X_pow_pow, coeff_C_mul_X_pow,
    ite_eq_left (mul_comm _ _)] at key
  refine isWeightedIntegral_of_sum
    (fun i : Fin P.natDegree => (homogenization (P.coeff i)).coeff ((P.natDegree - i) * N))
    (fun i => totalDegree_coeff_homogenization_le _ _) (Eq.trans ?_ key)
  rw [add_comm (a ^ _)]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => algebraMap _ L
    ((homogenization (P.coeff i)).coeff ((P.natDegree - i) * N)) * a ^ i) _

/-- Weighted integrality of weight `N` is integrality of `a X^N` over `κ[Option σ]` through the
homogenization. -/
theorem isWeightedIntegral_iff_isIntegralElem [Nontrivial κ] {N : ℕ} {a : L} :
    IsWeightedIntegral σ κ N a ↔ (homogenizationHom σ κ L).IsIntegralElem (C a * X ^ N) :=
  ⟨IsWeightedIntegral.isIntegralElem, isWeightedIntegral_of_isIntegralElem⟩

/-- **Products.** If `a` and `b` are weighted integral of weights `N` and `M`, then `a b` is
weighted integral of weight `N + M`. -/
theorem IsWeightedIntegral.mul [Nontrivial κ] {N M : ℕ} {a b : L}
    (ha : IsWeightedIntegral σ κ N a) (hb : IsWeightedIntegral σ κ M b) :
    IsWeightedIntegral σ κ (N + M) (a * b) := by
  refine isWeightedIntegral_of_isIntegralElem ?_
  have := ha.isIntegralElem.mul _ hb.isIntegralElem
  rwa [show C a * X ^ N * (C b * X ^ M) = C (a * b) * X ^ (N + M) by rw [C_mul, pow_add]; ring]
    at this

/-- An element integral over `κ[σ]` is weighted integral of some weight. -/
theorem exists_isWeightedIntegral_of_isIntegral {a : L} (h : IsIntegral (MvPolynomial σ κ) a) :
    ∃ N, IsWeightedIntegral σ κ N a := by
  obtain ⟨Q, hQ, hQa⟩ := h
  refine ⟨(Finset.range (Q.natDegree + 1)).sup fun i => (Q.coeff i).totalDegree, Q, hQ,
    fun i hi => ?_, by rwa [aeval_def]⟩
  rcases hi.lt_or_eq with hi | hi
  · have h1 := Finset.le_sup (f := fun i => (Q.coeff i).totalDegree)
      (Finset.mem_range_succ_iff.2 hi.le)
    refine (Nat.add_le_add_right h1 _).trans ?_
    rw [add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  · refine le_of_eq ?_
    rw [hi, hQ.coeff_natDegree, MvPolynomial.totalDegree_one, zero_add]

end Integral

end Singularity.AlgebraAux
