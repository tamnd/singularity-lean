/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.Vieta
import Singularity.Valuation.T3AxSenTate

/-!
# Characteristic polynomials of elements of absolute value at most one

Let `H` be a subfield of an algebraically closed valued field `Ω` over which conjugates have the same value
(`T3AxSenTate.IsHenselianIn`), and let `S` be a finite field extension of `H` inside `Ω`. For `y ∈ S` with
`|y| ≤ 1`, every coefficient of the characteristic polynomial of multiplication by `y`, in any basis of `S` over `H`,
has absolute value at most `1` (`valuation_charpoly_coeff_le_one`).

The proof has three steps. The elementary symmetric functions of elements of absolute value at most `1` have
absolute value at most `1`, so by Vieta's formulas a monic polynomial over `Ω` whose roots have absolute value at most
`1` has coefficients of absolute value at most `1` (`valuation_coeff_le_one_of_forall_mem_roots`). A root in `Ω` of
the characteristic polynomial of the matrix of `y` is a root of every polynomial that vanishes at `y`
(`isRoot_map_of_isRoot_charpoly_leftMulMatrix`), in particular of the minimal polynomial of `y`, so it is a conjugate
of `y` and has the value of `y`.

Example: for `S = H(√a)` with basis `1, √a` and `y = √a`, the matrix of `y` is `!![0, a; 1, 0]` and its
characteristic polynomial is `X ^ 2 - a`. Its roots are `±√a`, of the same value, and `|a| = |√a| ^ 2 ≤ 1`.

## Source

The integrality of elements of absolute value at most one over a henselian closure follows the anonymous Lean proof of
resolution of singularities posted by Bhargav Bhatt and János Kollár
(https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.LargeField.Stab

section Vieta

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0)

/-- The elementary symmetric functions of elements of absolute value at most `1` have absolute value at most `1`. -/
theorem valuation_esymm_le_one {s : Multiset Ω} (hs : ∀ z ∈ s, v z ≤ 1) (k : ℕ) : v (s.esymm k) ≤ 1 := by
  change s.esymm k ∈ v.integer
  refine Subring.multiset_sum_mem _ _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  exact Subring.multiset_prod_mem _ _ fun z hz =>
    (v.mem_integer_iff z).2 (hs z (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hz))

/-- **Vieta bound.** A monic polynomial over an algebraically closed field whose roots have absolute value at most
`1` has coefficients of absolute value at most `1`. -/
theorem valuation_coeff_le_one_of_forall_mem_roots [IsAlgClosed Ω] {f : Polynomial Ω} (hf : f.Monic)
    (hroots : ∀ z ∈ f.roots, v z ≤ 1) (k : ℕ) : v (f.coeff k) ≤ 1 := by
  by_cases hk : k ≤ f.natDegree
  · rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits f) hk, hf.leadingCoeff, one_mul,
      map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    exact valuation_esymm_le_one v hroots _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hk), map_zero]
    exact zero_le_one

end Vieta

section Eigen

variable {K S Ω : Type*} [Field K] [Ring S] [Algebra K S] [Field Ω] [Algebra K Ω]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A root in `Ω` of the characteristic polynomial of the matrix of `y` is a root of every polynomial vanishing at
`y`. -/
theorem isRoot_map_of_isRoot_charpoly_leftMulMatrix (b : Module.Basis ι K S) {y : S} {q : K[X]}
    (hq : aeval y q = 0) {μ : Ω} (hμ : ((Algebra.leftMulMatrix b y).charpoly.map (algebraMap K Ω)).IsRoot μ) :
    (q.map (algebraMap K Ω)).IsRoot μ := by
  set M := Algebra.leftMulMatrix b y
  set A := M.map (algebraMap K Ω)
  have hM : aeval M q = 0 := by
    rw [Polynomial.aeval_algHom_apply, hq, map_zero]
  have hA : aeval A q = 0 := by
    have : A = (Algebra.ofId K Ω).mapMatrix M := rfl
    rw [this, Polynomial.aeval_algHom_apply, hM, map_zero]
  set f := Matrix.toLin' A
  have hf : aeval f (q.map (algebraMap K Ω)) = 0 := by
    rw [show f = Matrix.toLinAlgEquiv' A from rfl, Polynomial.aeval_algEquiv, AlgHom.comp_apply,
      Polynomial.aeval_map_algebraMap, hA, map_zero]
  have hroot : f.charpoly.IsRoot μ := by
    rwa [Matrix.charpoly_toLin', Matrix.charpoly_map]
  exact (Module.End.isRoot_of_hasEigenvalue
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).2 hroot)).dvd (minpoly.dvd Ω f hf)

end Eigen

section Henselian

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] {H : Subfield Ω}

/-- Over a henselian subfield, the minimal polynomial of an integral element of absolute value at most `1` has
coefficients of absolute value at most `1`. -/
theorem valuation_minpoly_coeff_le_one (hH : T3AxSenTate.IsHenselianIn H) {y : Ω} (hint : IsIntegral H y)
    (hy : Valued.v y ≤ 1) (k : ℕ) : Valued.v ((minpoly H y).coeff k : Ω) ≤ 1 := by
  have hmap : ((minpoly H y).map (algebraMap H Ω)).Monic := (minpoly.monic hint).map _
  have h := valuation_coeff_le_one_of_forall_mem_roots Valued.v hmap (fun z hz => ?_) k
  · rwa [Polynomial.coeff_map] at h
  · have hz' : aeval z (minpoly H y) = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      exact (Polynomial.mem_roots hmap.ne_zero).1 hz
    rw [hH y z hint (isConjRoot_of_aeval_eq_zero hint hz')]
    exact hy

/-- **Integrality of elements of absolute value at most one.** Let `S` be a finite extension of a henselian subfield
`H` of `Ω`, with `S → Ω` compatible with `H`. If `|y| ≤ 1`, then every coefficient of the characteristic polynomial of
the matrix of multiplication by `y` in a basis of `S` over `H` has absolute value at most `1`. -/
theorem valuation_charpoly_coeff_le_one (hH : T3AxSenTate.IsHenselianIn H) {S : Type*} [Field S] [Algebra H S]
    [Algebra S Ω] [IsScalarTower H S Ω] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι H S) {y : S}
    (hy : Valued.v (algebraMap S Ω y) ≤ 1) (k : ℕ) :
    Valued.v ((Algebra.leftMulMatrix b y).charpoly.coeff k : Ω) ≤ 1 := by
  have : Module.Finite H S := Module.Finite.of_basis b
  have hint : IsIntegral H (algebraMap S Ω y) :=
    (IsIntegral.of_finite H y).map (IsScalarTower.toAlgHom H S Ω)
  have hmon : ((Algebra.leftMulMatrix b y).charpoly.map (algebraMap H Ω)).Monic :=
    (Matrix.charpoly_monic _).map _
  have h := valuation_coeff_le_one_of_forall_mem_roots Valued.v hmon (fun z hz => ?_) k
  · rwa [Polynomial.coeff_map] at h
  · have hq : aeval y (minpoly H (algebraMap S Ω y)) = 0 := by
      apply (algebraMap S Ω).injective
      rw [← Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
    have hz' := isRoot_map_of_isRoot_charpoly_leftMulMatrix b hq ((Polynomial.mem_roots hmon.ne_zero).1 hz)
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hz'
    rw [hH _ z hint (isConjRoot_of_aeval_eq_zero hint hz')]
    exact hy

end Henselian

end Singularity.LargeField.Stab
