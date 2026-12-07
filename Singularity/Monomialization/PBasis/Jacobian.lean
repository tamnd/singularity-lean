/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.JacobianSeveral
import Singularity.Monomialization.PBasis.Taylor

/-!
# The absolute Jacobian matrix

This file formalizes Definition 3.3.3 of Volume 10 of the handbook, Step 1 of the proof of Theorem 3.3.6, and the half of Theorem 3.3.6 that says where the absolute Jacobian matrix has full rank, the quotient is regular. Let `p` be a prime and `k` a field of characteristic `p` with a finite `p`-basis `b : ι → k`, in the form `IsRingPBasis p b` of `Singularity/Algebra/PBasisRing.lean`. Let `P = k[T_i : i ∈ σ]`.

The absolute derivations of `P` are the derivations over `ℤ` indexed by `σ ⊕ ι`: the partial derivative `∂/∂T_i` for `i ∈ σ`, and for `m ∈ ι` the derivation `∂_{b_m}` of `k` applied to the coefficients. The absolute Jacobian matrix of `g_1, ..., g_r ∈ P` has the entry `D_j (g_a)` at `(a, j)`.

## Main results

* `Singularity.coeffDerivation`: a derivation of `k` over `ℤ`, applied to the coefficients, is a derivation of `k[T]`.
* `Singularity.IsRingPBasis.absoluteDerivation`: the absolute derivations `∂/∂T_i` and `∂_{b_m}` of `k[T]`.
* `Singularity.IsRingPBasis.absoluteDerivation_coord`: `D_j` takes the value `1` on the coordinate `j` and `0` on the others. The coordinates are `T_i` and `b_m` (`Singularity.absoluteCoord`).
* `Singularity.IsRingPBasis.derivation_apply_eq_sum`: Step 1 of the proof of Theorem 3.3.6. Each derivation `D : k[T] → M` over `ℤ` into a `k[T]`-module satisfies `D g = ∑_i ∂g/∂T_i D(T_i) + ∑_m ∂_{b_m} g D(b_m)`. So `Der(P, M) ≅ M^{σ ⊕ ι}` and `Ω_P` is free on the `dT_i` and `db_m`.
* `Singularity.IsRingPBasis.absoluteJacobianMatrix`: the absolute Jacobian matrix of Definition 3.3.3.
* `Singularity.IsRingPBasis.regularLocus_quotient_of_absoluteJacobian`: a half of Theorem 3.3.6. Let `σ` be finite and `A = P/(g_1, ..., g_r)`. Each prime of `A` that does not contain the image of an `r × r` minor of the absolute Jacobian matrix is in the regular locus.

## The proof

The coefficient derivation is the map `AddMonoidAlgebra.map` of `D`. The Leibniz rule holds on products of monomials, and both sides are additive in each factor.

For Step 1, let `E = D - ∑_j D_j (·) D(c_j)`, where `c_j` runs over the coordinates. This is a derivation that kills each coordinate. It kills each `a ^ p` because `p = 0` in `P`, and each monomial in the `b_m`. Each element of `k` is a sum `∑_c g_c ^ p b^c`, so `E` kills `k`, and it kills `k[T]` by induction on polynomials.

For the regularity statement, the absolute derivations are derivations of the regular ring `k[T]`. The criterion `Singularity.Algebra.regularLocus_quotient_of_derivationMatrix` of `Singularity/Algebra/JacobianSeveral.lean` applies to any `r` derivations.

## What is not proved

The other half of Theorem 3.3.6 is not proved: the bound `rank J(q) ≤ ht(I P_Q)`, the converse that a regular point has `rank J(q) = ht(I P_Q)`, and the description of `Jac(A)`. These need the Fitting ideals of `Ω_A`, which Mathlib does not have, and Step 3 of the book's proof, that the differentials of a local ring of characteristic `p` separate its cotangent space. The regularity statement here uses one `r × r` minor for `r` equations, so it is the case of a complete intersection at the point. The book takes minors of size `ht(I P_Q)` for any number of equations.
-/

namespace Singularity

open MvPolynomial Ideal

section CoeffDerivation

variable {k σ : Type*} [CommRing k]

/-- The additive map of `k[T_i : i ∈ σ]` that applies an additive map `D` of `k` to the coefficients. -/
private noncomputable def coeffMap (D : k →+ k) : MvPolynomial σ k →+ MvPolynomial σ k where
  toFun := AddMonoidAlgebra.map D
  map_zero' := AddMonoidAlgebra.map_zero D
  map_add' := AddMonoidAlgebra.map_add D

private theorem coeffMap_monomial (D : k →+ k) (u : σ →₀ ℕ) (a : k) :
    coeffMap D (monomial u a) = monomial u (D a) := by
  rw [← single_eq_monomial, ← single_eq_monomial]
  exact AddMonoidAlgebra.map_single D a u

/-- Let `D` be a derivation of `k` over `ℤ`. The map `∑_γ c_γ T^γ ↦ ∑_γ D(c_γ) T^γ`, which applies `D` to the coefficients, is a derivation of `k[T_i : i ∈ σ]` over `ℤ`. -/
noncomputable def coeffDerivation (D : Derivation ℤ k k) :
    Derivation ℤ (MvPolynomial σ k) (MvPolynomial σ k) :=
  Derivation.mk' (coeffMap D.toLinearMap.toAddMonoidHom).toIntLinearMap fun f g => by
    simp only [AddMonoidHom.coe_toIntLinearMap, smul_eq_mul]
    induction f using MvPolynomial.induction_on' with
    | monomial u a =>
      induction g using MvPolynomial.induction_on' with
      | monomial v c =>
        rw [monomial_mul_monomial, coeffMap_monomial, coeffMap_monomial, coeffMap_monomial,
          monomial_mul_monomial, monomial_mul_monomial, add_comm v u, ← map_add]
        exact congrArg (monomial (u + v)) (D.leibniz a c)
      | add g g' hg hg' => rw [mul_add, map_add, hg, hg', map_add]; ring
    | add f f' hf hf' => rw [add_mul, map_add, hf, hf', map_add]; ring

/-- The coefficients of `coeffDerivation D f` are the values of `D` on the coefficients of `f`. -/
theorem coeff_coeffDerivation (D : Derivation ℤ k k) (f : MvPolynomial σ k) (u : σ →₀ ℕ) :
    (coeffDerivation D f).coeff u = D (f.coeff u) :=
  rfl

/-- `coeffDerivation D (c T^u) = D(c) T^u`. -/
theorem coeffDerivation_monomial (D : Derivation ℤ k k) (u : σ →₀ ℕ) (a : k) :
    coeffDerivation D (monomial u a) = monomial u (D a) :=
  coeffMap_monomial _ u a

/-- `coeffDerivation D (C a) = C (D a)`. -/
theorem coeffDerivation_C (D : Derivation ℤ k k) (a : k) :
    coeffDerivation (σ := σ) D (C a) = C (D a) :=
  coeffDerivation_monomial D 0 a

/-- `coeffDerivation D` kills the variables. -/
theorem coeffDerivation_X (D : Derivation ℤ k k) (i : σ) :
    coeffDerivation D (X i : MvPolynomial σ k) = 0 := by
  rw [X, coeffDerivation_monomial, D.map_one_eq_zero, monomial_zero]

variable (σ) in
/-- The coordinates of `k[T_i : i ∈ σ]` for the absolute derivations: `T_i` for `i ∈ σ` and the constant `b_m` for `m ∈ ι`. -/
noncomputable def absoluteCoord {ι : Type*} (b : ι → k) : σ ⊕ ι → MvPolynomial σ k :=
  Sum.elim X fun m => C (b m)

end CoeffDerivation

section Absolute

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {b : ι → k}

omit [Fintype ι] [DecidableEq ι] in
/-- Each integer is a `p`-th power in a ring of characteristic `p`. -/
theorem exists_pow_eq_algebraMap_int (a : ℤ) : ∃ c : k, c ^ p = algebraMap ℤ k a :=
  ⟨a, by rw [← frobenius_def, map_intCast, eq_intCast]⟩

variable (σ : Type*)

namespace IsRingPBasis

variable (hb : IsRingPBasis p b)

/-- The absolute derivations of `k[T_i : i ∈ σ]` over `ℤ` (Definition 3.3.3). For `i ∈ σ` it is the partial derivative `∂/∂T_i`. For `m ∈ ι` it is the derivation `∂_{b_m}` of the `p`-basis, applied to the coefficients. -/
noncomputable def absoluteDerivation :
    σ ⊕ ι → Derivation ℤ (MvPolynomial σ k) (MvPolynomial σ k) :=
  Sum.elim (fun i => (pderiv i).restrictScalars ℤ)
    fun m => coeffDerivation (hb.derivation exists_pow_eq_algebraMap_int m)

/-- The absolute derivation `D_j` takes the value `1` on the coordinate `j` and `0` on the other coordinates. -/
theorem absoluteDerivation_coord [DecidableEq σ] (j j' : σ ⊕ ι) :
    hb.absoluteDerivation σ j (absoluteCoord σ b j') = if j = j' then 1 else 0 := by
  rcases j with i | m <;> rcases j' with i' | m'
  · simp [absoluteDerivation, absoluteCoord, Derivation.restrictScalars_apply, pderiv_X,
      Pi.single_apply, eq_comm]
  · simp [absoluteDerivation, absoluteCoord, Derivation.restrictScalars_apply]
  · simp [absoluteDerivation, absoluteCoord, coeffDerivation_X]
  · simp only [absoluteDerivation, absoluteCoord, Sum.elim_inr, coeffDerivation_C,
      hb.derivation_coord, Sum.inr.injEq]
    split_ifs <;> simp

/-- **Step 1 of the proof of Theorem 3.3.6.** Let `σ` be finite and let `M` be a `k[T]`-module. Each derivation `D : k[T] → M` over `ℤ` satisfies `D g = ∑_j D_j(g) D(c_j)`, where `D_j` runs over the absolute derivations and `c_j` over the coordinates `T_i` and `b_m`. So `D` is determined by its values on the coordinates, and `Ω_{k[T]}` is free on the `dT_i` and `db_m`. -/
theorem derivation_apply_eq_sum [Fintype σ] {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial σ k) M] (D : Derivation ℤ (MvPolynomial σ k) M) (g : MvPolynomial σ k) :
    D g = ∑ j, hb.absoluteDerivation σ j g • D (absoluteCoord σ b j) := by
  classical
  set E : Derivation ℤ (MvPolynomial σ k) M := D - ∑ j,
    (LinearMap.toSpanSingleton (MvPolynomial σ k) M (D (absoluteCoord σ b j))).compDer
      (hb.absoluteDerivation σ j) with hE
  have happly : ∀ f, E f = D f - ∑ j, hb.absoluteDerivation σ j f • D (absoluteCoord σ b j) := by
    intro f
    rw [hE, Derivation.sub_apply, Algebra.derivation_sum_apply]
    rfl
  have hcoord : ∀ j', E (absoluteCoord σ b j') = 0 := by
    intro j'
    rw [happly]
    simp [hb.absoluteDerivation_coord]
  have hpow : ∀ a : k, E (C a ^ p) = 0 := by
    intro a
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (MvPolynomial σ k), CharP.cast_eq_zero,
      zero_smul]
  have hC : ∀ a : k, E (C a) = 0 := by
    intro a
    obtain ⟨g, rfl⟩ := hb.mem a
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [map_mul, map_pow, map_taylorMonomial, Derivation.leibniz, hpow,
      derivation_taylorMonomial_eq_zero_of_forall E (x := fun m => C (b m))
        (fun m => hcoord (Sum.inr m)), smul_zero, smul_zero, add_zero]
  have hzero : E g = 0 := by
    induction g using MvPolynomial.induction_on with
    | C a => exact hC a
    | add f f' hf hf' => rw [map_add, hf, hf', add_zero]
    | mul_X f i hf =>
      rw [Derivation.leibniz, hf, smul_zero, add_zero]
      have := hcoord (Sum.inl i)
      simp only [absoluteCoord, Sum.elim_inl] at this
      rw [this, smul_zero]
  rw [happly, sub_eq_zero] at hzero
  exact hzero

/-- The absolute Jacobian matrix of `g_1, ..., g_r ∈ k[T]` (Definition 3.3.3). The entry at `(a, j)` is `D_j (g_a)`, where `D_j` runs over the absolute derivations `∂/∂T_i` and `∂_{b_m}`. -/
noncomputable def absoluteJacobianMatrix {r : ℕ} (g : Fin r → MvPolynomial σ k) :
    Matrix (Fin r) (σ ⊕ ι) (MvPolynomial σ k) :=
  Matrix.of fun a j => hb.absoluteDerivation σ j (g a)

/-- **The absolute Jacobian criterion, the regular half** (a half of Theorem 3.3.6). Let `σ` be finite, let `g_1, ..., g_r ∈ k[T_i : i ∈ σ]` and let `A = k[T]/(g_1, ..., g_r)`. Choose `r` columns `e` of the absolute Jacobian matrix. Each prime of `A` that does not contain the image of the minor on these columns is in the regular locus of `A`. -/
theorem regularLocus_quotient_of_absoluteJacobian [Finite σ] {r : ℕ}
    (g : Fin r → MvPolynomial σ k) (e : Fin r → σ ⊕ ι) :
    (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (span (Set.range g))
      ((hb.absoluteJacobianMatrix σ g).submatrix id e).det) :
        Set (PrimeSpectrum (MvPolynomial σ k ⧸ span (Set.range g)))) ⊆
      Algebra.regularLocus (MvPolynomial σ k ⧸ span (Set.range g)) :=
  Algebra.regularLocus_quotient_of_derivationMatrix (fun j => hb.absoluteDerivation σ (e j)) g

end IsRingPBasis

end Absolute

end Singularity
