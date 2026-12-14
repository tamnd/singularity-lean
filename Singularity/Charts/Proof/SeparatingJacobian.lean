/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Henselization
import Singularity.Monomialization.Induction.NewtonHenselization

/-!
# Separable tuples by a Jacobian

A tuple `z = (z_1, ..., z_e)` of elements of `Ω = κ((t^ℝ))` has a separating Jacobian over a subfield `F` if there are polynomials `P_1, ..., P_e` over `F` in `e` variables with `P_i(z) = 0` for every `i` and `det (∂P_i/∂Z_j (z)) ≠ 0`. This file proves that this holds exactly when every `z_i` is separable over `F`. Since the henselization `F^h` (Definition 20.2.5, `Charts.henselization`) is the set of limits of elements of `F` that are separable over `F`, the conditions `z_i ∈ F^h` for all `i` are equivalent to density (`z_i` in the closure of `F`) together with a separating Jacobian.

This is the separability half of the dense form of a Hensel frame: with `F = E(z'')`, the condition `z_i ∈ E(z'')^h` splits into a density statement and a Jacobian condition, and the Jacobian condition can be checked on polynomial relations.

## Main definitions and results

* `Charts.HasSeparatingJacobian F z`: the tuple `z` satisfies polynomial relations over `F` with nonzero Jacobian determinant at `z`.
* `Charts.isSeparable_of_hasSeparatingJacobian`: a tuple with a separating Jacobian over `F` is separable over `F`.
* `Charts.hasSeparatingJacobian_of_isSeparable`: the converse, with the minimal polynomials as relations.
* `Charts.forall_mem_henselization_iff`: `z_i ∈ F^h` for all `i` if and only if every `z_i` is a limit of elements of `F` and `z` has a separating Jacobian over `F`.

## The proof

The Jacobian criterion is `Monomialization.isSeparable_of_det_ne_zero` (from item (H6) of Proposition 14.1.4): the universal derivation of `F(z)/F` kills every `z_j` because the Jacobian matrix is invertible, so `Ω_{F(z)/F} = 0` and `F(z)/F` is separable. The converse takes `P_i` to be the minimal polynomial of `z_i` in the variable `Z_i`, so that the Jacobian matrix is diagonal with entries `(minpoly z_i)'(z_i) ≠ 0`.

-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The tuple `z` has a separating Jacobian over the subfield `F`: there are polynomials `P_i` over `F` in `e` variables with `P_i(z) = 0` for every `i` and `det (∂P_i/∂Z_j (z)) ≠ 0`. For `F = E(z'')` with every `z''_i` separable over `E(z)` this is the condition `det (∂z''_i/∂z_j) ≠ 0`. -/
def HasSeparatingJacobian (F : IntermediateField k (HahnSeries ℝ κ)) {e : ℕ}
    (z : Fin e → HahnSeries ℝ κ) : Prop :=
  ∃ P : Fin e → MvPolynomial (Fin e) F, (∀ i, MvPolynomial.aeval z (P i) = 0) ∧
    (Matrix.of fun i j => MvPolynomial.aeval z (MvPolynomial.pderiv j (P i))).det ≠ 0

/-- **The Jacobian criterion.** A tuple with a separating Jacobian over `F` is separable over `F`. -/
theorem isSeparable_of_hasSeparatingJacobian {F : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {z : Fin e → HahnSeries ℝ κ} (hJ : HasSeparatingJacobian F z) (i : Fin e) :
    IsSeparable F (z i) :=
  let ⟨_, hP, hdet⟩ := hJ
  Monomialization.isSeparable_of_det_ne_zero hP hdet i

/-- **The converse of the Jacobian criterion.** A tuple separable over `F` has a separating Jacobian over `F`: take `P_i` to be the minimal polynomial of `z_i` in the variable `Z_i`. -/
theorem hasSeparatingJacobian_of_isSeparable {F : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {z : Fin e → HahnSeries ℝ κ} (hsep : ∀ i, IsSeparable F (z i)) : HasSeparatingJacobian F z := by
  classical
  have hev : ∀ i (p : Polynomial F),
      MvPolynomial.aeval z (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin e) F) p) =
      Polynomial.aeval (z i) p := fun i p => by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  refine ⟨fun i => Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin e) F) (minpoly F (z i)),
    fun i => ?_, ?_⟩
  · rw [hev, minpoly.aeval]
  have hmat : (Matrix.of fun i j => MvPolynomial.aeval z
      (MvPolynomial.pderiv j (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin e) F)
        (minpoly F (z i))))) =
      Matrix.diagonal fun i => Polynomial.aeval (z i) (Polynomial.derivative (minpoly F (z i))) := by
    ext i j
    rw [Matrix.of_apply, Derivation.map_aeval, MvPolynomial.pderiv_X, smul_eq_mul, map_mul, hev,
      Matrix.diagonal_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [hmat, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ =>
    Polynomial.Separable.aeval_derivative_ne_zero (hsep i) (minpoly.aeval F (z i))

/-- The henselization `F^h` is the set of elements that are separable over `F` and lie in the closure of `F`. -/
theorem mem_henselization_iff_mem_limitClosure {F : IntermediateField k (HahnSeries ℝ κ)}
    {f : HahnSeries ℝ κ} : f ∈ henselization F ↔ IsSeparable F f ∧ f ∈ limitClosure F := by
  rw [← mem_henselizationField, ← SetLike.mem_coe, coe_henselizationField]

/-- **Density and a Jacobian.** Every `z_i` lies in `F^h` if and only if every `z_i` is a limit of elements of `F` and `z` has a separating Jacobian over `F`. With `F = E(z'')` this is the condition `z_i ∈ E(z'')^h` of a Hensel frame. -/
theorem forall_mem_henselization_iff {F : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {z : Fin e → HahnSeries ℝ κ} :
    (∀ i, z i ∈ henselization F) ↔ (∀ i, z i ∈ limitClosure F) ∧ HasSeparatingJacobian F z := by
  simp only [mem_henselization_iff_mem_limitClosure]
  exact ⟨fun h => ⟨fun i => (h i).2, hasSeparatingJacobian_of_isSeparable fun i => (h i).1⟩,
    fun h i => ⟨isSeparable_of_hasSeparatingJacobian h.2 i, h.1 i⟩⟩

end Singularity.Charts
