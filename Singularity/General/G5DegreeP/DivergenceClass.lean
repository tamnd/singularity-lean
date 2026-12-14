/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G5DegreeP.TypeThreeOne
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.ZMod.Basic

/-!
# The class of the divergence along an invariant curve

This file formalizes note 53, Section 5: Lemma 5.1 and Proposition 5.2, the sharp form of note 51, Lemma 2.5. It closes the open part "Lemma 2.5" of `TypeThreeOne.lean`.

**The abstract setting.** `A` is a commutative `R`-algebra and `P : ι → Derivation R A A` is a finite family of derivations that commute pairwise. In `k[[z₁, ..., z_n]]` the family is `pderiv`, the partial derivatives in the parameters `z`. A field is given by its components `F`: it is `vectorField P F = ∑ k, F k • P k`. Its divergence in the parameters `z` is `divergence P F = ∑ k, P k (F k)`. A change of parameters is a family `z : ι → A` with an invertible Jacobian matrix `jacobian P z = (P j (z i))`. The partial derivatives in the new parameters are `newPartial P z i = ∑ j, (J⁻¹) j i • P j` (they satisfy `∂'_i (z l) = δ_il`, and the field written in the new parameters is the same derivation), and the divergence in the new parameters is `divergenceIn P F z`. The proofs compute with the Jacobian matrix and Jacobi's formula `D (det M) = tr (adj M · D M)`. They do not use differential forms.

**The curve.** A curve `C` with ring `O_C = B` is a ring map `φ : A →+* B`. The curve is invariant and the field restricts to `g δ` on `C` (`RestrictsTo D φ δ g`) if `φ (D f) = g * δ (φ f)` for all `f`. In the note `δ = ∂_x` and `D_C = g ∂_x`.

* Target: G5.2 (sub-target of G5).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Section 5.10 (points with no flag).
* Status: proved. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 53, Section 5 (Lemma 5.1, Proposition 5.2 and Remark (1)); note 51, Lemma 2.5 and Corollary 2.6; issue G5.2-12, #1426; tracking issue #1236.

## Main results

* `derivation_det`: Jacobi's formula `D (det M) = tr (adj M · D M)` for a derivation `D` of a commutative ring.
* `newPartial_apply_self`, `vectorField_newPartial`: the new partial derivatives are dual to the new parameters, and the field is the same in the new parameters.
* `trace_adjugate_mul_jacobian_vectorField`, `det_mul_divergenceIn`, `divergenceIn_eq`: note 53, Lemma 5.1 (b). `div_{z'}(D) = div_z(D) + D(U) / U` with `U = det (∂ z'_i / ∂ z_j)`.
* `divergence_smul`, `divergenceIn_smul`: note 53, Lemma 5.1 (c). `div(uD) = u div(D) + D(u)`, in all parameters.
* `restrict_divergenceIn_sub_mem`, `mk_restrict_divergenceIn`, `mk_restrict_divergenceIn_eq`: note 53, Proposition 5.2 (a). The class of `div(D)|_C` in `O_C / (g)` does not depend on the parameters.
* `RestrictsTo.smul`, `span_unit_mul_eq`, `mk_restrict_divergenceIn_smul`, `RestrictsTo.of_mul`: Proposition 5.2 (b). `uD` restricts to `u|_C g δ`, the ideal `(u|_C g) = (g)` for a unit `u`, and the class of `uD` is `u|_C` times the class of `D`. A new parameter of `C` multiplies `g` by a unit.
* `divergenceIn_add`, `RestrictsTo.add`, `mk_restrict_divergenceIn_add`: adding a field `E` with `C ⊆ Sing E`. Then `g` does not change, and the class changes by `div(E)|_C`, which does not depend on the parameters.
* `restrict_divergenceIn_of_zero`: Proposition 5.2 (d). If `g = 0`, then `div(D)|_C` does not depend on the parameters.
* `axisHom`, `restrictsTo_axis`: the restriction to the `z_i` axis is a ring map, and a field for which the axis is invariant restricts to `g ∂_x` with `g = D(z_i)|_C`.
* `X_pow_dvd_restrictAxis_divergenceIn_sub`, `coeff_restrictAxis_divergenceIn_threeOne_flagOrder`, `not_isTiePatternThreeOne_of_order_divergenceIn_eq`: note 51, Lemma 2.5, and Corollary 2.6 in any parameters, for a `(3,1)` flag.
* `one_add_X_mul_restrict_witness_sub`, `span_restrict_witness_sub`, `order_restrict_witness_sub`, `isLeast_span_restrict`: Proposition 5.2 (c). The change `z'₂ = (1 + z₁) z₂` changes `div(D)|_C` by `g / (1 + x)`, which generates `(g)` and has the order of `g`. So no smaller ideal than `(g)` works.
* `constantCoeff_eq_zero_of_derivative_eq_self`, `restrict_divergenceIn_sub_ne`: Proposition 5.2 (c), last part. In characteristic `p`, `v' = v` has no unit solution in `k[[x]]`, so `g` itself is never a change when `g ≠ 0`.
* `fieldQ'`, `fieldQ'_isFlagThreeOne`, `fieldQ'_head`, `fieldQ'_wAxis`: Remark (1) of note 53, Section 5. At the point `Q'` (`p = 7`) the head curve has `g = -3 x ^ 2` and `div(D)|_C ≡ 2 x` modulo `x ^ 2` in all parameters, while the `w` axis lies in `Sing` and `div(D)` restricted to it is `0` in all parameters. So the class depends on the curve, and the test of note 51, Corollary 2.6 is a test for one flag.

## Not formalized

* Lemma 5.1 (a) (the Lie derivative of `dz₁ ∧ ... ∧ dz_n`). The proofs here use the Jacobian matrix in its place.
* The converse inclusion in Proposition 5.2 (c): each element `g v' / v` with `v` a unit of `k[[x]]` is a change. Only the inclusion of the changes in `g · dlog` (`restrict_divergenceIn_sub`) and the witness `witnessChange` are formalized.
* That the partial derivatives in `k[[z]]` for a regular system of parameters `z'` are `newPartial`. Here `newPartial` is the definition; `newPartial_apply_self` shows that it has the defining property `∂'_i z'_l = δ_il`.

## References

* Note 53, Section 5; note 51, Lemma 2.5 and Corollary 2.6; issue G5.2-12, #1426; tracking issue #1236.
-/

namespace Singularity.General.G5DegreeP

open Matrix

/-! ### The abstract setting -/

section Abstract

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The field `∑ k, F k ∂_k` with components `F` in the derivations `P`. -/
def vectorField (P : ι → Derivation R A A) (F : ι → A) : Derivation R A A :=
  ∑ k, F k • P k

omit [DecidableEq ι] in
theorem vectorField_apply (P : ι → Derivation R A A) (F : ι → A) (f : A) :
    vectorField P F f = ∑ k, F k * P k f := by
  simp [vectorField, Derivation.smul_apply]

/-- The divergence `∑ k, ∂_k (F k)` of the field with components `F`. -/
def divergence (P : ι → Derivation R A A) (F : ι → A) : A :=
  ∑ k, P k (F k)

/-- The Jacobian matrix `(∂_j z_i)` of the family `z`. -/
def jacobian (P : ι → Derivation R A A) (z : ι → A) : Matrix ι ι A :=
  Matrix.of fun i j => P j (z i)

/-- The partial derivatives in the parameters `z`: `∂'_i = ∑_j (J⁻¹)_{ji} ∂_j` with `J = jacobian P z`. -/
noncomputable def newPartial (P : ι → Derivation R A A) (z : ι → A) (i : ι) :
    Derivation R A A :=
  ∑ j, (jacobian P z)⁻¹ j i • P j

/-- The divergence of the field with components `F` in the parameters `z`: `∑_i ∂'_i (D(z_i))` with `D = vectorField P F`. -/
noncomputable def divergenceIn (P : ι → Derivation R A A) (F : ι → A) (z : ι → A) : A :=
  divergence (newPartial P z) fun i => vectorField P F (z i)

theorem newPartial_apply (P : ι → Derivation R A A) (z : ι → A) (i : ι) (f : A) :
    newPartial P z i f = ∑ j, (jacobian P z)⁻¹ j i * P j f := by
  simp [newPartial, Derivation.smul_apply]

/-- The new partial derivatives are dual to the new parameters: `∂'_i (z l) = δ_il`. -/
theorem newPartial_apply_self {P : ι → Derivation R A A} {z : ι → A}
    (hz : IsUnit (jacobian P z).det) (i l : ι) :
    newPartial P z i (z l) = if l = i then 1 else 0 := by
  rw [newPartial_apply, ← Matrix.one_apply, ← Matrix.mul_nonsing_inv _ hz, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jacobian, Matrix.of_apply, mul_comm]

/-- The field written in the new parameters is the same derivation: `∑_i D(z_i) ∂'_i = D`. -/
theorem vectorField_newPartial {P : ι → Derivation R A A} {z : ι → A}
    (hz : IsUnit (jacobian P z).det) (F : ι → A) :
    vectorField (newPartial P z) (fun i => vectorField P F (z i)) = vectorField P F := by
  ext f
  set J := jacobian P z
  set w : ι → A := fun j => P j f
  have h1 : (fun i => vectorField P F (z i)) = J *ᵥ F := by
    funext i
    simp [vectorField_apply, Matrix.mulVec, dotProduct, J, jacobian, mul_comm]
  have h2 : (fun i => newPartial P z i f) = w ᵥ* J⁻¹ := by
    funext i
    simp [newPartial_apply, Matrix.vecMul, dotProduct, w, J, mul_comm]
  have h3 : vectorField (newPartial P z) (fun i => vectorField P F (z i)) f =
      (J *ᵥ F) ⬝ᵥ (w ᵥ* J⁻¹) := by
    rw [vectorField_apply, ← h1, ← h2]
    rfl
  rw [h3, dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, Matrix.nonsing_inv_mul _ hz,
    vecMul_one, dotProduct_comm, vectorField_apply]
  rfl

/-! #### Jacobi's formula -/

omit [Fintype ι] in
private theorem derivation_prod (D : Derivation R A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hai : a ≠ i := by rintro rfl; exact ha hi
    rw [Finset.erase_insert_of_ne hai,
      Finset.prod_insert fun h => ha (Finset.mem_of_mem_erase h), mul_assoc]

/-- **Jacobi's formula** for a derivation `D` of a commutative ring: `D (det M) = tr (adj M · D M)`, with `D M` the matrix `M` with `D` applied to each entry. -/
theorem derivation_det (D : Derivation R A A) (M : Matrix ι ι A) :
    D M.det = (M.adjugate * M.map D).trace := by
  have key : ∀ i, (M.adjugate * M.map D) i i = (M.updateCol i fun l => D (M l i)).det := by
    intro i
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rfl
  simp only [Matrix.trace, Matrix.diag, key, det_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derivation_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.smul_def]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateCol_apply, ite_eq_right (Finset.ne_of_mem_erase hj)]
  · rw [Matrix.updateCol_apply, ite_eq_left rfl]

/-! #### Lemma 5.1 (b): the change of parameters -/

variable {P : ι → Derivation R A A}

omit [DecidableEq ι] in
/-- The Jacobian matrix of `D(z)` is `J · (∂_j F_k) + D J`, for commuting `P` (note 53, proof of Lemma 5.1 (b), with the chain rule in place of differential forms). -/
theorem jacobian_vectorField (hP : ∀ j k f, P j (P k f) = P k (P j f)) (F z : ι → A) :
    jacobian P (fun i => vectorField P F (z i)) =
      jacobian P z * jacobian P F + (jacobian P z).map (vectorField P F) := by
  ext i j
  simp only [jacobian, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
    vectorField_apply, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, hP j]
  rw [add_comm]

omit [DecidableEq ι] in
theorem trace_jacobian (F : ι → A) : (jacobian P F).trace = divergence P F := rfl

/-- **Note 53, Lemma 5.1 (b), without inverses**: `tr (adj J · ∂(D z)) = det J · div_z(D) + D(det J)` with `J = jacobian P z`. -/
theorem trace_adjugate_mul_jacobian_vectorField (hP : ∀ j k f, P j (P k f) = P k (P j f))
    (F z : ι → A) :
    ((jacobian P z).adjugate * jacobian P (fun i => vectorField P F (z i))).trace =
      (jacobian P z).det * divergence P F + vectorField P F (jacobian P z).det := by
  rw [jacobian_vectorField hP, Matrix.mul_add, ← Matrix.mul_assoc, adjugate_mul, Matrix.trace_add,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, trace_jacobian, smul_eq_mul,
    derivation_det]

/-- The divergence in the parameters `z` is `tr (J⁻¹ · ∂(D z))`. -/
theorem divergenceIn_eq_trace (F z : ι → A) :
    divergenceIn P F z = ((jacobian P z)⁻¹ * jacobian P (fun i => vectorField P F (z i))).trace := by
  rw [Matrix.trace_mul_comm, divergenceIn, divergence]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, newPartial_apply, jacobian,
    Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Note 53, Lemma 5.1 (b)**: `U · div_{z}(D) = U · div(D) + D(U)` with `U = det (∂_j z_i)` a unit. -/
theorem det_mul_divergenceIn (hP : ∀ j k f, P j (P k f) = P k (P j f)) {z : ι → A}
    (hz : IsUnit (jacobian P z).det) (F : ι → A) :
    (jacobian P z).det * divergenceIn P F z =
      (jacobian P z).det * divergence P F + vectorField P F (jacobian P z).det := by
  rw [divergenceIn_eq_trace, Matrix.inv_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← mul_assoc, Ring.mul_inverse_cancel _ hz, one_mul, trace_adjugate_mul_jacobian_vectorField hP]

/-- **Note 53, Lemma 5.1 (b)**: `div_{z}(D) = div(D) + D(U) / U` with `U = det (∂_j z_i)` a unit. -/
theorem divergenceIn_eq (hP : ∀ j k f, P j (P k f) = P k (P j f)) {z : ι → A}
    (hz : IsUnit (jacobian P z).det) (F : ι → A) :
    divergenceIn P F z =
      divergence P F + vectorField P F (jacobian P z).det * Ring.inverse (jacobian P z).det := by
  have hu := Ring.mul_inverse_cancel _ hz
  calc divergenceIn P F z
      = (jacobian P z).det * divergenceIn P F z * Ring.inverse (jacobian P z).det := by
        rw [mul_comm (jacobian P z).det, mul_assoc, hu, mul_one]
    _ = ((jacobian P z).det * divergence P F + vectorField P F (jacobian P z).det) *
        Ring.inverse (jacobian P z).det := by rw [det_mul_divergenceIn hP hz F]
    _ = divergence P F + vectorField P F (jacobian P z).det * Ring.inverse (jacobian P z).det := by
        rw [add_mul, mul_comm (jacobian P z).det, mul_assoc, hu, mul_one]

/-! #### Lemma 5.1 (c): multiplying the field by a function -/

omit [DecidableEq ι] in
theorem vectorField_smul (P : ι → Derivation R A A) (u : A) (F : ι → A) :
    vectorField P (fun k => u * F k) = u • vectorField P F := by
  ext f
  simp [vectorField_apply, Derivation.smul_apply, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] in
/-- **Note 53, Lemma 5.1 (c)**: `div(uD) = u div(D) + D(u)`. -/
theorem divergence_smul (P : ι → Derivation R A A) (u : A) (F : ι → A) :
    divergence P (fun k => u * F k) = u * divergence P F + vectorField P F u := by
  simp only [divergence, vectorField_apply, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- **Note 53, Lemma 5.1 (c), in any parameters**: `div_z(uD) = u div_z(D) + D(u)`. -/
theorem divergenceIn_smul {z : ι → A} (hz : IsUnit (jacobian P z).det) (u : A) (F : ι → A) :
    divergenceIn P (fun k => u * F k) z = u * divergenceIn P F z + vectorField P F u := by
  have h : (fun i => vectorField P (fun k => u * F k) (z i)) =
      fun i => u * vectorField P F (z i) := by
    funext i
    rw [vectorField_smul, Derivation.smul_apply, smul_eq_mul]
  rw [divergenceIn, h, divergence_smul, vectorField_newPartial hz, divergenceIn]

/-! #### Adding a field -/

omit [DecidableEq ι] in
theorem vectorField_add (P : ι → Derivation R A A) (F G : ι → A) :
    vectorField P (F + G) = vectorField P F + vectorField P G := by
  ext f
  simp [vectorField_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem divergence_add (P : ι → Derivation R A A) (F G : ι → A) :
    divergence P (F + G) = divergence P F + divergence P G := by
  simp [divergence, Finset.sum_add_distrib]

theorem divergenceIn_add (P : ι → Derivation R A A) (F G z : ι → A) :
    divergenceIn P (F + G) z = divergenceIn P F z + divergenceIn P G z := by
  rw [divergenceIn, vectorField_add]
  exact divergence_add _ (fun i => vectorField P F (z i)) (fun i => vectorField P G (z i))

/-! #### The restriction to an invariant curve -/

variable {B : Type*} [CommRing B]

/-- The curve `C` with ring `B` and restriction map `φ` is invariant for `D`, and `D|_C = g δ`: `φ (D f) = g * δ (φ f)` for all `f` (note 53, Section 5, with `δ = ∂_x`). -/
def RestrictsTo (D : Derivation R A A) (φ : A →+* B) (δ : B → B) (g : B) : Prop :=
  ∀ f, φ (D f) = g * δ (φ f)

/-- **Note 53, Proposition 5.2 (a), exact form**: `U|_C · (div_z(D)|_C - div(D)|_C) = g · (U|_C)'` with `U = det (∂_j z_i)`. -/
theorem restrict_divergenceIn_sub (hP : ∀ j k f, P j (P k f) = P k (P j f)) {z : ι → A}
    (hz : IsUnit (jacobian P z).det) {F : ι → A} {φ : A →+* B} {δ : B → B} {g : B}
    (hC : RestrictsTo (vectorField P F) φ δ g) :
    φ (jacobian P z).det * (φ (divergenceIn P F z) - φ (divergence P F)) =
      g * δ (φ (jacobian P z).det) := by
  rw [mul_sub, ← map_mul, ← map_mul, det_mul_divergenceIn hP hz, map_add, map_mul, hC,
    add_sub_cancel_left]

/-- **Note 53, Proposition 5.2 (a)**: a change of parameters changes `div(D)|_C` by an element of the ideal `(g)`. -/
theorem restrict_divergenceIn_sub_mem (hP : ∀ j k f, P j (P k f) = P k (P j f)) {z : ι → A}
    (hz : IsUnit (jacobian P z).det) {F : ι → A} {φ : A →+* B} {δ : B → B} {g : B}
    (hC : RestrictsTo (vectorField P F) φ δ g) :
    φ (divergenceIn P F z) - φ (divergence P F) ∈ Ideal.span {g} := by
  obtain ⟨v, hv⟩ := hz.map φ
  have h := restrict_divergenceIn_sub hP hz hC
  rw [← hv] at h
  have h' : φ (divergenceIn P F z) - φ (divergence P F) = g * (δ ↑v * ↑v⁻¹) := by
    rw [← mul_assoc, ← h, mul_comm (v : B), mul_assoc, Units.mul_inv, mul_one]
  rw [h']
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)

/-- **Note 53, Proposition 5.2 (a), the class**: the class of `div_z(D)|_C` in `O_C / (g)` is the class of `div(D)|_C`. -/
theorem mk_restrict_divergenceIn (hP : ∀ j k f, P j (P k f) = P k (P j f)) {z : ι → A}
    (hz : IsUnit (jacobian P z).det) {F : ι → A} {φ : A →+* B} {δ : B → B} {g : B}
    (hC : RestrictsTo (vectorField P F) φ δ g) :
    Ideal.Quotient.mk (Ideal.span {g}) (φ (divergenceIn P F z)) =
      Ideal.Quotient.mk (Ideal.span {g}) (φ (divergence P F)) :=
  Ideal.Quotient.eq.mpr (restrict_divergenceIn_sub_mem hP hz hC)

/-- **Note 53, Proposition 5.2 (a), two sets of parameters**: the class of `div(D)|_C` in `O_C / (g)` is the same for all parameters `z` and `z'`. -/
theorem mk_restrict_divergenceIn_eq (hP : ∀ j k f, P j (P k f) = P k (P j f)) {z z' : ι → A}
    (hz : IsUnit (jacobian P z).det) (hz' : IsUnit (jacobian P z').det) {F : ι → A}
    {φ : A →+* B} {δ : B → B} {g : B} (hC : RestrictsTo (vectorField P F) φ δ g) :
    Ideal.Quotient.mk (Ideal.span {g}) (φ (divergenceIn P F z)) =
      Ideal.Quotient.mk (Ideal.span {g}) (φ (divergenceIn P F z')) := by
  rw [mk_restrict_divergenceIn hP hz hC, mk_restrict_divergenceIn hP hz' hC]

/-- **Note 53, Proposition 5.2 (a), with `g ∈ I`**: the class of `div(D)|_C` modulo each ideal `I` that contains `g` does not depend on the parameters. With `I = (x ^ (K + 1))` this is note 51, Lemma 2.5. -/
theorem restrict_divergenceIn_sub_mem_of_mem (hP : ∀ j k f, P j (P k f) = P k (P j f))
    {z : ι → A} (hz : IsUnit (jacobian P z).det) {F : ι → A} {φ : A →+* B} {δ : B → B} {g : B}
    (hC : RestrictsTo (vectorField P F) φ δ g) {I : Ideal B} (hg : g ∈ I) :
    φ (divergenceIn P F z) - φ (divergence P F) ∈ I :=
  (Ideal.span_singleton_le_iff_mem I).mpr hg (restrict_divergenceIn_sub_mem hP hz hC)

/-- **Note 53, Proposition 5.2 (d)**: if `g = 0` (the curve lies in `Sing D`), then `div(D)|_C` does not depend on the parameters. -/
theorem restrict_divergenceIn_of_zero (hP : ∀ j k f, P j (P k f) = P k (P j f)) {z : ι → A}
    (hz : IsUnit (jacobian P z).det) {F : ι → A} {φ : A →+* B} {δ : B → B}
    (hC : RestrictsTo (vectorField P F) φ δ 0) :
    φ (divergenceIn P F z) = φ (divergence P F) := by
  have h := restrict_divergenceIn_sub_mem hP hz hC
  rw [Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot, sub_eq_zero] at h
  exact h

/-! #### Proposition 5.2 (b): units and new parameters of `C` -/

/-- **Note 53, Proposition 5.2 (b)**: `uD` restricts to `u|_C g δ`. -/
theorem RestrictsTo.smul {D : Derivation R A A} {φ : A →+* B} {δ : B → B} {g : B}
    (hC : RestrictsTo D φ δ g) (u : A) : RestrictsTo (u • D) φ δ (φ u * g) := by
  intro f
  rw [Derivation.smul_apply, smul_eq_mul, map_mul, hC, mul_assoc]

/-- A new parameter `x'` of `C` with `δ = v δ'` (for `x' = x v`, `v = ∂_x x'`) multiplies `g` by `v`. -/
theorem RestrictsTo.of_mul {D : Derivation R A A} {φ : A →+* B} {δ δ' : B → B} {g v : B}
    (hC : RestrictsTo D φ δ g) (hδ : ∀ b, δ b = v * δ' b) : RestrictsTo D φ δ' (g * v) := by
  intro f
  rw [hC, hδ, mul_assoc]

/-- For a unit `v`, the ideal `(v g)` is `(g)`. So the ideal `(g)` does not depend on the parameter of `C` and does not change if `D` is multiplied by a unit (note 53, Proposition 5.2 (b)). -/
theorem span_unit_mul_eq {v : B} (hv : IsUnit v) (g : B) : Ideal.span {v * g} = Ideal.span {g} :=
  Ideal.span_singleton_mul_left_unit hv g

/-- **Note 53, Proposition 5.2 (b), exact form**: `div_z(uD)|_C - u|_C div_z(D)|_C = g (u|_C)'`. -/
theorem restrict_divergenceIn_smul_sub {z : ι → A} (hz : IsUnit (jacobian P z).det) (u : A)
    {F : ι → A} {φ : A →+* B} {δ : B → B} {g : B} (hC : RestrictsTo (vectorField P F) φ δ g) :
    φ (divergenceIn P (fun k => u * F k) z) - φ u * φ (divergenceIn P F z) = g * δ (φ u) := by
  rw [divergenceIn_smul hz, map_add, map_mul, hC, add_sub_cancel_left]

/-- **Note 53, Proposition 5.2 (b), the class**: the class of `div(uD)|_C` in `O_C / (g)` is `u|_C` times the class of `div(D)|_C`, in all parameters. -/
theorem mk_restrict_divergenceIn_smul {z : ι → A} (hz : IsUnit (jacobian P z).det) (u : A)
    {F : ι → A} {φ : A →+* B} {δ : B → B} {g : B} (hC : RestrictsTo (vectorField P F) φ δ g) :
    Ideal.Quotient.mk (Ideal.span {g}) (φ (divergenceIn P (fun k => u * F k) z)) =
      Ideal.Quotient.mk (Ideal.span {g}) (φ u) *
        Ideal.Quotient.mk (Ideal.span {g}) (φ (divergenceIn P F z)) := by
  rw [← map_mul, Ideal.Quotient.eq, restrict_divergenceIn_smul_sub hz u hC]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)

/-! #### Adding a field -/

/-- If `D|_C = g δ` and `E|_C = h δ`, then `(D + E)|_C = (g + h) δ`. -/
theorem RestrictsTo.add {D E : Derivation R A A} {φ : A →+* B} {δ : B → B} {g h : B}
    (hD : RestrictsTo D φ δ g) (hE : RestrictsTo E φ δ h) : RestrictsTo (D + E) φ δ (g + h) := by
  intro f
  rw [Derivation.add_apply, map_add, hD, hE, add_mul]

/-- **Adding a field `E` with `C ⊆ Sing E`** (`E|_C = 0`): `D + E` has the same `g`, and the class of `div(D + E)|_C` in `O_C / (g)` is the class of `div(D)|_C` plus `div(E)|_C`. By Proposition 5.2 (d) the term `div(E)|_C` does not depend on the parameters. -/
theorem mk_restrict_divergenceIn_add (hP : ∀ j k f, P j (P k f) = P k (P j f)) {z : ι → A}
    (hz : IsUnit (jacobian P z).det) {F G : ι → A} {φ : A →+* B} {δ : B → B} {g : B}
    (hF : RestrictsTo (vectorField P F) φ δ g) (hG : RestrictsTo (vectorField P G) φ δ 0) :
    RestrictsTo (vectorField P (F + G)) φ δ g ∧
      Ideal.Quotient.mk (Ideal.span {g}) (φ (divergenceIn P (F + G) z)) =
        Ideal.Quotient.mk (Ideal.span {g}) (φ (divergence P F)) +
          Ideal.Quotient.mk (Ideal.span {g}) (φ (divergence P G)) := by
  have hFG : RestrictsTo (vectorField P (F + G)) φ δ g := by
    rw [vectorField_add]
    simpa using hF.add hG
  refine ⟨hFG, ?_⟩
  rw [mk_restrict_divergenceIn hP hz hFG, divergence_add, map_add, map_add]

end Abstract

/-! ### Power series: the restriction to an axis -/

section Axis

open MvPowerSeries

variable {k : Type*} [CommRing k] {σ : Type*} [DecidableEq σ]

/-- The restriction `f ↦ f(0, ..., x, ..., 0)` to the `z_i` axis, as a ring map `k[[z]] → k[[x]]`. -/
noncomputable def axisHom (i : σ) : MvPowerSeries σ k →+* PowerSeries k where
  toFun f := PowerSeries.mk fun n => coeff (Finsupp.single i n) f
  map_one' := by
    ext n
    simp [coeff_one, PowerSeries.coeff_one, Finsupp.single_eq_zero]
  map_mul' f g := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
      PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    rfl
  map_zero' := by
    ext n
    simp
  map_add' f g := by
    ext n
    simp

theorem coeff_axisHom (i : σ) (f : MvPowerSeries σ k) (n : ℕ) :
    PowerSeries.coeff n (axisHom i f) = coeff (Finsupp.single i n) f := by
  show PowerSeries.coeff n (PowerSeries.mk fun n => coeff (Finsupp.single i n) f) = _
  exact PowerSeries.coeff_mk _ _

theorem axisHom_X_self (i : σ) : axisHom i (X i : MvPowerSeries σ k) = PowerSeries.X := by
  ext n
  rw [coeff_axisHom, coeff_X, PowerSeries.coeff_X]
  simp [Finsupp.single_eq_single_iff]

theorem axisHom_X_of_ne {i j : σ} (h : j ≠ i) : axisHom i (X j : MvPowerSeries σ k) = 0 := by
  ext n
  rw [coeff_axisHom, coeff_X, map_zero]
  simp [Finsupp.single_eq_single_iff, Ne.symm h]

/-- Along the `z_i` axis, `∂_{z_i}` restricts to `∂_x`. -/
theorem axisHom_pderiv_self (i : σ) (f : MvPowerSeries σ k) :
    axisHom i (pderiv i f) = PowerSeries.derivative (R := k) (axisHom i f) := by
  ext n
  rw [coeff_axisHom, coeff_pderiv, PowerSeries.coeff_derivative, coeff_axisHom, ← Finsupp.single_add,
    Finsupp.single_eq_same]

/-- The partial derivatives of `k[[z]]` commute. -/
theorem pderiv_comm (i j : σ) (f : MvPowerSeries σ k) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  ext n
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  rw [add_assoc, add_assoc, add_comm (Finsupp.single i 1) (Finsupp.single j 1)]
  by_cases h : i = j
  · subst h
    rfl
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), add_zero]
    ring

variable [Fintype σ]

/-- **The axis as an invariant curve**: if `D(z_k)` vanishes on the `z_i` axis for all `k ≠ i`, then the axis is invariant and `D|_C = g ∂_x` with `g = D(z_i)|_C`. -/
theorem restrictsTo_axis {F : σ → MvPowerSeries σ k} {i : σ}
    (hF : ∀ l, l ≠ i → axisHom i (F l) = 0) :
    RestrictsTo (vectorField (pderiv (R := k)) F) (axisHom i) (PowerSeries.derivative (R := k))
      (axisHom i (F i)) := by
  intro f
  rw [vectorField_apply, map_sum, Finset.sum_eq_single i, map_mul, axisHom_pderiv_self]
  · intro l _ hl
    rw [map_mul, hF l hl, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

end Axis

/-! ### Note 51, Lemma 2.5 and Corollary 2.6 in any parameters -/

section ThreeOne

open MvPowerSeries

variable {k : Type*} [Field k]

theorem restrictAxis_eq_axisHom (f : MvPowerSeries (Fin 4) k) : restrictAxis f = axisHom 0 f :=
  rfl

/-- For a `(3,1)` flag, the head curve `C` (the `z₁` axis) is invariant and `D|_C = g ∂_x` with `g = D(z₁)|_C`. -/
theorem restrictsTo_head {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) :
    RestrictsTo (vectorField (pderiv (R := k)) F) (axisHom 0) (PowerSeries.derivative (R := k))
      (restrictAxis (F 0)) :=
  restrictsTo_axis fun _ hl => restrictAxis_threeOne_eq_zero hF hl

theorem divergence_pderiv (F : Fin 4 → MvPowerSeries (Fin 4) k) :
    divergence (pderiv (R := k)) F = jacobianTrace F :=
  rfl

/-- **Note 51, Lemma 2.5**: for a `(3,1)` flag with `ψ₁(x, 0) ∈ (x ^ K)`, so that `D|_C ∈ x ^ (K + 1) k[[x]] ∂_x`, the restriction `div(D)|_C` modulo `x ^ (K + 1)` is the same in all parameters `z` (with invertible Jacobian matrix). -/
theorem X_pow_dvd_restrictAxis_divergenceIn_sub {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) {K : ℕ}
    (hK : PowerSeries.X ^ K ∣ flagPsi a 0) {z : Fin 4 → MvPowerSeries (Fin 4) k}
    (hz : IsUnit (jacobian (pderiv (R := k)) z).det) :
    PowerSeries.X ^ (K + 1) ∣
      restrictAxis (divergenceIn (pderiv (R := k)) F z) - restrictAxis (jacobianTrace F) := by
  rw [← Ideal.mem_span_singleton]
  exact restrict_divergenceIn_sub_mem_of_mem (pderiv_comm (k := k)) hz (restrictsTo_head hF)
    (Ideal.mem_span_singleton.mpr (X_pow_dvd_restrictAxis_threeOne_zero hF hK))

/-- **Note 51, Corollary 2.6 in any parameters**: with `K = min_v ord ψ_v(x, 0)`, the coefficient of `x ^ K` in `div_z(D)|_C` is `(K + 1) c₁ + c₂ + c₃ + c_w`, and `div_z(D)|_C ∈ (x ^ K)`, for all parameters `z`. -/
theorem coeff_restrictAxis_divergenceIn_threeOne_flagOrder
    {F : Fin 4 → MvPowerSeries (Fin 4) k} {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k}
    (hF : IsFlagThreeOne F a) {K : ℕ} (hK : flagOrder a = K) {z : Fin 4 → MvPowerSeries (Fin 4) k}
    (hz : IsUnit (jacobian (pderiv (R := k)) z).det) :
    PowerSeries.coeff K (restrictAxis (divergenceIn (pderiv (R := k)) F z)) = traceLeading a ∧
      PowerSeries.X ^ K ∣ restrictAxis (divergenceIn (pderiv (R := k)) F z) := by
  have hψ : PowerSeries.X ^ K ∣ flagPsi a 0 :=
    PowerSeries.X_pow_dvd_iff.mpr fun n hn => PowerSeries.coeff_of_lt_order _
      (lt_of_lt_of_le (by rw [hK]; exact_mod_cast hn) (flagOrder_le a 0))
  obtain ⟨q, hq⟩ := X_pow_dvd_restrictAxis_divergenceIn_sub hF hψ hz
  have h0 := X_pow_dvd_restrictAxis_jacobianTrace_threeOne_flagOrder hF hK
  have hc := coeff_restrictAxis_jacobianTrace_threeOne_flagOrder hF hK
  have he : restrictAxis (divergenceIn (pderiv (R := k)) F z) =
      restrictAxis (jacobianTrace F) + PowerSeries.X ^ (K + 1) * q := by
    rw [← hq, add_sub_cancel]
  refine ⟨?_, ?_⟩
  · rw [he, map_add, hc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
  · rw [he, pow_succ]
    exact dvd_add h0 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

/-- **Note 51, Corollary 2.6, the test in any parameters**: for a `(3,1)` flag with `ψ₁(x, 0) ∈ (x ^ K)`, if `ord_x div_z(D)|_C = K` in some parameters `z`, then `(K, c)` with `c_v = [x ^ K] ψ_v(x, 0)` is not a tie pattern of Theorem 2.4. -/
theorem not_isTiePatternThreeOne_of_order_divergenceIn_eq {F : Fin 4 → MvPowerSeries (Fin 4) k}
    {a : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) k} (hF : IsFlagThreeOne F a) {K : ℕ}
    (hK : PowerSeries.X ^ K ∣ flagPsi a 0) {z : Fin 4 → MvPowerSeries (Fin 4) k}
    (hz : IsUnit (jacobian (pderiv (R := k)) z).det)
    (ht : (restrictAxis (divergenceIn (pderiv (R := k)) F z)).order = K) :
    ¬ IsTiePatternThreeOne K fun v => PowerSeries.coeff K (flagPsi a v) := by
  refine not_isTiePatternThreeOne_of_coeff_ne_zero hF ?_
  obtain ⟨q, hq⟩ := X_pow_dvd_restrictAxis_divergenceIn_sub hF hK hz
  have h := congrArg (PowerSeries.coeff K) hq
  rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), sub_eq_zero] at h
  rw [← h]
  exact (PowerSeries.order_eq_nat.mp ht).1

end ThreeOne

/-! ### Proposition 5.2 (c): no smaller ideal -/

section Witness

open MvPowerSeries

variable {k : Type*} [Field k]

/-- The change of parameters `z'₂ = (1 + z₁) z₂`, `z'_i = z_i` otherwise (note 53, proof of Proposition 5.2 (c)). The index starts at `0`. -/
noncomputable def witnessChange : Fin 4 → MvPowerSeries (Fin 4) k :=
  ![X 0, (1 + X 0) * X 1, X 2, X 3]

theorem jacobian_witness :
    jacobian (pderiv (R := k)) witnessChange =
      !![1, 0, 0, 0; X 1, 1 + X 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian, witnessChange, Derivation.leibniz]

/-- The Jacobian determinant of `witnessChange` is `U = 1 + z₁`. -/
theorem det_jacobian_witness : (jacobian (pderiv (R := k)) witnessChange).det = 1 + X 0 := by
  rw [jacobian_witness, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]

theorem isUnit_det_jacobian_witness : IsUnit (jacobian (pderiv (R := k)) witnessChange).det := by
  rw [det_jacobian_witness, isUnit_iff_constantCoeff]
  simp

variable {F : Fin 4 → MvPowerSeries (Fin 4) k}

/-- **Note 53, Proposition 5.2 (c), the witness**: if the `z₁` axis `C` is invariant, with `D|_C = g ∂_x`, the change `z'₂ = (1 + z₁) z₂` changes `div(D)|_C` by `g / (1 + x)`. -/
theorem one_add_X_mul_restrict_witness_sub (hF : ∀ l, l ≠ 0 → axisHom 0 (F l) = 0) :
    (1 + PowerSeries.X) * (axisHom 0 (divergenceIn (pderiv (R := k)) F witnessChange) -
      axisHom 0 (divergence (pderiv (R := k)) F)) = axisHom 0 (F 0) := by
  have h := restrict_divergenceIn_sub (pderiv_comm (k := k)) isUnit_det_jacobian_witness
    (restrictsTo_axis hF)
  rw [det_jacobian_witness, map_add, map_one, axisHom_X_self, map_add, PowerSeries.derivative_X,
    Derivation.map_one_eq_zero, zero_add, mul_one] at h
  exact h

/-- **Note 53, Proposition 5.2 (c)**: the change of `witnessChange` generates the ideal `(g)`. -/
theorem span_restrict_witness_sub (hF : ∀ l, l ≠ 0 → axisHom 0 (F l) = 0) :
    Ideal.span {(axisHom 0 (divergenceIn (pderiv (R := k)) F witnessChange) -
      axisHom 0 (divergence (pderiv (R := k)) F))} = Ideal.span {axisHom 0 (F 0)} := by
  rw [← one_add_X_mul_restrict_witness_sub hF, span_unit_mul_eq]
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- **Note 53, Proposition 5.2 (c)**: the change of `witnessChange` has order exactly `ord_x g`. -/
theorem order_restrict_witness_sub (hF : ∀ l, l ≠ 0 → axisHom 0 (F l) = 0) :
    (axisHom 0 (divergenceIn (pderiv (R := k)) F witnessChange) -
      axisHom 0 (divergence (pderiv (R := k)) F)).order = (axisHom 0 (F 0)).order := by
  rw [← one_add_X_mul_restrict_witness_sub hF, PowerSeries.order_mul]
  have h : (1 + PowerSeries.X : PowerSeries k).order = 0 := by
    by_contra h
    rw [← ne_eq, PowerSeries.order_ne_zero_iff_constCoeff_eq_zero] at h
    simp at h
  rw [h, zero_add]

/-- **Note 53, Proposition 5.2 (c), no smaller ideal**: if the `z₁` axis `C` is invariant with `D|_C = g ∂_x`, then `(g)` is the least ideal of `k[[x]]` that contains the change of `div(D)|_C` for each change of parameters. -/
theorem isLeast_span_restrict (hF : ∀ l, l ≠ 0 → axisHom 0 (F l) = 0) :
    IsLeast {I : Ideal (PowerSeries k) | ∀ z : Fin 4 → MvPowerSeries (Fin 4) k,
        IsUnit (jacobian (pderiv (R := k)) z).det →
          axisHom 0 (divergenceIn (pderiv (R := k)) F z) -
            axisHom 0 (divergence (pderiv (R := k)) F) ∈ I}
      (Ideal.span {axisHom 0 (F 0)}) := by
  refine ⟨fun z hz => restrict_divergenceIn_sub_mem (pderiv_comm (k := k)) hz
    (restrictsTo_axis hF), fun I hI => ?_⟩
  rw [Ideal.span_singleton_le_iff_mem, ← one_add_X_mul_restrict_witness_sub hF]
  exact I.mul_mem_left _ (hI _ isUnit_det_jacobian_witness)

/-- In characteristic `p`, `v' = v` has no unit solution in `k[[x]]`: the coefficients give `p a_p = a_{p-1}`, so `a_{p-1} = 0`, and then `(n + 1) a_{n+1} = a_n` gives `a_n = 0` for all `n < p` (note 53, Proposition 5.2 (c)). -/
theorem constantCoeff_eq_zero_of_derivative_eq_self {R : Type*} [CommRing R] (p : ℕ)
    [CharP R p] [hp : Fact p.Prime] {v : PowerSeries R} (hv : PowerSeries.derivative (R := R) v = v) :
    PowerSeries.constantCoeff v = 0 := by
  have h : ∀ n, PowerSeries.coeff n v = PowerSeries.coeff (n + 1) v * (n + 1) := fun n => by
    rw [← PowerSeries.coeff_derivative, hv]
  have h1 : 1 ≤ p := hp.out.one_le
  have hp1 : PowerSeries.coeff (p - 1) v = 0 := by
    rw [h, Nat.sub_add_cancel h1, ← Nat.cast_add_one, Nat.sub_add_cancel h1, CharP.cast_eq_zero,
      mul_zero]
  have hm : ∀ m, m ≤ p - 1 → PowerSeries.coeff (p - 1 - m) v = 0 := by
    intro m
    induction m with
    | zero => intro; simpa using hp1
    | succ m ih =>
      intro hm
      rw [h, show p - 1 - (m + 1) + 1 = p - 1 - m by omega, ih (by omega), zero_mul]
  have h0 := hm (p - 1) le_rfl
  rwa [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0

/-- **Note 53, Proposition 5.2 (c), `g` is not a change**: in characteristic `p`, if the `z₁` axis is invariant with `D|_C = g ∂_x` and `g ≠ 0`, then no change of parameters changes `div(D)|_C` by `g`. So the set of changes is a proper subset of `(g)`. -/
theorem restrict_divergenceIn_sub_ne (p : ℕ) [CharP k p] [Fact p.Prime]
    (hF : ∀ l, l ≠ 0 → axisHom 0 (F l) = 0) (hg : axisHom 0 (F 0) ≠ 0)
    {z : Fin 4 → MvPowerSeries (Fin 4) k} (hz : IsUnit (jacobian (pderiv (R := k)) z).det) :
    axisHom 0 (divergenceIn (pderiv (R := k)) F z) - axisHom 0 (divergence (pderiv (R := k)) F) ≠
      axisHom 0 (F 0) := by
  intro he
  have h := restrict_divergenceIn_sub (pderiv_comm (k := k)) hz (restrictsTo_axis hF)
  rw [he, mul_comm] at h
  have hv := mul_left_cancel₀ hg h
  have hc := constantCoeff_eq_zero_of_derivative_eq_self p hv.symm
  have hu := (hz.map (axisHom 0)).map PowerSeries.constantCoeff
  rw [hc] at hu
  exact not_isUnit_zero hu

end Witness

/-! ### Remark (1): the class depends on the curve -/

section PointQ'

open MvPowerSeries

/-- `7` is prime, so `ZMod 7` is a field. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

attribute [local instance] fact_prime_seven

private theorem axisHom_ofNat (i : Fin 4) (n : ℕ) [n.AtLeastTwo] :
    axisHom i (OfNat.ofNat n : MvPowerSeries (Fin 4) (ZMod 7)) = OfNat.ofNat n :=
  map_ofNat _ n

/-- The field at the point `Q'` of note 53 (`p = 7`) in the flag parameters `z₁, z₂, z₃, w = X 0, X 1, X 2, X 3` (note 53, script `q6.py`): `D(z₁) = -3 z₁² - z₁ z₃ + z₂`, `D(z₂) = -3 z₁ z₃ - 2 z₂ z₃ + z₃² + z₃`, `D(z₃) = 2 z₁ z₃ + 2 z₃²`, `D(w) = -w z₁ + w z₃`. -/
noncomputable def fieldQ' : Fin 4 → MvPowerSeries (Fin 4) (ZMod 7) :=
  ![-3 * X 0 ^ 2 - X 0 * X 2 + X 1, -3 * X 0 * X 2 - 2 * X 1 * X 2 + X 2 ^ 2 + X 2,
    2 * X 0 * X 2 + 2 * X 2 ^ 2, -(X 3 * X 0) + X 3 * X 2]

/-- The coefficients of the `(3,1)` flag of `fieldQ'`. -/
noncomputable def coeffQ' : Fin 4 → Fin 4 → MvPowerSeries (Fin 4) (ZMod 7) :=
  ![![-3 * X 0, 1, -X 0, 0], ![0, -2 * X 2, -3 * X 0 + X 2 + 1, 0],
    ![0, 0, 2 * X 0 + 2 * X 2, 0], ![0, 0, 0, -X 0 + X 2]]

/-- The parameters `z₁, z₂, z₃, w` are a `(3,1)` flag for `fieldQ'` (note 53, script `q4.py`). -/
theorem fieldQ'_isFlagThreeOne : IsFlagThreeOne fieldQ' coeffQ' where
  eq_zero := by simp [fieldQ', coeffQ']; ring
  eq_one := by simp [fieldQ', coeffQ']; ring
  eq_two := by simp [fieldQ', coeffQ']; ring
  eq_three := by simp [fieldQ', coeffQ']; ring
  unit_zero_one := by simp [coeffQ']
  unit_one_two := by simp [coeffQ']

/-- `div(D) = -5 z₁ + 2 z₃` for the field at `Q'`. -/
theorem jacobianTrace_fieldQ' : jacobianTrace fieldQ' = -5 * X 0 + 2 * X 2 := by
  have h2 : ∀ i, pderiv i (2 : MvPowerSeries (Fin 4) (ZMod 7)) = 0 := fun i => by
    simpa using (pderiv (R := ZMod 7) i).map_natCast 2
  have h3 : ∀ i, pderiv i (3 : MvPowerSeries (Fin 4) (ZMod 7)) = 0 := fun i => by
    simpa using (pderiv (R := ZMod 7) i).map_natCast 3
  simp [h2, h3, jacobianTrace, Fin.sum_univ_four, fieldQ', Derivation.leibniz]
  ring

/-- Along the head curve of `Q'`, `g = -3 x ^ 2`. -/
theorem restrictAxis_fieldQ'_zero : restrictAxis (fieldQ' 0) = -3 * PowerSeries.X ^ 2 := by
  simp [restrictAxis_eq_axisHom, fieldQ', axisHom_X_self, axisHom_X_of_ne, axisHom_ofNat 0 3]

/-- **Note 53, Section 5, Remark (1), the head curve**: at `Q'`, in all parameters `z`, `div_z(D)|_C ≡ 2 x` modulo `x ^ 2 = (g)`. So `ord_x div_z(D)|_C = 1 = K` and the class is not `0`. -/
theorem fieldQ'_head {z : Fin 4 → MvPowerSeries (Fin 4) (ZMod 7)}
    (hz : IsUnit (jacobian (pderiv (R := ZMod 7)) z).det) :
    PowerSeries.X ^ 2 ∣ restrictAxis (divergenceIn (pderiv (R := ZMod 7)) fieldQ' z) -
      2 * PowerSeries.X := by
  have h := restrict_divergenceIn_sub_mem (pderiv_comm (k := ZMod 7)) hz
    (restrictsTo_head fieldQ'_isFlagThreeOne)
  rw [restrictAxis_fieldQ'_zero, Ideal.mem_span_singleton] at h
  have h2 : restrictAxis (jacobianTrace fieldQ') = 2 * PowerSeries.X := by
    have h7 : ((7 : ℕ) : PowerSeries (ZMod 7)) = 0 := by
      rw [← map_natCast (algebraMap (ZMod 7) (PowerSeries (ZMod 7))), ZMod.natCast_self, map_zero]
    have hX2 : axisHom 0 (X 2 : MvPowerSeries (Fin 4) (ZMod 7)) = 0 :=
      axisHom_X_of_ne (by decide)
    rw [jacobianTrace_fieldQ', restrictAxis_eq_axisHom, map_add, map_mul, map_mul, map_neg,
      axisHom_ofNat 0 5, axisHom_ofNat 0 2, axisHom_X_self, hX2]
    linear_combination (-PowerSeries.X) * h7
  rw [← h2]
  exact (dvd_mul_left _ _).trans h

/-- **Note 53, Section 5, Remark (1), the `w` axis**: at `Q'` the `w` axis lies in `Sing D`, and in all parameters `z`, `div_z(D)` restricted to the `w` axis is `0`. -/
theorem fieldQ'_wAxis {z : Fin 4 → MvPowerSeries (Fin 4) (ZMod 7)}
    (hz : IsUnit (jacobian (pderiv (R := ZMod 7)) z).det) :
    (∀ l, axisHom 3 (fieldQ' l) = 0) ∧
      axisHom 3 (divergenceIn (pderiv (R := ZMod 7)) fieldQ' z) = 0 := by
  have hS : ∀ l, axisHom 3 (fieldQ' l) = 0 := by
    intro l
    fin_cases l <;> simp [fieldQ', axisHom_X_of_ne]
  refine ⟨hS, ?_⟩
  have hC := restrictsTo_axis (i := 3) (F := fieldQ') fun l _ => hS l
  rw [hS 3] at hC
  rw [restrict_divergenceIn_of_zero (pderiv_comm (k := ZMod 7)) hz hC, divergence_pderiv,
    jacobianTrace_fieldQ']
  simp [axisHom_X_of_ne]

end PointQ'

end Singularity.General.G5DegreeP
