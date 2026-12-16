/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Singularity.Flows.Proof.Level.Isometric.BoundedEval
import Singularity.Flows.Proof.Wound.EndSplit

/-!
# The tangent action of an automorphism preserving tangent norms

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), step E2 (i)
of Route E. Let `T` be a tangent setting with expansion `Φ : K → P[[X]]`. The combinations
`∑_a c_a Φ(h_a)` with `c_a ∈ P` and `h_a ∈ K` form the subring `V`, the image of `P ⊗_k K` under
`c ⊗ h ↦ c Φ(h)`. An automorphism `g` of `P` over `k` that preserves tangent norms acts on `V` by
`∑_a c_a Φ(h_a) ↦ ∑_a g(c_a) Φ(h_a)`. This is well defined because a combination with sup norm `0`
is `0`, and the action keeps the sup norm.

## Main definitions

* `Singularity.Hull.TangentSetting.tangentTensor`: the map `P ⊗_k K → P[[X]]`.
* `Singularity.Hull.TangentSetting.PreservesTangentNorm.tangentAction`: the action on its image.

## Main results

* `Singularity.Hull.TangentSetting.PreservesTangentNorm.tangentAction_smul_Φ`: the action sends
  `c Φ(h)` to `g(c) Φ(h)`.
* `Singularity.Hull.TangentSetting.PreservesTangentNorm.unitNorm_tangentAction`: it keeps the
  sup norm.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Singularity.Polydisc
open scoped TensorProduct

universe u

noncomputable section

namespace Singularity

namespace Hull

namespace TangentSetting

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p w η n n' j)

/-- The map `P ⊗_k K → P[[X]]`, `c ⊗ h ↦ c Φ(h)`. -/
def tangentTensor : P ⊗[k] K →ₐ[P] MvPowerSeries (Fin n) P :=
  Algebra.TensorProduct.lift (Algebra.ofId P _) T.Φ fun _ _ => Commute.all _ _

/-- The map `P ⊗_k K → P[[X]]` sends `c ⊗ h` to `c Φ(h)`. -/
@[simp]
theorem tangentTensor_tmul (c : P) (h : K) : T.tangentTensor (c ⊗ₜ h) = c • T.Φ h := by
  rw [tangentTensor, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def]

/-- The images of `P ⊗_k K` are bounded on the closed unit polydisc. -/
theorem isUnitBounded_tangentTensor (x : P ⊗[k] K) : IsUnitBounded w (T.tangentTensor x) := by
  induction x using TensorProduct.induction_on with
  | zero => exact isUnitBounded_of_le (C := 0) fun u => by simp
  | tmul c h =>
    refine isUnitBounded_of_le (C := w c * w (η h)) fun u => ?_
    rw [tangentTensor_tmul, coeff_smul, map_mul]
    exact mul_le_mul_of_nonneg_left (T.valuation_coeff_Φ_le h u) zero_le
  | add x y hx hy =>
    rw [map_add]
    exact IsGaussBounded.add (isNonarchimedean_seminormOfValuation w) (fun _ => one_pos) hx hy

/-- The action `c ⊗ h ↦ g(c) ⊗ h` of an automorphism `g` of `P` on `P ⊗_k K`. -/
def tensorAut (g : P ≃ₐ[k] P) : P ⊗[k] K →ₐ[k] P ⊗[k] K :=
  Algebra.TensorProduct.map (g : P →ₐ[k] P) (AlgHom.id k K)

/-- The action of `g` sends `c ⊗ h` to `g(c) ⊗ h`. -/
@[simp]
theorem tensorAut_tmul (g : P ≃ₐ[k] P) (c : P) (h : K) :
    tensorAut g (c ⊗ₜ[k] h) = g c ⊗ₜ h :=
  rfl

variable {T}

/-- An automorphism preserving tangent norms keeps the sup norm of every image of `P ⊗_k K`. -/
theorem PreservesTangentNorm.unitNorm_tangentTensor {g : P ≃ₐ[k] P} (hg : T.PreservesTangentNorm g)
    (x : P ⊗[k] K) :
    unitNorm w (T.tangentTensor (tensorAut g x)) = unitNorm w (T.tangentTensor x) := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset x
  have hsum : ∀ F : P × K → MvPowerSeries (Fin n) P,
      ∑ i ∈ S, F i = ∑ a : Fin S.card, F (S.equivFin.symm a) := fun F => by
    rw [← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv S.equivFin _ _ fun i => by simp
  simp only [map_sum, tensorAut_tmul, tangentTensor_tmul]
  rw [hsum (fun i => g i.1 • T.Φ i.2), hsum (fun i => i.1 • T.Φ i.2)]
  exact hg S.card (fun a => (S.equivFin.symm a : P × K).1) fun a => (S.equivFin.symm a : P × K).2

/-- An automorphism preserving tangent norms keeps the kernel of `P ⊗_k K → P[[X]]`. -/
theorem PreservesTangentNorm.tangentTensor_tensorAut_eq_zero {g : P ≃ₐ[k] P}
    (hg : T.PreservesTangentNorm g) {x : P ⊗[k] K} (hx : T.tangentTensor x = 0) :
    T.tangentTensor (tensorAut g x) = 0 := by
  refine (T.isUnitBounded_tangentTensor _).eq_zero_of_unitNorm_eq_zero ?_
  rw [hg.unitNorm_tangentTensor, hx]
  exact le_antisymm (unitNorm_le_of_forall le_rfl fun u => by simp) (unitNorm_nonneg _)

variable (T)

/-- The subring `V` of combinations `∑_a c_a Φ(h_a)` with `c_a ∈ P` and `h_a ∈ K`. -/
abbrev tangentSpan : Subring (MvPowerSeries (Fin n) P) :=
  T.tangentTensor.toRingHom.range

/-- Every image of `P ⊗_k K` lies in `V`. -/
theorem tangentTensor_mem_tangentSpan (x : P ⊗[k] K) : T.tangentTensor x ∈ T.tangentSpan :=
  ⟨x, rfl⟩

variable {T}

/-- **The tangent action.** An automorphism `g` preserving tangent norms acts on the combinations
`∑_a c_a Φ(h_a)` by `∑_a g(c_a) Φ(h_a)`. -/
def PreservesTangentNorm.tangentAction {g : P ≃ₐ[k] P} (hg : T.PreservesTangentNorm g) :
    T.tangentSpan →+* T.tangentSpan :=
  (RingHom.quotientKerEquivRange T.tangentTensor.toRingHom).toRingHom.comp
    ((Ideal.quotientMap (RingHom.ker T.tangentTensor.toRingHom)
      (tensorAut g).toRingHom fun _ hx =>
        RingHom.mem_ker.2 (hg.tangentTensor_tensorAut_eq_zero (RingHom.mem_ker.1 hx))).comp
      (RingHom.quotientKerEquivRange T.tangentTensor.toRingHom).symm.toRingHom)

/-- The tangent action on the image of `x ∈ P ⊗_k K` is the image of `g` applied to `x`. -/
theorem PreservesTangentNorm.tangentAction_apply {g : P ≃ₐ[k] P} (hg : T.PreservesTangentNorm g)
    (x : P ⊗[k] K) :
    hg.tangentAction ⟨T.tangentTensor x, T.tangentTensor_mem_tangentSpan x⟩ =
      ⟨T.tangentTensor (tensorAut g x), T.tangentTensor_mem_tangentSpan _⟩ := by
  have hsymm : (RingHom.quotientKerEquivRange T.tangentTensor.toRingHom).symm
      ⟨T.tangentTensor x, T.tangentTensor_mem_tangentSpan x⟩ =
        Ideal.Quotient.mk (RingHom.ker T.tangentTensor.toRingHom) x :=
    (RingHom.quotientKerEquivRange _).symm_apply_eq.2 rfl
  apply Subtype.ext
  change ((RingHom.quotientKerEquivRange T.tangentTensor.toRingHom
      (Ideal.quotientMap (RingHom.ker T.tangentTensor.toRingHom) (tensorAut g).toRingHom
        (fun _ hx => RingHom.mem_ker.2 (hg.tangentTensor_tensorAut_eq_zero (RingHom.mem_ker.1 hx)) :
          RingHom.ker T.tangentTensor.toRingHom ≤ Ideal.comap (tensorAut g).toRingHom
            (RingHom.ker T.tangentTensor.toRingHom))
        ((RingHom.quotientKerEquivRange T.tangentTensor.toRingHom).symm
          ⟨T.tangentTensor x, T.tangentTensor_mem_tangentSpan x⟩)) :
        T.tangentTensor.toRingHom.range) : MvPowerSeries (Fin n) P) = _
  rw [hsymm]
  rfl

/-- The tangent action sends `c Φ(h)` to `g(c) Φ(h)`. -/
theorem PreservesTangentNorm.tangentAction_smul_Φ {g : P ≃ₐ[k] P}
    (hg : T.PreservesTangentNorm g) (c : P) (h : K) :
    (hg.tangentAction ⟨c • T.Φ h, c ⊗ₜ h, T.tangentTensor_tmul c h⟩ : MvPowerSeries (Fin n) P) =
      g c • T.Φ h := by
  have := congrArg Subtype.val (hg.tangentAction_apply (c ⊗ₜ h))
  simp only [tangentTensor_tmul, tensorAut_tmul] at this
  exact this

/-- **The tangent action keeps the sup norm.** -/
theorem PreservesTangentNorm.unitNorm_tangentAction {g : P ≃ₐ[k] P}
    (hg : T.PreservesTangentNorm g) (y : T.tangentSpan) :
    unitNorm w (hg.tangentAction y : MvPowerSeries (Fin n) P) = unitNorm w (y : MvPowerSeries (Fin n) P) := by
  obtain ⟨_, x, rfl⟩ := y
  rw [show (⟨_, x, rfl⟩ : T.tangentSpan) = ⟨T.tangentTensor x, T.tangentTensor_mem_tangentSpan x⟩
    from rfl, hg.tangentAction_apply]
  exact hg.unitNorm_tangentTensor x

end TangentSetting

end Hull

end Singularity
