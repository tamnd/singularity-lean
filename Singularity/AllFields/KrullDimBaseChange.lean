/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Singularity.AllFields.BaseChange
import Singularity.Algebra.AdjoinRootRegular

/-!
# The dimension of a base change along a field extension

This file proves the second claim of Appendix A.6.4 of Volume 10 of the handbook
([Stacks, Tag 00P3]), so `KrullDimBaseChangeField` holds (`krullDimBaseChangeField_holds`).

Let `E ⊆ K` be fields and `A` a finitely generated `E`-algebra. Then
`dim (K ⊗_E A) = dim A` (`ringKrullDim_tensorProduct_eq`). The proof is the one of Stacks.

* By Noether normalization (`exists_integral_inj_algHom_of_fg`), there is an injective map
  `P = E[X_1, ..., X_s] → A` over which `A` is integral, so `dim A = dim P = s`. An injective
  integral extension keeps the Krull dimension
  (`Singularity.Algebra.ringKrullDim_eq_of_isIntegral`), and `dim E[X_1, ..., X_s] = s`
  (`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`).
* The map `K ⊗_E P → K ⊗_E A` is injective, as `K` is flat over `E`, and integral, as
  `c ⊗ a = (c ⊗ 1) (1 ⊗ a)` with `c ⊗ 1` in the image and `1 ⊗ a` integral over it. Since
  `K ⊗_E P = K[X_1, ..., X_s]`, also `dim (K ⊗_E A) = s`.
-/

open TensorProduct

universe u

namespace Singularity

/-- **Dimension under field extension** (Appendix A.6.4, second claim, [Stacks, Tag 00P3]). Let
`E ⊆ K` be fields and `A` a finitely generated `E`-algebra. Then `dim (K ⊗_E A) = dim A`: by
Noether normalization `A` is finite over `P = E[X_1, ..., X_s]`, so `K ⊗_E A` is integral over
`K ⊗_E P = K[X_1, ..., X_s]`, and both have dimension `s`. -/
theorem ringKrullDim_tensorProduct_eq (E K A : Type u) [Field E] [Field K] [Algebra E K]
    [CommRing A] [Algebra E A] [Algebra.FiniteType E A] :
    ringKrullDim (K ⊗[E] A) = ringKrullDim A := by
  cases subsingleton_or_nontrivial A
  · rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg E A
  let : Algebra (MvPolynomial (Fin s) E) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) E) A := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin s) E) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hA : ringKrullDim A = s := by
    rw [Singularity.Algebra.ringKrullDim_eq_of_isIntegral (R := MvPolynomial (Fin s) E) (B := A),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
  let φ : K ⊗[E] MvPolynomial (Fin s) E →ₐ[E] K ⊗[E] A :=
    Algebra.TensorProduct.map (AlgHom.id E K) g
  have hφinj : Function.Injective φ := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (R := E) (M := K)
      g.toLinearMap hinj
    intro a b hab
    exact h hab
  let : Algebra (K ⊗[E] MvPolynomial (Fin s) E) (K ⊗[E] A) := φ.toRingHom.toAlgebra
  have hφ (x : K ⊗[E] MvPolynomial (Fin s) E) :
      algebraMap (K ⊗[E] MvPolynomial (Fin s) E) (K ⊗[E] A) x = φ x := rfl
  have : FaithfulSMul (K ⊗[E] MvPolynomial (Fin s) E) (K ⊗[E] A) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφinj
  have : Algebra.IsIntegral (K ⊗[E] MvPolynomial (Fin s) E) (K ⊗[E] A) := by
    constructor
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c a =>
      have h1 : IsIntegral (K ⊗[E] MvPolynomial (Fin s) E) (c ⊗ₜ[E] (1 : A)) := by
        have hc : c ⊗ₜ[E] (1 : A) =
            algebraMap (K ⊗[E] MvPolynomial (Fin s) E) (K ⊗[E] A) (c ⊗ₜ[E] 1) := by
          rw [hφ, Algebra.TensorProduct.map_tmul, map_one]
          rfl
        rw [hc]
        exact isIntegral_algebraMap
      have h2 : IsIntegral (K ⊗[E] MvPolynomial (Fin s) E) ((1 : K) ⊗ₜ[E] a) :=
        (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) E) a).map_of_comp_eq
          (Algebra.TensorProduct.includeRight (R := E) (A := K)).toRingHom
          (Algebra.TensorProduct.includeRight (R := E) (A := K)).toRingHom
          (RingHom.ext fun p => by
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Algebra.TensorProduct.includeRight_apply, hφ, φ, Algebra.TensorProduct.map_tmul,
              map_one]
            rfl)
      have hca : c ⊗ₜ[E] a = (c ⊗ₜ[E] (1 : A)) * ((1 : K) ⊗ₜ[E] a) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hca]
      exact h1.mul h2
    | add x y hx hy => exact hx.add hy
  rw [Singularity.Algebra.ringKrullDim_eq_of_isIntegral (R := K ⊗[E] MvPolynomial (Fin s) E)
      (B := K ⊗[E] A), hA,
    ringKrullDim_eq_of_ringEquiv
      (MvPolynomial.algebraTensorAlgEquiv (R := E) (A := K) (σ := Fin s)).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]

/-- Appendix A.6.4, second claim, holds: `dim (A ⊗_E K) = dim A` for a finitely generated
algebra `A` over a field `E ⊆ K`. -/
theorem krullDimBaseChangeField_holds : KrullDimBaseChangeField.{u} :=
  fun E K A _ _ _ _ _ _ => by
    rw [ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm E A K).toRingEquiv]
    exact ringKrullDim_tensorProduct_eq E K A

end Singularity
