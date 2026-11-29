/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.NagataRingFibre

/-!
# The generic formal fibre of the ring of Nagata is the field of Laurent series

This file proves the last part of Volume 1, Example 5.3.7 of the handbook. Let `k` be a field of characteristic `p`, and let `R` be the ring of Nagata of `Singularity.Algebra.nagataRing`. Let `K` be the field of fractions of `R`, and let `R̂` be the completion of `R`. We show that the generic formal fibre `K ⊗_R R̂` is the field `k((x))` of Laurent series.

The proof follows the handbook. First let `R` be any discrete valuation ring. The ring `K ⊗_R R̂` is the localization of `R̂` at the image of the nonzero elements of `R`. A uniformizer `ϖ` of `R` is a uniformizer of `R̂`, so each nonzero element of `R̂` is a unit times a power of `ϖ`. So each nonzero element of `R̂` becomes a unit in `K ⊗_R R̂`, and `K ⊗_R R̂` is a field of fractions of `R̂`. For the ring of Nagata, the completion `R̂` is `k[[x]]` by `Singularity.Algebra.nagataRingAdicCompletionEquiv`. The field of fractions of `k[[x]]` is `k((x))`. So the ring isomorphism `R̂ ≃ k[[x]]` gives a ring isomorphism `K ⊗_R R̂ ≃ k((x))`.

## Main results

* `Singularity.Algebra.isFractionRing_tensorProduct_adicCompletion`: for a discrete valuation ring `R` with field of fractions `K`, the ring `K ⊗_R R̂` is a field of fractions of `R̂`. The `R̂`-algebra structure is `y ↦ 1 ⊗ y`.
* `Singularity.Algebra.nagataRingGenericFibreEquiv`: the ring isomorphism `κ(0) ⊗_R R̂ ≃ k((x))` for the ring of Nagata `R`.
* `Singularity.Algebra.nagataRingGenericFibreEquiv_one_tmul`: the isomorphism sends `1 ⊗ y` to the image of `y` under `R̂ ≃ k[[x]] → k((x))`. So it is compatible with the maps from `R̂` and from `k[[x]]`.
* `Singularity.Algebra.nagataRingGenericFibreEquiv_algebraMap_tmul_one`: the isomorphism sends `a ⊗ 1` to the power series `a`, for each `a` in `R`.

## References

* [Nag62] M. Nagata, Local rings.
* [Mat] H. Matsumura, Commutative ring theory.
-/

open IsLocalRing PowerSeries TensorProduct

namespace Singularity.Algebra

section DVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Let `R` be a discrete valuation ring with field of fractions `K`. Then the generic formal fibre `K ⊗_R R̂` is a field of fractions of `R̂`, for the `R̂`-algebra structure `y ↦ 1 ⊗ y`. The ring `K ⊗_R R̂` is the localization of `R̂` at the image of the nonzero elements of `R`. A uniformizer `ϖ` of `R` is a uniformizer of `R̂`, and each nonzero element of `R̂` is a unit times a power of `ϖ`. So each nonzero element of `R̂` becomes a unit in `K ⊗_R R̂`. -/
theorem isFractionRing_tensorProduct_adicCompletion (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] :
    @IsFractionRing (AdicCompletion (maximalIdeal R) R) _
      (K ⊗[R] AdicCompletion (maximalIdeal R) R) _ Algebra.TensorProduct.rightAlgebra := by
  let _ : Algebra (AdicCompletion (maximalIdeal R) R) (K ⊗[R] AdicCompletion (maximalIdeal R) R) :=
    Algebra.TensorProduct.rightAlgebra
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (AdicCompletion (maximalIdeal R) R)
      (nonZeroDivisors R)) (K ⊗[R] AdicCompletion (maximalIdeal R) R) :=
    IsLocalization.tensorRight K (nonZeroDivisors R)
  have hle : Algebra.algebraMapSubmonoid (AdicCompletion (maximalIdeal R) R) (nonZeroDivisors R) ≤
      nonZeroDivisors (AdicCompletion (maximalIdeal R) R) := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero hr ?_
    exact algebraMap_adicCompletion_injective_of_isDiscreteValuationRing R
      (h.trans (map_zero _).symm)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖS := irreducible_algebraMap_adicCompletion hϖ
  have hunit : ∀ s ∈ nonZeroDivisors (AdicCompletion (maximalIdeal R) R),
      IsUnit (algebraMap (AdicCompletion (maximalIdeal R) R)
        (K ⊗[R] AdicCompletion (maximalIdeal R) R) s) := by
    intro s hs
    obtain ⟨n, u, rfl⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hs) hϖS
    rw [map_mul, map_pow]
    refine (u.isUnit.map _).mul (IsUnit.pow _ ?_)
    exact IsLocalization.map_units (K ⊗[R] AdicCompletion (maximalIdeal R) R)
      (⟨algebraMap R _ ϖ, ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero, rfl⟩ :
        Algebra.algebraMapSubmonoid (AdicCompletion (maximalIdeal R) R) (nonZeroDivisors R))
  exact IsLocalization.of_le _ _ hle hunit

end DVR

section Nagata

variable (k : Type*) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- Volume 1, Example 5.3.7 of the handbook. The generic formal fibre `κ(0) ⊗_R R̂` of the ring of Nagata `R` is the field `k((x))` of Laurent series. The ring `κ(0) ⊗_R R̂` is a field of fractions of `R̂`, and `k((x))` is a field of fractions of `k[[x]]`. So the ring isomorphism `R̂ ≃ k[[x]]` gives this ring isomorphism. -/
noncomputable def nagataRingGenericFibreEquiv :
    (⊥ : Ideal (nagataRing k p)).ResidueField ⊗[nagataRing k p]
      AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p) ≃+* LaurentSeries k :=
  letI : Algebra (AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p))
      ((⊥ : Ideal (nagataRing k p)).ResidueField ⊗[nagataRing k p]
        AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p)) :=
    Algebra.TensorProduct.rightAlgebra
  haveI := isFractionRing_tensorProduct_adicCompletion (nagataRing k p)
    (⊥ : Ideal (nagataRing k p)).ResidueField
  IsFractionRing.ringEquivOfRingEquiv (L := LaurentSeries k)
    (K := (⊥ : Ideal (nagataRing k p)).ResidueField ⊗[nagataRing k p]
      AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p))
    (nagataRingAdicCompletionEquiv k p)

/-- The isomorphism `κ(0) ⊗_R R̂ ≃ k((x))` sends `1 ⊗ y` to the image in `k((x))` of the power series that corresponds to `y` under `R̂ ≃ k[[x]]`. -/
theorem nagataRingGenericFibreEquiv_one_tmul
    (y : AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p)) :
    nagataRingGenericFibreEquiv k p (1 ⊗ₜ y) =
      HahnSeries.ofPowerSeries ℤ k (nagataRingAdicCompletionEquiv k p y) := by
  let _ : Algebra (AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p))
      ((⊥ : Ideal (nagataRing k p)).ResidueField ⊗[nagataRing k p]
        AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p)) :=
    Algebra.TensorProduct.rightAlgebra
  have := isFractionRing_tensorProduct_adicCompletion (nagataRing k p)
    (⊥ : Ideal (nagataRing k p)).ResidueField
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (L := LaurentSeries k)
    (K := (⊥ : Ideal (nagataRing k p)).ResidueField ⊗[nagataRing k p]
      AdicCompletion (maximalIdeal (nagataRing k p)) (nagataRing k p))
    (nagataRingAdicCompletionEquiv k p) y

/-- The isomorphism `κ(0) ⊗_R R̂ ≃ k((x))` sends `a ⊗ 1` to the power series `a`, seen in `k((x))`, for each element `a` of the ring of Nagata `R`. -/
theorem nagataRingGenericFibreEquiv_algebraMap_tmul_one (a : nagataRing k p) :
    nagataRingGenericFibreEquiv k p
        (algebraMap (nagataRing k p) (⊥ : Ideal (nagataRing k p)).ResidueField a ⊗ₜ 1) =
      HahnSeries.ofPowerSeries ℤ k (a : PowerSeries k) := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
    nagataRingGenericFibreEquiv_one_tmul, nagataRingAdicCompletionEquiv_algebraMap]

end Nagata

end Singularity.Algebra
