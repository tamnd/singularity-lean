/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Algebraic.Basic

/-!
# A finite integral closure in a radicial extension is a discrete valuation ring

This file proves Step 1 of the proof of Volume 1, Proposition 5.3.8 of the handbook, in a general form. Let `R` be a discrete valuation ring with field of fractions `K`. Let `K'` be a field extension of `K`, and let `n > 0` be such that `y ^ n` is in `K` for each `y` in `K'`. Let `R'` be the integral closure of `R` in `K'`. If `R'` is a finite `R`-module, then `R'` is a discrete valuation ring.

In the handbook, `K'` has characteristic `p` and `n = p`. The characteristic is not necessary for the argument.

The proof follows the handbook. Each `y` in `R'` has `y ^ n` in `R`, because `R` is integrally closed. So a prime ideal `Q` of `R'` contains `y` if and only if `Q ∩ R` contains `y ^ n`. Thus a prime ideal of `R'` is determined by its contraction to `R`. Each maximal ideal and each nonzero prime ideal of `R'` contracts to the maximal ideal of `R`. So `R'` is local, and its only nonzero prime ideal is the maximal ideal. The ring `R'` is integrally closed, and it is Noetherian when it is a finite `R`-module. By `IsDiscreteValuationRing.TFAE`, it is a discrete valuation ring.

## Main results

* `Singularity.Algebra.integralClosure_ideal_eq_of_comap_eq`: two prime ideals of `R'` with the same contraction to `R` are equal.
* `Singularity.Algebra.isLocalRing_integralClosure_of_forall_pow`: the ring `R'` is local.
* `Singularity.Algebra.not_isField_integralClosure_of_forall_pow`: the ring `R'` is not a field.
* `Singularity.Algebra.isIntegrallyClosed_integralClosure_of_forall_pow`: the ring `R'` is integrally closed.
* `Singularity.Algebra.isDiscreteValuationRing_integralClosure_of_forall_pow`: if `R'` is a finite `R`-module, then `R'` is a discrete valuation ring.

## References

* [AM69] M. F. Atiyah, I. G. Macdonald, Introduction to Commutative Algebra.
* [Nag62] M. Nagata, Local rings.
-/

open IsLocalRing

namespace Singularity.Algebra

variable {R K K' : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Field K'] [Algebra K K'] [Algebra R K']
  [IsScalarTower R K K']

include K in
omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The map from `R` to the integral closure of `R` in `K'` is injective. -/
theorem algebraMap_integralClosure_injective :
    Function.Injective (algebraMap R (integralClosure R K')) := by
  have h : Function.Injective (algebraMap R K') := by
    rw [IsScalarTower.algebraMap_eq R K K']
    exact (algebraMap K K').injective.comp (IsFractionRing.injective R K)
  intro a b hab
  exact h (congrArg Subtype.val hab)

/-- Let `y ^ n` be in `K` for each `y` in `K'`. Then for each `y` in the integral closure `R'` of `R` in `K'`, the element `y ^ n` is in the image of `R`. This holds because `R` is integrally closed. -/
theorem integralClosure_exists_algebraMap_eq_pow {n : ℕ}
    (hpow : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ n) (y : integralClosure R K') :
    ∃ r : R, algebraMap R (integralClosure R K') r = y ^ n := by
  obtain ⟨x, hx⟩ := hpow y
  have hy : IsIntegral R (y : K') := y.2
  have hint : IsIntegral R (algebraMap K K' x) := hx ▸ hy.pow n
  rw [isIntegral_algebraMap_iff] at hint
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨r, Subtype.ext ?_⟩
  show algebraMap R K' r = (y : K') ^ n
  rw [IsScalarTower.algebraMap_apply R K K', hr, hx]

/-- Let `n > 0`, and let `y ^ n` be in `K` for each `y` in `K'`. Then two prime ideals of the integral closure `R'` of `R` in `K'` with the same contraction to `R` are equal. -/
theorem integralClosure_ideal_eq_of_comap_eq {n : ℕ} (hn : 0 < n)
    (hpow : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ n) {P Q : Ideal (integralClosure R K')}
    (hP : P.IsPrime) (hQ : Q.IsPrime)
    (h : P.comap (algebraMap R (integralClosure R K')) =
      Q.comap (algebraMap R (integralClosure R K'))) : P = Q := by
  ext y
  obtain ⟨r, hr⟩ := integralClosure_exists_algebraMap_eq_pow hpow y
  rw [← hP.pow_mem_iff_mem n hn, ← hQ.pow_mem_iff_mem n hn, ← hr]
  change r ∈ P.comap (algebraMap R (integralClosure R K')) ↔
    r ∈ Q.comap (algebraMap R (integralClosure R K'))
  rw [h]

/-- Let `n > 0`, and let `y ^ n` be in `K` for each `y` in `K'`. Then each nonzero prime ideal of the integral closure `R'` of `R` in `K'` contracts to the maximal ideal of `R`. -/
theorem integralClosure_comap_eq_maximalIdeal_of_ne_bot {n : ℕ} (hn : 0 < n)
    (hpow : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ n) {P : Ideal (integralClosure R K')}
    (hP : P.IsPrime) (hbot : P ≠ ⊥) :
    P.comap (algebraMap R (integralClosure R K')) = maximalIdeal R := by
  obtain ⟨y, hyP, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨r, hr⟩ := integralClosure_exists_algebraMap_eq_pow hpow y
  have hcomap : (P.comap (algebraMap R (integralClosure R K'))).IsPrime := Ideal.IsPrime.comap _
  have hne : P.comap (algebraMap R (integralClosure R K')) ≠ ⊥ := by
    intro hc
    have hrP : r ∈ P.comap (algebraMap R (integralClosure R K')) := by
      rw [Ideal.mem_comap, hr]
      exact P.pow_mem_of_mem hyP n hn
    rw [hc, Ideal.mem_bot] at hrP
    rw [hrP, map_zero] at hr
    exact pow_ne_zero n hy0 hr.symm
  exact eq_maximalIdeal (hcomap.isMaximal hne)

/-- Each maximal ideal of the integral closure `R'` of `R` in `K'` contracts to the maximal ideal of `R`. This is lying over for the integral extension `R ⊆ R'`. -/
theorem integralClosure_comap_eq_maximalIdeal_of_isMaximal {Q : Ideal (integralClosure R K')}
    (hQ : Q.IsMaximal) : Q.comap (algebraMap R (integralClosure R K')) = maximalIdeal R :=
  eq_maximalIdeal (Ideal.IsMaximal.under R Q)

/-- Volume 1, Proposition 5.3.8 of the handbook, Step 1, the local property. Let `n > 0`, and let `y ^ n` be in `K` for each `y` in `K'`. Then the integral closure `R'` of `R` in `K'` is a local ring. -/
theorem isLocalRing_integralClosure_of_forall_pow {n : ℕ} (hn : 0 < n)
    (hpow : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ n) :
    IsLocalRing (integralClosure R K') := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (integralClosure R K')
  refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun Q hQ => ?_⟩
  refine integralClosure_ideal_eq_of_comap_eq hn hpow hQ.isPrime hM.isPrime ?_
  rw [integralClosure_comap_eq_maximalIdeal_of_isMaximal hQ,
    integralClosure_comap_eq_maximalIdeal_of_isMaximal hM]

/-- Let `n > 0`, and let `y ^ n` be in `K` for each `y` in `K'`. Then the integral closure `R'` of `R` in `K'` is not a field. -/
theorem not_isField_integralClosure_of_forall_pow {n : ℕ} (hn : 0 < n)
    (hpow : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ n) :
    ¬IsField (integralClosure R K') := by
  have := isLocalRing_integralClosure_of_forall_pow (R := R) hn hpow
  rw [isField_iff_maximalIdeal_eq]
  intro h
  have hc := integralClosure_comap_eq_maximalIdeal_of_isMaximal (maximalIdeal.isMaximal (integralClosure R K'))
  rw [h, Ideal.comap_bot_of_injective _ (algebraMap_integralClosure_injective (K := K))] at hc
  exact IsDiscreteValuationRing.not_a_field R hc.symm

omit [IsDiscreteValuationRing R] in
/-- Let `n > 0`, and let `y ^ n` be in `K` for each `y` in `K'`. Then the integral closure `R'` of `R` in `K'` is integrally closed. -/
theorem isIntegrallyClosed_integralClosure_of_forall_pow {n : ℕ} (hn : 0 < n)
    (hpow : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ n) :
    IsIntegrallyClosed (integralClosure R K') := by
  have hK : Algebra.IsAlgebraic K K' := ⟨fun y => by
    obtain ⟨x, hx⟩ := hpow y
    exact IsAlgebraic.of_pow hn (hx ▸ isAlgebraic_algebraMap x)⟩
  have : Algebra.IsAlgebraic R K' := (IsFractionRing.comap_isAlgebraic_iff (K := K)).mpr hK
  have hinj := algebraMap_integralClosure_injective (R := R) (K := K) (K' := K')
  have : IsFractionRing (integralClosure R K') K' :=
    integralClosure.isFractionRing_of_algebraic (A := R) (L := K') fun a ha =>
      hinj (Subtype.ext (by rw [map_zero]; exact ha))
  exact (IsIntegrallyClosed.integralClosure_eq_bot_iff K').mp integralClosure_idem

/-- Volume 1, Proposition 5.3.8 of the handbook, Step 1. Let `R` be a discrete valuation ring with field of fractions `K`. Let `K'` be a field extension of `K`, and let `n > 0` be such that `y ^ n` is in `K` for each `y` in `K'`. If the integral closure `R'` of `R` in `K'` is a finite `R`-module, then `R'` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_integralClosure_of_forall_pow {n : ℕ} (hn : 0 < n)
    (hpow : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ n)
    [Module.Finite R (integralClosure R K')] :
    IsDiscreteValuationRing (integralClosure R K') := by
  have : IsNoetherianRing (integralClosure R K') := IsNoetherianRing.of_finite R _
  have := isLocalRing_integralClosure_of_forall_pow (R := R) hn hpow
  have hmax : maximalIdeal (integralClosure R K') ≠ ⊥ :=
    isField_iff_maximalIdeal_eq.not.mp (not_isField_integralClosure_of_forall_pow (R := R) hn hpow)
  have hunique : ∃! P : Ideal (integralClosure R K'), P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨maximalIdeal _, ⟨hmax, inferInstance⟩, fun P hP => ?_⟩
    refine integralClosure_ideal_eq_of_comap_eq hn hpow hP.2 inferInstance ?_
    rw [integralClosure_comap_eq_maximalIdeal_of_ne_bot hn hpow hP.2 hP.1,
      integralClosure_comap_eq_maximalIdeal_of_isMaximal
        (maximalIdeal.isMaximal (integralClosure R K'))]
  have key : IsIntegrallyClosed (integralClosure R K') ∧
      ∃! P : Ideal (integralClosure R K'), P ≠ ⊥ ∧ P.IsPrime :=
    ⟨isIntegrallyClosed_integralClosure_of_forall_pow (R := R) hn hpow, hunique⟩
  exact ((IsDiscreteValuationRing.TFAE _
    (not_isField_integralClosure_of_forall_pow (R := R) hn hpow)).out 1 4).mpr key

end Singularity.Algebra
