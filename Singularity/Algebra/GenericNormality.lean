/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Integral

/-!
# Normality on a basic open set

Let `A` be a domain with fraction field `K` whose integral closure in `K` is a finite `A`-module. This file proves that there is a nonzero `g` in `A` with `A_g` integrally closed (`exists_isIntegrallyClosed_away`). Write the generators of the integral closure as fractions and let `g` be the product of their denominators. Then `g` times any element of the integral closure lies in `A`. If `x` in `K` is integral over `A_g`, then `g ^ n x` is integral over `A` for some `n`, so `g ^ (n + 1) x` lies in `A` and `x` lies in `A_g`.

## Main results

* `exists_mul_mem_range_of_finite_integralClosure`: a nonzero common denominator of the integral closure.
* `finite_integralClosure_of_algEquiv`: finiteness of the integral closure is invariant under isomorphisms of algebras.
* `exists_isIntegrallyClosed_away`: there is a nonzero `g` with `A_g` integrally closed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped nonZeroDivisors

namespace Singularity.Algebra

/-- Let `A` be a domain with fraction field `K` whose integral closure in `K` is a finite `A`-module. There is a nonzero `g` in `A` such that `g x` lies in `A` for each `x` in the integral closure. -/
theorem exists_mul_mem_range_of_finite_integralClosure (A K : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Module.Finite A (integralClosure A K)] :
    ∃ g : A, g ≠ 0 ∧
      ∀ x ∈ integralClosure A K, ∃ a : A, algebraMap A K g * x = algebraMap A K a := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A K)
  choose q hq using fun c : integralClosure A K => IsLocalization.surj A⁰ (c : K)
  set num := fun c => (q c).1
  set den := fun c => (q c).2
  have hden : ∀ c : integralClosure A K, (c : K) * algebraMap A K (den c) = algebraMap A K (num c) := hq
  refine ⟨∏ c ∈ s, (den c : A), Finset.prod_ne_zero_iff.mpr fun c _ =>
    nonZeroDivisors.ne_zero (den c).2, fun x hx => ?_⟩
  have key : ∀ y ∈ Submodule.span A (s : Set (integralClosure A K)),
      ∃ a : A, algebraMap A K (∏ c ∈ s, (den c : A)) * (y : K) = algebraMap A K a := by
    classical
    intro y hy
    induction hy using Submodule.span_induction with
    | mem c hc =>
      refine ⟨num c * ∏ c' ∈ s.erase c, (den c' : A), ?_⟩
      rw [← Finset.mul_prod_erase s _ hc, map_mul, map_mul, mul_comm, ← mul_assoc, hden c]
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [Subalgebra.coe_add, mul_add, ha, hb, map_add]⟩
    | smul r y _ hy =>
      obtain ⟨a, ha⟩ := hy
      refine ⟨r * a, ?_⟩
      rw [Subalgebra.coe_smul, Algebra.smul_def, mul_left_comm, ha, map_mul]
  exact key ⟨x, hx⟩ (hs ▸ Submodule.mem_top)

/-- An isomorphism `K ≃ₐ[A] L` of `A`-algebras carries finiteness of the integral closure of `A` in `K` to the integral closure of `A` in `L`. -/
theorem finite_integralClosure_of_algEquiv {A K L : Type*} [CommRing A] [CommRing K] [CommRing L]
    [Algebra A K] [Algebra A L] (e : K ≃ₐ[A] L) [Module.Finite A (integralClosure A K)] :
    Module.Finite A (integralClosure A L) := by
  let φ : integralClosure A K →ₐ[A] integralClosure A L :=
    ((e : K →ₐ[A] L).comp (integralClosure A K).val).codRestrict (integralClosure A L)
      fun x => x.2.map (e : K →ₐ[A] L)
  refine Module.Finite.of_surjective φ.toLinearMap fun y => ?_
  refine ⟨⟨e.symm y, y.2.map (e.symm : L →ₐ[A] K)⟩, ?_⟩
  apply Subtype.ext
  change e (e.symm y) = y
  exact e.apply_symm_apply y

/-- Let `A` be a domain with fraction field `K` whose integral closure in `K` is a finite `A`-module. There is a nonzero `g` in `A` such that every localization of `A` away from `g` is integrally closed. -/
theorem exists_isIntegrallyClosed_away (A K : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Module.Finite A (integralClosure A K)] :
    ∃ g : A, g ≠ 0 ∧ ∀ (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away g S],
      IsIntegrallyClosed S := by
  obtain ⟨g, hg, h⟩ := exists_mul_mem_range_of_finite_integralClosure A K
  refine ⟨g, hg, fun S _ _ _ => ?_⟩
  have hM : Submonoid.powers g ≤ A⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors hg
  let T := Localization.subalgebra.ofField K (Submonoid.powers g) hM
  have hg' : algebraMap A K g ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hg)
  have : IsIntegrallyClosed T := by
    rw [isIntegrallyClosed_iff K]
    intro x hx
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers g) x hx
    obtain ⟨a, ha⟩ := h _ hn
    refine ⟨⟨x, a, g ^ (n + 1), ⟨n + 1, rfl⟩, ?_⟩, rfl⟩
    rw [← ha, Submonoid.smul_def, Algebra.smul_def, map_pow, map_pow]
    field_simp
    ring
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv (Submonoid.powers g) T S).toRingEquiv

end Singularity.Algebra
