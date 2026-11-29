/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.NagataStepOne
import Singularity.Algebra.NagataStepTwo

/-!
# An integral closure that is not finite

This file proves Volume 1, Proposition 5.3.8 of the handbook in an abstract form. Let `p` be a prime, and let `R` be a discrete valuation ring of characteristic `p` with field of fractions `K` and completion `R̂`. Let `K'` be a field extension of `K` such that `y ^ p` is in `K` for each `y` in `K'`. Let `f` be an element of `K'` that is not in `K`, with `f ^ p = c` for some `c` in `R`. Suppose that `c` is also the `p`-th power of an element `g` of `R̂`. Then the integral closure `R'` of `R` in `K'` is not a finite `R`-module.

In the example of Nagata (Example 5.3.7), `R̂ = k[[x]]`, the element `f` is a power series in `k[[x]]` that is not in `K`, and `g = f`. The ring of Nagata itself is not in Lean yet, so this file does not prove that its hypotheses hold for that ring.

The proof follows the handbook. Assume that `R'` is a finite `R`-module. By Step 1 (`Singularity.Algebra.isDiscreteValuationRing_integralClosure_of_forall_pow`), the ring `R'` is a discrete valuation ring. By Step 2 (`Singularity.Algebra.isDomain_tensorProduct_adicCompletion_of_isDiscreteValuationRing`), the ring `R' ⊗_R R̂` is a domain. The element `f` is in `R'`, because `f ^ p = c` is in `R`. By Step 3 (`Singularity.Algebra.tmul_eq_tmul_of_isReduced`), the element `f ⊗ 1 - 1 ⊗ g` is nilpotent, so it is zero, and `f ⊗ 1 = 1 ⊗ g`.

The handbook uses flatness of `R̂` and a basis of `F[T]/(T ^ p - c)` to show that `f ⊗ 1 ≠ 1 ⊗ g`. Here we use a shorter argument with the same input. The completion `R̂` is a faithfully flat `R`-module (`Singularity.Algebra.faithfullyFlat_adicCompletion`). Let `M` be the quotient of `R'` by the image of `R`. The map `R' ⊗_R R̂ → M ⊗_R R̂` sends `f ⊗ 1` to `[f] ⊗ 1` and `1 ⊗ g` to `0`. Since `R̂` is faithfully flat, the map `M → M ⊗_R R̂` is injective. So `[f] = 0`, that is `f` is in the image of `R`. This is a contradiction, because `f` is not in `K`.

## Main results

* `Singularity.Algebra.mem_range_algebraMap_of_tmul_one_eq_one_tmul`: let `B` be a faithfully flat `R`-algebra and let `A` be an `R`-algebra. If `a ⊗ 1 = 1 ⊗ b` in `A ⊗_R B`, then `a` is in the image of `R`.
* `Singularity.Algebra.isIntegral_of_pow_eq_algebraMap`: if `f ^ n` is in the image of `R` for some `n > 0`, then `f` is integral over `R`.
* `Singularity.Algebra.not_finite_integralClosure_of_tmul_pow`: Volume 1, Proposition 5.3.8 of the handbook, in an abstract form. The integral closure `R'` of `R` in `K'` is not a finite `R`-module.
* `Singularity.Algebra.not_finite_integralClosure_adjoin_of_tmul_pow`: Example 5.3.9 of the handbook, in the same abstract form. Let `D = R[f]`. Then the integral closure of `D` in `K'` is not a finite `D`-module.

## What is not proved

* The ring of Nagata (Example 5.3.7) is not in Lean yet. So we do not prove that it satisfies the hypotheses of `Singularity.Algebra.not_finite_integralClosure_of_tmul_pow`.
* In Example 5.3.9 we do not prove that `D` is local of dimension `1` with field of fractions `K'`.

## References

* [AM69] M. F. Atiyah, I. G. Macdonald, Introduction to Commutative Algebra.
* [Nag62] M. Nagata, Local rings.
-/

universe u

open IsLocalRing TensorProduct

namespace Singularity.Algebra

/-- Let `B` be a faithfully flat `R`-algebra and let `A` be an `R`-algebra. If `a ⊗ 1 = 1 ⊗ b` in `A ⊗_R B`, then `a` is in the image of `R`. Let `M` be the quotient of `A` by the image of `R`. The map `A ⊗_R B → M ⊗_R B` sends `a ⊗ 1` to `[a] ⊗ 1` and `1 ⊗ b` to `0`. The map `M → M ⊗_R B` is injective, because `B` is faithfully flat. So `[a] = 0`. -/
theorem mem_range_algebraMap_of_tmul_one_eq_one_tmul {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Module.FaithfullyFlat R B] {a : A} {b : B}
    (h : a ⊗ₜ[R] (1 : B) = (1 : A) ⊗ₜ[R] b) : a ∈ Set.range (algebraMap R A) := by
  let N : Submodule R A := LinearMap.range (Algebra.linearMap R A)
  have h1 : N.mkQ.rTensor B (a ⊗ₜ[R] (1 : B)) = N.mkQ a ⊗ₜ[R] (1 : B) := by
    rw [LinearMap.rTensor_tmul]
  have h2 : N.mkQ.rTensor B ((1 : A) ⊗ₜ[R] b) = 0 := by
    have h0 : Submodule.Quotient.mk (p := N) (1 : A) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).2 ⟨1, map_one (algebraMap R A)⟩
    rw [LinearMap.rTensor_tmul, Submodule.mkQ_apply, h0, TensorProduct.zero_tmul]
  have h3 : N.mkQ a ⊗ₜ[R] (1 : B) = 0 := h1.symm.trans ((congrArg (N.mkQ.rTensor B) h).trans h2)
  have h4 : TensorProduct.mk R B (A ⧸ N) 1 (N.mkQ a) = TensorProduct.mk R B (A ⧸ N) 1 0 := by
    rw [TensorProduct.mk_apply, TensorProduct.mk_apply, TensorProduct.tmul_zero]
    have h5 := congrArg (TensorProduct.comm R (A ⧸ N) B) h3
    rwa [TensorProduct.comm_tmul, map_zero] at h5
  have h6 := Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := B) (A ⧸ N) h4
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h6
  obtain ⟨r, hr⟩ := h6
  exact ⟨r, hr⟩

/-- Let `n > 0`, and let `f ^ n` be the image of `c` in `R`. Then `f` is integral over `R`. -/
theorem isIntegral_of_pow_eq_algebraMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (hn : 0 < n) {f : A} {c : R} (hf : f ^ n = algebraMap R A c) : IsIntegral R f :=
  IsIntegral.of_pow hn (hf ▸ isIntegral_algebraMap)

section DVR

variable {R : Type u} {K : Type*} {K' : Type u} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field K']
  [Algebra K K'] [Algebra R K'] [IsScalarTower R K K']

/-- Volume 1, Proposition 5.3.8 of the handbook, in an abstract form. Let `p` be a prime, and let `R` be a discrete valuation ring of characteristic `p` with field of fractions `K` and completion `R̂`. Let `K'` be a field extension of `K` such that `y ^ p` is in `K` for each `y` in `K'`. Let `f` be an element of `K'` that is not in `K`, with `f ^ p = c` for some `c` in `R`. Suppose that `g ^ p = c` for some `g` in `R̂`. Then the integral closure `R'` of `R` in `K'` is not a finite `R`-module. -/
theorem not_finite_integralClosure_of_tmul_pow (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (hpow : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ p) {f : K'} {c : R}
    (hf : f ^ p = algebraMap R K' c) (hfK : f ∉ Set.range (algebraMap K K'))
    {g : AdicCompletion (maximalIdeal R) R}
    (hg : g ^ p = algebraMap R (AdicCompletion (maximalIdeal R) R) c) :
    ¬ Module.Finite R (integralClosure R K') := by
  intro hfin
  have hn : 0 < p := hp.out.pos
  -- Step 1: `R'` is a discrete valuation ring.
  have : IsDiscreteValuationRing (integralClosure R K') :=
    isDiscreteValuationRing_integralClosure_of_forall_pow (K := K) hn hpow
  -- Step 2: `R' ⊗_R R̂` is a domain.
  have hinj := algebraMap_integralClosure_injective (R := R) (K := K) (K' := K')
  have : IsDomain (integralClosure R K' ⊗[R] AdicCompletion (maximalIdeal R) R) :=
    isDomain_tensorProduct_adicCompletion_of_isDiscreteValuationRing R (integralClosure R K') hinj
  -- Step 3: `f ⊗ 1 = 1 ⊗ g`.
  let a : integralClosure R K' := ⟨f, isIntegral_of_pow_eq_algebraMap hn hf⟩
  have ha : a ^ p = algebraMap R (integralClosure R K') c := Subtype.ext hf
  have key := tmul_eq_tmul_of_isReduced p a g c ha hg
  -- The completion is faithfully flat, so `f` is in the image of `R`.
  have := (faithfullyFlat_adicCompletion.{u, 0} R).1
  obtain ⟨r, hr⟩ := mem_range_algebraMap_of_tmul_one_eq_one_tmul key
  refine hfK ⟨algebraMap R K r, ?_⟩
  rw [← IsScalarTower.algebraMap_apply]
  exact congrArg Subtype.val hr

/-- Example 5.3.9 of the handbook, in the abstract form of `Singularity.Algebra.not_finite_integralClosure_of_tmul_pow`. Let `D = R[f]` be the subring of `K'` generated by `R` and `f`. Then the integral closure of `D` in `K'` is not a finite `D`-module. The ring `D` is a finite `R`-module, because `f` is integral over `R`. An element of `K'` is integral over `D` if and only if it is integral over `R`. So the integral closure of `D` in `K'` is `R'`, and the result follows from Proposition 5.3.8 by `Singularity.Algebra.not_finite_of_not_finite_of_finite`. -/
theorem not_finite_integralClosure_adjoin_of_tmul_pow (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (hpow : ∀ y : K', ∃ x : K, algebraMap K K' x = y ^ p) {f : K'} {c : R}
    (hf : f ^ p = algebraMap R K' c) (hfK : f ∉ Set.range (algebraMap K K'))
    {g : AdicCompletion (maximalIdeal R) R}
    (hg : g ^ p = algebraMap R (AdicCompletion (maximalIdeal R) R) c) :
    ¬ Module.Finite (Algebra.adjoin R {f}) (integralClosure (Algebra.adjoin R {f}) K') := by
  have hn : 0 < p := hp.out.pos
  have : Module.Finite R (Algebra.adjoin R {f}) :=
    Algebra.finite_adjoin_simple_of_isIntegral (isIntegral_of_pow_eq_algebraMap hn hf)
  have : Algebra.IsIntegral R (Algebra.adjoin R {f}) := Algebra.IsIntegral.of_finite R _
  refine not_finite_of_not_finite_of_finite R (Algebra.adjoin R {f}) _ ?_
  intro hfin
  have hiff : ∀ x : K', IsIntegral (Algebra.adjoin R {f}) x ↔ IsIntegral R x := fun x =>
    ⟨fun hx => isIntegral_trans x hx, fun hx => hx.tower_top⟩
  let e : integralClosure (Algebra.adjoin R {f}) K' ≃ₗ[R] integralClosure R K' :=
    { toFun := fun x => ⟨x.1, (hiff x.1).1 x.2⟩
      invFun := fun x => ⟨x.1, (hiff x.1).2 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact not_finite_integralClosure_of_tmul_pow (K := K) p hpow hf hfK hg (Module.Finite.equiv e)

end DVR

end Singularity.Algebra
