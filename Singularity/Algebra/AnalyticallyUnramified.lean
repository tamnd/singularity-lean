/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.LocalProperties.Reduced
import Singularity.Algebra.AnalyticallyUnramifiedCriterion
import Singularity.Algebra.CompleteNagataCharP
import Singularity.Algebra.Completion
import Singularity.Algebra.CompletionCores
import Singularity.Algebra.NagataPermanence
import Singularity.Algebra.NagataReduced

/-!
# Local Nagata domains are analytically unramified

This file proves a step of Nagata's theorem that a finite type algebra over a Nagata ring is a Nagata ring (Appendix A.1.19 of the handbook), which gives the first clause of Volume 10, Theorem 6.2.4.

Let `R` be a Noetherian local ring with completion `R̂`, and let `S` be a domain that is a finite `R`-algebra and a Nagata ring. Then `S ⊗_R R̂` is reduced. For `S = R` this says that a Noetherian local domain that is a Nagata ring is analytically unramified ([Stacks, Tag 0331]). The proof is by induction on the dimension of `S`. Replace `S` by its normalization `S'`, which is finite over `S` because `S` is Nagata, and `S ⊗_R R̂` embeds in `S' ⊗_R R̂` because `R̂` is flat. If the maximal ideal of `R` maps to zero in `S'`, then `S'` is complete and `S' ⊗_R R̂ = S'`. Otherwise pick `r` in the maximal ideal with image `x ≠ 0` in `S'`. The powers of `x` have zero intersection in the finite `R̂`-module `S' ⊗_R R̂` by Krull's intersection theorem, and for each minimal prime `p` of `x S'` the quotient `S'/p` has smaller dimension, so `(S'/p) ⊗_R R̂` is reduced by induction. The criterion of `Singularity.Algebra.isReduced_of_isIntegrallyClosed` then shows that `S' ⊗_R R̂` is reduced.

A Noetherian local domain `R` whose completion is reduced is N-1 when `R̂` is a Nagata ring ([Stacks, Tag 032Y]). This holds in characteristic `p`, where complete local rings are Nagata rings.

## Main results

* `Singularity.Algebra.isReduced_tensorProduct_adicCompletion_of_isNagataRing`: if `S` is a Nagata domain finite over a Noetherian local ring `R`, then `S ⊗_R R̂` is reduced.
* `Singularity.Algebra.isReduced_adicCompletion_of_isNagataRing`: a Noetherian local domain that is a Nagata ring is analytically unramified.
* `Singularity.Algebra.module_finite_integralClosure_of_isReduced_adicCompletion_of_charP`: a Noetherian local domain of characteristic `p` with reduced completion is N-1.

## References

* [Mat80] H. Matsumura, Commutative Algebra, second edition, Section 34.
* [Stacks] The Stacks project, Lemmas 10.162.10 (tag 032Y) and 10.162.13 (tag 0331).
-/

universe u

namespace Singularity.Algebra

open IsLocalRing TensorProduct

open scoped nonZeroDivisors

/-- A module killed by an ideal `I` is `I`-adically complete. -/
theorem isAdicComplete_of_forall_smul_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) (h : ∀ r ∈ I, ∀ m : M, r • m = 0) : IsAdicComplete I M := by
  have hI : I • (⊤ : Submodule R M) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro r hr m _
    simp [h r hr m]
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ⟨f 1, fun n => ?_⟩⟩ }
  · have := hx 1
    rwa [pow_one, hI, SModEq.zero, Submodule.mem_bot] at this
  · rcases n with _ | n
    · simp [SModEq.top]
    · have := hf (m := 1) (n := n + 1) (by omega)
      rw [pow_one, hI, SModEq.bot] at this
      rw [this]

section Local

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Let `R` be a Noetherian local ring and `S` a finite `R`-algebra killed by the maximal ideal. Then `S → R̂ ⊗_R S` is bijective: `S` is complete, and `R̂ ⊗_R S` is the completion of `S`. -/
theorem bijective_includeRight_adicCompletion (S : Type u) [CommRing S] [Algebra R S]
    [Module.Finite R S] (h : ∀ r ∈ maximalIdeal R, algebraMap R S r = 0) :
    Function.Bijective (Algebra.TensorProduct.includeRight :
      S →ₐ[R] AdicCompletion (maximalIdeal R) R ⊗[R] S) := by
  have : IsAdicComplete (maximalIdeal R) S :=
    isAdicComplete_of_forall_smul_eq_zero _ fun r hr s => by
      rw [Algebra.smul_def, h r hr, zero_mul]
  have hof := AdicCompletion.of_bijective (maximalIdeal R) S
  have he := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian (maximalIdeal R) S
  have hcomp : ∀ s : S, AdicCompletion.ofTensorProduct (maximalIdeal R) S
      (Algebra.TensorProduct.includeRight (R := R) (A := AdicCompletion (maximalIdeal R) R) s) =
      AdicCompletion.of (maximalIdeal R) S s := fun s => by
    simp [AdicCompletion.ofTensorProduct_tmul]
  refine ⟨fun a b hab => hof.1 ?_, fun t => ?_⟩
  · rw [← hcomp, ← hcomp, hab]
  · obtain ⟨s, hs⟩ := hof.2 (AdicCompletion.ofTensorProduct (maximalIdeal R) S t)
    exact ⟨s, he.1 (by rw [hcomp, hs])⟩

/-- An element of `WithBot ℕ∞` between `0` and a natural number is a natural number. -/
theorem exists_nat_eq_of_nonneg_of_le {a : WithBot ℕ∞} {n : ℕ} (h0 : 0 ≤ a) (hn : a ≤ n) :
    ∃ k : ℕ, a = k := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h0
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exact absurd hn (by
        rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
        exact not_le.mpr (ENat.natCast_lt_top n))
    | coe k => exact ⟨k, rfl⟩

/-- **A finite Nagata domain over a Noetherian local ring stays reduced after completion** ([Stacks, Tag 0331], in the semilocal form used in its proof). Let `R` be a Noetherian local ring with completion `R̂`, and let `S` be a domain that is a finite `R`-algebra and a Nagata ring. Then `S ⊗_R R̂` is reduced. -/
theorem isReduced_tensorProduct_adicCompletion_of_isNagataRing (S : Type u) [CommRing S]
    [IsDomain S] [Algebra R S] [Module.Finite R S] (hS : IsNagataRing S) :
    IsReduced (S ⊗[R] AdicCompletion (maximalIdeal R) R) := by
  -- An integral extension does not increase the dimension.
  have hdim : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B],
      ringKrullDim B ≤ ringKrullDim A := fun A B _ _ _ _ =>
    Order.krullDim_le_of_strictMono
      (fun p : PrimeSpectrum B => (⟨p.asIdeal.under A, inferInstance⟩ : PrimeSpectrum A))
      fun p q hpq => (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (Ideal.IsIntegral.under_lt_under
        ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hpq))
  suffices H : ∀ n : ℕ, ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S],
      IsNagataRing S → ringKrullDim S ≤ n → IsReduced (S ⊗[R] AdicCompletion (maximalIdeal R) R) by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim R = n := by
      induction h : ringKrullDim R using WithBot.recBotCoe with
      | bot => exact absurd h ringKrullDim_ne_bot
      | coe a =>
        induction a using ENat.recTopCoe with
        | top => exact absurd h ringKrullDim_ne_top
        | coe k => exact ⟨k, rfl⟩
    exact H n S hS ((hdim R S).trans hn.le)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S _ _ _ _ hS hSn
  have := hS.1
  let K := FractionRing S
  let T := integralClosure S K
  have : Module.Finite S T := (hS.isJapanese_of_finite (R := S) (D := S)) K
  have : Module.Finite R T := Module.Finite.trans S T
  have hT : IsNagataRing T := hS.of_finite
  have : IsIntegrallyClosed T := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have := hT.1
  have hTn : ringKrullDim T ≤ n := (hdim S T).trans hSn
  -- `S ⊗_R R̂` embeds in `T ⊗_R R̂`.
  have hinj : Function.Injective (algebraMap S T) := fun a b hab =>
    IsFractionRing.injective S K (congrArg Subtype.val hab)
  let φ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R S T)
    (AlgHom.id R (AdicCompletion (maximalIdeal R) R))
  have hφ : Function.Injective φ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := AdicCompletion (maximalIdeal R) R)
      (IsScalarTower.toAlgHom R S T).toLinearMap hinj
  suffices IsReduced (T ⊗[R] AdicCompletion (maximalIdeal R) R) from isReduced_of_injective φ hφ
  by_cases hB : ∀ r ∈ maximalIdeal R, algebraMap R T r = 0
  · -- The maximal ideal kills `T`, so `T ⊗_R R̂ = T`.
    let e := AlgEquiv.ofBijective _ (bijective_includeRight_adicCompletion T hB)
    have : IsReduced (AdicCompletion (maximalIdeal R) R ⊗[R] T) :=
      isReduced_of_injective e.symm e.symm.injective
    exact isReduced_of_injective (Algebra.TensorProduct.comm R T _)
      (Algebra.TensorProduct.comm R T _).injective
  push Not at hB
  obtain ⟨r, hr, hx⟩ := hB
  set x := algebraMap R T r
  let C := T ⊗[R] AdicCompletion (maximalIdeal R) R
  refine isReduced_of_isIntegrallyClosed (S := T) (C := C) hx ?_ ?_
  · -- Krull's intersection theorem over `R̂`.
    intro c hc
    let D := AdicCompletion (maximalIdeal R) R ⊗[R] T
    let e := Algebra.TensorProduct.comm R T (AdicCompletion (maximalIdeal R) R)
    have hex : e (algebraMap T C x) =
        algebraMap (AdicCompletion (maximalIdeal R) R) D
          (algebraMap R (AdicCompletion (maximalIdeal R) R) r) := by
      rw [← IsScalarTower.algebraMap_apply R T C, AlgEquiv.commutes,
        IsScalarTower.algebraMap_apply R (AdicCompletion (maximalIdeal R) R) D]
    have hmem : ∀ k : ℕ, e c ∈ (maximalIdeal (AdicCompletion (maximalIdeal R) R)) ^ k •
        (⊤ : Submodule (AdicCompletion (maximalIdeal R) R) D) := fun k => by
      obtain ⟨d, hd⟩ := hc k
      rw [hd, map_mul, map_pow, hex, ← map_pow, ← Algebra.smul_def]
      refine Submodule.smul_mem_smul (Ideal.pow_mem_pow ?_ k) Submodule.mem_top
      exact map_nonunit _ _ hr
    have : e c = 0 := IsHausdorff.haus' (I := maximalIdeal (AdicCompletion (maximalIdeal R) R))
      (e c) fun k => SModEq.zero.mpr (hmem k)
    exact e.injective (by rw [this, map_zero])
  · -- The quotients by the minimal primes of `x T` have smaller dimension.
    intro p hp
    have : p.IsPrime := hp.1.1
    have hxp : x ∈ p := hp.1.2 (Ideal.mem_span_singleton_self x)
    have : Module.Finite R (T ⧸ p) := Module.Finite.trans T (T ⧸ p)
    have hQ : IsNagataRing (T ⧸ p) := hT.of_surjective _ Ideal.Quotient.mk_surjective
    have hQx : ringKrullDim (T ⧸ p) ≤ ringKrullDim (T ⧸ Ideal.span {x}) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor (by
        rwa [Ideal.span_le, Set.singleton_subset_iff])) (Ideal.Quotient.factor_surjective _)
    have hsucc := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero hx)
    obtain ⟨k, hk⟩ := exists_nat_eq_of_nonneg_of_le (n := n)
      (ringKrullDim_nonneg_of_nontrivial) ((hdim T (T ⧸ p)).trans hTn)
    have hkn : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
      push_cast
      rw [← hk]
      have h1 : ringKrullDim (T ⧸ p) + 1 ≤ ringKrullDim (T ⧸ Ideal.span {x}) + 1 := by gcongr
      exact (h1.trans hsucc).trans hTn
    have hkn' : k + 1 ≤ n := by exact_mod_cast hkn
    have := ih k (by omega) (T ⧸ p) hQ hk.le
    let f := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R p)
      (AlgHom.id R (AdicCompletion (maximalIdeal R) R))
    have hf : Function.Surjective f :=
      Algebra.TensorProduct.map_surjective _ _ (Ideal.Quotient.mkₐ_surjective R p)
        fun y => ⟨y, rfl⟩
    have hker : p.map (algebraMap T C) = RingHom.ker f := by
      rw [Algebra.TensorProduct.rTensor_ker _ (Ideal.Quotient.mkₐ_surjective R p)]
      have hk : RingHom.ker (Ideal.Quotient.mkₐ R p) = p := by
        ext; simp [Ideal.Quotient.eq_zero_iff_mem]
      rw [hk]
      rfl
    rw [hker]
    exact isReduced_of_injective (RingHom.quotientKerEquivOfSurjective hf)
      (RingHom.quotientKerEquivOfSurjective hf).injective

/-- **A local Nagata domain is analytically unramified** ([Stacks, Tag 0331]). Let `R` be a Noetherian local domain that is a Nagata ring. Then its completion `R̂` is reduced. -/
theorem isReduced_adicCompletion_of_isNagataRing [IsDomain R] (hR : IsNagataRing R) :
    IsReduced (AdicCompletion (maximalIdeal R) R) := by
  have := isReduced_tensorProduct_adicCompletion_of_isNagataRing (R := R) R hR
  let e := Algebra.TensorProduct.lid R (AdicCompletion (maximalIdeal R) R)
  exact isReduced_of_injective e.symm e.symm.injective

/-- **An analytically unramified local domain of characteristic `p` is N-1** ([Stacks, Tag 032Y], in characteristic `p`). Let `R` be a Noetherian local domain of characteristic `p` whose completion `R̂` is reduced. Then the integral closure of `R` in its field of fractions is a finite `R`-module. The completion is faithfully flat over `R` and a Nagata ring, and `R̂ ⊗_R K` is a localization of `R̂`, hence reduced. -/
theorem module_finite_integralClosure_of_isReduced_adicCompletion_of_charP [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] [IsReduced (AdicCompletion (maximalIdeal R) R)] :
    Module.Finite R (integralClosure R (FractionRing R)) := by
  have : Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R) :=
    (faithfullyFlat_adicCompletion.{u, u} R).1
  have : CharP (AdicCompletion (maximalIdeal R) R) p :=
    charP_of_ringHom_of_prime (algebraMap R (AdicCompletion (maximalIdeal R) R)) p
  have hC : IsNagataRing (AdicCompletion (maximalIdeal R) R) :=
    isNagataRing_of_isAdicComplete_of_charP p
  let : Algebra (FractionRing R) (AdicCompletion (maximalIdeal R) R ⊗[R] FractionRing R) :=
    Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower R (FractionRing R)
      (AdicCompletion (maximalIdeal R) R ⊗[R] FractionRing R) :=
    Algebra.TensorProduct.right_isScalarTower
  have : IsLocalization (Algebra.algebraMapSubmonoid (AdicCompletion (maximalIdeal R) R) R⁰)
      (AdicCompletion (maximalIdeal R) R ⊗[R] FractionRing R) :=
    (Algebra.isLocalization_iff_isPushout R⁰ (FractionRing R)).mpr inferInstance
  have : IsReduced (AdicCompletion (maximalIdeal R) R ⊗[R] FractionRing R) :=
    isReduced_localizationPreserves
      (Algebra.algebraMapSubmonoid (AdicCompletion (maximalIdeal R) R) R⁰) _
      (inferInstanceAs (IsReduced (AdicCompletion (maximalIdeal R) R)))
  exact hC.module_finite_integralClosure_of_faithfullyFlat

end Local

end Singularity.Algebra
