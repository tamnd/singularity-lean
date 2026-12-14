/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Excellent
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Smooth.IntegralClosure

/-!
# Integral closures in localizations of reduced finite algebras over a Nagata ring

Let `C` be a Nagata ring, let `E` be a reduced `C`-algebra that is a finite `C`-module, and let `F` be the localization of `E` at a submonoid of nonzerodivisors. This file proves that the integral closure of `C` in `F` is a finite `C`-module. This is a step of the proof that a quasi-excellent ring is a Nagata ring (Appendix A.1.19 of the handbook), used for Volume 10, Theorem 6.2.4: in the application, `C` is the completion of a local ring `A`, `E = C ⊗_A B₀` for a finite `A`-algebra `B₀` and `F = C ⊗_A L` for a finite extension `L` of the fraction field of `A`.

The proof has two steps.

First, let `R` be a domain that is a finite `C`-algebra. The kernel `q` of `C → R` is prime, `C ⧸ q` is a domain that is a quotient of `C`, so it is Japanese, and `R` is finite over `C ⧸ q`. So the fraction field of `R` is a finite extension of the fraction field of `C ⧸ q`, and the integral closure of `C ⧸ q` in it is a finite module. An element is integral over `C` if and only if it is integral over `C ⧸ q`, so the integral closure of `C` in the fraction field of `R` is a finite `C`-module.

Second, `E` is Noetherian, so it has finitely many minimal primes `P`. A nonzerodivisor lies in no minimal prime, so each map `E → Frac(E ⧸ P)` extends to `F`. The product of these maps is injective on `F`: if `e / s` maps to `0`, then `e` lies in every minimal prime, so `e` is nilpotent, and `e = 0` since `E` is reduced. It sends the integral closure of `C` in `F` into the product of the integral closures of `C` in the fields `Frac(E ⧸ P)`, which is a finite `C`-module by the first step. Since `C` is Noetherian, the integral closure of `C` in `F` is a finite `C`-module.

## Main results

* `Singularity.Algebra.IsNagataRing.module_finite_integralClosure_fractionRing`: for a Nagata ring `C` and a domain `R` that is a finite `C`-algebra, the integral closure of `C` in the fraction field of `R` is a finite `C`-module.
* `Singularity.Algebra.IsNagataRing.module_finite_integralClosure_of_isLocalization`: for a Nagata ring `C`, a reduced finite `C`-algebra `E` and a localization `F` of `E` at nonzerodivisors, the integral closure of `C` in `F` is a finite `C`-module.

## References

* [Mat89] H. Matsumura, Commutative Ring Theory, Section 32.
* [Stacks] The Stacks project, Section 10.162 (tag 032E).
-/

open scoped nonZeroDivisors

universe u

namespace Singularity

namespace Algebra

section Reduced

attribute [local instance] FractionRing.liftAlgebra

/-- Let `C` be a Nagata ring and `R` a domain that is a finite `C`-algebra. Then the integral closure of `C` in the fraction field of `R` is a finite `C`-module. -/
theorem IsNagataRing.module_finite_integralClosure_fractionRing {C R : Type u} [CommRing C]
    [CommRing R] [IsDomain R] [Algebra C R] [Module.Finite C R] (hC : IsNagataRing C) :
    Module.Finite C (integralClosure C (FractionRing R)) := by
  let q : Ideal C := RingHom.ker (algebraMap C R)
  let D := C ⧸ q
  have : q.IsPrime := RingHom.ker_isPrime _
  let φ : D →+* R := RingHom.kerLift (algebraMap C R)
  have hφ : Function.Injective φ := RingHom.kerLift_injective _
  let : Algebra D R := φ.toAlgebra
  have hCDR : IsScalarTower C D R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap C R c = φ (Ideal.Quotient.mk q c)
    exact (RingHom.kerLift_mk _ c).symm
  have hsurj : Function.Surjective (algebraMap C D) := Ideal.Quotient.mk_surjective
  have hJ : IsJapanese D := hC.2 D hsurj
  let K := FractionRing R
  have hfaith : FaithfulSMul D R := (faithfulSMul_iff_algebraMap_injective D R).mpr hφ
  have : Module.Finite D R := Module.Finite.of_restrictScalars_finite C D R
  have : FaithfulSMul D K := (faithfulSMul_iff_algebraMap_injective D K).mpr <| by
    rw [IsScalarTower.algebraMap_eq D R K]
    exact (IsFractionRing.injective R K).comp hφ
  have hfin : Module.Finite D (integralClosure D K) := hJ K
  have hCDK : IsScalarTower C D K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply C R K, IsScalarTower.algebraMap_apply D R K,
      ← IsScalarTower.algebraMap_apply C D R]
  have : Algebra.IsIntegral C D := Algebra.isIntegral_of_surjective hsurj
  -- The two integral closures agree as subsets of `K`.
  have hmem : ∀ x : K, x ∈ integralClosure C K ↔ x ∈ integralClosure D K := fun x =>
    ⟨fun hx => hx.tower_top, fun hx => isIntegral_trans (R := C) x hx⟩
  have hsub : (integralClosure C K).toSubmodule =
      (integralClosure D K).toSubmodule.restrictScalars C := by
    ext x
    exact hmem x
  have hfg : (integralClosure D K).toSubmodule.FG :=
    Module.Finite.iff_fg.mp (show Module.Finite D (integralClosure D K).toSubmodule from hfin)
  obtain ⟨T, hT⟩ := hfg
  show Module.Finite C (integralClosure C K).toSubmodule
  rw [Module.Finite.iff_fg, hsub, ← hT, Submodule.restrictScalars_span C D hsurj]
  exact Submodule.fg_span T.finite_toSet

/-- Let `C` be a Nagata ring, `E` a reduced `C`-algebra that is a finite `C`-module, and `F` the localization of `E` at a submonoid `S` of nonzerodivisors. Then the integral closure of `C` in `F` is a finite `C`-module. -/
theorem IsNagataRing.module_finite_integralClosure_of_isLocalization {C E F : Type u}
    [CommRing C] [CommRing E] [CommRing F] [Algebra C E] [Algebra E F] [Algebra C F]
    [IsScalarTower C E F] (hC : IsNagataRing C) [Module.Finite C E] [IsReduced E]
    (S : Submonoid E) (hS : S ≤ E⁰) [IsLocalization S F] :
    Module.Finite C (integralClosure C F) := by
  classical
  have := hC.1
  have : IsNoetherianRing E := isNoetherian_of_tower C inferInstance
  let ι := minimalPrimes E
  have : Finite ι := (minimalPrimes.finite_of_isNoetherianRing E).to_subtype
  have hprime : ∀ P : ι, P.1.IsPrime := fun P => Ideal.IsMinimalPrime.isPrime P.2
  let K : ι → Type u := fun P => FractionRing (E ⧸ P.1)
  -- The maps `E → Frac(E ⧸ P)`.
  let g : ∀ P : ι, E →ₐ[C] K P := fun P =>
    (IsScalarTower.toAlgHom C (E ⧸ P.1) (K P)).comp (Ideal.Quotient.mkₐ C P.1)
  have hg : ∀ (P : ι) (e : E), g P e = 0 ↔ e ∈ P.1 := fun P e => by
    change algebraMap (E ⧸ P.1) (K P) (Ideal.Quotient.mk P.1 e) = 0 ↔ _
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hunit : ∀ (P : ι) (y : S), IsUnit (g P y) := fun P y => by
    have := hprime P
    refine Ne.isUnit fun h => ?_
    rw [hg] at h
    exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes P.2) h
      (hS y.2)
  -- They extend to `F`.
  let ψ : ∀ P : ι, F →ₐ[C] K P := fun P => IsLocalization.liftAlgHom (M := S) (hunit P)
  have hψ : ∀ (P : ι) (e : E), ψ P (algebraMap E F e) = g P e := fun P e => by
    simp only [ψ, IsLocalization.liftAlgHom_apply]
    exact IsLocalization.lift_eq _ e
  -- Jointly, they are injective.
  have hinj : ∀ z : F, (∀ P : ι, ψ P z = 0) → z = 0 := by
    intro z hz
    obtain ⟨⟨e, s⟩, hes⟩ := IsLocalization.surj S z
    have he : e ∈ sInf (minimalPrimes E) := by
      refine Submodule.mem_sInf.mpr fun P hP => ?_
      have h := congrArg (ψ ⟨P, hP⟩) hes
      rw [map_mul, hz, zero_mul, hψ, eq_comm, hg] at h
      exact h
    have he0 : e = 0 := by
      change e ∈ sInf (Ideal.minimalPrimes ⊥) at he
      rw [Ideal.sInf_minimalPrimes] at he
      obtain ⟨n, hn⟩ := he
      exact IsNilpotent.eq_zero ⟨n, hn⟩
    rw [he0, map_zero] at hes
    exact (IsLocalization.map_units F s).mul_left_eq_zero.mp hes
  have hfinP : ∀ P : ι, Module.Finite C (integralClosure C (K P)) := fun P => by
    have := hprime P
    have : Module.Finite C (E ⧸ P.1) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ C P.1).toLinearMap
        Ideal.Quotient.mk_surjective
    exact hC.module_finite_integralClosure_fractionRing
  let Φ : integralClosure C F →ₗ[C] ∀ P : ι, integralClosure C (K P) :=
    LinearMap.pi fun P => (((ψ P).comp (integralClosure C F).val).codRestrict
      (integralClosure C (K P)) fun x => x.2.map (ψ P)).toLinearMap
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    apply hinj
    intro P
    exact congrArg Subtype.val (congrFun hx P)
  have : IsNoetherian C (∀ P : ι, integralClosure C (K P)) := inferInstance
  have : IsNoetherian C (integralClosure C F) := isNoetherian_of_injective Φ hΦ
  infer_instance

end Reduced

open TensorProduct

/-- Let `A` be a domain and `L` a finite extension of the fraction field of `A`. Then there is a subalgebra `B₀` of `L` that is a finite `A`-module and such that `L` is the localization of `B₀` at the nonzero elements of `A`. -/
theorem exists_finite_subalgebra_isLocalization (A L : Type u) [CommRing A] [IsDomain A]
    [Field L] [Algebra (FractionRing A) L] [FiniteDimensional (FractionRing A) L] [Algebra A L]
    [IsScalarTower A (FractionRing A) L] :
    ∃ B₀ : Subalgebra A L, Module.Finite A B₀ ∧
      IsLocalization (Algebra.algebraMapSubmonoid B₀ A⁰) L := by
  classical
  let K := FractionRing A
  let b := Module.finBasis K L
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples A K (Finset.univ.image b)
  let v : Fin (Module.finrank K L) → L := fun i => y • b i
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  refine ⟨Algebra.adjoin A (Set.range v), ?_, ?_⟩
  · have hfg := fg_adjoin_of_finite (Set.finite_range v) (by
      rintro _ ⟨i, rfl⟩
      exact hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    show Module.Finite A (Algebra.adjoin A (Set.range v)).toSubmodule
    exact Module.Finite.iff_fg.mpr hfg
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z => ?_, fun {x x'} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, a, ha, rfl⟩
    rw [isUnit_iff_ne_zero]
    change algebraMap A L a ≠ 0
    exact (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero ha)
  · obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset A⁰
      (Finset.univ.image (b.repr z))
    choose a ha using fun i => hd (b.repr z i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hdy : (d : A) * y ∈ A⁰ := mul_mem d.2 (mem_nonZeroDivisors_of_ne_zero hy0)
    refine ⟨⟨⟨∑ i, a i • v i, Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _⟩,
      ⟨_, Algebra.mem_algebraMapSubmonoid_of_mem (⟨_, hdy⟩ : A⁰)⟩⟩, ?_⟩
    change z * algebraMap A L ((d : A) * y) = ∑ i, a i • v i
    conv_lhs => rw [← b.sum_repr z]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply A K L, ha]
    ring
  · have : x = x' := Subtype.ext h
    rw [this]

/-- **Finiteness of normalization descends along a faithfully flat Nagata algebra.** Let `A` be a domain, `C` a faithfully flat `A`-algebra that is a Nagata ring, and `L` a finite extension of the fraction field of `A` such that `C ⊗_A L` is reduced. Then the integral closure of `A` in `L` is a finite `A`-module. In the application `A` is a local ring and `C` its completion, and `C ⊗_A L` is reduced when the formal fibres of `A` are geometrically reduced. -/
theorem IsNagataRing.module_finite_integralClosure_of_faithfullyFlat {A C L : Type u}
    [CommRing A] [IsDomain A] [CommRing C] [Algebra A C] [Module.FaithfullyFlat A C]
    (hC : IsNagataRing C) [Field L] [Algebra (FractionRing A) L]
    [FiniteDimensional (FractionRing A) L] [Algebra A L] [IsScalarTower A (FractionRing A) L]
    [IsReduced (C ⊗[A] L)] : Module.Finite A (integralClosure A L) := by
  have := hC.1
  obtain ⟨B₀, hB₀, hloc⟩ := exists_finite_subalgebra_isLocalization A L
  let M := Algebra.algebraMapSubmonoid B₀ A⁰
  let φ : C ⊗[A] B₀ →ₐ[C] C ⊗[A] L := Algebra.TensorProduct.map (AlgHom.id C C) B₀.val
  let : Algebra (C ⊗[A] B₀) (C ⊗[A] L) := φ.toRingHom.toAlgebra
  have : IsScalarTower C (C ⊗[A] B₀) (C ⊗[A] L) :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  let S := M.map (Algebra.TensorProduct.includeRight (R := A) (A := C))
  -- `C ⊗_A L` is the localization of `C ⊗_A B₀` at the image of `M`.
  have : IsLocalization S (C ⊗[A] L) :=
    IsLocalization.tensorProduct_tensorProduct_right A C M L <| RingHom.ext fun x => by
      change φ (1 ⊗ₜ x) = (1 : C) ⊗ₜ[A] (x : L)
      simp [φ]
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := C) B₀.val.toLinearMap
      Subtype.val_injective
  have : IsReduced (C ⊗[A] B₀) := isReduced_of_injective φ hφ
  have hS : S ≤ (C ⊗[A] B₀)⁰ := fun s hs =>
    mem_nonZeroDivisors_of_injective (f := φ) hφ
      (IsLocalization.map_units (M := S) (C ⊗[A] L) ⟨s, hs⟩).mem_nonZeroDivisors
  have : Module.Finite C (integralClosure C (C ⊗[A] L)) :=
    hC.module_finite_integralClosure_of_isLocalization (E := C ⊗[A] B₀) S hS
  -- `C ⊗_A (integral closure of A in L)` embeds into the integral closure of `C` in `C ⊗_A L`.
  have : IsNoetherian C (C ⊗[A] integralClosure A L) :=
    isNoetherian_of_injective (TensorProduct.toIntegralClosure A C L).toLinearMap
      TensorProduct.toIntegralClosure_injective_of_flat
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat C

end Algebra

end Singularity
