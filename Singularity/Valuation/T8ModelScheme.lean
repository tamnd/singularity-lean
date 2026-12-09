/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8CompactnessIdeal
import Singularity.Valuation.T8Reductions

/-!
# The affine part of the dictionary between models and schemes

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). This step is a part of the bridge from the scheme form of K1 to the model form. The model form speaks of charts `A ⊆ K` and of the local rings `A_P` at the centers of valuations. The scheme form speaks of the scheme `Spec A` and of its stalks. This file compares the two on one chart.

Let `A` be a `k`-subalgebra of a field `K`, and let `V` be a valuation subring of `K` that contains `A`. The center of `V` on `A` is the prime `P = m_V ∩ A` (`Singularity.valuationCenter`). It is a point of `Spec A`. The stalk of `Spec A` at this point is the localization `A_P`, and `A_P` is the local ring `Singularity.centerLocalRing V A` of fractions `a / s` in `K`. So the three rings are isomorphic, and one of them is regular if and only if the others are. Each prime of `A` is the center of a valuation of `K` (theorem of Chevalley). So `Spec A` is a regular scheme if and only if the local ring of `A` at the center of each valuation `V ⊇ A` is regular. Last, `Spec A` is a variety over `k` when `A` is finitely generated over `k`.

## Main definitions

* `centerPoint V A h`: the center `m_V ∩ A` of `V`, as a point of the scheme `Spec A`.
* `structureMorphism A`: the morphism `Spec A ⟶ Spec k`.

## Main results

* `isLocalization_centerLocalSubalgebra`: the local ring of `A` at the center of `V`, as a subalgebra of `K`, is a localization of `A` at the center.
* `stalkCenterEquiv`, `stalkCenterEquivCenterLocalSubalgebra`: the stalk of `Spec A` at the center of `V` is isomorphic to `A_P` and to the local ring `Singularity.centerLocalRing V A` in `K`.
* `isRegularLocalRing_stalk_centerPoint_iff`, `isRegularLocalRing_stalk_centerPoint_iff_centerLocalSubalgebra`: the stalk is regular if and only if the local ring at the center is regular.
* `exists_centerPoint_eq`: each point of `Spec A` is the center of a valuation of `K`.
* `isRegularScheme_spec_iff_isRegularModel`: `Spec A` is regular if and only if the model `{A}` is regular in the sense of `Singularity.T8Statements.IsRegularModel`.
* `isRegularScheme_spec_iff_forall_valuation`: `Spec A` is regular if and only if the local ring of `A` at the center of each valuation that contains `A` is regular.
* `isVariety_structureMorphism`: if `A` is finitely generated over `k`, then `Spec A` is a variety over `k`: it is reduced, and the morphism to `Spec k` is locally of finite type, quasi-compact and separated.

## The choices

The set `Singularity.centerLocalRing V A` is a set of `K`. The ring structure is the subalgebra `Singularity.T8Join.centerLocalSubalgebra V A`. The map from `A` to it is the inclusion, and this file makes it an instance. The stalks of `Spec A` and the localization `A_P` are compared with the isomorphism `AlgebraicGeometry.Spec.stalkIso` of Mathlib. The scheme `Spec A` is the scheme `Spec (CommRingCat.of A)`. The fields `k` and `K` are in the same universe, so that `Spec k` and `Spec A` are schemes of the same universe.

This file does not glue the charts of a model into a scheme. That is the global part of the dictionary.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960.
* The handbook, Volume 9, Section 2.9.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity.T8ModelScheme

open T8Statements T8Join T8CompactnessIdeal

/-! ### Stalks of an affine scheme -/

section Spec

variable (R : CommRingCat.{u})

/-- The stalk of `Spec R` at a prime `P` is isomorphic to the localization `R_P`. -/
noncomputable def stalkEquivLocalization (x : PrimeSpectrum R) :
    (Spec R).presheaf.stalk x ≃+* Localization.AtPrime x.asIdeal :=
  (Spec.stalkIso R x).commRingCatIsoToRingEquiv

/-- The stalk of `Spec R` at a prime `P` is a regular local ring if and only if the localization `R_P` is a regular local ring. -/
theorem isRegularLocalRing_stalk_iff (x : PrimeSpectrum R) :
    IsRegularLocalRing ((Spec R).presheaf.stalk x) ↔
      IsRegularLocalRing (Localization.AtPrime x.asIdeal) :=
  ⟨fun _ => IsRegularLocalRing.of_ringEquiv (stalkEquivLocalization R x),
    fun _ => IsRegularLocalRing.of_ringEquiv (stalkEquivLocalization R x).symm⟩

/-- The scheme `Spec R` is regular if and only if the localization `R_P` is a regular local ring for each prime `P` of `R`. -/
theorem isRegularScheme_spec_iff :
    IsRegularScheme (Spec R) ↔
      ∀ P : PrimeSpectrum R, IsRegularLocalRing (Localization.AtPrime P.asIdeal) :=
  forall_congr' fun x => isRegularLocalRing_stalk_iff R x

end Spec

/-! ### The center of a valuation on a chart -/

section Center

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The center `m_V ∩ A` of the valuation subring `V` on the chart `A ⊆ V`, as a point of the scheme `Spec A`. -/
def centerPoint (V : ValuationSubring K) (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V) :
    PrimeSpectrum (CommRingCat.of A) :=
  ⟨valuationCenter V A h, isPrime_valuationCenter V A h⟩

@[simp]
theorem centerPoint_asIdeal (V : ValuationSubring K) (A : Subalgebra k K)
    (h : ∀ a : A, (a : K) ∈ V) : (centerPoint V A h).asIdeal = valuationCenter V A h :=
  rfl

/-- A chart `A` is contained in its local ring at the center of each valuation. -/
theorem le_centerLocalSubalgebra (V : ValuationSubring K) (A : Subalgebra k K) :
    A ≤ centerLocalSubalgebra V A :=
  Monomialization.subset_centerLocalRing V A

/-- The inclusion of the chart `A` in its local ring at the center of `V`. -/
noncomputable instance (V : ValuationSubring K) (A : Subalgebra k K) :
    Algebra A (centerLocalSubalgebra V A) :=
  (Subalgebra.inclusion (le_centerLocalSubalgebra V A)).toRingHom.toAlgebra

@[simp]
theorem coe_algebraMap_centerLocalSubalgebra (V : ValuationSubring K) (A : Subalgebra k K)
    (a : A) : (algebraMap A (centerLocalSubalgebra V A) a : K) = a :=
  rfl

/-- The local ring of the chart `A ⊆ V` at the center of `V`, as a subalgebra of `K`, is the localization of `A` at the center `m_V ∩ A`. -/
theorem isLocalization_centerLocalSubalgebra (V : ValuationSubring K) (A : Subalgebra k K)
    (h : ∀ a : A, (a : K) ∈ V) :
    IsLocalization.AtPrime (centerLocalSubalgebra V A) (valuationCenter V A h) := by
  refine (isLocalization_iff _ _).mpr ⟨fun s => ?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · obtain ⟨hs0, hsV⟩ := ne_zero_and_inv_mem_of_not_mem_valuationCenter
      (Ideal.mem_primeCompl_iff.mp s.2)
    have hinv : ((s : A) : K)⁻¹ ∈ centerLocalSubalgebra V A :=
      ⟨1, A.one_mem, (s : A), (s : A).2, hs0, hsV, (one_div _).symm⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    change ((s : A) : K) * ((s : A) : K)⁻¹ = 1
    exact mul_inv_cancel₀ hs0
  · obtain ⟨b, hb, s, hs, hs0, hsV, hz⟩ := z.2
    have hsP : (⟨s, hs⟩ : A) ∈ (valuationCenter V A h).primeCompl :=
      not_mem_valuationCenter_of_inv_mem hs0 hsV
    refine ⟨(⟨b, hb⟩, ⟨_, hsP⟩), Subtype.ext ?_⟩
    change (z : K) * s = b
    rw [hz, div_mul_cancel₀ b hs0]
  · have hab' : (a : K) = b := congrArg (fun t : centerLocalSubalgebra V A => (t : K)) hab
    rw [Subtype.ext hab']

/-- The localization `A_P` of the chart `A` at the center `P` of `V` is isomorphic, as an `A`-algebra, to the local ring of `A` at the center of `V` in `K`. -/
noncomputable def localizationEquivCenterLocalSubalgebra (V : ValuationSubring K)
    (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V) :
    Localization.AtPrime (valuationCenter V A h) ≃ₐ[A] centerLocalSubalgebra V A :=
  haveI := isLocalization_centerLocalSubalgebra V A h
  IsLocalization.algEquiv (valuationCenter V A h).primeCompl _ _

/-- The isomorphism `localizationEquivCenterLocalSubalgebra` maps the image of `a ∈ A` in `A_P` to `a`. -/
@[simp]
theorem coe_localizationEquivCenterLocalSubalgebra_algebraMap (V : ValuationSubring K)
    (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V) (a : A) :
    (localizationEquivCenterLocalSubalgebra V A h
      (algebraMap A (Localization.AtPrime (valuationCenter V A h)) a) : K) = a := by
  rw [AlgEquiv.commutes]
  rfl

/-- The stalk of `Spec A` at the center of `V` is isomorphic to the localization `A_P` of `A` at the center `P = m_V ∩ A`. -/
noncomputable def stalkCenterEquiv (V : ValuationSubring K) (A : Subalgebra k K)
    (h : ∀ a : A, (a : K) ∈ V) :
    (Spec (CommRingCat.of A)).presheaf.stalk (centerPoint V A h) ≃+*
      Localization.AtPrime (valuationCenter V A h) :=
  stalkEquivLocalization (CommRingCat.of A) (centerPoint V A h)

/-- The stalk of `Spec A` at the center of `V` is isomorphic to the local ring of `A` at the center of `V`, the ring of the fractions `a / s` in `K` with `a, s ∈ A` and `s` a unit of `V` (`Singularity.centerLocalRing`). -/
noncomputable def stalkCenterEquivCenterLocalSubalgebra (V : ValuationSubring K)
    (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V) :
    (Spec (CommRingCat.of A)).presheaf.stalk (centerPoint V A h) ≃+* centerLocalSubalgebra V A :=
  (stalkCenterEquiv V A h).trans (localizationEquivCenterLocalSubalgebra V A h).toRingEquiv

/-- The stalk of `Spec A` at the center of `V` is a regular local ring if and only if the localization `A_P` at the center is a regular local ring. -/
theorem isRegularLocalRing_stalk_centerPoint_iff (V : ValuationSubring K) (A : Subalgebra k K)
    (h : ∀ a : A, (a : K) ∈ V) :
    IsRegularLocalRing ((Spec (CommRingCat.of A)).presheaf.stalk (centerPoint V A h)) ↔
      IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h)) :=
  isRegularLocalRing_stalk_iff (CommRingCat.of A) (centerPoint V A h)

/-- The stalk of `Spec A` at the center of `V` is a regular local ring if and only if the local ring of `A` at the center of `V`, as a subalgebra of `K`, is a regular local ring. -/
theorem isRegularLocalRing_stalk_centerPoint_iff_centerLocalSubalgebra (V : ValuationSubring K)
    (A : Subalgebra k K) (h : ∀ a : A, (a : K) ∈ V) :
    IsRegularLocalRing ((Spec (CommRingCat.of A)).presheaf.stalk (centerPoint V A h)) ↔
      IsRegularLocalRing (centerLocalSubalgebra V A) :=
  ⟨fun _ => IsRegularLocalRing.of_ringEquiv (stalkCenterEquivCenterLocalSubalgebra V A h),
    fun _ => IsRegularLocalRing.of_ringEquiv (stalkCenterEquivCenterLocalSubalgebra V A h).symm⟩

/-- Each point of `Spec A` is the center of a valuation subring of `K` that contains `A` (theorem of Chevalley). -/
theorem exists_centerPoint_eq (A : Subalgebra k K) (P : PrimeSpectrum (CommRingCat.of A)) :
    ∃ (V : ValuationSubring K) (h : ∀ a : A, (a : K) ∈ V), centerPoint V A h = P := by
  obtain ⟨I, hI⟩ := P
  obtain ⟨V, -, hAV, hmem⟩ := @exists_valuationSubring_of_isPrime K _ A.toSubring I hI
  have hAV' : ∀ a : A, (a : K) ∈ V := fun a => hAV a.2
  refine ⟨V, hAV', PrimeSpectrum.ext ?_⟩
  ext b
  change b ∈ valuationCenter V A hAV' ↔ b ∈ I
  rw [mem_valuationCenter_iff']
  exact (hmem b).symm

/-- The scheme `Spec A` is regular if and only if the model `{A}` with one chart is regular in the sense of `Singularity.T8Statements.IsRegularModel`. -/
theorem isRegularScheme_spec_iff_isRegularModel (A : Subalgebra k K) :
    IsRegularScheme (Spec (CommRingCat.of A)) ↔ IsRegularModel ({A} : Set (Subalgebra k K)) := by
  rw [isRegularScheme_spec_iff]
  constructor
  · intro hA B hB P
    rw [Set.mem_singleton_iff] at hB
    subst hB
    exact hA P
  · intro hA P
    exact hA A rfl P

/-- The scheme `Spec A` is regular if and only if, for each valuation subring `V` of `K` that contains `A`, the localization of `A` at the center of `V` is a regular local ring. -/
theorem isRegularScheme_spec_iff_forall_valuation (A : Subalgebra k K) :
    IsRegularScheme (Spec (CommRingCat.of A)) ↔
      ∀ (V : ValuationSubring K) (h : ∀ a : A, (a : K) ∈ V),
        IsRegularLocalRing (Localization.AtPrime (valuationCenter V A h)) := by
  rw [isRegularScheme_spec_iff]
  constructor
  · intro hA V h
    exact hA (centerPoint V A h)
  · intro hA P
    obtain ⟨V, h, rfl⟩ := exists_centerPoint_eq A P
    exact hA V h

/-- The scheme `Spec A` is regular if and only if, for each valuation subring `V` of `K` that contains `A`, the local ring of `A` at the center of `V`, as a subalgebra of `K`, is a regular local ring. -/
theorem isRegularScheme_spec_iff_forall_centerLocalSubalgebra (A : Subalgebra k K) :
    IsRegularScheme (Spec (CommRingCat.of A)) ↔
      ∀ V : ValuationSubring K, (∀ a : A, (a : K) ∈ V) →
        IsRegularLocalRing (centerLocalSubalgebra V A) := by
  rw [isRegularScheme_spec_iff_forall_valuation]
  refine forall_congr' fun V => forall_congr' fun h => ?_
  rw [← isRegularLocalRing_stalk_centerPoint_iff,
    isRegularLocalRing_stalk_centerPoint_iff_centerLocalSubalgebra]

end Center

/-! ### The structure morphism -/

section Structure

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The structure morphism `Spec A ⟶ Spec k` of a `k`-subalgebra `A` of `K`. -/
noncomputable def structureMorphism (A : Subalgebra k K) :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

instance (A : Subalgebra k K) : QuasiCompact (structureMorphism A) := by
  unfold structureMorphism
  infer_instance

instance (A : Subalgebra k K) : IsSeparated (structureMorphism A) := by
  unfold structureMorphism
  infer_instance

/-- If `A` is finitely generated over `k`, then `Spec A ⟶ Spec k` is locally of finite type. -/
theorem locallyOfFiniteType_structureMorphism {A : Subalgebra k K} (hA : A.FG) :
    LocallyOfFiniteType (structureMorphism A) := by
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hA
  unfold structureMorphism
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr this)

/-- If `A` is finitely generated over `k`, then `Spec A` is a variety over `k`: it is reduced, and `Spec A ⟶ Spec k` is locally of finite type, quasi-compact and separated. -/
theorem isVariety_structureMorphism {A : Subalgebra k K} (hA : A.FG) :
    IsVariety (Spec (CommRingCat.of A)) (structureMorphism A) where
  reduced := inferInstance
  finiteType := locallyOfFiniteType_structureMorphism hA
  quasiCompact := inferInstance
  separated := inferInstance

end Structure

end Singularity.T8ModelScheme
