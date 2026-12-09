/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.CenterBlowup

/-!
# Centres on affine schemes

The affine charts of the models of Definition 4.2.1 of Volume 10 of the handbook, compared with the affine models in `K` of Zariski and Samuel that `Valuation/ModelLimit.lean` (Proposition 4.2.5) and the chart criterion of Proposition 4.2.4(b) use.

Let `R` be a domain, and let `V` be a valuation ring of the function field of `Spec R`. A point `p` of `Spec R` is a centre of `V` (`Singularity.Scheme.IsCenter`) if and only if `R ⊆ V` and `p` is the prime `m_V ∩ R` (`isCenter_spec_iff`). The proof uses that the stalk of `Spec R` at `p` is the localization `R_p`.

Let `K` be a fraction field of `R`. The function field of `Spec R` is then isomorphic to `K` over `R` (`specFunctionFieldEquiv`), and a valuation ring `V` of `K` gives a valuation ring of the function field. For an affine model `A ⊆ K` of `K/k`, the point `p` of `Spec A` is a centre of `V` if and only if `A ⊆ V` and `p` is the prime `Singularity.valuationCenter V A` (`isCenter_spec_iff_valuationCenter`), and then the stalk of `Spec A` at `p` maps onto the local ring `Singularity.centerLocalRing V A` (`range_stalk_eq_centerLocalRing`). This is the point of the Zariski-Samuel model in `Valuation/ModelLimit.lean` that the centre gives.

## Main results

* `Singularity.Monomialization.isCenter_spec_iff`: the centres of `V` on `Spec R`.
* `Singularity.Monomialization.specFunctionFieldEquiv`: the function field of `Spec R` is `K`.
* `Singularity.Monomialization.isCenter_spec_comap_iff`: the centres on `Spec R` of a valuation ring of `K`.
* `Singularity.Monomialization.isCenter_spec_iff_valuationCenter`: the centre on `Spec A` is the prime `m_V ∩ A`.
* `Singularity.Monomialization.range_stalk_eq_centerLocalRing`: the stalk at the centre is the local ring `centerLocalRing V A` in `K`.

## What is not proved

In this folder the comparison with the proper models of Definition 4.2.1 is made on each affine chart, not for the whole model. The file `Singularity/Valuation/ProperModelScheme.lean` glues the spectra of the charts of a Zariski-Samuel model into a proper scheme over `k`, but it lies outside the main line, since the gluing of Target T8 that it uses imports modules of the archive.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing Singularity.Scheme

universe u

namespace Singularity.Monomialization

section Spec

variable (R : CommRingCat.{u}) [IsDomain R]

/-- The map `R → 𝒪_{Spec R, p}` followed by the map to the function field is the map `R → K(Spec R)`. -/
theorem algebraMap_stalk_toStalk (p : Spec R) (r : R) :
    algebraMap ((Spec R).presheaf.stalk p) (Spec R).functionField
        (StructureSheaf.toStalk R p r) = algebraMap R (Spec R).functionField r := by
  have h := StructureSheaf.toStalk_stalkSpecializes (R := R) (x := genericPoint (Spec R))
    (y := p) ((genericPoint_spec (Spec R)).specializes trivial)
  exact congrArg (fun f => f.hom r) h

/-- **Centres on `Spec R`.** Let `R` be a domain, and let `V` be a valuation ring of the function field of `Spec R`. The point `p` is a centre of `V` if and only if `R ⊆ V` and `p` is the prime `m_V ∩ R`. -/
theorem isCenter_spec_iff (V : ValuationSubring (Spec R).functionField) (p : Spec R) :
    IsCenter (X := Spec R) V p ↔ (∀ r : R, algebraMap R (Spec R).functionField r ∈ V) ∧
      ∀ r : R, r ∈ p.asIdeal ↔ V.valuation (algebraMap R (Spec R).functionField r) < 1 := by
  have _ : p.asIdeal.IsPrime := p.isPrime
  let _ : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  have _ : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  have hc : ∀ r : R, algebraMap ((Spec R).presheaf.stalk p) (Spec R).functionField
      (algebraMap R ((Spec R).presheaf.stalk p) r) = algebraMap R (Spec R).functionField r :=
    algebraMap_stalk_toStalk R p
  constructor
  · rintro ⟨h1, h2⟩
    have hR : ∀ r : R, algebraMap R (Spec R).functionField r ∈ V := fun r => hc r ▸ h1 _
    refine ⟨hR, fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
    · rw [← hc]
      exact h2 _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p.asIdeal r).2 hr)
    · by_contra hr'
      obtain ⟨u, hu⟩ := IsLocalization.map_units ((Spec R).presheaf.stalk p)
        (⟨r, hr'⟩ : p.asIdeal.primeCompl)
      have hmul : algebraMap R (Spec R).functionField r *
          algebraMap ((Spec R).presheaf.stalk p) (Spec R).functionField ↑u⁻¹ = 1 := by
        rw [← hc, ← hu, ← map_mul, Units.mul_inv, map_one]
      rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem V _).1 hr with h0 | hinv
      · rw [h0, zero_mul] at hmul
        exact zero_ne_one hmul
      · exact hinv (by rw [inv_eq_of_mul_eq_one_right hmul]; exact h1 _)
  · rintro ⟨hR, hp⟩
    have hv : ∀ s : (Spec R).presheaf.stalk p, ∃ r : R,
        V.valuation (algebraMap _ (Spec R).functionField s) =
          V.valuation (algebraMap R (Spec R).functionField r) ∧
        (s ∈ maximalIdeal _ ↔ r ∈ p.asIdeal) := by
      intro s
      obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl s
      refine ⟨r, ?_, IsLocalization.AtPrime.mk'_mem_maximal_iff _ p.asIdeal r t⟩
      have ht : V.valuation (algebraMap R (Spec R).functionField t) = 1 :=
        le_antisymm ((V.valuation_le_one_iff _).2 (hR t)) (not_lt.1 fun h => t.2 ((hp t).2 h))
      have hs := congrArg (algebraMap ((Spec R).presheaf.stalk p) (Spec R).functionField)
        (IsLocalization.mk'_spec ((Spec R).presheaf.stalk p) r t)
      rw [map_mul, hc, hc] at hs
      rw [← hs, map_mul, ht, mul_one]
    refine ⟨fun s => ?_, fun s hs => ?_⟩
    · obtain ⟨r, hr, -⟩ := hv s
      rw [← V.valuation_le_one_iff, hr, V.valuation_le_one_iff]
      exact hR r
    · obtain ⟨r, hr, hm⟩ := hv s
      rw [hr]
      exact (hp r).1 (hm.1 hs)

variable {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

variable (K) in
/-- The function field of `Spec R` is the fraction field `K` of the domain `R`: the isomorphism over `R`. -/
noncomputable def specFunctionFieldEquiv : (Spec R).functionField ≃ₐ[R] K :=
  IsLocalization.algEquiv (nonZeroDivisors R) (Spec R).functionField K

/-- For a valuation ring `W` of a field and a ring isomorphism `e` onto it, `v(x) < 1` on the valuation ring `e⁻¹(W)` if and only if `v(e x) < 1` on `W`. -/
theorem valuation_comap_lt_one_iff {F L : Type*} [Field F] [Field L] (e : F ≃+* L)
    (W : ValuationSubring L) (x : F) :
    (W.comap (e : F →+* L)).valuation x < 1 ↔ W.valuation (e x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem,
    ValuationSubring.mem_comap, RingHom.coe_coe, map_inv₀, map_eq_zero]

/-- **Centres on `Spec R` of a valuation ring of `K`.** Let `K` be the fraction field of the domain `R`, and let `V` be a valuation ring of `K`, a valuation ring of the function field of `Spec R` by `specFunctionFieldEquiv`. The point `p` is a centre of `V` if and only if `R ⊆ V` and `p` is the prime `m_V ∩ R`. -/
theorem isCenter_spec_comap_iff (V : ValuationSubring K) (p : Spec R) :
    IsCenter (X := Spec R)
        (V.comap ((specFunctionFieldEquiv R K).toRingEquiv : (Spec R).functionField →+* K)) p ↔
      (∀ r : R, algebraMap R K r ∈ V) ∧ ∀ r : R, r ∈ p.asIdeal ↔ V.valuation (algebraMap R K r) < 1 := by
  rw [isCenter_spec_iff]
  simp only [ValuationSubring.mem_comap, valuation_comap_lt_one_iff, RingHom.coe_coe,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]

end Spec

section Subalgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) [IsFractionRing A K]

/-- The map `A → K(Spec A)`, as an instance: instance search does not find it through `CommRingCat.of A`. -/
noncomputable local instance : Algebra (CommRingCat.of A) (Spec (CommRingCat.of A)).functionField :=
  AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (CommRingCat.of A)

/-- **The centre on an affine model.** Let `A ⊆ K` be a `k`-subalgebra with fraction field `K`, such as an affine model of `K/k`, and let `V` be a valuation ring of `K`. The point `p` of `Spec A` is a centre of `V` if and only if `A ⊆ V` and `p` is the prime `m_V ∩ A` of `Singularity.valuationCenter`. -/
theorem isCenter_spec_iff_valuationCenter (V : ValuationSubring K)
    (p : Spec (CommRingCat.of A)) :
    IsCenter (X := Spec (CommRingCat.of A))
        (V.comap ((specFunctionFieldEquiv (CommRingCat.of A) K).toRingEquiv :
          (Spec (CommRingCat.of A)).functionField →+* K)) p ↔
      ∃ h : ∀ a : A, (a : K) ∈ V, p.asIdeal = valuationCenter V A h := by
  rw [isCenter_spec_comap_iff]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨h, Ideal.ext fun a => (hp a).trans mem_valuationCenter_iff.symm⟩
  · rintro ⟨h, hp⟩
    exact ⟨h, fun a => by rw [hp]; exact mem_valuationCenter_iff⟩

/-- **The stalk at the centre.** Let `A ⊆ K` have fraction field `K`, and let `p` be the centre of `V` on `Spec A`. The stalk of `Spec A` at `p`, mapped to `K` through the function field, is the local ring `Singularity.centerLocalRing V A` of the Zariski-Samuel model at the centre. -/
theorem range_stalk_eq_centerLocalRing (V : ValuationSubring K) (h : ∀ a : A, (a : K) ∈ V)
    (p : Spec (CommRingCat.of A)) (hp : p.asIdeal = valuationCenter V A h) :
    Set.range (fun s : (Spec (CommRingCat.of A)).presheaf.stalk p =>
      specFunctionFieldEquiv (CommRingCat.of A) K
        (algebraMap _ (Spec (CommRingCat.of A)).functionField s)) = centerLocalRing V A := by
  have _ : p.asIdeal.IsPrime := p.isPrime
  let _ : Algebra (CommRingCat.of A) ((Spec (CommRingCat.of A)).presheaf.stalk p) :=
    StructureSheaf.stalkAlgebra (CommRingCat.of A) p
  have _ : IsLocalization.AtPrime ((Spec (CommRingCat.of A)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of A) p
  have he : ∀ a : A, specFunctionFieldEquiv (CommRingCat.of A) K
      (algebraMap ((Spec (CommRingCat.of A)).presheaf.stalk p) _
        (algebraMap (CommRingCat.of A) _ a)) = a := fun a => by
    have hc : algebraMap ((Spec (CommRingCat.of A)).presheaf.stalk p) _
        (algebraMap (CommRingCat.of A) ((Spec (CommRingCat.of A)).presheaf.stalk p) a) =
          algebraMap (CommRingCat.of A) (Spec (CommRingCat.of A)).functionField a :=
      algebraMap_stalk_toStalk (CommRingCat.of A) p a
    rw [hc, AlgEquiv.commutes]
    rfl
  have hmk : ∀ (a : A) (t : p.asIdeal.primeCompl),
      specFunctionFieldEquiv (CommRingCat.of A) K (algebraMap _ _
        (IsLocalization.mk' ((Spec (CommRingCat.of A)).presheaf.stalk p) a t)) =
        (a : K) / (t : A) := by
    intro a t
    have ht0 : ((t : A) : K) ≠ 0 := by
      intro h0
      refine t.2 ((SetLike.ext_iff.1 hp _).2 ?_)
      rw [mem_valuationCenter_iff, h0, map_zero]
      exact zero_lt_one
    have hs := congrArg (fun s => specFunctionFieldEquiv (CommRingCat.of A) K (algebraMap
      ((Spec (CommRingCat.of A)).presheaf.stalk p) (Spec (CommRingCat.of A)).functionField s))
      (IsLocalization.mk'_spec ((Spec (CommRingCat.of A)).presheaf.stalk p) a t)
    simp only [map_mul, he] at hs
    exact eq_div_of_mul_eq ht0 hs
  ext z
  rw [mem_centerLocalRing_iff V A h]
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl s
    exact ⟨a, t, fun ht => t.2 ((SetLike.ext_iff.1 hp _).2 ht), hmk a t⟩
  · rintro ⟨a, t, ht, rfl⟩
    exact ⟨IsLocalization.mk' _ a (⟨t, fun h' => ht ((SetLike.ext_iff.1 hp _).1 h')⟩ : p.asIdeal.primeCompl), hmk a _⟩

end Subalgebra

end Singularity.Monomialization
