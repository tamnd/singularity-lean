/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.RegularLocalization
import Singularity.Algebra.RegularLocus
import Singularity.Control.LogChartPolynomial

/-!
# Log regularity of the local rings of a polynomial ring

Let `R` be a Noetherian local ring that contains a field `𝕜` (the prime field `𝔽_p` or `ℚ`), log regular for `P` with log chart `C = (Q, e)`, and let `𝔮` be a prime of `R[t_i : i ∈ σ]` over the maximal ideal of `R`. Then the localization `R[t]_𝔮` is log regular for every ideal `P'` with `√P' = √(P R[t]_𝔮 · ∏ t_i)` (`LogChart.isLogRegular_atPrime`).

The variables `t_i` with `t_i ∉ 𝔮` are units of `R[t]_𝔮`, so only the variables in `𝔮` count for the boundary. These are listed as `t_{u(1)}, …, t_{u(m)}` (`vanishingVar`), and `LogChart.polyChart` applies to `φ : R[t_1, …, t_m] → R[t]_𝔮`, `t_k ↦ t_{u(k)}`.

* `φ` is flat: renaming the variables along an injective map is flat, since `R[t]` is free over `R[t_u]` (`flat_rename`), and localization is flat.
* `R[t]_𝔮 / (I_Q + (t_u))` is a localization of `R[t] / (I_Q + (t_u)) ≅ (R / I_Q)[t_i : t_i ∉ 𝔮]` (`quotientVanishingEquiv`), a polynomial ring over the regular local ring `R / I_Q` (`LogChart.isRegularLocalRing_quotient_boundaryIdeal`), so it is regular.

This is the ring-level form of the smooth base change of log regularity for cube frames (Definition 11.1.7 of Volume 10 of the handbook): the local ring of `Y × 𝔸^n` at a point over `y` is a local ring of `𝒪_{Y,y}[t]`, and the boundary gains the coordinates `t_u` that vanish at the point.

## Main results

* `flat_rename`: renaming the variables of a polynomial ring along an injective map is flat.
* `LogChart.isLogRegular_atPrime`: `R[t]_𝔮` is log regular.
-/

namespace Singularity

open IsLocalRing MvPolynomial

universe u

/-- **Renaming variables along an injective map is flat.** Write `σ = τ ⊔ τ'` with `τ` the image of `f`. Then `R[σ] ≅ R[τ][τ']` is free over `R[τ]`. -/
theorem flat_rename {R : Type*} [CommRing R] {τ σ : Type*} {f : τ → σ}
    (hf : Function.Injective f) :
    (rename f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom.Flat := by
  classical
  let p : σ → Prop := (· ∈ Set.range f)
  let e : {i // ¬ p i} ⊕ τ ≃ σ := (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl p))
  have he : (rename f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom =
      (renameEquiv R e).toRingEquiv.toRingHom.comp
        ((sumAlgEquiv R {i // ¬ p i} τ).symm.toRingEquiv.toRingHom.comp
          (algebraMap (MvPolynomial τ R) (MvPolynomial {i // ¬ p i} (MvPolynomial τ R)))) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [MvPolynomial.algebraMap_eq, sumAlgEquiv_symm_C_C]
    · simp [MvPolynomial.algebraMap_eq, sumAlgEquiv_symm_C_X, e]
  rw [he]
  exact ((RingHom.flat_algebraMap_iff.mpr inferInstance).comp
    (RingHom.Flat.of_bijective (sumAlgEquiv R _ τ).symm.bijective)).comp
      (RingHom.Flat.of_bijective (renameEquiv R e).bijective)

section Vanishing

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] (𝔮 : Ideal (MvPolynomial σ R))

open Classical in
/-- The variables that lie in `𝔮`. -/
noncomputable def vanishingVars : Finset σ :=
  Finset.univ.filter fun i => X i ∈ 𝔮

/-- An enumeration `u(1), …, u(m)` of the variables that lie in `𝔮`. -/
noncomputable def vanishingVar (k : Fin (vanishingVars 𝔮).card) : σ :=
  ((vanishingVars 𝔮).equivFin.symm k : σ)

theorem vanishingVar_injective : Function.Injective (vanishingVar 𝔮) :=
  fun _ _ h => (vanishingVars 𝔮).equivFin.symm.injective (Subtype.ext h)

theorem range_vanishingVar : Set.range (vanishingVar 𝔮) = {i | X i ∈ 𝔮} := by
  classical
  ext i
  constructor
  · rintro ⟨k, rfl⟩
    exact (Finset.mem_filter.1 ((vanishingVars 𝔮).equivFin.symm k).2).2
  · intro h
    refine ⟨(vanishingVars 𝔮).equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩⟩, ?_⟩
    simp [vanishingVar]

theorem X_vanishingVar_mem (k : Fin (vanishingVars 𝔮).card) : X (vanishingVar 𝔮 k) ∈ 𝔮 := by
  have : vanishingVar 𝔮 k ∈ Set.range (vanishingVar 𝔮) := ⟨k, rfl⟩
  rwa [range_vanishingVar] at this

/-- The product of the variables in `𝔮`, in the order of `vanishingVar`. -/
theorem prod_vanishingVar {M : Type*} [CommMonoid M] (g : σ → M) :
    ∏ k, g (vanishingVar 𝔮 k) = ∏ i ∈ vanishingVars 𝔮, g i := by
  rw [← Finset.prod_coe_sort (vanishingVars 𝔮)]
  exact Equiv.prod_comp (vanishingVars 𝔮).equivFin.symm (fun x => g x)

variable (I : Ideal R)

/-- The ideal `I + (t_i : t_i ∈ 𝔮)` of `R[t]`. -/
def vanishingIdeal : Ideal (MvPolynomial σ R) :=
  I.map (C : R →+* MvPolynomial σ R) ⊔ Ideal.span (X '' {i | X i ∈ 𝔮})

/-- The map `R[t] → (R / I)[t_i : t_i ∉ 𝔮]` that reduces the coefficients modulo `I` and sends the variables in `𝔮` to `0`. -/
noncomputable def quotientVanishingMap :
    MvPolynomial σ R →+* MvPolynomial {i // X i ∉ 𝔮} (R ⧸ I) :=
  open Classical in
  eval₂Hom ((C : R ⧸ I →+* _).comp (Ideal.Quotient.mk I))
    fun i => if h : X i ∈ 𝔮 then 0 else X ⟨i, h⟩

theorem quotientVanishingMap_surjective : Function.Surjective (quotientVanishingMap 𝔮 I) := by
  classical
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨C r, by simp [quotientVanishingMap]⟩
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩
  | mul_X p j hp =>
    obtain ⟨p', rfl⟩ := hp
    exact ⟨p' * X j.1, by simp [quotientVanishingMap, j.2]⟩

theorem ker_quotientVanishingMap :
    RingHom.ker (quotientVanishingMap 𝔮 I) = vanishingIdeal 𝔮 I := by
  classical
  set K := vanishingIdeal 𝔮 I
  have hI : ∀ a ∈ I, (Ideal.Quotient.mk K).comp (C : R →+* MvPolynomial σ R) a = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
  let g : MvPolynomial {i // X i ∉ 𝔮} (R ⧸ I) →+* MvPolynomial σ R ⧸ K :=
    eval₂Hom (Ideal.Quotient.lift I _ hI) fun j => Ideal.Quotient.mk K (X j.1)
  have hg : g.comp (quotientVanishingMap 𝔮 I) = Ideal.Quotient.mk K := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [g, quotientVanishingMap]) (fun i => ?_)
    by_cases h : X i ∈ 𝔮
    · simp only [RingHom.comp_apply, quotientVanishingMap, coe_eval₂Hom, eval₂_X, h, dite_true,
        map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_sup_right (Ideal.subset_span ⟨i, h, rfl⟩))).symm
    · simp [g, quotientVanishingMap, h]
  refine le_antisymm (fun p hp => ?_) (sup_le ?_ (Ideal.span_le.2 ?_))
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← hg, RingHom.comp_apply, RingHom.mem_ker.1 hp, map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simp [quotientVanishingMap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
  · rintro _ ⟨i, hi, rfl⟩
    simp [quotientVanishingMap, show X i ∈ 𝔮 from hi]

/-- `R[t] / (I + (t_i : t_i ∈ 𝔮)) ≅ (R / I)[t_i : t_i ∉ 𝔮]`. -/
noncomputable def quotientVanishingEquiv :
    MvPolynomial σ R ⧸ vanishingIdeal 𝔮 I ≃+* MvPolynomial {i // X i ∉ 𝔮} (R ⧸ I) :=
  (Ideal.quotEquivOfEq (ker_quotientVanishingMap 𝔮 I).symm).trans
    (RingHom.quotientKerEquivOfSurjective (quotientVanishingMap_surjective 𝔮 I))

end Vanishing

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {P : Ideal R}
  (C : LogChart R P) (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]
  [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)]
  {σ : Type u} [Fintype σ] (𝔮 : Ideal (MvPolynomial σ R)) [𝔮.IsPrime]

/-- The map `φ : R[t_1, …, t_m] → R[t]_𝔮`, `t_k ↦ t_{u(k)}`. -/
noncomputable abbrev vanishingMap :
    MvPolynomial (Fin (vanishingVars 𝔮).card) R →+* Localization.AtPrime 𝔮 :=
  (algebraMap _ (Localization.AtPrime 𝔮)).comp (rename (vanishingVar 𝔮)).toRingHom

omit [IsLocalRing R] [IsNoetherianRing R] [Fintype σ] [𝔮.IsPrime] in
theorem vanishingMap_comp_C [Fintype σ] [𝔮.IsPrime] :
    (vanishingMap 𝔮).comp (C : R →+* _) = (algebraMap _ (Localization.AtPrime 𝔮)).comp C :=
  RingHom.ext fun r => by simp

/-- The ideal `I_Q R[t]_𝔮 + (t_u)` is the image of `I_Q + (t_u)`. -/
theorem map_vanishingIdeal : C.boundaryIdeal.map ((vanishingMap 𝔮).comp C) ⊔
    Ideal.span (Set.range fun k => vanishingMap 𝔮 (X k)) =
      (vanishingIdeal 𝔮 C.boundaryIdeal).map (algebraMap _ (Localization.AtPrime 𝔮)) := by
  rw [vanishingIdeal, Ideal.map_sup, Ideal.map_map, Ideal.map_span, vanishingMap_comp_C,
    ← range_vanishingVar, ← Set.range_comp, ← Set.range_comp]
  congr 3
  funext k
  simp

/-- **Local rings of a polynomial ring over a log regular local ring are log regular.** Let `R` be a Noetherian local ring that contains a field `𝕜` with only one ring map to each ring (`𝔽_p` or `ℚ`), with a log chart for `P`, and let `𝔮` be a prime of `R[t_i : i ∈ σ]` over the maximal ideal of `R`. Then `R[t]_𝔮` is log regular for every ideal `P'` with `√P' = √(P R[t]_𝔮 · ∏ t_i)`. -/
theorem isLogRegular_atPrime (h𝔮 : 𝔮.comap (C : R →+* MvPolynomial σ R) = maximalIdeal R)
    (P' : Ideal (Localization.AtPrime 𝔮))
    (hP' : P'.radical = (P.map ((algebraMap _ (Localization.AtPrime 𝔮)).comp C) *
      Ideal.span {algebraMap _ (Localization.AtPrime 𝔮) (∏ i, X i)}).radical) :
    IsLogRegular (Localization.AtPrime 𝔮) P' := by
  classical
  set L := Localization.AtPrime 𝔮
  set K := vanishingIdeal 𝔮 C.boundaryIdeal
  have hφ : (vanishingMap 𝔮).Flat :=
    (flat_rename (vanishingVar_injective 𝔮)).comp
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L 𝔮.primeCompl))
  have hC : ∀ r ∈ maximalIdeal R, vanishingMap 𝔮 (C r) ∈ maximalIdeal L := fun r hr => by
    rw [← RingHom.comp_apply, vanishingMap_comp_C, RingHom.comp_apply,
      Localization.AtPrime.to_map_mem_maximal_iff, ← Ideal.mem_comap, h𝔮]
    exact hr
  have hX : ∀ k, vanishingMap 𝔮 (X k) ∈ maximalIdeal L := fun k => by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    exact (Localization.AtPrime.to_map_mem_maximal_iff L 𝔮 _).2 (X_vanishingVar_mem 𝔮 k)
  have hK : K ≤ 𝔮 := by
    refine sup_le ?_ (Ideal.span_le.2 ?_)
    · rw [Ideal.map_le_iff_le_comap, h𝔮]
      exact boundaryIdeal_le_maximalIdeal
    · rintro _ ⟨i, hi, rfl⟩
      exact hi
  have : (𝔮.map (Ideal.Quotient.mk K)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have := C.isRegularLocalRing_quotient_boundaryIdeal
  have : IsRegularRing (R ⧸ C.boundaryIdeal) :=
    isRegularRing_iff.2 fun p _ => Algebra.isRegularLocalRing_localization p
  have : IsRegularRing (MvPolynomial σ R ⧸ K) :=
    IsRegularRing.of_ringEquiv (quotientVanishingEquiv 𝔮 C.boundaryIdeal).symm
  have hreg : IsRegularLocalRing (L ⧸ (C.boundaryIdeal.map ((vanishingMap 𝔮).comp C) ⊔
      Ideal.span (Set.range fun k => vanishingMap 𝔮 (X k)))) := by
    rw [map_vanishingIdeal]
    exact IsRegularLocalRing.of_ringEquiv (Algebra.localizationQuotientEquiv K 𝔮 hK)
  have hunit : IsUnit (∏ i ∈ Finset.univ.filter (fun i => X i ∉ 𝔮), algebraMap _ L (X i)) :=
    Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i hi =>
      (IsLocalization.AtPrime.isUnit_to_map_iff L 𝔮 _).2 (Finset.mem_filter.1 hi).2
  have hprod : Ideal.span {algebraMap _ L (∏ i, X i)} =
      Ideal.span {∏ k, vanishingMap 𝔮 (X k)} := by
    rw [map_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => X i ∈ 𝔮),
      Ideal.span_singleton_mul_right_unit hunit]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    rw [prod_vanishingVar 𝔮 fun i => algebraMap _ L (X i)]
    rfl
  exact ⟨C.polyChart 𝕜 (vanishingMap 𝔮) hφ hC hX hreg P'
    (by rw [hP', vanishingMap_comp_C, hprod])⟩

end LogChart

end Singularity
