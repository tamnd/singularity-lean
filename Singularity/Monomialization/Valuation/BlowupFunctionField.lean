/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.CenterBlowup
import Singularity.Surface.Blowup.Proj

/-!
# The function field of the blowup of an affine model

Proposition 4.2.4(b) of Volume 10 of the handbook compares a valuation ring `V` of `K` with the charts of the blowup of an affine model `A ⊆ K` along `J = (g_1, ..., g_m)`. `Valuation/CenterBlowup.lean` proves it on the affine charts, in `K`. This file identifies the function field of the blowup scheme `Singularity.Algebra.blowupScheme J` with `K`, through the chart `D₊(g_i t)`.

Let `A` be a domain and `I ≠ 0` an ideal of `A`. The zero ideal of the Rees algebra is a point of `Proj` (`blowupGenericPoint`) whose closure is everything, so the blowup is irreducible, and its stalks are reduced as they embed in localizations of the Rees algebra, a domain. So the blowup is an integral scheme (`isIntegral_blowupScheme`). This holds without any Noetherian hypothesis.

Let `A ⊆ K` have fraction field `K`. Every chart `A[g_1/g_i, ..., g_m/g_i]` has fraction field `K` (`isFractionRing_blowupChart`), and so does the chart `A[J/g_i]` of the blowup scheme for `g_i ≠ 0`, through the map `chartToField` (`isFractionRing_idealChart`). The sections of the blowup over `D₊(g_i t)` are the ring `A[J/g_i]` (`blowupSchemeChartSections`), and this open set contains the generic point, so the function field of the blowup is the fraction field of `A[J/g_i]`. This gives the isomorphism `blowupFunctionFieldEquiv` from the function field of the blowup to `K`, which sends the germ of a section `z` of `A[J/g_i]` to `chartToField z` (`blowupFunctionFieldEquiv_germ`).

## Main results

* `Singularity.Monomialization.isFractionRing_blowupChart`: the chart `A[g_1/g_i, ..., g_m/g_i]` has fraction field `K`.
* `Singularity.Monomialization.isFractionRing_idealChart`: the chart `A[J/g_i]` has fraction field `K`, for `g_i ≠ 0`.
* `Singularity.Monomialization.isIntegral_blowupScheme`: the blowup of a domain along a nonzero ideal is integral.
* `Singularity.Monomialization.blowupFunctionFieldEquiv`: the function field of the blowup is `K`.
* `Singularity.Monomialization.blowupFunctionFieldEquiv_germ`: on the chart, the isomorphism is `chartToField`.

## What is not proved

We do not glue the spectra of the charts of a Zariski-Samuel model into a scheme here (this is done outside the main line in `Singularity/Valuation/ProperModelScheme.lean`). The centre of `V` on the blowup, as a point in the sense of `Singularity.Scheme.IsCenter`, is in `Valuation/BlowupCenter.lean`.
-/

open CategoryTheory AlgebraicGeometry Singularity.Algebra

universe u

namespace Singularity.Monomialization

/-! ### The charts have fraction field `K` -/

section FractionRing

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type*}

/-- A `k`-subalgebra of `K` that contains a subalgebra with fraction field `K` has fraction field `K`. -/
theorem isFractionRing_of_le {A B : Subalgebra k K} (h : A ≤ B) [IsFractionRing A K] :
    IsFractionRing B K := by
  have _ : FaithfulSMul B K :=
    (faithfulSMul_iff_algebraMap_injective B K).2 Subtype.val_injective
  refine IsFractionRing.of_field (R := B) (K := K) fun z => ?_
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨⟨x, h x.2⟩, ⟨y, h y.2⟩, rfl⟩

/-- **The charts have fraction field `K`.** If `A ⊆ K` has fraction field `K`, then so has the chart `A[g_1/g_i, ..., g_m/g_i]` of the blowup of `J = (g_1, ..., g_m)`. -/
instance isFractionRing_blowupChart (A : Subalgebra k K) [IsFractionRing A K] (g : ι → A)
    (i : ι) : IsFractionRing (blowupChart A g i) K :=
  isFractionRing_of_le (le_blowupChart A g i)

/-- **The chart of the blowup scheme has fraction field `K`.** If `A ⊆ K` has fraction field `K` and `g_i ≠ 0`, then the chart `A[J/g_i]` of the blowup scheme has fraction field `K`, through the map `chartToField` from `A_{g_i}` to `K`. -/
theorem isFractionRing_idealChart {A : Subalgebra k K} [IsFractionRing A K] (g : ι → A) {i : ι}
    (hi : (g i : K) ≠ 0) :
    @IsFractionRing (idealChart (Ideal.span (Set.range g)) (g i)) _ K _
      ((chartToField g hi).comp (idealChart (Ideal.span (Set.range g)) (g i)).val.toRingHom).toAlgebra :=
  (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (R := blowupChart A g i) (S := K)
    (h := (idealChartEquiv g hi).symm)).1 inferInstance

end FractionRing

/-! ### The blowup of a domain is integral -/

section Integral

variable {A : Type u} [CommRing A] [IsDomain A] {I : Ideal A}

/-- The zero ideal of the Rees algebra of an ideal `I ≠ 0` of a domain, as a point of `Proj`: the generic point of the blowup. -/
noncomputable def blowupGenericPoint (hI : I ≠ ⊥) : ProjectiveSpectrum (reesGrade I) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    infer_instance
  not_irrelevant_le h := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hmem : reesDegOne hx ∈ HomogeneousIdeal.irrelevant (reesGrade I) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (reesDegOne_mem hx) one_ne_zero]
    have h0 : reesDegOne hx = 0 := by
      have : reesDegOne hx ∈ (⊥ : HomogeneousIdeal (reesGrade I)).toIdeal := h hmem
      rwa [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
    have h1 := congrArg (fun z : reesAlgebra I => (z : Polynomial A)) h0
    simp only [coe_reesDegOne, ZeroMemClass.coe_zero, Polynomial.monomial_eq_zero_iff] at h1
    exact hx0 h1

theorem blowupGenericPoint_le (hI : I ≠ ⊥) (x : ProjectiveSpectrum (reesGrade I)) :
    blowupGenericPoint hI ≤ x :=
  show (⊥ : HomogeneousIdeal (reesGrade I)) ≤ x.asHomogeneousIdeal from bot_le

/-- The blowup of a domain along a nonzero ideal is irreducible: the closure of the point `blowupGenericPoint` is everything. -/
theorem irreducibleSpace_blowupScheme (hI : I ≠ ⊥) : IrreducibleSpace (blowupScheme I) := by
  have h : closure {blowupGenericPoint hI} = (Set.univ : Set (ProjectiveSpectrum (reesGrade I))) :=
    Set.eq_univ_of_forall fun x =>
      (ProjectiveSpectrum.le_iff_mem_closure _ _ x).1 (blowupGenericPoint_le hI x)
  have : IrreducibleSpace (ProjectiveSpectrum (reesGrade I)) :=
    (irreducibleSpace_def _).2 (by rw [Set.top_eq_univ, ← h]; exact isIrreducible_singleton.closure)
  exact this

/-- The blowup of a domain is reduced: its stalks embed in localizations of the Rees algebra. -/
theorem isReduced_blowupScheme (I : Ideal A) : IsReduced (blowupScheme I) := by
  have (x : blowupScheme I) : _root_.IsReduced ((blowupScheme I).presheaf.stalk x) := by
    have _ := ProjectiveSpectrum.isPrime (𝒜 := reesGrade I) x
    exact isReduced_of_injective
      ((algebraMap (HomogeneousLocalization.AtPrime (reesGrade I) x.asHomogeneousIdeal.toIdeal)
        (Localization.AtPrime x.asHomogeneousIdeal.toIdeal)).comp
          (Proj.stalkIso' (reesGrade I) x).toRingHom)
      ((HomogeneousLocalization.val_injective _).comp (Proj.stalkIso' (reesGrade I) x).injective)
  exact isReduced_of_isReduced_stalk _

/-- **The blowup of a domain is integral.** Let `A` be a domain and `I ≠ 0` an ideal of `A`. Then the blowup `Proj (⊕ I^n t^n)` of `Spec A` along `I` is an integral scheme. -/
theorem isIntegral_blowupScheme (hI : I ≠ ⊥) : IsIntegral (blowupScheme I) := by
  have := irreducibleSpace_blowupScheme hI
  have := isReduced_blowupScheme I
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- For `x ≠ 0` in `I`, the chart `D₊(x t)` of the blowup of a domain contains the point `blowupGenericPoint`. -/
theorem blowupGenericPoint_mem_chartOpen {x : A} (hx : x ∈ I) (hx0 : x ≠ 0) :
    (blowupGenericPoint (I := I) fun h => hx0 (by rwa [h, Ideal.mem_bot] at hx) : blowupScheme I) ∈
      blowupSchemeChartOpen hx := by
  change reesDegOne hx ∉ (⊥ : HomogeneousIdeal (reesGrade I)).toIdeal
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot]
  intro h0
  have h1 := congrArg (fun z : reesAlgebra I => (z : Polynomial A)) h0
  simp only [coe_reesDegOne, ZeroMemClass.coe_zero, Polynomial.monomial_eq_zero_iff] at h1
  exact hx0 h1

/-- For `x ≠ 0` in `I`, the chart `D₊(x t)` of the integral blowup contains the generic point. -/
theorem genericPoint_mem_blowupSchemeChartOpen [IsIntegral (blowupScheme I)] {x : A} (hx : x ∈ I)
    (hx0 : x ≠ 0) : genericPoint (blowupScheme I) ∈ blowupSchemeChartOpen hx :=
  ((genericPoint_spec (blowupScheme I)).mem_open_set_iff (blowupSchemeChartOpen hx).isOpen).2
    ⟨_, trivial, blowupGenericPoint_mem_chartOpen hx hx0⟩

end Integral

/-! ### The function field of the blowup -/

section FunctionField

variable {A : Type u} [CommRing A] {I : Ideal A} {x : A}

/-- The sections of the blowup over the chart `D₊(x t)` are the ring `A[I/x]`. -/
noncomputable def blowupSchemeChartSections (hx : x ∈ I) :
    idealChart I x ≃+* Γ(blowupScheme I, blowupSchemeChartOpen hx) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (idealChart I x))).symm ≪≫
    Scheme.Γ.mapIso (blowupSchemeChartIso hx).op ≪≫
      (blowupSchemeChartOpen hx).topIso).commRingCatIsoToRingEquiv

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type*} {B : Subalgebra k K}
  [IsFractionRing B K] (g : ι → B) {i : ι} (hi : (g i : K) ≠ 0)

include hi in
omit [IsFractionRing B K] in
theorem span_range_ne_bot : Ideal.span (Set.range g) ≠ ⊥ := fun h => by
  have hg : g i ∈ Ideal.span (Set.range g) := Ideal.subset_span ⟨i, rfl⟩
  rw [h, Ideal.mem_bot] at hg
  exact hi (by rw [hg, ZeroMemClass.coe_zero])

/-- The isomorphism from the function field of the blowup of `B` along `J = (g_1, ..., g_m)` to the fraction field `K` of `B`, through the chart `D₊(g_i t)` with `g_i ≠ 0`. -/
noncomputable def blowupFunctionFieldEquiv [IsIntegral (blowupScheme (Ideal.span (Set.range g)))] :
    (blowupScheme (Ideal.span (Set.range g))).functionField ≃+* K :=
  have hx : g i ∈ Ideal.span (Set.range g) := Ideal.subset_span ⟨i, rfl⟩
  have : Nonempty (blowupSchemeChartOpen hx) :=
    ⟨⟨_, genericPoint_mem_blowupSchemeChartOpen hx fun h => hi (by rw [h, ZeroMemClass.coe_zero])⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen _ _ (isAffineOpen_blowupSchemeChartOpen hx)
  IsFractionRing.ringEquivOfRingEquiv ((blowupSchemeChartSections hx).symm.trans (idealChartEquiv g hi))

/-- **The function field of the blowup is `K`.** The isomorphism `blowupFunctionFieldEquiv` sends the germ at the generic point of the section `z` of `A[J/g_i]` over the chart `D₊(g_i t)` to `chartToField z`. -/
theorem blowupFunctionFieldEquiv_germ [IsIntegral (blowupScheme (Ideal.span (Set.range g)))]
    (z : idealChart (Ideal.span (Set.range g)) (g i)) :
    blowupFunctionFieldEquiv g hi
        (((blowupScheme (Ideal.span (Set.range g))).presheaf.germ
          (blowupSchemeChartOpen (Ideal.subset_span ⟨i, rfl⟩)) _
          (genericPoint_mem_blowupSchemeChartOpen _
            fun h => hi (by rw [h, ZeroMemClass.coe_zero]))).hom
          (blowupSchemeChartSections _ z)) =
      chartToField g hi z := by
  have hx : g i ∈ Ideal.span (Set.range g) := Ideal.subset_span ⟨i, rfl⟩
  have : Nonempty (blowupSchemeChartOpen hx) :=
    ⟨⟨_, genericPoint_mem_blowupSchemeChartOpen hx fun h => hi (by rw [h, ZeroMemClass.coe_zero])⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen _ _ (isAffineOpen_blowupSchemeChartOpen hx)
  refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap
    ((blowupSchemeChartSections hx).symm.trans (idealChartEquiv g hi)) _).trans ?_
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rfl

end FunctionField

end Singularity.Monomialization
