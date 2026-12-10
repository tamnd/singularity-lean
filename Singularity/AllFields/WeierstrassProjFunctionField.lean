/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Singularity.AllFields.WeierstrassIntegral
import Singularity.Scheme.ProjBaseChange
import Singularity.Scheme.ProjChart

/-!
# The function field of the projective Weierstrass scheme

For Proposition 23.3.5 of Volume 10 of the handbook (map node SG0V10230H). For a Weierstrass
equation `E` over a field `F`, the function field of the integral scheme `W(E)` is the function
field `F(E)` of the affine Weierstrass curve, compatibly with `F`. So an isomorphism
`W(E) ≅ W(E')` over `Spec F` gives an `F`-algebra isomorphism `F(E) ≃ F(E')`.

The identification goes through the chart `Z ≠ 0`: an open immersion of irreducible schemes
identifies their function fields, and the ring of the chart is the affine coordinate ring of `E`.

## Main results

* `functionFieldEquivOfIsOpenImmersion`: an open immersion `X ⟶ Y` of irreducible schemes gives
  a ring isomorphism of the function fields, compatible with germs.
* `weierstrassChartEquiv`: the ring of the chart `Z ≠ 0` of `W(E)` is the affine coordinate ring.
* `weierstrassFunctionFieldEquiv`: the function field of `W(E)` is `F(E)`.
* `functionFieldAlgEquivOfIso`: an isomorphism `W(E) ≅ W(E')` over `Spec F` gives an `F`-algebra
  isomorphism `F(E) ≃ₐ[F] F(E')`.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

section OpenImmersion

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] [IrreducibleSpace X]
  [IrreducibleSpace Y]

/-- An open immersion of irreducible schemes identifies their function fields. -/
noncomputable def functionFieldEquivOfIsOpenImmersion : Y.functionField ≃+* X.functionField :=
  ((Y.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion f))).symm ≪≫
    asIso (f.stalkMap (genericPoint X))).commRingCatIsoToRingEquiv

theorem functionFieldEquivOfIsOpenImmersion_germ (U : Y.Opens) (hU : genericPoint Y ∈ U)
    (s : Γ(Y, U)) :
    functionFieldEquivOfIsOpenImmersion f (Y.presheaf.germ U _ hU s) =
      X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X)
        (by rw [Scheme.Hom.mem_preimage, genericPoint_eq_of_isOpenImmersion f]; exact hU)
        (f.app U s) := by
  have hU' : f (genericPoint X) ∈ U := by rw [genericPoint_eq_of_isOpenImmersion f]; exact hU
  have h : Y.presheaf.germ U _ hU ≫
      Y.presheaf.stalkSpecializes
        (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion f)).specializes ≫
        f.stalkMap (genericPoint X) = f.app U ≫ X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hU' := by
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  exact ConcreteCategory.congr_hom h s

/-- The isomorphism of function fields is compatible with the maps from the global sections of a
common base. -/
theorem functionFieldEquivOfIsOpenImmersion_appTop {S : Scheme.{u}} (πX : X ⟶ S) (πY : Y ⟶ S)
    (h : f ≫ πY = πX) (c : Γ(S, ⊤)) :
    functionFieldEquivOfIsOpenImmersion f (Y.presheaf.germ ⊤ _ trivial (πY.appTop c)) =
      X.presheaf.germ ⊤ (genericPoint X) trivial (πX.appTop c) := by
  subst h
  exact functionFieldEquivOfIsOpenImmersion_germ f ⊤ trivial _

end OpenImmersion

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type u} [Field F]

/-- The map `F[X_0, X_1] → F[X][Y]` with `X_0 ↦ X` and `X_1 ↦ Y`, on the variables of the chart
`Z ≠ 0`. -/
noncomputable def weierstrassChartAeval :
    MvPolynomial {j : Fin 3 // j ≠ 2} F →ₐ[F] Polynomial (Polynomial F) :=
  aeval fun j : {j : Fin 3 // j ≠ 2} ↦ ![Polynomial.C Polynomial.X, Polynomial.X, 1] j.1

theorem weierstrassChartAeval_projDehomogenize (p : MvPolynomial (Fin 3) F) :
    weierstrassChartAeval (projDehomogenize 2 p) = weierstrassDehomogenize p := by
  have h0 : weierstrassChartAeval (projDehomogenize 2 (X 0 : MvPolynomial (Fin 3) F)) =
      weierstrassDehomogenize (X 0) := by
    rw [projDehomogenize_X 2 (j := 0) (by decide), weierstrassDehomogenize_X_zero,
      weierstrassChartAeval, aeval_X]
    rfl
  have h1 : weierstrassChartAeval (projDehomogenize 2 (X 1 : MvPolynomial (Fin 3) F)) =
      weierstrassDehomogenize (X 1) := by
    rw [projDehomogenize_X 2 (j := 1) (by decide), weierstrassDehomogenize_X_one,
      weierstrassChartAeval, aeval_X]
    rfl
  have h2 : weierstrassChartAeval (projDehomogenize 2 (X 2 : MvPolynomial (Fin 3) F)) =
      weierstrassDehomogenize (X 2) := by
    rw [projDehomogenize_X_self, weierstrassDehomogenize_X_two, map_one]
  have h : weierstrassChartAeval.comp (projDehomogenize 2) =
      weierstrassDehomogenize (F := F) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 :=
      (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j
    exacts [h0, h1, h2]
  exact congr($h p)

/-- The ring isomorphism `F[X_0, X_1] ≃ F[X][Y]` with `X_0 ↦ X` and `X_1 ↦ Y`. -/
noncomputable def weierstrassChartPolyEquiv :
    MvPolynomial {j : Fin 3 // j ≠ 2} F ≃+* Polynomial (Polynomial F) :=
  RingEquiv.ofRingHom weierstrassChartAeval.toRingHom
    ((projDehomogenize 2).toRingHom.comp weierstrassLift)
    (RingHom.ext fun p ↦ (weierstrassChartAeval_projDehomogenize _).trans
      (weierstrassDehomogenize_lift p))
    (MvPolynomial.ringHom_ext
      (fun c ↦ by simp [weierstrassChartAeval, weierstrassLift])
      fun ⟨j, hj⟩ ↦ by
        obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 :=
          (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j
        · simp [weierstrassChartAeval, weierstrassLift, projDehomogenize_X 2 (j := 0) hj]
        · simp [weierstrassChartAeval, weierstrassLift, projDehomogenize_X 2 (j := 1) hj]
        · exact absurd rfl hj)

theorem weierstrassChartPolyEquiv_C (c : F) :
    weierstrassChartPolyEquiv (C c) = Polynomial.C (Polynomial.C c) := by
  change weierstrassChartAeval (C c) = _
  rw [weierstrassChartAeval, aeval_C, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]

theorem weierstrassChartPolyEquiv_projDehomogenize (p : MvPolynomial (Fin 3) F) :
    weierstrassChartPolyEquiv (projDehomogenize 2 p) = weierstrassDehomogenize p :=
  weierstrassChartAeval_projDehomogenize p

variable (E : WeierstrassCurve F)

theorem mk_X_two_mem :
    Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X 2) ∈
      quotientGrading (homogeneousSubmodule (Fin 3) F) (weierstrassIdeal E) 1 :=
  quotientGrading.mk_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X F 2))

/-- The ring of the chart `Z ≠ 0` of `W(E)`. -/
noncomputable def weierstrassChartRing : CommRingCat.{u} :=
  .of (Away (quotientGrading (homogeneousSubmodule (Fin 3) F) (weierstrassIdeal E))
    (Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X 2)))

/-- Setting `Z = 1` sends the homogeneous Weierstrass ideal to the ideal of the affine equation. -/
theorem span_polynomial_eq_map_weierstrassIdeal :
    Ideal.span {E.toAffine.polynomial} = ((weierstrassIdeal E).toIdeal.map (projDehomogenize 2)).map
      (weierstrassChartPolyEquiv (F := F) :
        MvPolynomial {j : Fin 3 // j ≠ 2} F →+* Polynomial (Polynomial F)) := by
  change _ = ((Ideal.span {E.toProjective.polynomial}).map _).map _
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  change _ = Ideal.span {weierstrassChartPolyEquiv (projDehomogenize 2 _)}
  rw [weierstrassChartPolyEquiv_projDehomogenize, weierstrassDehomogenize_polynomial]

/-- The ring of the chart `Z ≠ 0` of `W(E)` is the affine coordinate ring of `E`. -/
noncomputable def weierstrassChartEquiv :
    Away (quotientGrading (homogeneousSubmodule (Fin 3) F) (weierstrassIdeal E))
      (Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X 2)) ≃+* E.toAffine.CoordinateRing :=
  (projDehomogenizeEquiv 2 (weierstrassIdeal E)).trans
    (Ideal.quotientEquiv _ (Ideal.span {E.toAffine.polynomial}) weierstrassChartPolyEquiv
      (span_polynomial_eq_map_weierstrassIdeal E))

theorem weierstrassChartEquiv_algebraMap (c : F) :
    weierstrassChartEquiv E (fromZeroRingHom _ _ (algebraMap F _ c)) = algebraMap F _ c := by
  change Ideal.quotientEquiv _ _ weierstrassChartPolyEquiv
    (span_polynomial_eq_map_weierstrassIdeal E)
      (projDehomogenizeEquiv 2 (weierstrassIdeal E) (fromZeroRingHom _ _ (algebraMap F _ c))) = _
  rw [projDehomogenizeEquiv_algebraMap, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq,
    Ideal.quotientEquiv_apply]
  change Ideal.Quotient.mk _ (weierstrassChartPolyEquiv (C c)) = _
  rw [weierstrassChartPolyEquiv_C]
  rfl

instance : IsDomain (weierstrassChartRing E) :=
  (weierstrassChartEquiv E).toMulEquiv.isDomain

/-- The chart `Z ≠ 0` of `W(E)`. -/
noncomputable def weierstrassChart : Spec (weierstrassChartRing E) ⟶ weierstrassProj E :=
  Proj.awayι _ _ (mk_X_two_mem E) one_pos

instance : IsOpenImmersion (weierstrassChart E) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι _ _ (mk_X_two_mem E) one_pos))

/-- **The function field of `W(E)` is the function field `F(E)` of the affine curve.** -/
noncomputable def weierstrassFunctionFieldEquiv :
    (weierstrassProj E).functionField ≃+* E.toAffine.FunctionField :=
  (functionFieldEquivOfIsOpenImmersion (weierstrassChart E)).trans
    (IsFractionRing.ringEquivOfRingEquiv (A := weierstrassChartRing E) (weierstrassChartEquiv E))

/-- The identification of function fields is compatible with `F`. -/
theorem weierstrassFunctionFieldEquiv_appTop (c : F) :
    weierstrassFunctionFieldEquiv E ((weierstrassProj E).presheaf.germ ⊤ _ trivial
      ((weierstrassToSpec E).appTop ((Scheme.ΓSpecIso (.of F)).inv c))) =
        algebraMap F E.toAffine.FunctionField c := by
  have hnat : (Spec.map (CommRingCat.ofHom ((fromZeroRingHom
      (quotientGrading (homogeneousSubmodule (Fin 3) F) (weierstrassIdeal E))
        (.powers (Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X 2)))).comp
          (algebraMap F _)))).appTop ((Scheme.ΓSpecIso (.of F)).inv c) =
      (Scheme.ΓSpecIso (weierstrassChartRing E)).inv
        (fromZeroRingHom _ _ (algebraMap F _ c)) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (R := .of F)
      (S := weierstrassChartRing E) (CommRingCat.ofHom ((fromZeroRingHom
        (quotientGrading (homogeneousSubmodule (Fin 3) F) (weierstrassIdeal E))
          (.powers (Ideal.Quotient.mk (weierstrassIdeal E).toIdeal (X 2)))).comp
            (algebraMap F _)))) c).symm
  rw [weierstrassFunctionFieldEquiv, RingEquiv.trans_apply,
    functionFieldEquivOfIsOpenImmersion_appTop (weierstrassChart E) _ _
      (awayι_projToSpec _ (mk_X_two_mem E) one_pos)]
  erw [hnat]
  refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap (A := weierstrassChartRing E)
    (K := (Spec (weierstrassChartRing E)).functionField) (weierstrassChartEquiv E)
      (fromZeroRingHom _ _ (algebraMap F _ c))).trans ?_
  exact (congrArg (algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField)
    (weierstrassChartEquiv_algebraMap E c)).trans
      (IsScalarTower.algebraMap_apply F E.toAffine.CoordinateRing _ c).symm

/-- **An isomorphism `W(E) ≅ W(E')` over `Spec F` gives an `F`-algebra isomorphism of the function
fields `F(E) ≃ₐ[F] F(E')`.** -/
noncomputable def functionFieldAlgEquivOfIso {E E' : WeierstrassCurve F}
    (e : weierstrassProj E ≅ weierstrassProj E')
    (he : e.hom ≫ weierstrassToSpec E' = weierstrassToSpec E) :
    E.toAffine.FunctionField ≃ₐ[F] E'.toAffine.FunctionField :=
  { ((weierstrassFunctionFieldEquiv E).symm.trans
      (functionFieldEquivOfIsOpenImmersion e.hom).symm).trans (weierstrassFunctionFieldEquiv E')
    with
    commutes' c := by
      change weierstrassFunctionFieldEquiv E' ((functionFieldEquivOfIsOpenImmersion e.hom).symm
        ((weierstrassFunctionFieldEquiv E).symm (algebraMap F _ c))) = _
      rw [← weierstrassFunctionFieldEquiv_appTop E c, RingEquiv.symm_apply_apply,
        ← functionFieldEquivOfIsOpenImmersion_appTop e.hom _ _ he
          ((Scheme.ΓSpecIso (.of F)).inv c), RingEquiv.symm_apply_apply,
        weierstrassFunctionFieldEquiv_appTop] }

end Singularity
