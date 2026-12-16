/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.DirectionConclusion
import Singularity.Frames.WallCoordField

/-!
# The function field of a cube frame with new variables

Statement P (issue #1432), item PC.7g, the frame side of step G19. Let `C′` be a cube frame on `S′` over the cube frame `C` on `S` by `q`, with the map `κ : K → K′` of function fields, and let the new variables `ν i` be the elements of `S′` outside `S`. Then `K′` is the field of fractions of the polynomial ring `K[T_i]` in `s` variables, embedded by `κ` and `T_i ↦ t_{ν i}`. This is the input for the existence of the pushed ball, which extends a ball of `K` to `K′` by fixing the `t_{ν i}`.

## The proof

The map `X_{S′} ⟶ 𝔸(s; X_S)` given by `q` and the `t_{ν i}` is an isomorphism, with the inverse given by the projection of the affine space to `X`, the coordinates of `X_S` and the coordinates of the affine space. So the sections of `X_{S′}` on `q⁻¹ U₀`, for an affine open set `U₀` of `X_S`, are the polynomials in the `t_{ν i}` over the sections on `U₀`. A polynomial over `K` in the kernel of `K[T] → K′` is, after clearing the denominators of its finitely many coefficients, a polynomial over the sections on `U₀` whose image in the sections of `X_{S′}` is zero, so it is zero. The sections of `X_{S′}` on a torus stable affine open set have `K′` as field of fractions and lie in the image, so `K′` is the field of fractions of `K[T]`. For one new variable this is `Restricts.isFractionRing_laurentMap` with Laurent polynomials.

## Main definitions

* `Singularity.LinkFrame.CubeFrame.pushEval κ ν`: the map `K[T_i] → K′` given by `κ` and `T_i ↦ t_{ν i}`.

## Main results

* `Singularity.LinkFrame.CubeFrame.Restricts.isIso_homOfVector_fin`: `X_{S′}` is the affine space over `X_S` with the coordinates `t_{ν i}`.
* `Singularity.LinkFrame.CubeFrame.Restricts.bijective_mvEval₂_appLE`, `Singularity.LinkFrame.CubeFrame.sectionsToFunctionField_mvEval₂_appLE`: the sections of `X_{S′}` on `q⁻¹ U₀` are the polynomials in the `t_{ν i}` over the sections on `U₀`, and their images in `K′` are the images under `pushEval`.
* `Singularity.LinkFrame.CubeFrame.Restricts.injective_pushEval`, `Singularity.LinkFrame.CubeFrame.Restricts.isFractionRing_pushEval`: `K′` is the field of fractions of `K[T_i]`.

## An example

With no new variables (`s = 0`), `S′ = S`, the polynomial ring `K[T]` is `K`, and the results say that `κ` is an isomorphism. With `S = ∅` and `S′ = {v}`, they say that `K′ = K(t_v)` with `t_v` transcendental over `K`. Nothing depends on the characteristic.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S S' : Finset Patching.Var}
  {C : A.CubeFrame S} {C' : A.CubeFrame S'} {q : C'.frame.X ⟶ C.frame.X}
  {s : ℕ} {ν : Fin s → S'}

/-- `X_{S′}` is the affine space over `X_S` with the coordinates `t_{ν i}` of the new variables: the inverse of the map given by `q` and the `t_{ν i}` is given by the projection of the affine space to `X`, the coordinates of `X_S` and the coordinates of the affine space. -/
theorem Restricts.isIso_homOfVector_fin (hq : C'.Restricts C q) (hν : Function.Injective ν)
    (hνS : ∀ i, (ν i : Patching.Var) ∉ S) (hS' : ∀ v : S', (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v) :
    IsIso (AffineSpace.homOfVector q fun i : ULift.{u} (Fin s) => C'.coord (ν i.down)) := by
  classical
  obtain ⟨hSS', hproj, hc, -⟩ := hq
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t : S' → Γ(𝔸(ULift.{u} (Fin s); C.frame.X), ⊤),
      (∀ (w : S') (hw : (w : Patching.Var) ∈ S),
        t w = (𝔸(ULift.{u} (Fin s); C.frame.X) ↘ C.frame.X).appTop (C.coord ⟨w, hw⟩)) ∧
        ∀ i, t (ν i) = AffineSpace.coord C.frame.X ⟨i⟩ := by
    refine ⟨fun w => if hw : (w : Patching.Var) ∈ S then
      (𝔸(ULift.{u} (Fin s); C.frame.X) ↘ C.frame.X).appTop (C.coord ⟨w, hw⟩) else
        if h : ∃ i, ν i = w then AffineSpace.coord C.frame.X ⟨h.choose⟩ else 0,
      fun w hw => by simp [hw], fun i => ?_⟩
    have h : ∃ j, ν j = ν i := ⟨i, rfl⟩
    simp only [dite_eq_right (hνS i), dite_eq_left h]
    rw [hν h.choose_spec]
  obtain ⟨ψ, hψ₁, hψ₂⟩ : ∃ ψ : 𝔸(ULift.{u} (Fin s); C.frame.X) ⟶ C'.frame.X,
      ψ ≫ C'.proj = (𝔸(ULift.{u} (Fin s); C.frame.X) ↘ C.frame.X) ≫ C.proj ∧
        ∀ w, ψ.appTop (C'.coord w) = t w :=
    ⟨C'.lift _ t, C'.lift_proj _ t, C'.lift_appTop_coord _ t⟩
  have hψq : ψ ≫ q = 𝔸(ULift.{u} (Fin s); C.frame.X) ↘ C.frame.X := by
    refine C.hom_ext ?_ fun w => ?_
    · rw [Category.assoc, hproj, hψ₁]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hc, hψ₂, ht₁]
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · refine C'.hom_ext ?_ fun w => ?_
    · rw [Category.assoc, hψ₁, ← Category.assoc, AffineSpace.homOfVector_over, hproj,
        Category.id_comp]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hψ₂, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
      by_cases hw : (w : Patching.Var) ∈ S
      · rw [ht₁ w hw, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          AffineSpace.homOfVector_over, hc]
      · obtain ⟨i, rfl⟩ := (hS' w).resolve_left hw
        rw [ht₂, AffineSpace.homOfVector_appTop_coord]
  · refine AffineSpace.hom_ext ?_ fun i => ?_
    · rw [Category.assoc, AffineSpace.homOfVector_over, hψq, Category.id_comp]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
        hψ₂, ht₂, Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- On the preimage `U = q⁻¹ U₀` of an affine open set `U₀` of `X_S`, the sections of `X_{S′}` are the polynomials in the `t_{ν i}` over the sections of `X_S` on `U₀`. -/
theorem Restricts.bijective_mvEval₂_appLE (hq : C'.Restricts C q) (hν : Function.Injective ν)
    (hνS : ∀ i, (ν i : Patching.Var) ∉ S) (hS' : ∀ v : S', (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v)
    {U₀ : C.frame.X.Opens} (hU₀ : IsAffineOpen U₀) {U : C'.frame.X.Opens} (hU : U = q ⁻¹ᵁ U₀) :
    Function.Bijective (MvPolynomial.eval₂Hom (q.appLE U₀ U hU.le).hom
      fun i : ULift.{u} (Fin s) =>
        C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord (ν i.down))) := by
  have hiso := hq.isIso_homOfVector_fin hν hνS hS'
  have hφ := AffineSpace.homOfVector_over q fun i : ULift.{u} (Fin s) => C'.coord (ν i.down)
  have hφc :=
    AffineSpace.homOfVector_appTop_coord q fun i : ULift.{u} (Fin s) => C'.coord (ν i.down)
  generalize AffineSpace.homOfVector q (fun i : ULift.{u} (Fin s) => C'.coord (ν i.down)) = φ
    at hiso hφ hφc
  subst hU
  have h₂ : φ ⁻¹ᵁ ((𝔸(ULift.{u} (Fin s); C.frame.X) ↘ C.frame.X) ⁻¹ᵁ U₀) = q ⁻¹ᵁ U₀ := by
    rw [← Scheme.Hom.comp_preimage, hφ]
  have he : q ⁻¹ᵁ U₀ ≤ φ ⁻¹ᵁ ((𝔸(ULift.{u} (Fin s); C.frame.X) ↘ C.frame.X) ⁻¹ᵁ U₀) := h₂.ge
  have hψ : Function.Bijective
      (φ.appLE ((𝔸(ULift.{u} (Fin s); C.frame.X) ↘ C.frame.X) ⁻¹ᵁ U₀) (q ⁻¹ᵁ U₀) he).hom := by
    refine (Scheme.Hom.appLE_congr φ le_rfl rfl h₂ (fun f => Function.Bijective f.hom)).1 ?_
    rw [Scheme.Hom.appLE_eq_app]
    exact ConcreteCategory.bijective_of_isIso _
  have key : ∀ (f g : C'.frame.X ⟶ C.frame.X) (_ : f = g) e₁ e₂,
      f.appLE U₀ (q ⁻¹ᵁ U₀) e₁ = g.appLE U₀ (q ⁻¹ᵁ U₀) e₂ := by
    rintro f _ rfl _ _
    rfl
  have hcomp : (φ.appLE ((𝔸(ULift.{u} (Fin s); C.frame.X) ↘ C.frame.X) ⁻¹ᵁ U₀) (q ⁻¹ᵁ U₀)
      he).hom.comp (affineSpaceSections (ULift.{u} (Fin s)) U₀) =
        MvPolynomial.eval₂Hom (q.appLE U₀ (q ⁻¹ᵁ U₀) le_rfl).hom
          (fun i => C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord (ν i.down))) := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · simp only [affineSpaceSections, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.eval₂Hom_C]
      rw [← CommRingCat.comp_apply]
      exact congrArg (fun ψ => ψ.hom b) ((Scheme.Hom.comp_appLE φ
        (𝔸(ULift.{u} (Fin s); C.frame.X) ↘ C.frame.X) U₀ (q ⁻¹ᵁ U₀) he).symm.trans
          (key _ _ hφ _ _))
    · simp only [affineSpaceSections, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.eval₂Hom_X']
      rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE, CommRingCat.comp_apply]
      exact congrArg _ (hφc i)
  rw [← hcomp]
  exact hψ.comp (bijective_affineSpaceSections (ULift.{u} (Fin s)) U₀ hU₀)

/-- The map `K[T_i] → K′` given by `κ` and `T_i ↦ t_{ν i}`. -/
noncomputable def pushEval (κ : C.frame.X.functionField →+* C'.frame.X.functionField)
    (ν : Fin s → S') :
    MvPolynomial (ULift.{u} (Fin s)) C.frame.X.functionField →+* C'.frame.X.functionField :=
  MvPolynomial.eval₂Hom κ fun i => C'.coordFn (ν i.down)

/-- In the function fields, the polynomial `P(t_{ν i})` over the sections on `U₀` is the image under `pushEval` of the image of `P`. -/
theorem sectionsToFunctionField_mvEval₂_appLE
    {κ : C.frame.X.functionField →+* C'.frame.X.functionField}
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C'.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (ν : Fin s → S') {U₀ : C.frame.X.Opens} {U : C'.frame.X.Opens} (e : U ≤ q ⁻¹ᵁ U₀)
    (x : C'.frame.X) (hx : x ∈ U) (P : MvPolynomial (ULift.{u} (Fin s)) Γ(C.frame.X, U₀)) :
    sectionsToFunctionField U x hx (MvPolynomial.eval₂ (q.appLE U₀ U e).hom
      (fun i => C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord (ν i.down))) P) =
        pushEval κ ν (P.map (sectionsToFunctionField U₀ (q x) (e hx))) := by
  have h := MvPolynomial.ringHom_ext
    (f := (sectionsToFunctionField U x hx).comp (MvPolynomial.eval₂Hom (q.appLE U₀ U e).hom
      (fun i => C'.frame.X.presheaf.map (homOfLE le_top).op (C'.coord (ν i.down)))))
    (g := (pushEval κ ν).comp (MvPolynomial.map (sectionsToFunctionField U₀ (q x) (e hx))))
    (fun a => ?_) (fun i => ?_)
  · exact DFunLike.congr_fun h P
  · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, pushEval]
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [show C'.frame.X.presheaf.germ U x hx ((q.appLE U₀ U e).hom a) =
        (q.stalkMap x).hom (C.frame.X.presheaf.germ U₀ (q x) (e hx) a) from
      (C'.frame.X.presheaf.germ_res_apply (homOfLE e) x hx _).trans
        (Scheme.Hom.germ_stalkMap_apply q _ x (e hx) a).symm]
    exact (DFunLike.congr_fun (hκ x) _).symm
  · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X, pushEval]
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [TopCat.Presheaf.germ_res_apply]
    have : Nonempty (⊤ : C'.frame.X.Opens) := ⟨⟨x, trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ _ _

variable {κ : C.frame.X.functionField →+* C'.frame.X.functionField}

/-- `pushEval` is injective: after clearing the denominators of the coefficients, an element of its kernel is a polynomial over the sections of `X_S` on `U_{q x}` whose image in the sections of `X_{S′}` on `U_x` is zero. -/
theorem Restricts.injective_pushEval (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C'.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hν : Function.Injective ν) (hνS : ∀ i, (ν i : Patching.Var) ∉ S)
    (hS' : ∀ v : S', (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v) :
    Function.Injective (pushEval κ ν) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty C'.frame.X)
  have hU := hq.stableOpen_eq x
  have hb := hq.bijective_mvEval₂_appLE hν hνS hS' (C.frame.stableOpen (q x)).2 hU
  have : Nonempty (C.frame.stableOpen (q x) : C.frame.X.Opens) :=
    ⟨⟨q x, C.frame.mem_stableOpen (q x)⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen C.frame.X _ (C.frame.stableOpen (q x)).2
  have hsec : sectionsToFunctionField _ (q x) (hU.le (C'.frame.mem_stableOpen x)) =
      algebraMap Γ(C.frame.X, C.frame.stableOpen (q x)) C.frame.X.functionField :=
    RingHom.ext (sectionsToFunctionField_apply _ (q x) _)
  rw [injective_iff_map_eq_zero]
  intro P hP
  obtain ⟨b, hb'⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors Γ(C.frame.X, C.frame.stableOpen (q x))) P.coeffs
  obtain ⟨P', hP'⟩ : MvPolynomial.C (algebraMap _ C.frame.X.functionField (b : Γ(C.frame.X,
      C.frame.stableOpen (q x)))) * P ∈ Set.range (MvPolynomial.map (algebraMap Γ(C.frame.X,
        C.frame.stableOpen (q x)) C.frame.X.functionField)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    rw [MvPolynomial.coeff_C_mul]
    by_cases h0 : P.coeff m = 0
    · rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
    obtain ⟨r, hr⟩ := hb' _ (MvPolynomial.coeff_mem_coeffs m h0)
    exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
  have hP'0 : P' = 0 := by
    refine hb.1 ?_
    rw [map_zero]
    refine injective_sectionsToFunctionField_stableOpen C'.frame x ?_
    rw [map_zero, MvPolynomial.coe_eval₂Hom,
      sectionsToFunctionField_mvEval₂_appLE hκ ν hU.le x (C'.frame.mem_stableOpen x),
      hsec]
    rw [hP', map_mul, hP, mul_zero]
  rw [hP'0, map_zero, eq_comm, mul_eq_zero, MvPolynomial.C_eq_zero] at hP'
  exact hP'.resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)

/-- `K′` is the field of fractions of `K[T_i]` through `pushEval`: `K′` is the field of fractions of the sections of `X_{S′}` on `U_x`, which lie in the image of `pushEval`. -/
theorem Restricts.isFractionRing_pushEval (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C'.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hν : Function.Injective ν) (hνS : ∀ i, (ν i : Patching.Var) ∉ S)
    (hS' : ∀ v : S', (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v) :
    letI := (pushEval κ ν).toAlgebra
    IsFractionRing (MvPolynomial (ULift.{u} (Fin s)) C.frame.X.functionField)
      C'.frame.X.functionField := by
  let := (pushEval κ ν).toAlgebra
  have : FaithfulSMul (MvPolynomial (ULift.{u} (Fin s)) C.frame.X.functionField)
      C'.frame.X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (hq.injective_pushEval hκ hν hνS hS')
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty C'.frame.X)
  have : Nonempty (C'.frame.stableOpen x : C'.frame.X.Opens) :=
    ⟨⟨x, C'.frame.mem_stableOpen x⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen C'.frame.X _ (C'.frame.stableOpen x).2
  have hU := hq.stableOpen_eq x
  have hb := (hq.bijective_mvEval₂_appLE hν hνS hS' (C.frame.stableOpen (q x)).2 hU).2
  obtain ⟨a, b, -, rfl⟩ :=
    IsFractionRing.div_surjective (A := Γ(C'.frame.X, C'.frame.stableOpen x)) z
  obtain ⟨P, rfl⟩ := hb a
  obtain ⟨Q, rfl⟩ := hb b
  refine ⟨P.map (sectionsToFunctionField _ (q x) (hU.le (C'.frame.mem_stableOpen x))),
    Q.map (sectionsToFunctionField _ (q x) (hU.le (C'.frame.mem_stableOpen x))), ?_⟩
  change _ = pushEval κ ν _ / pushEval κ ν _
  rw [← sectionsToFunctionField_mvEval₂_appLE hκ ν hU.le x (C'.frame.mem_stableOpen x),
    ← sectionsToFunctionField_mvEval₂_appLE hκ ν hU.le x (C'.frame.mem_stableOpen x),
    sectionsToFunctionField_apply, sectionsToFunctionField_apply]
  rfl

end LinkFrame.CubeFrame

end Singularity
