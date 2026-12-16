/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeField
import Singularity.Frames.CubeMaps
import Singularity.Frames.GradedPair
import Singularity.Frames.WallChart

/-!
# The coordinate field and the graded sections of a cube frame with one more variable

This file proves part 2 of item (DS.4b1) of the plan for P2 (item PC.5c.2 of issue #1432). Let `C₀` be a cube frame of the link frame `A` on the variables `S`, `C` a cube frame on `T = S ∪ {v}` with `v ∉ S`, and `q : X_T ⟶ X_S` a map of cube frames (`Restricts`), with the map `κ : K_S → K_T` of function fields. Then `X_T` is the affine line over `X_S` with the coordinate `t_v`, and the function field `K_T` is the fraction field of the ring `K_S[T, T⁻¹]` of Laurent polynomials, embedded by `κ` and `T ↦ t_v`. The sections of `X_T` on the torus stable affine open set `U_x` are the image of the stable model: the polynomials in `T` with coefficients in the sections of `X_S` on `U_{q x}`. The model is graded, and so are the preimages of the sections of an invariant ideal.

## The proof

The map `X_T ⟶ 𝔸¹_{X_S}` given by `q` and `t_v` is an isomorphism, with the inverse given by the projection of `𝔸¹` to `X`, the coordinates `t_u` of `X_S` for `u ∈ S` and the coordinate of `𝔸¹` for `v`. So the sections of `X_T` on `U_x = q⁻¹ U_{q x}` are the polynomials in `t_v` over the sections of `X_S` on `U_{q x}`, since `U_{q x}` is affine. In the function field this map is the Laurent map on the stable model. The Laurent map is injective: a Laurent polynomial in its kernel is, after a power of `T` and after clearing the denominators of its coefficients, a polynomial over the sections on `U_{q x}`, whose image in the sections on `U_x` is zero. The sections on `U_x` have `K_T` as fraction field and lie in the image, so `K_T` is the fraction field of `K_S[T, T⁻¹]`.

An element of a weight `(ℓ, a)` of `K_T` is `ι g ∏ t_u^{a_u}`, which is the image of the monomial `c T^{a_v}` with `c = ι g ∏_{u ∈ S} t_u^{a_u}` in `K_S`. If `J` is invariant, the image of a section of `J` on `U_x` is a sum of such homogeneous images of sections of `J`, and by the injectivity of the Laurent map the components of its preimage are the sums of the monomials of each degree, whose images lie in `J`.

## Main definitions

* `Singularity.LinkFrame.CubeFrame.laurentMap κ v`: the map `K_S[T, T⁻¹] → K_T` given by `κ` and `T ↦ t_v`.
* `Singularity.LinkFrame.CubeFrame.stableModel C₀ x₀`: the polynomials in `T` with coefficients in the image of the sections of `X_S` on `U_{x₀}`.

## Main results

* `Singularity.WallQuotient.IsGraded.closure_union`: a graded subring with homogeneous elements adjoined is graded.
* `Singularity.LinkFrame.CubeFrame.coordGerm_ne_zero`: the coordinate `t_v` is not zero in the function field.
* `Singularity.LinkFrame.CubeFrame.Restricts.isIso_homOfVector`: `X_T` is the affine line over `X_S`.
* `Singularity.LinkFrame.CubeFrame.isGraded_stableModel`: the stable model is graded.
* `Singularity.LinkFrame.CubeFrame.Restricts.range_sectionsToFunctionField`: the sections of `X_T` on `U_x` are the image of the stable model at `q x`.
* `Singularity.LinkFrame.CubeFrame.Restricts.injective_laurentMap`, `Singularity.LinkFrame.CubeFrame.Restricts.isFractionRing_laurentMap`: `K_T` is the fraction field of `K_S[T, T⁻¹]`.
* `Singularity.LinkFrame.CubeFrame.Restricts.isGraded_preimage`: the preimage of the sections of an invariant ideal is graded.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial

universe u

namespace Singularity

namespace WallQuotient

open LaurentPolynomial

variable {F : Type*} [Field F]

/-- The homogeneous component of degree `n`, as an additive map. -/
noncomputable def componentHom (n : ℤ) : F[T;T⁻¹] →+ F[T;T⁻¹] :=
  (AddMonoidHom.mulRight (T n)).comp ((C : F →+* F[T;T⁻¹]).toAddMonoidHom.comp (coeffHom n))

theorem componentHom_apply (n : ℤ) (f : F[T;T⁻¹]) : componentHom n f = C (f.coeff n) * T n := rfl

/-- The component of degree `n` of a monomial `c T^m` is the monomial if `m = n`, and `0` otherwise. -/
theorem C_coeff_mul_T_C_mul_T (c : F) (m n : ℤ) :
    C ((C c * T m).coeff n) * T n = if m = n then C c * T m else 0 := by
  rw [coeff_C_mul_T]
  split_ifs with h
  · rw [h]
  · rw [map_zero, zero_mul]

/-- A graded subring with homogeneous elements adjoined is graded: the elements whose components lie in the generated subring form a subring, since a product of homogeneous elements is homogeneous. -/
theorem IsGraded.closure_union {D : Subring F[T;T⁻¹]} (hD : IsGraded D) {s : Set F[T;T⁻¹]}
    (hs : ∀ f ∈ s, ∃ c n, f = C c * T n) :
    IsGraded (Subring.closure ((D : Set F[T;T⁻¹]) ∪ s)) := by
  set E := Subring.closure ((D : Set F[T;T⁻¹]) ∪ s)
  have hmon (c : F) (m : ℤ) (h : C c * T m ∈ E) (n : ℤ) : componentHom n (C c * T m) ∈ E := by
    rw [componentHom_apply, C_coeff_mul_T_C_mul_T]
    split_ifs
    exacts [h, zero_mem E]
  have h1 : (1 : F[T;T⁻¹]) = C 1 * T 0 := by rw [map_one, T_zero, one_mul]
  let E' : Subring F[T;T⁻¹] :=
    { carrier := {f | ∀ n, componentHom n f ∈ E}
      zero_mem' := fun n => by rw [map_zero]; exact zero_mem E
      add_mem' := fun {f g} hf hg n => by rw [map_add]; exact add_mem (hf n) (hg n)
      neg_mem' := fun {f} hf n => by rw [map_neg]; exact neg_mem (hf n)
      one_mem' := fun n => by rw [h1]; exact hmon 1 0 (h1 ▸ one_mem E) n
      mul_mem' := fun {f g} hf hg n => by
        rw [← sum_components f, ← sum_components g, Finset.sum_mul_sum, map_sum]
        refine sum_mem fun m _ => ?_
        rw [map_sum]
        refine sum_mem fun m' _ => ?_
        rw [C_mul_T_mul_C_mul_T]
        refine hmon _ _ ?_ n
        rw [← C_mul_T_mul_C_mul_T]
        exact mul_mem (hf m) (hg m') }
  have hle : E ≤ E' := by
    refine Subring.closure_le.2 (Set.union_subset (fun f hf n => ?_) fun f hf n => ?_)
    · exact Subring.subset_closure (Set.mem_union_left _ (hD f hf n))
    · obtain ⟨c, m, rfl⟩ := hs f hf
      exact hmon c m (Subring.subset_closure (Set.mem_union_right _ hf)) n
  exact fun f hf n => hle hf n

end WallQuotient

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}

/-- The coordinate `t_v` is not zero in the function field of `X_T`: its preimage under the isomorphism `X_T ≅ 𝔸(T; X)` is the coordinate of the affine space, which is a variable of the polynomial ring `K[t]` inside the function field of `𝔸(T; X)`. -/
theorem coordGerm_ne_zero (C : A.CubeFrame T) (v : T) :
    (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) :
      C.frame.X.functionField) ≠ 0 := by
  intro h
  have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have h1 : C.coord v = 0 :=
    Scheme.germToFunctionField_injective C.frame.X ⊤ (h.trans (map_zero _).symm)
  have h2 : AffineSpace.coord A.X (⟨v⟩ : ULift.{u} T) = 0 := by
    refine (ConcreteCategory.bijective_of_isIso (C.toAffineSpace.app ⊤)).1 ?_
    change C.toAffineSpace.appTop _ = C.toAffineSpace.appTop _
    rw [toAffineSpace_appTop_coord, h1, map_zero]
  have h3 : affineSpaceVar (ULift.{u} T) A.X ⟨v⟩ = 0 := by
    rw [affineSpaceVar, h2, map_zero]
  refine MvPolynomial.X_ne_zero (R := A.X.functionField) (⟨v⟩ : ULift.{u} T) ?_
  refine injective_eval₂Hom_affineSpaceVar (ULift.{u} T) (X := A.X) ?_
  rw [MvPolynomial.eval₂Hom_X', map_zero, h3]

/-- The map `K_S[T, T⁻¹] → K_T` given by `κ : K_S → K_T` and `T ↦ t_v`. -/
noncomputable def laurentMap {C₀ : A.CubeFrame S} {C : A.CubeFrame T}
    (κ : C₀.frame.X.functionField →+* C.frame.X.functionField) (v : T) :
    C₀.frame.X.functionField[T;T⁻¹] →+* C.frame.X.functionField :=
  LaurentPolynomial.eval₂ κ (Units.mk0 _ (coordGerm_ne_zero C v))

section LaurentMap

variable {C₀ : A.CubeFrame S} {C : A.CubeFrame T}

@[simp]
theorem laurentMap_C (κ : C₀.frame.X.functionField →+* C.frame.X.functionField) (v : T)
    (c : C₀.frame.X.functionField) : laurentMap κ v (LaurentPolynomial.C c) = κ c := by
  rw [laurentMap, LaurentPolynomial.eval₂_C]

@[simp]
theorem laurentMap_T (κ : C₀.frame.X.functionField →+* C.frame.X.functionField) (v : T)
    (n : ℤ) : laurentMap κ v (LaurentPolynomial.T n) =
      (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) :
        C.frame.X.functionField) ^ n := by
  rw [laurentMap, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem laurentMap_C_mul_T (κ : C₀.frame.X.functionField →+* C.frame.X.functionField) (v : T)
    (c : C₀.frame.X.functionField) (n : ℤ) :
    laurentMap κ v (LaurentPolynomial.C c * LaurentPolynomial.T n) =
      κ c * (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) :
        C.frame.X.functionField) ^ n := by
  rw [map_mul, laurentMap_C, laurentMap_T]

end LaurentMap

/-- The stable model at `x₀`: the polynomials in `T` with coefficients in the image of the sections of `X_S` on the torus stable affine open set `U_{x₀}`. -/
noncomputable def stableModel (C₀ : A.CubeFrame S) (x₀ : C₀.frame.X) :
    Subring C₀.frame.X.functionField[T;T⁻¹] :=
  (Polynomial.toLaurent.comp (Polynomial.mapRingHom (sectionsToFunctionField
    (C₀.frame.stableOpen x₀ : C₀.frame.X.Opens) x₀ (C₀.frame.mem_stableOpen x₀)))).range

theorem mem_stableModel {C₀ : A.CubeFrame S} {x₀ : C₀.frame.X}
    {f : C₀.frame.X.functionField[T;T⁻¹]} :
    f ∈ stableModel C₀ x₀ ↔ ∃ P : Polynomial Γ(C₀.frame.X, C₀.frame.stableOpen x₀),
      Polynomial.toLaurent (P.map (sectionsToFunctionField
        (C₀.frame.stableOpen x₀ : C₀.frame.X.Opens) x₀ (C₀.frame.mem_stableOpen x₀))) = f :=
  RingHom.mem_range

/-- The stable model is graded: the component of degree `n` of the image of a polynomial is the image of its monomial of degree `n`. -/
theorem isGraded_stableModel (C₀ : A.CubeFrame S) (x₀ : C₀.frame.X) :
    WallQuotient.IsGraded (stableModel C₀ x₀) := by
  rintro _ ⟨P, rfl⟩ n
  induction P using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, ← WallQuotient.coeffHom_apply, map_add, map_add, add_mul]
    exact add_mem hp hr
  | monomial m b =>
    have h : (Polynomial.toLaurent.comp (Polynomial.mapRingHom (sectionsToFunctionField
        (C₀.frame.stableOpen x₀ : C₀.frame.X.Opens) x₀ (C₀.frame.mem_stableOpen x₀))))
          (Polynomial.monomial m b) =
        LaurentPolynomial.C (sectionsToFunctionField
          (C₀.frame.stableOpen x₀ : C₀.frame.X.Opens) x₀ (C₀.frame.mem_stableOpen x₀) b) *
          LaurentPolynomial.T m := by
      rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
        Polynomial.toLaurent_C_mul_T]
    rw [h, WallQuotient.C_coeff_mul_T_C_mul_T]
    split_ifs
    · exact h ▸ ⟨Polynomial.monomial m b, rfl⟩
    · exact zero_mem _

variable {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

/-- The torus stable affine open set `U_x` of `X_T` is the preimage under `q` of the torus stable affine open set `U_{q x}` of `X_S`. -/
theorem Restricts.stableOpen_eq (hq : C.Restricts C₀ q) (x : C.frame.X) :
    (C.frame.stableOpen x : C.frame.X.Opens) =
      q ⁻¹ᵁ (C₀.frame.stableOpen (q x) : C₀.frame.X.Opens) := by
  obtain ⟨-, hproj, -⟩ := hq
  rw [C.stableOpen_eq, C₀.stableOpen_eq, ← hproj]
  rfl

/-- `T` is `S` with the variable `v` added, so a product over `T` is the factor at `v` times the product over `S`. -/
theorem prod_eq_mul_prod_of_insert {M : Type*} [CommMonoid M] (hST : S ⊆ T) {v : T}
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S) (F : T → M) :
    ∏ u, F u = F v * ∏ w : S, F ⟨w, hST w.2⟩ := by
  classical
  let G : Patching.Var → M := fun u => if h : u ∈ T then F ⟨u, h⟩ else 1
  have h1 : ∏ u, F u = ∏ u ∈ T, G u := by
    rw [← Finset.prod_coe_sort T G]
    exact Finset.prod_congr rfl fun u _ => by simp [G]
  have h2 : ∏ w : S, F ⟨w, hST w.2⟩ = ∏ w ∈ S, G w := by
    rw [← Finset.prod_coe_sort S G]
    exact Finset.prod_congr rfl fun w _ => by simp [G, hST w.2]
  have h3 : ∏ u ∈ T, G u = ∏ u ∈ insert (v : Patching.Var) S, G u :=
    congrArg (fun s => Finset.prod s G) hT
  rw [h1, h2, h3, Finset.prod_insert hv]
  congr 1
  simp [G]

/-- `X_T` is the affine line over `X_S` with the coordinate `t_v`: the inverse of the map given by `q` and `t_v` is given by the projection of the affine line to `X`, the coordinates `t_u` of `X_S` for `u ∈ S` and the coordinate of the affine line for `v`. -/
theorem Restricts.isIso_homOfVector (hq : C.Restricts C₀ q) {v : T}
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S) :
    IsIso (AffineSpace.homOfVector q fun _ : PUnit.{u + 1} => C.coord v) := by
  obtain ⟨hST, hproj, hc, -⟩ := hq
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t : T → Γ(𝔸(PUnit.{u + 1}; C₀.frame.X), ⊤),
      (∀ (w : T) (hw : (w : Patching.Var) ∈ S),
        t w = (𝔸(PUnit.{u + 1}; C₀.frame.X) ↘ C₀.frame.X).appTop (C₀.coord ⟨w, hw⟩)) ∧
        t v = AffineSpace.coord C₀.frame.X PUnit.unit := by
    classical
    exact ⟨fun w => if hw : (w : Patching.Var) ∈ S then
      (𝔸(PUnit.{u + 1}; C₀.frame.X) ↘ C₀.frame.X).appTop (C₀.coord ⟨w, hw⟩) else
        AffineSpace.coord C₀.frame.X PUnit.unit, fun w hw => by simp [hw], by simp [hv]⟩
  obtain ⟨ψ, hψ₁, hψ₂⟩ : ∃ ψ : 𝔸(PUnit.{u + 1}; C₀.frame.X) ⟶ C.frame.X,
      ψ ≫ C.proj = (𝔸(PUnit.{u + 1}; C₀.frame.X) ↘ C₀.frame.X) ≫ C₀.proj ∧
        ∀ w, ψ.appTop (C.coord w) = t w :=
    ⟨C.lift _ t, C.lift_proj _ t, C.lift_appTop_coord _ t⟩
  have hψq : ψ ≫ q = 𝔸(PUnit.{u + 1}; C₀.frame.X) ↘ C₀.frame.X := by
    refine C₀.hom_ext ?_ fun w => ?_
    · rw [Category.assoc, hproj, hψ₁]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hc, hψ₂, ht₁]
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · refine C.hom_ext ?_ fun w => ?_
    · rw [Category.assoc, hψ₁, ← Category.assoc, AffineSpace.homOfVector_over, hproj,
        Category.id_comp]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hψ₂, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
      by_cases hw : (w : Patching.Var) ∈ S
      · rw [ht₁ w hw, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          AffineSpace.homOfVector_over, hc]
      · obtain rfl : w = v := Subtype.ext
          ((Finset.mem_insert.1 ((Finset.ext_iff.1 hT w).1 w.2)).resolve_right hw)
        rw [ht₂, AffineSpace.homOfVector_appTop_coord]
  · refine AffineSpace.hom_ext ?_ fun i => ?_
    · rw [Category.assoc, AffineSpace.homOfVector_over, hψq, Category.id_comp]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
        hψ₂, ht₂, Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- On the preimage `U = q⁻¹ U₀` of an affine open set `U₀` of `X_S`, the sections of `X_T` are the polynomials in `t_v` over the sections of `X_S` on `U₀`. -/
theorem Restricts.bijective_eval₂_appLE (hq : C.Restricts C₀ q) {v : T}
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {U₀ : C₀.frame.X.Opens} (hU₀ : IsAffineOpen U₀) {U : C.frame.X.Opens} (hU : U = q ⁻¹ᵁ U₀) :
    Function.Bijective (Polynomial.eval₂RingHom (q.appLE U₀ U hU.le).hom
      (C.frame.X.presheaf.map (homOfLE le_top).op (C.coord v))) := by
  have hiso := hq.isIso_homOfVector hv hT
  have hφ := AffineSpace.homOfVector_over q fun _ : PUnit.{u + 1} => C.coord v
  have hφc := AffineSpace.homOfVector_appTop_coord q fun _ : PUnit.{u + 1} => C.coord v
  generalize AffineSpace.homOfVector q (fun _ : PUnit.{u + 1} => C.coord v) = φ at hiso hφ hφc
  subst hU
  have h₂ : φ ⁻¹ᵁ ((𝔸(PUnit.{u + 1}; C₀.frame.X) ↘ C₀.frame.X) ⁻¹ᵁ U₀) = q ⁻¹ᵁ U₀ := by
    rw [← Scheme.Hom.comp_preimage, hφ]
  have he : q ⁻¹ᵁ U₀ ≤ φ ⁻¹ᵁ ((𝔸(PUnit.{u + 1}; C₀.frame.X) ↘ C₀.frame.X) ⁻¹ᵁ U₀) := h₂.ge
  have hψ : Function.Bijective
      (φ.appLE ((𝔸(PUnit.{u + 1}; C₀.frame.X) ↘ C₀.frame.X) ⁻¹ᵁ U₀) (q ⁻¹ᵁ U₀) he).hom := by
    refine (Scheme.Hom.appLE_congr φ le_rfl rfl h₂ (fun f => Function.Bijective f.hom)).1 ?_
    rw [Scheme.Hom.appLE_eq_app]
    exact ConcreteCategory.bijective_of_isIso _
  have key : ∀ (f g : C.frame.X ⟶ C₀.frame.X) (_ : f = g) e₁ e₂,
      f.appLE U₀ (q ⁻¹ᵁ U₀) e₁ = g.appLE U₀ (q ⁻¹ᵁ U₀) e₂ := by
    rintro f _ rfl _ _
    rfl
  have hcomp : (φ.appLE ((𝔸(PUnit.{u + 1}; C₀.frame.X) ↘ C₀.frame.X) ⁻¹ᵁ U₀) (q ⁻¹ᵁ U₀)
      he).hom.comp (affineSpaceSections PUnit.{u + 1} U₀) =
        MvPolynomial.eval₂Hom (q.appLE U₀ (q ⁻¹ᵁ U₀) le_rfl).hom
          (fun _ => C.frame.X.presheaf.map (homOfLE le_top).op (C.coord v)) := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · simp only [affineSpaceSections, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.eval₂Hom_C]
      rw [← CommRingCat.comp_apply]
      exact congrArg (fun ψ => ψ.hom b) ((Scheme.Hom.comp_appLE φ
        (𝔸(PUnit.{u + 1}; C₀.frame.X) ↘ C₀.frame.X) U₀ (q ⁻¹ᵁ U₀) he).symm.trans
          (key _ _ hφ _ _))
    · simp only [affineSpaceSections, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.eval₂Hom_X']
      rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE, CommRingCat.comp_apply]
      exact congrArg _ (hφc i)
  have hE : Polynomial.eval₂RingHom (q.appLE U₀ (q ⁻¹ᵁ U₀) le_rfl).hom
      (C.frame.X.presheaf.map (homOfLE le_top).op (C.coord v)) =
        (MvPolynomial.eval₂Hom (q.appLE U₀ (q ⁻¹ᵁ U₀) le_rfl).hom
          (fun _ : PUnit.{u + 1} => C.frame.X.presheaf.map (homOfLE le_top).op (C.coord v))).comp
            (MvPolynomial.uniqueAlgEquiv Γ(C₀.frame.X, U₀) PUnit.{u + 1}).symm.toAlgHom.toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [MvPolynomial.uniqueAlgEquiv_symm_apply]
    · simp [MvPolynomial.uniqueAlgEquiv_symm_apply]
  rw [hE, ← hcomp]
  exact hψ.comp ((bijective_affineSpaceSections PUnit.{u + 1} U₀ hU₀).comp
    (MvPolynomial.uniqueAlgEquiv Γ(C₀.frame.X, U₀) PUnit.{u + 1}).symm.bijective)

/-- In the function fields, the polynomial `P(t_v)` over the sections on `U₀` is the Laurent map of the image of `P`. -/
theorem sectionsToFunctionField_eval₂_appLE
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (v : T) {U₀ : C₀.frame.X.Opens} {U : C.frame.X.Opens} (e : U ≤ q ⁻¹ᵁ U₀) (x : C.frame.X)
    (hx : x ∈ U) (P : Polynomial Γ(C₀.frame.X, U₀)) :
    sectionsToFunctionField U x hx (P.eval₂ (q.appLE U₀ U e).hom
      (C.frame.X.presheaf.map (homOfLE le_top).op (C.coord v))) =
        laurentMap κ v (Polynomial.toLaurent (P.map (sectionsToFunctionField U₀ (q x) (e hx)))) := by
  have h := Polynomial.ringHom_ext
    (f := (sectionsToFunctionField U x hx).comp (Polynomial.eval₂RingHom (q.appLE U₀ U e).hom
      (C.frame.X.presheaf.map (homOfLE le_top).op (C.coord v))))
    (g := (laurentMap κ v).comp (Polynomial.toLaurent.comp
      (Polynomial.mapRingHom (sectionsToFunctionField U₀ (q x) (e hx))))) (fun a => ?_) ?_
  · exact DFunLike.congr_fun h P
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.toLaurent_C, laurentMap_C]
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [show C.frame.X.presheaf.germ U x hx ((q.appLE U₀ U e).hom a) =
        (q.stalkMap x).hom (C₀.frame.X.presheaf.germ U₀ (q x) (e hx) a) from
      (C.frame.X.presheaf.germ_res_apply (homOfLE e) x hx _).trans
        (Scheme.Hom.germ_stalkMap_apply q _ x (e hx) a).symm]
    exact (DFunLike.congr_fun (hκ x) _).symm
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.toLaurent_X, laurentMap_T, zpow_one]
    simp only [sectionsToFunctionField, RingHom.comp_apply]
    rw [TopCat.Presheaf.germ_res_apply]
    have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨x, trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ _ _

/-- The map from the sections on the torus stable affine open set `U_x` to the function field is injective. -/
theorem injective_sectionsToFunctionField_stableOpen (B : LinkFrame.{u} k) (x : B.X) :
    Function.Injective (sectionsToFunctionField (B.stableOpen x : B.X.Opens) x
      (B.mem_stableOpen x)) := by
  have : Nonempty (B.stableOpen x : B.X.Opens) := ⟨⟨x, B.mem_stableOpen x⟩⟩
  intro a b h
  rw [sectionsToFunctionField_apply, sectionsToFunctionField_apply] at h
  exact Scheme.germToFunctionField_injective _ _ h

/-- The sections of `X_T` on `U_x` are the image of the stable model at `q x` under the Laurent map. -/
theorem Restricts.range_sectionsToFunctionField (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (x : C.frame.X) :
    (sectionsToFunctionField (C.frame.stableOpen x : C.frame.X.Opens) x
      (C.frame.mem_stableOpen x)).range = (stableModel C₀ (q x)).map (laurentMap κ v) := by
  have hU := hq.stableOpen_eq x
  have hb := hq.bijective_eval₂_appLE hv hT (C₀.frame.stableOpen (q x)).2 hU
  ext y
  rw [RingHom.mem_range, Subring.mem_map]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨P, rfl⟩ := hb.2 r
    exact ⟨_, ⟨P, rfl⟩,
      (sectionsToFunctionField_eval₂_appLE hκ v hU.le x (C.frame.mem_stableOpen x) P).symm⟩
  · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
    exact ⟨_, sectionsToFunctionField_eval₂_appLE hκ v hU.le x (C.frame.mem_stableOpen x) P⟩

/-- The Laurent map `K_S[T, T⁻¹] → K_T` is injective: after a power of `T` and after clearing the denominators of the coefficients, an element of its kernel is a polynomial over the sections of `X_S` on `U_{q x}` whose image in the sections of `X_T` on `U_x` is zero. -/
theorem Restricts.injective_laurentMap (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S) :
    Function.Injective (laurentMap κ v) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty C.frame.X)
  have hU := hq.stableOpen_eq x
  have hb := hq.bijective_eval₂_appLE hv hT (C₀.frame.stableOpen (q x)).2 hU
  have : Nonempty (C₀.frame.stableOpen (q x) : C₀.frame.X.Opens) :=
    ⟨⟨q x, C₀.frame.mem_stableOpen (q x)⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen C₀.frame.X _ (C₀.frame.stableOpen (q x)).2
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  obtain ⟨b, -, hbP⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors Γ(C₀.frame.X, C₀.frame.stableOpen (q x))) f'
  have hmap : (IsLocalization.integerNormalization
      (nonZeroDivisors Γ(C₀.frame.X, C₀.frame.stableOpen (q x))) f').map
        (sectionsToFunctionField _ (q x) (hU.le (C.frame.mem_stableOpen x))) =
      Polynomial.C (algebraMap Γ(C₀.frame.X, C₀.frame.stableOpen (q x)) _ b) * f' := by
    rw [show sectionsToFunctionField _ (q x) (hU.le (C.frame.mem_stableOpen x)) =
        algebraMap Γ(C₀.frame.X, C₀.frame.stableOpen (q x)) _ from
      RingHom.ext (sectionsToFunctionField_apply _ (q x) _), hbP, Algebra.smul_def,
      Polynomial.algebraMap_apply]
  have hP : IsLocalization.integerNormalization
      (nonZeroDivisors Γ(C₀.frame.X, C₀.frame.stableOpen (q x))) f' = 0 := by
    refine hb.1 ?_
    rw [map_zero]
    refine injective_sectionsToFunctionField_stableOpen C.frame x ?_
    rw [map_zero]
    refine (sectionsToFunctionField_eval₂_appLE hκ v hU.le x (C.frame.mem_stableOpen x) _).trans ?_
    rw [hmap, map_mul, Polynomial.toLaurent_C, hf', map_mul, map_mul, hf, zero_mul, mul_zero]
  have hf'0 : f' = 0 := (IsLocalization.integerNormalization_eq_zero_iff le_rfl f').1 hP
  refine (LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero.1 ?_
  rw [← hf', hf'0, map_zero]

/-- `K_T` is the fraction field of `K_S[T, T⁻¹]` through the Laurent map: `K_T` is the fraction field of the sections of `X_T` on `U_x`, which lie in the image of the Laurent map. -/
theorem Restricts.isFractionRing_laurentMap (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S) :
    letI := (laurentMap κ v).toAlgebra
    IsFractionRing C₀.frame.X.functionField[T;T⁻¹] C.frame.X.functionField := by
  let := (laurentMap κ v).toAlgebra
  have : FaithfulSMul C₀.frame.X.functionField[T;T⁻¹] C.frame.X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (hq.injective_laurentMap hκ hv hT)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty C.frame.X)
  have : Nonempty (C.frame.stableOpen x : C.frame.X.Opens) := ⟨⟨x, C.frame.mem_stableOpen x⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen C.frame.X _ (C.frame.stableOpen x).2
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(C.frame.X, C.frame.stableOpen x)) z
  have hr := hq.range_sectionsToFunctionField hκ hv hT x
  have ha : sectionsToFunctionField _ x (C.frame.mem_stableOpen x) a ∈
      (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).range := ⟨a, rfl⟩
  have hb : sectionsToFunctionField _ x (C.frame.mem_stableOpen x) b ∈
      (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).range := ⟨b, rfl⟩
  rw [hr] at ha hb
  obtain ⟨a', -, ha'⟩ := ha
  obtain ⟨b', -, hb'⟩ := hb
  refine ⟨a', b', ?_⟩
  change _ = laurentMap κ v a' / laurentMap κ v b'
  rw [ha', hb', sectionsToFunctionField_apply, sectionsToFunctionField_apply]

/-- An element of a weight of `K_T` is the image of a monomial `c T^d`: it is `ι g ∏ t_u^{a_u}`, and `c = ι g ∏_{u ∈ S} t_u^{a_u}` in `K_S`, with `d = a_v`. -/
theorem Restricts.exists_laurentMap_of_mem_weight (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {μ : Fin C.frame.rank → ℤ} {y : C.frame.X.functionField} (hy : y ∈ C.frame.weight μ) :
    ∃ c d, laurentMap κ v (LaurentPolynomial.C c * LaurentPolynomial.T d) = y := by
  have hι := hq.comp_ι hκ
  have hcoord := hq.map_coord hκ
  obtain ⟨hST, -⟩ := hq
  rw [← C.weightEquiv.symm_apply_apply μ] at hy
  obtain ⟨g, -, rfl⟩ :=
    (C.mem_weight_iff (C.weightEquiv μ).1 (C.weightEquiv μ).2 y).1 hy
  refine ⟨C₀.ι g * ∏ w : S, (C₀.frame.X.presheaf.germ ⊤ (genericPoint C₀.frame.X) trivial
    (C₀.coord w) : C₀.frame.X.functionField) ^ (C.weightEquiv μ).2 ⟨w, hST w.2⟩,
    (C.weightEquiv μ).2 v, ?_⟩
  have hcoord' (w : S) : κ (C₀.frame.X.presheaf.germ ⊤ (genericPoint C₀.frame.X) trivial
      (C₀.coord w)) = C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial
        (C.coord ⟨w, hST w.2⟩) := hcoord w (hST w.2)
  rw [laurentMap_C_mul_T, map_mul, map_prod, show κ (C₀.ι g) = C.ι g from DFunLike.congr_fun hι g,
    prod_eq_mul_prod_of_insert hST hv hT]
  simp only [map_zpow₀, hcoord']
  ring

/-- If `J` is invariant, the preimage under the Laurent map of the image of the sections of `J` on `U_x` is graded: the image of a section is a sum of images of monomials `c T^d` in the image of `J`, and by the injectivity of the Laurent map the component of degree `n` of the preimage is the sum of the monomials of degree `n`. -/
theorem Restricts.isGraded_preimage (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {J : C.frame.X.IdealSheafData} (hJ : C.frame.IsInvariant J) (x : C.frame.X)
    (f : C₀.frame.X.functionField[T;T⁻¹])
    (hf : laurentMap κ v f ∈ (J.ideal (C.frame.stableOpen x)).toAddSubgroup.map
      (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).toAddMonoidHom) (n : ℤ) :
    laurentMap κ v (LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n) ∈
      (J.ideal (C.frame.stableOpen x)).toAddSubgroup.map
        (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).toAddMonoidHom := by
  have hmon (c : C₀.frame.X.functionField) (d : ℤ)
      (h : laurentMap κ v (LaurentPolynomial.C c * LaurentPolynomial.T d) ∈
        (J.ideal (C.frame.stableOpen x)).toAddSubgroup.map
          (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).toAddMonoidHom) (m : ℤ) :
      laurentMap κ v (LaurentPolynomial.C ((LaurentPolynomial.C c * LaurentPolynomial.T d).coeff m) *
        LaurentPolynomial.T m) ∈ (J.ideal (C.frame.stableOpen x)).toAddSubgroup.map
          (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).toAddMonoidHom := by
    rw [WallQuotient.C_coeff_mul_T_C_mul_T]
    split_ifs
    · exact h
    · rw [map_zero]
      exact zero_mem _
  obtain ⟨g, hg, hgM⟩ : ∃ g, laurentMap κ v g = laurentMap κ v f ∧ ∀ m : ℤ,
      laurentMap κ v (LaurentPolynomial.C (g.coeff m) * LaurentPolynomial.T m) ∈
        (J.ideal (C.frame.stableOpen x)).toAddSubgroup.map
          (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).toAddMonoidHom := by
    refine AddSubgroup.iSup_induction _ (C := fun y => ∃ g, laurentMap κ v g = y ∧ ∀ m : ℤ,
        laurentMap κ v (LaurentPolynomial.C (g.coeff m) * LaurentPolynomial.T m) ∈
          (J.ideal (C.frame.stableOpen x)).toAddSubgroup.map
            (sectionsToFunctionField _ x (C.frame.mem_stableOpen x)).toAddMonoidHom)
      ((hJ x).le hf) ?_ ⟨0, map_zero _, fun m => ?_⟩ ?_
    · rintro μ y ⟨hyM, hyw⟩
      obtain ⟨c, d, rfl⟩ := hq.exists_laurentMap_of_mem_weight hκ hv hT hyw
      exact ⟨_, rfl, hmon c d hyM⟩
    · rw [← WallQuotient.coeffHom_apply, map_zero, map_zero, zero_mul, map_zero]
      exact zero_mem _
    · rintro _ _ ⟨g₁, rfl, h₁⟩ ⟨g₂, rfl, h₂⟩
      refine ⟨g₁ + g₂, map_add _ _ _, fun m => ?_⟩
      rw [← WallQuotient.coeffHom_apply, map_add, map_add, add_mul, map_add]
      exact add_mem (h₁ m) (h₂ m)
  rw [← hq.injective_laurentMap hκ hv hT hg]
  exact hgM n

end LinkFrame.CubeFrame

end Singularity
