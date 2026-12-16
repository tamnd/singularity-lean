/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClassSaturation
import Singularity.Frames.WallStalkModel

/-!
# Wall models and the class zero condition (W0)

This file sets up the condition (W0) of the plan for Statement P(a) (item PC.5c.2 of issue #1432), in the form shared by its producers (DS.4) and (G.4) and its consumer (A'.4e). Let `q : X_T ⟶ X_S` restrict the cube frame `C` on `T = S ∪ {v}` to `C₀` on `S`, let `κ : K_S → K_T` be the map of function fields and let `ρ : Z ⟶ X_T` be a normalized blowup along `Ξ`.

A wall model of the stalk of `Z` at `z` is a graded Noetherian integrally closed subring `D` of `K_S[T, T⁻¹]`, a homogeneous prime `y` of `D` and an isomorphism `e : D_y ≅ 𝒪_{Z,z}` compatible with the Laurent map `T ↦ t_v`. These are the properties of `Restricts.exists_wallModel`, without the generators of the wall quotient. The condition `ClassZeroAt κ v Ξ u` says that at the centre of every point of every normalized blowup along `Ξ` over the rescaled point `û`, every wall model has a homogeneous chart for the cube boundary `π_T = π ∏_{v ∈ T} t_v` all of whose free weights lie in the group `H_y` of weights of homogeneous units.

The wall model is quantified universally, so a consumer applies (W0) to the model it already has. `Restricts.exists_isWallModel` gives a model at the centre of every point over `û` for `u` graded in `t_v`, together with the generators of the wall quotient that `exists_wallStalk` needs.

## Main definitions

* `Singularity.LinkFrame.CubeFrame.IsWallModel`: a wall model of a stalk.
* `Singularity.LinkFrame.CubeFrame.ClassZeroAt`: the condition (W0) at a point of the link.

## Main results

* `Singularity.LinkFrame.CubeFrame.Restricts.exists_isWallModel`: a wall model exists at the centre of every point over `û` when `u` is graded in `t_v`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S}

/-- A wall model of the stalk of `Z` at `z`: `D` is a graded Noetherian integrally closed subring of `K_S[T, T⁻¹]`, `y` is a homogeneous prime of `D` and `e : D_y ≅ 𝒪_{Z,z}` is compatible with the Laurent map `T ↦ t_v`. -/
structure IsWallModel (κ : C₀.frame.X.functionField →+* C.frame.X.functionField) (v : T)
    {Z : Scheme.{u}} (ρ : Z ⟶ C.frame.X) (z : Z) (D : Subring C₀.frame.X.functionField[T;T⁻¹])
    (y : Ideal D) [y.IsPrime] (e : Localization.AtPrime y ≃+* Z.presheaf.stalk z) : Prop where
  isGraded : WallQuotient.IsGraded D
  isNoetherianRing : IsNoetherianRing D
  mem_of_isIntegral : ∀ d : C₀.frame.X.functionField[T;T⁻¹], IsIntegral D d → d ∈ D
  isHomogeneousPrime : WallQuotient.IsHomogeneousPrime D y
  map_germ : ∀ (d : D) (U : C.frame.X.Opens) (hU : ρ z ∈ U) (f : Γ(C.frame.X, U)),
    laurentMap κ v d = sectionsToFunctionField U (ρ z) hU f →
      e (algebraMap D _ d) = ρ.stalkMap z (C.frame.X.presheaf.germ U (ρ z) hU f)
  laurentMap_mk' : ∀ (a : D) (s : y.primeCompl) (g : C.frame.X.presheaf.stalk (ρ z)),
    e (IsLocalization.mk' _ a s) = ρ.stalkMap z g →
      laurentMap κ v a = algebraMap _ C.frame.X.functionField g * laurentMap κ v (s : D)

/-- **The condition (W0)** at a point `u` of the link: on every normalized blowup `ρ : Z ⟶ X_T` along `Ξ`, at the centre of every point of `Z` over `û`, every wall model `D_y` has a homogeneous chart for the cube boundary `π_T` all of whose free weights lie in `H_y`. -/
def ClassZeroAt (κ : C₀.frame.X.functionField →+* C.frame.X.functionField) (v : T)
    (Ξ : C.frame.X.IdealSheafData) (u : C.frame.Link) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ ⦃ρ : Z ⟶ C.frame.X⦄, IsNormalizedBlowup ρ Ξ →
    ∀ w' : BethPoint Z, w'.LiesOver ρ (C.rescale u) →
      ∀ (D : Subring C₀.frame.X.functionField[T;T⁻¹]) (y : Ideal D) [y.IsPrime]
        (e : Localization.AtPrime y ≃+* Z.presheaf.stalk w'.centre),
        IsWallModel κ v ρ w'.centre D y e →
        ∃ Ch : WallQuotient.HomChart D y ((pullbackIdealAt ρ C.cubeBoundary w'.centre).comap e),
          ∀ i, Ch.dz i ∈ WallQuotient.unitDegrees D y

variable {q : C.frame.X ⟶ C₀.frame.X} {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

/-- **Wall models exist.** Under the hypotheses of `Restricts.exists_wallModel`, if `u` is graded in `t_v`, the stalk at the centre of every point of `Z` over `û` has a wall model, and `D` contains the generators of the wall quotient and is integral over them. -/
theorem Restricts.exists_isWallModel (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {Ξ : C.frame.X.IdealSheafData} (hΞ : C.frame.IsStable Ξ) {K : ℕ}
    (hK : ∀ n, coeffIdeal q (C.coord v) Ξ n ≤ coeffIdeal q (C.coord v) Ξ K)
    {Z : Scheme.{u}} {ρ : Z ⟶ C.frame.X} (hρ : IsNormalizedBlowup ρ Ξ) {u : C.frame.Link}
    (hu : C.IsCoordGraded C₀ q v u) (w' : BethPoint Z) (hw' : w'.LiesOver ρ (C.rescale u)) :
    ∃ (D : Subring C₀.frame.X.functionField[T;T⁻¹]) (y : Ideal D) (_ : y.IsPrime)
      (e : Localization.AtPrime y ≃+* Z.presheaf.stalk w'.centre),
      IsWallModel κ v ρ w'.centre D y e ∧
      ∃ (ξ : Γ(C₀.frame.X, C₀.frame.stableOpen (q (ρ w'.centre)))) (i0 : ℕ), i0 ≤ K ∧
        ξ ∈ (coeffIdeal q (C.coord v) Ξ i0).ideal (C₀.frame.stableOpen (q (ρ w'.centre))) ∧
        sectionsToFunctionField _ (q (ρ w'.centre)) (C₀.frame.mem_stableOpen _) ξ ≠ 0 ∧
        letI := (sectionsToFunctionField _ (q (ρ w'.centre)) (C₀.frame.mem_stableOpen _)).toAlgebra
        ∀ W : WallQuotient.WallData Γ(C₀.frame.X, C₀.frame.stableOpen (q (ρ w'.centre))),
          W.Ξ = (fun i => (coeffIdeal q (C.coord v) Ξ i).ideal
            (C₀.frame.stableOpen (q (ρ w'.centre)))) →
          W.K = K → W.i0 = i0 → W.ξ = ξ →
          W.gens C₀.frame.X.functionField ⊆ D ∧
            ∀ d ∈ D, IsIntegral (Subring.closure (W.gens C₀.frame.X.functionField)) d := by
  obtain ⟨D, y, hy, hD, hDN, hDi, hW, e, he, he', hhom⟩ :=
    hq.exists_wallModel hκ hv hT hΞ hK hρ w'.centre
  exact ⟨D, y, hy, e, ⟨hD, hDN, hDi, hhom u hu w' hw' rfl, he, he'⟩, hW⟩

end LinkFrame.CubeFrame

end Singularity
