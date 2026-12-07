/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.Transitivity
import Singularity.Statements.CubeFrame

/-!
# Restriction of link points to a smaller cube

This file proves the norm part of Proposition 11.3.2(2) of Volume 10 of the handbook. Let `S ⊆ T` be finite sets of variables and `q : X_T ⟶ X_S` a map of cube frames of a link frame `A`. A point `u` of the link of `A_T` restricts to a point `p_{ST}(u)` of the link of `A_S`, which lies in the cube `L_S` when `u` lies in `L_T`, and `|J 𝒪_{X_T}|_u = |J|_{p_{ST}(u)}` for every ideal sheaf `J` on `X_S`.

## The proof

The restriction of a point `w` of `Y^beth` along `f : Y ⟶ X` has the centre `f(c)`, where `c` is the centre of `w`, and the seminorm `g ↦ |f^* g|_w` on the local ring at `f(c)` (the functoriality paragraph after Proposition 7.1.5). It is a point of `X^beth` because the map of local rings is local, and `w` lies over it. So `|J 𝒪_Y|_w` is the value of `J` at the restriction (`BethPoint.LiesOver.norm_pullbackIdealAt`, Proposition 7.1.6). The boundary of `A_T` is the pullback of the boundary of `A` along `X_T ⟶ X`, which factors through `q`, so it is the pullback of the boundary of `A_S` along `q`. Hence the restriction of `u` has `|π|` equal to `e^(-1)`, and it is a point of the link of `A_S`. The map `q` pulls back `t_v` to `t_v` for `v ∈ S`, so `|t_v|` is the same at `u` and at its restriction, and the cube `L_T` maps into `L_S`.

## Main definitions

* `BethPoint.comap f w`: the restriction of the point `w` of `Y^beth` along `f : Y ⟶ X`.
* `LinkFrame.CubeFrame.restrictLink hq u`: the point `p_{ST}(u)` of the link of `A_S`.

## Main results

* `BethPoint.liesOver_comap`: `w` lies over its restriction.
* `pullbackIdealAt_comp`: the inverse image along `f ≫ g` is the inverse image along `g`, then along `f`.
* `LinkFrame.CubeFrame.Restricts.stalkIdeal_boundary`: the boundary of `A_T` is the pullback of the boundary of `A_S`.
* `LinkFrame.CubeFrame.Restricts.support_subset`: `J 𝒪_{X_T}` has its support in the boundary of `A_T` if `J` has its support in the boundary of `A_S`.
* `LinkFrame.CubeFrame.coordNorm_restrictLink`, `LinkFrame.CubeFrame.restrictLink_mem_cubeLink`: `|t_v|` is preserved and `p_{ST}` maps `L_T` into `L_S`.
* `LinkFrame.CubeFrame.idealNorm_restrictLink`: `|J 𝒪_{X_T}|_u = |J|_{p_{ST}(u)}`, the norm part of Proposition 11.3.2(2).
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

namespace BethPoint

variable {X Y Z : Scheme.{u}}

/-- The restriction of the point `w` of `Y^beth` along `f : Y ⟶ X` (the functoriality paragraph after Proposition 7.1.5): the centre is the image `f(c)` of the centre `c` of `w`, and the seminorm is `g ↦ |f^* g|_w` on the local ring at `f(c)`. It is smaller than `1` on the maximal ideal because the map of local rings is local. -/
noncomputable def comap (f : Y ⟶ X) (w : BethPoint Y) : BethPoint X where
  centre := f w.centre
  seminorm :=
    { toFun := fun g => w.seminorm ((f.stalkMap w.centre).hom g)
      map_zero' := by simp
      add_le' := fun g h => by simpa only [map_add] using map_add_le_add w.seminorm _ _
      neg' := fun g => by simp
      map_one' := by simp
      map_mul' := fun g h => by simp }
  le_one _ := w.le_one _
  lt_one g hg := w.lt_one _ ((mem_maximalIdeal _).2 fun hu =>
    (mem_maximalIdeal _).1 hg (isUnit_of_map_unit _ _ hu))

/-- The point `w` lies over its restriction along `f`. -/
theorem liesOver_comap (f : Y ⟶ X) (w : BethPoint Y) : w.LiesOver f (w.comap f) :=
  ⟨rfl, fun U hU s => congrArg w.seminorm (Scheme.Hom.germ_stalkMap_apply f U w.centre hU s).symm⟩

end BethPoint

/-- The inverse image of `J` along `f ≫ g` at `z` is the inverse image along `f` of the inverse image along `g` at `f(z)`. -/
theorem pullbackIdealAt_comp {X Y Z : Scheme.{u}} (f : Z ⟶ Y) (g : Y ⟶ X) (J : X.IdealSheafData)
    (z : Z) : pullbackIdealAt (f ≫ g) J z = (pullbackIdealAt g J (f z)).map (f.stalkMap z).hom := by
  rw [pullbackIdealAt, pullbackIdealAt, Ideal.map_map, Scheme.Hom.stalkMap_comp]
  rfl

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C' : A.CubeFrame T} {C : A.CubeFrame S} {q : C'.frame.X ⟶ C.frame.X}

/-- The boundary of `A_T` is the pullback along `q` of the boundary of `A_S`: both are pullbacks of the boundary of `A`, and the projection of `X_T` factors through `q`. -/
theorem Restricts.stalkIdeal_boundary (hq : C'.Restricts C q) (z : C'.frame.X) :
    stalkIdeal C'.frame.boundary z = pullbackIdealAt q C.frame.boundary z := by
  obtain ⟨-, hproj, -⟩ := hq
  rw [C'.stalkIdeal_boundary, ← hproj, pullbackIdealAt_comp, ← C.stalkIdeal_boundary]
  rfl

/-- The support of `J 𝒪_{X_T}` lies in the support of the boundary of `A_T` if the support of `J` lies in the support of the boundary of `A_S`, as in the definition of a stable ideal: at a point of `X_T` outside the boundary the stalk of the boundary of `A_S` below it is the unit ideal, and so is that of `J`. -/
theorem Restricts.support_subset (hq : C'.Restricts C q) {J : C.frame.X.IdealSheafData}
    {J' : C'.frame.X.IdealSheafData} (hJ' : ∀ z, stalkIdeal J' z = pullbackIdealAt q J z)
    (hJ : (J.support : Set C.frame.X) ⊆ C.frame.boundary.support) :
    (J'.support : Set C'.frame.X) ⊆ C'.frame.boundary.support := fun z hz => by
  rw [SetLike.mem_coe, ← stalkIdeal_ne_top_iff, hJ'] at hz
  rw [SetLike.mem_coe, ← stalkIdeal_ne_top_iff, hq.stalkIdeal_boundary]
  have hJz : stalkIdeal J (q z) ≠ ⊤ := fun h => hz (by rw [pullbackIdealAt, h, Ideal.map_top])
  have hB := stalkIdeal_ne_top_iff.2 (hJ (stalkIdeal_ne_top_iff.1 hJz))
  exact ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    ((Ideal.map_mono (le_maximalIdeal hB)).trans (map_maximalIdeal_le _))

/-- The point `p_{ST}(u)` of the link of `A_S`: the restriction of the point `u` of the link of `A_T` along `q` (Definition 11.1.7). -/
noncomputable def restrictLink (hq : C'.Restricts C q) (u : C'.frame.Link) : C.frame.Link where
  toBethPoint := u.toBethPoint.comap q
  idealNorm_boundary := by
    rw [← (u.toBethPoint.liesOver_comap q).norm_pullbackIdealAt, ← hq.stalkIdeal_boundary]
    exact u.idealNorm_boundary

/-- The value of `J 𝒪_{X_T}` at `u` is the value of `J` at `p_{ST}(u)`, the norm part of Proposition 11.3.2(2). The ideal sheaf `J'` on `X_T` is any ideal sheaf with the stalks of `J 𝒪_{X_T}`. -/
theorem idealNorm_restrictLink (hq : C'.Restricts C q) (u : C'.frame.Link)
    {J : C.frame.X.IdealSheafData} {J' : C'.frame.X.IdealSheafData}
    (hJ' : ∀ z, stalkIdeal J' z = pullbackIdealAt q J z) :
    u.idealNorm J' = (restrictLink hq u).idealNorm J := by
  rw [BethPoint.idealNorm, hJ']
  exact (u.toBethPoint.liesOver_comap q).norm_pullbackIdealAt J

/-- The value `|t_v|` is the same at `u` and at `p_{ST}(u)` for `v ∈ S`, since `q` pulls back `t_v` to `t_v`. -/
theorem coordNorm_restrictLink (hq : C'.Restricts C q) (u : C'.frame.Link) (v : S)
    (hv : (v : Patching.Var) ∈ T) :
    C.coordNorm v (restrictLink hq u) = C'.coordNorm ⟨v, hv⟩ u := by
  obtain ⟨-, -, hc⟩ := hq
  rw [coordNorm, coordNorm, ← hc v]
  exact congrArg u.seminorm (Scheme.Hom.germ_stalkMap_apply q ⊤ u.centre trivial (C.coord v))

/-- The map `p_{ST}` maps the cube `L_T` into the cube `L_S`. -/
theorem restrictLink_mem_cubeLink (hq : C'.Restricts C q) {u : C'.frame.Link}
    (hu : u ∈ C'.cubeLink) : restrictLink hq u ∈ C.cubeLink := fun v => by
  obtain ⟨h, -⟩ := id hq
  rw [coordNorm_restrictLink hq u v (h v.2)]
  exact hu ⟨v, h v.2⟩

end CubeFrame

end LinkFrame

end Singularity
