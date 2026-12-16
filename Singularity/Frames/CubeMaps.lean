/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Restrict

/-!
# The maps between cube frames

Let `A` be a link frame and `S ⊆ T` finite sets of variables. Definition 11.1.7 of Volume 10 of the handbook builds the cube frames `A_S` on `X_S = X × 𝔸^S`, and the map `p_{TS} : L_T → L_S` from the projection `X_T → X_S`. This file builds that projection for any two cube frames `C_T` and `C_S` of `A`: it is the map `q_{ST} : X_T ⟶ X_S` over `X` that pulls back each coordinate `t_v`, `v ∈ S`, of `X_S` to the coordinate `t_v` of `X_T`. It proves that `q_{ST}` is a map of cube frames in the sense of `LinkFrame.CubeFrame.Restricts`, that the maps compose, and that the induced maps of links are continuous and compose.

## The proof

A cube frame `C` identifies `X_S` with `𝔸(S; X)` by the projection and the coordinates. So a map `Z ⟶ X_S` is the same as a map `Z ⟶ X` and a family of global sections of `Z` indexed by `S` (`LinkFrame.CubeFrame.lift`), and two maps to `X_S` agree if they agree after the projection and on the coordinates (`LinkFrame.CubeFrame.hom_ext`). The map `q_{ST}` is the lift of the projection of `X_T` and its coordinates `t_v`, `v ∈ S`. It has a section: the lift of the projection of `X_S`, the coordinates `t_v` for `v ∈ S` and `0` for `v ∈ T \ S`. So `q_{ST}` is surjective, and it maps the generic point `η_T` of `X_T` to a point whose closure is `X_S`, so `q_{ST}(η_T)` specializes to every point, in particular to the generic point `η_S`. The map `κ : K_S → K_T` of function fields is the map of stalks along `q_{ST}` at `η_T`, after the specialization map of `X_S` from `η_S` to `q_{ST}(η_T)`. It extends the maps of stalks along `q_{ST}` at every point `z`, since specialization maps commute with the maps of stalks.

The maps of links are the restrictions of points along `q_{ST}` (`LinkFrame.CubeFrame.restrictLink`). The value of `J` at the restriction of `u` is the value of the pullback `J 𝒪_{X_T}` at `u`, so the restriction is continuous for the topology of the link, which is induced by the norms of the ideal sheaves. Restriction along the identity is the identity and restriction along a composite is the composite of the restrictions, because a point of `Y^beth` lies over exactly one point of `X^beth`.

## Main definitions

* `LinkFrame.CubeFrame.lift`: the map to `X_S` with a given projection to `X` and given coordinates.
* `LinkFrame.CubeFrame.restrictMap`: the projection `q_{ST} : X_T ⟶ X_S` of cube frames.

## Main results

* `LinkFrame.CubeFrame.hom_ext`: maps to `X_S` are determined by the projection and the coordinates.
* `LinkFrame.CubeFrame.restrictMap_self`, `LinkFrame.CubeFrame.restrictMap_comp`: `q_{SS} = id` and `q_{ST} ≫ q_{RS} = q_{RT}`.
* `LinkFrame.CubeFrame.restricts_restrictMap`: `q_{ST}` is a map of cube frames.
* `LinkFrame.CubeFrame.continuous_restrictLink`: the map of links is continuous.
* `LinkFrame.CubeFrame.restrictLink_self`, `LinkFrame.CubeFrame.restrictLink_restrictLink`: the maps of links compose.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace BethPoint

variable {X Y Z : Scheme.{u}}

/-- Every point lies over itself along the identity. -/
theorem liesOver_id (w : BethPoint X) : w.LiesOver (𝟙 X) w :=
  ⟨rfl, fun _ _ _ => rfl⟩

/-- Restriction along the identity is the identity. -/
theorem comap_id (w : BethPoint X) : w.comap (𝟙 X) = w :=
  (liesOver_id w).eq_comap.symm

/-- Restriction along `g ≫ f` is restriction along `g`, then along `f`. -/
theorem comap_comp (g : Z ⟶ Y) (f : Y ⟶ X) (w : BethPoint Z) :
    w.comap (g ≫ f) = (w.comap g).comap f := by
  refine ((show w.LiesOver (g ≫ f) ((w.comap g).comap f) from
    ⟨rfl, fun U hU s => congrArg w.seminorm ?_⟩).eq_comap).symm
  have := Scheme.Hom.germ_stalkMap_apply (g ≫ f) U w.centre hU s
  rw [Scheme.Hom.stalkMap_comp] at this
  exact this.symm

end BethPoint

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {R S T : Finset Patching.Var}

/-- The isomorphism `X_S ⟶ 𝔸(S; X)` given by the projection and the coordinates. -/
noncomputable def toAffineSpace (C : A.CubeFrame S) : C.frame.X ⟶ 𝔸(ULift.{u} S; A.X) :=
  AffineSpace.homOfVector C.proj fun v => C.coord v.down

instance (C : A.CubeFrame S) : IsIso C.toAffineSpace :=
  C.isIso_homOfVector

theorem toAffineSpace_over (C : A.CubeFrame S) :
    C.toAffineSpace ≫ 𝔸(ULift.{u} S; A.X) ↘ A.X = C.proj :=
  AffineSpace.homOfVector_over _ _

theorem toAffineSpace_appTop_coord (C : A.CubeFrame S) (v : S) :
    C.toAffineSpace.appTop (AffineSpace.coord A.X ⟨v⟩) = C.coord v :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- Two maps to `X_S` agree if they agree after the projection to `X` and on the coordinates. -/
theorem hom_ext (C : A.CubeFrame S) {Z : Scheme.{u}} {f g : Z ⟶ C.frame.X}
    (h₁ : f ≫ C.proj = g ≫ C.proj) (h₂ : ∀ v, f.appTop (C.coord v) = g.appTop (C.coord v)) :
    f = g := by
  rw [← cancel_mono C.toAffineSpace]
  refine AffineSpace.hom_ext ?_ fun v => ?_
  · rw [Category.assoc, Category.assoc, toAffineSpace_over, h₁]
  · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, toAffineSpace_appTop_coord, h₂]

/-- The map `Z ⟶ X_S` with projection `p` to `X` and coordinates `t`. -/
noncomputable def lift (C : A.CubeFrame S) {Z : Scheme.{u}} (p : Z ⟶ A.X) (t : S → Γ(Z, ⊤)) :
    Z ⟶ C.frame.X :=
  AffineSpace.homOfVector p (fun v => t v.down) ≫ inv C.toAffineSpace

@[reassoc (attr := simp)]
theorem lift_proj (C : A.CubeFrame S) {Z : Scheme.{u}} (p : Z ⟶ A.X) (t : S → Γ(Z, ⊤)) :
    C.lift p t ≫ C.proj = p := by
  rw [lift, ← toAffineSpace_over, Category.assoc, IsIso.inv_hom_id_assoc,
    AffineSpace.homOfVector_over]

@[simp]
theorem lift_appTop_coord (C : A.CubeFrame S) {Z : Scheme.{u}} (p : Z ⟶ A.X)
    (t : S → Γ(Z, ⊤)) (v : S) : (C.lift p t).appTop (C.coord v) = t v := by
  rw [← toAffineSpace_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, lift,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id, AffineSpace.homOfVector_appTop_coord]

/-- The projection `q_{ST} : X_T ⟶ X_S` for `S ⊆ T`: the map over `X` that pulls back the coordinate `t_v` of `X_S` to the coordinate `t_v` of `X_T` for `v ∈ S`. -/
noncomputable def restrictMap (C' : A.CubeFrame T) (C : A.CubeFrame S) (h : S ⊆ T) :
    C'.frame.X ⟶ C.frame.X :=
  C.lift C'.proj fun v => C'.coord ⟨v, h v.2⟩

/-- `q_{SS}` is the identity. -/
theorem restrictMap_self (C : A.CubeFrame S) (h : S ⊆ S) : restrictMap C C h = 𝟙 _ :=
  C.hom_ext (by simp [restrictMap]) fun v => by simp [restrictMap]

/-- `q_{ST} ≫ q_{RS} = q_{RT}` for `R ⊆ S ⊆ T`. -/
theorem restrictMap_comp (C'' : A.CubeFrame T) (C' : A.CubeFrame S) (C : A.CubeFrame R)
    (h₁ : R ⊆ S) (h₂ : S ⊆ T) :
    restrictMap C'' C' h₂ ≫ restrictMap C' C h₁ = restrictMap C'' C (h₁.trans h₂) :=
  C.hom_ext (by simp [restrictMap]) fun v => by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp [restrictMap]

/-- The section of `q_{ST}` with the coordinates `t_v` for `v ∈ S` and `0` for `v ∈ T \ S`. -/
theorem lift_comp_restrictMap [DecidablePred (· ∈ S)] (C' : A.CubeFrame T) (C : A.CubeFrame S)
    (h : S ⊆ T) :
    C'.lift C.proj (fun v => if hv : (v : Patching.Var) ∈ S then C.coord ⟨v, hv⟩ else 0) ≫
      restrictMap C' C h = 𝟙 _ :=
  C.hom_ext (by simp [restrictMap]) fun v => by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp [restrictMap]

/-- `q_{ST}` is surjective, since it has a section. -/
theorem surjective_restrictMap (C' : A.CubeFrame T) (C : A.CubeFrame S) (h : S ⊆ T) :
    Function.Surjective (restrictMap C' C h) := by
  classical
  intro y
  refine ⟨C'.lift C.proj (fun v => if hv : (v : Patching.Var) ∈ S then C.coord ⟨v, hv⟩ else 0) y,
    ?_⟩
  rw [← Scheme.Hom.comp_apply, lift_comp_restrictMap C' C h]
  rfl

/-- `q_{ST}` maps the generic point of `X_T` to a point that specializes to every point of `X_S`. -/
theorem restrictMap_genericPoint_specializes (C' : A.CubeFrame T) (C : A.CubeFrame S) (h : S ⊆ T)
    (y : C.frame.X) : restrictMap C' C h (genericPoint C'.frame.X) ⤳ y := by
  have hg := (genericPoint_spec C'.frame.X).image (restrictMap C' C h).continuous
  rw [Set.image_univ_of_surjective (surjective_restrictMap C' C h),
    closure_univ] at hg
  exact hg.specializes (Set.mem_univ y)

/-- `q_{ST}` is a map of cube frames: it lies over `X`, it pulls back the coordinates, and it induces a map of function fields that extends the maps of stalks. -/
theorem restricts_restrictMap (C' : A.CubeFrame T) (C : A.CubeFrame S) (h : S ⊆ T) :
    C'.Restricts C (restrictMap C' C h) := by
  set q := restrictMap C' C h
  have hη := restrictMap_genericPoint_specializes C' C h (genericPoint C.frame.X)
  refine ⟨h, C.lift_proj _ _, fun v => C.lift_appTop_coord _ _ v,
    (C.frame.X.presheaf.stalkSpecializes hη ≫ q.stalkMap (genericPoint C'.frame.X)).hom,
    fun z => ?_⟩
  simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp]
  rw [TopCat.Presheaf.stalkSpecializes_comp_assoc]
  exact congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkSpecializes_stalkMap q _ _ _)

/-- The map of links along `q_{ST}` is continuous: the value of `J` at the restriction of `u` is the value of `J 𝒪_{X_T}` at `u`. -/
theorem continuous_restrictLink {C' : A.CubeFrame T} {C : A.CubeFrame S}
    {q : C'.frame.X ⟶ C.frame.X} (hq : C'.Restricts C q) : Continuous (restrictLink hq) := by
  have hind : Topology.IsInducing fun (w : C.frame.Link) (J : C.frame.X.IdealSheafData) =>
      w.idealNorm J := ⟨rfl⟩
  refine hind.continuous_iff.mpr (continuous_pi fun J => ?_)
  simp only [Function.comp_apply,
    ← idealNorm_restrictLink hq _ (fun z => stalkIdeal_comap J q z)]
  exact LinkPoint.continuous_idealNorm (J.comap q)

/-- The map of links along the identity is the identity. -/
theorem restrictLink_self {C : A.CubeFrame S} (hq : C.Restricts C (𝟙 _)) (u : C.frame.Link) :
    restrictLink hq u = u := by
  obtain ⟨w, hw⟩ := u
  change LinkPoint.mk _ _ = _
  congr 1
  exact BethPoint.comap_id w

/-- The maps of links compose: restriction along `q' ≫ q` is restriction along `q'`, then along `q`. -/
theorem restrictLink_restrictLink {C'' : A.CubeFrame T} {C' : A.CubeFrame S} {C : A.CubeFrame R}
    {q' : C''.frame.X ⟶ C'.frame.X} {q : C'.frame.X ⟶ C.frame.X} (hq' : C''.Restricts C' q')
    (hq : C'.Restricts C q) (hqq : C''.Restricts C (q' ≫ q)) (u : C''.frame.Link) :
    restrictLink hq (restrictLink hq' u) = restrictLink hqq u := by
  obtain ⟨w, hw⟩ := u
  change LinkPoint.mk _ _ = LinkPoint.mk _ _
  congr 1
  exact (BethPoint.comap_comp q' q w).symm

end CubeFrame

end LinkFrame

end Singularity
