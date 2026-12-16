/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeTransport

/-!
# Relabelling the variables of a cube frame

This file is part of item PC.9 of Statement P on issue #1432 (Volume 10, Proposition 7.11(c)). Two cubes over a frame `A` with the same exponents, after a bijection `e` of the variables, are isomorphic over the function field of `A` by an isomorphism that sends `t_v` to `t'_{e(v)}`, and stable ideals, points of the link, control and the stable chart relation correspond.

## The construction

Let `C'` be a cube frame of `A` for `S'` and `e : S ≃ S'` a bijection with `N_{e(v)} = N_v`. Then `C'.relabel e` is a cube frame of `A` for `S` on the same link frame: the coordinate `t_v` is `t'_{e(v)}`, the weight `(ℓ, a)` is the weight `(ℓ, a ∘ e⁻¹)` of `C'`, and the translation along `v` is the translation of `C'` along `e(v)`. The map to `𝔸(S; X)` is the map of `C'` to `𝔸(S'; X)` followed by the relabelling of coordinates, an isomorphism. A cube frame `C` of `A` for `S` is then isomorphic to `C'.relabel e` (`LinkFrame.CubeFrame.cubeIso`), and everything that the transport along `cubeIso` gives (`LinkFrame.CubeFrame.restricts_cubeIso`, `LinkFrame.CubeFrame.Restricts.isStable`, `LinkFrame.CubeFrame.controlsAt_restrictLink_iff`, `LinkFrame.CubeFrame.stableChartRel_restrictLink_iff`) holds between `C` and `C'`, since `C'.relabel e` has the link frame of `C'`.

## Main definitions

* `LinkFrame.CubeFrame.relabel C' e hb`: the cube frame `C'` for `S'`, read as a cube frame for `S` along `e : S ≃ S'`.
* `LinkFrame.CubeFrame.relabelIso C C' e hb`: the isomorphism `X_S ≅ X'_{S'}` that pulls back `t'_{e(v)}` to `t_v`.

## Main results

* `LinkFrame.CubeFrame.restricts_relabelIso`: the isomorphism is a map of cube frames from `C` to `C'.relabel e`.
* `LinkFrame.CubeFrame.relabelIso_hom_proj`, `LinkFrame.CubeFrame.relabelIso_hom_appTop_coord`: it lies over `X` and pulls back `t'_{e(v)}` to `t_v`.
* `LinkFrame.CubeFrame.cubeLink_relabel`: the cube `L_S` of `C'.relabel e` is the cube `L_{S'}` of `C'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S S' : Finset Patching.Var}

/-- The relabelling `𝔸(S'; X) ⟶ 𝔸(S; X)` along a bijection `e : S ≃ S'` is an isomorphism, with the relabelling along `e⁻¹` as inverse. -/
instance isIso_reindex_ulift (e : S ≃ S') (Z : Scheme.{u}) :
    IsIso (AffineSpace.reindex (fun v : ULift.{u} S => ULift.up (e v.down)) Z) := by
  refine ⟨AffineSpace.reindex (fun v : ULift.{u} S' => ULift.up (e.symm v.down)) Z, ?_, ?_⟩ <;>
  · refine AffineSpace.hom_ext (by simp) fun v => ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
      AffineSpace.reindex_appTop_coord]
    simp

/-- **Proposition 7.11(c), relabelling.** The cube frame `C'` for `S'`, read as a cube frame for `S` along a bijection `e : S ≃ S'` that keeps the bounds: the coordinate `t_v` is `t'_{e(v)}`, the weight `(ℓ, a)` is the weight `(ℓ, a ∘ e⁻¹)`, and the translation along `v` is the translation along `e(v)`. -/
noncomputable def relabel (C' : A.CubeFrame S') (e : S ≃ S')
    (hb : ∀ v, ((e v : S') : Patching.Var).bound = (v : Patching.Var).bound) : A.CubeFrame S where
  frame := C'.frame
  proj := C'.proj
  coord v := C'.coord (e v)
  isIso_homOfVector := by
    have h : AffineSpace.homOfVector C'.proj (fun v : ULift.{u} S => C'.coord (e v.down)) =
        C'.toAffineSpace ≫ AffineSpace.reindex (fun v : ULift.{u} S => ULift.up (e v.down)) A.X := by
      refine AffineSpace.hom_ext ?_ fun v => ?_
      · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.reindex_over,
          toAffineSpace_over]
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
          AffineSpace.homOfVector_appTop_coord, toAffineSpace_appTop_coord]
    show IsIso (AffineSpace.homOfVector C'.proj fun v : ULift.{u} S => C'.coord (e v.down))
    rw [h]
    infer_instance
  proj_toBase := C'.proj_toBase
  stalkIdeal_boundary := C'.stalkIdeal_boundary
  ι := C'.ι
  ι_comp_algebraMap := C'.ι_comp_algebraMap
  stableOpen_eq := C'.stableOpen_eq
  weightEquiv := C'.weightEquiv.trans
    (AddEquiv.prodCongr (AddEquiv.refl _) (LinearEquiv.funCongrLeft ℤ ℤ e).toAddEquiv)
  mem_weight_iff ℓ a F := by
    have hp : (∏ v : S, (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial
        (C'.coord (e v)) : C'.frame.X.functionField) ^ a v) =
          ∏ v' : S', (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v') :
            C'.frame.X.functionField) ^ a (e.symm v') :=
      Fintype.prod_equiv e _ _ fun v => by rw [Equiv.symm_apply_apply]
    have h := C'.mem_weight_iff ℓ (fun v' => a (e.symm v')) F
    rw [← hp] at h
    exact h
  chainLength_eq := C'.chainLength_eq.trans (by
    rw [← Fintype.card_coe S, ← Fintype.card_coe S', Fintype.card_congr e])
  order := e.trans (C'.order.trans (finCongr (by
    rw [← Fintype.card_coe S, ← Fintype.card_coe S', Fintype.card_congr e])))
  flow_map i g := C'.flow_map i g
  flow_coord i v := C'.flow_coord i (e v)
  radius_eq i := C'.radius_eq i
  translation_map v g := C'.translation_map (e v) g
  translation_coord v u := by
    have h := C'.translation_coord (e v) (e u)
    simp only [EmbeddingLike.apply_eq_iff_eq] at h
    exact h
  translation_radius v := by
    have h := C'.translation_radius (e v)
    rw [hb] at h
    exact h
  closure_eq_top := by
    have h : (Set.range fun v : S => (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial
        (C'.coord (e v)) : C'.frame.X.functionField)) =
          Set.range fun v' : S' => (C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial
            (C'.coord v') : C'.frame.X.functionField) :=
      e.surjective.range_comp fun v' : S' =>
        C'.frame.X.presheaf.germ ⊤ (genericPoint C'.frame.X) trivial (C'.coord v')
    exact (congrArg (fun s => Subfield.closure (Set.range C'.ι ∪ s)) h).trans C'.closure_eq_top

variable (C' : A.CubeFrame S') (e : S ≃ S')
  (hb : ∀ v, ((e v : S') : Patching.Var).bound = (v : Patching.Var).bound)

theorem relabel_frame : (C'.relabel e hb).frame = C'.frame :=
  rfl

theorem relabel_coord (v : S) : (C'.relabel e hb).coord v = C'.coord (e v) :=
  rfl

theorem relabel_coordNorm (v : S) (z : C'.frame.Link) :
    (C'.relabel e hb).coordNorm v z = C'.coordNorm (e v) z :=
  rfl

/-- The cube `L_S` of `C'.relabel e` is the cube `L_{S'}` of `C'`: the conditions `|t'_{e(v)}| ≥ e^(-N_v)` for `v ∈ S` are the conditions `|t'_{v'}| ≥ e^(-N_{v'})` for `v' ∈ S'`, since `N_{e(v)} = N_v`. -/
theorem cubeLink_relabel : (C'.relabel e hb).cubeLink = C'.cubeLink := by
  refine Set.ext fun z => ⟨fun h v' => ?_, fun h v => ?_⟩
  · have h1 : Real.exp (-((e.symm v' : S) : Patching.Var).bound) ≤
        C'.coordNorm (e (e.symm v')) z :=
      h (e.symm v')
    rw [← hb, Equiv.apply_symm_apply] at h1
    exact h1
  · show Real.exp (-(v : Patching.Var).bound) ≤ C'.coordNorm (e v) z
    rw [← hb v]
    exact h (e v)

variable (C : A.CubeFrame S)

/-- The isomorphism `X_S ≅ X'_{S'}` of a cube frame `C` for `S` and a cube frame `C'` for `S'` along a bijection `e : S ≃ S'` that keeps the bounds: the isomorphism of `C` with `C'.relabel e`. -/
noncomputable def relabelIso : C.frame.X ≅ C'.frame.X :=
  cubeIso C (C'.relabel e hb)

/-- The isomorphism `X_S ≅ X'_{S'}` is a map of cube frames from `C` to `C'.relabel e`, so stable ideals, points of the link, control and the stable chart relation correspond along it. -/
theorem restricts_relabelIso : C.Restricts (C'.relabel e hb) (relabelIso C' e hb C).hom :=
  restricts_cubeIso C (C'.relabel e hb)

/-- The isomorphism `X_S ≅ X'_{S'}` lies over `X`. -/
theorem relabelIso_hom_proj : (relabelIso C' e hb C).hom ≫ C'.proj = C.proj := by
  obtain ⟨_, h, -⟩ := restricts_relabelIso C' e hb C
  exact h

/-- The isomorphism `X_S ≅ X'_{S'}` pulls back `t'_{e(v)}` to `t_v`. -/
theorem relabelIso_hom_appTop_coord (v : S) :
    (relabelIso C' e hb C).hom.appTop (C'.coord (e v)) = C.coord v := by
  obtain ⟨_, -, h, -⟩ := restricts_relabelIso C' e hb C
  exact h v

end CubeFrame

end LinkFrame

end Singularity
