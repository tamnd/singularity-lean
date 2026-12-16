/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeTransport

/-!
# The cube frame of a link frame for no variables

Let `A` be a link frame. Definition 11.1.7 of Volume 10 of the handbook builds the cube frame `A_S` on `X × 𝔸^S`, and for `S = ∅` this is `X` itself: `A` is a cube frame of `A` for `∅`, with the identity as projection and no coordinates. This file records this cube frame and reads the data of the patching system `G(A)` (Definition 11.3.1) at the level `∅` on the link of `A`: by `Singularity.Frames.CubeTransport` the cube `L_∅` of the cube frame `A_∅` used by `G(A)` is homeomorphic to the link of `A`, and the stable ideals, their norms and control correspond.

## The proof

For `S = ∅` the boundary `π ∏ t_v` is `π`, the number `c(z)` is `0`, so the rescaled point `ẑ` is `z`, and the condition `|t_v|_z ≥ e^(-N_v)` defining the cube is empty. So control on the cube frame `A` is control for `(X, π)`, and its cube is the whole link. The isomorphism `X_∅ ≅ X` of `LinkFrame.CubeFrame.cubeIso` transports the rest.

## Main definitions

* `LinkFrame.selfCube`: the cube frame `A` of `A` for `∅`.
* `LinkFrame.frameCubeEmptyHomeomorph`: the homeomorphism `L_∅ ≃ L(A)`.

## Main results

* `LinkFrame.restricts_selfCube`: the projection of a cube frame is a map of cube frames to `A`.
* `LinkFrame.cubeBoundary_selfCube`, `LinkFrame.rescale_selfCube`, `LinkFrame.cubeLink_selfCube`: the boundary is `π`, `ẑ = z`, and the cube is the link.
* `LinkFrame.controlsAt_selfCube_iff`: control on the cube frame `A` is control for `(X, π)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}}

/-- `w^1 = w`. -/
theorem rpow_eq_self (w : BethPoint X) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (h : s = 1) :
    w.rpow s hs hs1 = w := by
  subst h
  obtain ⟨c, v, h₁, h₂⟩ := w
  simp only [rpow, mk.injEq, heq_eq_eq, true_and]
  ext f
  exact Real.rpow_one (v f)

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The cube frame `A_∅ = A` of `A` for no variables: the projection is the identity, there are no coordinates, the torus and the chain are those of `A`. -/
noncomputable def selfCube : A.CubeFrame ∅ where
  frame := A
  proj := 𝟙 A.X
  coord v := isEmptyElim v
  isIso_homOfVector := @IsIso.of_isIso_comp_right _ _ _ _ _ _
    (𝔸(ULift.{u} (∅ : Finset Patching.Var); A.X) ↘ A.X) inferInstance
    (by rw [AffineSpace.homOfVector_over]; infer_instance)
  proj_toBase := Category.id_comp _
  stalkIdeal_boundary z := (pullbackIdealAt_id _ z).symm
  ι := RingHom.id _
  ι_comp_algebraMap z := by
    rw [Scheme.Hom.stalkMap_id]
    rfl
  stableOpen_eq _ := rfl
  weightEquiv := AddEquiv.prodUnique.symm
  mem_weight_iff ℓ a F := by simp
  chainLength_eq := by simp
  order := (∅ : Finset Patching.Var).equivFin
  flow_map i g := by
    rw [show Fin.cast _ (Fin.castAdd _ i) = i from Fin.ext rfl, PowerSeries.map_id]
    rfl
  flow_coord _ v := isEmptyElim v
  radius_eq i := congrArg A.radius (Fin.ext rfl)
  translation_map v := isEmptyElim v
  translation_coord v := isEmptyElim v
  translation_radius v := isEmptyElim v
  closure_eq_top := eq_top_iff.2 fun x _ => Subfield.subset_closure (.inl ⟨x, rfl⟩)

@[simp]
theorem selfCube_frame : A.selfCube.frame = A :=
  rfl

variable {A} in
/-- The projection `X_S ⟶ X` of a cube frame `C` of `A` is a map of cube frames from `C` to the cube frame `A` for `∅`. -/
theorem restricts_selfCube {S : Finset Patching.Var} (C : A.CubeFrame S) :
    C.Restricts A.selfCube C.proj :=
  ⟨Finset.empty_subset S, Category.comp_id _, fun v => isEmptyElim v, C.ι, C.ι_comp_algebraMap⟩

/-- The boundary `π ∏ t_v` of the cube frame `A` for `∅` is `π`. -/
theorem cubeBoundary_selfCube : A.selfCube.cubeBoundary = A.boundary := by
  have h (z : A.selfCube.frame.X) :
      stalkIdeal A.selfCube.cubeBoundary z = stalkIdeal A.boundary z := by
    rw [CubeFrame.cubeBoundary, stalkIdeal_mul, Finset.prod_of_isEmpty,
      stalkIdeal_ofIdealTop_span_singleton, map_one, Ideal.span_singleton_one, Ideal.mul_top]
    rfl
  exact le_antisymm (le_of_stalkIdeal_le fun z => (h z).le) (le_of_stalkIdeal_le fun z => (h z).ge)

/-- The rescaled point `ẑ` of the cube frame `A` for `∅` is `z`, since `c(z) = 0`. -/
theorem rescale_selfCube (z : A.Link) : A.selfCube.rescale z = z.toBethPoint :=
  BethPoint.rpow_eq_self _ _ _ (by simp [CubeFrame.shift])

/-- The cube `L_∅` of the cube frame `A` for `∅` is the whole link. -/
theorem cubeLink_selfCube : A.selfCube.cubeLink = Set.univ :=
  Set.eq_univ_of_forall fun _ v => isEmptyElim v

variable {A} in
/-- Control on the cube frame `A` for `∅` is control for `(X, π)`. -/
theorem controlsAt_selfCube_iff {p : ℕ} {I J : A.X.IdealSheafData} (z : A.Link) :
    A.selfCube.ControlsAt p I J z ↔ ControlsAt p A.boundary I J z.toBethPoint := by
  change Singularity.ControlsAt p A.selfCube.cubeBoundary I J (A.selfCube.rescale z) ↔ _
  rw [cubeBoundary_selfCube, rescale_selfCube]
  exact Iff.rfl

/-- The homeomorphism `L_∅ ≃ L(A)` of the level `∅` of the patching system `G(A)` with the link of `A`, through the isomorphism of the cube frame `A_∅` with `A`. -/
noncomputable def frameCubeEmptyHomeomorph : A.frameCube ∅ ≃ₜ A.Link :=
  (CubeFrame.cubeLinkHomeomorph (A.cubeFrame ∅) A.selfCube).trans
    ((Homeomorph.setCongr A.cubeLink_selfCube).trans (Homeomorph.Set.univ _))

end LinkFrame

end Singularity
