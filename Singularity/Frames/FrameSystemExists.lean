/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameVis
import Singularity.Frames.SelfCube

/-!
# The patching system of a frame is a frame system

`LinkFrame.FrameSystem p A` (in `Singularity.Statements.FramePatching`) is a patching system together with an identification, level by level, with the patching system `G(A)` of Definition 11.3.1 of Volume 10 of the handbook. This file shows that `G(A)` itself, built in `Singularity.Frames.FrameVis` for a choice of Gauss points, is one: the structure is not vacuous, and P4 and P8 of Proposition 11.4.1 apply to `G(A)`.

## The proof

On `L_S` the data of `G(A)` are by definition those of the cube frame `A_S = A.cubeFrame S`, so every field at the level `S` holds by definition, except that `Vis` is read through the Gauss point and `mem_frameVis_log_iff` identifies it with control. The level `∅` must also be identified with the link of `A`. The isomorphism `e : X_∅ ≅ X` of the cube frame `A_∅` with the cube frame `A` for `∅` (`LinkFrame.CubeFrame.cubeIso`, `LinkFrame.selfCube`) gives the homeomorphism `L_∅ ≃ L(A)` (`LinkFrame.frameCubeEmptyHomeomorph`), stable ideals `J ↦ J 𝒪_{X_∅}`, `|J|` and control correspond along `e`, and `e` is the projection `X_∅ ⟶ X`.

## Main definitions

* `LinkFrame.frameSystemOf`: the patching system `G(A)` of `Singularity.Frames.FrameVis` as a `LinkFrame.FrameSystem`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- The inverse image of `J` along `e⁻¹` and back along `e` is `J`. -/
theorem comap_inv_comap_hom {X Y : Scheme.{u}} (e : X ≅ Y) (J : X.IdealSheafData) :
    (J.comap e.inv).comap e.hom = J := by
  have h (z : X) : stalkIdeal ((J.comap e.inv).comap e.hom) z = stalkIdeal J z := by
    rw [stalkIdeal_comap, ← pullbackIdealAt_comp_eq (stalkIdeal_comap J e.inv), e.hom_inv_id,
      pullbackIdealAt_id]
  exact le_antisymm (le_of_stalkIdeal_le fun z => (h z).le) (le_of_stalkIdeal_le fun z => (h z).ge)

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {p : ℕ}
  (G : ∀ S, GaussPointOnLink p (A.cubeFrame S).cubeBoundary)

/-- The value of `|J|` at the point of the link of `A` given by `z ∈ L_∅` is the value of `J 𝒪_{X_∅}` at `z`. -/
theorem idealNorm_frameCubeEmptyHomeomorph (z : A.frameCube ∅) (J : A.X.IdealSheafData) :
    (A.frameCubeEmptyHomeomorph z).idealNorm J =
      z.1.idealNorm (J.comap (CubeFrame.cubeIso (A.cubeFrame ∅) A.selfCube).hom) :=
  (CubeFrame.idealNorm_restrictLink (CubeFrame.restricts_cubeIso (A.cubeFrame ∅) A.selfCube) z.1
    (stalkIdeal_comap J _)).symm

/-- The value at the point of the link of `A` given by `z ∈ L_∅` of the ideal `J` of `X_∅` read on `X` is the value of `J` at `z`. -/
theorem idealNorm_frameCubeEmptyHomeomorph_comap_inv (z : A.frameCube ∅)
    (J : (A.cubeFrame ∅).frame.X.IdealSheafData) :
    (A.frameCubeEmptyHomeomorph z).idealNorm
      (J.comap (CubeFrame.cubeIso (A.cubeFrame ∅) A.selfCube).inv) = z.1.idealNorm J :=
  (idealNorm_frameCubeEmptyHomeomorph z _).trans
    (congrArg (fun I => z.1.idealNorm I) (comap_inv_comap_hom _ J))

variable (A) in
/-- The patching system `G(A)` of a link frame `A` over an F-finite field `k` of characteristic `p` (Definition 11.3.1 and Proposition 11.3.2), for any choice of Gauss points, given `CubeControlBaseChange`, is a `FrameSystem`: its level `S` is the cube of the cube frame `A_S = A.cubeFrame S`, and its level `∅` is the link of `A` through the isomorphism `X_∅ ≅ X`. -/
noncomputable def frameSystemOf [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (hB : A.CubeControlBaseChange p) :
    A.FrameSystem p where
  sys := A.framePatchingSystemOf G hk hB
  link := A.frameCubeEmptyHomeomorph
  ideal s := s.1.comap (CubeFrame.cubeIso (A.cubeFrame ∅) A.selfCube).inv
  isStable_ideal s := (CubeFrame.restricts_cubeIso A.selfCube (A.cubeFrame ∅)).isStable
    (stalkIdeal_comap s.1 _) s.2
  exists_ideal I hI := ⟨⟨I.comap (CubeFrame.cubeIso (A.cubeFrame ∅) A.selfCube).hom,
    (CubeFrame.restricts_cubeIso (A.cubeFrame ∅) A.selfCube).isStable (stalkIdeal_comap I _) hI⟩,
    comap_inv_comap_hom (CubeFrame.cubeIso (A.cubeFrame ∅) A.selfCube).symm I⟩
  mem_Φ_iff f := by
    refine ⟨fun ⟨q, J, hq, hJ, hf⟩ => ⟨q, J.comap (CubeFrame.cubeIso (A.cubeFrame ∅) A.selfCube).inv,
      hq, (CubeFrame.restricts_cubeIso A.selfCube (A.cubeFrame ∅)).isStable
        (stalkIdeal_comap J _) hJ, ?_⟩, fun ⟨q, J, hq, hJ, hf⟩ => ⟨q,
      J.comap (CubeFrame.cubeIso (A.cubeFrame ∅) A.selfCube).hom, hq,
      (CubeFrame.restricts_cubeIso (A.cubeFrame ∅) A.selfCube).isStable
        (stalkIdeal_comap J _) hJ, ?_⟩⟩
    · rw [hf]
      exact funext fun z => congrArg (fun x => (q : ℝ) * Real.log x)
        (idealNorm_frameCubeEmptyHomeomorph_comap_inv z J).symm
    · rw [hf]
      exact funext fun z => congrArg (fun x => (q : ℝ) * Real.log x)
        (idealNorm_frameCubeEmptyHomeomorph z J)
  logFn_eq s z := congrArg Real.log (idealNorm_frameCubeEmptyHomeomorph_comap_inv z s.1).symm
  vis_eq s J hJ := by
    have hfun : (fun z : A.frameCube ∅ => Real.log ((A.frameCubeEmptyHomeomorph z).idealNorm J)) =
        fun z => Real.log (z.1.idealNorm (J.comap (CubeFrame.cubeIso (A.cubeFrame ∅) A.selfCube).hom)) :=
      funext fun z => congrArg Real.log (idealNorm_frameCubeEmptyHomeomorph z J)
    refine Set.ext fun z => (Iff.of_eq (congrArg (z ∈ frameVis G s ·) hfun)).trans ?_
    refine (mem_frameVis_log_iff G ((CubeFrame.restricts_cubeIso (A.cubeFrame ∅) A.selfCube).isStable
      (stalkIdeal_comap J _) hJ)).trans ?_
    refine (CubeFrame.controlsAt_restrictLink_iff
      (CubeFrame.restricts_cubeIso (A.cubeFrame ∅) A.selfCube)
      (stalkIdeal_eq_pullbackIdealAt_inv (CubeFrame.cubeIso (A.cubeFrame ∅) A.selfCube).symm
        (stalkIdeal_comap s.1 _))
      (stalkIdeal_comap J _) z.1).symm.trans ?_
    exact controlsAt_selfCube_iff _
  cube S := A.cubeFrame S
  cubeMap h := CubeFrame.restrictMap _ _ h
  restricts_cubeMap h := CubeFrame.restricts_restrictMap _ _ h
  cubeLink S := Homeomorph.refl _
  cubeLink_proj _ z := BethPoint.liesOver_comap _ z.1.toBethPoint
  link_proj z := by
    obtain ⟨-, hp, -⟩ := CubeFrame.restricts_cubeIso (A.cubeFrame ∅) A.selfCube
    have he : (CubeFrame.cubeIso (A.cubeFrame ∅) A.selfCube).hom = (A.cubeFrame ∅).proj :=
      (Category.comp_id _).symm.trans hp
    rw [← he]
    exact BethPoint.liesOver_comap _ z.1.toBethPoint
  coord_eq hv _ := dite_eq_left hv
  cubeIdeal s := s.1
  isStable_cubeIdeal s := s.2
  exists_cubeIdeal I hI := ⟨⟨I, hI⟩, rfl⟩
  stalkIdeal_cubeIdeal_res _ s := stalkIdeal_comap s.1 _
  mem_Φ_iff_cube _ := Iff.rfl
  logFn_eq_cube _ _ := rfl
  vis_eq_cube _ _ hJ := Set.ext fun _ => mem_frameVis_log_iff G hJ
  radius_iff _ _ _ := Iff.rfl

end LinkFrame

end Singularity
