/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.TaylorValueTransfer
import Singularity.Frames.FrameGauss
import Singularity.Frames.PropertyRCases
import Singularity.Scheme.Reduction

/-!
# The patching system of a frame

This file completes the patching system `G(A)` of a link frame `A` (Definition 11.3.1 of Volume 10 of the handbook) and proves (V1) to (V4) of Definition 10.1.2 for it (part 4 of the proof of Proposition 11.3.2).

A model `I` of `G(A)` on `L_S` is a stable ideal of the cube frame `A_S`. The book sets `Vis_I(q log |J|) = {z ∈ L_S | I ▷_z J}`. To make this a function of the log function and not of the pair `(q, J)`, this file reads control through the Gauss point: `Vis_I(f)` is the set of points `z` at which `I` is good and `f(η̃) = f(z)`, where `η̃ = η_I(ẑ)^(1 + c(z))` is the point of `L_S` of `Singularity.Frames.FrameGauss`. By Proposition 9.2.4, `z ∈ Vis_I(q log |J|)` if and only if `I ▷_z J` (`mem_frameVis_iff`), as in the book. The facts about the Gauss point are the structure `GaussPointOnLink` for each `(X_S, π_S)`, which `frameGaussPoints` constructs over an F-finite field.

(V1) and (V2) follow from `|J|_z ≤ |J|_η̃`. (V3) is Proposition 9.3.7 on each `(X_S, π_S)` (`CubeFrame.controlsAt_trans`), proved in `Singularity.Control.TaylorValueTransfer` from the remark after it, with Kato's results `KatoLogRefinement` and `KatoChartNear` as inputs. (V4) holds because `η̃` lies on the level set of `α - β` through `z` when the model sees `α` and `β` at `z`. (V5), part (a) of Statement P, follows from the named statement `CubeControlBaseChange`, the base change of control between cube frames, which the book leaves open and discusses after Proposition 11.3.2 (`frameVis_res`). The radius relation is the stable chart relation (Definition 11.1.8).

## Main definitions

* `LinkFrame.frameGauss`: the point `η̃` of `L_S` for a model good at `z`, and `z` otherwise.
* `LinkFrame.frameVis`: the visible sets of `G(A)`.
* `LinkFrame.framePatchingSystemOf`: the patching system `G(A)` for any choice of Gauss points.
* `LinkFrame.frameGaussPoints`: the Gauss points on the links of the cubes over an F-finite field.
* `LinkFrame.framePatchingSystem`: the patching system `G(A)` with the Gauss points `frameGaussPoints`.

## Main results

* `LinkFrame.mem_frameVis_iff`: `z ∈ Vis_I(q log |J|)` if and only if `I ▷_z J`.
* `LinkFrame.CubeFrame.controlsAt_trans`: Proposition 9.3.7 on a cube `(X_S, π_S)`.
* `LinkFrame.frameVis_res`: (V5), from `CubeControlBaseChange`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {p : ℕ}
  (G : ∀ S, GaussPointOnLink p (A.cubeFrame S).cubeBoundary)

open Classical in
/-- The point `η̃ = η_I(ẑ)^(1 + c(z))` of `L_S` for a model `I` of `G(A)` that is good at `z` on the cube, and `z` itself if `I` is not good at `z`. -/
noncomputable def frameGauss {S : Finset Patching.Var} (s : A.FrameModel S) (z : A.frameCube S) :
    A.frameCube S :=
  if h : (A.cubeFrame S).IsGoodAt p s.1 z.1 then
    ⟨_, (A.cubeFrame S).gaussPoint_mem_cubeLink (G S)
      ((A.cubeFrame S).isAdmissible_cubeBoundary_of_isStable s.2) z h⟩
  else z

/-- The visible set `Vis_I(f)` of `G(A)` (Definition 11.3.1): the points `z` of `L_S` at which `I` is good on the cube and `f(η̃) = f(z)`. -/
def frameVis {S : Finset Patching.Var} (s : A.FrameModel S) (f : A.frameCube S → ℝ) :
    Set (A.frameCube S) :=
  {z | (A.cubeFrame S).IsGoodAt p s.1 z.1 ∧ f (frameGauss G s z) = f z}

variable {S : Finset Patching.Var} {s : A.FrameModel S} {z : A.frameCube S}

/-- At a point where `I` is good, `|J|` at `η̃` is `|J|_η̃`. -/
theorem idealNorm_frameGauss (h : (A.cubeFrame S).IsGoodAt p s.1 z.1)
    (J : (A.cubeFrame S).frame.X.IdealSheafData) :
    (frameGauss G s z).1.idealNorm J = ((A.cubeFrame S).gaussBeth (G S)
      ((A.cubeFrame S).isAdmissible_cubeBoundary_of_isStable s.2) z h).idealNorm J := by
  rw [frameGauss, dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- `|t_v|` at `η̃` is `|t_v|_z`. -/
theorem coordNorm_frameGauss (v : S) :
    (A.cubeFrame S).coordNorm v (frameGauss G s z).1 = (A.cubeFrame S).coordNorm v z.1 := by
  by_cases h : (A.cubeFrame S).IsGoodAt p s.1 z.1
  · rw [frameGauss, dite_eq_left_of_eq_true (eq_true h)]
    exact (A.cubeFrame S).coordNorm_gaussBeth (G S) _ z h v
  · rw [frameGauss, dite_eq_right_of_eq_false (eq_false h)]

/-- `f(z) ≤ f(η̃)` for a log function `f`, where `I` is good at `z` (Proposition 9.2.2(4)). -/
theorem le_frameGauss {f : A.frameCube S → ℝ} (hf : f ∈ A.frameLogFns S)
    (h : (A.cubeFrame S).IsGoodAt p s.1 z.1) : f z ≤ f (frameGauss G s z) := by
  obtain ⟨q, J, hq, hJ, rfl⟩ := hf
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (idealNorm_pos hJ z.1) ?_)
    (by exact_mod_cast hq.le)
  rw [idealNorm_frameGauss G h]
  exact (A.cubeFrame S).idealNorm_le_gaussBeth (G S) _ z h J

/-- `z ∈ Vis_I(log |J|)` if and only if `I ▷_z J` on the cube, for a stable ideal `J` (Proposition 9.2.4). -/
theorem mem_frameVis_log_iff {J : (A.cubeFrame S).frame.X.IdealSheafData}
    (hJ : (A.cubeFrame S).frame.IsStable J) :
    z ∈ frameVis G s (fun z => Real.log (z.1.idealNorm J)) ↔
      (A.cubeFrame S).ControlsAt p s.1 J z.1 := by
  have hs := (A.cubeFrame S).isAdmissible_cubeBoundary_of_isStable s.2
  have hJ' := (A.cubeFrame S).isAdmissible_cubeBoundary_of_isStable hJ
  refine ⟨fun ⟨h, he⟩ => ?_, fun hc => ?_⟩
  · refine ((A.cubeFrame S).controlsAt_iff_gaussBeth (G S) hs z h hJ').2 ?_
    rw [← idealNorm_frameGauss G h]
    exact Real.log_injOn_pos (idealNorm_pos hJ _) (idealNorm_pos hJ z.1) he
  · have h := isGoodAt_of_controlsAt hc
    refine ⟨h, congrArg Real.log ?_⟩
    rw [idealNorm_frameGauss G h]
    exact ((A.cubeFrame S).controlsAt_iff_gaussBeth (G S) hs z h hJ').1 hc

/-- (V2): `Vis_I(q f) = Vis_I(f)` for `q > 0`. -/
theorem frameVis_smul (q : ℚ) (hq : 0 < q) (f : A.frameCube S → ℝ) :
    frameVis G s (fun z => (q : ℝ) * f z) = frameVis G s f := by
  ext z
  exact and_congr_right fun _ => mul_right_inj' (by exact_mod_cast hq.ne')

/-- `z ∈ Vis_I(q log |J|)` if and only if `I ▷_z J` on the cube (Definition 11.3.1). -/
theorem mem_frameVis_iff {q : ℚ} (hq : 0 < q) {J : (A.cubeFrame S).frame.X.IdealSheafData}
    (hJ : (A.cubeFrame S).frame.IsStable J) :
    z ∈ frameVis G s (fun z => (q : ℝ) * Real.log (z.1.idealNorm J)) ↔
      (A.cubeFrame S).ControlsAt p s.1 J z.1 := by
  rw [frameVis_smul G q hq]
  exact mem_frameVis_log_iff G hJ

/-- (V5) of Definition 10.1.2 for `G(A)`: if `I` sees `f` at `p_{ST}(z)`, then `I 𝒪_{X_T}` sees `p_{ST}^* f` at `z`. It follows from the base change of control between cube frames, `CubeControlBaseChange`, through `mem_frameVis_iff`. -/
theorem frameVis_res (hB : A.CubeControlBaseChange p) {S T : Finset Patching.Var} (h : S ⊆ T)
    (s : A.FrameModel S) {f : A.frameCube S → ℝ} (hf : f ∈ A.frameLogFns S) :
    A.frameProj h ⁻¹' frameVis G s f ⊆
      frameVis G (A.frameRes h s) (fun z => f (A.frameProj h z)) := by
  intro z hz
  obtain ⟨q, J, hq, hJ, rfl⟩ := hf
  have hr := CubeFrame.restricts_restrictMap (A.cubeFrame T) (A.cubeFrame S) h
  have hJ' := stalkIdeal_comap J (CubeFrame.restrictMap (A.cubeFrame T) (A.cubeFrame S) h)
  have he : (fun z => (q : ℝ) * Real.log ((A.frameProj h z).1.idealNorm J)) =
      fun z : A.frameCube T => (q : ℝ) * Real.log (z.1.idealNorm
        (J.comap (CubeFrame.restrictMap (A.cubeFrame T) (A.cubeFrame S) h))) :=
    funext fun z => by rw [CubeFrame.idealNorm_restrictLink hr z.1 hJ']; rfl
  rw [he, mem_frameVis_iff G hq (hr.isStable hJ' hJ)]
  exact hB _ _ _ hr s.1 J s.2 hJ _ _ (stalkIdeal_comap s.1 _) hJ' z.1 (A.frameProj h z).1 z.2
    (z.1.toBethPoint.liesOver_comap _) ((mem_frameVis_iff G hq hJ).1 hz)

/-- Proposition 9.3.7 of Volume 10 of the handbook (transitivity of control) on a cube `(X_S, π_S)` of a link frame over an F-finite field `k` of characteristic `p`: if `t ▷_w r` and `r ▷_w J`, then `t ▷_w J`. It is `controlsAt_trans_of_finiteType`: `X_S` is an integral normal variety over `k` and `π_S` is invertible, so its support is nowhere dense. The inputs are those of `taylorValueTransfer`, Kato's results `KatoLogRefinement` and `KatoChartNear`. -/
theorem CubeFrame.controlsAt_trans [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (hR : KatoLogRefinement.{u}) (hCN : KatoChartNear.{u} p)
    {S : Finset Patching.Var} (C : A.CubeFrame S) {t r J : C.frame.X.IdealSheafData}
    (ht : IsAdmissible C.cubeBoundary t) (hr : IsAdmissible C.cubeBoundary r)
    {w : LinkPoint C.frame.X C.cubeBoundary}
    (htr : Singularity.ControlsAt p C.cubeBoundary t r w.toBethPoint)
    (hrJ : Singularity.ControlsAt p C.cubeBoundary r J w.toBethPoint) :
    Singularity.ControlsAt p C.cubeBoundary t J w.toBethPoint :=
  have : AlgebraicGeometry.LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : AlgebraicGeometry.QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  have : AlgebraicGeometry.IsNoetherian C.frame.X :=
    Reduction.isNoetherian_of_isVariety C.frame.toBase
  controlsAt_trans_of_finiteType (fun x => ⟨inferInstance, C.frame.isIntegrallyClosed x⟩)
    (isNowhereDense_support_of_invertible C.cubeBoundary_invertible) k hk C.frame.toBase hR hCN
    ht hr htr hrJ

variable (A) in
/-- The patching system `G(A)` of a link frame `A` over an F-finite field `k` of characteristic `p` (Definition 11.3.1 and Proposition 11.3.2) for any choice of Gauss points `GaussPointOnLink`, given the base change of control between cube frames, `CubeControlBaseChange`, which gives (V5). (V3) is Proposition 9.3.7 on each cube (`CubeFrame.controlsAt_trans`), from Kato's results `KatoLogRefinement` and `KatoChartNear`. -/
noncomputable def framePatchingSystemOf [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (hR : KatoLogRefinement.{u}) (hCN : KatoChartNear.{u} p)
    (hB : A.CubeControlBaseChange p) : Patching.PatchingSystem.{u, u} where
  L := A.frameCube
  proj := A.frameProj
  continuous_proj := continuous_frameProj
  proj_self := frameProj_self
  proj_proj := frameProj_frameProj
  Φ := A.frameLogFns
  continuous_of_mem := continuous_of_mem_frameLogFns
  nonpos_of_mem := nonpos_of_mem_frameLogFns
  zero_mem := zero_mem_frameLogFns
  neg_one_mem := neg_one_mem_frameLogFns
  add_mem := add_mem_frameLogFns
  max_mem := max_mem_frameLogFns
  smul_mem := smul_mem_frameLogFns
  comp_mem := comp_mem_frameLogFns
  coord := A.frameCoord
  coord_mem := frameCoord_mem
  coord_proj := frameCoord_frameProj
  M := A.FrameModel
  nonempty _ := inferInstance
  res := A.frameRes
  logFn := A.frameLogFn
  logFn_mem := frameLogFn_mem
  logFn_res := frameLogFn_frameRes
  Vis := frameVis G
  radius s t z := (A.cubeFrame _).StableChartRel p s.1 t.1 z.1
  vis_subset_val _ _ _ _ hz := ⟨hz.1, rfl⟩
  val_subset_logFn s z hz := (mem_frameVis_log_iff G s.2).2 ((G _).controlsAt_self s.1
    ((A.cubeFrame _).rescaleLink z) ((A.cubeFrame _).isAdmissible_cubeBoundary_of_isStable s.2) hz.1)
  val_subset_neg_one _ _ hz := ⟨hz.1, rfl⟩
  val_subset_coord s v hv z hz := ⟨hz.1, by
    simp only [frameCoord, dite_eq_left_of_eq_true (eq_true hv), CubeFrame.logCoord]
    rw [coordNorm_frameGauss G ⟨v, hv⟩]⟩
  vis_add s f g hf hg := by
    ext z
    refine ⟨fun ⟨h, he⟩ => ?_, fun ⟨⟨h, h₁⟩, _, h₂⟩ => ⟨h, by simp only [h₁, h₂]⟩⟩
    have h₁ := le_frameGauss G hf h
    have h₂ := le_frameGauss G hg h
    exact ⟨⟨h, by linarith⟩, h, by linarith⟩
  vis_smul s q _ hq _ := frameVis_smul G q hq _
  vis_max _ _ _ _ _ _ := fun ⟨⟨h, h₁⟩, _, h₂⟩ => ⟨h, by simp only [h₁, h₂]⟩
  vis_trans s t f hf z := by
    rintro ⟨hts, hsf⟩
    obtain ⟨q, J, hq, hJ, rfl⟩ := hf
    replace hts := (mem_frameVis_log_iff G (s := t) s.2).1 hts
    rw [mem_frameVis_iff G hq hJ] at hsf ⊢
    exact (A.cubeFrame _).controlsAt_trans hk hR hCN
      ((A.cubeFrame _).isAdmissible_cubeBoundary_of_isStable t.2)
      ((A.cubeFrame _).isAdmissible_cubeBoundary_of_isStable s.2)
      (w := (A.cubeFrame _).rescaleLink z) hts hsf
  vis_local s α β f g _ _ _ _ z hα hβ hf hfg := ⟨hα.1, by
    rw [← hfg _ (by rw [hα.2, hβ.2]), hf.2, hfg z rfl]⟩
  vis_res h s := frameVis_res G hB h s

variable (A) in
/-- The Gauss points on the links of the cubes `(X_S, π_S)` of `A` (`CubeFrame.gaussPointOnLink`), for an F-finite field `k` of characteristic `p`. -/
noncomputable def frameGaussPoints [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) :
    ∀ S, GaussPointOnLink p (A.cubeFrame S).cubeBoundary :=
  fun S => (A.cubeFrame S).gaussPointOnLink hk

variable (A) in
/-- The patching system `G(A)` of a link frame `A` over an F-finite field `k` of characteristic `p` (Definition 11.3.1 and Proposition 11.3.2), with the Gauss points `frameGaussPoints`, given Kato's results `KatoLogRefinement` and `KatoChartNear`, which give Proposition 9.3.7 on each cube `(X_S, π_S)`, and the base change of control between cube frames, `CubeControlBaseChange`, which gives (V5). -/
noncomputable def framePatchingSystem [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (hR : KatoLogRefinement.{u}) (hCN : KatoChartNear.{u} p)
    (hB : A.CubeControlBaseChange p) : Patching.PatchingSystem.{u, u} :=
  A.framePatchingSystemOf (A.frameGaussPoints hk) hk hR hCN hB

end LinkFrame

end Singularity
