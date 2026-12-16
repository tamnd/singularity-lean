/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeFrameExists
import Singularity.Frames.FixedBoundaryPow
import Singularity.Frames.RestrictOpen
import Singularity.Frames.RoundFrame

/-!
# Fixed generators of the powers of the boundary on the constructed frames

This file is part of step 5 of item P6 of Statement P on issue #1432. It shows that the frames built by the route keep the condition `LinkFrame.FixesBoundaryPow` of `Singularity.Frames.FixedBoundaryPow`: at every point and every level `N ≥ 1` a homogeneous generator of `π^N` is fixed by every flow of radius `e^(-N)`. Each case is one application of `LinkFrame.FixesBoundaryPow.of_map`, with the witness the image of the witness of the old frame.

* Cube frames: the old flows are carried, and the translations fix the image of the old function field.
* Restrictions to torus stable open sets and frames on normalized blowups: every flow is carried, with the same radius.
* Round frames `A(θ, r)`: the old flows are carried. The new flow `φ` with `φ_m(g) = t^m θ_m(g)` fixes the image of `T` whenever `θ` fixes `T`. For `r = 1` nothing is asked of `θ`, since `e^(-N) < 1` for `N ≥ 1`. For `r = e^(-N)` with `N ≥ 1` the hypothesis that `θ` fixes the witnesses at level `N` is a real condition and is kept as a hypothesis: nothing in the definition of the round frame gives it.

## Main results

* `LinkFrame.CubeFrame.fixesBoundaryPow`: cube frames.
* `LinkFrame.fixesBoundaryPow_restrictOpen`: restrictions to torus stable open sets.
* `LinkFrame.fixesBoundaryPow_blowupFrameOf`, `LinkFrame.fixesBoundaryPow_blowupFrame`: frames on normalized blowups along stable ideals.
* `LinkFrame.fixesBoundaryPow_roundFrame`, `LinkFrame.fixesBoundaryPow_roundFrame_of_radius_one`: round frames.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

/-- **Cube frames.** If `A` fixes the powers of its boundary then so does every cube frame `A_S`: the old flows are carried along `ι`, and the translations fix `ι K`. -/
theorem CubeFrame.fixesBoundaryPow {A : LinkFrame.{u} k} {S : Finset Patching.Var}
    (C : A.CubeFrame S) (hA : A.FixesBoundaryPow) : C.frame.FixesBoundaryPow :=
  hA.of_append C.proj C.ι C.ι_comp_algebraMap C.stalkIdeal_boundary
    (fun ℓ g hg => ⟨C.weightEquiv.symm (ℓ, 0), (C.mem_weight_iff ℓ 0 _).2 ⟨g, hg, by simp⟩⟩)
    C.chainLength_eq C.flow_map C.radius_eq fun j _ _ _ z T _ _ _ => by
      obtain ⟨v, rfl⟩ := C.order.surjective j
      exact C.translation_map v _

/-- **Restriction to a torus stable open set.** If `A` fixes the powers of its boundary then so does `A|W`. -/
theorem fixesBoundaryPow_restrictOpen {A : LinkFrame.{u} k} (hA : A.FixesBoundaryPow)
    (W : A.StableOpen) : (A.restrictOpen W).FixesBoundaryPow :=
  hA.of_map (B := A.restrictOpen W) W.U.ι
    (W.fieldEquiv : A.X.functionField →+* W.U.toScheme.functionField) W.fieldEquiv_comp_algebraMap
    (fun z => stalkIdeal_comap A.boundary W.U.ι z) (fun ℓ g hg => ⟨ℓ, g, hg, rfl⟩)
    fun i N _ hi z T _ _ hfix => by
      change liftSeries W.fieldEquiv (A.flow i) (W.fieldEquiv _) = _
      rw [liftSeries_apply, hfix i hi, map_C]
      rfl

/-- **The frame on a normalized blowup along a stable ideal**, for any cover by graded charts. If `A` fixes the powers of its boundary then so does `A_Y`. -/
theorem fixesBoundaryPow_blowupFrameOf {A : LinkFrame.{u} k} {J : A.X.IdealSheafData}
    {Y : Scheme.{u}} {f : Y ⟶ A.X} [IsIntegral Y] (hA : A.FixesBoundaryPow)
    (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (C : GradedChartCover (blowupWeight hJ hf) (A.boundary.comap f)) :
    (blowupFrameOf hint hJ hf C).FixesBoundaryPow :=
  hA.of_map (B := blowupFrameOf hint hJ hf C) f
    (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)
    (blowupFieldEquiv_comp_algebraMap hJ hf) (fun z => stalkIdeal_comap A.boundary f z)
    (fun ℓ g hg => ⟨ℓ, g, hg, rfl⟩) fun i N _ hi z T _ _ hfix => by
      change liftSeries (blowupFieldEquiv hJ hf) (A.flow i) (blowupFieldEquiv hJ hf _) = _
      rw [liftSeries_apply, hfix i hi, map_C]
      rfl

/-- **The frame on a normalized blowup along a stable ideal** (item PC.10f). If `A` fixes the powers of its boundary then so does `A_Y`. -/
theorem fixesBoundaryPow_blowupFrame {A : LinkFrame.{u} k} {J : A.X.IdealSheafData}
    {Y : Scheme.{u}} {f : Y ⟶ A.X} [IsIntegral Y] (hA : A.FixesBoundaryPow)
    (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) :
    (blowupFrame hint hJ hf).FixesBoundaryPow :=
  fixesBoundaryPow_blowupFrameOf hA hint hJ hf _

section Round

variable {A : LinkFrame.{u} k} (θ : A.X.functionField →+* PowerSeries A.X.functionField)
  (hθ : ∀ g, constantCoeff (θ g) = g) (v : Patching.Var) {Λ r : ℝ} (hr : 0 < r) (hrΛ : r ≤ Λ)
  (hC1 : ∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
    coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ))
  (hC3 : ∀ z, FlowBounded θ Λ A.boundary z)

/-- **Round frames** `A(θ, r)` (Definition 11.4.5). If `A` fixes the powers of its boundary, and, when `r = e^(-N)` with `N ≥ 1`, the flow `θ` fixes every homogeneous generator of `π^N` that the flows of `A` of radius `e^(-N)` fix, then `A(θ, r)` fixes the powers of its boundary. The old flows are carried, and the new flow `φ` with `φ_m(g) = t^m θ_m(g)` fixes `ι T` when `θ` fixes `T`. -/
theorem fixesBoundaryPow_roundFrame (hA : A.FixesBoundaryPow)
    (hθfix : ∀ N : ℕ, 1 ≤ N → r = Real.exp (-(N : ℝ)) →
      ∀ (z : A.X) (T : A.X.presheaf.stalk z),
        (∃ ℓ, algebraMap _ A.X.functionField T ∈ A.weight ℓ) →
        stalkIdeal A.boundary z ^ N = Ideal.span {T} →
        (∀ i, A.radius i = Real.exp (-(N : ℝ)) →
          A.flow i (algebraMap _ A.X.functionField T) =
            PowerSeries.C (algebraMap _ A.X.functionField T)) →
        θ (algebraMap _ A.X.functionField T) = PowerSeries.C (algebraMap _ A.X.functionField T)) :
    (A.roundFrame θ hθ v hr hrΛ hC1 hC3).FixesBoundaryPow := by
  refine hA.of_map (B := A.roundFrame θ hθ v hr hrΛ hC1 hC3)
    (𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X) ↘ A.X)
    (affineSpaceFieldMap _ A.X) (affineSpaceFieldMap_comp_algebraMap _)
    (fun z => stalkIdeal_comap A.boundary _ z) (fun ℓ g hg => ?_) fun i N hN hi z T hT hgen hfix => ?_
  · refine ⟨(A.cubeIndexEquiv {v}).symm (ℓ, 0), ?_⟩
    change _ ∈ A.cubeWeight _ (A.cubeIndexEquiv {v} _)
    rw [AddEquiv.apply_symm_apply]
    exact ⟨g, hg, by simp <;> rfl⟩
  set F := algebraMap _ A.X.functionField T
  induction i using Fin.lastCases with
  | last =>
    rw [roundFrame_radius_last] at hi
    have key : A.roundFlow _ (roundVar v) θ hθ (affineSpaceFieldMap _ A.X F) =
        PowerSeries.C (affineSpaceFieldMap (ULift.{u} ({v} : Finset Patching.Var)) A.X F) := by
      ext m
      rw [coeff_roundFlow_map, hθfix N hN hi _ T hT hgen hfix, coeff_C, coeff_C]
      split_ifs with hm
      · rw [hm, pow_zero, one_mul]
      · rw [map_zero, mul_zero]
    rw [roundFrame_flow_last]
    exact key
  | cast i =>
    rw [roundFrame_radius_castSucc] at hi
    have key : A.cubeFlow (ULift.{u} ({v} : Finset Patching.Var)) i (affineSpaceFieldMap _ A.X F) =
        PowerSeries.C (affineSpaceFieldMap (ULift.{u} ({v} : Finset Patching.Var)) A.X F) := by
      rw [cubeFlow_map, hfix i hi, map_C]
    rw [roundFrame_flow_castSucc]
    exact key

/-- **Round frames of radius `1`.** If `A` fixes the powers of its boundary then so does `A(θ, 1)`: the new flow has level `0`, so nothing is asked of `θ`. -/
theorem fixesBoundaryPow_roundFrame_of_radius_one (hA : A.FixesBoundaryPow) (hr1 : r = 1) :
    (A.roundFrame θ hθ v hr hrΛ hC1 hC3).FixesBoundaryPow :=
  fixesBoundaryPow_roundFrame θ hθ v hr hrΛ hC1 hC3 hA fun _ hN hrN =>
    (exp_neg_natCast_ne_one hN (hrN.symm.trans hr1)).elim

end Round

end LinkFrame

end Singularity
