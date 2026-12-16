/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCells
import Singularity.Frames.StableLogResolution
import Singularity.Frames.WallControl
import Singularity.Link.ToricResolutionSnc

/-!
# Log refinements for the cube boundary over the region

For Statement P (node SG0V10110G), item PC.9 (Theorem 7.12 of Volume 10, step T7b), on issue #1432. Let `C` be a cube frame with boundary `π`, cube boundary `π_S = π ∏_{v ∈ S} t_v` and region `CubeFrame.Region`, and let `g : Z ⟶ X_S` and `z ∈ Z`. At a point `z` of the region, `π^(N_v) 𝒪_{Z,z} ⊆ t_v 𝒪_{Z,z}` for every `v`, so `π^(1 + ∑ N_v) 𝒪_{Z,z} ⊆ π_S 𝒪_{Z,z} ⊆ π 𝒪_{Z,z}`, and the two ideals have the same radical. A log chart only sees the radical of its ideal (`LogChart.ofRadicalEq`), and so does the reduced support, so at `z` the local ring is log regular for `π_S` exactly when it is log regular for `π`, and `z` is an snc point of `π_S` exactly when it is an snc point of `π`.

So a log refinement `Ξ₁` of `Ξ` for `π` is a log refinement for `π_S` over the region. The open set `U` and the ideal sheaf `𝔞` are the same. `U` is the log regular locus of `π`, which contains the log regular points of `π_S` in the region. A boundary section for `π` is one for `π_S`: a section invertible off `V(π)` is invertible off `V(π ∏ t_v) ⊇ V(π)`, that is `π_S 𝒪_{Z,z} ⊆ π 𝒪_{Z,z} ⊆ √(a)`.

## Main results

* `CubeFrame.radical_pullbackIdealAt_cubeBoundary`: `√(π_S 𝒪_{Z,z}) = √(π 𝒪_{Z,z})` in the region.
* `CubeFrame.isLogRegularAt_comap_cubeBoundary_iff`, `CubeFrame.isSncPointOf_comap_cubeBoundary_iff`: log regular points and snc points for `π_S` and for `π` agree in the region.
* `IsLogRefinement.isLogRefinementOn_region`: a log refinement for `π` is a log refinement for `π_S` over the region.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}
  (C : A.CubeFrame S) {Z : Scheme.{u}}

/-- The cube boundary `π_S = π ∏ t_v` extends into the extension of the boundary `π`. -/
theorem pullbackIdealAt_cubeBoundary_le (g : Z ⟶ C.frame.X) (z : Z) :
    pullbackIdealAt g C.cubeBoundary z ≤ pullbackIdealAt g C.frame.boundary z := by
  unfold pullbackIdealAt
  refine Ideal.map_mono ?_
  rw [cubeBoundary, stalkIdeal_mul]
  exact Ideal.mul_le_left

/-- In the region, the extensions of the cube boundary `π_S = π ∏ t_v` and of the boundary `π` have the same radical: `π^(N_v) ⊆ (t_v)` for every `v` gives `π^(1 + ∑ N_v) ⊆ π_S ⊆ π`. -/
theorem radical_pullbackIdealAt_cubeBoundary {g : Z ⟶ C.frame.X} {z : Z} (hz : C.Region g z) :
    (pullbackIdealAt g C.cubeBoundary z).radical =
      (pullbackIdealAt g C.frame.boundary z).radical := by
  refine le_antisymm (Ideal.radical_mono (C.pullbackIdealAt_cubeBoundary_le g z)) ?_
  set P := pullbackIdealAt g C.frame.boundary z
  set n : S → ℕ := fun v => ⌈(v : Patching.Var).bound⌉₊
  have hP : ∀ v, P ^ n v ≤ Ideal.span
      {(g.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (g z) trivial (C.coord v))} := fun v => by
    have := hz v
    simp only [pullbackIdealAt, stalkIdeal_pow, Ideal.map_pow] at this
    exact this
  have hcube : pullbackIdealAt g C.cubeBoundary z = P * Ideal.span
      {∏ v, (g.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (g z) trivial (C.coord v))} := by
    rw [cubeBoundary, pullbackIdealAt, stalkIdeal_mul, Ideal.map_mul,
      stalkIdeal_ofIdealTop_span_singleton, Ideal.map_span, Set.image_singleton, map_prod,
      map_prod]
    rfl
  calc P.radical = (P ^ (∑ v, n v + 1)).radical := (Ideal.radical_pow P (by omega)).symm
    _ ≤ _ := Ideal.radical_mono ?_
  rw [hcube, pow_succ', ← Finset.prod_pow_eq_pow_sum, ← Ideal.prod_span_singleton]
  exact Ideal.mul_mono_right (Finset.prod_le_prod fun v _ => hP v)

/-- In the region, the local ring at `z` is log regular for the cube boundary `π_S` exactly when it is log regular for the boundary `π`: a log chart only sees the radical of its ideal. -/
theorem isLogRegularAt_comap_cubeBoundary_iff {g : Z ⟶ C.frame.X} {z : Z} (hz : C.Region g z) :
    IsLogRegularAt (C.cubeBoundary.comap g) z ↔ IsLogRegularAt (C.frame.boundary.comap g) z := by
  have h := C.radical_pullbackIdealAt_cubeBoundary hz
  simp only [IsLogRegularAt, IsLogRegular, stalkIdeal_comap]
  exact ⟨fun ⟨L⟩ => ⟨L.ofRadicalEq h⟩, fun ⟨L⟩ => ⟨L.ofRadicalEq h.symm⟩⟩

/-- In the region, `z` is an snc point of the cube boundary `π_S` exactly when it is an snc point of the boundary `π`: the reduced supports have the same stalk at `z`. -/
theorem isSncPointOf_comap_cubeBoundary_iff {g : Z ⟶ C.frame.X} {z : Z} (hz : C.Region g z) :
    IsSncPointOf (C.cubeBoundary.comap g) z ↔ IsSncPointOf (C.frame.boundary.comap g) z := by
  simp only [IsSncPointOf, Scheme.IdealSheafData.vanishingIdeal_support, Fan.stalkIdeal_radical,
    stalkIdeal_comap, C.radical_pullbackIdealAt_cubeBoundary hz]

end LinkFrame.CubeFrame

/-- **A log refinement for the boundary is one for the cube boundary over the region** (Theorem 7.12 of Volume 10). If `Ξ₁` is a log refinement of `Ξ` for the boundary `π` of the cube frame `C`, then it is a log refinement of `Ξ` for the cube boundary `π_S = π ∏ t_v` over `CubeFrame.Region`, with the same open set `U` and ideal sheaf `𝔞`. In the region the log regular points of `π_S` are log regular for `π`, so they lie in `U`, and a boundary section for `π` is one for `π_S`, since `π_S ⊆ π`. -/
theorem IsLogRefinement.isLogRefinementOn_region {k : Type u} [Field k] {A : LinkFrame.{u} k}
    {S : Finset Patching.Var} (C : A.CubeFrame S) {Ξ Ξ₁ : C.frame.X.IdealSheafData}
    (hl : IsLogRefinement C.frame.boundary Ξ Ξ₁) :
    IsLogRefinementOn C.cubeBoundary Ξ Ξ₁ C.Region := fun Z g hg => by
  obtain ⟨Y, f, q, hf, hqf, U, hU, 𝔞, hq, h𝔞⟩ := hl Z g hg
  refine ⟨Y, f, q, hf, hqf, U, fun z hz hR => ?_, 𝔞, hq, fun z => ?_⟩
  · rw [← SetLike.mem_coe, hU]
    exact (C.isLogRegularAt_comap_cubeBoundary_iff hR).1 hz
  · obtain ⟨G, hG, hG'⟩ := h𝔞 z
    exact ⟨G, fun a ha => (C.pullbackIdealAt_cubeBoundary_le (U.ι ≫ g) z).trans (hG a ha), hG'⟩

end Singularity
