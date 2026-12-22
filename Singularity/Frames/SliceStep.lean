/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.SliceGluingAssembly

/-!
# The slice step on the cube frames of a link frame

This file is PR4 (the slice step) of the plan for P7 (family principalization) for the patching system `G(A)` of a link frame `A` (item PC.11 of issue #1432). It is the per index slice step of step 6 of the proof of Proposition 10.8 of the notes on resolution of varieties (simultaneous slices at the walls).

Let `v ∉ S` and `T = S ∪ {v}`. For a point `w` of the cube `L_S` and a radius `σ` with `e^(-N_v) ≤ σ ≤ 1`, the Gauss point of radius `σ` over `w` is a point `sliceGaussPoint w` of the cube `L_T`. It lies over `w` and the coordinate `t_v` has norm `σ` there. The slice step is `CubeFrame.Restricts.exists_sliceGluing` for the map `X_T ⟶ X_S` of cube frames, with `M = 1`, stated at these points.

Unlike `LinkFrame.CubeSliceGluing`, the slice step only asks for control at the one Gauss point over `w`, not at every point of the slice over `w`.

## Main results

* `Singularity.LinkFrame.sliceGaussPoint`: the Gauss point of radius `σ` over a point of `L_S`, as a point of `L_T`.
* `Singularity.LinkFrame.frameProj_sliceGaussPoint`: it lies over `w`.
* `Singularity.LinkFrame.coordNorm_sliceGaussPoint`: the coordinate `t_v` has norm `σ` there.
* `Singularity.LinkFrame.exists_sliceStep`: the slice step.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}
  {v : Patching.Var}

/-- The Gauss point of radius `σ` over a point `w` of the cube `L_S`, as a point of the cube `L_T` for `T = S ∪ {v}`, when `e^(-N_v) ≤ σ ≤ 1`. -/
noncomputable def sliceGaussPoint (w : A.frameCube S) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hσv : Real.exp (-v.bound) ≤ σ) : A.frameCube (insert v S) :=
  ⟨(CubeFrame.restricts_restrictMap (A.cubeFrame (insert v S)) (A.cubeFrame S)
      (Finset.subset_insert v S)).gaussLink w.1 hσ₀ hσ₁,
    (CubeFrame.restricts_restrictMap (A.cubeFrame (insert v S)) (A.cubeFrame S)
      (Finset.subset_insert v S)).gaussLink_mem_cubeLink (v := ⟨v, Finset.mem_insert_self v S⟩)
      w.2 rfl hσ₀ hσ₁ hσv⟩

/-- The Gauss point over `w` lies over `w`. -/
theorem frameProj_sliceGaussPoint (w : A.frameCube S) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hσv : Real.exp (-v.bound) ≤ σ) :
    A.frameProj (Finset.subset_insert v S) (sliceGaussPoint w hσ₀ hσ₁ hσv) = w :=
  Subtype.ext ((CubeFrame.restricts_restrictMap (A.cubeFrame (insert v S)) (A.cubeFrame S)
    (Finset.subset_insert v S)).restrictLink_gaussLink w.1 hσ₀ hσ₁)

/-- The coordinate `t_v` has norm `σ` at the Gauss point of radius `σ` over `w`, for `v ∉ S`. -/
theorem coordNorm_sliceGaussPoint (hv : v ∉ S) (w : A.frameCube S) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hσ₁ : σ ≤ 1) (hσv : Real.exp (-v.bound) ≤ σ) :
    (A.cubeFrame (insert v S)).coordNorm ⟨v, Finset.mem_insert_self v S⟩
      (sliceGaussPoint w hσ₀ hσ₁ hσv).1 = σ :=
  (CubeFrame.restricts_restrictMap (A.cubeFrame (insert v S)) (A.cubeFrame S)
    (Finset.subset_insert v S)).coordNorm_gaussLink w.1 (v := ⟨v, Finset.mem_insert_self v S⟩) hv
    hσ₀ hσ₁

/-- **The slice step** (step 6 of the proof of Proposition 10.8, one index). Let `A` have the chain conditions, `v ∉ S`, `q : X_T ⟶ X_S` the map of cube frames for `T = S ∪ {v}`, `a`, `b`, `J`, `s₁`, `s₂` stable on `X_S`, `Ξ` stable on `X_T` and `N > 0`. Then there is a stable `r` on `X_S` with the following property. Let `w` be a point of `L_S` and `γ` the Gauss point of radius `σ` over `w`, with `e^(-N_v) ≤ σ ≤ 1` and `σ^N |a + b|_w = |a|_w`. If `Ξ` controls `q^* a`, `q^* b` and `q^* J` at `γ`, then `r ▷_w J`. If moreover `s ∈ {s₁, s₂}` satisfies `s ▷_w a` and `s ▷_w b`, and `Ξ` and `q^* s` control each other at `γ`, then `r ▷_w s` and `s ▷_w r`. -/
theorem exists_sliceStep [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (hA : A.ChainConditions) (hv : v ∉ S)
    {a b J s₁ s₂ : (A.cubeFrame S).frame.X.IdealSheafData} (ha : (A.cubeFrame S).frame.IsStable a)
    (hb : (A.cubeFrame S).frame.IsStable b) (hJ : (A.cubeFrame S).frame.IsStable J)
    (hs₁ : (A.cubeFrame S).frame.IsStable s₁) (hs₂ : (A.cubeFrame S).frame.IsStable s₂)
    {Ξ : (A.cubeFrame (insert v S)).frame.X.IdealSheafData}
    (hΞ : (A.cubeFrame (insert v S)).frame.IsStable Ξ) {N : ℕ} (hN : 0 < N) :
    ∃ r : (A.cubeFrame S).frame.X.IdealSheafData, (A.cubeFrame S).frame.IsStable r ∧
      ∀ (w : A.frameCube S) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
        (hσv : Real.exp (-v.bound) ≤ σ),
        σ ^ N * w.1.idealNorm (a ⊔ b) = w.1.idealNorm a →
        (A.cubeFrame (insert v S)).ControlsAt p Ξ
          (a.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S)))
          (sliceGaussPoint w hσ₀ hσ₁ hσv).1 →
        (A.cubeFrame (insert v S)).ControlsAt p Ξ
          (b.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S)))
          (sliceGaussPoint w hσ₀ hσ₁ hσv).1 →
        (A.cubeFrame (insert v S)).ControlsAt p Ξ
          (J.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S)))
          (sliceGaussPoint w hσ₀ hσ₁ hσv).1 →
        (A.cubeFrame S).ControlsAt p r J w.1 ∧
          ∀ s ∈ ({s₁, s₂} : Set (A.cubeFrame S).frame.X.IdealSheafData),
            (A.cubeFrame S).ControlsAt p s a w.1 → (A.cubeFrame S).ControlsAt p s b w.1 →
            (A.cubeFrame (insert v S)).ControlsAt p Ξ
              (s.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S)))
              (sliceGaussPoint w hσ₀ hσ₁ hσv).1 →
            (A.cubeFrame (insert v S)).ControlsAt p
              (s.comap (CubeFrame.restrictMap _ _ (Finset.subset_insert v S))) Ξ
              (sliceGaussPoint w hσ₀ hσ₁ hσv).1 →
            (A.cubeFrame S).ControlsAt p r s w.1 ∧ (A.cubeFrame S).ControlsAt p s r w.1 := by
  have hq := CubeFrame.restricts_restrictMap (A.cubeFrame (insert v S)) (A.cubeFrame S)
    (Finset.subset_insert v S)
  obtain ⟨-, -, -, κ, hκ⟩ := id hq
  obtain ⟨r, hr, hgl⟩ := hq.exists_sliceGluing (v := ⟨v, Finset.mem_insert_self v S⟩) hk hA hκ hv
    rfl ha hb hJ hs₁ hs₂ hΞ one_pos hN
  refine ⟨r, hr, fun w σ hσ₀ hσ₁ hσv hrel cA cB cJ => ?_⟩
  exact hgl w.1 w.2 hσ₀ hσ₁ hσv (by rwa [pow_one, pow_one]) cA cB cJ

end LinkFrame

end Singularity
