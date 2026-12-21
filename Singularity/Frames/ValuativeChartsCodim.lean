/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainGauss
import Singularity.Frames.FramePatchingCodimFlatProof
import Singularity.Patching.FibreCharts

/-!
# Charts near the level fibre at valuative points from cube charts

This file reduces clause (R1) at a valuative point `w` of the link of a frame `A` with the chain conditions, under the induction hypothesis of the triple induction, to charts on a cube that see a log function at the points over the level fibre of the Gauss point `ŵ` where the cube coordinates are frozen. The neighbourhood of the level fibre comes from slice gluing P2 and independent thickening P6 of the patching system `G(A)` (`PatchingSystem.exists_levelFibre_subset_interior_vis`), so the charts are only needed pointwise.

P8 for a frame system and (R1) on the link are equivalent: `FrameSystem.chartsNearFibreAt` gives one direction, and `FrameSystem.chartNearFibreAt_link_of_chartsNearFibreAt` gives the other, since the log functions on `L_∅` are the multiples of `log |J|` for stable `J`.

## Main definitions

* `LinkFrame.FrameSystem.CubeChartsAt`: for every log function `f` on `L_∅`, a model on some `L_U` sees `f` at the points over the level fibre of `z` where the coordinates `ℓ_u`, `u ∈ U`, take fixed values in `(-N_u, 0)`.
* `LinkFrame.CubeChartsValuativeFlatOver`: such charts at the Gauss points of the valuative points of the link.

## Main results

* `LinkFrame.FrameSystem.mem_levelFibre_of_link_mem`: the level fibres of `L_∅` are the preimages of the level fibres of the link.
* `LinkFrame.FrameSystem.chartNearFibreAt_link_of_chartsNearFibreAt`: (R1) on the link from P8.
* `LinkFrame.FrameSystem.chartsNearFibreAt_of_cubeChartsAt`: P8 from cube charts, with P2 and P6.
* `LinkFrame.chartNearFibreAt_of_cubeChartsAt_chainGaussLink`: (R1) at `w` from cube charts at `ŵ`.
* `LinkFrame.chartNearFibreAt_valuative_of_thickening_of_cubeCharts`: (R1) at every valuative point under the induction hypothesis, from P6 under the induction hypothesis and `CubeChartsValuativeFlatOver`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace LinkFrame

section Charts

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

namespace FrameSystem

variable {p : ℕ} (G : A.FrameSystem p)

/-- A point of `L_∅` whose image lies in the level fibre of the image of `z` lies in the level fibre of `z`, since every log function on `L_∅` is a multiple of some `log |J|`. -/
theorem mem_levelFibre_of_link_mem {z z' : G.sys.L ∅}
    (h : G.link z' ∈ A.levelFibre (G.link z)) : z' ∈ G.sys.levelFibre z := by
  intro f hf
  obtain ⟨q, J, -, hJ, rfl⟩ := (G.mem_Φ_iff f).mp hf
  show (q : ℝ) * Real.log ((G.link z').idealNorm J) = (q : ℝ) * Real.log ((G.link z).idealNorm J)
  rw [h J hJ]

/-- (R1) at the image of `z` in the link from P8 at `z`. The model that sees `log |J|` near the level fibre of `z` controls `J` on the image of that neighbourhood. -/
theorem chartNearFibreAt_link_of_chartsNearFibreAt {z : G.sys.L ∅}
    (h : G.sys.ChartsNearFibreAt z) : A.ChartNearFibreAt p (G.link z) := by
  intro J hJ
  obtain ⟨s, hs⟩ := h _ (G.log_mem_Φ hJ)
  refine ⟨G.ideal s, G.isStable_ideal s,
    G.link '' interior (G.sys.Vis s fun z => Real.log ((G.link z).idealNorm J)),
    G.link.isOpenMap _ isOpen_interior, fun w hw => ?_, ?_⟩
  · refine ⟨G.link.symm w, hs (G.mem_levelFibre_of_link_mem ?_), G.link.apply_symm_apply w⟩
    rw [G.link.apply_symm_apply]
    exact hw
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := interior_subset hy
    rw [G.vis_eq s J hJ] at hy'
    exact hy'

/-- Charts on a cube at `z`: for every log function `f` on `L_∅`, some model on `L_U` sees `f` at every point over the level fibre of `z` where each coordinate `ℓ_u`, `u ∈ U`, equals a fixed `c_u ∈ (-N_u, 0)`. -/
def CubeChartsAt (z : G.sys.L ∅) : Prop :=
  ∀ f ∈ G.sys.Φ ∅, ∃ (U : Finset Patching.Var) (c : Patching.Var → ℝ) (W : G.sys.M U),
    (∀ u ∈ U, -u.bound < c u ∧ c u < 0) ∧
    ∀ y : G.sys.L U, G.sys.base y ∈ G.sys.levelFibre z → (∀ u ∈ U, G.sys.coord U u y = c u) →
      y ∈ G.sys.Vis W (fun y => f (G.sys.base y))

/-- P8 at `z` from charts on a cube at `z`, with slice gluing P2 and independent thickening P6. -/
theorem chartsNearFibreAt_of_cubeChartsAt (hslice : G.sys.SliceGluing)
    (hthick : G.sys.Thickening) {z : G.sys.L ∅} (h : G.CubeChartsAt z) :
    G.sys.ChartsNearFibreAt z := fun f hf =>
  let ⟨_, _, W, hc, hW⟩ := h f hf
  Patching.PatchingSystem.exists_levelFibre_subset_interior_vis hslice hthick hf W hc hW

/-- (R1) at a point `w` of the link from charts on a cube at its preimage in `L_∅`, with P2 and P6. -/
theorem chartNearFibreAt_of_cubeChartsAt (hslice : G.sys.SliceGluing)
    (hthick : G.sys.Thickening) {w : A.Link} (h : G.CubeChartsAt (G.link.symm w)) :
    A.ChartNearFibreAt p w := by
  have hR := G.chartNearFibreAt_link_of_chartsNearFibreAt
    (G.chartsNearFibreAt_of_cubeChartsAt hslice hthick h)
  rwa [G.link.apply_symm_apply] at hR

end FrameSystem

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- (R1) at `w` for a frame with the chain conditions, from charts on a cube at the Gauss point `ŵ` in the patching system `G(A)` and P6 for `G(A)`. P2 holds by the chain conditions. -/
theorem chartNearFibreAt_of_cubeChartsAt_chainGaussLink (hk : IsFFiniteField k p)
    (hA : A.ChainConditions) (hthick : (A.gaussFrameSystem hk).sys.Thickening) {w : A.Link}
    (h : (A.gaussFrameSystem hk).CubeChartsAt
      ((A.gaussFrameSystem hk).link.symm (chainGaussLink w))) :
    A.ChartNearFibreAt p w :=
  (chartNearFibreAt_iff_chainGaussLink p w).2
    ((A.gaussFrameSystem hk).chartNearFibreAt_of_cubeChartsAt
      (frameSystemOf_sliceGluing_of_chainConditions _ hk _ hA) hthick h)

end Charts

/-- Charts on a cube at the Gauss points of the valuative points. For F-finite `k`, under Statements `M_n(k)`, `F_n(k)` and `C♭_n(k)`, for every frame `A` with the chain conditions, `n(A) ≤ n`, a codimension bound `m` and the induction hypothesis `CodimSmallerR`, and every valuative point `w` of the link, `G(A)` has charts on a cube at `ŵ`. -/
def CubeChartsValuativeFlatOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] :
    Prop :=
  ∀ hk : IsFFiniteField k p, LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
    A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
      A.CodimSmallerR p LinkFrame.ChainConditions m → ∀ w : A.Link, w.IsValuative →
        (A.gaussFrameSystem hk).CubeChartsAt
          ((A.gaussFrameSystem hk).link.symm (chainGaussLink w))

section Valuative

variable {k : Type u} [Field k] {p n : ℕ} [Fact p.Prime] [CharP k p]

/-- Theorem 13.13 of the source at the valuative points, from P6 under the induction hypothesis (the clause `h6` of `framePatchingCodimFlatOver_of_codimClauses`) and charts on a cube at the Gauss points. -/
theorem chartNearFibreAt_valuative_of_thickening_of_cubeCharts
    (hT : ∀ hk : IsFFiniteField k p, LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m → (A.gaussFrameSystem hk).sys.Thickening)
    (hC : CubeChartsValuativeFlatOver p n k) :
    IsFFiniteField k p → LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w : A.Link, w.IsValuative → A.ChartNearFibreAt p w :=
  fun hk hL A hA hn m hm hsm w hw =>
    chartNearFibreAt_of_cubeChartsAt_chainGaussLink hk hA (hT hk hL A hA hn m hm hsm)
      (hC hk hL A hA hn m hm hsm w hw)

end Valuative

end LinkFrame

end Singularity
