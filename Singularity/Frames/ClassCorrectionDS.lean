/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CentreHomChart
import Singularity.Frames.ClassChartDS
import Singularity.Frames.ClassCorrection
import Singularity.Frames.ClassCorrectionControl
import Singularity.Frames.WallFracModel

/-!
# The uniform class correction

This file belongs to the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432), PR 8f. Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, let `𝔟` be a stable ideal sheaf of `X_T`, `c = (t_v) + π^(N_v)` the coordinate ideal and `N > 0`. There is one stable ideal sheaf `R'` such that `(W0)` and goodness hold for `𝔟 c R'`, and `𝔟 c ▷_u R'` holds when `𝔟 c` has class zero at `u`, at every point `u` of the cube link which is graded in `t_v` and at which the centres of the normalized blowups along `𝔟 c` carry homogeneous charts (`CentreHasHomChart`).

The ideal `R'` is the class correction of PR 8d for a normalized blowup `ρ` along `𝔟 c` fixed once and for all. Its stalks at the centres over the cube link are `w^M'` times the class product of the wall model, so the construction of step (DS) (PR 8e2c) gives fraction models with homogeneous charts on every normalized blowup along `𝔟 c R'`, and `Restricts.classZeroAt_isGoodAt_of_fracModel` (PR 8e3) concludes. The same stalks give `𝔟 c ▷_u R'` at points of class zero by `controlsAt_classCorrection` (lemma P2b).

## Main results

* `Singularity.LinkFrame.CubeFrame.Restricts.exists_classCorrection`: a stable `R'` with `(W0)` and goodness for `𝔟 c R'`, and control of `R'` by `𝔟 c` at points of class zero, at every graded point of the cube link with homogeneous charts at the centres.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

/-- **The uniform class correction** (step (DS) of item PC.5c.2, PR 8f). Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `A` have the chain conditions, `𝔟` be stable and `N > 0`. Then there is a stable `R'` such that at every point `u` of the cube link which is graded in `t_v` and at which every wall model at the centres over `û` of the normalized blowups along `𝔟 c` has a homogeneous chart of the right class, `(W0)` holds for `𝔟 c R'`, `𝔟 c R'` is good, and `𝔟 c ▷_u R'` when `𝔟 c` has class zero at `u`. -/
theorem Restricts.exists_classCorrection [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (hA : A.ChainConditions) (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {𝔟 : C.frame.X.IdealSheafData} (h𝔟 : C.frame.IsStable 𝔟) (N : ℕ) [NeZero N] :
    ∃ R' : C.frame.X.IdealSheafData, C.frame.IsStable R' ∧
      ∀ ⦃u : C.frame.Link⦄, C.IsCoordGraded C₀ q v u → u ∈ C.cubeLink →
        C.CentreHasHomChart κ v (𝔟 * C.coordIdeal v) u N →
        C.ClassZeroAt κ v (𝔟 * C.coordIdeal v * R') u ∧
          C.IsGoodAt p (𝔟 * C.coordIdeal v * R') u ∧
          (C.ClassZeroAt κ v (𝔟 * C.coordIdeal v) u →
            C.ControlsAt p (𝔟 * C.coordIdeal v) R' u) := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  have : IsNoetherian C.frame.X := Reduction.isNoetherian_of_isVariety C.frame.toBase
  have hπ : IsNowhereDense (C.frame.boundary.support : Set C.frame.X) :=
    isNowhereDense_support_of_invertible C.frame.boundary_invertible
  have h𝔞 : C.frame.IsStable (𝔟 * C.coordIdeal v) := h𝔟.mul (C.isStable_coordIdeal v)
  -- Fix one normalized blowup along `𝔟 c`; the exponent `k₀` of the class chains is read on it.
  obtain ⟨Z, ρ, hρ⟩ := exists_isNormalizedBlowup C.frame.X C.frame.toBase
    (𝔟 * C.coordIdeal v) (hπ.mono h𝔞.2.1)
  obtain ⟨k₀, hk₀⟩ := hq.exists_pullbackIdealAt_classCorrection_eq hκ hv hT h𝔟 N hρ
  have hR' := hq.isStable_classCorrection hA hv h𝔞 N k₀
  refine ⟨_, hR', fun u hu hul hcentre => ?_⟩
  obtain ⟨hW0, hgood⟩ := hq.classZeroAt_isGoodAt_of_fracModel hk hκ hv hT (h𝔞.mul hR')
    (hq.exists_fracModel_homChart hκ hv hT h𝔟 hR' hρ hu hcentre (hk₀ hu hul))
  exact ⟨hW0, hgood, fun hW0' =>
    controlsAt_classCorrection hk h𝔞 hρ hW0' hcentre (hk₀ hu hul)⟩

end LinkFrame.CubeFrame

end Singularity
