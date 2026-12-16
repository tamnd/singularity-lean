/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeFrameExists
import Singularity.Frames.CubeMaps
import Singularity.Frames.CubeModel
import Singularity.Frames.PropertyRCases

/-!
# Clause (R2) from cube conclusions

This file is a step of item PC.8 of Statement P on issue #1432, P4 at valuative points (Proposition 11.4.1 of Volume 10 of the handbook). Clause (R2) of property (R) at a point `w` of the link, at depth `i`, asks for charts over every box `B` for the data `(Q, C, Ξ, J, J₀)` with its hypotheses (`LinkFrame.ChartsOverBoxesAtDepth`). The cube conclusion of Definition 14.4 (`LinkFrame.CubeFrame.IsCubeConclusion`) for the cube frame `C` of `[i]`, with the set of log radii whose cube coordinates lie in `Q`, gives these charts over every box at once.

* The auxiliary variables `U` and the log radii `c` are those of the cube conclusion. The cube frame for `[i] ∪ U` is the cube frame of Definition 11.1.7 (`LinkFrame.cubeFrame`), which restricts to `C` along `q_{[i], [i] ∪ U}` (`LinkFrame.CubeFrame.restricts_restrictMap`).
* A box has `-1 < lo_l ≤ hi_l < 0`, so a point with `ℓ_l ∈ [lo_l, hi_l]` for `l < i` has `ℓ_v ∈ (-1, 0)` on `[i]`, as the cube conclusion asks.
* If the cube coordinates of `z` lie in `Q`, the log coordinates of `z` themselves are a point of the set of log radii that agrees with `z` on `[i]`.

So (R2) at `w` holds once each depth `i ≥ 1` has a cube conclusion for the data of (R2), since depth `0` holds at every point (`LinkFrame.chartsOverBoxesAtDepth_zero`).

## Main definitions

* `LinkFrame.cubeRadiiSet`: the log radii on all variables whose cube coordinates lie in `Q`.

## Main results

* `LinkFrame.CubeFrame.IsCubeConclusion.chartsOverBox`: a cube conclusion gives the charts of (R2) over every box.
* `LinkFrame.chartsOverBoxesAtDepth_of_isCubeConclusion`: (R2) at depth `i` from cube conclusions.
* `LinkFrame.chartsOverBoxesAt_of_isCubeConclusion`: (R2) from cube conclusions at every depth `i ≥ 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- The log radii `r` on all variables whose cube coordinates `(r_l)_{l < i}` lie in `Q`. -/
def cubeRadiiSet (i : ℕ) (Q : Set (Fin i → ℝ)) : Set (Patching.Var → ℝ) :=
  {r | (fun l : Fin i => r (Patching.Var.cube l)) ∈ Q}

/-- The cube conclusion for `C`, `w` and the log radii with cube coordinates in `Q` gives the charts of (R2) over the box `B`: the auxiliary variables and log radii of the cube conclusion, the cube frame for `[i] ∪ U` of Definition 11.1.7 with its map `q_{[i], [i] ∪ U}`, and the ideals of the cube conclusion for that frame. -/
theorem CubeFrame.IsCubeConclusion.chartsOverBox {p i : ℕ}
    {C : A.CubeFrame (Patching.cubeVars i)} {w : A.Link} {Q : Set (Fin i → ℝ)}
    {Ξ : C.frame.X.IdealSheafData} {J : A.X.IdealSheafData}
    (h : C.IsCubeConclusion p w (cubeRadiiSet i Q) Ξ J) (B : Patching.Box) :
    ∃ (U : Finset Patching.Var) (c : Patching.Var → ℝ)
      (C' : A.CubeFrame (Patching.cubeVars i ∪ U)) (q : C'.frame.X ⟶ C.frame.X),
      (∀ u ∈ U, u.IsAux) ∧ (∀ u ∈ U, -u.bound < c u ∧ c u < 0) ∧ C'.Restricts C q ∧
      ∃ Ξ' J' W : C'.frame.X.IdealSheafData, C'.frame.IsStable W ∧
        (∀ z, stalkIdeal Ξ' z = pullbackIdealAt q Ξ z) ∧
        (∀ z, stalkIdeal J' z = pullbackIdealAt C'.proj J z) ∧
        ∀ z ∈ C'.cubeLink, C'.IsOver (A.levelFibre w) z → (∀ u ∈ U, C'.logCoordOf u z = c u) →
          (∀ l < i, C'.logCoordOf (Patching.Var.cube l) z ∈ Set.Icc (B.lo l) (B.hi l)) →
          C'.ControlsAt p W J' z ∧ (C'.cubeCoords i z ∈ Q → C'.StableChartRel p Ξ' W z) := by
  obtain ⟨U, c, -, hU, hc, hC⟩ := h
  have hq := CubeFrame.restricts_restrictMap (A.cubeFrame (Patching.cubeVars i ∪ U)) C
    Finset.subset_union_left
  obtain ⟨Ξ', J', W, hW, hΞ', hJ', hz⟩ := hC _ _ hq
  refine ⟨U, c, _, _, hU, hc, hq, Ξ', J', W, hW, hΞ', hJ', fun z hzL hzF hzU hzB => ?_⟩
  refine (hz z hzL hzF hzU fun v hv => ?_).imp_right fun hrel hQ =>
    hrel ⟨fun v => (A.cubeFrame (Patching.cubeVars i ∪ U)).logCoordOf v z, hQ, fun _ _ => rfl⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hv
  have hB := hzB l (Finset.mem_range.1 hl)
  exact ⟨(B.neg_one_lt_lo l).trans_le hB.1, hB.2.trans_lt (B.hi_lt_zero l)⟩

/-- Clause (R2) at `w` at depth `i` from cube conclusions: if the data of (R2) at depth `i` with its hypotheses always have a cube conclusion for the log radii with cube coordinates in `Q`, then (R2) holds at `w` at depth `i`. -/
theorem chartsOverBoxesAtDepth_of_isCubeConclusion {p i : ℕ} {w : A.Link}
    (h : ∀ (Q : Set (Fin i → ℝ)) (C : A.CubeFrame (Patching.cubeVars i))
      (Ξ : C.frame.X.IdealSheafData) (J : A.X.IdealSheafData) (J₀ : C.frame.X.IdealSheafData),
      IsCompact Q → Q.Nonempty → (∀ r ∈ Q, ∀ l, -1 < r l ∧ r l < 0) → C.frame.IsStable Ξ →
      A.IsStable J → (∀ z, stalkIdeal J₀ z = pullbackIdealAt C.proj J z) →
      (∀ z ∈ C.cubeLink, C.IsOver (A.levelFibre w) z → C.cubeCoords i z ∈ Q →
        z ∈ interior {z' | z' ∈ C.cubeLink ∧ C.ControlsAt p Ξ J₀ z'}) →
      C.IsCubeConclusion p w (cubeRadiiSet i Q) Ξ J) :
    A.ChartsOverBoxesAtDepth p w i :=
  fun Q B C Ξ J J₀ hQ hQne hQr hΞ hJ hJ₀ hvis =>
    (h Q C Ξ J J₀ hQ hQne hQr hΞ hJ hJ₀ hvis).chartsOverBox B

/-- Clause (R2) at `w` from cube conclusions at every depth `i ≥ 1`. Depth `0` holds at every point (`chartsOverBoxesAtDepth_zero`). -/
theorem chartsOverBoxesAt_of_isCubeConclusion {p : ℕ} [Fact p.Prime] [CharP k p] {w : A.Link}
    (h : ∀ i, 0 < i → ∀ (Q : Set (Fin i → ℝ)) (C : A.CubeFrame (Patching.cubeVars i))
      (Ξ : C.frame.X.IdealSheafData) (J : A.X.IdealSheafData) (J₀ : C.frame.X.IdealSheafData),
      IsCompact Q → Q.Nonempty → (∀ r ∈ Q, ∀ l, -1 < r l ∧ r l < 0) → C.frame.IsStable Ξ →
      A.IsStable J → (∀ z, stalkIdeal J₀ z = pullbackIdealAt C.proj J z) →
      (∀ z ∈ C.cubeLink, C.IsOver (A.levelFibre w) z → C.cubeCoords i z ∈ Q →
        z ∈ interior {z' | z' ∈ C.cubeLink ∧ C.ControlsAt p Ξ J₀ z'}) →
      C.IsCubeConclusion p w (cubeRadiiSet i Q) Ξ J) :
    A.ChartsOverBoxesAt p w := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact A.chartsOverBoxesAtDepth_zero w
  · exact chartsOverBoxesAtDepth_of_isCubeConclusion (h i hi)

end LinkFrame

end Singularity
