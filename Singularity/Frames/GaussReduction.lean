/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainGauss
import Singularity.Frames.Reduction

/-!
# Theorem 11.2.4 with clause (d) at Gauss points only

Clause (R2) of property (R) at a point `w` of the link mentions `w` only through its level fibre, as clause (R1) does (`LinkFrame.chartNearFibreAt_congr`). So (R2) at `w` is (R2) at the Gauss point `ŵ` of `w`, and property (R) at a valuative Gauss point `ŵ` gives P4 and P8 at every point `z` of `L_∅` over `w` (Proposition 11.4.1). Clause (d) of Statement P is then needed only at the points `z` whose Gauss point is not valuative. This file states that narrowed clause (d) as `GaussNonValuative` and proves Theorem 11.2.4 from Statement P with it in place of clause (d).

## Main results

* `LinkFrame.chartsOverBoxesAt_congr`, `LinkFrame.chartsOverBoxesAt_iff_chainGaussLink`: (R2) at `w` depends only on the level fibre of `w`, and is (R2) at `ŵ`.
* `LinkFrame.FrameSystem.localBoxAt_of_chainGaussLink`: (R2) at `ŵ` gives P4 at `z`.
* `LinkFrame.FrameSystem.GaussNonValuative`: clause (d) of Statement P at the points whose Gauss point is not valuative.
* `LinkFrame.FrameSystem.localBoxAt_and_chartsNearFibreAt`: P4 and P8 at every point of `L_∅`.
* `FramePatchingGaussOver`, `hasGlobalR_of_framePatchingGaussOver`: Statement P with the narrowed clause (d) gives Theorem 11.2.4.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- Clause (R2) at `w` depends on `w` only through its level fibre. -/
theorem chartsOverBoxesAt_congr {p : ℕ} {w w' : A.Link} (h : A.levelFibre w = A.levelFibre w') :
    A.ChartsOverBoxesAt p w ↔ A.ChartsOverBoxesAt p w' := by
  simp only [ChartsOverBoxesAt, ChartsOverBoxesAtDepth, h]

/-- Clause (R2) at `w` is clause (R2) at the Gauss point `ŵ`. -/
theorem chartsOverBoxesAt_iff_chainGaussLink (p : ℕ) (w : A.Link) :
    A.ChartsOverBoxesAt p w ↔ A.ChartsOverBoxesAt p (chainGaussLink w) :=
  chartsOverBoxesAt_congr (levelFibre_eq_of_mem (chainGaussLink_mem_levelFibre w)).symm

namespace FrameSystem

variable {p : ℕ} (G : A.FrameSystem p)

/-- Proposition 11.4.1, P4 at `z` from clause (R2) at the Gauss point `ŵ` of the image `w` of `z` in the link. -/
theorem localBoxAt_of_chainGaussLink {z : G.sys.L ∅}
    (h : A.ChartsOverBoxesAt p (chainGaussLink (G.link z))) : G.sys.LocalBoxAt z :=
  G.localBoxAt ((chartsOverBoxesAt_iff_chainGaussLink p (G.link z)).2 h)

/-- Clause (d) of Statement P at the points whose Gauss point is not valuative (Question 11.4.2 for these points). If every frame of `B_cl(A)` has property (R) at the valuative points of its link and global property (R), then P4 and P8 hold at every point `z` of `L_∅` such that the Gauss point `ŵ` of the image `w` of `z` in the link is not valuative. -/
def GaussNonValuative : Prop :=
  (∀ B ∈ A.closureClass, B.HasPropertyRAtValuative p ∧ B.HasGlobalR p) →
    ∀ z : G.sys.L ∅, ¬ (chainGaussLink (G.link z)).IsValuative →
      G.sys.LocalBoxAt z ∧ G.sys.ChartsNearFibreAt z

/-- Proposition 11.4.1 at Gauss points with the narrowed clause (d): P4 and P8 hold at every point `z` of `L_∅`. If `ŵ` is valuative, property (R) at `ŵ` gives (R1) and (R2) at `ŵ`, hence at `w`; otherwise the narrowed clause (d) gives them. -/
theorem localBoxAt_and_chartsNearFibreAt (hR : A.HasPropertyRAtValuative p)
    (hcl : ∀ B ∈ A.closureClass, B.HasPropertyRAtValuative p ∧ B.HasGlobalR p)
    (hg : G.GaussNonValuative) (z : G.sys.L ∅) :
    G.sys.LocalBoxAt z ∧ G.sys.ChartsNearFibreAt z := by
  by_cases hz : (chainGaussLink (G.link z)).IsValuative
  · have h := hR _ hz
    exact ⟨G.localBoxAt_of_chainGaussLink h.chartsOverBoxes,
      G.chartsNearFibreAt ((chartNearFibreAt_iff_chainGaussLink p (G.link z)).2 h.chartNearFibre)⟩
  · exact hg hcl z hz

end FrameSystem

end LinkFrame

/-- Statement `P_n(k)` with clause (d) at Gauss points: Statement `P_n(k)` (`FramePatchingOver`) with clause (d) replaced by `GaussNonValuative`, which asks for P4 and P8 only at the points of `L_∅` whose Gauss point is not valuative. -/
def FramePatchingGaussOver (p n : ℕ) (k : Type u) [Field k] : Prop :=
  ∀ A : LinkFrame.{u} k, A.n ≤ n → ∃ G : A.FrameSystem p,
    G.sys.Gluing ∧ G.sys.SliceGluing ∧ G.GaussNonValuative ∧ G.Round ∧
      G.CodimZero ∧ G.Closure

/-- Theorem 11.2.4 over the field `k` from Statement `P_n(k)` with clause (d) at Gauss points. The induction is that of `hasGlobalR_of_hasPropertyRAt_over`, on `μ(A)` over the frames with `n(A) ≤ n`; P4 and P8 come from `localBoxAt_and_chartsNearFibreAt`. -/
theorem hasGlobalR_of_framePatchingGaussOver {p n : ℕ} {k : Type u} [Field k]
    (hP : FramePatchingGaussOver p n k) (hR : PropertyRAtInDim p n k) (A : LinkFrame.{u} k)
    (hA : A.n ≤ n) : A.HasGlobalR p := by
  refine lex_induction (F := {A : LinkFrame.{u} k // A.n ≤ n}) (fun B => B.1.mu)
    (P := fun B => B.1.HasGlobalR p) (fun B ih => ?_) ⟨A, hA⟩
  obtain ⟨A, hA⟩ := B
  obtain ⟨G, hglue, hslice, hgnv, hrd, hcz, hcl⟩ := hP A hA
  have hcl' : ∀ C ∈ A.closureClass, C.HasPropertyRAtValuative p ∧ C.HasGlobalR p :=
    fun C hC => ⟨hR C (hC.1.trans hA),
      ih ⟨C, hC.1.trans hA⟩ (LinkFrame.mu_lt_of_mem_closureClass hC)⟩
  have hpt := G.localBoxAt_and_chartsNearFibreAt (hR A hA) hcl' hgnv
  have hext : G.sys.Extension ∧ G.sys.FamilyPrincipalization := by
    rcases Nat.eq_zero_or_pos A.m with h0 | hpos
    · exact hcz h0 (hR A hA)
    · exact hrd hpos (hR A hA) fun C hC =>
        ih ⟨C, hC.1.le.trans hA⟩ (LinkFrame.mu_lt_of_mem_roundClass hC)
  exact G.hasGlobalR
    { gluing := hglue
      sliceGluing := hslice
      rationalRank := G.rationalRank
      localBox := fun i z => (hpt z).1 i
      extension := hext.1
      thickening := hcl fun C hC => (hcl' C hC).2
      familyPrincipalization := hext.2
      chartsNearFibres := fun z => (hpt z).2 }

end Singularity
