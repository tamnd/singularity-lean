/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FramePatchingCodimFlatProof
import Singularity.Frames.GaussReduction
import Singularity.Frames.MaxGauss

/-!
# P4 and P8 of the restated Statement P at maximal points

Clauses (R1) and (R2) of property (R) at a point `w` of the link mention `w` only through its level fibre (`LinkFrame.chartNearFibreAt_congr`, `LinkFrame.chartsOverBoxesAt_congr`). Every level fibre contains a point `x` that is maximal for the norms of ideal sheaves (`LinkFrame.exists_isMaximalInFibre`). If `x` is valuative, property (R) at `x` gives (R1) and (R2) at `w`, hence P4 and P8 at every point of `L_∅` over `w` (Proposition 11.4.1). So the clauses P4 and P8 of the restated Statement P (`h4` and `h8` of `framePatchingCodimOver_of_codimClauses` and of `framePatchingCodimFlatOver_of_codimClauses`) follow from property (R) at the valuative points and from (R1) and (R2) at the maximal points that are not valuative, under the same hypotheses as `h4` and `h8`. This file states that clause and proves `h4` and `h8` from it.

## Main definitions

* `GaussNonValuativeCodimOver`, `GaussNonValuativeCodimFlatOver`: (R1) and (R2) at every maximal point of the link that is not valuative, for the frames with the chain conditions under the codimension bound `m` and the induction hypothesis `CodimSmallerR`, from Statements `M_n(k)`, `F_n(k)` and `C_n(k)` (resp. C♭).

## Main results

* `LinkFrame.FrameSystem.localBoxAt_and_chartsNearFibreAt_of_maximal`: P4 and P8 at every point of `L_∅`.
* `localBoxAt_of_gaussNonValuativeCodimOver`, `chartsNearFibreAt_of_gaussNonValuativeCodimOver`: the clauses `h4` and `h8` of `framePatchingCodimOver_of_codimClauses`.
* `localBoxAt_of_gaussNonValuativeCodimFlatOver`, `chartsNearFibreAt_of_gaussNonValuativeCodimFlatOver`: the clauses `h4` and `h8` of `framePatchingCodimFlatOver_of_codimClauses`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- Proposition 11.4.1 at maximal points: P4 and P8 at every point `z` of `L_∅`, from property (R) at the valuative points of the link and from (R1) and (R2) at the maximal points of the level fibres that are not valuative. The image `w` of `z` in the link has a maximal point `x` in its level fibre, and (R1) and (R2) at `x` are (R1) and (R2) at `w`. -/
theorem FrameSystem.localBoxAt_and_chartsNearFibreAt_of_maximal {p : ℕ} (G : A.FrameSystem p)
    (hR : A.HasPropertyRAtValuative p)
    (h : ∀ x : A.Link, IsMaximalInFibre x → ¬ x.IsValuative →
      A.ChartNearFibreAt p x ∧ A.ChartsOverBoxesAt p x) (z : G.sys.L ∅) :
    G.sys.LocalBoxAt z ∧ G.sys.ChartsNearFibreAt z := by
  obtain ⟨x, hx, hmax⟩ := exists_isMaximalInFibre (G.link z)
  have hRx : A.ChartNearFibreAt p x ∧ A.ChartsOverBoxesAt p x := by
    by_cases hv : x.IsValuative
    · exact ⟨(hR x hv).chartNearFibre, (hR x hv).chartsOverBoxes⟩
    · exact h x hmax hv
  exact ⟨G.localBoxAt ((chartsOverBoxesAt_congr (levelFibre_eq_of_mem hx)).1 hRx.2),
    G.chartsNearFibreAt ((chartNearFibreAt_iff_of_mem_levelFibre hx).2 hRx.1)⟩

end LinkFrame

/-- Clause (d) of the restated Statement `P_n(k)` at the maximal points that are not valuative, the clause that the closure frames give. For F-finite `k`, if Statements `M_n(k)`, `F_n(k)` and `C_n(k)` hold, then for every frame `A` with the chain conditions and `n(A) ≤ n` and every bound `m` such that `A` has codimension at most `m` at every point of its link and every frame with the chain conditions before `(A, m)` in the triple induction has global property (R) (`CodimSmallerR`), clauses (R1) and (R2) hold at every point of the link of `A` that is maximal in its level fibre and not valuative. -/
def GaussNonValuativeCodimOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] : Prop :=
  IsFFiniteField k p → LinkInputsOver p k n → ∀ A : LinkFrame.{u} k,
    A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
      A.CodimSmallerR p LinkFrame.ChainConditions m →
        ∀ x : A.Link, LinkFrame.IsMaximalInFibre x → ¬ x.IsValuative →
          A.ChartNearFibreAt p x ∧ A.ChartsOverBoxesAt p x

/-- `GaussNonValuativeCodimOver` with Statement C♭ (`LinkInputsFlatOver`) in place of Statement C. -/
def GaussNonValuativeCodimFlatOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] :
    Prop :=
  IsFFiniteField k p → LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
    A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
      A.CodimSmallerR p LinkFrame.ChainConditions m →
        ∀ x : A.Link, LinkFrame.IsMaximalInFibre x → ¬ x.IsValuative →
          A.ChartNearFibreAt p x ∧ A.ChartsOverBoxesAt p x

variable {p n : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]

/-- The clause `h4` (P4) of `framePatchingCodimOver_of_codimClauses` from property (R) at the valuative points and `GaussNonValuativeCodimOver`. -/
theorem localBoxAt_of_gaussNonValuativeCodimOver (hR : PropertyRAtInDim p n k)
    (h : GaussNonValuativeCodimOver p n k) :
    ∀ hk : IsFFiniteField k p, LinkInputsOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w, (A.gaussFrameSystem hk).sys.LocalBoxAt w :=
  fun hk hL A hA hn m hm hsm w => ((A.gaussFrameSystem hk).localBoxAt_and_chartsNearFibreAt_of_maximal
    (hR A hn) (h hk hL A hA hn m hm hsm) w).1

/-- The clause `h8` (P8) of `framePatchingCodimOver_of_codimClauses` from property (R) at the valuative points and `GaussNonValuativeCodimOver`. -/
theorem chartsNearFibreAt_of_gaussNonValuativeCodimOver (hR : PropertyRAtInDim p n k)
    (h : GaussNonValuativeCodimOver p n k) :
    ∀ hk : IsFFiniteField k p, LinkInputsOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w, (A.gaussFrameSystem hk).sys.ChartsNearFibreAt w :=
  fun hk hL A hA hn m hm hsm w => ((A.gaussFrameSystem hk).localBoxAt_and_chartsNearFibreAt_of_maximal
    (hR A hn) (h hk hL A hA hn m hm hsm) w).2

/-- The clause `h4` (P4) of `framePatchingCodimFlatOver_of_codimClauses` from property (R) at the valuative points and `GaussNonValuativeCodimFlatOver`. -/
theorem localBoxAt_of_gaussNonValuativeCodimFlatOver (hR : PropertyRAtInDim p n k)
    (h : GaussNonValuativeCodimFlatOver p n k) :
    ∀ hk : IsFFiniteField k p, LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w, (A.gaussFrameSystem hk).sys.LocalBoxAt w :=
  fun hk hL A hA hn m hm hsm w => ((A.gaussFrameSystem hk).localBoxAt_and_chartsNearFibreAt_of_maximal
    (hR A hn) (h hk hL A hA hn m hm hsm) w).1

/-- The clause `h8` (P8) of `framePatchingCodimFlatOver_of_codimClauses` from property (R) at the valuative points and `GaussNonValuativeCodimFlatOver`. -/
theorem chartsNearFibreAt_of_gaussNonValuativeCodimFlatOver (hR : PropertyRAtInDim p n k)
    (h : GaussNonValuativeCodimFlatOver p n k) :
    ∀ hk : IsFFiniteField k p, LinkInputsFlatOver p k n → ∀ A : LinkFrame.{u} k,
      A.ChainConditions → A.n ≤ n → ∀ m, A.CodimLE m →
        A.CodimSmallerR p LinkFrame.ChainConditions m →
          ∀ w, (A.gaussFrameSystem hk).sys.ChartsNearFibreAt w :=
  fun hk hL A hA hn m hm hsm w => ((A.gaussFrameSystem hk).localBoxAt_and_chartsNearFibreAt_of_maximal
    (hR A hn) (h hk hL A hA hn m hm hsm) w).2

end Singularity
