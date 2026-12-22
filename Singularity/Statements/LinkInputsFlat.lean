/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.FramePatchingCodim
import Singularity.Statements.LinkPatching
import Singularity.Statements.PropertyR
import Singularity.Statements.StableChartFlat

/-!
# The inputs at the link with Statement C♭

This file restates the consumers of Statement C on the route to the main theorem with Statement C♭ (`StableChartFlatOver`) in place of Statement C (`StableChartOver`). The old forms in `Singularity.Statements.LinkInputs`, `Singularity.Statements.PropertyR`, `Singularity.Statements.FramePatchingCodim` and `Singularity.Statements.LinkPatching` are unchanged, and so is `PatchedKernelsInDim`.

## Main definitions

* `StableChartFlatFFiniteInDim p n`: Statement C♭ over every F-finite field of characteristic `p`.
* `LinkInputsFlatOver p k n`, `LinkInputsFlatFFinite p n`: Statements M, F and C♭, over `k` and over F-finite fields.
* `ChartNearFibreOfLinkInputsFlatOver`, `ChartsOverBoxesOfLinkInputsFlatOver`, `NewFlowOfLinkInputsFlatOver` and their F-finite forms: parts (a), (b) and (c) of Question 8.4.3 from Statements M, F and C♭.
* `FramePatchingCodimFlatOver p n k`: the restated Statement `P_n(k)` from Statements M, F and C♭.
* `LinkPatchingFlatInDim p n`, `LinkInputsFlatGiveGlobalRFFiniteInDim p n`: the patching at the link from Statements M, F and C♭.

## The choices

Each new statement has the body of the old one, with `LinkInputsOver` replaced by `LinkInputsFlatOver` (or `LinkInputsFFinite` by `LinkInputsFlatFFinite`).

**The flat consumers are stronger than the old ones.** Informally, Statement C implies Statement C♭: apply C with no translations, then lower the radii (the tiny radius lemma). So a consumer that derives its conclusion from C♭ also derives it from C.

The restatement is sound for the following reason. The audit of the uses of Statement C on the route (issue #1435, comment 7616726726) finds that the informal proofs of the consumers use only these clauses of C:

* clause (1), the model;
* clause (2), stability;
* the cap in (3a);
* integrality (3b).

None of them uses visibility (3c) or the strict bound `c_b < γ s`, and C♭ keeps all four clauses above. The new demand on the consumers is hypothesis (H5♭) for the flows of the chain. Wherever a consumer checks (H5♭), the affine model `A` is taken over the frame, so that it dominates the frame at the centre. Then the chain conditions give (H5♭):

* `d = a^N` when the local ring of `A` is the local ring of `X` at the centre, where `a` is a local generator of the boundary and `N` the level;
* `d = a^N ∏ q_i^2` in general, with the `q_i` the denominators of the model over `X`.

If `A` does not dominate the frame at the centre, (H5♭) can fail (issue #1435, comment 7617443736).
-/

universe u

namespace Singularity

/-- Statement C♭ over every F-finite field of characteristic `p`, in transcendence degree at most `n`, with generic flows near the identity on `k`. -/
def StableChartFlatFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → StableChartFlatOver k n

/-- The inputs at the link over the field `k`, in dimension `n`, with Statement C♭: Statements `M_n(k)`, `F_n(k)` and `C♭_n(k)`. -/
structure LinkInputsFlatOver (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] (n : ℕ) : Prop where
  /-- Statement `M_n(k)`. -/
  monomialization : RankOneMonomializationOver k n
  /-- Statement `F_n(k)`. -/
  flows : ApproximateAdditiveFlowOver p k n
  /-- Statement `C♭_n(k)`. -/
  charts : StableChartFlatOver k n

/-- The inputs at the link over F-finite fields, in dimension `n`, with Statement C♭: Statements M, F and C♭ over every F-finite field of characteristic `p`. -/
structure LinkInputsFlatFFinite (p n : ℕ) [Fact p.Prime] : Prop where
  /-- Statement M over F-finite fields. -/
  monomialization : RankOneMonomializationFFiniteInDim.{u} p n
  /-- Statement F over F-finite fields. -/
  flows : ApproximateAdditiveFlowFFiniteInDim.{u} p n
  /-- Statement C♭ over F-finite fields. -/
  charts : StableChartFlatFFiniteInDim.{u} p n

/-- The inputs at the link with Statement C♭ over F-finite fields give the inputs over each F-finite field. -/
theorem LinkInputsFlatFFinite.over {p n : ℕ} [Fact p.Prime] (h : LinkInputsFlatFFinite.{u} p n)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) : LinkInputsFlatOver p k n :=
  ⟨h.monomialization k hk, h.flows k hk, h.charts k hk⟩

/-- Part (a) of Question 8.4.3 from Statement C♭, for `k` and `n`. The body is that of `ChartNearFibreOfLinkInputsOver`, with Statement C♭ in place of Statement C, so this statement is stronger than the old one (issue #1435, comment 7616726726). -/
def ChartNearFibreOfLinkInputsFlatOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] : Prop :=
  LinkInputsFlatOver p k n →
    ∀ A : LinkFrame.{u} k, A.n ≤ n → ∀ w : A.Link, w.IsValuative → A.ChartNearFibreAt p w

/-- Part (b) of Question 8.4.3 from Statement C♭, for `k` and `n`. The body is that of `ChartsOverBoxesOfLinkInputsOver`, with Statement C♭ in place of Statement C, so this statement is stronger than the old one (issue #1435, comment 7616726726). -/
def ChartsOverBoxesOfLinkInputsFlatOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] : Prop :=
  LinkInputsFlatOver p k n →
    ∀ A : LinkFrame.{u} k, A.n ≤ n → ∀ w : A.Link, w.IsValuative → A.ChartsOverBoxesAt p w

/-- Part (c) of Question 8.4.3 from Statement C♭, for `k` and `n`. The body is that of `NewFlowOfLinkInputsOver`, with Statement C♭ in place of Statement C, so this statement is stronger than the old one (issue #1435, comment 7616726726). The intended proof of part (c) uses Statements M and F only. -/
def NewFlowOfLinkInputsFlatOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] : Prop :=
  LinkInputsFlatOver p k n →
    ∀ A : LinkFrame.{u} k, A.n ≤ n → ∀ w : A.Link, w.IsValuative → A.NewFlowAt p w

/-- Part (a) of Question 8.4.3 from Statement C♭ over F-finite fields. -/
def ChartNearFibreOfLinkInputsFlatFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → ChartNearFibreOfLinkInputsFlatOver p n k

/-- Part (b) of Question 8.4.3 from Statement C♭ over F-finite fields. -/
def ChartsOverBoxesOfLinkInputsFlatFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → ChartsOverBoxesOfLinkInputsFlatOver p n k

/-- Part (c) of Question 8.4.3 from Statement C♭ over F-finite fields. -/
def NewFlowOfLinkInputsFlatFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → NewFlowOfLinkInputsFlatOver p n k

/-- The restated Statement `P_n(k)` from Statement C♭. The body is that of `FramePatchingCodimOver`, with Statement C♭ in place of Statement C, so this statement is stronger than the old one (issue #1435, comment 7616726726). The frames of `𝒜` have the mode `real`, as in `FramePatchingCodimOver`: this hypothesis is weaker than the same statement over the frames of the mode `inert`, which implies it (`framePatchingCodimFlatOver_of_inert`). -/
def FramePatchingCodimFlatOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] :
    Prop :=
  IsFFiniteField k p → LinkInputsFlatOver p k n → ∃ 𝒜 : LinkFrame.{u} k .real → Prop,
    (∀ A, A.IsTrivial → 𝒜 A) ∧
    (∀ A, 𝒜 A → ∃ m, A.CodimLE m) ∧
    ∀ A, 𝒜 A → A.n ≤ n → ∃ G : A.FrameSystem p,
      G.sys.Gluing ∧ G.sys.SliceGluing ∧ ∀ m, G.CodimClauses 𝒜 m

/-- The patching at the link from Statement C♭: Statements M, F and C♭ over F-finite fields of characteristic `p`, in dimension at most `n`, give strong resolution of integral varieties of dimension at most `n` over F-finite fields of characteristic `p`. The body is that of `LinkPatchingInDim`, with Statement C♭ in place of Statement C, so this statement is stronger than the old one (issue #1435, comment 7616726726). -/
def LinkPatchingFlatInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  LinkInputsFlatFFinite.{u} p n → IntegralStrongResolutionFFiniteInDim.{u} p n

/-- The inputs at the link with Statement C♭ give global property (R) for the trivial frames. The body is that of `LinkInputsGiveGlobalRFFiniteInDim`, with Statement C♭ in place of Statement C, so this statement is stronger than the old one (issue #1435, comment 7616726726). -/
def LinkInputsFlatGiveGlobalRFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  LinkInputsFlatFFinite.{u} p n →
    ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → GlobalRTrivialInDim p n k

end Singularity
