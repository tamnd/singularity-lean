/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.LinkCodim
import Singularity.Statements.LinkInputs
import Singularity.Statements.Reduction

/-!
# Statement P with the codimension at points of the link

This file states the restated Statement P of the route change on issue #1432: the clauses of the patching system of a frame `A` use global property (R) for the frames that come before `A` in the triple induction on the effective dimension `n`, the codimension bound `m` at points of the link (`LinkFrame.CodimLE`, measured by scaled expansions at the centre of each point) and the torus rank `j`.

## Main definitions

* `LinkFrame.CodimSmallerR p 𝒜 A m`: every frame `B` of the class `𝒜` that comes before `(A, m)` in the triple induction has global property (R).
* `LinkFrame.FrameSystem.CodimClauses G 𝒜 m`: if `A` has codimension at most `m` at every point of its link and every frame of `𝒜` before `(A, m)` has global (R), then P4 to P8 hold for `G`.
* `FramePatchingCodimOver p n k`: the restated Statement `P_n(k)`.

## The choices

The induction of Theorem 11.2.4 runs over a class `𝒜` of frames. It is strong induction on `n(B)`, then on a bound `m` for the codimension at points of the link, then on `j(B)`. The codimension at a point `w` of the link is the one of `LinkFrame.CodimLEAt` (`Singularity/Statements/LinkCodim.lean`), measured by scaled expansions at the centre `z` of `w`: it is at most `m` when there are `ρ` pairs of normalized scaled expansions at `z` with unit series and algebraically independent residues and `trdeg_k K ≤ ρ + m`. Taking `ρ = 0` shows that every frame has codimension at most `trdeg_k K` at every point of its link. At the frame `A` with the bound `m` it may use global (R) for the frames `B` of `𝒜` with

* `n(B) < n(A)`, or
* `n(B) = n(A)`, `m ≥ 1` and codimension at most `m - 1` at every point of the link of `B`, or
* `n(B) = n(A)`, `j(B) < j(A)` and codimension at most `m` at every point of the link of `B`.

The second kind feeds P5 and P7: the round frames at the critical radius lower the codimension where control fails. The third kind feeds P6 and P8: closure frames on the strata of a stable model with snc boundary lower `n + j`. A frame `B` here may live on any torus stable open subset of a variety, so the localized frames of the argument are link frames and need no new notion.

Statement P quantifies over all link frames, and the chain of a `LinkFrame` has no group law and no normalization condition (see `Singularity/Statements/Frame.lean`). The argument needs these conditions on the chain. So the restated statement asks for a class `𝒜` of frames, which contains the trivial frames, on which the induction runs, and in which every frame has codimension at most some `m` at every point of its link. Theorem 12.3.1 only needs global (R) for the trivial frames (`GlobalRTrivialInDim`).

Clause (a), (V5) for `G(A)`, is the field `vis_res` of the patching system, and clauses (b) and (c), P1 and P2, are unchanged and ask for no induction hypothesis. P3 is Proposition 11.3.3. The other clauses ask, under the induction hypothesis, for P4 and P8 at every point of `L_∅` (valuative or not), for P5 and P7, and for P6. So Question 8.4.3 is not used: P4 and P8 at valuative points are part of the statement, as in the argument, where they come from local uniformization and stable charts. That is why the statement assumes Statements `M_n(k)`, `F_n(k)` and `C_n(k)` (`LinkInputsOver`). It also assumes that `k` is F-finite, as the patching system of Definition 11.3.1 does (`LinkFrame.frameSystemOf`).

The triple induction from this statement to global (R) for the trivial frames is `globalRTrivialInDim_of_framePatchingCodimOver` in `Singularity/Frames/ReductionCodim.lean`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {md : DomMode}

/-- The induction hypothesis of the triple induction at the frame `A` with codimension bound `m`, for the class `𝒜`: every frame `B` of `𝒜` with `n(B) < n(A)`, or with `n(B) = n(A)`, `m ≥ 1` and codimension at most `m - 1` at every point of its link, or with `n(B) = n(A)`, `j(B) < j(A)` and codimension at most `m` at every point of its link, has global property (R). -/
def CodimSmallerR (p : ℕ) (𝒜 : LinkFrame.{u} k md → Prop) (A : LinkFrame.{u} k md) (m : ℕ) : Prop :=
  ∀ B, 𝒜 B → (B.n < A.n ∨ (B.n = A.n ∧ 1 ≤ m ∧ B.CodimLE (m - 1)) ∨
    (B.n = A.n ∧ B.j < A.j ∧ B.CodimLE m)) → B.HasGlobalR p

namespace FrameSystem

variable {p : ℕ} {A : LinkFrame.{u} k md} (G : A.FrameSystem p)

/-- The clauses of the restated Statement P for the bound `m`. If `A` has codimension at most `m` at every point of its link and every frame of `𝒜` before `(A, m)` in the triple induction has global property (R) (`CodimSmallerR`), then P5 (extension), P6 (thickening) and P7 (family principalization) hold, and P4 (local boxes) and P8 (charts near the level fibre) hold at every point of `L_∅`. -/
def CodimClauses (𝒜 : LinkFrame.{u} k md → Prop) (m : ℕ) : Prop :=
  A.CodimLE m → A.CodimSmallerR p 𝒜 m →
    G.sys.Extension ∧ G.sys.Thickening ∧ G.sys.FamilyPrincipalization ∧
      ∀ w, G.sys.LocalBoxAt w ∧ G.sys.ChartsNearFibreAt w

end FrameSystem

end LinkFrame

/-- The restated Statement `P_n(k)` (frame patching, map node SG0V10110G), over a field `k` of characteristic `p`. Assume that `k` is F-finite and assume Statements `M_n(k)`, `F_n(k)` and `C_n(k)`. Then there is a class `𝒜` of link frames over `k` that contains the trivial frames, in which every frame has codimension at most some `m` at every point of its link, and such that every frame `A` of `𝒜` with `n(A) ≤ n` has a patching system `G` (`LinkFrame.FrameSystem`, whose field `vis_res` is (V5)) with gluing P1, slice gluing P2, and the clauses `CodimClauses` for every bound `m`.

The frames of `𝒜` have the mode `real`: each flow is read only on its domain. A frame of the mode `inert`, which reads every flow everywhere, is a frame of the mode `real` with every domain all of `X`. So this hypothesis is weaker than the same statement over the frames of the mode `inert`, which implies it (`framePatchingCodimOver_of_inert`), and the theorems that assume it are stronger. -/
def FramePatchingCodimOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] : Prop :=
  IsFFiniteField k p → LinkInputsOver p k n → ∃ 𝒜 : LinkFrame.{u} k .real → Prop, (∀ A, A.IsTrivial → 𝒜 A) ∧
    (∀ A, 𝒜 A → ∃ m, A.CodimLE m) ∧
    ∀ A, 𝒜 A → A.n ≤ n → ∃ G : A.FrameSystem p,
      G.sys.Gluing ∧ G.sys.SliceGluing ∧ ∀ m, G.CodimClauses 𝒜 m

end Singularity
