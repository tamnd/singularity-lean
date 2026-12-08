/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.FramePatching
import Singularity.Statements.GlobalR
import Singularity.Statements.OneBlowup
import Singularity.Statements.PropertyR

/-!
# Global property (R) from property (R) at points, and the reduction theorem

This file states the frame patching statement of Chapter 11, Theorem 11.2.4 (global property (R) for all frames) and Theorem 8.5.1 (the reduction theorem).

## Main definitions

* `LinkFrame.HasPropertyRAtValuative p A`: `A` has property (R) at every valuative point of its link.
* `LinkFrame.roundClass A` and `LinkFrame.closureClass A`: the classes `B_rd(A)` and `B_cl(A)` of frames used by Statement P.
* `LinkFrame.FrameSystem.NonValuative`, `Round`, `CodimZero`, `Closure`: clauses (d) to (g) of Statement P for a patching system of a frame.
* `FramePatchingOver p n k`: Statement `P_n(k)`, the frame patching inputs of Chapter 11 over `k`.
* `FramePatchingInDim p n`: Statement P over every F-finite field of characteristic `p`.
* `GlobalROfPropertyRAtFFiniteInDim p n`: Theorem 11.2.4 over F-finite fields of characteristic `p`.
* `ReductionFFiniteInDim p n`: Theorem 8.5.1 over F-finite fields of characteristic `p`.

## The choices

Statement P (map node SG0V10110G, Section 11.2, before Theorem 11.2.4) collects the inputs of the proof of Theorem 11.2.4 that no source proves: Questions 11.3.4 (P1), 11.3.5 (P2), 11.4.2, 11.4.6, 11.4.7 and 11.4.9. For a frame `A` with `n(A) ≤ n` it asks for the patching system `G(A)` of Definition 11.3.1 with seven properties:

* (a) base change: (V5) of Definition 10.1.2 for `G(A)`, that is, control on a cube frame is preserved by the base change `X_T = X_S × 𝔸^(T ∖ S)` (the paragraph after Proposition 11.3.2);
* (b) gluing: P1 (Question 11.3.4);
* (c) slice gluing: P2 (Question 11.3.5);
* (d) non-valuative fibres: if every `B` in `B_cl(A)` has (R) at its valuative points and global (R), then P4 and P8 hold at every non-valuative point of `L(A)` (Question 11.4.2);
* (e) round frames: if `m(A) ≥ 1`, `A` has (R) at its valuative points and every `B` in `B_rd(A)` has global (R), then P5 and P7 hold (Question 11.4.6);
* (f) codimension zero: if `m(A) = 0` and `A` has (R) at its valuative points, then P5 and P7 hold (Question 11.4.7);
* (g) closure frames: if every `B` in `B_cl(A)` has global (R), then P6 holds (Question 11.4.9).

Here `B_rd(A)` is the class of frames `B` with `n(B) = n(A)` and `m(B) < m(A)`, and `B_cl(A)` is the class of frames `B` with `n(B) ≤ n(A)`, `n(B) + j(B) < n(A) + j(A)` and `m(B) ≤ m(A)`. Every member of either class has `μ(B) < μ(A)` (Proposition 11.2.3(3)). The other inputs are proved: P3 (Proposition 11.3.3), P4 and P8 at valuative points (Proposition 11.4.1), and global (R) from P1 to P8 (Proposition 11.3.6). So Theorem 11.2.4 follows from Statement P and the abstract patching theorem by lexicographic induction on `μ(A) = (n(A), m(A), j(A))` (Lemma 11.2.1).

In `FramePatchingOver` the patching system is a `LinkFrame.FrameSystem p A`: a patching system that is isomorphic to `G(A)` of Definition 11.3.1 at every level, with the stable chart relation as radius relation, and reads (R2) as P4 (see `Singularity/Statements/FramePatching.lean`). So Statement P is about `G(A)` up to isomorphism: no clause can be met by a system that agrees with `G(A)` only on `L_∅`. Statement P asks for one such system with (b) to (g). Clause (a) is a statement about the cube frames of `A` and not about the system: every patching system has (V5) as its field `vis_res`, so the content of (a) is the base change of control that `G(A)` needs for this field (`LinkFrame.CubeControlBaseChange`).

Theorem 8.5.1 concludes `OB_n(k)` together with the monomial form of the resolution. Both are `OneBlowupMonomialInDim n k`, the conclusion of Theorem 12.3.1.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

/-- The frame `A` has property (R) at every valuative point of its link. -/
def HasPropertyRAtValuative (p : ℕ) (A : LinkFrame.{u} k) : Prop :=
  ∀ w : A.Link, w.IsValuative → A.HasPropertyRAt p w

/-- The class `B_rd(A)` of Statement P: the link frames `B` over `k` with `n(B) = n(A)` and `m(B) < m(A)`. -/
def roundClass (A : LinkFrame.{u} k) : Set (LinkFrame.{u} k) :=
  {B | B.n = A.n ∧ B.m < A.m}

/-- The class `B_cl(A)` of Statement P: the link frames `B` over `k` with `n(B) ≤ n(A)`, `n(B) + j(B) < n(A) + j(A)` and `m(B) ≤ m(A)`. -/
def closureClass (A : LinkFrame.{u} k) : Set (LinkFrame.{u} k) :=
  {B | B.n ≤ A.n ∧ B.n + B.j < A.n + A.j ∧ B.m ≤ A.m}

namespace FrameSystem

variable {p : ℕ} {A : LinkFrame.{u} k} (G : A.FrameSystem p)

/-- Clause (d) of Statement P (non-valuative fibres, Question 11.4.2). If every frame of `B_cl(A)` has property (R) at the valuative points of its link and global property (R), then P4 and P8 hold at every point of `L_∅` whose point of the link is not valuative. -/
def NonValuative : Prop :=
  (∀ B ∈ A.closureClass, B.HasPropertyRAtValuative p ∧ B.HasGlobalR p) →
    ∀ w : G.sys.L ∅, ¬ (G.link w).IsValuative → G.sys.LocalBoxAt w ∧ G.sys.ChartsNearFibreAt w

/-- Clause (e) of Statement P (round frames, Question 11.4.6). If `m(A) ≥ 1`, `A` has property (R) at the valuative points of its link, and every frame of `B_rd(A)` has global property (R), then P5 and P7 hold. -/
def Round : Prop :=
  1 ≤ A.m → A.HasPropertyRAtValuative p → (∀ B ∈ A.roundClass, B.HasGlobalR p) →
    G.sys.Extension ∧ G.sys.FamilyPrincipalization

/-- Clause (f) of Statement P (codimension zero, Question 11.4.7). If `m(A) = 0` and `A` has property (R) at the valuative points of its link, then P5 and P7 hold. -/
def CodimZero : Prop :=
  A.m = 0 → A.HasPropertyRAtValuative p → G.sys.Extension ∧ G.sys.FamilyPrincipalization

/-- Clause (g) of Statement P (closure frames, Question 11.4.9). If every frame of `B_cl(A)` has global property (R), then P6 holds. -/
def Closure : Prop :=
  (∀ B ∈ A.closureClass, B.HasGlobalR p) → G.sys.Thickening

end FrameSystem

end LinkFrame

/-- Statement `P_n(k)` (frame patching, map node SG0V10110G), over the field `k` in effective dimension at most `n`. Every link frame `A` over `k` with `n(A) ≤ n` satisfies (a), the base change of control between its cube frames that gives (V5) for `G(A)` (`LinkFrame.CubeControlBaseChange`), and has a patching system `G` of the frame (Definition 11.3.1, read as `LinkFrame.FrameSystem`) that satisfies (b) gluing P1 (Question 11.3.4), (c) slice gluing P2 (Question 11.3.5), (d) the non-valuative fibres clause (Question 11.4.2), (e) the round frames clause (Question 11.4.6), (f) the codimension zero clause (Question 11.4.7) and (g) the closure frames clause (Question 11.4.9). -/
def FramePatchingOver (p n : ℕ) (k : Type u) [Field k] : Prop :=
  ∀ A : LinkFrame.{u} k, A.n ≤ n → A.CubeControlBaseChange p ∧ ∃ G : A.FrameSystem p,
    G.sys.Gluing ∧ G.sys.SliceGluing ∧ G.NonValuative ∧ G.Round ∧
      G.CodimZero ∧ G.Closure

/-- Statement P over F-finite fields of characteristic `p` in effective dimension at most `n`: Statement `P_n(k)` (`FramePatchingOver`) for every F-finite field `k` of characteristic `p`. -/
def FramePatchingInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → FramePatchingOver p n k

/-- Theorem 11.2.4 over F-finite fields (global property (R) for all frames). Let `k` be an F-finite field of characteristic `p` such that every link frame over `k` of effective dimension at most `n` has property (R) at every valuative point of its link. Then every link frame over `k` of effective dimension at most `n` has global property (R). -/
def GlobalROfPropertyRAtFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → PropertyRAtInDim p n k →
    ∀ A : LinkFrame.{u} k, A.n ≤ n → A.HasGlobalR p

/-- Theorem 8.5.1 over F-finite fields (the reduction theorem). Let `k` be an F-finite field of characteristic `p` such that every link frame over `k` of effective dimension at most `n` has property (R) at every valuative point of its link. Then `OneBlowupMonomialInDim n k` holds: for a variety `X` over `k` of dimension at most `n`, a boundary `B` that contains the singular locus and an ideal sheaf `𝒥` supported on `B`, one blowup along an ideal sheaf with the support of `B` makes `X` regular, the preimage of `B` a divisor with simple normal crossings, and `𝒥` monomial along it. -/
def ReductionFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → PropertyRAtInDim p n k →
    OneBlowupMonomialInDim.{u} n k

end Singularity
