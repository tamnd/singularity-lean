/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Reduction

/-!
# Statement P with the lexicographic induction hypothesis

This file states a form of Statement P whose clauses may use global property (R) for every frame with smaller invariant `μ`, in place of the classes `B_rd(A)` and `B_cl(A)`.

## Main definitions

* `LinkFrame.LexSmallerR p A`: every link frame `B` over `k` with `μ(B) < μ(A)` has property (R) at the valuative points of its link and global property (R).
* `LinkFrame.FrameSystem.NonValuativeLex`, `ExtensionLex`, `ClosureLex`: the clauses of the lexicographic form of Statement P for a patching system of a frame.
* `FramePatchingLexOver p n k`: the lexicographic form of Statement `P_n(k)`.
* `FramePatchingLexInDim p n`: the lexicographic form of Statement P over every F-finite field of characteristic `p`.

## The choices

The proof of Theorem 11.2.4 is a lexicographic induction on `μ(A) = (n(A), m(A), j(A))` (Lemma 11.2.1). At the frame `A` it may use global property (R) for every frame `B` with `μ(B) < μ(A)`: frames with `n(B) < n(A)` and any `m(B)` and `j(B)`, frames with `n(B) = n(A)`, `m(B) < m(A)` and any `j(B)`, and frames with `n(B) = n(A)`, `m(B) = m(A)` and `j(B) < j(A)`. Statement P (`FramePatchingOver`) asks its clauses to use less. Clauses (d) and (g) use the class `B_cl(A)`, which asks `m(B) ≤ m(A)` also when `n(B) < n(A)`. Clause (e) uses the class `B_rd(A)`, and clause (f) uses no frame at all.

This file states the clauses with the whole hypothesis `LexSmallerR`. Clauses (e) and (f) merge into one clause `ExtensionLex` for P5 and P7, with no condition on `m(A)`. The hypothesis ranges over all link frames over `k`. So it also covers a frame built on a torus stable open subset of a frame or of a modification of it, when its invariant `μ` is smaller, and a clause may use (R) on such a frame where the codimension drops. Statement P implies its lexicographic form (`framePatchingLexOver_of_framePatchingOver`), and the lexicographic form gives Theorem 11.2.4 by the same induction (`hasGlobalR_of_framePatchingLexOver`), both in `Singularity/Frames/ReductionLex.lean`. So the lexicographic form is a weaker input that suffices for Theorem 11.2.4.

The clauses keep the shape of clauses (d) to (g). Clause (a), (V5) for `G(A)`, is the field `vis_res` of the patching system, as in Statement P. Clauses (b) and (c), P1 and P2, are unchanged.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

/-- The induction hypothesis of Theorem 11.2.4 at the frame `A`: every link frame `B` over `k` with `μ(B) < μ(A)` has property (R) at every valuative point of its link and global property (R). -/
def LexSmallerR (p : ℕ) (A : LinkFrame.{u} k) : Prop :=
  ∀ B : LinkFrame.{u} k, B.mu < A.mu → B.HasPropertyRAtValuative p ∧ B.HasGlobalR p

namespace FrameSystem

variable {p : ℕ} {A : LinkFrame.{u} k} (G : A.FrameSystem p)

/-- Clause (d) of the lexicographic form of Statement P (non-valuative fibres, Question 11.4.2). If every frame `B` with `μ(B) < μ(A)` has property (R) at the valuative points of its link and global property (R), then P4 and P8 hold at every point of `L_∅` whose point of the link is not valuative. -/
def NonValuativeLex : Prop :=
  A.LexSmallerR p →
    ∀ w : G.sys.L ∅, ¬ (G.link w).IsValuative → G.sys.LocalBoxAt w ∧ G.sys.ChartsNearFibreAt w

/-- Clauses (e) and (f) of the lexicographic form of Statement P (Questions 11.4.6 and 11.4.7). If `A` has property (R) at the valuative points of its link, and every frame `B` with `μ(B) < μ(A)` has property (R) at the valuative points of its link and global property (R), then P5 and P7 hold. -/
def ExtensionLex : Prop :=
  A.HasPropertyRAtValuative p → A.LexSmallerR p →
    G.sys.Extension ∧ G.sys.FamilyPrincipalization

/-- Clause (g) of the lexicographic form of Statement P (closure frames, Question 11.4.9). If every frame `B` with `μ(B) < μ(A)` has property (R) at the valuative points of its link and global property (R), then P6 holds. -/
def ClosureLex : Prop :=
  A.LexSmallerR p → G.sys.Thickening

end FrameSystem

end LinkFrame

/-- The lexicographic form of Statement `P_n(k)`. Every link frame `A` over `k` with `n(A) ≤ n` has a patching system `G` of the frame (`LinkFrame.FrameSystem`, whose field `vis_res` is (V5)) that satisfies gluing P1 (Question 11.3.4), slice gluing P2 (Question 11.3.5), and the clauses `NonValuativeLex`, `ExtensionLex` and `ClosureLex`, whose hypothesis is global property (R) for every frame with smaller invariant `μ`. -/
def FramePatchingLexOver (p n : ℕ) (k : Type u) [Field k] : Prop :=
  ∀ A : LinkFrame.{u} k, A.n ≤ n → ∃ G : A.FrameSystem p,
    G.sys.Gluing ∧ G.sys.SliceGluing ∧ G.NonValuativeLex ∧ G.ExtensionLex ∧ G.ClosureLex

/-- The lexicographic form of Statement P over F-finite fields of characteristic `p` in effective dimension at most `n`: `FramePatchingLexOver p n k` for every F-finite field `k` of characteristic `p`. -/
def FramePatchingLexInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → FramePatchingLexOver p n k

end Singularity
