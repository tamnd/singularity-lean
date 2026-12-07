/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.OneBlowup
import Singularity.Statements.PropertyR

/-!
# Global property (R) from property (R) at points, and the reduction theorem

This file states the frame patching statement of Chapter 11, Theorem 11.2.4 (global property (R) for all frames) and Theorem 8.5.1 (the reduction theorem).

## Main definitions

* `FramePatchingInDim p n`: Statement P, the frame patching inputs of Chapter 11, as the induction step of the proof of Theorem 11.2.4.
* `GlobalROfPropertyRAtFFiniteInDim p n`: Theorem 11.2.4 over F-finite fields of characteristic `p`.
* `ReductionFFiniteInDim p n`: Theorem 8.5.1 over F-finite fields of characteristic `p`.

## The choices

The proof of Theorem 11.2.4 is a lexicographic induction on `μ(A) = (n(A), m(A), j(A))` (Lemma 11.2.1). The induction step checks the hypotheses P1 to P8 of the abstract patching theorem for the patching system of a frame `A`, from property (R) at points and global property (R) of smaller frames, and then applies Proposition 11.3.6. Several inputs of this step are proved in no source: Questions 11.3.4 (P1) and 11.3.5 (P2), Questions 11.4.2, 11.4.6, 11.4.7 and 11.4.9, and the round and closure frames (Definitions 11.4.5 and 11.4.8). The naive round frame on `X × 𝔸^1` also breaks the accounting of Proposition 11.2.3(a). The book collects these inputs as one open statement, Statement P. Lean has no patching system of a frame yet, so `FramePatchingInDim` states Statement P as the induction step itself: if every link frame over `k` of effective dimension at most `n` has property (R) at its valuative points, then a frame `A` with `n(A) ≤ n` has global property (R) as soon as every frame `B` with `n(B) ≤ n` and `μ(B) < μ(A)` has it. Theorem 11.2.4 then follows by `lex_induction`.

Theorem 8.5.1 concludes `OB_n(k)` together with the monomial form of the resolution. Both are `OneBlowupMonomialInDim n k`, the conclusion of Theorem 12.3.1.
-/

universe u

namespace Singularity

/-- Statement P (frame patching), over F-finite fields of characteristic `p` in effective dimension at most `n`. It collects the frame patching inputs of Chapter 11, which no source proves: Questions 11.3.4 (P1) and 11.3.5 (P2), Questions 11.4.2, 11.4.6, 11.4.7 and 11.4.9, and the round and closure frames (Definitions 11.4.5 and 11.4.8). It is stated as the induction step of the proof of Theorem 11.2.4: if every link frame over `k` of effective dimension at most `n` has property (R) at every valuative point of its link, then a link frame `A` with `n(A) ≤ n` has global property (R) as soon as every link frame `B` with `n(B) ≤ n` and `μ(B) < μ(A)` has it. -/
def FramePatchingInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → PropertyRAtInDim p n k →
    ∀ A : LinkFrame.{u} k, A.n ≤ n →
      (∀ B : LinkFrame.{u} k, B.n ≤ n → B.mu < A.mu → B.HasGlobalR p) → A.HasGlobalR p

/-- Theorem 11.2.4 over F-finite fields (global property (R) for all frames). Let `k` be an F-finite field of characteristic `p` such that every link frame over `k` of effective dimension at most `n` has property (R) at every valuative point of its link. Then every link frame over `k` of effective dimension at most `n` has global property (R). -/
def GlobalROfPropertyRAtFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → PropertyRAtInDim p n k →
    ∀ A : LinkFrame.{u} k, A.n ≤ n → A.HasGlobalR p

/-- Theorem 8.5.1 over F-finite fields (the reduction theorem). Let `k` be an F-finite field of characteristic `p` such that every link frame over `k` of effective dimension at most `n` has property (R) at every valuative point of its link. Then `OneBlowupMonomialInDim n k` holds: for a variety `X` over `k` of dimension at most `n`, a boundary `B` that contains the singular locus and an ideal sheaf `𝒥` supported on `B`, one blowup along an ideal sheaf with the support of `B` makes `X` regular, the preimage of `B` a divisor with simple normal crossings, and `𝒥` monomial along it. -/
def ReductionFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → PropertyRAtInDim p n k →
    OneBlowupMonomialInDim.{u} n k

end Singularity
