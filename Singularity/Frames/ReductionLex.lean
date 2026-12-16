/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Reduction
import Singularity.Statements.FramePatchingLex

/-!
# Theorem 11.2.4 from the lexicographic form of Statement P

This file proves Theorem 11.2.4 from the lexicographic form of Statement P (`FramePatchingLexOver`), and shows that Statement P implies that form.

## Main results

* `LinkFrame.n_le_of_mu_lt`: a frame with smaller invariant `μ` has no larger effective dimension.
* `framePatchingLexOver_of_framePatchingOver`, `framePatchingLexInDim_of_framePatchingInDim`: Statement P implies its lexicographic form.
* `hasGlobalR_of_framePatchingLexOver`, `hasGlobalR_of_framePatchingLexInDim`: the lexicographic form of Statement P and the abstract patching theorem give Theorem 11.2.4, over one field and over all F-finite fields.

## The proof

The induction is the one of `hasGlobalR_of_hasPropertyRAt_over`: lexicographic induction on `μ(A)` over the frames with `n(A) ≤ n`. A frame `B` with `μ(B) < μ(A)` has `n(B) ≤ n(A) ≤ n`, so the induction hypothesis and the hypothesis on property (R) at valuative points give `LexSmallerR` at `A`. Then the clauses give P4 and P8 at the points that are not valuative, P5, P6 and P7, and Proposition 11.3.6 gives global property (R) for `A`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

/-- A frame `B` with `μ(B) < μ(A)` has `n(B) ≤ n(A)`, since `n` is the first entry of the lexicographic order. -/
theorem n_le_of_mu_lt {A B : LinkFrame.{u} k} (h : B.mu < A.mu) : B.n ≤ A.n := by
  simp only [mu, Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

end LinkFrame

/-- Statement `P_n(k)` implies its lexicographic form: every frame of `B_rd(A)` or `B_cl(A)` has smaller invariant `μ` (Proposition 11.2.3(3)), and clauses (e) and (f) cover the cases `m(A) ≥ 1` and `m(A) = 0`. -/
theorem framePatchingLexOver_of_framePatchingOver {p n : ℕ} {k : Type u} [Field k]
    (hP : FramePatchingOver p n k) : FramePatchingLexOver p n k := by
  intro A hA
  obtain ⟨G, hglue, hslice, hnv, hrd, hcz, hcl⟩ := hP A hA
  refine ⟨G, hglue, hslice, fun h => hnv fun B hB => h B (LinkFrame.mu_lt_of_mem_closureClass hB),
    fun hRA h => ?_, fun h => hcl fun B hB => (h B (LinkFrame.mu_lt_of_mem_closureClass hB)).2⟩
  rcases Nat.eq_zero_or_pos A.m with h0 | hpos
  · exact hcz h0 hRA
  · exact hrd hpos hRA fun B hB => (h B (LinkFrame.mu_lt_of_mem_roundClass hB)).2

/-- Statement P over F-finite fields implies its lexicographic form. -/
theorem framePatchingLexInDim_of_framePatchingInDim {p n : ℕ} [Fact p.Prime]
    (hP : FramePatchingInDim.{u} p n) : FramePatchingLexInDim.{u} p n :=
  fun k _ _ hk => framePatchingLexOver_of_framePatchingOver (hP k hk)

/-- Theorem 11.2.4 over the field `k`, from the lexicographic form of Statement `P_n(k)` and the abstract patching theorem (Theorem 10.2.1). The induction is lexicographic induction on `μ(A)` over the frames of effective dimension at most `n`. At the frame `A` the induction hypothesis and property (R) at valuative points give `LexSmallerR`, the clauses give P4 and P8 at the points that are not valuative, P5, P6 and P7, Propositions 11.3.3 and 11.4.1 give P3 and P4 and P8 at the valuative points, and Proposition 11.3.6 gives global property (R). -/
theorem hasGlobalR_of_framePatchingLexOver {p n : ℕ} {k : Type u} [Field k]
    (hP : FramePatchingLexOver p n k) (hR : PropertyRAtInDim p n k) (A : LinkFrame.{u} k)
    (hA : A.n ≤ n) : A.HasGlobalR p := by
  refine lex_induction (F := {A : LinkFrame.{u} k // A.n ≤ n}) (fun B => B.1.mu)
    (P := fun B => B.1.HasGlobalR p) (fun B ih => ?_) ⟨A, hA⟩
  obtain ⟨A, hA⟩ := B
  obtain ⟨G, hglue, hslice, hnv, hext, hcl⟩ := hP A hA
  have hlex : A.LexSmallerR p := fun C hC =>
    ⟨hR C ((LinkFrame.n_le_of_mu_lt hC).trans hA),
      ih ⟨C, (LinkFrame.n_le_of_mu_lt hC).trans hA⟩ hC⟩
  have hpt : ∀ w, G.sys.LocalBoxAt w ∧ G.sys.ChartsNearFibreAt w := by
    intro w
    by_cases hw : (G.link w).IsValuative
    · exact ⟨G.localBoxAt_of_hasPropertyRAt (hR A hA _ hw),
        G.chartsNearFibreAt_of_hasPropertyRAt (hR A hA _ hw)⟩
    · exact hnv hlex w hw
  have hPF := hext (hR A hA) hlex
  exact G.hasGlobalR
    { gluing := hglue
      sliceGluing := hslice
      rationalRank := G.rationalRank
      localBox := fun i w => (hpt w).1 i
      extension := hPF.1
      thickening := hcl hlex
      familyPrincipalization := hPF.2
      chartsNearFibres := fun w => (hpt w).2 }

/-- Theorem 11.2.4 over F-finite fields, from the lexicographic form of Statement P over each F-finite field (`hasGlobalR_of_framePatchingLexOver`). -/
theorem hasGlobalR_of_framePatchingLexInDim {p n : ℕ} [Fact p.Prime]
    (hP : FramePatchingLexInDim.{u} p n) : GlobalROfPropertyRAtFFiniteInDim.{u} p n :=
  fun k _ _ hk hR => hasGlobalR_of_framePatchingLexOver (hP k hk) hR

end Singularity
