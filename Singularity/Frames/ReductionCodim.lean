/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.RealFrame
import Singularity.Frames.Reduction
import Singularity.Statements.FramePatchingCodim

/-!
# Global property (R) from the restated Statement P

This file proves Theorem 11.2.4 for the frames of the class of the restated Statement P (`FramePatchingCodimOver`), by strong induction on the effective dimension `n`, then on the bound `m` for the codimension at points of the link, then on the torus rank `j`. In particular the trivial frames have global property (R), which is what Theorem 12.3.1 uses.

## Main results

* `hasGlobalR_of_framePatchingCodimOver_mode`: every frame of the class of the restated Statement P with `n(A) ≤ n` has global property (R), for a class of frames of any mode.
* `hasGlobalR_of_framePatchingCodimOver`: the same for a frame of the mode `inert` that lies in the class as a frame of the mode `real`.
* `globalRTrivialInDim_of_framePatchingCodimOver`: the trivial frames with `n(A) ≤ n` have global property (R).

## The proof

The induction runs over the pairs `(A, m)` of a frame of the class with `n(A) ≤ n` and a bound `m` such that `A` has codimension at most `m` at every point of its link, ordered lexicographically by `(n(A), m, j(A))`. Every frame of the class has such a bound, by the statement. At `(A, m)` the induction hypothesis is `CodimSmallerR`: a frame `B` with `n(B) < n(A)` comes before `(A, m)` with any of its bounds, a frame with `n(B) = n(A)` and codimension at most `m - 1` comes before it with the bound `m - 1`, and a frame with `n(B) = n(A)`, `j(B) < j(A)` and codimension at most `m` comes before it with the bound `m`. The restated Statement P then gives a patching system with P1, P2 and P4 to P8, P3 is Proposition 11.3.3, and Proposition 11.3.6 gives global property (R).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

variable {p n : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p]

omit [Fact p.Prime] [CharP k p] in
/-- Theorem 11.2.4 for a class `𝒜` of frames of any mode `md`, as in `FramePatchingCodimOver`: every frame of `𝒜` with `n(A) ≤ n` has global property (R). The proof is the triple induction on `(n(A), m, j(A))`. -/
theorem hasGlobalR_of_framePatchingCodimOver_mode {md : DomMode} {𝒜 : LinkFrame.{u} k md → Prop}
    (hcod : ∀ A, 𝒜 A → ∃ m, A.CodimLE m)
    (hP : ∀ A, 𝒜 A → A.n ≤ n → ∃ G : A.FrameSystem p,
      G.sys.Gluing ∧ G.sys.SliceGluing ∧ ∀ m, G.CodimClauses 𝒜 m)
    (A : LinkFrame.{u} k md) (hA : 𝒜 A) (hn : A.n ≤ n) : A.HasGlobalR p := by
  let F := {x : LinkFrame.{u} k md × ℕ // 𝒜 x.1 ∧ x.1.n ≤ n ∧ x.1.CodimLE x.2}
  suffices h : ∀ x : F, x.1.1.HasGlobalR p by
    obtain ⟨m, hm⟩ := hcod A hA
    exact h ⟨(A, m), hA, hn, hm⟩
  refine lex_induction (fun x : F => toLex (x.1.1.n, toLex (x.1.2, x.1.1.j)))
    (P := fun x => x.1.1.HasGlobalR p) fun x ih => ?_
  obtain ⟨⟨A, m⟩, hA, hn, hm⟩ := x
  have hsm : A.CodimSmallerR p 𝒜 m := by
    intro B hB hcase
    rcases hcase with hlt | ⟨heq, hpos, hcB⟩ | ⟨heq, hj, hcB⟩
    · obtain ⟨m', hm'⟩ := hcod B hB
      exact ih ⟨(B, m'), hB, hlt.le.trans hn, hm'⟩
        (by simp only [Prod.Lex.toLex_lt_toLex]; exact Or.inl hlt)
    · exact ih ⟨(B, m - 1), hB, heq.le.trans hn, hcB⟩
        (by simp only [Prod.Lex.toLex_lt_toLex]; exact Or.inr ⟨heq, Or.inl (by omega)⟩)
    · exact ih ⟨(B, m), hB, heq.le.trans hn, hcB⟩
        (by simp [Prod.Lex.toLex_lt_toLex, heq, hj])
  obtain ⟨G, hglue, hslice, hcl⟩ := hP A hA hn
  obtain ⟨hext, hthick, hfam, hpt⟩ := hcl m hm hsm
  exact G.hasGlobalR
    { gluing := hglue
      sliceGluing := hslice
      rationalRank := G.rationalRank
      localBox := fun i w => (hpt w).1 i
      extension := hext
      thickening := hthick
      familyPrincipalization := hfam
      chartsNearFibres := fun w => (hpt w).2 }

omit [Fact p.Prime] [CharP k p] in
/-- Theorem 11.2.4 for the class of the restated Statement `P_n(k)`. If `k` is F-finite, Statements `M_n(k)`, `F_n(k)`, `C_n(k)` hold and `𝒜` is a class as in `FramePatchingCodimOver`, then every frame `A` with `n(A) ≤ n` that lies in `𝒜` as a frame of the mode `real` (`LinkFrame.toReal`) has global property (R). -/
theorem hasGlobalR_of_framePatchingCodimOver {𝒜 : LinkFrame.{u} k .real → Prop}
    (hcod : ∀ A, 𝒜 A → ∃ m, A.CodimLE m)
    (hP : ∀ A, 𝒜 A → A.n ≤ n → ∃ G : A.FrameSystem p,
      G.sys.Gluing ∧ G.sys.SliceGluing ∧ ∀ m, G.CodimClauses 𝒜 m)
    (A : LinkFrame.{u} k) (hA : 𝒜 A) (hn : A.n ≤ n) : A.HasGlobalR p :=
  A.hasGlobalR_of_toReal (hasGlobalR_of_framePatchingCodimOver_mode hcod hP A hA hn)

/-- Theorem 11.2.4 for the trivial frames from the restated Statement `P_n(k)`. If `k` is F-finite and Statements `M_n(k)`, `F_n(k)` and `C_n(k)` hold, then every trivial frame over `k` with `n(A) ≤ n` has global property (R), the hypothesis of Theorem 12.3.1. -/
theorem globalRTrivialInDim_of_framePatchingCodimOver (hP : FramePatchingCodimOver p n k)
    (hk : IsFFiniteField k p) (hL : LinkInputsOver p k n) : GlobalRTrivialInDim p n k := by
  obtain ⟨𝒜, htriv, hcod, hsys⟩ := hP hk hL
  exact fun A hA hn => hasGlobalR_of_framePatchingCodimOver hcod hsys A (htriv A hA) hn

end Singularity
