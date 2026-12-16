/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Lex
import Singularity.Frames.LinkPatching
import Singularity.Frames.LocalBox
import Singularity.Frames.RationalRank
import Singularity.Statements.Reduction

/-!
# Global property (R) and the reduction theorem from property (R) at points

This file proves Proposition 11.2.3(3), Theorem 11.2.4 from Statement P and the abstract patching theorem by lexicographic induction, Theorem 8.5.1 from Theorems 11.2.4 and 12.3.1, and the field `linkPatching` of `PatchedKernelsInDim` from Question 8.4.3, Statement P and Theorem 12.3.1.

## Main results

* `LinkFrame.mu_lt_of_mem_roundClass`, `LinkFrame.mu_lt_of_mem_closureClass`: Proposition 11.2.3(3).
* `hasGlobalR_of_hasPropertyRAt_over`, `hasGlobalR_of_hasPropertyRAt`: Statement P and the abstract patching theorem give Theorem 11.2.4, over one field and over all F-finite fields.
* `reduction_of_globalR`: Theorems 11.2.4 and 12.3.1 give Theorem 8.5.1.
* `oneBlowup_of_propertyRAt`: Statement P, the abstract patching theorem and Theorem 12.3.1 give Theorem 8.5.1.
* `propertyRAtInDim_of_linkInputsOver`, `propertyRAtInDim_of_linkInputs`: positive answers to parts (a), (b) and (c) of Question 8.4.3 give property (R) at every valuative point.
* `linkInputsGiveGlobalR_of_propertyRAt`: parts (a), (b) and (c) of Question 8.4.3 and Theorem 11.2.4 give `LinkInputsGiveGlobalRFFiniteInDim`.
* `linkPatchingInDim_of_propertyRAt`: Corollary 8.5.2. Parts (a), (b) and (c) of Question 8.4.3, Statement P, the abstract patching theorem and Theorem 12.3.1 give `LinkPatchingInDim`.

## The proof of Theorem 11.2.4

The induction runs over the frames `A` with `n(A) ≤ n`. Statement P gives a patching system `G` of `A` with clauses (b) to (g); clause (a) is its field `vis_res`. P1 and P2 are clauses (b) and (c), and P3 is Proposition 11.3.3. At a valuative point of `L(A)`, property (R) gives P4 and P8 (Proposition 11.4.1); at the other points clause (d) gives them, since the frames of `B_cl(A)` have smaller `μ` and effective dimension at most `n`. Clause (f) gives P5 and P7 when `m(A) = 0`, and clause (e) when `m(A) ≥ 1`. Clause (g) gives P6. Then Proposition 11.3.6, which uses the abstract patching theorem (Theorem 10.2.1), gives global property (R) for `A`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A B : LinkFrame.{u} k}

/-- Proposition 11.2.3(3) for `B_rd(A)`: a frame of `B_rd(A)` has smaller invariant `μ`. -/
theorem mu_lt_of_mem_roundClass (hB : B ∈ A.roundClass) : B.mu < A.mu := by
  obtain ⟨hn, hm⟩ := hB
  simp only [mu, Prod.Lex.toLex_lt_toLex, hn, lt_irrefl, true_and, false_or]
  exact Or.inl hm

/-- Proposition 11.2.3(3) for `B_cl(A)`: a frame of `B_cl(A)` has smaller invariant `μ`. -/
theorem mu_lt_of_mem_closureClass (hB : B ∈ A.closureClass) : B.mu < A.mu := by
  obtain ⟨hn, hnj, hm⟩ := hB
  simp only [mu, Prod.Lex.toLex_lt_toLex]
  rcases hn.lt_or_eq with hn | hn
  · exact Or.inl hn
  · refine Or.inr ⟨hn, ?_⟩
    rcases hm.lt_or_eq with hm | hm
    · exact Or.inl hm
    · exact Or.inr ⟨hm, by omega⟩

end LinkFrame

/-- Theorem 11.2.4 over the field `k`, from Statement `P_n(k)` and the abstract patching theorem (Theorem 10.2.1). The induction is lexicographic induction on `μ(A) = (n(A), m(A), j(A))` (Lemma 11.2.1), over the frames of effective dimension at most `n`. For each frame, Statement P gives a patching system with clauses (b) to (g), and clause (a) is its field `vis_res`. With Propositions 11.3.3 (P3) and 11.4.1 (P4 and P8 at valuative points) it satisfies P1 to P8, and Proposition 11.3.6 gives global property (R). -/
theorem hasGlobalR_of_hasPropertyRAt_over {p n : ℕ} {k : Type u} [Field k]
    (hP : FramePatchingOver p n k) (hR : PropertyRAtInDim p n k) (A : LinkFrame.{u} k)
    (hA : A.n ≤ n) : A.HasGlobalR p := by
  refine lex_induction (F := {A : LinkFrame.{u} k // A.n ≤ n}) (fun B => B.1.mu)
    (P := fun B => B.1.HasGlobalR p) (fun B ih => ?_) ⟨A, hA⟩
  obtain ⟨A, hA⟩ := B
  obtain ⟨G, hglue, hslice, hnv, hrd, hcz, hcl⟩ := hP A hA
  have hcl' : ∀ C ∈ A.closureClass, C.HasPropertyRAtValuative p ∧ C.HasGlobalR p :=
    fun C hC => ⟨hR C (hC.1.trans hA),
      ih ⟨C, hC.1.trans hA⟩ (LinkFrame.mu_lt_of_mem_closureClass hC)⟩
  have hpt : ∀ w, G.sys.LocalBoxAt w ∧ G.sys.ChartsNearFibreAt w := by
    intro w
    by_cases hw : (G.link w).IsValuative
    · exact ⟨G.localBoxAt_of_hasPropertyRAt (hR A hA _ hw),
        G.chartsNearFibreAt_of_hasPropertyRAt (hR A hA _ hw)⟩
    · exact hnv hcl' w hw
  have hext : G.sys.Extension ∧ G.sys.FamilyPrincipalization := by
    rcases Nat.eq_zero_or_pos A.m with h0 | hpos
    · exact hcz h0 (hR A hA)
    · exact hrd hpos (hR A hA) fun C hC =>
        ih ⟨C, hC.1.le.trans hA⟩ (LinkFrame.mu_lt_of_mem_roundClass hC)
  exact G.hasGlobalR
    { gluing := hglue
      sliceGluing := hslice
      rationalRank := G.rationalRank
      localBox := fun i w => (hpt w).1 i
      extension := hext.1
      thickening := hcl fun C hC => (hcl' C hC).2
      familyPrincipalization := hext.2
      chartsNearFibres := fun w => (hpt w).2 }

/-- Theorem 11.2.4 over F-finite fields, from Statement P over each F-finite field (`hasGlobalR_of_hasPropertyRAt_over`). -/
theorem hasGlobalR_of_hasPropertyRAt {p n : ℕ} [Fact p.Prime]
    (hP : FramePatchingInDim.{u} p n) :
    GlobalROfPropertyRAtFFiniteInDim.{u} p n :=
  fun k _ _ hk hR => hasGlobalR_of_hasPropertyRAt_over (hP k hk) hR

/-- Theorem 8.5.1 from Theorems 11.2.4 and 12.3.1. Theorem 11.2.4 gives global property (R) for every frame of effective dimension at most `n`, in particular for the trivial ones, and Theorem 12.3.1 turns it into one blowup. -/
theorem reduction_of_globalR {p n : ℕ} [Fact p.Prime] (h11 : GlobalROfPropertyRAtFFiniteInDim.{u} p n)
    (h12 : StrongResolutionOfGlobalRFFiniteInDim.{u} p n) : ReductionFFiniteInDim.{u} p n :=
  fun k _ _ hk hR => h12 k hk fun A _ hA => h11 k hk hR A hA

/-- Theorem 8.5.1 from Statement P, the abstract patching theorem and Theorem 12.3.1. -/
theorem oneBlowup_of_propertyRAt {p n : ℕ} [Fact p.Prime]
    (hP : FramePatchingInDim.{u} p n)
    (h12 : StrongResolutionOfGlobalRFFiniteInDim.{u} p n) : ReductionFFiniteInDim.{u} p n :=
  reduction_of_globalR (hasGlobalR_of_hasPropertyRAt hP) h12

/-- Positive answers to parts (a), (b) and (c) of Question 8.4.3 for `k` and `n`, with Statements `M_n(k)`, `F_n(k)` and `C_n(k)`, give property (R) at every valuative point of every link frame over `k` of effective dimension at most `n`. -/
theorem propertyRAtInDim_of_linkInputsOver {p n : ℕ} [Fact p.Prime] {k : Type u} [Field k]
    (ha : ChartNearFibreOfLinkInputsOver p n k) (hb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hc : NewFlowOfLinkInputsOver p n k) (hL : LinkInputsOver p k n) : PropertyRAtInDim p n k :=
  fun A hA w hw => ⟨ha hL A hA w hw, hb hL A hA w hw, hc hL A hA w hw⟩

/-- Positive answers to parts (a), (b) and (c) of Question 8.4.3 give property (R) at every valuative point of every link frame of effective dimension at most `n`. -/
theorem propertyRAtInDim_of_linkInputs {p n : ℕ} [Fact p.Prime]
    (ha : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFFiniteInDim.{u} p n) (hL : LinkInputsFFinite.{u} p n)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) : PropertyRAtInDim p n k :=
  propertyRAtInDim_of_linkInputsOver (ha k hk) (hb k hk) (hc k hk) (hL.over k hk)

/-- Parts (a), (b) and (c) of Question 8.4.3 and Theorem 11.2.4 give global property (R) for the trivial frames from the inputs at the link. -/
theorem linkInputsGiveGlobalR_of_propertyRAt {p n : ℕ} [Fact p.Prime]
    (ha : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFFiniteInDim.{u} p n) (h11 : GlobalROfPropertyRAtFFiniteInDim.{u} p n) :
    LinkInputsGiveGlobalRFFiniteInDim.{u} p n :=
  fun hL k _ _ hk A _ hA => h11 k hk (propertyRAtInDim_of_linkInputs ha hb hc hL k hk) A hA

/-- Corollary 8.5.2 in the form of the field `linkPatching` of `PatchedKernelsInDim`: parts (a), (b) and (c) of Question 8.4.3, Statement P, the abstract patching theorem and Theorem 12.3.1 give it. -/
theorem linkPatchingInDim_of_propertyRAt {p n : ℕ} [Fact p.Prime]
    (ha : ChartNearFibreOfLinkInputsFFiniteInDim.{u} p n)
    (hb : ChartsOverBoxesOfLinkInputsFFiniteInDim.{u} p n)
    (hc : NewFlowOfLinkInputsFFiniteInDim.{u} p n) (hP : FramePatchingInDim.{u} p n)
    (h12 : StrongResolutionOfGlobalRFFiniteInDim.{u} p n) : LinkPatchingInDim.{u} p n :=
  linkPatchingInDim_of_globalR
    (linkInputsGiveGlobalR_of_propertyRAt ha hb hc (hasGlobalR_of_hasPropertyRAt hP)) h12

end Singularity
