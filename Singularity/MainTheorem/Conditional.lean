/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Reduction
import Singularity.Frames.ReductionMain
import Singularity.MainTheorem.Inputs
import Singularity.Monomialization.Statements
import Singularity.Reduction.Principalization
import Singularity.Scheme.RegularLocus

/-!
# The main theorem, conditional form

This file proves Theorem 22.1.1 of Volume 10: over an F-finite field `k`, Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)` and a positive answer to Question 8.4.3 for `k` and `n` give `OB_n(k)`, resolution of every variety of dimension at most `n` by one blowup along an ideal with the singular locus as support, and the monomial form of `OB_n(k)`. It also proves Theorem 22.1.3, the same conclusions over a perfect field with Statements O, X and T of Part IV in place of Statement M, and Theorem 22.1.4, the same over a field finitely generated over a perfect field, through the dimension shifts of Statements M and F.

The proof follows the book. The positive answer to Question 8.4.3 gives property (R) at every valuative point (`propertyRAtInDim_of_linkInputsOver`), Statement `P_n(k)` and Theorem 11.2.4 give global property (R) (`hasGlobalR_of_hasPropertyRAt_over`), Theorem 12.3.1 gives one blowup with the monomial clause (`OneBlowup.oneBlowupMonomialInDim_of_inputsOver`), and Corollaries 8.1.6 and 8.1.7 give the three conclusions.

## Main definitions

* `ResolutionConclusionsOver n k`: conclusions (1), (2) and (3) of Theorem 22.1.1 for `k` and `n`.
* `MonomializationOfStatementsOXT p n k`: Step 2 of the proof of Theorem 22.1.3, Statements O, X and `T_n` give `M_n(k)` over a perfect field `k`.
* `MonomializationShift F k e n`, `FlowShift p F k r m`: Theorems 17.6.3 and 19.2.5, the dimension shifts of Statements M and F from a perfect field `F` to a field `k` finitely generated over `F`.

## Main results

* `ResolutionConclusionsOver.of_oneBlowupMonomialInDim`: the three conclusions from Theorem 12.3.1 over `k`.
* `oneBlowupMonomialInDim_of_mainInputsOver`: the hypotheses of Theorem 22.1.1 give the conclusion of Theorem 12.3.1 over `k`.
* `resolution_of_statements`: Theorem 22.1.1.
* `resolution_of_perfect_of_statements`: Theorem 22.1.3.
* `resolution_of_finiteType_over_perfect`: Theorem 22.1.4.

## The choices

The book assumes that `k` is F-finite of characteristic `p`. The deduction does not use this, so `resolution_of_statements` holds for every field `k`.

One hypothesis of `resolution_of_statements` is not a hypothesis of the book: `OneBlowup.OneBlowupInputsOver p n k`, Steps 1 to 5 of the proof of Theorem 12.3.1 over `k`, which the book proves and the main line does not prove yet. The singular locus of a variety is closed by `regularLocus_isOpen_of_field` (EGA IV 7.8.3).

Theorem 22.1.3 has one hypothesis that is not a hypothesis of the book: `MonomializationOfStatementsOXT p n k`, the proof of Theorem 17.5.1 for one `n` (Corollary 17.4.2 and Theorem 13.1.11), which the book proves and the main line does not prove yet. Theorem 22.1.4 has three: the same Step 2 over `F`, and the shift theorems 17.6.3 and 19.2.5 (`MonomializationShift`, `FlowShift`), which the book proves and the main line does not prove yet.

A pair `(X, B)` over `k` is a variety `X` over `k` with an ideal sheaf `B` whose support contains the singular locus and has empty interior (Definition 8.1.1).
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- The conclusions of Theorem 22.1.1 for the field `k` and `n`.

1. `OB_n(k)`: every pair `(X, B)` over `k` with `dim X ≤ n` has a strong resolution by one blowup.
2. Every variety `X` over `k` with `dim X ≤ n` has a resolution `σ : W ⟶ X` in the sense of Definition 8.1.5 that is the blowup along an ideal sheaf `J` with `V(J) = Sing X`, such that `W` is regular, `σ` is an isomorphism over `X ∖ Sing X` and `σ⁻¹(Sing X)` is an snc divisor of `W`.
3. For every pair `(X, B)` over `k` with `dim X ≤ n` and every ideal sheaf `I` with `V(I) ⊆ B`, there is a strong resolution `σ : W ⟶ X` of `(X, B)` such that `I 𝒪_W` is invertible and is generated at every point of `W` by a monomial in local equations of the components of `σ⁻¹(B)`. -/
structure ResolutionConclusionsOver (n : ℕ) (k : Type u) [Field k] : Prop where
  /-- Conclusion (1), `OB_n(k)`. -/
  oneBlowup : ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f],
    topologicalKrullDim X ≤ n → ∀ B : X.IdealSheafData, (regularLocus X)ᶜ ⊆ (B.support : Set X) →
      interior (B.support : Set X) = ∅ →
        ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolutionOfPair π J B
  /-- Conclusion (2), resolution by one blowup along an ideal with the singular locus as support. -/
  resolution : ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f],
    topologicalKrullDim X ≤ n →
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData),
        (J.support : Set X) = (regularLocus X)ᶜ ∧ IsStrongResolution π J ∧ IsResolution π
  /-- Conclusion (3), the monomial form of `OB_n(k)`. -/
  monomial : ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f],
    topologicalKrullDim X ≤ n → ∀ B : X.IdealSheafData, (regularLocus X)ᶜ ⊆ (B.support : Set X) →
      interior (B.support : Set X) = ∅ → ∀ I : X.IdealSheafData, (I.support : Set X) ⊆ B.support →
        ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolutionOfPair π J B ∧
          IsInvertibleInverseImage π I ∧ ∃ E : W.IdealSheafData,
            (E.support : Set W) = π.base ⁻¹' B.support ∧ IsSncDivisor E ∧
              ∀ y : W, IsMonomialIn (stalkIdeal E y) (pullbackIdealAt π I y)

/-- The conclusions of Theorem 22.1.1 from the conclusion of Theorem 12.3.1 over `k`. Conclusion (3) is Corollary 8.1.7, conclusion (1) is its case `I = B`, and conclusion (2) is Corollary 8.1.6: conclusion (1) for the pair `(X, Sing X)`, whose boundary is the vanishing ideal of the singular locus. The singular locus is closed (`regularLocus_isOpen_of_field`) and has empty interior because a variety is reduced. -/
theorem ResolutionConclusionsOver.of_oneBlowupMonomialInDim {n : ℕ} {k : Type u} [Field k]
    (h : OneBlowupMonomialInDim.{u} n k) : ResolutionConclusionsOver n k where
  oneBlowup X f _ hX B hB hint :=
    let ⟨W, π, J, hJ, _⟩ := h.exists_monomialPrincipalization X f hX hB hint (I := B) subset_rfl
    ⟨W, π, J, hJ⟩
  resolution X f _ hX := by
    have : LocallyOfFiniteType f := IsVariety.finiteType
    have : IsReduced X := IsVariety.reduced (f := f)
    have := Reduction.isNoetherian_of_isVariety f
    let Z : TopologicalSpace.Closeds X := ⟨(regularLocus X)ᶜ, (regularLocus_isOpen_of_field X f).isClosed_compl⟩
    have hB : ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) = (regularLocus X)ᶜ := by
      simp [Z]
    obtain ⟨W, π, J, hJ, -⟩ := h.exists_monomialPrincipalization X f hX hB.ge
      (by rw [hB]; exact interior_compl_regularLocus_of_isReduced X) subset_rfl
    exact ⟨W, π, J, (hJ.support_subset.trans hB.le).antisymm hJ.compl_regularLocus_subset,
      hJ.isStrongResolution hB, hJ.isResolution hB⟩
  monomial X f _ hX _ hB hint _ hI := h.exists_monomialPrincipalization X f hX hB hint hI

/-- The hypotheses of Theorem 22.1.1 give the conclusion of Theorem 12.3.1 over `k`. The positive answer to Question 8.4.3 gives property (R) at every valuative point, Statement `P_n(k)` and Theorem 11.2.4 give global property (R) of every link frame over `k` with `n(A) ≤ n`, in particular of the trivial ones, and Theorem 12.3.1 with Steps 1 to 5 of its proof gives one blowup. -/
theorem oneBlowupMonomialInDim_of_mainInputsOver {p n : ℕ} [Fact p.Prime] {k : Type u} [Field k]
    (h : MainInputsOver p n k) (hin : OneBlowup.OneBlowupInputsOver p n k) :
    OneBlowupMonomialInDim.{u} n k :=
  OneBlowup.oneBlowupMonomialInDim_of_inputsOver hin fun A _ hA =>
    hasGlobalR_of_hasPropertyRAt_over h.framePatching
      (propertyRAtInDim_of_linkInputsOver h.chartNearFibre h.chartsOverBoxes h.newFlow
        h.linkInputs) A hA

/-- Theorem 22.1.1, resolution over F-finite fields, conditional form. Let `k` be an F-finite field of characteristic `p > 0` and `n ≥ 0`. Assume Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n` (together `MainInputsOver p n k`). Then conclusions (1), (2) and (3) hold over `k` (`ResolutionConclusionsOver n k`).

A further hypothesis is a result that the book proves and the main line does not prove yet: Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` (`hin`). The book assumes that `k` is F-finite of characteristic `p`. The deduction uses neither assumption, so the theorem is stated for every field `k`, which is stronger. -/
theorem resolution_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    (h : MainInputsOver p n k) (hin : OneBlowup.OneBlowupInputsOver p n k) :
    ResolutionConclusionsOver n k :=
  .of_oneBlowupMonomialInDim (oneBlowupMonomialInDim_of_mainInputsOver h hin)

/-- Step 2 of the proof of Theorem 22.1.3, the proof of Theorem 17.5.1 for one `n`. Let `k` be a perfect field of characteristic `p` and `n ≥ 0`. If Statements O and X hold in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` holds, then `M_n(k)` holds. For `n ≥ 1` the book gets local monomialization from Corollary 17.4.2 and then the conclusion of Statement M from Theorem 13.1.11; for `n = 0` there is no valuation ring of rank one to consider. The book proves this, and the main line does not prove it yet. -/
def MonomializationOfStatementsOXT (p n : ℕ) (k : Type u) [Field k] [PerfectField k] [CharP k p] :
    Prop :=
  (∀ d, 1 ≤ d → d ≤ n - 1 → Monomialization.StatementO k p d ∧ Monomialization.StatementX k p d) →
    Monomialization.StatementT k n → RankOneMonomializationOver k n

/-- Theorem 22.1.3, perfect ground fields with the Statements of Part IV. Let `k` be a perfect field of characteristic `p` and `n ≥ 0`. Assume Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` (`hOX`, `hT`), assume Statements `F_n(k)`, `C_n(k)` and `P_n(k)` (`hF`, `hC`, `hP`), and assume that Question 8.4.3 has a positive answer for `k` and `n` (its parts `hQa`, `hQb` and `hQc`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`.

Two further hypotheses are results that the book proves and the main line does not prove yet: Step 2 of the proof, Statements O, X and `T_n` give `M_n(k)` (`hM`), and Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` (`hin`). Step 1 of the book, that a perfect field is F-finite, is not needed, since `resolution_of_statements` holds for every field. -/
theorem resolution_of_perfect_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p]
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 →
      Monomialization.StatementO k p d ∧ Monomialization.StatementX k p d)
    (hT : Monomialization.StatementT k n) (hF : ApproximateAdditiveFlowOver p k n)
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) (hM : MonomializationOfStatementsOXT p n k)
    (hin : OneBlowup.OneBlowupInputsOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_statements k ⟨⟨hM hOX hT, hF, hC⟩, hQa, hQb, hQc, hP⟩ hin

/-- Theorem 17.6.3, the shift for Statement M. Let `F` be a perfect field, `k ⊇ F` a field finitely generated over `F` with `trdeg_F k = e`, and `n ≥ 0`. If `M_{n+e}(F)` holds, then `M_n(k)` holds. The book proves this, and the main line does not prove it yet. -/
def MonomializationShift (F k : Type u) [Field F] [PerfectField F] [Field k] [Algebra F k]
    (e n : ℕ) : Prop :=
  IsFunctionField F k → Algebra.trdeg F k = e →
    RankOneMonomializationOver F (n + e) → RankOneMonomializationOver k n

/-- Theorem 19.2.5, the shift for Statement F. Let `F` be a perfect field and `k ⊇ F` a field finitely generated over `F` with `r = trdeg_F k`, and `m ≥ 0`. If `F_{m+r}(F)` holds, then `F_m(k)` holds. The book proves this, and the main line does not prove it yet. -/
def FlowShift (p : ℕ) [Fact p.Prime] (F k : Type u) [Field F] [PerfectField F] [Field k]
    [Algebra F k] (r m : ℕ) : Prop :=
  IsFunctionField F k → Algebra.trdeg F k = r →
    ApproximateAdditiveFlowOver p F (m + r) → ApproximateAdditiveFlowOver p k m

/-- Theorem 22.1.4, fields finitely generated over a perfect field. Let `F` be a perfect field of characteristic `p`, let `k ⊇ F` be a field finitely generated over `F` with `trdeg_F k = r` (`hk`, `hr`), and let `n ≥ 0`. Assume Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n + r - 1` and Statement `T_{n+r}`, all over `F` (`hOX`, `hT`); assume Statements `F_{n+r}(F)`, `C_n(k)` and `P_n(k)` (`hF`, `hC`, `hP`); and assume that Question 8.4.3 has a positive answer for `k` and `n` (its parts `hQa`, `hQb` and `hQc`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`.

Four further hypotheses are results that the book proves and the main line does not prove yet: Step 2 of the proof of Theorem 22.1.3 over `F` with `n + r` in place of `n` (`hM`), Theorem 17.6.3 (`hMs`), Theorem 19.2.5 (`hFs`), and Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` (`hin`). Step 1 of the book, that `k` is F-finite, is not needed, since `resolution_of_statements` holds for every field. -/
theorem resolution_of_finiteType_over_perfect {p n r : ℕ} [Fact p.Prime] (F k : Type u) [Field F]
    [PerfectField F] [CharP F p] [Field k] [Algebra F k] (hk : IsFunctionField F k)
    (hr : Algebra.trdeg F k = r)
    (hOX : ∀ d, 1 ≤ d → d ≤ n + r - 1 →
      Monomialization.StatementO F p d ∧ Monomialization.StatementX F p d)
    (hT : Monomialization.StatementT F (n + r)) (hF : ApproximateAdditiveFlowOver p F (n + r))
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) (hM : MonomializationOfStatementsOXT p (n + r) F)
    (hMs : MonomializationShift F k r n) (hFs : FlowShift p F k r n)
    (hin : OneBlowup.OneBlowupInputsOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_statements k ⟨⟨hMs hk hr (hM hOX hT), hFs hk hr hF, hC⟩, hQa, hQb, hQc, hP⟩ hin

end Singularity
