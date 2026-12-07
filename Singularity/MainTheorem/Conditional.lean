/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Reduction
import Singularity.Frames.ReductionMain
import Singularity.MainTheorem.Inputs
import Singularity.Monomialization.Main.FFinite
import Singularity.Reduction.Principalization
import Singularity.Scheme.RegularLocus

/-!
# The main theorem, conditional form

This file proves Theorem 22.1.1 of Volume 10: over an F-finite field `k`, Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)` and a positive answer to Question 8.4.3 for `k` and `n` give `OB_n(k)`, resolution of every variety of dimension at most `n` by one blowup along an ideal with the singular locus as support, and the monomial form of `OB_n(k)`. It also proves Theorem 22.1.3, the same conclusions over a perfect field with Statements O, X and T of Part IV in place of Statement M, and Theorem 22.1.4, the same over a field finitely generated over a perfect field, through the dimension shifts of Statements M and F.

The proof follows the book. The positive answer to Question 8.4.3 gives property (R) at every valuative point (`propertyRAtInDim_of_linkInputsOver`), Statement `P_n(k)` and Theorem 11.2.4 give global property (R) (`hasGlobalR_of_hasPropertyRAt_over`), Theorem 12.3.1 gives one blowup with the monomial clause (`OneBlowup.oneBlowupMonomialInDim_of_inputsOver`), and Corollaries 8.1.6 and 8.1.7 give the three conclusions.

## Main definitions

* `ResolutionConclusionsOver n k`: conclusions (1), (2) and (3) of Theorem 22.1.1 for `k` and `n`.
* `FlowShift p F k r m`: Theorem 19.2.5, the dimension shift of Statement F from a perfect field `F` to a field `k` finitely generated over `F`.

## Main results

* `ResolutionConclusionsOver.of_oneBlowupMonomialInDim`: the three conclusions from Theorem 12.3.1 over `k`.
* `oneBlowupMonomialInDim_of_mainInputsOver`: the hypotheses of Theorem 22.1.1 give the conclusion of Theorem 12.3.1 over `k`.
* `resolution_of_statements`: Theorem 22.1.1.
* `resolution_of_perfect_of_statements`: Theorem 22.1.3.
* `resolution_of_finiteType_over_perfect`: Theorem 22.1.4.

## The choices

The book assumes that `k` is F-finite of characteristic `p`. The deduction does not use this, so `resolution_of_statements` holds for every field `k`.

One hypothesis of `resolution_of_statements` is not a hypothesis of the book: `OneBlowup.OneBlowupInputsOver p n k`, Steps 1 to 5 of the proof of Theorem 12.3.1 over `k`, which the book proves and the main line does not prove yet. The singular locus of a variety is closed by `regularLocus_isOpen_of_field` (EGA IV 7.8.3).

Step 2 of Theorem 22.1.3 is Theorem 17.5.1 for one `n`, `Monomialization.monomialization_of_perfect`. Its proof uses results that the book proves and the main line does not prove yet, Lemmas 13.1.8 and 13.2.5, Theorem 13.4.5, Proposition 14.3.5(b), Theorem 17.1.6 and Proposition 17.2.2, which give Theorem 17.2.3, the inputs of Theorem 17.3.2 from Chapter 15 (Theorem 15.2.3, Lemma 15.4.4(a), Theorem 15.4.5, Lemmas 15.5.1(b) and 15.5.2 and Theorem 15.5.3), Proposition 14.1.1(b) and Theorem 13.1.11 (`Monomialization.MonomializationInputs p n k`), and these are hypotheses of Theorem 22.1.3. Theorem 22.1.4 has the same over `F`, with Corollary 17.6.4 (`Monomialization.monomialization_of_finiteType_over_perfect`) in place of Theorem 17.5.1, and the shift theorem 19.2.5 (`FlowShift`), which the book proves and the main line does not prove yet.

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

/-- Theorem 22.1.3, perfect ground fields with the Statements of Part IV. Let `k` be a perfect field of characteristic `p` and `n ≥ 0`. Assume Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` (`hOX`, `hT`), assume Statements `F_n(k)`, `C_n(k)` and `P_n(k)` (`hF`, `hC`, `hP`), and assume that Question 8.4.3 has a positive answer for `k` and `n` (its parts `hQa`, `hQb` and `hQc`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`.

Step 2 of the proof, Statements O, X and `T_n` give `M_n(k)`, is Theorem 17.5.1 (`Monomialization.monomialization_of_perfect`). Two further hypotheses are results that the book proves and the main line does not prove yet: Lemmas 13.1.8 and 13.2.5, Theorem 13.4.5, Proposition 14.3.5(b), Theorem 17.1.6 and Proposition 17.2.2, which give Theorem 17.2.3, the inputs of Theorem 17.3.2 from Chapter 15, Proposition 14.1.1(b) and Theorem 13.1.11, which the proof of Theorem 17.5.1 uses (`hM`), and Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` (`hin`). Step 1 of the book, that a perfect field is F-finite, is not needed, since `resolution_of_statements` holds for every field. -/
theorem resolution_of_perfect_of_statements {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p]
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 →
      Monomialization.StatementO k p d ∧ Monomialization.StatementX k p d)
    (hT : Monomialization.StatementT k n) (hF : ApproximateAdditiveFlowOver p k n)
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) (hM : Monomialization.MonomializationInputs p n k)
    (hin : OneBlowup.OneBlowupInputsOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_statements k
    ⟨⟨Monomialization.monomialization_of_perfect k hOX hT hM, hF, hC⟩, hQa, hQb, hQc, hP⟩ hin

/-- Theorem 19.2.5, the shift for Statement F. Let `F` be a perfect field and `k ⊇ F` a field finitely generated over `F` with `r = trdeg_F k`, and `m ≥ 0`. If `F_{m+r}(F)` holds, then `F_m(k)` holds. The book proves this, and the main line does not prove it yet. -/
def FlowShift (p : ℕ) [Fact p.Prime] (F k : Type u) [Field F] [PerfectField F] [Field k]
    [Algebra F k] (r m : ℕ) : Prop :=
  IsFunctionField F k → Algebra.trdeg F k = r →
    ApproximateAdditiveFlowOver p F (m + r) → ApproximateAdditiveFlowOver p k m

/-- Theorem 22.1.4, fields finitely generated over a perfect field. Let `F` be a perfect field of characteristic `p`, let `k ⊇ F` be a field finitely generated over `F` with `trdeg_F k = r` (`hk`, `hr`), and let `n ≥ 0`. Assume Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n + r - 1` and Statement `T_{n+r}`, all over `F` (`hOX`, `hT`); assume Statements `F_{n+r}(F)`, `C_n(k)` and `P_n(k)` (`hF`, `hC`, `hP`); and assume that Question 8.4.3 has a positive answer for `k` and `n` (its parts `hQa`, `hQb` and `hQc`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`.

Statement `M_n(k)` is Corollary 17.6.4 (`Monomialization.monomialization_of_finiteType_over_perfect`), Theorem 17.5.1 over `F` followed by the shift of Theorem 17.6.3. Three further hypotheses are results that the book proves and the main line does not prove yet: the inputs of Theorem 17.5.1 over `F` with `n + r` in place of `n` (`hM`), Theorem 19.2.5 (`hFs`), and Steps 1 to 5 of the proof of Theorem 12.3.1 over `k` (`hin`). Step 1 of the book, that `k` is F-finite, is not needed, since `resolution_of_statements` holds for every field. -/
theorem resolution_of_finiteType_over_perfect {p n r : ℕ} [Fact p.Prime] (F k : Type u) [Field F]
    [PerfectField F] [CharP F p] [Field k] [Algebra F k] (hk : IsFunctionField F k)
    (hr : Algebra.trdeg F k = r)
    (hOX : ∀ d, 1 ≤ d → d ≤ n + r - 1 →
      Monomialization.StatementO F p d ∧ Monomialization.StatementX F p d)
    (hT : Monomialization.StatementT F (n + r)) (hF : ApproximateAdditiveFlowOver p F (n + r))
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) (hM : Monomialization.MonomializationInputs p (n + r) F)
    (hFs : FlowShift p F k r n)
    (hin : OneBlowup.OneBlowupInputsOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_statements k
    ⟨⟨Monomialization.monomialization_of_finiteType_over_perfect F k hk hr hOX hT hM,
      hFs hk hr hF, hC⟩, hQa, hQb, hQc, hP⟩ hin

end Singularity
