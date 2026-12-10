/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.FU
import Singularity.MainTheorem.Corollaries

/-!
# The main theorems in characteristic `p`

This file states Theorems 1.6.4 and 1.6.6 and Corollary 1.6.5 of Volume 10, and Theorem 22.1.4, in characteristic `p`. Their only hypotheses are the open hypotheses of the book:

* Statements `M_n(k)` (or, over a perfect field `F` with `k = F` or `k` finitely generated over `F`, Statements O, X and `T` over `F`), `F_n(k)` (or `F_{n+r}(F)`), `C_n(k)` and `P_n(k)`;
* a positive answer to Question 8.4.3 for `k` and `n`, parts (a), (b) and (c).

Over an F-finite field they are the fields of `MainInputsOver p n k`.

The inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, with no hypotheses: the results of Kato that the proof uses are proved in characteristic `p`. These are A.3.2 (`katoChartNear p`), A.3.3, that is Proposition 9.1.2(c) (`katoLogRefinement_of_field`), and A.3.4, that is Theorem 12.1.3 for integral schemes of finite type over an F-finite field (`toricResolutionOfLogRegularCharP p`). So the theorems of this file rest only on the open Statements and Question 8.4.3.

## Main results

* `resolution_charP`: Theorem 1.6.4 (Theorem 22.1.1) over an F-finite field of characteristic `p`.
* `resolution_of_perfect_charP`: Corollary 1.6.5 (Corollary 22.2.3) over a perfect field of characteristic `p`.
* `resolution_of_perfect_of_statements_charP`: Corollary 1.6.5 over a perfect field from Statements O, X and `T_n` in place of `M_n(k)` (Theorem 22.1.3).
* `resolution_of_finiteType_over_perfect_charP`: Theorem 22.1.4 over a field finitely generated over a perfect field.
* `resolution_of_FU_charP`: Theorem 1.6.6 (Theorem 23.2.2(b)) over a field of class (FU).
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {p n : ℕ} [Fact p.Prime]

/-- **Theorem 1.6.4** of Volume 10 (Theorem 22.1.1) in characteristic `p`. Let `k` be an F-finite field of characteristic `p` and `n ≥ 0`.

Assume the open Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and a positive answer to Question 8.4.3 (a), (b) and (c) for `k` and `n` (together `MainInputsOver p n k`). The results of Kato that the proof uses (A.3.2, A.3.3 and A.3.4) are proved in characteristic `p`, so there is no other hypothesis.

Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`. -/
theorem resolution_charP (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p)
    (h : MainInputsOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_statements k hk h (.of_charP p)

/-- **Corollary 1.6.5** of Volume 10 (Corollary 22.2.3) in characteristic `p`. Let `k` be a perfect field of characteristic `p` and `n ≥ 0`.

Assume the open Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)`, and a positive answer to Question 8.4.3 (a), (b) and (c) for `k` and `n` (`MainInputsOver p n k`). There is no other hypothesis, as in `resolution_charP`.

Then the conclusions of Theorem 22.1.1 hold over `k`. Moreover, every regular `W` proper over a variety over `k` is smooth over `k`, and so is every component of an snc divisor on `W`. -/
theorem resolution_of_perfect_charP (k : Type u) [Field k] [PerfectField k] [CharP k p]
    (h : MainInputsOver p n k) :
    ResolutionConclusionsOver n k ∧
      ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f] (W : Scheme.{u}) (σ : W ⟶ X)
        [IsProper σ], IsRegularScheme W → ∀ D : W.IdealSheafData, IsSncDivisor D →
          IsSmoothWithComponents (σ ≫ f) D :=
  resolution_of_perfect k h (.of_charP p)

/-- **Corollary 1.6.5** of Volume 10 in characteristic `p`, from the Statements of Part IV (Theorem 22.1.3). Let `k` be a perfect field of characteristic `p` and `n ≥ 0`.

Assume the open Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and `T_n`, which give `M_n(k)` by Theorem 17.5.1. Assume also the open Statements `F_n(k)`, `C_n(k)` and `P_n(k)`, and a positive answer to Question 8.4.3 (a), (b) and (c) for `k` and `n`. There is no other hypothesis.

Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`. -/
theorem resolution_of_perfect_of_statements_charP (k : Type u) [Field k] [PerfectField k]
    [CharP k p]
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 →
      Monomialization.StatementO k p d ∧ Monomialization.StatementX k p d)
    (hTn : Monomialization.StatementT k n) (hF : ApproximateAdditiveFlowOver p k n)
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) :
    ResolutionConclusionsOver n k :=
  resolution_of_perfect_of_statements k hOX hTn hF hC hP hQa hQb hQc (.of_charP p)

/-- **Theorem 22.1.4** of Volume 10 in characteristic `p`, fields finitely generated over a perfect field. Let `F` be a perfect field of characteristic `p`, let `k ⊇ F` be a field finitely generated over `F` with `trdeg_F k = r`, and let `n ≥ 0`.

Assume the open Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n + r - 1` and `T_{n+r}`, all over `F`, and the open Statement `F_{n+r}(F)`. Assume also the open Statements `C_n(k)` and `P_n(k)`, and a positive answer to Question 8.4.3 (a), (b) and (c) for `k` and `n`. There is no other hypothesis, as in `resolution_charP`.

Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`. -/
theorem resolution_of_finiteType_over_perfect_charP {r : ℕ} (F k : Type u) [Field F]
    [PerfectField F] [CharP F p] [Field k] [Algebra F k] (hk : IsFunctionField F k)
    (hr : Algebra.trdeg F k = r)
    (hOX : ∀ d, 1 ≤ d → d ≤ n + r - 1 →
      Monomialization.StatementO F p d ∧ Monomialization.StatementX F p d)
    (hTn : Monomialization.StatementT F (n + r)) (hF : ApproximateAdditiveFlowOver p F (n + r))
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_finiteType_over_perfect F k hk hr hOX hTn hF hC hP hQa hQb hQc (.of_charP p)

/-- **Theorem 1.6.6** of Volume 10 (Theorem 23.2.2(b)) in characteristic `p`. Let `K` be a field of characteristic `p` in class (FU).

Assume, for every F-finite subfield `k ⊆ K` with `K / k` separable, the open Statements `M_n(k)`, `F_n(k)`, `C_n(k)` and `P_n(k)` and a positive answer to Question 8.4.3 (a), (b) and (c) (`MainInputsOver p n k`). There is no other hypothesis, as in `resolution_charP`.

Then every reduced separated scheme of finite type over `K` of dimension at most `n` has a strong resolution by one blowup. -/
theorem resolution_of_FU_charP {K : Type u} [Field K] [CharP K p] (hK : IsFU p K)
    (h : ∀ k : Subfield K, IsFFiniteField k p → IsSeparablyPlaced p k → MainInputsOver p n k) :
    ResolutionOver n K :=
  resolution_of_FU_of_statements hK h (.of_charP p)

end Singularity
