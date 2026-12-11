/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.Assembly
import Singularity.MainTheorem.Conditional

/-!
# The main theorem over perfect fields, conditional form

This file proves Theorem 22.1.3 of Volume 10 (Corollary 1.6.5): over a perfect field `k` of characteristic `p`, the conclusions of Theorem 22.1.1 from Statement X of Part IV in place of Statement M, with Statement O proved (`Monomialization.statementO_of_perfect`), with Statements `F_n(k)`, `C_n(k)` and `P_n(k)` and a positive answer to Question 8.4.3. It also proves Theorem 22.1.4, the same over a field finitely generated over a perfect field.

## Main results

* `resolution_of_perfect_of_statements_charP`: Theorem 22.1.3, Corollary 1.6.5 from Statement X, with Statement O proved and `T_n` from `F_n(k)`.
* `resolution_of_finiteType_over_perfect_charP`: Theorem 22.1.4.

## The choices

Step 2 of Theorem 22.1.3 is Theorem 17.5.1 for one `n`, `Monomialization.monomialization_of_perfect`. It has no named input: the case of Theorem 13.4.3 [Kuh10, Theorem 1.1] that its proof uses is proved (`Monomialization.mem_henselizationIn_gaussTower`). Its Statement `T_n` comes from Statement `F_n(k)` by the answer to Question 25.2.2 (`Monomialization.statementT_of_approximateAdditiveFlowOver`), so Statement T is not a hypothesis. Its Statement O is Statement 16.5.6, proved over perfect fields (`Monomialization.statementO_of_perfect`), so Statement O is not a hypothesis either; Statement X is. Theorem 22.1.4 has the same over `F`, with Corollary 17.6.4 in place of Theorem 17.5.1 and the shift of Statement F, Theorem 19.2.5 (`ApproximateAdditiveFlowOver.shift`).

These theorems are not in `Singularity.MainTheorem.Conditional`, because the answer to Question 25.2.2 imports the local uniformization of Part IV, which imports that file.
-/

universe u

namespace Singularity

/-- **Corollary 1.6.5** of Volume 10 in characteristic `p`, from the Statements of Part IV (Theorem 22.1.3). Let `k` be a perfect field of characteristic `p` and `n ≥ 0`.

Assume the open Statement X in transcendence degree `d` for `1 ≤ d ≤ n - 1` (`hX`) and the open Statements `F_n(k)`, `C_n(k)` and `P_n(k)` (`hF`, `hC`, `hP`), and a positive answer to Question 8.4.3 (a), (b) and (c) for `k` and `n` (`hQa`, `hQb`, `hQc`). There is no other hypothesis, as in `resolution_charP`. Statement O holds in every transcendence degree (Statement 16.5.6, `Monomialization.statementO_of_perfect`). Statement `T_n` follows from `F_n(k)` by Question 25.2.2 (`Monomialization.statementT_of_approximateAdditiveFlowOver`), and with Statements O and X it gives `M_n(k)` by Theorem 17.5.1 (`Monomialization.monomialization_of_perfect`, Step 2 of the proof).

Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`. Step 1 of the book, that a perfect field is F-finite, is `isFFiniteField_of_perfectRing`. -/
theorem resolution_of_perfect_of_statements_charP {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p]
    (hX : ∀ d, 1 ≤ d → d ≤ n - 1 → Monomialization.StatementX k p d)
    (hF : ApproximateAdditiveFlowOver p k n)
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) : ResolutionConclusionsOver n k :=
  resolution_charP k (isFFiniteField_of_perfectRing k p)
    ⟨⟨Monomialization.monomialization_of_perfect k
      (fun d hd hd' => ⟨Monomialization.statementO_of_perfect k d, hX d hd hd'⟩)
      (Monomialization.statementT_of_approximateAdditiveFlowOver hF), hF, hC⟩, hQa, hQb, hQc, hP⟩

/-- **Theorem 22.1.4** of Volume 10 in characteristic `p`, fields finitely generated over a perfect field. Let `F` be a perfect field of characteristic `p`, let `k ⊇ F` be a field finitely generated over `F` with `trdeg_F k = r` (`hk`, `hr`), and let `n ≥ 0`.

Assume the open Statement X in transcendence degree `d` for `1 ≤ d ≤ n + r - 1` over `F` (`hX`), and the open Statement `F_{n+r}(F)` (`hF`), which gives Statement `T_{n+r}` over `F` by Question 25.2.2 (`Monomialization.statementT_of_approximateAdditiveFlowOver`). Assume also the open Statements `C_n(k)` and `P_n(k)` (`hC`, `hP`), and a positive answer to Question 8.4.3 (a), (b) and (c) for `k` and `n` (`hQa`, `hQb`, `hQc`). There is no other hypothesis, as in `resolution_charP`. Statement O over `F` holds in every transcendence degree (Statement 16.5.6, `Monomialization.statementO_of_perfect`).

Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`. Statement `M_n(k)` is Corollary 17.6.4, Theorem 17.5.1 over `F` (`Monomialization.monomialization_of_perfect`) followed by the shift of Theorem 17.6.3, as in `resolution_of_finiteType_over_perfect_of_monomialization`. Statement `F_n(k)` is the shift of Theorem 19.2.5 (`ApproximateAdditiveFlowOver.shift`). Step 1 of the book, that `k` is F-finite, follows from Theorem 3.2.4(c) (`isFFiniteField_of_essFiniteType`), since the perfect field `F` is F-finite. -/
theorem resolution_of_finiteType_over_perfect_charP {p n r : ℕ} [Fact p.Prime] (F k : Type u)
    [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k] (hk : IsFunctionField F k)
    (hr : Algebra.trdeg F k = r)
    (hX : ∀ d, 1 ≤ d → d ≤ n + r - 1 → Monomialization.StatementX F p d)
    (hF : ApproximateAdditiveFlowOver p F (n + r))
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_finiteType_over_perfect_of_monomialization F k hk hr
    (Monomialization.monomialization_of_perfect F
      (fun d hd hd' => ⟨Monomialization.statementO_of_perfect F d, hX d hd hd'⟩)
      (Monomialization.statementT_of_approximateAdditiveFlowOver hF)) hF hC hP hQa hQb hQc

end Singularity
