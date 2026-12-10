/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.Conditional
import Singularity.MainTheorem.SmallDimTwoStatements

/-!
# The main theorem in dimensions two and three

Theorems 22.1.1, 22.1.3 and 22.1.4 of Volume 10 of the handbook in dimensions two and three, with the hypotheses that Section 22.3 and Corollary 17.2.14 prove removed.

In dimension two, Statement `M_2(k)` holds over every field by Proposition 22.3.2 (`rankOneMonomializationOver_two`), from local uniformization in transcendence degree two (`LocalUniformizationTrdegTwo`, Volume 5, Proposition 3.1.2, cited; the book uses the resolution of surfaces [Lip78], A.7.1) and embedded resolution of curves [CJS20, Theorem 0.3] (`embeddedResolutionOfCurves`, A.7.2(a), proved). So, as Section 22.3 says ("What the method still needs in dimensions two and three"), the hypotheses of Theorem 22.1.1 for `n = 2` are Statements `F_2(k)`, `C_2(k)` and `P_2(k)` and a positive answer to Question 8.4.3 for `k` and `n = 2`. Over a perfect field this is Theorem 22.1.3 for `n = 2` as the remark after it reads it. There `T_2` holds by Corollary 17.2.14 and Statements O and X in transcendence degree one hold by Corollary 22.3.5, so no hypothesis of Part IV remains. Statement `M_2(k)` from Proposition 22.3.2 needs neither of them.

In dimension three over a perfect field of characteristic `p > 0`, Theorem 22.1.3 needs only Statements O and X in transcendence degree two among the Statements of Part IV, by the remark after Corollary 22.3.5. Statements O and X in transcendence degree one hold by Corollary 22.3.5, and `T_3` holds by Corollary 17.2.14(b), citing A.7.2(b) and A.7.3 (`monomialization_three_of_statementO_two`).

Theorem 22.1.4 treats a field `k` finitely generated over a perfect field `F`, with `trdeg_F k = r`, and needs Statement `M_{n+r}(F)`. For `n + r ≤ 2` this is Proposition 22.3.2 again, so no hypothesis of Part IV remains; for `n + r ≤ 3` it is the dimension three argument over `F`, which needs Statements O and X in transcendence degree two over `F`. The shift of Theorem 17.6.3 then gives `M_n(k)`, as in `resolution_of_finiteType_over_perfect_of_monomialization`.

## Main results

* `resolution_two_of_statements`: Theorem 22.1.1 for `n = 2`, over every F-finite field.
* `resolution_two_of_perfect`: Theorem 22.1.3 for `n = 2`, with no hypothesis of Part IV.
* `resolution_three_of_perfect`: Theorem 22.1.3 for `n = 3`, with Statements O and X in transcendence degree two as the only hypotheses of Part IV.
* `resolution_of_finiteType_over_perfect_two`, `resolution_of_finiteType_over_perfect_three`: Theorem 22.1.4 for `n + r ≤ 2`, with no hypothesis of Part IV, and for `n + r ≤ 3`, with Statements O and X in transcendence degree two over `F` as the only hypotheses of Part IV.
* `resolution_two_of_statements_charP`, `resolution_two_of_perfect_charP`, `resolution_three_of_perfect_charP`, `resolution_of_finiteType_over_perfect_two_charP`, `resolution_of_finiteType_over_perfect_three_charP`: the same over a field of characteristic `p`, with no `hin`, from `OneBlowup.OneBlowupInputs.of_charP`.

## What remains

These theorems carry, besides the cited inputs, the hypotheses that are open in their dimension.

* Statements `F_n(k)`, `C_n(k)` and `P_n(k)`, and the three parts of Question 8.4.3 for `k` and `n`, for `n = 2` and `n = 3`.
* For `n = 3`, Statements O and X in transcendence degree two.

The general forms also carry the inputs of Theorem 12.3.1 (`OneBlowup.OneBlowupInputs`, `hin`), as in `resolution_of_statements`. Over a field of characteristic `p` these are proved (`OneBlowup.OneBlowupInputs.of_charP`), and each theorem has a form with the suffix `_charP` that takes no `hin`. Theorem 17.5.1 has no named input: the case of Theorem 13.4.3 that its proof uses is proved (`Monomialization.mem_henselizationIn_gaussTower`).
-/

universe u

namespace Singularity

/-- **Theorem 22.1.1 for `n = 2`.** Let `k` be an F-finite field of characteristic `p > 0`. Assume Statements `F_2(k)`, `C_2(k)` and `P_2(k)` (`hF`, `hC`, `hP`), and assume that Question 8.4.3 has a positive answer for `k` and `n = 2` (its parts `hQa`, `hQb` and `hQc`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k` in dimension two.

Statement `M_2(k)` is Proposition 22.3.2 (`rankOneMonomializationOver_two`), from local uniformization in transcendence degree two (`htwo`, cited) and [CJS20, Theorem 0.3] (`embeddedResolutionOfCurves`). As in `resolution_of_statements`, the inputs of Theorem 12.3.1 (`hin`) are a named hypothesis. -/
theorem resolution_two_of_statements {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (htwo : LocalUniformizationTrdegTwo.{u})
    (hF : ApproximateAdditiveFlowOver p k 2)
    (hC : StableChartOver k 2) (hP : FramePatchingOver p 2 k)
    (hQa : ChartNearFibreOfLinkInputsOver p 2 k) (hQb : ChartsOverBoxesOfLinkInputsOver p 2 k)
    (hQc : NewFlowOfLinkInputsOver p 2 k) (hin : OneBlowup.OneBlowupInputs.{u} p) :
    ResolutionConclusionsOver 2 k :=
  resolution_of_statements k hk
    ⟨⟨rankOneMonomializationOver_two htwo embeddedResolutionOfCurves k, hF, hC⟩, hQa, hQb, hQc,
      hP⟩ hin

/-- **Theorem 22.1.1 for `n = 2`** in characteristic `p`: `resolution_two_of_statements` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem resolution_two_of_statements_charP {p : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] (hk : IsFFiniteField k p) (htwo : LocalUniformizationTrdegTwo.{u})
    (hF : ApproximateAdditiveFlowOver p k 2)
    (hC : StableChartOver k 2) (hP : FramePatchingOver p 2 k)
    (hQa : ChartNearFibreOfLinkInputsOver p 2 k) (hQb : ChartsOverBoxesOfLinkInputsOver p 2 k)
    (hQc : NewFlowOfLinkInputsOver p 2 k) : ResolutionConclusionsOver 2 k :=
  resolution_two_of_statements k hk htwo hF hC hP hQa hQb hQc (.of_charP p)

/-- **Theorem 22.1.3 for `n = 2`**, with no hypothesis of Part IV. Let `k` be a perfect field of characteristic `p`. Assume Statements `F_2(k)`, `C_2(k)` and `P_2(k)`, and assume that Question 8.4.3 has a positive answer for `k` and `n = 2`. Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k` in dimension two.

A perfect field is F-finite (`isFFiniteField_of_perfectRing`), so this is `resolution_two_of_statements`. Statement `M_2(k)` comes from Proposition 22.3.2, from local uniformization in transcendence degree two (`htwo`) and [CJS20, Theorem 0.3], in place of Theorem 17.5.1. -/
theorem resolution_two_of_perfect {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [PerfectField k]
    [CharP k p] (htwo : LocalUniformizationTrdegTwo.{u})
    (hF : ApproximateAdditiveFlowOver p k 2) (hC : StableChartOver k 2)
    (hP : FramePatchingOver p 2 k) (hQa : ChartNearFibreOfLinkInputsOver p 2 k)
    (hQb : ChartsOverBoxesOfLinkInputsOver p 2 k) (hQc : NewFlowOfLinkInputsOver p 2 k)
    (hin : OneBlowup.OneBlowupInputs.{u} p) : ResolutionConclusionsOver 2 k :=
  resolution_two_of_statements k (isFFiniteField_of_perfectRing k p) htwo hF hC hP hQa hQb hQc
    hin

/-- **Theorem 22.1.3 for `n = 2`** in characteristic `p`: `resolution_two_of_perfect` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem resolution_two_of_perfect_charP {p : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p] (htwo : LocalUniformizationTrdegTwo.{u})
    (hF : ApproximateAdditiveFlowOver p k 2) (hC : StableChartOver k 2)
    (hP : FramePatchingOver p 2 k) (hQa : ChartNearFibreOfLinkInputsOver p 2 k)
    (hQb : ChartsOverBoxesOfLinkInputsOver p 2 k) (hQc : NewFlowOfLinkInputsOver p 2 k) :
    ResolutionConclusionsOver 2 k :=
  resolution_two_of_perfect k htwo hF hC hP hQa hQb hQc (.of_charP p)

/-- **Theorem 22.1.3 for `n = 3`.** Let `k` be a perfect field of characteristic `p > 0`. Assume Statements O and X in transcendence degree two (`hO`, `hX`), assume Statements `F_3(k)`, `C_3(k)` and `P_3(k)` (`hF`, `hC`, `hP`), and assume that Question 8.4.3 has a positive answer for `k` and `n = 3` (its parts `hQa`, `hQb` and `hQc`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k` in dimension three.

Statement `M_3(k)` is Theorem 17.5.1 for `n = 3` (`Monomialization.monomialization_three_of_statementO_two`). Statements O and X in transcendence degree one there come from Corollary 22.3.5, from [Lip78] (`hL`) and [CJS20, Theorem 0.3] (`embeddedResolutionOfCurves`). Statement `T_3` comes from Corollary 17.2.14(b), from [CP08, CP09] (`hCP`, A.7.3) and [CJS20, Corollary 0.4] (`hDiv`, A.7.2(b)). The named inputs are those of Theorem 12.3.1 (`hin`). -/
theorem resolution_three_of_perfect {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [PerfectField k]
    [CharP k p] (hL : LipmanSurfaceResolution.{u})
    (hCP : ThreefoldResolution.{u}) (hDiv : EmbeddedResolutionOfDivisors.{u})
    (hO : Monomialization.StatementO k p 2) (hX : Monomialization.StatementX k p 2)
    (hF : ApproximateAdditiveFlowOver p k 3) (hC : StableChartOver k 3)
    (hP : FramePatchingOver p 3 k) (hQa : ChartNearFibreOfLinkInputsOver p 3 k)
    (hQb : ChartsOverBoxesOfLinkInputsOver p 3 k) (hQc : NewFlowOfLinkInputsOver p 3 k)
    (hin : OneBlowup.OneBlowupInputs.{u} p) :
    ResolutionConclusionsOver 3 k :=
  resolution_of_statements k (isFFiniteField_of_perfectRing k p)
    ⟨⟨Monomialization.monomialization_three_of_statementO_two k hL hCP hDiv hO hX,
      hF, hC⟩, hQa, hQb, hQc, hP⟩ hin

/-- **Theorem 22.1.3 for `n = 3`** in characteristic `p`: `resolution_three_of_perfect` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem resolution_three_of_perfect_charP {p : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p] (hL : LipmanSurfaceResolution.{u})
    (hCP : ThreefoldResolution.{u}) (hDiv : EmbeddedResolutionOfDivisors.{u})
    (hO : Monomialization.StatementO k p 2) (hX : Monomialization.StatementX k p 2)
    (hF : ApproximateAdditiveFlowOver p k 3) (hC : StableChartOver k 3)
    (hP : FramePatchingOver p 3 k) (hQa : ChartNearFibreOfLinkInputsOver p 3 k)
    (hQb : ChartsOverBoxesOfLinkInputsOver p 3 k) (hQc : NewFlowOfLinkInputsOver p 3 k) :
    ResolutionConclusionsOver 3 k :=
  resolution_three_of_perfect k hL hCP hDiv hO hX hF hC hP hQa hQb hQc (.of_charP p)

/-- **Theorem 22.1.4 for `n + r ≤ 2`**, with no hypothesis of Part IV. Let `F` be a perfect field of characteristic `p`, let `k ⊇ F` be a field finitely generated over `F` with `trdeg_F k = r` (`hk`, `hr`), and let `n + r ≤ 2`. Assume Statements `F_{n+r}(F)`, `C_n(k)` and `P_n(k)` (`hF`, `hC`, `hP`), and assume that Question 8.4.3 has a positive answer for `k` and `n` (its parts `hQa`, `hQb` and `hQc`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`.

Statement `M_{n+r}(F)` comes from Proposition 22.3.2 (`rankOneMonomializationOver_two`), from local uniformization in transcendence degree two (`htwo`) and [CJS20, Theorem 0.3] (`embeddedResolutionOfCurves`), in place of Theorem 17.5.1, so neither Statement `T_{n+r}` nor Statements O and X are needed. The rest is `resolution_of_finiteType_over_perfect_of_monomialization`. -/
theorem resolution_of_finiteType_over_perfect_two {p n r : ℕ} [Fact p.Prime] (F k : Type u)
    [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k] (hk : IsFunctionField F k)
    (hr : Algebra.trdeg F k = r) (hnr : n + r ≤ 2) (htwo : LocalUniformizationTrdegTwo.{u})
    (hF : ApproximateAdditiveFlowOver p F (n + r))
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) (hin : OneBlowup.OneBlowupInputs.{u} p) :
    ResolutionConclusionsOver n k :=
  resolution_of_finiteType_over_perfect_of_monomialization F k hk hr
    (fun K _ _ hK hK2 => rankOneMonomializationOver_two htwo embeddedResolutionOfCurves F K hK
      (hK2.trans (by exact_mod_cast hnr)))
    hF hC hP hQa hQb hQc hin

/-- **Theorem 22.1.4 for `n + r ≤ 2`** in characteristic `p`: `resolution_of_finiteType_over_perfect_two` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem resolution_of_finiteType_over_perfect_two_charP {p n r : ℕ} [Fact p.Prime]
    (F k : Type u) [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k]
    (hk : IsFunctionField F k) (hr : Algebra.trdeg F k = r) (hnr : n + r ≤ 2)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hF : ApproximateAdditiveFlowOver p F (n + r))
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_finiteType_over_perfect_two F k hk hr hnr htwo hF hC hP hQa hQb hQc (.of_charP p)

/-- **Theorem 22.1.4 for `n + r ≤ 3`**, with Statements O and X in transcendence degree two over `F` as the only hypotheses of Part IV. Let `F` be a perfect field of characteristic `p > 0`, let `k ⊇ F` be a field finitely generated over `F` with `trdeg_F k = r` (`hk`, `hr`), and let `n + r ≤ 3`. Assume Statements O and X in transcendence degree two over `F` (`hO`, `hX`), assume Statements `F_{n+r}(F)`, `C_n(k)` and `P_n(k)` (`hF`, `hC`, `hP`), and assume that Question 8.4.3 has a positive answer for `k` and `n` (its parts `hQa`, `hQb` and `hQc`). Then conclusions (1), (2) and (3) of Theorem 22.1.1 hold over `k`.

Statement `M_3(F)` is Theorem 17.5.1 for `n = 3` (`Monomialization.monomialization_three_of_statementO_two`), with Statements O and X in transcendence degree one from Corollary 22.3.5 and Statement `T_3` from Corollary 17.2.14(b), from [CP08, CP09] (`hCP`) and [CJS20, Corollary 0.4] (`hDiv`). It gives `M_{n+r}(F)`, and the rest is `resolution_of_finiteType_over_perfect_of_monomialization`. The named inputs are those of Theorem 12.3.1 (`hin`). -/
theorem resolution_of_finiteType_over_perfect_three {p n r : ℕ} [Fact p.Prime] (F k : Type u)
    [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k] (hk : IsFunctionField F k)
    (hr : Algebra.trdeg F k = r) (hnr : n + r ≤ 3) (hL : LipmanSurfaceResolution.{u})
    (hCP : ThreefoldResolution.{u})
    (hDiv : EmbeddedResolutionOfDivisors.{u}) (hO : Monomialization.StatementO F p 2)
    (hX : Monomialization.StatementX F p 2) (hF : ApproximateAdditiveFlowOver p F (n + r))
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) (hin : OneBlowup.OneBlowupInputs.{u} p) : ResolutionConclusionsOver n k :=
  resolution_of_finiteType_over_perfect_of_monomialization F k hk hr
    (fun K _ _ hK hK3 => Monomialization.monomialization_three_of_statementO_two F hL hCP
      hDiv hO hX K hK (hK3.trans (by exact_mod_cast hnr)))
    hF hC hP hQa hQb hQc hin

/-- **Theorem 22.1.4 for `n + r ≤ 3`** in characteristic `p`: `resolution_of_finiteType_over_perfect_three` with no `hin`. Over a field of characteristic `p` the inputs of Theorem 12.3.1 are `OneBlowup.OneBlowupInputs.of_charP p`, which takes no hypotheses. -/
theorem resolution_of_finiteType_over_perfect_three_charP {p n r : ℕ} [Fact p.Prime]
    (F k : Type u) [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k]
    (hk : IsFunctionField F k) (hr : Algebra.trdeg F k = r) (hnr : n + r ≤ 3)
    (hL : LipmanSurfaceResolution.{u}) (hCP : ThreefoldResolution.{u})
    (hDiv : EmbeddedResolutionOfDivisors.{u}) (hO : Monomialization.StatementO F p 2)
    (hX : Monomialization.StatementX F p 2) (hF : ApproximateAdditiveFlowOver p F (n + r))
    (hC : StableChartOver k n) (hP : FramePatchingOver p n k)
    (hQa : ChartNearFibreOfLinkInputsOver p n k) (hQb : ChartsOverBoxesOfLinkInputsOver p n k)
    (hQc : NewFlowOfLinkInputsOver p n k) : ResolutionConclusionsOver n k :=
  resolution_of_finiteType_over_perfect_three F k hk hr hnr hL hCP hDiv hO hX hF hC hP hQa hQb
    hQc (.of_charP p)

end Singularity
