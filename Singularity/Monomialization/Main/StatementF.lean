/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.Assembly
import Singularity.Monomialization.Main.FFinite
import Singularity.Monomialization.Main.LocalUniformization

/-!
# Statement M over perfect fields from Statement F

Item M2 of issue #1433: over a perfect field `k` of characteristic `p`, Statement `F_n(k)` gives Statement `M_n(k)` and local uniformization in transcendence degree at most `n`. Over a field finitely generated over a perfect field `F` with `trdeg_F k = r`, Statement `F_{n+r}(F)` gives `M_n(k)`. Statement F gives Statement T by Question 25.2.2 (`statementT_of_approximateAdditiveFlowOver`, item T8), and Statement T gives Statement M by Theorem 17.5.1 and Corollary 17.6.4 (item M1).

## Main results

* `monomializationRatRank_of_perfect_of_statementF`: `M_n(k)` in the form of the book from `F_n(k)`.
* `monomialization_of_perfect_of_statementF`: the same, in the weaker form `RankOneMonomializationOver`.
* `localUniformization_of_perfect_of_statementF`: Corollary 17.5.2(a) from `F_n(k)`.
* `monomializationRatRank_of_finiteType_over_perfect_of_statementF`: Corollary 17.6.4 from `F_{n+r}(F)`.
* `monomialization_of_finiteType_over_perfect_of_statementF`: the same, in the weaker form.

## Choices

Statements O and X over perfect fields of characteristic `p`, in every transcendence degree, are the explicit hypotheses `hO` and `hX`. Their types are those of `statementO_of_perfect` (item O7) and `statementX_of_perfect` (item W12), so the two hypotheses go once those are proved, and Statement F is then the only hypothesis.

These results are not in `Main/Monomialization.lean`, because the answer to Question 25.2.2 (`Flows/Terminal/Assembly.lean`) imports that file.
-/

universe u

namespace Singularity.Monomialization

/-- **Item M2**, Statement M over a perfect field from Statement F. Let `k` be a perfect field of characteristic `p`, with Statements O and X over perfect fields of characteristic `p` as the hypotheses `hO` and `hX`, of the types of `statementO_of_perfect` and `statementX_of_perfect`. If Statement `F_n(k)` holds, then `M_n(k)` holds in the form of the book. Statement `T_n` comes from `F_n(k)` by Question 25.2.2 (`statementT_of_approximateAdditiveFlowOver`). -/
theorem monomializationRatRank_of_perfect_of_statementF {p n : ℕ} [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (k : Type u) [Field k] [PerfectField k] [CharP k p] (hF : ApproximateAdditiveFlowOver p k n) :
    RankOneMonomializationRatRankOver k n :=
  monomializationRatRank_of_perfect_of_statementT hO hX k
    (statementT_of_approximateAdditiveFlowOver hF)

/-- Item M2 in the weaker form `RankOneMonomializationOver`, with the hypotheses of `monomializationRatRank_of_perfect_of_statementF`. -/
theorem monomialization_of_perfect_of_statementF {p n : ℕ} [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (k : Type u) [Field k] [PerfectField k] [CharP k p] (hF : ApproximateAdditiveFlowOver p k n) :
    RankOneMonomializationOver k n :=
  (monomializationRatRank_of_perfect_of_statementF hO hX k hF).rankOneMonomializationOver

/-- Item M2, Corollary 17.5.2(a) from Statement F. Let `k` be a perfect field of characteristic `p`, with Statements O and X over perfect fields as the hypotheses `hO` and `hX`. If Statement `F_n(k)` holds, then every valuation ring `V` of rank one of a function field `K/k` with `trdeg_k K ≤ n` and `k ⊆ V` has local uniformization. -/
theorem localUniformization_of_perfect_of_statementF {p n : ℕ} [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (k : Type u) [Field k] [PerfectField k] [CharP k p] (hF : ApproximateAdditiveFlowOver p k n)
    {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (hn : Algebra.trdeg k K ≤ n) (V : ValuationSubring K) (hV : Nonempty V.valuation.RankOne)
    (hkV : ∀ c : k, algebraMap k K c ∈ V) : HasLocalUniformization k V :=
  localUniformization_of_perfect_of_statementT hO hX k
    (statementT_of_approximateAdditiveFlowOver hF) hK hn V hV hkV

/-- Item M2, Corollary 17.6.4 from Statement F, in the form of the book. Let `F` be a perfect field of characteristic `p` and `k ⊇ F` a field finitely generated over `F` with `trdeg_F k = r`, with Statements O and X over perfect fields as the hypotheses `hO` and `hX`. If Statement `F_{n+r}(F)` holds, then `M_n(k)` holds. -/
theorem monomializationRatRank_of_finiteType_over_perfect_of_statementF {p n r : ℕ} [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (F k : Type u) [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k]
    (hk : IsFunctionField F k) (hr : Algebra.trdeg F k = r)
    (hF : ApproximateAdditiveFlowOver p F (n + r)) : RankOneMonomializationRatRankOver k n :=
  monomializationRatRank_of_finiteType_over_perfect_of_statementT hO hX F k hk hr
    (statementT_of_approximateAdditiveFlowOver hF)

/-- Item M2, Corollary 17.6.4 from Statement F, in the weaker form `RankOneMonomializationOver`, with the hypotheses of `monomializationRatRank_of_finiteType_over_perfect_of_statementF`. -/
theorem monomialization_of_finiteType_over_perfect_of_statementF {p n r : ℕ} [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (F k : Type u) [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k]
    (hk : IsFunctionField F k) (hr : Algebra.trdeg F k = r)
    (hF : ApproximateAdditiveFlowOver p F (n + r)) : RankOneMonomializationOver k n :=
  (monomializationRatRank_of_finiteType_over_perfect_of_statementF hO hX F k hk hr
    hF).rankOneMonomializationOver

end Singularity.Monomialization
