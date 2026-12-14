/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RankOneDefectless
import Singularity.Valuation.T3CompletionAlgClosed
import Singularity.Valuation.T3DenseRationalAll
import Singularity.Valuation.T3NonFGAbsolute
import Singularity.Valuation.T2Proof
import Singularity.Valuation.T3StepByPthRootProof
import Singularity.Valuation.T3SplitDiscOfTypeFour

/-!
# The final assembly of Target T3

This file is box A4′ of the plan for Target T3 (milestone S11, issue #673). Target T3 is the wild case of corank one. Let `k` be an algebraically closed field of characteristic `p`, let `K/k` be a function field of transcendence degree `r + 1`, and let `V` be a valuation of `K/k` of rank 1 with residue field `k` and rational rank `r`. Let no `r` elements of the value group be independent modulo `p`. Then `K` has the property M for `V`, and `V` has local uniformization. The Lean statements are `Singularity.PropertyMWildCorankOne p r` and `Singularity.LocalUniformizationWildCorankOne p r`. The handbook statement is Volume 9, Problem 6.1.2 with Proposition 3.50.7, and Chapter 7, "The proof of Target T3".

The file puts together the results on main before #1065. Its main results have one named hypothesis: the field form of the theorem of Temkin, `TemkinTypeFourSplit p` ([Tem13, Theorem 3.2.3]). It is a definition of a proposition, not an axiom. `Singularity.T3Main.temkinTypeFourSplit_holds` proves it (Volume 9, Theorem 7.13.36, #1065), and `Singularity.T3Main` proves Target T3 with no named hypothesis. (UP_m) is proved for each `m` (`Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds`, #1035), and box K1 proves `TemkinTypeFourSplit p → TemkinSplitDiscOver p` (`Singularity.T3SplitDiscOfTypeFour.temkinSplitDiscOver_of_typeFour`, #1038).

## Main results

* `localUniformizationWildCorankOne_of_typeFour` and `propertyMWildCorankOne_of_typeFour`: Target T3 from `TemkinTypeFourSplit p` alone. `Singularity.T3Main` uses them to prove Target T3 with no named hypothesis (#1065).
* `localUniformizationWildCorankOne_of_temkinSplitDiscOver` and `propertyMWildCorankOne_of_temkinSplitDiscOver`: Target T3 from `TemkinSplitDiscOver p` alone.
* `t3Hypotheses_of_typeFour`: the four fields of `T3Hypotheses p r` from `TemkinTypeFourSplit p` alone.
* `localUniformization_rankOne_of_typeFour` and `propertyM_rankOne_of_typeFour`: Target T2 and Target T3 together for the cell `(r, 1)` and a prime `p`, from `TemkinTypeFourSplit p` alone.
* `t3Hypotheses_of_temkinOver`: the four fields of `Singularity.T3Assembly.T3Hypotheses p r` from `TemkinSplitDiscOver p` and (UP_r) in the form `Singularity.StepByPthRootProblem p r`.
* `stepByPthRootProblem_of_nonFG`: (UP_r) from Part I of Theorem A11.1 (`Singularity.NonFGStepDownAbsProblem p r`).
* `localUniformizationWildCorankOne_of_temkinOver` and `propertyMWildCorankOne_of_temkinOver`: Target T3 from `TemkinSplitDiscOver p` and `NonFGStepDownAbsProblem p r`. These were the first forms of this file (#1039), before #1035 proved (UP_m).
* `localUniformizationWildCorankOne_of_temkinOver_of_stepByPthRoot` and `propertyMWildCorankOne_of_temkinOver_of_stepByPthRoot`: the same with (UP_r) in place of `NonFGStepDownAbsProblem p r`.
* `hrWild_of_temkinOver`: HR(`K`) for each field of the wild case, from the same two hypotheses.
* `localUniformization_of_pDegree_le_holds`: Target T3 for the fields whose completion has the `p`-degree at most `p ^ r` (the case `d ≤ r`), with no hypothesis.
* `localUniformization_rankOne_of_temkinOver` and `propertyM_rankOne_of_temkinOver`: Target T2 and Target T3 together. For a prime `p`, each valuation of rank 1 with residue field `k` and rational rank `r` has local uniformization and the property M, with the same two hypotheses.
* `hasRationalHenselianSubfield_iff_exists_dense_holds` and `hasRationalHenselianSubfield_of_le_henselization_holds`: Theorem 7.4.2, part 3, and Corollary 7.2.16, part 2, for each value of `d`, with no hypothesis. These are the results of `Singularity.T3DenseRationalAll` with `Singularity.T3CompletionAlgClosed.completionIsAlgClosed_holds` in place of the hypothesis (F6).

## The fields of `T3Hypotheses`

| Field | Handbook, Volume 9 | Lean | Named hypothesis |
| --- | --- | --- | --- |
| `rationalM` | Theorem 7.5.30 (Theorem 3.47.2, part 3, case (a)) | `T3RankOneDefectless.rationalM_holds` (#1013) | none |
| `hrSmall` | Theorem 7.3.12 (Theorem 6.8.3) with Theorem 7.3.22 | `T3CompletionAlgClosed.hrSmall_holds` (#997) | none |
| `hrLarge` | Theorem 7.4.27, part 4 (Theorem 6.11.10, part 4), with Theorem 7.4.19 | `T3RankOneDefectless.hrLargeOfStep_of_temkinOver_holds` (#1006, #1013), with `T3SplitDiscOfTypeFour.temkinSplitDiscOver_of_typeFour` (#1038, Theorem 7.4.47) | `TemkinTypeFourSplit p` |
| `stepByPthRoot` | Problem 6.11.13, (UP_r), Theorem 7.12.7 | `T3StepByPthRootProof.stepByPthRootProblem_holds` (#1035), which joins box D12 (`T3NonFGAssembly.stepByPthRootProblem_holds`) with `T3RankOneDefectless.limitStepFactsRF_holds` | none |

## The named hypothesis of the main results

| Named hypothesis | Handbook, Volume 9 | Status | Box that removes it |
| --- | --- | --- | --- |
| `Singularity.T3QuotedInputs.TemkinTypeFourSplit p` | Theorem 7.13.36 (Theorem C), [Tem13, Theorem 3.2.3], in field form | proved in Lean as `Singularity.T3Main.temkinTypeFourSplit_holds` (#1065) | K2 and K3, through K4 (#1043, `T3TypeFourSplit.temkinTypeFourSplit_of_parts`) |

The former hypotheses are now theorems. `TemkinSplitDiscOver p` (Theorem 7.4.13, [Tem13, Theorem 3.2.6]) follows from `TemkinTypeFourSplit p` by box K1 (#1038). `NonFGStepDownAbsProblem p r` (Theorem 7.12.7, part 1) was the input of (UP_r) for a value group that is not finitely generated, and #1035 proves (UP_m) for each `m` with no named hypothesis. The quoted inputs `LimitStepFacts`, `KnafKuhlmannTrivialBase` and `AbhyankarDefectless` are not hypotheses of the results here: the rank one forms of #1013 prove them where Target T3 uses them.

## The proof

1. `t3Hypotheses_of_temkinOver` fills the four fields from the table above. `t3Hypotheses_of_typeFour` uses `temkinSplitDiscOver_of_typeFour` and `stepByPthRootProblem_holds`.
2. `Singularity.T3Assembly.localUniformizationWildCorankOne_of_hypotheses` and `Singularity.T3Assembly.propertyMWildCorankOne_of_hypotheses` give the two statements of Target T3 (Proposition 3.50.7, Theorem 5.10.3 and Lemma 3.45.6).
3. For the cell `(r, 1)`, Target T2 is `Singularity.T2Proof.localUniformizationTameCorankOne_holds` and `Singularity.T2Proof.t2Hypotheses_holds`, and `Singularity.T3Assembly` joins the tame case and the wild case.
4. In the case `d ≤ r`, `Singularity.T3Assembly.localUniformization_of_pDegree_le` with `rationalM_holds` and `hrSmall_holds` gives the result with no hypothesis. This case does not use (UP).

## The scope

* The main results of this file take `TemkinTypeFourSplit p` as a named hypothesis. Box K4 (#1043) proves it from the five named hypotheses of `T3TameClosureDescent.exists_generator` (`hreg`, `hA`, `htame`, `htype` and `hdesc`), and boxes K2 and K3 prove those hypotheses. `Singularity.T3Main.temkinTypeFourSplit_holds` joins these proofs (Volume 9, Theorem 7.13.36, #1065). With `localUniformizationWildCorankOne_of_typeFour` and `propertyMWildCorankOne_of_typeFour`, `Singularity.T3Main` gives Target T3 with no named hypothesis.
* The Lean proof of (UP_m) follows the route of Section 7.12 of the handbook (Theorem 7.12.7). No outside expert has read that route.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.
* `#print axioms` of the main theorems shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Problem 6.1.2, Problem 6.11.13, Proposition 3.50.7, Lemma 3.45.6 and Theorem 5.10.3.
* The handbook, Volume 9, Chapter 7: Corollary 7.2.16, Theorem 7.3.12, Theorem 7.4.2, Theorem 7.4.13, Theorem 7.4.19, Theorem 7.4.27, Theorem 7.4.47, Theorem 7.5.30, Theorem 7.12.7, Theorem 7.12.17 and Theorem 7.13.36.
* The research notes on Target T3: A11 (Theorem A11.1, Part I).
-/

open IntermediateField

namespace Singularity

namespace T3Proof

universe u

open T1DescentAssembly T2Assembly T3Assembly T3QuotedInputs

/-! ### The fields of `T3Hypotheses` -/

/-- **(UP_r) from Part I of Theorem A11.1** (Volume 9, Theorem 7.12.7 of the handbook, with Proposition 7.12.27 for a finitely generated value group). `NonFGStepDownAbsProblem p r` gives `StepByPthRootProblem p r`. This is `Singularity.T3NonFGAbsolute.stepByPthRootProblem_of_nonFGStepDownAbsProblem`. -/
theorem stepByPthRootProblem_of_nonFG {p r : ℕ} (hPI : NonFGStepDownAbsProblem.{u} p r) :
    StepByPthRootProblem.{u} p r :=
  T3NonFGAbsolute.stepByPthRootProblem_of_nonFGStepDownAbsProblem hPI

/-- **The four fields of `T3Hypotheses`** (Volume 9, Theorems 7.5.30, 7.3.12 and 7.4.27, part 4, and Problem 6.11.13 of the handbook). The corrected theorem of Temkin `TemkinSplitDiscOver p` and (UP_r) give `Singularity.T3Assembly.T3Hypotheses p r`. The fields `rationalM` and `hrSmall` need no hypothesis, `hrLarge` needs `TemkinSplitDiscOver p`, and `stepByPthRoot` is (UP_r). -/
theorem t3Hypotheses_of_temkinOver {p r : ℕ} (hT : TemkinSplitDiscOver.{u} p)
    (hUP : StepByPthRootProblem.{u} p r) : T3Hypotheses.{u} p r where
  rationalM := T3RankOneDefectless.rationalM_holds
  hrSmall := T3CompletionAlgClosed.hrSmall_holds
  stepByPthRoot := hUP
  hrLarge := T3RankOneDefectless.hrLargeOfStep_of_temkinOver_holds hT

/-- **HR in the wild case** (Volume 9, Problem 6.1.2 of the handbook in the form of Proposition 3.50.7, with Theorems 7.3.12 and 7.4.27, part 4). `TemkinSplitDiscOver p` and `NonFGStepDownAbsProblem p r` give HR(`K`) for each field of the wild case. -/
theorem hrWild_of_temkinOver {p r : ℕ} (hT : TemkinSplitDiscOver.{u} p)
    (hPI : NonFGStepDownAbsProblem.{u} p r) : HRWild.{u} p r :=
  hrWild_of_hypotheses (t3Hypotheses_of_temkinOver hT (stepByPthRootProblem_of_nonFG hPI))

/-! ### Target T3 -/

/-- **Target T3 for local uniformization, from (UP_r)** (Volume 9, Problem 6.1.2, Proposition 3.50.7 and Lemma 3.45.6 of the handbook). `TemkinSplitDiscOver p` and `StepByPthRootProblem p r` give `Singularity.LocalUniformizationWildCorankOne p r`. -/
theorem localUniformizationWildCorankOne_of_temkinOver_of_stepByPthRoot {p r : ℕ}
    (hT : TemkinSplitDiscOver.{u} p) (hUP : StepByPthRootProblem.{u} p r) :
    LocalUniformizationWildCorankOne.{u} p r :=
  localUniformizationWildCorankOne_of_hypotheses (t3Hypotheses_of_temkinOver hT hUP)

/-- **Target T3 for the property M, from (UP_r)** (Volume 9, Problem 6.1.2 and Proposition 3.50.7 of the handbook). `TemkinSplitDiscOver p` and `StepByPthRootProblem p r` give `Singularity.PropertyMWildCorankOne p r`. -/
theorem propertyMWildCorankOne_of_temkinOver_of_stepByPthRoot {p r : ℕ}
    (hT : TemkinSplitDiscOver.{u} p) (hUP : StepByPthRootProblem.{u} p r) :
    PropertyMWildCorankOne.{u} p r :=
  propertyMWildCorankOne_of_hypotheses (t3Hypotheses_of_temkinOver hT hUP)

/-- **Target T3 for local uniformization** (Volume 9, Problem 6.1.2, Proposition 3.50.7 and Lemma 3.45.6 of the handbook). The corrected theorem of Temkin `TemkinSplitDiscOver p` (Theorem 7.4.13) and Part I of Theorem A11.1 for the rational rank `r` (`NonFGStepDownAbsProblem p r`, Theorem 7.12.7, part 1) give `Singularity.LocalUniformizationWildCorankOne p r`. The forms `localUniformizationWildCorankOne_of_typeFour` and `propertyMWildCorankOne_of_typeFour` below remove the second hypothesis (#1035) and replace the first by `TemkinTypeFourSplit p` (#1038). -/
theorem localUniformizationWildCorankOne_of_temkinOver {p r : ℕ}
    (hT : TemkinSplitDiscOver.{u} p) (hPI : NonFGStepDownAbsProblem.{u} p r) :
    LocalUniformizationWildCorankOne.{u} p r :=
  localUniformizationWildCorankOne_of_temkinOver_of_stepByPthRoot hT
    (stepByPthRootProblem_of_nonFG hPI)

/-- **Target T3 for the property M** (Volume 9, Problem 6.1.2 and Proposition 3.50.7 of the handbook). The corrected theorem of Temkin `TemkinSplitDiscOver p` (Theorem 7.4.13) and Part I of Theorem A11.1 for the rational rank `r` (`NonFGStepDownAbsProblem p r`, Theorem 7.12.7, part 1) give `Singularity.PropertyMWildCorankOne p r`. The forms `localUniformizationWildCorankOne_of_typeFour` and `propertyMWildCorankOne_of_typeFour` below remove the second hypothesis (#1035) and replace the first by `TemkinTypeFourSplit p` (#1038). -/
theorem propertyMWildCorankOne_of_temkinOver {p r : ℕ}
    (hT : TemkinSplitDiscOver.{u} p) (hPI : NonFGStepDownAbsProblem.{u} p r) :
    PropertyMWildCorankOne.{u} p r :=
  propertyMWildCorankOne_of_temkinOver_of_stepByPthRoot hT (stepByPthRootProblem_of_nonFG hPI)

/-- **Target T3 in the case `d ≤ r`, with no hypothesis** (Volume 9, Theorem 7.3.12, Proposition 3.50.7 and Lemma 3.45.6 of the handbook). For each field of the wild case whose completion does not have the `p`-degree `p ^ (r + 1)`, `K` has the property M for `V`, and `V` has local uniformization. This case uses neither (UP) nor the theorem of Temkin. -/
theorem localUniformization_of_pDegree_le_holds {p r : ℕ} :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
            rationalRank V = r →
              (¬ ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) →
                ¬ IsAnalyticCompletion p r V → HasPropertyM k V ∧ HasLocalUniformization k V :=
  localUniformization_of_pDegree_le T3RankOneDefectless.rationalM_holds
    T3CompletionAlgClosed.hrSmall_holds

/-! ### Target T2 and Target T3 together -/

/-- **Local uniformization for the cell `(r, 1)` with residue field `k`** (Volume 9, Theorem 5.1.1 and Problem 6.1.2 of the handbook). Let `p` be a prime. With `TemkinSplitDiscOver p` and `NonFGStepDownAbsProblem p r`, each valuation of rank 1 with residue field `k` and rational rank `r`, of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`, has local uniformization. There is no condition on `Γ/pΓ`. Target T2 is `Singularity.T2Proof.localUniformizationTameCorankOne_holds`. -/
theorem localUniformization_rankOne_of_temkinOver (p r : ℕ) [Fact p.Prime]
    (hT : TemkinSplitDiscOver.{u} p) (hPI : NonFGStepDownAbsProblem.{u} p r) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
            rationalRank V = r → HasLocalUniformization k V :=
  localUniformization_of_tame_of_hypotheses (T2Proof.localUniformizationTameCorankOne_holds p r)
    (t3Hypotheses_of_temkinOver hT (stepByPthRootProblem_of_nonFG hPI))

/-- **The property M for the cell `(r, 1)` with residue field `k`** (Volume 9, Theorem 5.1.1 and Problem 6.1.2 of the handbook). Let `p` be a prime. With `TemkinSplitDiscOver p` and `NonFGStepDownAbsProblem p r`, each valuation of rank 1 with residue field `k` and rational rank `r`, of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`, has the property M. There is no condition on `Γ/pΓ`. Target T2 is `Singularity.T2Proof.t2Hypotheses_holds`. -/
theorem propertyM_rankOne_of_temkinOver (p r : ℕ) [Fact p.Prime]
    (hT : TemkinSplitDiscOver.{u} p) (hPI : NonFGStepDownAbsProblem.{u} p r) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
            rationalRank V = r → HasPropertyM k V :=
  propertyM_of_t2Hypotheses_of_t3Hypotheses (T2Proof.t2Hypotheses_holds p r)
    (t3Hypotheses_of_temkinOver hT (stepByPthRootProblem_of_nonFG hPI))

/-! ### Target T3 from the theorem of Temkin alone -/

/-- **The four fields of `T3Hypotheses` from the theorem of Temkin alone** (Volume 9, Theorems 7.5.30, 7.3.12, 7.4.27, part 4, and 7.4.47, and Problem 6.11.13 of the handbook). `TemkinTypeFourSplit p` gives `Singularity.T3Assembly.T3Hypotheses p r`. Box K1 gives `TemkinSplitDiscOver p` (`Singularity.T3SplitDiscOfTypeFour.temkinSplitDiscOver_of_typeFour`), and (UP_r) is `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds`. -/
theorem t3Hypotheses_of_typeFour {p r : ℕ} (hT : TemkinTypeFourSplit.{u} p) :
    T3Hypotheses.{u} p r :=
  t3Hypotheses_of_temkinOver (T3SplitDiscOfTypeFour.temkinSplitDiscOver_of_typeFour hT)
    (T3StepByPthRootProof.stepByPthRootProblem_holds p r)

/-- **Target T3 for local uniformization from `TemkinSplitDiscOver`** (Volume 9, Problem 6.1.2, Proposition 3.50.7 and Lemma 3.45.6 of the handbook). The corrected theorem of Temkin `TemkinSplitDiscOver p` (Theorem 7.4.13) gives `Singularity.LocalUniformizationWildCorankOne p r`. (UP_r) is `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds`. -/
theorem localUniformizationWildCorankOne_of_temkinSplitDiscOver {p r : ℕ}
    (hT : TemkinSplitDiscOver.{u} p) : LocalUniformizationWildCorankOne.{u} p r :=
  localUniformizationWildCorankOne_of_temkinOver_of_stepByPthRoot hT
    (T3StepByPthRootProof.stepByPthRootProblem_holds p r)

/-- **Target T3 for the property M from `TemkinSplitDiscOver`** (Volume 9, Problem 6.1.2 and Proposition 3.50.7 of the handbook). The corrected theorem of Temkin `TemkinSplitDiscOver p` (Theorem 7.4.13) gives `Singularity.PropertyMWildCorankOne p r`. (UP_r) is `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds`. -/
theorem propertyMWildCorankOne_of_temkinSplitDiscOver {p r : ℕ}
    (hT : TemkinSplitDiscOver.{u} p) : PropertyMWildCorankOne.{u} p r :=
  propertyMWildCorankOne_of_temkinOver_of_stepByPthRoot hT
    (T3StepByPthRootProof.stepByPthRootProblem_holds p r)

/-- **Target T3 for local uniformization** (Volume 9, Problem 6.1.2, Proposition 3.50.7 and Lemma 3.45.6 of the handbook). The field form of the theorem of Temkin `TemkinTypeFourSplit p` (Theorem 7.13.36, [Tem13, Theorem 3.2.3]) gives `Singularity.LocalUniformizationWildCorankOne p r`. This is the only named hypothesis. Box K4 reduces it to the parts of Theorem B, and boxes K2 and K3 prove them. `Singularity.T3Main.temkinTypeFourSplit_holds` proves it (#1065), so `Singularity.T3Main` gives Target T3 with no named hypothesis. -/
theorem localUniformizationWildCorankOne_of_typeFour {p r : ℕ}
    (hT : TemkinTypeFourSplit.{u} p) : LocalUniformizationWildCorankOne.{u} p r :=
  localUniformizationWildCorankOne_of_hypotheses (t3Hypotheses_of_typeFour hT)

/-- **Target T3 for the property M** (Volume 9, Problem 6.1.2 and Proposition 3.50.7 of the handbook). The field form of the theorem of Temkin `TemkinTypeFourSplit p` (Theorem 7.13.36, [Tem13, Theorem 3.2.3]) gives `Singularity.PropertyMWildCorankOne p r`. This is the only named hypothesis. Box K4 reduces it to the parts of Theorem B, and boxes K2 and K3 prove them. `Singularity.T3Main.temkinTypeFourSplit_holds` proves it (#1065), so `Singularity.T3Main` gives Target T3 with no named hypothesis. -/
theorem propertyMWildCorankOne_of_typeFour {p r : ℕ}
    (hT : TemkinTypeFourSplit.{u} p) : PropertyMWildCorankOne.{u} p r :=
  propertyMWildCorankOne_of_hypotheses (t3Hypotheses_of_typeFour hT)

/-- **Local uniformization for the cell `(r, 1)` from the theorem of Temkin alone** (Volume 9, Theorem 5.1.1 and Problem 6.1.2 of the handbook). Let `p` be a prime. With `TemkinTypeFourSplit p`, each valuation of rank 1 with residue field `k` and rational rank `r`, of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`, has local uniformization. There is no condition on `Γ/pΓ`. -/
theorem localUniformization_rankOne_of_typeFour (p r : ℕ) [Fact p.Prime]
    (hT : TemkinTypeFourSplit.{u} p) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
            rationalRank V = r → HasLocalUniformization k V :=
  localUniformization_of_tame_of_hypotheses (T2Proof.localUniformizationTameCorankOne_holds p r)
    (t3Hypotheses_of_typeFour hT)

/-- **The property M for the cell `(r, 1)` from the theorem of Temkin alone** (Volume 9, Theorem 5.1.1 and Problem 6.1.2 of the handbook). Let `p` be a prime. With `TemkinTypeFourSplit p`, each valuation of rank 1 with residue field `k` and rational rank `r`, of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`, has the property M. There is no condition on `Γ/pΓ`. -/
theorem propertyM_rankOne_of_typeFour (p r : ℕ) [Fact p.Prime]
    (hT : TemkinTypeFourSplit.{u} p) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
            rationalRank V = r → HasPropertyM k V :=
  propertyM_of_t2Hypotheses_of_t3Hypotheses (T2Proof.t2Hypotheses_holds p r)
    (t3Hypotheses_of_typeFour hT)

/-! ### Dense rational subfields with no hypothesis -/

section Dense

variable {r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k]
  [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- **HR and dense rational subfields, with no hypothesis** (Volume 9, Theorem 7.4.2, part 3, of the handbook, which is Theorem 6.11.2, part 3). This is `Singularity.T3DenseRationalAll.hasRationalHenselianSubfield_iff_exists_dense` with `Singularity.T3CompletionAlgClosed.completionIsAlgClosed_holds` in place of the fact (F6). -/
theorem hasRationalHenselianSubfield_iff_exists_dense_holds {p : ℕ} [Fact p.Prime] [CharP k p]
    (hS : IsT2Setting r k K Ω V W) :
    HasRationalHenselianSubfield r k K V W ↔
      ∃ (x : Fin r → K) (t : K), (∀ i, x i ≠ 0) ∧ HasFreeValues V x ∧
        DenseSubfield V.valuation (adjoin k (insert t (Set.range x))).toSubfield :=
  T3DenseRationalAll.hasRationalHenselianSubfield_iff_exists_dense (p := p)
    T3CompletionAlgClosed.completionIsAlgClosed_holds hS

/-- **HR goes down from a field between `K` and `K^h`, with no hypothesis** (Volume 9, Corollary 7.2.16, part 2, of the handbook, which is Corollary 6.8.13, part 2). This is `Singularity.T3DenseRationalAll.hasRationalHenselianSubfield_of_le_henselization` with `Singularity.T3CompletionAlgClosed.completionIsAlgClosed_holds` in place of the fact (F6). -/
theorem hasRationalHenselianSubfield_of_le_henselization_holds {p : ℕ} [Fact p.Prime] [CharP k p]
    (hS : IsT2Setting r k K Ω V W) (F' : IntermediateField k Ω)
    (hKF : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ F')
    (hFh : F' ≤ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hR : HasRationalHenselianSubfield r k F' (W.comap (algebraMap F' Ω)) W) :
    HasRationalHenselianSubfield r k K V W :=
  T3DenseRationalAll.hasRationalHenselianSubfield_of_le_henselization (p := p)
    T3CompletionAlgClosed.completionIsAlgClosed_holds hS F' hKF hFh hR

end Dense

end T3Proof

end Singularity
