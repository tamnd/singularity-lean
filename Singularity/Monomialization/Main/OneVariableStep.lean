/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Statements

/-!
# Local monomialization in transcendence degree n

Section 17.4 of Volume 10 of the handbook: Corollary 17.4.2, local monomialization in transcendence degree `n` under Statements O, X and `T_n`, in one big field `Ω = κ((t^ℝ))`.

The proof is the book's: it checks the hypotheses of Corollary 14.4.2. The one variable property `OV_d` for `1 ≤ d ≤ n - 1` is Theorem 17.4.1 under Statements O and X. A function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair: by Theorem 17.2.3 if it does not have bounded derivations, and by Statement `T_n` if it does.

## Main definitions

* `LMOfOneVariableTerminal k κ n`: Corollary 14.4.2 in `Ω`.
* `OneVariablePropertyOfStatements k κ p d`: Theorem 17.4.1 in `Ω`.
* `TerminalPairOfUnbounded k κ`: Theorem 17.2.3 in `Ω`.

## Main results

* `lm_of_statements`: Corollary 17.4.2 in `Ω`, from the three results above.

## What is not proved

The three results above are named inputs. The book proves each of them. Corollary 14.4.2 belongs to Chapter 14, and Theorems 17.4.1 and 17.2.3 to Sections 17.1 to 17.4.
-/

universe u

namespace Singularity.Monomialization

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]

/-- Corollary 14.4.2, the induction with Chapter 13, in the big field `Ω = κ((t^ℝ))`: fix `n ≥ 1`. If `OV_d` holds for `1 ≤ d ≤ n - 1` and every function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair, then `LM_m(Ω)` holds for `1 ≤ m ≤ n`. The book proves this from Theorem 14.4.1 and Theorem 13.4.5, and the main line does not prove it yet. -/
def LMOfOneVariableTerminal (n : ℕ) : Prop :=
  (∀ d, 1 ≤ d → d ≤ n - 1 → OneVariableProperty k κ d) →
    (∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L →
      Algebra.trdeg k L ≤ n → 0 < corank L →
        ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T) →
      ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m

/-- Theorem 17.4.1, the one variable property, in the big field `Ω = κ((t^ℝ))`: fix `d ≥ 1`. If Statements O and X hold in `Ω` in transcendence degree `d`, then `OV_d` holds. The book proves this from Theorem 17.3.2 and Lemma 13.2.5, and the main line does not prove it yet. -/
def OneVariablePropertyOfStatements (p d : ℕ) : Prop :=
  StatementOIn k κ p d → StatementXIn k κ p d → OneVariableProperty k κ d

/-- Theorem 17.2.3, unbounded derivations give a terminal pair, in the big field `Ω = κ((t^ℝ))`: a function field in `Ω` that does not have bounded derivations has a terminal pair. The book proves this from Theorem 17.1.6 and Proposition 17.2.2, and the main line does not prove it yet. -/
def TerminalPairOfUnbounded : Prop :=
  ∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L → ¬ HasBoundedDerivations L →
    ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T

variable {k κ}

/-- Corollary 17.4.2, local monomialization in transcendence degree `n`, in the big field `Ω = κ((t^ℝ))`: fix `n ≥ 1`. If Statements O and X hold in `Ω` in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` holds in `Ω`, then `LM_m(Ω)` holds for `1 ≤ m ≤ n`. Corollary 14.4.2, Theorem 17.4.1 and Theorem 17.2.3 are the hypotheses `h14`, `hOV` and `hTP`. -/
theorem lm_of_statements {p n : ℕ} (h14 : LMOfOneVariableTerminal k κ n)
    (hOV : ∀ d, 1 ≤ d → d ≤ n - 1 → OneVariablePropertyOfStatements k κ p d)
    (hTP : TerminalPairOfUnbounded k κ)
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementOIn k κ p d ∧ StatementXIn k κ p d)
    (hT : StatementTIn k κ n) : ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m :=
  h14 (fun d hd hd' => hOV d hd hd' (hOX d hd hd').1 (hOX d hd hd').2) fun L hL hn hc => by
    by_cases hb : HasBoundedDerivations L
    · exact hT L hL hn hc hb
    · exact hTP L hL hb

end Singularity.Monomialization
