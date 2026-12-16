/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.TerminalPair
import Singularity.Monomialization.Thick.Basic

/-!
# Statement T

Statement 17.2.9 of Volume 10 of the handbook, terminal pairs under bounded derivations: for `n ≥ 1`, every function field `L` in `Ω` with `trdeg L ≤ n`, `cork(L) > 0` and bounded derivations has a terminal pair. The book writes `T_n` for the statement with a given `n` over a given perfect field `k`, and Statement T for all `n` and all perfect `k`. It is an open statement: the book does not prove it, and the only known route goes through Statement F of Part V (Remark 17.2.10).

## Main definitions

* `StatementTIn k κ n`: Statement `T_n` in the big field `Ω = κ((t^ℝ))`.
* `StatementT k n`: Statement `T_n` over `k`, in every big field `Ω = κ((t^ℝ))` of Proposition 14.1.1.

## Choices

The book fixes one big field `Ω`, the Hahn field over some algebraically closed `κ ⊇ k` of infinite transcendence degree over `k`. `StatementT k n` asks for the statement in all of them, so it does not depend on the choice of `κ`. The ground field `k` is any field: the book takes `k` perfect, and a theorem that uses `StatementT k n` assumes this separately, as Theorem 22.1.3 does. For `n = 0` the statement is vacuous, since a function field of transcendence degree `0` has corank `0`.

## What is not proved

Statement T is open for `n ≥ 4`. This file states it and proves nothing. Corollary 17.2.14 proves `T_2` and, in characteristic `p > 0`, `T_3` from cited resolution theorems and Proposition 17.2.13 (`Singularity.Monomialization.statementT_two` and `statementT_three` in `Singularity/MainTheorem/TerminalPairLowDim.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k]

/-- Statement 17.2.9, `T_n` in the big field `Ω = κ((t^ℝ))`: every function field `L` in `Ω` with `trdeg_k L ≤ n`, `cork(L) > 0` and bounded derivations has a terminal pair `(l, T)`. -/
def StatementTIn (κ : Type u) [Field κ] [Algebra k κ] (n : ℕ) : Prop :=
  ∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L → Algebra.trdeg k L ≤ n →
    0 < corank L → HasBoundedDerivations L →
      ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T

/-- Statement 17.2.9, `T_n` over the field `k`: Statement `T_n` holds in the big field `Ω = κ((t^ℝ))` for every algebraically closed `κ ⊇ k` of infinite transcendence degree over `k`, the fields of Proposition 14.1.1. -/
def StatementT (n : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ → StatementTIn k κ n

end Singularity.Monomialization
