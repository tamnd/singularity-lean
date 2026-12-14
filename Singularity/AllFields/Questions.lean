/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.OwnHull
import Singularity.AllFields.ResolutionOver
import Singularity.AllFields.Witness

/-!
# The open questions of Chapter 23

Chapter 23 of Volume 10 of the handbook proves resolution over every field of class (FU) from resolution over F-finite fields, and reduces the other fields to own-hull fields of infinite `p`-degree (Theorem 23.3.7). This file states the question that remains, Question 23.3.8, and the question about the hull of one power series that Proposition 25.2.5 answers.

## Main definitions

* `QuestionOwnHull p n`: Question 23.3.8 with a positive answer. For every own-hull field `K` of characteristic `p` with `[K : K^p] = ∞`, `Res_n(K)` holds.
* `QuestionHullExample p`: the question of Section 25.2 about the hull of `y = ∑_{n ≥ 1} t_n^{p^n} s^n` in `K = 𝔽_p(t₁, t₂, …)((s))`, with a positive answer: the hull `C_K({s, y})` is F-finite.

## What is not here

Both are definitions of propositions. The book asks Question 23.3.8 for `n ≥ 2`; for `n ≤ 1` the answer is yes (Remark 23.3.6), which is not proved here. Proposition 25.2.5 answers the question about the hull in the negative; `Singularity/AllFields/PowerSeriesHull.lean` proves it (`not_questionHullExample`).
-/

universe u

namespace Singularity

/-- **Question 23.3.8 with a positive answer.** For every own-hull field `K` of characteristic `p` with `[K : K^p] = ∞`, that is, not F-finite, `Res_n(K)` holds. The book asks it for `n ≥ 2`. -/
def QuestionOwnHull (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p], IsOwnHull p K → ¬ IsFFiniteField K p → ResolutionOver n K

/-- **The hull of a power series, with a positive answer.** In `K = 𝔽_p(t₁, t₂, …)((s))`, the separable hull `C_K({s, y})` of `s` and `y = ∑_{n ≥ 1} t_n^{p^n} s^n` is F-finite. Proposition 25.2.5 shows that it is not. -/
def QuestionHullExample (p : ℕ) [Fact p.Prime] : Prop :=
  IsFFiniteField (sepHull p ({InfLaurent.s p, hullExampleSeries p} : Set (InfLaurent p))) p

end Singularity
