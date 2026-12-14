/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Examples.Approximants
import Singularity.Monomialization.Examples.ArcValuation
import Singularity.Monomialization.Examples.KuhlmannBase
import Singularity.Monomialization.Examples.KuhlmannDefect
import Singularity.Monomialization.Examples.KuhlmannField
import Singularity.Monomialization.Examples.KuhlmannInvariants
import Singularity.Monomialization.Examples.LaurentSeries

/-!
# Examples of local monomialization

Worked examples from Chapters 14 to 17 of Volume 10 of the handbook: the point `y = x^{1/2} φ`, at distance `|y|` from `k(x)` and `0` from its algebraic closure, Example 14.1.8, and a point `y = t^{√2}` with no approximant algebraic over `k(x)`, so the hypothesis `rr(F') = rr(F)` of Lemma 14.1.3 is needed, Example 14.1.9 (`Examples/Approximants.lean`); the arc valuation `y ↦ f` on `k(x, y)`, with its invariants, the terminal pair `(k(x), y)`, its state and distance, and a monomial chart for `y^2 - x^2`, Examples 14.4.7 and 17.2.5 (`Examples/ArcValuation.lean`); Kuhlmann's base field `E_0 = k(u, w)` inside `k((u^{ℤ[1/p]}))`, with the series `a_i` and their Artin-Schreier relations, Example 16.1.2 (`Examples/KuhlmannBase.lean`), and the field `H` as a henselian subfield of `Ω` that contains the henselization of `E_0`, fact 3 of Example 16.1.2 (`Examples/KuhlmannField.lean`), and the invariants of `E_0`, its value group `ℤ[1/p]`, its residue field `k` and the transcendence of `w` over `k(u)`, fact 2 of Example 16.1.2 (`Examples/KuhlmannInvariants.lean`), and the defect extension `E_0^h(η) / E_0^h`, purely inseparable, immediate and of degree `p`, with `η` at distance `1` from `E_0^h`, fact 4 of Example 16.1.2 (`Examples/KuhlmannDefect.lean`); the field `𝔽_p((t))`, which is F-finite and not finitely generated over any perfect subfield, so that Question 25.2.4 is not vacuous, Remark 17.6.5 and Exercise 17.8.15 (`Examples/LaurentSeries.lean`).
-/
