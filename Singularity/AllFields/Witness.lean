/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LaurentSeries

/-!
# The Laurent series field over `𝔽_p(t₁, t₂, …)`

Section 23.3 of Volume 10 of the handbook and Proposition 25.2.5 work in the field `K = L((s))` of Laurent series over the field `L = 𝔽_p(t₁, t₂, …)` of rational functions in countably many variables. Theorem 23.3.3 shows that `K` is not in class (FU), and Proposition 25.2.5 computes the hull of the series `y = ∑_{n ≥ 1} t_n^{p^n} s^n`. This file defines these fields and elements.

## Main definitions

* `InfRatFun p`: the field `L = 𝔽_p(t₁, t₂, …)`, the fraction field of the polynomial ring over `ZMod p` in variables indexed by the positive integers.
* `InfRatFun.t p i`: the variable `t_i`, for `i ≥ 1`.
* `InfLaurent p`: the field `K = L((s))`.
* `InfLaurent.s p`: the variable `s` of `K`.
* `hullExampleSeries p`: the series `y = ∑_{n ≥ 1} t_n^{p^n} s^n` of Proposition 25.2.5.

## Where the results are

Theorem 23.3.3, that `K` is not in class (FU), is proved in `Singularity/AllFields/OutsideFU.lean`, and Proposition 25.2.5 in `Singularity/AllFields/PowerSeriesHull.lean`.
-/

namespace Singularity

variable (p : ℕ) [Fact p.Prime]

/-- The field `L = 𝔽_p(t₁, t₂, …)` of rational functions in the variables `t_i`, `i ≥ 1`. -/
abbrev InfRatFun : Type := FractionRing (MvPolynomial ℕ+ (ZMod p))

/-- The variable `t_i` of `L = 𝔽_p(t₁, t₂, …)`. -/
noncomputable def InfRatFun.t (i : ℕ+) : InfRatFun p :=
  algebraMap (MvPolynomial ℕ+ (ZMod p)) _ (MvPolynomial.X i)

/-- The field `K = L((s))` of Laurent series over `L = 𝔽_p(t₁, t₂, …)`. -/
abbrev InfLaurent : Type := LaurentSeries (InfRatFun p)

/-- The field `K = L((s))` has characteristic `p`. -/
instance : CharP (InfLaurent p) p :=
  charP_of_injective_algebraMap (algebraMap (InfRatFun p) (InfLaurent p)).injective p

/-- The variable `s` of `K = L((s))`. -/
noncomputable def InfLaurent.s : InfLaurent p :=
  HahnSeries.single 1 1

/-- The series `y = ∑_{n ≥ 1} t_n^{p^n} s^n` of Proposition 25.2.5. -/
noncomputable def hullExampleSeries : InfLaurent p :=
  HahnSeries.ofPowerSeries ℤ _
    (PowerSeries.mk fun n => if h : 0 < n then InfRatFun.t p ⟨n, h⟩ ^ p ^ n else 0)

end Singularity
