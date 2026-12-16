/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting

/-!
# Terminal pairs

Definition 14.2.1 of Volume 10 of the handbook. A terminal pair for a function field `K` in `Ω` is a function field `l` in `Ω` of transcendence degree one less, and an element `T ∈ Ω`, such that `l(T)` and `K` have the same henselization in `Ω` and `l` has the rational rank and the residue transcendence degree of `K`. Neither `l ⊆ K` nor `T ∈ K` is required.

The henselization `F^h` of a subfield `F` of `Ω` is `Singularity.Charts.henselization F` of `Singularity/Statements/StableChart.lean`: the elements of `Ω` separable algebraic over `F` that are limits of elements of `F`, Definition 20.2.5 (a). For `Ω` algebraically closed it is the henselization `henselizationIn F` of Definition 4.5.1, by `Singularity.Charts.henselization_eq_henselizationIn` of `Singularity/Monomialization/OneVariable/Measure.lean`. The field `l(T)` is `adjoinOne l T`.

## Main definitions

* `IsTerminalPair K l T`: Definition 14.2.1, `(l, T)` is a terminal pair for `K`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Definition 14.2.1, a terminal pair `(l, T)` for the function field `K` in `Ω`: `l` is a function field in `Ω` and `T ∈ Ω`, with `trdeg_k l + 1 = trdeg_k K`, `l(T)^h = K^h`, `rr(l) = rr(K)` and `s(l) = s(K)`. -/
structure IsTerminalPair (K l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ) :
    Prop where
  isFunctionFieldIn : IsFunctionFieldIn l
  trdeg_add_one : Algebra.trdeg k l + 1 = Algebra.trdeg k K
  henselization_eq : henselization (adjoinOne l T) = henselization K
  ratRank_eq : ratRank l = ratRank K
  residueTrdeg_eq : residueTrdeg l = residueTrdeg K

end Singularity.Monomialization
