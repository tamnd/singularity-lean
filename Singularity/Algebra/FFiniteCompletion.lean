/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompletionCores
import Singularity.Algebra.PowerSeriesBaseChange
import Singularity.Monomialization.PBasis.Basic

/-!
# The completion of an F-finite ring

This file proves Proposition 3.4.2(e) of Volume 10 of the handbook. Let `A` be an F-finite
Noetherian ring of characteristic `p` and let `I` be an ideal of `A`. Then the `I`-adic completion
`Â` of `A` is F-finite. The book states this for a local ring and its maximal ideal
(`Singularity.IsFFinite.adicCompletion_maximalIdeal`). This file is outside the main line, because
`Singularity/Algebra/CompletionCores.lean` is.

## Main results

* `Singularity.IsFFinite.mvPowerSeries`: if `A` is F-finite, so is `A[[x_1, ..., x_n]]`.
* `Singularity.IsFFinite.adicCompletion`: Proposition 3.4.2(e), the `I`-adic completion of an
  F-finite Noetherian ring is F-finite.

## The proof

The Frobenius of `A[[x]]` is `map F ∘ expand p`. The map `expand p` is finite, and `map F` is
finite because `F` is (`Singularity.Algebra.frobenius_mvPowerSeries_finite`). If `a_1, ..., a_r`
generate `I`, then `Â` is a quotient of `A[[x_1, ..., x_r]]`
(`Singularity.Algebra.exists_surjective_mvPowerSeries_adicCompletion`), and a quotient of an
F-finite ring is F-finite (`Singularity.IsFFinite.of_surjective`).
-/

open Singularity.Algebra

namespace Singularity

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p]

attribute [local instance] charP_mvPowerSeries

/-- If `A` is F-finite, so is the power series ring `A[[x_1, ..., x_n]]`. -/
theorem IsFFinite.mvPowerSeries (σ : Type*) [Fintype σ] (h : IsFFinite A p) :
    IsFFinite (MvPowerSeries σ A) p := by
  classical
  exact frobenius_mvPowerSeries_finite σ p h

/-- **Proposition 3.4.2(e)**. The `I`-adic completion of an F-finite Noetherian ring is F-finite.
-/
theorem IsFFinite.adicCompletion [IsNoetherianRing A] (I : Ideal A)
    [ExpChar (AdicCompletion I A) p] (h : IsFFinite A p) : IsFFinite (AdicCompletion I A) p := by
  obtain ⟨r, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  obtain ⟨φ, hφ⟩ := exists_surjective_mvPowerSeries_adicCompletion I a ha
  exact (h.mvPowerSeries (Fin r)).of_surjective φ hφ

/-- **Proposition 3.4.2(e)**, in the form of the book: the completion of an F-finite Noetherian
local ring is F-finite. -/
theorem IsFFinite.adicCompletion_maximalIdeal [IsNoetherianRing A] [IsLocalRing A]
    [ExpChar (AdicCompletion (IsLocalRing.maximalIdeal A) A) p] (h : IsFFinite A p) :
    IsFFinite (AdicCompletion (IsLocalRing.maximalIdeal A) A) p :=
  h.adicCompletion _

end Singularity
