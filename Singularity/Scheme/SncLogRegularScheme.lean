/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricResolutionSnc
import Singularity.Scheme.SncLogRegular

/-!
# Proposition 6.3.4 on a scheme: free log charts and snc divisors

Proposition 6.3.4 of Volume 10 of the handbook, last sentence. Let `Y` be a locally Noetherian scheme and `π` an ideal sheaf on `Y`. Then `Y` is log regular for `π` with a free monoid at every point if and only if `Y` is regular and `V(π)` with the reduced structure is an snc divisor. Its ideal sheaf is the radical `√π`.

The local form is `Singularity.exists_logChart_free_iff`: a Noetherian local ring `R` has a log chart for `P` with a free monoid if and only if `R` is regular and `√P` is snc. The stalk of `√π` at `y` is the radical of the stalk of `π` (`Singularity.Fan.stalkIdeal_radical`), so the pointwise statements assemble to the statement on `Y`. At a point outside `V(π)` the stalk of `π` is the unit ideal, and a chart for it is a chart of rank `0`, which exists if and only if the local ring is regular.

In particular, if every local ring of `Y` is log regular for `π` with a free chart monoid, then `Y` is regular and its boundary is an snc divisor, so no toric resolution is needed in Kato's theorem (Proposition 9.1.2).

## Main results

* `Singularity.forall_exists_logChart_free_iff`: every local ring of `Y` has a log chart for `π` with a free monoid if and only if `Y` is regular and `V(π)` with the reduced structure is an snc divisor.
-/

open AlgebraicGeometry

universe u

namespace Singularity

/-- **Proposition 6.3.4 of Volume 10**, last sentence. Let `Y` be a locally Noetherian scheme and `π` an ideal sheaf on `Y`. Every local ring of `Y` has a log chart for the stalk of `π` whose monoid is free if and only if `Y` is regular and `V(π)` with the reduced structure, whose ideal sheaf is the radical `√π`, is an snc divisor. These are the conditions on `Y` and `π` in an snc pair (`Singularity.IsSncPair`) other than the invertibility of `π`. -/
theorem forall_exists_logChart_free_iff {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (π : Y.IdealSheafData) :
    (∀ y : Y, ∃ C : LogChart (Y.presheaf.stalk y) (stalkIdeal π y),
      Nonempty (C.monoid ≃+ (Fin C.rank → ℕ))) ↔ IsRegularScheme Y ∧
        IsSncDivisor (Scheme.IdealSheafData.vanishingIdeal π.support) := by
  refine (forall_congr' fun y => exists_logChart_free_iff).trans ?_
  rw [forall_and]
  simp only [IsRegularScheme, IsSncDivisor, Scheme.IdealSheafData.vanishingIdeal_support,
    Fan.stalkIdeal_radical]

end Singularity
