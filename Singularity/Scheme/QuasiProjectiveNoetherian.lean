/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ProjectiveBirationalAffine

/-!
# A scheme quasi-projective over a Noetherian ring is locally Noetherian

Proposition 6.1.9 and Proposition 6.2.11(3) of Volume 10 of the handbook take a base `X` that is quasi-projective over a Noetherian ring `R`: `X` has an immersion into `ℙⁿ_R` (`Singularity.IsQuasiProjectiveOverNoetherianRing`). This file proves that such an `X` is locally Noetherian. The projection `ℙⁿ_R ⟶ Spec R` is `Proj` over `R` (`Singularity.isProjOver_projectiveSpace`), hence proper and so locally of finite type, and an immersion is locally of finite type. So `X` is locally of finite type over the Noetherian scheme `Spec R`.

## Main results

* `Singularity.IsQuasiProjectiveOverNoetherianRing.isLocallyNoetherian`: a scheme quasi-projective over a Noetherian ring is locally Noetherian.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace Singularity

/-- The projective space `ℙⁿ_R` over a Noetherian ring `R` is locally Noetherian: the projection `ℙⁿ_R ⟶ Spec R` is `Proj` over `R`, hence proper and locally of finite type. -/
theorem isLocallyNoetherian_projectiveSpace (n : ℕ) (R : Type u) [CommRing R]
    [IsNoetherianRing R] : IsLocallyNoetherian (projectiveSpace.{u} n (Spec (.of R))) :=
  @LocallyOfFiniteType.isLocallyNoetherian _ _
    (pullback.fst (terminal.from (Spec (.of R))) (terminal.from (projectiveSpaceZ.{u} n)))
    (isProjOver_projectiveSpace n R).isProper.toLocallyOfFiniteType inferInstance

/-- A scheme `X` that is quasi-projective over a Noetherian ring `R`, with an immersion into `ℙⁿ_R`, is locally Noetherian: an immersion is locally of finite type, and `ℙⁿ_R` is locally Noetherian (`Singularity.isLocallyNoetherian_projectiveSpace`). -/
theorem IsQuasiProjectiveOverNoetherianRing.isLocallyNoetherian {X : Scheme.{u}}
    (hX : IsQuasiProjectiveOverNoetherianRing X) : IsLocallyNoetherian X := by
  obtain ⟨R, hR, n, i, hi⟩ := hX
  have : IsLocallyNoetherian (projectiveSpace.{u} n (Spec R)) :=
    isLocallyNoetherian_projectiveSpace n R
  exact LocallyOfFiniteType.isLocallyNoetherian i

end Singularity
