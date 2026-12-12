/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableStepConstruction
import Singularity.Frames.WallTranslationLocal

/-!
# The translations keep the integral closure of the Taylor ideal

This file discharges the named input `LinkFrame.TranslationsKeepTaylorClosure` of the stable step
(part (A) of item PC.4s.3c of issue #1432, comment 7649392215) for a link frame over an F-finite
field of characteristic `p`, with its statement unchanged.

Let `g` generate the boundary `π` at `ρ z`, with image `G` in `𝒪_{Z,z}`. If `G` is not a unit,
this is `LinkFrame.CubeFrame.coeffsIn_integralClosurePow_translation_of_not_isUnit`. If `G` is a
unit, then `g` is a unit, so `ρ z` lies outside the support of `π`, hence outside the support of
the stable ideal `J`. Then `J 𝒪_{Z,z}` is the unit ideal, and so are its Taylor coefficient ideal
and the integral closure of that, and the integrality of the rescaled flow
(`LinkFrame.IsIntegralFlow.coeffsIn_top_lift`) is the claim.

## Main results

* `Singularity.LinkFrame.translationsKeepTaylorClosure`: `TranslationsKeepTaylorClosure p A` for
  every link frame `A` over an F-finite field of characteristic `p`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {p : ℕ}

/-- **The translations keep the integral closure of the Taylor ideal** (item PC.4s.3c (A)): the
named input `TranslationsKeepTaylorClosure` of the stable step holds for every link frame over an
F-finite field of characteristic `p`. Where the image `G` of the generator of the boundary is not
a unit this is `CubeFrame.coeffsIn_integralClosurePow_translation_of_not_isUnit`; where it is a
unit the stalk of the stable ideal `J` is the unit ideal, and the claim is the integrality of the
rescaled flow. -/
theorem translationsKeepTaylorClosure [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (A : LinkFrame.{u} k) : A.TranslationsKeepTaylorClosure p := by
  intro S C s J hs hJ Z _ ρ hρ ι hι v N hN θ hθ hθ0 z L n b hb τ hτ g hg F hF
  by_cases hGu : IsUnit ((ρ.stalkMap z).hom g)
  · have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
    have hnorm := LocallyUniversallyFiniteNormalization.of_field C.frame.toBase
    have hπ : ρ z ∉ C.frame.boundary.support := fun h => stalkIdeal_ne_top_iff.2 h (by
      rw [hg, Ideal.span_singleton_eq_top]
      exact (isUnit_map_iff (ρ.stalkMap z).hom g).1 hGu)
    have hJz : stalkIdeal J (ρ z) = ⊤ := by
      by_contra h
      exact hπ (hJ.2.1 (stalkIdeal_ne_top_iff.1 h))
    have hJ' : pullbackIdealAt ρ J z = ⊤ := by
      show Ideal.map _ (stalkIdeal J (ρ z)) = ⊤
      rw [hJz, Ideal.map_top]
    have htop : Algebra.integralClosurePow (taylorCoeffIdeal τ (pullbackIdealAt ρ J z)) 1 = ⊤ := by
      rw [hJ', taylorCoeffIdeal_top hτ.constantCoeff_eq]
      exact top_le_iff.1 (Algebra.le_integralClosurePow_one _)
    rw [htop]
    exact hN.coeffsIn_top_lift hnorm hs hρ z hg ι (hι z) θ hθ hθ0 F
  · exact C.coeffsIn_integralClosurePow_translation_of_not_isUnit hk hs hJ hρ ι hι v hN θ hθ hθ0 z
      L hb hτ g hg hGu hF

end LinkFrame

end Singularity
