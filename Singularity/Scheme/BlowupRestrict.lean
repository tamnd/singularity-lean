/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupProduct

/-!
# The blowup restricted to an open set

Let `b : B ⟶ X` be the blowup of `X` along an ideal sheaf `D` and `U` an open set of `X`. This file
proves that the restriction `b⁻¹(U) ⟶ U` is the blowup of the scheme `U` along the restriction
`D|_U = D 𝒪_U`, the inverse image of `D` along the inclusion of `U`. This is Volume 4, Theorem
1.1.2, part 3 of the handbook, stated with an ideal sheaf on `U` itself rather than as a blowup over
an open set of `X` (`IsBlowup.restrict`, which it uses). It lets a question about a blowup of `X` be
asked over an open cover of `X`, as in Proposition 6.2.5(3) of Volume 10 over a normal scheme,
which is integral only locally.

## Main results

* `Singularity.IsBlowup.isBlowup_morphismRestrict`: the restriction of the blowup of `X` along `D`
  to the preimage of `U` is the blowup of `U` along `D|_U`.
* `Singularity.IsBlowup.isIntegral_preimage`: over an integral open set on which the support of
  `D` is nowhere dense, the preimage is an integral scheme.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

variable {X B : Scheme.{u}} {b : B ⟶ X} {D : X.IdealSheafData}

/-- **The blowup restricted to an open set** (Volume 4, Theorem 1.1.2, part 3 of the handbook).
Let `b : B ⟶ X` be the blowup along `D` and `U` an open set of `X`. Then `b ∣_ U : b⁻¹(U) ⟶ U` is
the blowup of `U` along the inverse image `D|_U` of `D`. The universal property comes from that of
the blowup over `U` (`IsBlowup.restrict`): a morphism `g : T ⟶ U` with an invertible inverse image
of `D|_U` gives `g ≫ U.ι` with an invertible inverse image of `D` and image in `U`. -/
theorem IsBlowup.isBlowup_morphismRestrict (hb : IsBlowup b D) (U : X.Opens) :
    IsBlowup (b ∣_ U) (D.comap U.ι) where
  locallyNoetherian := (hb.restrict U).locallyNoetherian
  invertible := by
    rw [isInvertibleInverseImage_comap_iff, morphismRestrict_ι]
    exact (hb.restrict U).invertible
  universal T _ g hg := by
    have hg' : IsInvertibleInverseImage (g ≫ U.ι) D := isInvertibleInverseImage_comap_iff.1 hg
    have hr : Set.range (g ≫ U.ι) ⊆ (U : Set X) := by
      rintro _ ⟨t, rfl⟩
      exact (g t).2
    obtain ⟨h, hh, hu⟩ := (hb.restrict U).universal T (g ≫ U.ι) hr hg'
    beta_reduce at hh hu
    refine ⟨h, ?_, fun k hk => hu k ?_⟩
    · beta_reduce
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, hh]
    · beta_reduce at hk
      rw [← morphismRestrict_ι, ← hk, Category.assoc]
  isProper := by
    have := hb.isProper
    infer_instance

/-- Let `b : B ⟶ X` be the blowup of a locally Noetherian scheme along `D` and `V` an open set of
`X` that is an integral scheme, on which the support of `D` is nowhere dense. Then the preimage
`b⁻¹(V)` is an integral scheme: it is the blowup of `V` along `D|_V`
(`IsBlowup.isBlowup_morphismRestrict`), and a blowup of an integral scheme along an ideal sheaf
with nowhere dense support is integral (`IsBlowup.isIntegral`). This is the local form used for
Proposition 6.2.5(3) of Volume 10 over a normal scheme. -/
theorem IsBlowup.isIntegral_preimage [IsLocallyNoetherian X] (hb : IsBlowup b D) (V : X.Opens)
    [IsIntegral V.toScheme] (hD : IsNowhereDense (V.ι ⁻¹' (D.support : Set X))) :
    IsIntegral (b ⁻¹ᵁ V).toScheme := by
  refine (hb.isBlowup_morphismRestrict V).isIntegral ?_
  rwa [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]

end Singularity
