/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.RegularFan
import Singularity.Link.ToricMorphism
import Singularity.Scheme.ToricRegular

/-!
# The toric variety of a regular fan is regular

Let `Σ` be a fan and `k` a field. The toric variety `X_Σ` (`Singularity.Fan.toricVariety`) is covered by the charts `U_σ = Spec k[S_σ]`, `σ ∈ Σ`, which are open immersions. By Proposition 6.4.4(4) of Volume 10 of the handbook, in both directions (`Singularity.Toric.isRegularRing_toricRing_iff`), `U_σ` is regular exactly when `σ` is regular. So `X_Σ` is regular exactly when every cone of `Σ` is regular (`Singularity.Fan.isRegularScheme_toricVariety_iff`).

With the combinatorial part of Theorem 24.3.1 (`Singularity.toric_resolution`) this gives the first claim on the toric varieties in Theorem 24.3.1. A fan `Σ` has a regular subdivision `Σ'` that is projective over `Σ` and keeps the regular cones of `Σ`, and `X_{Σ'}` is regular (`Singularity.toric_resolution_regular`). The toric morphism `X_{Σ'} → X_Σ` is `Singularity.Fan.subdivisionMorphism`.

## Main results

* `Singularity.Toric.isRegularScheme_toricScheme_iff`: `U_σ` is regular if and only if `σ` is regular.
* `Singularity.Fan.isRegularLocalRing_stalk_ι_iff`: the local ring of `X_Σ` at a point of the chart `U_σ` is the local ring of `U_σ` there.
* `Singularity.Fan.range_ι_subset_regularLocus`: the chart of a regular cone lies in the regular locus of `X_Σ`.
* `Singularity.Fan.isRegularScheme_toricVariety_iff`: `X_Σ` is regular if and only if every cone of `Σ` is regular.
* `Singularity.toric_resolution_regular`: Theorem 24.3.1, the fan `Σ'` and the regularity of `X_{Σ'}`.

The other claims of Theorem 24.3.1, that the toric morphism is projective, an isomorphism over the regular locus of `X_Σ`, and that the complement of the torus in `X_{Σ'}` is an snc divisor, are not in this file.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- For a Noetherian ring `R`, the scheme `Spec R` is regular if and only if `R` is a regular ring: the local rings of `Spec R` are the localizations of `R` at its primes. -/
theorem isRegularScheme_spec_iff_isRegularRing (R : CommRingCat.{u}) [IsNoetherianRing R] :
    IsRegularScheme (Spec R) ↔ IsRegularRing R := by
  refine ⟨fun h => isRegularRing_iff.2 fun p hp => ?_, fun _ => isRegularScheme_spec_of_isRegularRing R⟩
  have := h (⟨p, hp⟩ : PrimeSpectrum R)
  exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso R ⟨p, hp⟩).commRingCatIsoToRingEquiv

namespace Toric

variable (k : Type u) [Field k] {r : ℕ}

/-- **Proposition 6.4.4(4)** for the scheme: for a cone `σ`, `U_σ = Spec k[S_σ]` is regular if and only if `σ` is regular. -/
theorem isRegularScheme_toricScheme_iff {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ) :
    IsRegularScheme (toricScheme k σ) ↔ IsRegular σ :=
  have := isNoetherianRing_toricRing (k := k) hσ.1
  (isRegularScheme_spec_iff_isRegularRing _).trans (isRegularRing_toricRing_iff k hσ)

end Toric

open Toric

variable {r : ℕ}

namespace Fan

variable (F : Fan r) (k : Type u) [Field k]

/-- The local ring of `X_Σ` at the image of a point `y` of the chart `U_σ` is regular if and only if the local ring of `U_σ` at `y` is, since the chart is an open immersion. -/
theorem isRegularLocalRing_stalk_ι_iff (σ : F.cones)
    (y : toricScheme k (σ : PointedCone ℝ (Fin r → ℝ))) :
    IsRegularLocalRing ((F.toricVariety k).presheaf.stalk (F.ι k σ y)) ↔
      IsRegularLocalRing ((toricScheme k (σ : PointedCone ℝ (Fin r → ℝ))).presheaf.stalk y) :=
  ⟨fun _ => IsRegularLocalRing.of_ringEquiv
      (asIso ((F.ι k σ).stalkMap y)).commRingCatIsoToRingEquiv,
    fun _ => IsRegularLocalRing.of_ringEquiv
      (asIso ((F.ι k σ).stalkMap y)).commRingCatIsoToRingEquiv.symm⟩

/-- The chart `U_σ` of a regular cone `σ ∈ Σ` lies in the regular locus of `X_Σ`. -/
theorem range_ι_subset_regularLocus (σ : F.cones) (hσ : Toric.IsRegular (σ : PointedCone ℝ (Fin r → ℝ))) :
    Set.range (F.ι k σ) ⊆ regularLocus (F.toricVariety k) := by
  rintro _ ⟨y, rfl⟩
  exact (F.isRegularLocalRing_stalk_ι_iff k σ y).2 (hσ.isRegularScheme_toricScheme k y)

/-- The toric variety `X_Σ` of a fan is regular if and only if every cone of `Σ` is regular (Proposition 6.4.4(4) on the charts `U_σ`). -/
theorem isRegularScheme_toricVariety_iff :
    IsRegularScheme (F.toricVariety k) ↔ IsRegularFan F.cones := by
  refine ⟨fun h σ hσ => ?_, fun h x => ?_⟩
  · refine (isRegularScheme_toricScheme_iff k (F.isFan.2.1 σ hσ)).1 fun y => ?_
    exact (F.isRegularLocalRing_stalk_ι_iff k ⟨σ, hσ⟩ y).1 (h _)
  · have hx : x ∈ ⨆ σ : F.cones, (F.ι k σ).opensRange := by
      rw [F.iSup_opensRange_ι k]
      trivial
    obtain ⟨σ, hσx⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.1 hσx
    exact F.range_ι_subset_regularLocus k σ (h σ σ.2) ⟨y, rfl⟩

end Fan

/-- **Theorem 24.3.1** (toric resolution), the fan and the regularity of its toric variety. Let `Σ` be a fan and `k` a field. There is a fan `Σ'` that subdivides `Σ`, consists of regular cones, is projective over `Σ` and contains every regular cone of `Σ`, and its toric variety `X_{Σ'}` over `k` is regular. The toric morphism `X_{Σ'} → X_Σ` is `Singularity.Fan.subdivisionMorphism`. -/
theorem toric_resolution_regular (F : Fan r) (k : Type u) [Field k] :
    ∃ F' : Fan r, IsRegularFan F'.cones ∧ Subdivides F'.cones F.cones ∧
      IsProjectiveOver F'.cones F.cones ∧ (∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ F'.cones) ∧
      IsRegularScheme (F'.toricVariety k) := by
  obtain ⟨F', hF', hreg, hsub, hproj, hkeep⟩ := toric_resolution F.isFan
  exact ⟨⟨F', hF'⟩, hreg, hsub, hproj, hkeep,
    (Fan.isRegularScheme_toricVariety_iff ⟨F', hF'⟩ k).2 hreg⟩

end Singularity
