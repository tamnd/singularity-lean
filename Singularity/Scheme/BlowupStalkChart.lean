/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupCompositeCharts

/-!
# The stalks of a blowup are local rings of its charts

Let `X` be a locally Noetherian scheme, let `p : Y ⟶ X` be the blowup of `X` along the ideal sheaf `J`, and let `U = Spec A` be an affine open set of `X`. Over `U` the blowup is covered by the charts `Spec A[J(U)/g]` with `g ∈ J(U)`. This file shows that the stalk of `Y` at a point `y` over `U` is the localization of one chart `A[J(U)/g]` at a prime `P`, compatibly with the maps from `A`, and that `P` lies over the prime of `A` at `p(y)`.

This is the first step of the transfer of the chart algebra of `Singularity/Scheme/BlowupStratumParameters.lean` to the blowup of a stratum in the proof of Proposition 7.6.5 of Volume 10 (node SG0V100712).

## Main results

* `Singularity.BlowupChartData.germ_appLE`: the germ at `y` of the pull back of a section `a` on `U` is the image of the germ of `a` at `p(y)` under the map of stalks.
* `Singularity.BlowupChartData.exists_isLocalization_stalk`: the stalk of `Y` at a point of the chart `V_i` is a localization of `A[J(U)/g_i]` at a prime over the prime of `A` at `p(y)`.
* `Singularity.IsBlowup.exists_isLocalization_stalk`: the same statement for each point of `p⁻¹ U`, with some `g ∈ J(U)`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X Y : Scheme.{u}} {p : Y ⟶ X} {J : X.IdealSheafData} {U : X.affineOpens}

namespace BlowupChartData

variable (C : BlowupChartData p J U)

/-- The germ at `y` of the pull back of a section `a` on `U` to the chart `V_i` is the image of the germ of `a` at `p(y)` under the map of stalks. -/
theorem germ_appLE (i : C.ι) {y : Y} (hy : y ∈ (C.V i).1) (hpy : p y ∈ U.1) (a : Γ(X, U)) :
    Y.presheaf.germ (C.V i).1 y hy ((p.appLE U (C.V i) (C.le_preimage i)).hom a) =
      p.stalkMap y (X.presheaf.germ U.1 (p y) hpy a) := by
  have h : p.appLE U (C.V i) (C.le_preimage i) ≫ Y.presheaf.germ (C.V i).1 y hy =
      X.presheaf.germ U.1 (p y) hpy ≫ p.stalkMap y := by
    rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res, Scheme.Hom.germ_stalkMap]
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using
    congrArg (fun φ => CommRingCat.Hom.hom φ a) h

/-- The stalk of `Y` at a point `y` of the chart `V_i` is the localization of `Γ(X, U)[J/g_i]` at a prime `P`. The map from the chart is compatible with the maps from `Γ(X, U)`, and `P` lies over the prime of `Γ(X, U)` at `p(y)`. -/
theorem exists_isLocalization_stalk (i : C.ι) {y : Y} (hy : y ∈ (C.V i).1) :
    ∃ (P : Ideal (idealChart (J.ideal U) (C.g i))) (_ : P.IsPrime)
      (f : idealChart (J.ideal U) (C.g i) →+* Y.presheaf.stalk y),
      (letI := f.toAlgebra; IsLocalization.AtPrime (Y.presheaf.stalk y) P) ∧
      P.comap (algebraMap Γ(X, U) (idealChart (J.ideal U) (C.g i))) =
        (U.2.primeIdealOf ⟨p y, C.le_preimage i hy⟩).asIdeal ∧
      ∀ a : Γ(X, U), f (algebraMap Γ(X, U) (idealChart (J.ideal U) (C.g i)) a) =
        p.stalkMap y (X.presheaf.germ U.1 (p y) (C.le_preimage i hy) a) := by
  have hV : IsAffineOpen (C.V i).1 := (C.V i).2
  let := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := hV.isLocalization_stalk ⟨y, hy⟩
  set q := (hV.primeIdealOf ⟨y, hy⟩).asIdeal
  set ψ := C.chartEquiv i
  have hψ : ∀ a, (ψ.symm : idealChart (J.ideal U) (C.g i) →+* Γ(Y, (C.V i).1))
      (algebraMap Γ(X, U) _ a) = (p.appLE U (C.V i) (C.le_preimage i)).hom a := fun a => by
    rw [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq]
    exact (C.chartEquiv_appLE i a).symm
  refine ⟨q.comap (ψ.symm : idealChart (J.ideal U) (C.g i) →+* Γ(Y, (C.V i).1)),
    Ideal.comap_isPrime _ _,
    (Y.presheaf.germ (C.V i).1 y hy).hom.comp (ψ.symm : idealChart (J.ideal U) (C.g i) →+* _),
    ?_, ?_, fun a => ?_⟩
  · let := ((Y.presheaf.germ (C.V i).1 y hy).hom.comp
      (ψ.symm : idealChart (J.ideal U) (C.g i) →+* _)).toAlgebra
    have key : (q.comap (ψ.symm : idealChart (J.ideal U) (C.g i) →+* _)).primeCompl =
        q.primeCompl.map ψ := by
      ext x
      refine ⟨fun hx => ⟨ψ.symm x, hx, ψ.apply_symm_apply x⟩, ?_⟩
      rintro ⟨z, hz, rfl⟩
      change ψ.symm (ψ z) ∉ q
      rwa [ψ.symm_apply_apply]
    change IsLocalization (q.comap _).primeCompl _
    rw [key]
    exact IsLocalization.isLocalization_of_base_ringEquiv q.primeCompl (Y.presheaf.stalk y) ψ
  · rw [Ideal.comap_comap, show (ψ.symm : idealChart (J.ideal U) (C.g i) →+* _).comp
        (algebraMap Γ(X, U) _) = (p.appLE U (C.V i) (C.le_preimage i)).hom from RingHom.ext hψ]
    exact congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U.1 U.2 (C.V i).1 hV (C.le_preimage i) hy)
  · rw [RingHom.comp_apply, hψ]
    exact C.germ_appLE i hy _ a

end BlowupChartData

/-- **The stalks of a blowup are local rings of its charts.** Let `X` be locally Noetherian, let `p : Y ⟶ X` be the blowup of `X` along `J`, let `U` be an affine open set of `X` and let `y` be a point of `Y` over `U`. Then for some `g ∈ J(U)` the stalk of `Y` at `y` is the localization of the chart `Γ(X, U)[J/g]` at a prime `P` over the prime of `Γ(X, U)` at `p(y)`, and the map from the chart is compatible with the maps from `Γ(X, U)`. -/
theorem IsBlowup.exists_isLocalization_stalk [IsLocallyNoetherian X] (hp : IsBlowup p J)
    (U : X.affineOpens) {y : Y} (hy : p y ∈ U.1) :
    ∃ (g : Γ(X, U)) (_ : g ∈ J.ideal U) (P : Ideal (idealChart (J.ideal U) g)) (_ : P.IsPrime)
      (f : idealChart (J.ideal U) g →+* Y.presheaf.stalk y),
      (letI := f.toAlgebra; IsLocalization.AtPrime (Y.presheaf.stalk y) P) ∧
      P.comap (algebraMap Γ(X, U) (idealChart (J.ideal U) g)) =
        (U.2.primeIdealOf ⟨p y, hy⟩).asIdeal ∧
      ∀ a : Γ(X, U), f (algebraMap Γ(X, U) (idealChart (J.ideal U) g) a) =
        p.stalkMap y (X.presheaf.germ U.1 (p y) hy a) := by
  have C := (hp.nonempty_blowupChartData U).some
  obtain ⟨i, hi⟩ := C.cover y hy
  exact ⟨C.g i, C.g_mem i, C.exists_isLocalization_stalk i hi⟩

end Singularity
