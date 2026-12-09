/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Control.RefinementMap

/-!
# Log refinement maps and ring isomorphisms

Step 4 of the proof of Proposition 9.1.2(c) of Volume 10 of the handbook identifies the local ring of the normalized blowup at a point with a localization of the chart algebra `B_j` at a prime. The log chart and the log refinement map are built on the localization, and this file moves them to the local ring along the identification: if `ψ : R → R'` is a log refinement map for the charts `C` and `C'` and `e : R' ≃+* R''` is a ring isomorphism, then `e ∘ ψ` is a log refinement map for `C` and the chart `C'` transported along `e` (`LogChart.mapEquiv`).

## Main results

* `IsLogRefinementMap.of_ringEquiv`: a log refinement map followed by a ring isomorphism is a log refinement map for the transported chart.
-/

open IsLocalRing

universe u

namespace Singularity

variable {R R' R'' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
  [CommRing R''] [IsLocalRing R''] {P : Ideal R} {P' : Ideal R'} {P'' : Ideal R''}

/-- A log refinement map `ψ : R → R'` for the charts `C` and `C'`, followed by a ring isomorphism `e : R' ≃+* R''`, is a log refinement map for `C` and the chart `C'` transported along `e`. The algebra `B` is the same, the map `B → R''` is `e ∘ ι`, `R''` is the localization of `B` at the prime `ι⁻¹(e⁻¹(m_{R''})) = ι⁻¹(m_{R'})`, and the monomials of the transported chart are the images under `e` of the monomials of `C'`. -/
theorem IsLogRefinementMap.of_ringEquiv {C : LogChart R P} {C' : LogChart R' P'} {ψ : R →+* R'}
    (h : IsLogRefinementMap C C' ψ) (e : R' ≃+* R'') (hP : P'.map e = P'') {ψ'' : R →+* R''}
    (hψ : (e : R' →+* R'').comp ψ = ψ'') :
    IsLogRefinementMap C (C'.mapEquiv e hP) ψ'' := by
  obtain ⟨B, ι, hB, hloc, hcomp, hmono⟩ := h
  refine ⟨B, (e : R' →+* R'').comp ι, hB, ?_, ?_, fun a' => ?_⟩
  · let _ := ι.toAlgebra
    let _ := ((e : R' →+* R'').comp ι).toAlgebra
    have hmax : (maximalIdeal R'').comap ((e : R' →+* R'').comp ι) = (maximalIdeal R').comap ι := by
      rw [← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap (e : R' →+* R'')]
    have hM : (Ideal.comap ((e : R' →+* R'').comp ι) (maximalIdeal R'')).primeCompl =
        (Ideal.comap ι (maximalIdeal R')).primeCompl :=
      Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hmax]
    unfold IsLocalization.AtPrime at hloc ⊢
    rw [hM]
    exact IsLocalization.isLocalization_of_algEquiv _
      { e with commutes' := fun _ => rfl }
  · rw [← hψ, ← hcomp, RingHom.comp_assoc]
  · obtain ⟨u, y, q₁, q₂, hy, hu⟩ := hmono a'
    refine ⟨Units.map e.toMonoidHom u, y, q₁, q₂, hy, ?_⟩
    show e (C'.mono a') = _
    rw [hu, map_mul]
    rfl

end Singularity
