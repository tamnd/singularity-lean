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
* `IsLogRefinementMap.ringEquiv_comp`: a ring isomorphism followed by a log refinement map from the transported chart is a log refinement map from the original chart.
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

/-- A ring isomorphism `e : R ≃+* R''` followed by a log refinement map `ψ : R'' → R'` for the chart `C` transported along `e` (`LogChart.mapEquiv`) and a chart `C'` is a log refinement map for `C` and `C'`. The isomorphism `e` carries the monomials of `C` to those of the transported chart, so it extends to an isomorphism `Φ` of the localizations at the monomials. The algebra of `C` is the inverse image under `Φ` of the algebra `B''` of the transported chart, isomorphic to `B''` along `Φ`, and the conditions of `IsLogRefinementMap` move along `Φ`. -/
theorem IsLogRefinementMap.ringEquiv_comp {C : LogChart R P} (e : R ≃+* R'') (hP : P.map e = P'')
    {C' : LogChart R' P'} {ψ : R'' →+* R'} (h : IsLogRefinementMap (C.mapEquiv e hP) C' ψ) :
    IsLogRefinementMap C C' (ψ.comp (e : R →+* R'')) := by
  obtain ⟨B₀, ι₀, hB₀, hloc, hcomp, hmono⟩ := h
  -- The isomorphism `Φ` of the localizations at the monomials.
  have hM : C.monoSubmonoid.map e.toMonoidHom = (C.mapEquiv e hP).monoSubmonoid := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, rfl⟩
  let Φ : Localization C.monoSubmonoid ≃+* Localization (C.mapEquiv e hP).monoSubmonoid :=
    IsLocalization.ringEquivOfRingEquiv _ _ e hM
  have hΦ : ∀ r, Φ (algebraMap R _ r) = algebraMap R'' _ (e r) :=
    IsLocalization.ringEquivOfRingEquiv_eq hM
  have hΦs : ∀ r, Φ.symm (algebraMap R'' _ r) = algebraMap R _ (e.symm r) := fun r => by
    rw [RingEquiv.symm_apply_eq, hΦ, e.apply_symm_apply]
  -- The algebra `B = Φ⁻¹(B₀)` and the isomorphism `ΦB : B ≃+* B₀`.
  let B : Subalgebra R (Localization C.monoSubmonoid) :=
    { B₀.toSubring.comap (Φ : _ →+* _) with
      algebraMap_mem' := fun r => by
        show Φ (algebraMap R _ r) ∈ B₀
        rw [hΦ]
        exact B₀.algebraMap_mem (e r) }
  have hmemB : ∀ x, x ∈ B ↔ Φ x ∈ B₀ := fun _ => Iff.rfl
  let ΦB : B ≃+* B₀ :=
    { toFun := fun x => ⟨Φ x, x.2⟩
      invFun := fun y => ⟨Φ.symm y, by rw [hmemB, Φ.apply_symm_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (Φ.symm_apply_apply (x : Localization C.monoSubmonoid))
      right_inv := fun y =>
        Subtype.ext (Φ.apply_symm_apply (y : Localization (C.mapEquiv e hP).monoSubmonoid))
      map_mul' := fun x y => Subtype.ext (map_mul Φ (x : Localization C.monoSubmonoid) y)
      map_add' := fun x y => Subtype.ext (map_add Φ (x : Localization C.monoSubmonoid) y) }
  refine ⟨B, ι₀.comp (ΦB : B →+* B₀), fun x hx => ?_, ?_, ?_, fun a' => ?_⟩
  · -- `Φ⁻¹` carries the generators of `B₀` to generators of `B`.
    have key : ∀ z ∈ Algebra.adjoin R''
        {y | y ∈ B₀ ∧ (C.mapEquiv e hP).IsLocMono (Localization (C.mapEquiv e hP).monoSubmonoid) y},
        Φ.symm z ∈ Algebra.adjoin R {y | y ∈ B ∧ C.IsLocMono (Localization C.monoSubmonoid) y} := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨hzB, q₁, q₂, hq⟩ := hz
        refine Algebra.subset_adjoin ⟨by rw [hmemB, Φ.apply_symm_apply]; exact hzB, q₁, q₂, ?_⟩
        apply Φ.injective
        rw [map_mul, Φ.apply_symm_apply, hΦ, hΦ]
        exact hq
      | algebraMap r =>
        rw [hΦs]
        exact Subalgebra.algebraMap_mem _ _
      | add z w _ _ hz hw =>
        rw [map_add]
        exact add_mem hz hw
      | mul z w _ _ hz hw =>
        rw [map_mul]
        exact mul_mem hz hw
    have := key _ (hB₀ ((hmemB x).1 hx))
    rwa [Φ.symm_apply_apply] at this
  · -- `R'` is the localization of `B` at the inverse image of its maximal ideal.
    let _ := ι₀.toAlgebra
    let _ := (ι₀.comp (ΦB : B →+* B₀)).toAlgebra
    unfold IsLocalization.AtPrime at hloc ⊢
    rw [isLocalization_iff] at hloc ⊢
    obtain ⟨h1, h2, h3⟩ := hloc
    refine ⟨fun y => h1 ⟨ΦB y, y.2⟩, fun z => ?_, fun {x y} hxy => ?_⟩
    · obtain ⟨⟨x, s⟩, hs⟩ := h2 z
      have hs' : ΦB (ΦB.symm s) ∈ ((maximalIdeal R').comap ι₀).primeCompl := by
        rw [ΦB.apply_symm_apply]
        exact s.2
      refine ⟨⟨ΦB.symm x, ⟨ΦB.symm s, hs'⟩⟩, ?_⟩
      show z * ι₀ (ΦB (ΦB.symm s)) = ι₀ (ΦB (ΦB.symm x))
      rw [ΦB.apply_symm_apply, ΦB.apply_symm_apply]
      exact hs
    · obtain ⟨c, hc⟩ := h3 hxy
      have hc' : ΦB (ΦB.symm c) ∈ ((maximalIdeal R').comap ι₀).primeCompl := by
        rw [ΦB.apply_symm_apply]
        exact c.2
      refine ⟨⟨ΦB.symm c, hc'⟩, ΦB.injective ?_⟩
      show ΦB (ΦB.symm c * x) = ΦB (ΦB.symm c * y)
      rw [map_mul, map_mul, ΦB.apply_symm_apply]
      exact hc
  · -- The composite `R → B → R'` is `ψ ∘ e`.
    rw [← hcomp, RingHom.comp_assoc, RingHom.comp_assoc]
    congr 1
    ext r
    exact hΦ r
  · -- The monomials of `C'` are units times images of monomials of `B`.
    obtain ⟨u, y, q₁, q₂, hy, hu⟩ := hmono a'
    refine ⟨u, ΦB.symm y, q₁, q₂, Φ.injective ?_, ?_⟩
    · rw [map_mul, hΦ, hΦ]
      show Φ (Φ.symm y) * _ = _
      rw [Φ.apply_symm_apply]
      exact hy
    · rw [hu]
      show _ = _ * ι₀ (ΦB (ΦB.symm y))
      rw [ΦB.apply_symm_apply]

end Singularity
