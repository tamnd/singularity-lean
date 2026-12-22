/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.MvPowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Ideal
import Singularity.Algebra.GenericTranslateOrbit
import Singularity.Algebra.GenericTranslateRegular

/-!
# Principality descends from the generic translate

For Statement P (node SG0V10110G), item P7, on issue #1432. Let `R` be an F-finite Noetherian local ring of characteristic `p`, `Θ : R → R⟦X⟧` a flow on `R` and `I` an ideal of `R` invariant under `Θ`. If `I` is principal at the generic translate `𝔭_Θ`, then `I` is principal. This is part (b) of the orbit lemma, Lemma 4.11 of Volume 10 of the handbook, and the first step of the control of a family at a generic translate (Theorem 7.8(3)(i) there).

## Main results

* `Singularity.Algebra.isPrincipal_of_isPrincipal_map_of_faithfullyFlat hI h : I.IsPrincipal` for a finitely generated ideal `I` of `A` that is principal in a faithfully flat local `A`-algebra `B`.
* `Singularity.Algebra.mem_map_C_of_coeff_mem hI hf : f ∈ I.map C` for a power series `f` with coefficients in a finitely generated ideal `I`.
* `Singularity.Algebra.IsFlowInvariant.flowExt_map_eq hΘ hI : (I.map C).map (flowExt Θ) = I.map C` for `R` Noetherian.
* `Singularity.Algebra.IsFlowInvariant.isPrincipal_of_isPrincipal_map hF hΘ hI h : I.IsPrincipal`.

## The proof

Let `Z = R⟦X⟧`, `Φ` the extension of `Θ` to `Z`, `Q` the kernel of `Z → κ⟦X⟧` and `Q' = Φ⁻¹ Q`, so that `Q' ∩ R = 𝔭_Θ`. Every coefficient of `Θ f`, `f ∈ I`, lies in `I`, and `I` is finitely generated, so `Φ (I Z) ≤ I Z`. The preimages of `I Z` under the powers of `Φ` form an increasing chain, which stops since `Z` is Noetherian, and `Φ` is bijective, so `Φ (I Z) = I Z`. The map `R_{𝔭_Θ} → Z_{Q'}` makes `I Z_{Q'}` principal, and the isomorphism `Z_{Q'} ≅ Z_Q` given by `Φ` carries `I Z_{Q'}` to `Φ (I Z) Z_Q = I Z_Q`. The map `R → Z_Q` is flat, through the regular map `R[X] → R⟦X⟧`, and local, so faithfully flat, and `I` is principal by descent.

The descent: let `a₁, …, aᵣ` generate `I` and `I B = (b)`, with `aᵢ = b dᵢ` in `B`. If some `dᵢ` is a unit, `I B = aᵢ B`. Otherwise `b ∈ b 𝔪_B`, so `b = 0`. In both cases `I B = a B` for some `a ∈ R`, and `I = I B ∩ R = a B ∩ R = (a)` by faithful flatness.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries IsLocalRing

namespace Singularity.Algebra

section FaithfullyFlat

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
  [Module.FaithfullyFlat A B]

/-- **Principality descends along a faithfully flat local algebra.** A finitely generated ideal `I` of `A` is principal when `I B` is principal, for a faithfully flat local `A`-algebra `B`. -/
theorem isPrincipal_of_isPrincipal_map_of_faithfullyFlat {I : Ideal A} (hI : I.FG)
    (h : (I.map (algebraMap A B)).IsPrincipal) : I.IsPrincipal := by
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨⟨b, hb⟩⟩ := h
  rw [Ideal.submodule_span_eq] at hb
  suffices ∃ a, (Ideal.span (s : Set A)).map (algebraMap A B) =
      (Ideal.span {a}).map (algebraMap A B) by
    obtain ⟨a, ha⟩ := this
    refine ⟨⟨a, ?_⟩⟩
    rw [Ideal.submodule_span_eq,
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span (s : Set A)), ha,
      Ideal.comap_map_eq_self_of_faithfullyFlat]
  have hd : ∀ a ∈ s, ∃ d, algebraMap A B a = b * d := fun a ha => by
    have hm : algebraMap A B a ∈ Ideal.span {b} := by
      rw [← hb]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ha)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hm
    exact ⟨d, by rw [← hd, mul_comm]⟩
  choose! d hd using hd
  by_cases hm : ∀ a ∈ s, d a ∈ maximalIdeal B
  · have hle : (Ideal.span (s : Set A)).map (algebraMap A B) ≤
        Ideal.span {b} * maximalIdeal B := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      rw [hd a ha]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) (hm a ha)
    have hbm : b ∈ (Ideal.span (s : Set A)).map (algebraMap A B) := by
      rw [hb]
      exact Ideal.mem_span_singleton_self b
    obtain ⟨y, hy, hby⟩ := Ideal.mem_span_singleton_mul.1 (hle hbm)
    have hb0 : b = 0 := (isUnit_one_sub_self_of_mem_nonunits y
      ((mem_maximalIdeal y).1 hy)).mul_left_eq_zero.1 (by rw [mul_sub, mul_one, hby, sub_self])
    exact ⟨0, by rw [hb, hb0, Ideal.map_span, Set.image_singleton, map_zero]⟩
  · push Not at hm
    obtain ⟨a, ha, hda⟩ := hm
    refine ⟨a, ?_⟩
    rw [hb, Ideal.map_span, Set.image_singleton, hd a ha,
      Ideal.span_singleton_mul_right_unit (notMem_maximalIdeal.1 hda)]

end FaithfullyFlat

section Flow

variable {R : Type*} [CommRing R] {Θ : R →+* PowerSeries R}

/-- A power series with coefficients in a finitely generated ideal `I` lies in `I R⟦X⟧`. -/
theorem mem_map_C_of_coeff_mem {I : Ideal R} (hI : I.FG) {f : PowerSeries R}
    (hf : ∀ n, coeff n f ∈ I) : f ∈ I.map C :=
  MvPowerSeries.mem_map_C_of_forall_coeff_mem hI fun m => by
    rw [← coeff_def (s := m) rfl]
    exact hf _

/-- An invariant ideal of a Noetherian ring is fixed by the extension `Φ` of the flow: `Φ (I R⟦X⟧) = I R⟦X⟧`. -/
theorem IsFlowInvariant.flowExt_map_eq [IsNoetherianRing R] (hΘ : ∀ a, constantCoeff (Θ a) = a)
    {I : Ideal R} (hI : IsFlowInvariant Θ I) : (I.map C).map (flowExt Θ) = I.map C := by
  have hs := (bijective_flowExt hΘ).2
  have hle : I.map C ≤ (I.map C).comap (flowExt Θ) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.comp_apply, flowExt_C]
    exact mem_map_C_of_coeff_mem (IsNoetherian.noetherian I) (hI a ha)
  let F : ℕ → Ideal (PowerSeries R) := fun n =>
    (fun K : Ideal (PowerSeries R) => K.comap (flowExt Θ))^[n] (I.map C)
  have hF : Monotone F := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact hle
    | succ n ih =>
      simp only [F, Function.iterate_succ_apply'] at ih ⊢
      exact Ideal.comap_mono ih
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨F, hF⟩
  have hJ : (I.map C).comap (flowExt Θ) = I.map C := by
    have h := hN (N + 1) N.le_succ
    simp only [OrderHom.coe_mk, F, Function.iterate_succ_apply] at h
    exact ((Ideal.comap_injective_of_surjective _ hs).iterate N h).symm
  conv_lhs => rw [← hJ]
  exact Ideal.map_comap_of_surjective _ hs _

/-- **Principality descends from the generic translate** (Lemma 4.11(b) of Volume 10 of the handbook). Let `R` be an F-finite Noetherian local ring of characteristic `p`, `Θ` a flow on `R` and `I` an invariant ideal. If `I` is principal at the generic translate `𝔭_Θ`, then `I` is principal. -/
theorem IsFlowInvariant.isPrincipal_of_isPrincipal_map [IsLocalRing R] [IsNoetherianRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] (hF : IsFFinite R p) (hΘ : ∀ a, constantCoeff (Θ a) = a)
    {I : Ideal R} (hI : IsFlowInvariant Θ I)
    (h : (I.map (algebraMap R (Localization.AtPrime (translatePrime Θ)))).IsPrincipal) :
    I.IsPrincipal := by
  let Q : Ideal (PowerSeries R) := RingHom.ker (PowerSeries.map (residue R))
  have : Q.IsPrime := RingHom.ker_isPrime _
  let Q' := Q.comap (flowExt Θ)
  have hq : translatePrime Θ = Q'.comap C := Ideal.ext fun a => by
    show _ ↔ flowExt Θ (C a) ∈ Q
    exact (mem_comap_flowExt_ker_iff Θ a).symm
  have h' :
      (I.map ((algebraMap (PowerSeries R) (Localization.AtPrime Q')).comp C)).IsPrincipal := by
    rw [show (algebraMap (PowerSeries R) (Localization.AtPrime Q')).comp C =
        (Localization.localRingHom _ Q' C hq).comp (algebraMap R _) from RingHom.ext fun a =>
          (Localization.localRingHom_to_map _ Q' C hq a).symm, ← Ideal.map_map]
    exact h.map_ringHom _
  have H : Q'.primeCompl.map (flowExtEquiv hΘ).toMonoidHom = Q.primeCompl := by
    ext x
    refine ⟨?_, fun hx => ⟨(flowExtEquiv hΘ).symm x, ?_, by simp⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · show flowExt Θ ((flowExtEquiv hΘ).symm x) ∉ Q
      rwa [← flowExtEquiv_apply hΘ, RingEquiv.apply_symm_apply]
  have hΘC : I.map Θ = I.map C := by
    rw [← hI.flowExt_map_eq hΘ, Ideal.map_map]
    exact congrArg (fun g : R →+* PowerSeries R => I.map g)
      (RingHom.ext fun a => (flowExt_C Θ a).symm)
  have hQ : (I.map ((algebraMap (PowerSeries R) (Localization.AtPrime Q)).comp C)).IsPrincipal := by
    have h2 := h'.map_ringHom (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q')
      (Localization.AtPrime Q) (flowExtEquiv hΘ) H).toRingHom
    rw [Ideal.map_map] at h2
    have e : (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q')
        (Localization.AtPrime Q) (flowExtEquiv hΘ) H).toRingHom.comp
          ((algebraMap (PowerSeries R) (Localization.AtPrime Q')).comp C) =
        (algebraMap (PowerSeries R) (Localization.AtPrime Q)).comp Θ := RingHom.ext fun a => by
      simp
    rwa [e, ← Ideal.map_map, hΘC, Ideal.map_map] at h2
  have hflat : (algebraMap R (Localization.AtPrime Q)).Flat := by
    have e : algebraMap R (Localization.AtPrime Q) = (algebraMap (PowerSeries R)
        (Localization.AtPrime Q)).comp ((algebraMap (Polynomial R) (PowerSeries R)).comp
          (algebraMap R (Polynomial R))) := RingHom.ext fun a => by
      simp [IsScalarTower.algebraMap_apply R (PowerSeries R) (Localization.AtPrime Q),
        PowerSeries.algebraMap_apply']
    rw [e]
    exact ((RingHom.flat_algebraMap_iff.2 inferInstance).comp
      (RingHom.flat_algebraMap_iff.2 (isRegularAlgebra_polynomial_powerSeries hF).1)).comp
        (RingHom.flat_algebraMap_iff.2 inferInstance)
  have : Module.Flat R (Localization.AtPrime Q) := RingHom.flat_algebraMap_iff.1 hflat
  have : IsLocalHom (algebraMap R (Localization.AtPrime Q)) := ⟨fun a ha => by
    by_contra hn
    rw [IsScalarTower.algebraMap_apply R (PowerSeries R) (Localization.AtPrime Q)] at ha
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).2
      (by simpa [Q, RingHom.mem_ker, residue_eq_zero_iff] using (mem_maximalIdeal a).2 hn) ha⟩
  have : Module.FaithfullyFlat R (Localization.AtPrime Q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine isPrincipal_of_isPrincipal_map_of_faithfullyFlat (B := Localization.AtPrime Q)
    (IsNoetherian.noetherian I) ?_
  rw [IsScalarTower.algebraMap_eq R (PowerSeries R) (Localization.AtPrime Q),
    PowerSeries.algebraMap_eq]
  exact hQ

end Flow

end Singularity.Algebra
