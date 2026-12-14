/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.RingTheory.Finiteness.NilpotentKer

/-!
# Zariski's Main Theorem for a chart state

This file is a step to Target T5 (milestone S13, issue #678). It proves the property (QF) of Proposition 4.2, part 4, of the note "tstar" (rational Krasner towers), in the form of the repair R1 of its referee report. The proof uses the algebraic form of Zariski's Main Theorem in Mathlib ([Stacks, Tag 00Q9]).

Let `C` be a Noetherian ring and let `R` be a local `C`-algebra that is essentially of finite type. Let `𝔭 = 𝔪_R ∩ C`. Suppose that each element of `R` is congruent modulo `𝔪_R` to an element of `C`, and that `𝔪_R` lies in the radical of `𝔭 R`. In the note, `C = C₁`, `R = R_V`, the residue field of `R_V` is `k ⊆ C₁`, and `𝔭 R_V` contains the system of parameters `(y_1, ..., y_m, η)` of `R_V`.

## The proof

The ring `R / 𝔭 R` is a finite `C`-module. Its quotient by the image of `𝔪_R` is a quotient of `C`, and the image of `𝔪_R` is a finitely generated nilpotent ideal. So `Module.finite_of_surjective_of_ker_le_nilradical` applies. Write `R = S_P` with `S` of finite type over `C` and `P = 𝔪_R ∩ S`. Then `S_P / 𝔭 S_P` is quasi-finite over `C`, so `S` is weakly quasi-finite at `P`, hence quasi-finite at `P` ([Stacks, Tag 00PK], in the form of `Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt`). Zariski's Main Theorem gives `r ∈ S ∖ P`, integral over `C`, such that `r^m x` is integral over `C` for each `x ∈ S` and some `m`. For `x ∈ R` write `x u = y` with `y ∈ S` and `u ∈ S ∖ P`. Then `x s = a` with `s = r^(m₂) u r^(m₁)` a unit and `s`, `a` integral over `C`.

## Main results

* `ChartZariskiMain.finite_quotient`: `R / 𝔭 R` is a finite `C`-module.
* `ChartZariskiMain.quasiFiniteAt`: the finite type model `S` of `R` is quasi-finite over `C` at `P` (the point `P` is isolated in its fibre).
* `ChartZariskiMain.exists_isIntegral_mul_eq`: **Proposition 4.2, part 4, of the note (the property (QF)).** Each element of `R` is a quotient `a/s` of two elements of `R` that are integral over `C`, with `s` a unit of `R`.

## References

* The note "tstar" of the Target T5 research: Proposition 4.2, part 4, with the repair R1 of its referee report.
* [Stacks] The Stacks project, Tags 00PK and 00Q9.
-/

open IsLocalRing

namespace Singularity

namespace ChartZariskiMain

variable {C R : Type*} [CommRing C] [CommRing R] [Algebra C R] [IsLocalRing R]

/-- **The fibre is finite.** Let `R` be a Noetherian local `C`-algebra, let `𝔭 = 𝔪_R ∩ C`, and suppose that each element of `R` is congruent modulo `𝔪_R` to an element of `C` and that `𝔪_R` lies in the radical of `𝔭 R`. Then `R / 𝔭 R` is a finite `C`-module. -/
theorem finite_quotient [IsNoetherianRing R]
    (hres : ∀ x : R, ∃ c : C, x - algebraMap C R c ∈ maximalIdeal R)
    (hrad : maximalIdeal R ≤
      (((maximalIdeal R).comap (algebraMap C R)).map (algebraMap C R)).radical) :
    Module.Finite C (R ⧸ ((maximalIdeal R).comap (algebraMap C R)).map (algebraMap C R)) := by
  set I := ((maximalIdeal R).comap (algebraMap C R)).map (algebraMap C R) with hI
  set J : Ideal (R ⧸ I) := (maximalIdeal R).map (Ideal.Quotient.mk I) with hJ
  have hsurj : Function.Surjective (algebraMap C ((R ⧸ I) ⧸ J)) := by
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := hres x
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq,
      ← map_sub]
    refine Ideal.mem_map_of_mem _ ?_
    rw [← neg_sub]
    exact neg_mem hc
  have : Module.Finite C ((R ⧸ I) ⧸ J) := Module.Finite.of_surjective (Algebra.linearMap C _) hsurj
  refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.mkₐ C J)
    Ideal.Quotient.mk_surjective ?_ ?_
  · have hle : J ≤ nilradical (R ⧸ I) := by
      rw [hJ, Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨n, hn⟩ := hrad hx
      rw [Ideal.mem_comap, mem_nilradical]
      exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
    intro x hx
    rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact hle hx
  · exact IsNoetherian.noetherian _

variable [IsNoetherianRing C] [Algebra.EssFiniteType C R]

/-- **The point is isolated in its fibre** ([Stacks, Tag 00PK], in the form used by the repair R1 of the referee report on the note "tstar"). Under the hypotheses of `finite_quotient`, with `C` Noetherian and `R` essentially of finite type over `C`, let `S` be the finite type model of `R` and `P = 𝔪_R ∩ S`. Then `S` is quasi-finite over `C` at `P`. -/
theorem quasiFiniteAt (hres : ∀ x : R, ∃ c : C, x - algebraMap C R c ∈ maximalIdeal R)
    (hrad : maximalIdeal R ≤
      (((maximalIdeal R).comap (algebraMap C R)).map (algebraMap C R)).radical) :
    Algebra.QuasiFiniteAt C
      ((maximalIdeal R).comap (algebraMap (Algebra.EssFiniteType.subalgebra C R) R)) := by
  have : IsNoetherianRing R := Algebra.EssFiniteType.isNoetherianRing C R
  set S := Algebra.EssFiniteType.subalgebra C R
  set P := (maximalIdeal R).comap (algebraMap S R) with hP
  have hM : Algebra.EssFiniteType.submonoid C R = P.primeCompl := by
    ext s
    rw [Algebra.EssFiniteType.submonoid, Submonoid.mem_comap, IsUnit.mem_submonoid_iff,
      Ideal.mem_primeCompl_iff, hP, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not]
  have hloc : IsLocalization P.primeCompl R := by
    rw [← hM]
    exact Algebra.EssFiniteType.isLocalization C R
  let e : Localization.AtPrime P ≃ₐ[S] R := IsLocalization.algEquiv P.primeCompl _ R
  have hunder : P.under C = (maximalIdeal R).comap (algebraMap C R) := by
    rw [Ideal.under, hP, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hWQF : Algebra.WeaklyQuasiFiniteAt C P := by
    rw [Algebra.weaklyQuasiFiniteAt_iff, hunder]
    have := finite_quotient hres hrad
    refine (Algebra.QuasiFinite.iff_of_algEquiv
      (Ideal.quotientEquivAlg
        (((maximalIdeal R).comap (algebraMap C R)).map (algebraMap C (Localization.AtPrime P)))
        (((maximalIdeal R).comap (algebraMap C R)).map (algebraMap C R))
        (e.restrictScalars C) ?_)).mpr inferInstance
    rw [Ideal.map_map]
    congr 1
    exact (RingHom.ext fun c => (e.restrictScalars C).commutes c).symm
  exact Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt P

/-- **Proposition 4.2, part 4, of the note "tstar" (the property (QF)).** Let `C` be Noetherian and let `R` be a local `C`-algebra, essentially of finite type. Suppose that each element of `R` is congruent modulo `𝔪_R` to an element of `C`, and that `𝔪_R` lies in the radical of `(𝔪_R ∩ C) R`. Then each `x ∈ R` satisfies `x s = a` for elements `a` and `s` of `R` that are integral over `C`, with `s` a unit of `R`. So `R` is the localization of the integral closure of `C` in `R` at a prime. The proof uses Zariski's Main Theorem ([Stacks, Tag 00Q9]). -/
theorem exists_isIntegral_mul_eq
    (hres : ∀ x : R, ∃ c : C, x - algebraMap C R c ∈ maximalIdeal R)
    (hrad : maximalIdeal R ≤
      (((maximalIdeal R).comap (algebraMap C R)).map (algebraMap C R)).radical) (x : R) :
    ∃ a s : R, IsIntegral C a ∧ IsIntegral C s ∧ IsUnit s ∧ x * s = a := by
  set S := Algebra.EssFiniteType.subalgebra C R
  set P := (maximalIdeal R).comap (algebraMap S R) with hP
  have := quasiFiniteAt hres hrad
  obtain ⟨r, hrP, hr, hm⟩ :=
    Algebra.zariskisMainProperty_iff.mp (Algebra.ZariskisMainProperty.of_finiteType (R := C) P)
  obtain ⟨⟨y, u⟩, hxy⟩ := IsLocalization.surj (Algebra.EssFiniteType.submonoid C R) x
  obtain ⟨m₁, hm₁⟩ := hm y
  obtain ⟨m₂, hm₂⟩ := hm (u : S)
  have hru : IsUnit (algebraMap S R r) := by
    by_contra h
    exact hrP ((IsLocalRing.mem_maximalIdeal _).mpr h)
  have huu : IsUnit (algebraMap S R u) := IsUnit.mem_submonoid_iff _ |>.mp u.2
  refine ⟨algebraMap S R (r ^ m₁ * y * r ^ m₂), algebraMap S R (r ^ m₂ * u * r ^ m₁),
    (hm₁.mul (hr.pow m₂)).map (IsScalarTower.toAlgHom C S R),
    (hm₂.mul (hr.pow m₁)).map (IsScalarTower.toAlgHom C S R), ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow]
    exact ((hru.pow m₂).mul huu).mul (hru.pow m₁)
  · rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, ← hxy]
    ring

end ChartZariskiMain

end Singularity
