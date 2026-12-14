/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Singularity.Algebra.FFiniteGRing
import Singularity.Algebra.FlatDescent
import Singularity.Algebra.GenericTranslate
import Singularity.Algebra.GRingPermanence
import Singularity.Algebra.MonoidAlgebraCompletionRegular

/-!
# Regularity descends from the generic translate

Let `R` be an F-finite Noetherian local ring of characteristic `p` and `Θ : R → R⟦X⟧` a flow on `R`. If the localization of `R` at the generic translate `𝔭_Θ` is regular, then `R` is regular. This is the regularity step of the proof of Lemma 11.1(d) of Volume 10 of the handbook (the bad locus of the boundary is cut out by a stable ideal).

## Main results

* `Singularity.Algebra.isRegularLocalRing_localization_polynomial P : IsRegularLocalRing (Localization.AtPrime P)` for a prime `P` of `R[X]` with `R_{P ∩ R}` regular.
* `Singularity.Algebra.isRegularAlgebra_polynomial_powerSeries hF : IsRegularAlgebra R[X] R⟦X⟧` for `R` F-finite Noetherian of characteristic `p`.
* `Singularity.Algebra.isRegularLocalRing_localization_powerSeries hF hq : IsRegularLocalRing (Localization.AtPrime P)` for a prime `P` of `R⟦X⟧` with `R_{P ∩ R}` regular.
* `Singularity.Algebra.isRegularLocalRing_of_translate hF hΘ h : IsRegularLocalRing R`.

## The proof

The ring `R[X]` is F-finite, so its relative Frobenius to its `X`-adic completion `R⟦X⟧` is bijective, and `R⟦X⟧` is a regular `R[X]`-algebra. Let `Q` be the kernel of `R⟦X⟧ → κ⟦X⟧` and `Q' = Φ⁻¹ Q`, where `Φ` is the extension of `Θ` to `R⟦X⟧`. Then `Q' ∩ R = 𝔭_Θ`, so `R[X]` is regular at `Q' ∩ R[X]`, and `R⟦X⟧_{Q'}` is regular by flat ascent along the regular map `R[X] → R⟦X⟧`. The automorphism `Φ` gives `R⟦X⟧_{Q'} ≅ R⟦X⟧_Q`. The map `R → R⟦X⟧_Q` is flat and local, since `Q ∩ R` is the maximal ideal, so `R` is regular by flat descent.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

open IsLocalRing FrobeniusPushforward

variable {R : Type u} [CommRing R]

section Polynomial

open Polynomial Ideal

/-- A localization of `R[X]` at a prime `P` is regular when `R` is regular at `P ∩ R`. This is the proof of `Polynomial.isRegularRing_of_isRegularRing` of Mathlib, at one prime. -/
theorem isRegularLocalRing_localization_polynomial (P : Ideal R[X]) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (P.comap C))] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let q := P.comap C
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
  let : Algebra R[X] S := Polynomial.algebra R (Localization.AtPrime q)
  have : IsLocalization pc S := Polynomial.isLocalization _ _
  let pS := P.map (algebraMap R[X] S)
  have disj : Disjoint (pc : Set R[X]) (P : Set R[X]) := by
    simpa [pc, q] using! Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr (fun _ a ↦ a))
  have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have : IsLocalization.AtPrime (Localization.AtPrime pS) P := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
  have : IsRegularLocalRing (Localization.AtPrime q) := ‹_›
  have eq : comap C pS = maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (comap C pS),
      ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
    simp only [comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X], ← comap_comap,
      ← Ideal.under_def R[X], IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj]
    simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
  have := isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal _ pS eq
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime pS)
    (IsLocalization.algEquiv P.primeCompl
    (Localization.AtPrime pS) (Localization.AtPrime P)).toRingEquiv

/-- The map `R[X] → R⟦X⟧` sends `C a` to `C a`. -/
private theorem algebraMap_polynomial_C (a : R) :
    algebraMap R[X] (PowerSeries R) (C a) = PowerSeries.C a := by
  simp [PowerSeries.algebraMap_apply']

/-- The maps `R[X] → R⟦X⟧` and `MvPolynomial Unit R → MvPowerSeries Unit R` agree. -/
private theorem algebraMap_uniqueAlgEquiv (a : MvPolynomial Unit R) :
    (algebraMap (MvPolynomial Unit R) (MvPowerSeries Unit R) a : PowerSeries R) =
      algebraMap R[X] (PowerSeries R) (MvPolynomial.uniqueAlgEquiv R Unit a) := by
  induction a using MvPolynomial.induction_on with
  | C r =>
    simp [MvPowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply']
    rfl
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf]
    simp [MvPowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply']
    rfl

end Polynomial

open Polynomial in
/-- For `R` F-finite Noetherian of characteristic `p`, the map `R[X] → R⟦X⟧` is regular: `R⟦X⟧` is the `X`-adic completion of the F-finite ring `R[X]`, so the relative Frobenius is bijective. -/
theorem isRegularAlgebra_polynomial_powerSeries [IsNoetherianRing R] {p : ℕ} [Fact p.Prime]
    [CharP R p] (hF : IsFFinite R p) : IsRegularAlgebra R[X] (PowerSeries R) := by
  let A := MvPolynomial Unit R
  let I := MvPolynomial.idealOfVars Unit R
  let e := MvPowerSeries.toAdicCompletionAlgEquiv Unit R
  have : ExpChar A p := ExpChar.prime Fact.out
  have hA : IsFFinite A p := hF.of_finiteType
  have : IsNoetherianRing (AdicCompletion I A) := isNoetherianRing_adicCompletion I
  have hC : Function.Injective (MvPowerSeries.C (σ := Unit) (R := R)) := fun a b h => by
    simpa using congrArg (MvPowerSeries.coeff (0 : Unit →₀ ℕ)) h
  have : CharP (AdicCompletion I A) p :=
    charP_of_injective_ringHom (f := e.toAlgHom.toRingHom.comp MvPowerSeries.C)
      (e.injective.comp hC) p
  have hreg : IsRegularAlgebra A (AdicCompletion I A) := by
    refine isRegularAlgebra_of_bijective _ _ p ?_
    let g := ((of (AdicCompletion I A) p).symm.toRingHom.toAddMonoidHom).comp
      (linearRelativeFrobenius A (AdicCompletion I A) p).toAddMonoidHom
    have hg := bijective_adicCompletion_tensorProduct_frobeniusPushforward hA I g fun t a => by
      simp [g, linearRelativeFrobenius_tmul]
    have h : ⇑(linearRelativeFrobenius A (AdicCompletion I A) p) = of _ p ∘ g :=
      funext fun x => by simp [g]
    rw [h]
    exact (of _ p).bijective.comp hg
  refine IsRegularAlgebra.of_ringEquiv (MvPolynomial.uniqueAlgEquiv R Unit).toRingEquiv
    e.symm.toRingEquiv (fun a => ?_) hreg
  rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
  exact algebraMap_uniqueAlgEquiv a

open Polynomial in
/-- Flat ascent along `R[X] → R⟦X⟧`: a localization of `R⟦X⟧` at a prime `P` is regular when `R` is regular at `P ∩ R`. -/
theorem isRegularLocalRing_localization_powerSeries [IsNoetherianRing R] {p : ℕ} [Fact p.Prime]
    [CharP R p] (hF : IsFFinite R p) (P : Ideal (PowerSeries R)) [P.IsPrime] {q : Ideal R}
    [q.IsPrime] (hq : P.comap PowerSeries.C = q) [IsRegularLocalRing (Localization.AtPrime q)] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have e : (P.comap (algebraMap R[X] (PowerSeries R))).comap Polynomial.C = q := by
    rw [Ideal.comap_comap, ← hq]
    congr 1
    exact RingHom.ext algebraMap_polynomial_C
  subst e
  have := isRegularLocalRing_localization_polynomial (P.comap (algebraMap R[X] (PowerSeries R)))
  exact isRegularLocalRing_localization_of_isRegularAlgebra
    (isRegularAlgebra_polynomial_powerSeries hF) P

section Translate

open PowerSeries

variable [IsLocalRing R] (Θ : R →+* PowerSeries R)

/-- The kernel of `R⟦X⟧ → κ⟦X⟧`. -/
private noncomputable def residueKer (R : Type u) [CommRing R] [IsLocalRing R] : Ideal (PowerSeries R) :=
  RingHom.ker (PowerSeries.map (residue R))

private instance : (residueKer R).IsPrime := RingHom.ker_isPrime (PowerSeries.map (residue R))

private theorem C_mem_residueKer {a : R} (ha : a ∈ maximalIdeal R) : C a ∈ residueKer R := by
  simpa [residueKer, RingHom.mem_ker, residue_eq_zero_iff] using ha

/-- **Regularity descends from the generic translate.** Let `R` be an F-finite Noetherian local ring of characteristic `p` and `Θ` a flow on `R`. If `R` is regular at the generic translate `𝔭_Θ`, then `R` is regular. -/
theorem isRegularLocalRing_of_translate [IsNoetherianRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (hF : IsFFinite R p) (hΘ : ∀ a, constantCoeff (Θ a) = a)
    (h : IsRegularLocalRing (Localization.AtPrime (translatePrime Θ))) : IsRegularLocalRing R := by
  have := h
  let Q := residueKer R
  let Q' := Q.comap (flowExt Θ)
  have hreg' : IsRegularLocalRing (Localization.AtPrime Q') :=
    isRegularLocalRing_localization_powerSeries hF Q' (q := translatePrime Θ)
      (Ideal.ext fun a => by
        show flowExt Θ (C a) ∈ residueKer R ↔ _
        exact mem_comap_flowExt_ker_iff Θ a)
  let φ := flowExtEquiv hΘ
  have H : Q'.primeCompl.map φ.toMonoidHom = Q.primeCompl := by
    ext x
    refine ⟨?_, fun hx => ⟨φ.symm x, ?_, by simp⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · show flowExt Θ (φ.symm x) ∉ Q
      rwa [← flowExtEquiv_apply hΘ, RingEquiv.apply_symm_apply]
  have : IsRegularLocalRing (Localization.AtPrime Q) := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q') (Localization.AtPrime Q) φ H)
  have hflat : (algebraMap R (Localization.AtPrime Q)).Flat := by
    have e : algebraMap R (Localization.AtPrime Q) = (algebraMap (PowerSeries R)
        (Localization.AtPrime Q)).comp ((algebraMap (Polynomial R) (PowerSeries R)).comp
          (algebraMap R (Polynomial R))) := RingHom.ext fun a => by
      simp [IsScalarTower.algebraMap_apply R (PowerSeries R) (Localization.AtPrime Q),
        algebraMap_polynomial_C]
    rw [e]
    exact ((RingHom.flat_algebraMap_iff.2 inferInstance).comp
      (RingHom.flat_algebraMap_iff.2 (isRegularAlgebra_polynomial_powerSeries hF).1)).comp
        (RingHom.flat_algebraMap_iff.2 inferInstance)
  have : Module.Flat R (Localization.AtPrime Q) := RingHom.flat_algebraMap_iff.1 hflat
  have : IsLocalHom (algebraMap R (Localization.AtPrime Q)) := ⟨fun a ha => by
    by_contra hn
    rw [IsScalarTower.algebraMap_apply R (PowerSeries R) (Localization.AtPrime Q)] at ha
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).2
      (by simpa using C_mem_residueKer ((mem_maximalIdeal a).2 hn)) ha⟩
  exact isRegularLocalRing_of_flat (A := R) (B := Localization.AtPrime Q)

end Translate

end Singularity.Algebra
