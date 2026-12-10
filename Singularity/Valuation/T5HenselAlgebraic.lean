/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.IsIntegral
import Singularity.Valuation.HenselizationClosure

/-!
# The algebraic elements of the henselization of `B(η)`

Let `Ω` be an algebraically closed field with a valuation subring `W`, let `B` be an intermediate field of `Ω/k` and let `η ∈ Ω` be transcendental over `B`. This file proves Step 0 of the proof of Theorem 9.4.10 of Volume 9 of the handbook: an element `w` of the henselization of `B(η)` that is algebraic over `B` is separable over `B`, and if `w` is moreover a limit of elements of `B`, then `w` lies in the henselization of `B`.

1. `B` is algebraically closed in `B(η)` (`mem_of_isAlgebraic_of_mem_adjoin`, Exercise 5 of Section 9.4). Let `a = r(η) / s(η)` be algebraic over `B` and not in `B`. Then `a s(X) - r(X)` is a nonzero polynomial over `B(a)` with the root `η`. The field `B(a)` is algebraic over `B`, so `η` is algebraic over `B`.
2. Separability (`isSeparable_of_isAlgebraic`). Let `E` be an extension of `B` in which `B` is algebraically closed, and let `w` be separable over `E` and algebraic over `B`. The minimal polynomial `g` of `w` over `E` divides the minimal polynomial of `w` over `B`, so its coefficients are integral over `B`, and they lie in `B`. So `g` comes from a separable polynomial over `B` with the root `w`.
3. Step 0 (`mem_henselization_of_isValuationLimit`). The element `w` lies in the separable closure of `B(η)`, so it is separable over `B` by parts 1 and 2. A separable limit of elements of `B` lies in the henselization of `B` (`Singularity.mem_henselizationOver_of_isValuationLimit`, Krasner's lemma over the henselian field `B^h`).

## Main results

* `Singularity.T5HenselAlgebraic.mem_of_isAlgebraic_of_mem_adjoin`: `B` is algebraically closed in `B(η)`.
* `Singularity.T5HenselAlgebraic.isSeparable_of_isAlgebraic`: an element of `h(B(η))` algebraic over `B` is separable over `B`.
* `Singularity.T5HenselAlgebraic.mem_henselization_of_isValuationLimit`: Step 0 of Theorem 9.4.10.

## References

* The handbook, Volume 9, Theorem 9.4.10 (Step 0 of the proof) and Section 9.4, Exercise 5.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5HenselAlgebraic

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **`B` is algebraically closed in `B(η)`** (Volume 9, Section 9.4, Exercise 5, of the handbook). Let `η` be transcendental over `B`. An element of `B(η)` that is algebraic over `B` lies in `B`.

Write `a = r(η) / s(η)` with `s(η) ≠ 0`. If `a ∉ B`, then the polynomial `a s(X) - r(X)` over `B(a)` is not zero, since a coefficient of `s` is not zero, and it has the root `η`. The field `B(a)` is algebraic over `B`, so `η` is algebraic over `B`. -/
theorem mem_of_isAlgebraic_of_mem_adjoin {B : IntermediateField k Ω} {η a : Ω}
    (hη : Transcendental B η) (ha : a ∈ adjoin B {η}) (halg : IsAlgebraic B a) : a ∈ B := by
  by_contra haB
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff B a).1 ha
  have hs : aeval η s ≠ 0 := by
    intro h0
    apply haB
    rw [hrs, h0, div_zero]
    exact zero_mem B
  set L : IntermediateField B Ω := B⟮a⟯ with hL
  haveI : Algebra.IsAlgebraic B L := isAlgebraic_adjoin_simple halg.isIntegral
  have hηL : Transcendental L η := hη.extendScalars L
  set a' : L := ⟨a, mem_adjoin_simple_self B a⟩ with ha'
  set P : L[X] := C a' * s.map (algebraMap B L) - r.map (algebraMap B L) with hP
  have hPη : aeval η P = 0 := by
    have e : aeval η P = a * aeval η s - aeval η r := by
      simp only [hP, map_sub, map_mul, aeval_C, aeval_map_algebraMap]
      rfl
    rw [e, hrs, div_mul_cancel₀ _ hs, sub_self]
  have hP0 : P ≠ 0 := by
    intro h0
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs (by rw [map_zero])
    set i := s.natDegree
    have hi : s.coeff i ≠ 0 := leadingCoeff_ne_zero.2 hs0
    have hc : ((P.coeff i : L) : Ω) = 0 := by rw [h0, coeff_zero]; rfl
    have e : ((P.coeff i : L) : Ω) = a * (s.coeff i : Ω) - (r.coeff i : Ω) := by
      simp only [hP, coeff_sub, coeff_C_mul, coeff_map]
      rfl
    rw [e, sub_eq_zero] at hc
    have hi' : (s.coeff i : Ω) ≠ 0 := by
      intro h
      exact hi (Subtype.ext h)
    apply haB
    have ea : a = (r.coeff i : Ω) / (s.coeff i : Ω) := by
      rw [← hc, mul_div_cancel_right₀ _ hi']
    rw [ea]
    exact div_mem (r.coeff i).2 (s.coeff i).2
  exact hηL ⟨P, hP0, hPη⟩

/-- **The separability** (Volume 9, Theorem 9.4.10, Step 0 of the proof, of the handbook). Let `B ≤ E` be intermediate fields of `Ω/k` such that each element of `E` algebraic over `B` lies in `B`. If `w` is separable over `E` and algebraic over `B`, then `w` is separable over `B`.

The minimal polynomial `g` of `w` over `E` divides the minimal polynomial `f` of `w` over `B`. So the coefficients of `g` are integral over `B`, and they lie in `B`. Thus `g` is the image of a polynomial `g₀` over `B`. It is separable, since `g` is, and it has the root `w`, so `f` divides `g₀` and `f` is separable. -/
theorem isSeparable_of_isAlgebraic {B E : IntermediateField k Ω} (hBE : B ≤ E)
    (hclosed : ∀ a ∈ E, IsAlgebraic B a → a ∈ B) {w : Ω} (hsep : IsSeparable E w)
    (halg : IsAlgebraic B w) : IsSeparable B w := by
  letI : Algebra B E := (IntermediateField.inclusion hBE).toRingHom.toAlgebra
  haveI : IsScalarTower B E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set g := minpoly E w with hg
  have hdvd : g ∣ (minpoly B w).map (algebraMap B E) := minpoly.dvd_map_of_isScalarTower B E w
  have hcoeff : ∀ n, g.coeff n ∈ Set.range (algebraMap B E) := by
    intro n
    have hint : IsIntegral B (g.coeff n) :=
      isIntegral_coeff_of_dvd _ _ (minpoly.monic halg.isIntegral)
        (minpoly.monic hsep.isIntegral) hdvd n
    have hmem : ((g.coeff n : E) : Ω) ∈ B :=
      hclosed _ (g.coeff n).2 (hint.map (IsScalarTower.toAlgHom B E Ω)).isAlgebraic
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨g₀, hg₀⟩ := (lifts_iff_coeff_lifts g).2 hcoeff
  rw [coe_mapRingHom] at hg₀
  have hsep₀ : g₀.Separable := by
    have h : (g₀.map (algebraMap B E)).Separable := by
      rw [hg₀]
      exact hsep
    exact (separable_map (algebraMap B E)).1 h
  have hroot : aeval w g₀ = 0 := by
    rw [← aeval_map_algebraMap E, hg₀]
    exact minpoly.aeval E w
  exact hsep₀.of_dvd (minpoly.dvd B w hroot)

/-- **Step 0 of Theorem 9.4.10** (Volume 9 of the handbook). Let `Ω` be algebraically closed, and let `η` be transcendental over `B`. Let `w` lie in the henselization of `B(η)`, let `w` be algebraic over `B`, and let `w` be a limit of elements of `B`. Then `w` lies in the henselization of `B`.

The henselization of `B(η)` lies in the separable closure of `B(η)`, so `w` is separable over `B(η)`. As `B` is algebraically closed in `B(η)` (`mem_of_isAlgebraic_of_mem_adjoin`), `w` is separable over `B` (`isSeparable_of_isAlgebraic`). A separable limit of elements of `B` lies in the henselization of `B` (`Singularity.mem_henselizationOver_of_isValuationLimit`). -/
theorem mem_henselization_of_isValuationLimit [IsAlgClosed Ω] {W : ValuationSubring Ω}
    {B : IntermediateField k Ω} {η w : Ω} (hη : Transcendental B η)
    (hw : w ∈ henselization W.valuation (B ⊔ adjoin k {η})) (halg : IsAlgebraic B w)
    (hlim : IsValuationLimit B W w) : w ∈ henselization W.valuation B := by
  have hw' : w ∈ henselizationOver (F := ↥(B ⊔ adjoin k {η})) W := by
    rwa [henselization, IntermediateField.mem_restrictScalars,
      ValuationSubring.valuationSubring_valuation] at hw
  have hsepE : IsSeparable (↥(B ⊔ adjoin k {η})) w :=
    mem_separableClosure_iff.1 (henselizationOver_le_separableClosure W hw')
  have hclosed : ∀ a ∈ B ⊔ adjoin k {η}, IsAlgebraic B a → a ∈ B := by
    intro a ha halg'
    rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at ha
    exact mem_of_isAlgebraic_of_mem_adjoin hη ha halg'
  have hsep : IsSeparable B w := isSeparable_of_isAlgebraic le_sup_left hclosed hsepE halg
  have h := mem_henselizationOver_of_isValuationLimit W hsep hlim
  rwa [henselization, IntermediateField.mem_restrictScalars,
    ValuationSubring.valuationSubring_valuation]

end T5HenselAlgebraic

end Singularity
