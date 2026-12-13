/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GenericTranslateOrbit
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# A flow on the localization at a prime

For Statement P (node SG0V10110G), item pbad-C, on issue #1432. Let `Θ : R → R⟦X⟧` be a flow, a ring map whose constant coefficient is the identity, `q` a prime of `R` and `S` a localization of `R` at `q`, such as `Localization.AtPrime q` or the local ring of a scheme at a generization. For `s ∉ q` the series `Θ s` has the unit `s` of `S` as its constant coefficient, so it is a unit of `S⟦X⟧`, and `Θ` extends to a flow `Θ_q` on `S`. An ideal invariant under `Θ` extends to an ideal invariant under `Θ_q`. The generic translate of `Θ_q` is the maximal ideal of `S` exactly when `q` is invariant under `Θ`. This is how the bad locus of the boundary is shown to be invariant in Lemma 11.1(d) of Volume 10 of the handbook: a minimal prime `q` of the bad locus is bad, the generic translate of `Θ_q` is a generization of `q` at which the snc property descends, and by minimality it is `q` itself.

## Main definitions

* `Singularity.Algebra.flowLocalization Θ q S hΘ`: the flow `Θ_q` on `S`.

## Main results

* `Singularity.Algebra.flowLocalization_algebraMap`: `Θ_q (r / 1) = Θ r`, mapped to `S⟦X⟧`.
* `Singularity.Algebra.constantCoeff_flowLocalization`: `Θ_q` is a flow.
* `Singularity.Algebra.IsFlowInvariant.map_flowLocalization`: the extension to `S` of an ideal invariant under `Θ` is invariant under `Θ_q`.
* `Singularity.Algebra.translatePrime_flowLocalization_eq_maximalIdeal_iff`: the generic translate of `Θ_q` is the maximal ideal of `S` if and only if `q` is invariant under `Θ`.
* `Singularity.Algebra.comap_translatePrime_flowLocalization_le`: the contraction of the generic translate of `Θ_q` to `R` is a prime inside `q`.
-/

open PowerSeries IsLocalRing

namespace Singularity.Algebra

variable {R : Type*} [CommRing R] (Θ : R →+* PowerSeries R) (q : Ideal R) [q.IsPrime]
  (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S q]

/-- The constant coefficient of the image of `Θ a` in `T⟦X⟧` is the image of `a`. -/
theorem constantCoeff_map_flow (hΘ : ∀ a, constantCoeff (Θ a) = a) {T : Type*} [CommRing T]
    (f : R →+* T) (a : R) :
    constantCoeff (PowerSeries.map f (Θ a)) = f a := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hΘ]

/-- **The flow on the localization at a prime.** For `s ∉ q` the series `Θ s` has constant coefficient `s`, a unit of `S`, so its image in `S⟦X⟧` is a unit and `Θ` extends to `S`. -/
noncomputable def flowLocalization (hΘ : ∀ a, constantCoeff (Θ a) = a) : S →+* PowerSeries S :=
  IsLocalization.lift (M := q.primeCompl) (S := S)
    (g := (PowerSeries.map (algebraMap R S)).comp Θ) fun s => by
      rw [RingHom.comp_apply, isUnit_iff_constantCoeff, constantCoeff_map_flow Θ hΘ]
      exact IsLocalization.map_units S s

variable {Θ q S} (hΘ : ∀ a, constantCoeff (Θ a) = a)

theorem flowLocalization_algebraMap (r : R) :
    flowLocalization Θ q S hΘ (algebraMap R S r) = PowerSeries.map (algebraMap R S) (Θ r) :=
  IsLocalization.lift_eq _ _

theorem coeff_flowLocalization_algebraMap (r : R) (n : ℕ) :
    coeff n (flowLocalization Θ q S hΘ (algebraMap R S r)) = algebraMap R S (coeff n (Θ r)) := by
  rw [flowLocalization_algebraMap, coeff_map]

/-- The flow on the localization is a flow: its constant coefficient is the identity, since the two ring maps `S → S` agree on `R`. -/
theorem constantCoeff_flowLocalization (a : S) : constantCoeff (flowLocalization Θ q S hΘ a) = a := by
  have : (constantCoeff (R := S)).comp (flowLocalization Θ q S hΘ) = RingHom.id S :=
    IsLocalization.ringHom_ext q.primeCompl <| RingHom.ext fun r => by
      simp only [RingHom.comp_apply, flowLocalization_algebraMap, RingHom.id_apply]
      exact constantCoeff_map_flow Θ hΘ _ r
  exact RingHom.congr_fun this a

/-- **Invariant ideals extend.** If `I` is invariant under `Θ`, its extension to `S` is invariant under `Θ_q`: the elements of `S` all of whose coefficients under `Θ_q` lie in the extension form an ideal, since the coefficients of a product are sums of products of coefficients, and this ideal contains the image of `I`. -/
theorem IsFlowInvariant.map_flowLocalization {I : Ideal R} (hI : IsFlowInvariant Θ I) :
    IsFlowInvariant (flowLocalization Θ q S hΘ) (I.map (algebraMap R S)) := by
  let J : Ideal S :=
    { carrier := {f | ∀ n, coeff n (flowLocalization Θ q S hΘ f) ∈ I.map (algebraMap R S)}
      add_mem' := fun ha hb n => by
        rw [map_add, map_add]
        exact add_mem (ha n) (hb n)
      zero_mem' := fun n => by
        rw [map_zero, map_zero]
        exact zero_mem _
      smul_mem' := fun c {f} hf n => by
        rw [smul_eq_mul, map_mul, coeff_mul]
        exact sum_mem fun p _ => Ideal.mul_mem_left _ _ (hf p.2) }
  have hle : I.map (algebraMap R S) ≤ J := Ideal.map_le_iff_le_comap.2 fun f hf n => by
    change coeff n (flowLocalization Θ q S hΘ (algebraMap R S f)) ∈ _
    rw [coeff_flowLocalization_algebraMap]
    exact Ideal.mem_map_of_mem _ (hI f hf n)
  exact fun f hf n => hle hf n

variable [IsLocalRing S]

/-- **The generic translate of the localized flow.** It is the maximal ideal of `S` if and only if `q` is invariant under `Θ`: the maximal ideal is generated by `q`, and the coefficients of `Θ_q (f / 1)` are the images of those of `Θ f`, which lie in the maximal ideal exactly when they lie in `q`. -/
theorem translatePrime_flowLocalization_eq_maximalIdeal_iff :
    translatePrime (flowLocalization Θ q S hΘ) = maximalIdeal S ↔ IsFlowInvariant Θ q := by
  have hmem : ∀ r, algebraMap R S r ∈ maximalIdeal S ↔ r ∈ q := fun r =>
    IsLocalization.AtPrime.to_map_mem_maximal_iff S q r
  constructor
  · intro h f hf n
    have hf' : algebraMap R S f ∈ translatePrime (flowLocalization Θ q S hΘ) := by
      rw [h]
      exact (hmem f).2 hf
    have := (mem_translatePrime_iff _).1 hf' n
    rwa [coeff_flowLocalization_algebraMap, hmem] at this
  · intro h
    refine le_antisymm (translatePrime_le_maximalIdeal (constantCoeff_flowLocalization hΘ)) ?_
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q S, Ideal.map_le_iff_le_comap]
    intro f hf
    exact (mem_translatePrime_iff _).2 fun n => by
      rw [coeff_flowLocalization_algebraMap, hmem]
      exact h f hf n

/-- The contraction of the generic translate of `Θ_q` to `R` lies in `q`. -/
theorem comap_translatePrime_flowLocalization_le :
    (translatePrime (flowLocalization Θ q S hΘ)).comap (algebraMap R S) ≤ q := fun f hf =>
  (IsLocalization.AtPrime.to_map_mem_maximal_iff S q f).1
    (translatePrime_le_maximalIdeal (constantCoeff_flowLocalization hΘ) hf)

end Singularity.Algebra
