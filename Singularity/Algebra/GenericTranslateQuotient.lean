/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Quotient
import Singularity.Algebra.GenericTranslateOrbit
import Singularity.Algebra.GenericTranslateRegular
import Singularity.Algebra.RegularLocus

/-!
# The flow on a quotient by an invariant ideal, and regularity of the quotient

Let `R` be a local ring, `Θ : R → R⟦X⟧` a flow on `R` and `E` an ideal invariant under `Θ`. Then `Θ` induces a flow `Θ_E` on `R / E`, and the generic translate of `Θ_E` is the image of the generic translate `𝔭_Θ` of `Θ`. So the descent of regularity from the generic translate applies to `R / E`: if `R` is F-finite and Noetherian of characteristic `p`, `E` is proper (so `E ⊆ 𝔭_Θ`) and `R_𝔭 / E R_𝔭` is regular, then `R / E` is regular. This is the form of step 4 of the proof of Lemma 11.1(d) of Volume 10 of the handbook (Proposition 4.12 there) that the snc descent uses. The file also proves the orbit lemma under the weaker hypothesis that the coefficients of `Θ f`, `f ∈ I`, lie in the radical of `I`, which is the hypothesis on the boundary in Lemma 11.1(d).

## Main definitions

* `Singularity.Algebra.quotientFlow hE : R ⧸ E →+* (R ⧸ E)⟦X⟧`: the flow induced by `Θ` on `R / E`.

## Main results

* `IsFlowInvariant.of_mem_minimalPrimes_of_coeff_mem_radical hΘ hI hq`: if every coefficient of `Θ f`, `f ∈ I`, lies in `√I`, then the minimal primes of `I` are invariant.
* `IsFlowInvariant.radical_of_coeff_mem_radical hΘ hI`: under the same hypothesis `√I` is invariant.
* `constantCoeff_quotientFlow hΘ hE`: `Θ_E` is a flow.
* `comap_translatePrime_quotientFlow hE`: the preimage of the generic translate of `Θ_E` is `𝔭_Θ`.
* `isRegularLocalRing_quotient_of_translate hF hΘ hE hE' h : IsRegularLocalRing (R ⧸ E)`.

## The proof

For the orbit lemma, the kernel of `R → (R/q)⟦X⟧`, `f ↦ Θ f mod q`, contains `I`, since `√I ⊆ q`; so the proof of `IsFlowInvariant.of_mem_minimalPrimes` applies. For the quotient, `x ∈ R` lies in the maximal ideal of `R` if and only if its class lies in the maximal ideal of `R / E`. So `f` lies in `𝔭_Θ` if and only if its class lies in the generic translate of `Θ_E`, and the generic translate of `Θ_E` is `𝔭_Θ / E`. The localization of `R / E` at `𝔭_Θ / E` is `R_𝔭 / E R_𝔭` (`localizationQuotientEquiv`), and `isRegularLocalRing_of_translate` applies to `R / E`, which is F-finite of characteristic `p`. A class `(n : R)`, `n ∈ ℕ`, is zero or a unit, since `R` is an algebra over `ℤ/p`, and `E` contains no unit; this gives the characteristic of `R / E`.
-/

universe u

open PowerSeries IsLocalRing

namespace Singularity.Algebra

variable {R : Type u} [CommRing R] {Θ : R →+* PowerSeries R}

/-! ### The orbit lemma under a radical hypothesis -/

/-- If every coefficient of `Θ f`, `f ∈ I`, lies in `√I`, then the minimal primes of `I` are invariant. This generalizes `IsFlowInvariant.of_mem_minimalPrimes`, where `I` is invariant. -/
theorem IsFlowInvariant.of_mem_minimalPrimes_of_coeff_mem_radical
    (hΘ : ∀ a, constantCoeff (Θ a) = a) {I q : Ideal R}
    (hI : ∀ f ∈ I, ∀ n, coeff n (Θ f) ∈ I.radical) (hq : q ∈ I.minimalPrimes) :
    IsFlowInvariant Θ q := by
  have : q.IsPrime := hq.1.1
  have hIq : I.radical ≤ q := (hq.1.1.radical_le_iff).2 hq.1.2
  set p := RingHom.ker ((PowerSeries.map (Ideal.Quotient.mk q)).comp Θ)
  have hmem : ∀ f, f ∈ p ↔ ∀ n, coeff n (Θ f) ∈ q := fun f => by
    simp only [p, RingHom.mem_ker, RingHom.comp_apply, PowerSeries.ext_iff, coeff_map,
      map_zero, Ideal.Quotient.eq_zero_iff_mem]
  have hp : p.IsPrime := RingHom.ker_isPrime _
  have hIp : I ≤ p := fun f hf => (hmem f).2 fun n => hIq (hI f hf n)
  have hpq : p ≤ q := fun f hf => by
    have := (hmem f).1 hf 0
    rwa [coeff_zero_eq_constantCoeff_apply, hΘ] at this
  exact fun f hf => (hmem f).1 (hq.2 ⟨hp, hIp⟩ hpq hf)

/-- If every coefficient of `Θ f`, `f ∈ I`, lies in `√I`, then `√I` is invariant. This generalizes `IsFlowInvariant.radical`, where `I` is invariant. -/
theorem IsFlowInvariant.radical_of_coeff_mem_radical (hΘ : ∀ a, constantCoeff (Θ a) = a)
    {I : Ideal R} (hI : ∀ f ∈ I, ∀ n, coeff n (Θ f) ∈ I.radical) : IsFlowInvariant Θ I.radical := by
  rw [← Ideal.sInf_minimalPrimes]
  exact IsFlowInvariant.sInf fun q hq =>
    IsFlowInvariant.of_mem_minimalPrimes_of_coeff_mem_radical hΘ hI hq

/-! ### The flow on the quotient -/

variable {E : Ideal R}

/-- The flow induced by `Θ` on `R / E`, for an invariant ideal `E`. -/
noncomputable def quotientFlow (hE : IsFlowInvariant Θ E) : R ⧸ E →+* PowerSeries (R ⧸ E) :=
  Ideal.Quotient.lift E ((PowerSeries.map (Ideal.Quotient.mk E)).comp Θ) fun f hf =>
    PowerSeries.ext fun n => by
      simpa [coeff_map, Ideal.Quotient.eq_zero_iff_mem] using hE f hf n

theorem quotientFlow_mk (hE : IsFlowInvariant Θ E) (f : R) :
    quotientFlow hE (Ideal.Quotient.mk E f) = PowerSeries.map (Ideal.Quotient.mk E) (Θ f) :=
  Ideal.Quotient.lift_mk _ _ _

theorem constantCoeff_quotientFlow (hΘ : ∀ a, constantCoeff (Θ a) = a)
    (hE : IsFlowInvariant Θ E) (a : R ⧸ E) : constantCoeff (quotientFlow hE a) = a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [quotientFlow_mk, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, hΘ]

/-- Over a local ring, the class of `x` lies in the maximal ideal of `R / E` if and only if `x` lies in the maximal ideal of `R`. -/
private theorem mk_mem_maximalIdeal_iff [IsLocalRing R] [IsLocalRing (R ⧸ E)] (x : R) :
    Ideal.Quotient.mk E x ∈ maximalIdeal (R ⧸ E) ↔ x ∈ maximalIdeal R := by
  have : ((maximalIdeal (R ⧸ E)).comap (Ideal.Quotient.mk E)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [← Ideal.mem_comap, IsLocalRing.eq_maximalIdeal this]

/-- The preimage of the generic translate of the flow on `R / E` is the generic translate of `Θ`. -/
theorem comap_translatePrime_quotientFlow [IsLocalRing R] [IsLocalRing (R ⧸ E)]
    (hE : IsFlowInvariant Θ E) :
    (translatePrime (quotientFlow hE)).comap (Ideal.Quotient.mk E) = translatePrime Θ := by
  ext f
  simp only [Ideal.mem_comap, mem_translatePrime_iff, quotientFlow_mk, coeff_map,
    mk_mem_maximalIdeal_iff]

/-- The generic translate of the flow on `R / E` is the image of the generic translate of `Θ`. -/
theorem translatePrime_quotientFlow [IsLocalRing R] [IsLocalRing (R ⧸ E)]
    (hE : IsFlowInvariant Θ E) :
    translatePrime (quotientFlow hE) = (translatePrime Θ).map (Ideal.Quotient.mk E) := by
  rw [← comap_translatePrime_quotientFlow hE,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

/-- In a ring of prime characteristic `p`, the image of a natural number is zero or a unit. -/
private theorem natCast_eq_zero_or_isUnit {p : ℕ} [Fact p.Prime] [CharP R p] (n : ℕ) :
    (n : R) = 0 ∨ IsUnit (n : R) := by
  by_cases h : p ∣ n
  · exact Or.inl ((CharP.cast_eq_zero_iff R p n).2 h)
  · right
    have hc : Nat.Coprime n p :=
      (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h))
    have := (ZMod.unitOfCoprime n hc).isUnit.map (ZMod.castHom (dvd_refl p) R)
    simpa [ZMod.coe_unitOfCoprime] using this

/-- A proper quotient of a ring of prime characteristic `p` has characteristic `p`. -/
private theorem charP_quotient {p : ℕ} [Fact p.Prime] [CharP R p] (hE : E ≠ ⊤) :
    CharP (R ⧸ E) p :=
  CharP.quotient' p E fun n hn => (natCast_eq_zero_or_isUnit (p := p) n).resolve_right
    fun hu => hE (Ideal.eq_top_of_isUnit_mem _ hn hu)

/-- **Regularity of a quotient descends from the generic translate.** Let `R` be an F-finite Noetherian local ring of characteristic `p`, `Θ` a flow on `R` and `E` a proper invariant ideal, so that `E ⊆ 𝔭_Θ`. If `R_𝔭 / E R_𝔭` is regular, then `R / E` is regular. -/
theorem isRegularLocalRing_quotient_of_translate [IsLocalRing R] [IsNoetherianRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] (hF : IsFFinite R p) (hΘ : ∀ a, constantCoeff (Θ a) = a)
    (hE : IsFlowInvariant Θ E) (hE' : E ≠ ⊤)
    (h : IsRegularLocalRing (Localization.AtPrime (translatePrime Θ) ⧸
      E.map (algebraMap R (Localization.AtPrime (translatePrime Θ))))) :
    IsRegularLocalRing (R ⧸ E) := by
  have hE𝔭 : E ≤ translatePrime Θ := hE.le_translatePrime hE'
  have : Nontrivial (R ⧸ E) := Ideal.Quotient.nontrivial_iff.2 hE'
  have : IsLocalRing (R ⧸ E) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : CharP (R ⧸ E) p := charP_quotient hE'
  have : ExpChar (R ⧸ E) p := ExpChar.prime Fact.out
  refine isRegularLocalRing_of_translate (quotientFlow hE) (hF.quotient E)
    (constantCoeff_quotientFlow hΘ hE) ?_
  suffices ∀ (q : Ideal (R ⧸ E)) [q.IsPrime], q = (translatePrime Θ).map (Ideal.Quotient.mk E) →
      IsRegularLocalRing (Localization.AtPrime q) from this _ (translatePrime_quotientFlow hE)
  rintro q _ rfl
  have := h
  exact IsRegularLocalRing.of_ringEquiv (localizationQuotientEquiv E (translatePrime Θ) hE𝔭).symm

end Singularity.Algebra
