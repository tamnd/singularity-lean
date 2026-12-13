/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Nilpotent.Lemmas
import Singularity.Algebra.CohenMacaulayFormula
import Singularity.Algebra.GenericTranslateFactor
import Singularity.Algebra.GenericTranslateQuotient
import Singularity.Algebra.RegularParameterSpread
import Singularity.Algebra.RegularUFD
import Singularity.Scheme.RegularSystemExtension

/-!
# Simple normal crossings descend from the generic translate

This file proves the snc step of Lemma 11.1(d) of Volume 10 of the handbook. Let `R` be a Noetherian local ring of characteristic `p` that is F-finite, with a flow `Θ` and generic translate `𝔭`. Let `a ≠ 0` be such that `Θ` maps `(a)` into the radical `√(a)`. If `√(a) R_𝔭` is the ideal of a divisor with simple normal crossings, then so is `√(a)`.

## The proof

The ring `R_𝔭` is regular, so `R` is regular (`isRegularLocalRing_of_translate`), hence a unique factorization domain. Let `h_1, ..., h_r` be the prime factors of `a`. Then `√(a) = (h_1 ⋯ h_r)`, each `(h_j)` is a minimal prime of `(a)`, hence invariant, and so `h_j ∈ 𝔭`. In `R_𝔭` the `h_j` stay prime and pairwise not associated, so they are part of a regular system of parameters of `R_𝔭`, and `R_𝔭 / E R_𝔭` is regular of dimension `dim R_𝔭 - r` for `E = (h_1, ..., h_r)`. The ideal `E` is invariant, so `R / E` is regular (`isRegularLocalRing_quotient_of_translate`). It is a domain, so `E` is a prime of height `ht E R_𝔭 = r`, and `dim R / E = dim R - r`. So the `h_j` are part of a regular system of parameters of `R` (`exists_isRegularSystemOfParameters_range_subset`).

## Main results

* `isSncAt_radical_of_translate`: `√(a)` is snc if `√(a) R_𝔭` is.
-/

universe u

open PowerSeries IsLocalRing Ideal UniqueFactorizationMonoid

namespace Singularity.Algebra

variable {R : Type u} [CommRing R] [IsLocalRing R] {Θ : R →+* PowerSeries R}

/-- Let `R` be an F-finite Noetherian local ring of characteristic `p` with a flow `Θ`, and let `a ≠ 0` be such that `Θ` maps `(a)` into `√(a)`. If `√(a)` is snc at the generic translate `𝔭`, then `√(a)` is snc. -/
theorem isSncAt_radical_of_translate [IsNoetherianRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (hF : IsFFinite R p) (hΘ : ∀ a, constantCoeff (Θ a) = a) {a : R} (ha : a ≠ 0)
    (hπ : ∀ f ∈ span {a}, ∀ n, coeff n (Θ f) ∈ (span {a}).radical)
    (h : IsSncAt ((span {a}).radical.map
      (algebraMap R (Localization.AtPrime (translatePrime Θ))))) :
    IsSncAt (span {a}).radical := by
  classical
  set A := Localization.AtPrime (translatePrime Θ)
  obtain ⟨s, hs, t, hts, hst⟩ := h
  have : IsRegularLocalRing A := isRegularLocalRing_of_isRegularSystemOfParameters hs
  have : IsRegularLocalRing R := isRegularLocalRing_of_translate Θ hF hΘ this
  have := isDomain_of_isRegularLocalRing R
  have := uniqueFactorizationMonoid_of_isRegularLocalRing R
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  set P := primeFactors a
  have hPprime : ∀ x ∈ P, Prime x := fun x hx => prime_of_mem_primeFactors hx
  have hPinv : ∀ x ∈ P, IsFlowInvariant Θ (span {x}) := fun x hx =>
    IsFlowInvariant.of_mem_minimalPrimes_of_coeff_mem_radical hΘ hπ
      (span_singleton_mem_minimalPrimes_of_mem_primeFactors ha hx)
  have hP𝔭 : ∀ x ∈ P, x ∈ translatePrime Θ := fun x hx =>
    (hPinv x hx).le_translatePrime ((span_singleton_prime (hPprime x hx).ne_zero).2
      (hPprime x hx)).ne_top (mem_span_singleton_self x)
  have hinj : Function.Injective (algebraMap R A) :=
    IsLocalization.injective A (translatePrime Θ).primeCompl_le_nonZeroDivisors
  have hrad : (span {a}).radical = span {∏ x ∈ P, x} :=
    Ideal.radical_span_singleton_eq_span_radical ha
  -- The prime factors of `a` are part of a regular system of parameters of `R_𝔭`.
  have hu : span {∏ x ∈ P.image (algebraMap R A), x} = span {∏ y ∈ t, y} := by
    rw [← hst, hrad, map_span, Set.image_singleton, map_prod,
      Finset.prod_image fun x _ y _ hxy => hinj hxy]
  have huprime : ∀ x ∈ P.image (algebraMap R A), Prime x := by
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩
    exact prime_algebraMap_localization (hPprime x hx) (hP𝔭 x hx)
  have hu' : ∀ x ∈ P.image (algebraMap R A), ∀ y ∈ P.image (algebraMap R A),
      Associated x y → x = y := by
    simp only [Finset.mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [(associated_of_associated_algebraMap (hPprime x hx) (hP𝔭 x hx) (hPprime y hy)
      (hP𝔭 y hy) hxy).eq_of_normalized (normalize_normalized_factor x (mem_primeFactors.1 hx))
      (normalize_normalized_factor y (mem_primeFactors.1 hy))]
  obtain ⟨s', hs', hus', -⟩ :=
    exists_isRegularSystemOfParameters_of_span_prod_eq hs hts huprime hu' hu
  obtain ⟨hreg, hdim⟩ :=
    isRegularLocalRing_quotient_span_of_subset (translatePrime Θ) A hs' P hinj.injOn hus'
  -- The ideal `E` of the prime factors is invariant, so `R / E` is regular.
  set E := span (P : Set R)
  have hE𝔭 : E ≤ translatePrime Θ := span_le.2 fun x hx => hP𝔭 x hx
  have hdisj : Disjoint ((translatePrime Θ).primeCompl : Set R) E :=
    Set.disjoint_left.2 fun _ hx hxE => hx (hE𝔭 hxE)
  have : IsRegularLocalRing (R ⧸ E) :=
    isRegularLocalRing_quotient_of_translate hF hΘ (isFlowInvariant_span hPinv)
      (ne_top_of_le_ne_top (IsPrime.ne_top inferInstance) hE𝔭) hreg
  have := isDomain_of_isRegularLocalRing (R ⧸ E)
  have hE : E.IsPrime := (Quotient.isDomain_iff_prime E).1 inferInstance
  -- The height of `E` is the number of prime factors.
  have : (E.map (algebraMap R A)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (translatePrime Θ).primeCompl A E hE hdisj
  have hA := hasHeightDimFormula_of_isRegularLocalRing A _ this
  rw [IsLocalization.height_map_of_disjoint (translatePrime Θ).primeCompl E hdisj, hdim,
    ← hs'.2] at hA
  have hPs : P.card ≤ s'.card := by
    rw [← Finset.card_image_of_injective P hinj]
    exact Finset.card_le_card hus'
  have hht : E.height = P.card := by
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := E))
    rw [← hm] at hA ⊢
    have h2 : (((m + (s'.card - P.card) : ℕ) : ℕ∞) : WithBot ℕ∞) =
        ((s'.card : ℕ∞) : WithBot ℕ∞) := by
      rw [Nat.cast_add, WithBot.coe_add, WithBot.coe_natCast, WithBot.coe_natCast]
      exact hA
    have h3 : m + (s'.card - P.card) = s'.card := by exact_mod_cast WithBot.coe_injective h2
    norm_cast
    omega
  -- So `dim R / E = dim R - r`, and the prime factors extend to a regular system of parameters.
  have hR := hasHeightDimFormula_of_isRegularLocalRing R E hE
  rw [hht] at hR
  have e : Set.range (fun x : P => (x : R)) = (P : Set R) := Subtype.range_coe
  have : IsRegularLocalRing (R ⧸ span (Set.range fun x : P => (x : R))) := by
    rw [e]
    infer_instance
  obtain ⟨s'', hs'', hsub, -⟩ := exists_isRegularSystemOfParameters_range_subset
    (fun x : P => (x : R)) (by rw [e, Fintype.card_coe, add_comm]; exact_mod_cast hR)
  rw [e] at hsub
  exact ⟨s'', hs'', P, Finset.coe_subset.1 hsub, hrad⟩

end Singularity.Algebra
