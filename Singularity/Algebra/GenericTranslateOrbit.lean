/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GenericTranslate
import Singularity.Frames.FlowDivisibility

/-!
# Ideals invariant under a flow, and their minimal primes

Let `R` be a ring and `Θ : R → R⟦X⟧` a ring map whose constant coefficient is the identity, that is a flow on `R`. An ideal `I` of `R` is invariant under `Θ` if every coefficient of `Θ f` lies in `I` for every `f ∈ I`. This file proves the part of the orbit lemma that the proof of Lemma 11.1(d) of Volume 10 of the handbook uses (Lemma 4.11 there): the minimal primes of an invariant ideal are invariant, and over a local ring an invariant proper ideal lies in the generic translate `𝔭_Θ`. So the radical of an invariant ideal is invariant too.

## Main definitions

* `Singularity.Algebra.IsFlowInvariant Θ I`: every coefficient of `Θ f` lies in `I` for `f ∈ I`.

## Main results

* `isFlowInvariant_iff_coeffsIn : IsFlowInvariant Θ I ↔ ∀ f ∈ I, CoeffsIn I (Θ f)`, the bridge to `Singularity.CoeffsIn`.
* `IsFlowInvariant.of_mem_minimalPrimes hΘ hI hq : IsFlowInvariant Θ q` for `q ∈ I.minimalPrimes`.
* `IsFlowInvariant.le_translatePrime hq hq' : q ≤ translatePrime Θ` for an invariant `q ≠ ⊤` of a local ring.
* `IsFlowInvariant.le_translatePrime_of_mem_minimalPrimes hΘ hI hq : q ≤ translatePrime Θ`.
* `IsFlowInvariant.radical hΘ hI : IsFlowInvariant Θ I.radical`.

## The proof

Let `q` be a minimal prime of the invariant ideal `I`, and let `p` be the set of the `f` such that every coefficient of `Θ f` lies in `q`. It is the kernel of `R → (R/q)⟦X⟧`, `f ↦ Θ f mod q`, so it is a prime, since `(R/q)⟦X⟧` is a domain. It contains `I`, since `I` is invariant and `I ≤ q`. It lies in `q`, since `f` is the constant coefficient of `Θ f`. So `p = q` by minimality, and this says that `q` is invariant. The paper argues with the extension `Φ` of `Θ` to `R⟦X⟧` and the minimal primes of `I R⟦X⟧`; the kernel above is the contraction of `Φ⁻¹(q R⟦X⟧)`, and no Noetherian hypothesis is needed. Over a local ring an invariant proper ideal `q` lies in the maximal ideal, so every coefficient of `Θ f`, `f ∈ q`, lies in the maximal ideal, that is `f ∈ 𝔭_Θ`. The radical is the intersection of the minimal primes.
-/

open PowerSeries IsLocalRing

namespace Singularity.Algebra

variable {R : Type*} [CommRing R]

/-- An ideal `I` is invariant under the flow `Θ` if every coefficient of `Θ f` lies in `I` for every `f ∈ I`. -/
def IsFlowInvariant (Θ : R →+* PowerSeries R) (I : Ideal R) : Prop :=
  ∀ f ∈ I, ∀ n, coeff n (Θ f) ∈ I

variable {Θ : R →+* PowerSeries R}

/-- Invariance is `CoeffsIn` with `K = R`. -/
theorem isFlowInvariant_iff_coeffsIn {I : Ideal R} :
    IsFlowInvariant Θ I ↔ ∀ f ∈ I, CoeffsIn I (Θ f) := by
  simp only [IsFlowInvariant, CoeffsIn, Algebra.algebraMap_self, RingHom.id_apply,
    exists_eq_right]

theorem isFlowInvariant_top : IsFlowInvariant Θ ⊤ :=
  fun _ _ _ => Submodule.mem_top

theorem isFlowInvariant_bot : IsFlowInvariant Θ ⊥ := fun f hf n => by
  rw [Ideal.mem_bot.1 hf, map_zero, map_zero]
  exact Ideal.zero_mem _

/-- An intersection of invariant ideals is invariant. -/
theorem IsFlowInvariant.sInf {S : Set (Ideal R)} (hS : ∀ I ∈ S, IsFlowInvariant Θ I) :
    IsFlowInvariant Θ (sInf S) := fun f hf n =>
  Ideal.mem_sInf.2 fun ⦃I⦄ hI => hS I hI f (Ideal.mem_sInf.1 hf hI) n

theorem isFlowInvariant_inf {I J : Ideal R} (hI : IsFlowInvariant Θ I)
    (hJ : IsFlowInvariant Θ J) : IsFlowInvariant Θ (I ⊓ J) := fun f hf n =>
  ⟨hI f hf.1 n, hJ f hf.2 n⟩

/-- The minimal primes of an invariant ideal are invariant: the elements `f` such that every coefficient of `Θ f` lies in `q` form a prime between `I` and `q`. -/
theorem IsFlowInvariant.of_mem_minimalPrimes (hΘ : ∀ a, constantCoeff (Θ a) = a)
    {I q : Ideal R} (hI : IsFlowInvariant Θ I) (hq : q ∈ I.minimalPrimes) :
    IsFlowInvariant Θ q := by
  have : q.IsPrime := hq.1.1
  set p := RingHom.ker ((PowerSeries.map (Ideal.Quotient.mk q)).comp Θ)
  have hmem : ∀ f, f ∈ p ↔ ∀ n, coeff n (Θ f) ∈ q := fun f => by
    simp only [p, RingHom.mem_ker, RingHom.comp_apply, PowerSeries.ext_iff, coeff_map,
      map_zero, Ideal.Quotient.eq_zero_iff_mem]
  have hp : p.IsPrime := RingHom.ker_isPrime _
  have hIp : I ≤ p := fun f hf => (hmem f).2 fun n => hq.1.2 (hI f hf n)
  have hpq : p ≤ q := fun f hf => by
    have := (hmem f).1 hf 0
    rwa [coeff_zero_eq_constantCoeff_apply, hΘ] at this
  exact fun f hf => (hmem f).1 (hq.2 ⟨hp, hIp⟩ hpq hf)

/-- The radical of an invariant ideal is invariant: it is the intersection of the minimal primes. -/
theorem IsFlowInvariant.radical (hΘ : ∀ a, constantCoeff (Θ a) = a) {I : Ideal R}
    (hI : IsFlowInvariant Θ I) : IsFlowInvariant Θ I.radical := by
  rw [← Ideal.sInf_minimalPrimes]
  exact IsFlowInvariant.sInf fun q hq => hI.of_mem_minimalPrimes hΘ hq

/-- Over a local ring an invariant proper ideal lies in the generic translate. -/
theorem IsFlowInvariant.le_translatePrime [IsLocalRing R] {q : Ideal R}
    (hq : IsFlowInvariant Θ q) (hq' : q ≠ ⊤) : q ≤ translatePrime Θ := fun f hf =>
  (mem_translatePrime_iff Θ).2 fun n => le_maximalIdeal hq' (hq f hf n)

/-- Over a local ring the minimal primes of an invariant ideal lie in the generic translate. -/
theorem IsFlowInvariant.le_translatePrime_of_mem_minimalPrimes [IsLocalRing R]
    (hΘ : ∀ a, constantCoeff (Θ a) = a) {I q : Ideal R} (hI : IsFlowInvariant Θ I)
    (hq : q ∈ I.minimalPrimes) : q ≤ translatePrime Θ :=
  (hI.of_mem_minimalPrimes hΘ hq).le_translatePrime hq.1.1.ne_top

end Singularity.Algebra
