/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.RegularUFDLocal
import Singularity.Algebra.FiniteFreeResolutionLocalization
import Singularity.Algebra.StablyFreeResolution
import Singularity.Algebra.LocallyPrincipalIdeal

/-!
# A regular local ring is factorial

This file proves the theorem of Auslander and Buchsbaum: a regular local ring is a unique
factorization domain ([Mat89, Theorem 20.3]). The proof is the proof of Kaplansky.
Volume 1, Section 1.3 of the handbook states this theorem without proof (node SG00000023).

## Main results

* `uniqueFactorizationMonoid_of_isRegularLocalRing`: a regular local ring is factorial.
* `uniqueFactorizationMonoid_of_isRegularLocalRing_of_ringKrullDim_eq`: the same statement for
  a regular local ring of dimension `d`, which is the form of the induction.

## The proof

The proof is by induction on the dimension `d` of `R`. If `d = 0`, then `R` has no prime ideal of
height one, so `R` is factorial. If `d > 0`, choose `x ∈ 𝔪 \ 𝔪²`. Then `R/(x)` is a regular local
ring, so it is a domain and `x` is a prime element. By the criterion of Nagata, it is sufficient
to show that `S = R[1/x]` is factorial. Thus it is sufficient to show that each prime ideal `P`
of `S` of height one is principal.

The local rings of `S` are local rings of `R` of a smaller dimension, so they are factorial by
induction. Thus `P` is principal at each maximal ideal of `S`, and `P` is an invertible ideal.
The ideal `P ∩ R` of `R` has a finite free resolution, because `R` is regular. Its localization
`P` has a finite free resolution over `S`. Thus `P` is projective with a finite free resolution,
so `P` is stably free. An invertible ideal that is stably free is principal.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open IsLocalRing

namespace Singularity.Algebra

open RegularUFD

/-- **A regular local ring of dimension `d` is factorial.** This is the form of the theorem of
Auslander and Buchsbaum that the induction on `d` proves. -/
theorem uniqueFactorizationMonoid_of_isRegularLocalRing_of_ringKrullDim_eq (d : ℕ)
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [IsDomain R] (hd : ringKrullDim R = d) :
    UniqueFactorizationMonoid R := by
  induction d using Nat.strong_induction_on generalizing R with
  | _ d ihd =>
  -- The induction hypothesis, for the regular local rings of a smaller dimension than `R`.
  have ih : ∀ (R' : Type u) [CommRing R'] [IsRegularLocalRing R'] [IsDomain R'],
      ringKrullDim R' < ringKrullDim R → UniqueFactorizationMonoid R' := by
    intro R' _ _ _ hlt
    obtain ⟨m, hm⟩ := exists_ringKrullDim_eq_natCast R'
    rw [hm, hd] at hlt
    exact ihd m (by exact_mod_cast hlt) R' hm
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · -- If `d = 0`, then there is no prime ideal of height one.
    refine UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one fun p _ hp => ?_
    have h := p.height_le_ringKrullDim_of_isPrime
    rw [hp, hd] at h
    exact absurd h (by norm_num)
  · -- If `d > 0`, choose `x ∈ 𝔪 \ 𝔪²`. Then `x` is a prime element.
    have hpos' : 0 < ringKrullDim R := by
      rw [hd]
      exact_mod_cast hpos
    obtain ⟨x, mem, nmem, -⟩ := exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes hpos'
    have hx0 : x ≠ 0 := fun h => nmem (h ▸ zero_mem _)
    have hprime : Prime x := by
      have := (quotient_span_singleton mem nmem).1
      exact (Ideal.span_singleton_prime hx0).mp
        ((Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_of_isRegularLocalRing _))
    -- By the criterion of Nagata, it is sufficient that `S = R[1/x]` is factorial.
    rw [UniqueFactorizationMonoid.iff_of_isLocalizationAway_of_prime hprime (Localization.Away x)]
    have : IsDomain (Localization.Away x) := Localization.Away.isDomain hx0
    rw [UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one]
    intro P _ hP
    -- `P` is principal at each maximal ideal, so `P` is invertible.
    have : Module.Invertible (Localization.Away x) P :=
      invertible_of_forall_isPrincipal (P.ne_bot_of_height_eq_one hP) (IsNoetherian.noetherian P)
        fun Q _ => isPrincipal_map_localization_atPrime mem ih P hP Q
    -- `P ∩ R` has a finite free resolution, so `P` has one, so `P` is stably free.
    have hres : HasFiniteFreeResolution R d (P.under R) :=
      hasFiniteFreeResolution_of_isRegularLocalRing hd _
    have hres' : HasFiniteFreeResolution (Localization.Away x) d P :=
      HasFiniteFreeResolution.of_isLocalizedModule (Submonoid.powers x) (underToIdeal P) hres
    have : Module.IsStablyFree (Localization.Away x) P := hres'.isStablyFree
    exact Ideal.isPrincipal_of_isStablyFree

/-- **The theorem of Auslander and Buchsbaum.** A regular local ring is a unique factorization
domain ([Mat89, Theorem 20.3]). The hypothesis `IsDomain R` is an argument so that the statement
uses the instance that is present. A regular local ring is a domain by
`isDomain_of_isRegularLocalRing`. -/
theorem uniqueFactorizationMonoid_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] [IsDomain R] : UniqueFactorizationMonoid R := by
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast R
  exact uniqueFactorizationMonoid_of_isRegularLocalRing_of_ringKrullDim_eq d R hd

end Singularity.Algebra
