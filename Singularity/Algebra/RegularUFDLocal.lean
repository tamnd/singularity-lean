/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.RegularLocalization
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# The local step of the proof that a regular local ring is factorial

Let `R` be a regular local ring with maximal ideal `𝔪`, let `x ∈ 𝔪` and let `S = R[1/x]`. The
proof of Kaplansky of the theorem of Auslander and Buchsbaum ([Mat89, Theorem 20.3]) is by
induction on the dimension of `R`. This file gives the local data of the induction step: the
local rings of `S` are factorial by the induction hypothesis, so each prime ideal of `S` of height
one is principal at each prime of `S`. It also shows that a prime ideal `P` of `S` is the
localization of the ideal `P ∩ R` of `R`.
Volume 1, Section 1.3 of the handbook states this theorem without proof (node SG00000023).

## Main results

* `ringKrullDim_localization_lt`: for a prime ideal `Q` of `S`, the local ring of `R` at
  `Q ∩ R` has a smaller dimension than `R`.
* `uniqueFactorizationMonoid_localization_atPrime`: if each regular local ring of a smaller
  dimension than `R` is factorial, then the local ring `S_Q` is factorial for each prime `Q` of
  `S`.
* `isPrincipal_map_localization_atPrime`: under the same hypothesis, a prime ideal `P` of `S` of
  height one gives a principal ideal `P S_Q` for each prime `Q` of `S`.
* `underToIdeal`, and its instance `IsLocalizedModule`: the map `P ∩ R → P` is a localization of
  `R`-modules at the powers of `x`.

## The proof

Let `Q` be a prime ideal of `S` and let `q = Q ∩ R`. The element `x` is a unit in `S`, so `x` is
not in `q`. Thus `q` is strictly smaller than `𝔪`, and the dimension of `R_q` is the height of
`q`, which is smaller than the height of `𝔪`. The ring `S_Q` is isomorphic to `R_q`, which is a
regular local ring ([Mat89, Theorem 19.3]). If `P ⊆ Q`, then `P S_Q` is a prime ideal of height
one of the factorial ring `S_Q`, so it is principal. If `P ⊄ Q`, then `P S_Q` is the unit ideal.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open IsLocalRing

namespace Singularity.Algebra

namespace RegularUFD

variable {R : Type u} [CommRing R] {x : R}

/-- Let `x ∈ 𝔪` in a local ring `R`. For a prime ideal `Q` of `R[1/x]`, the prime ideal `Q ∩ R`
is strictly smaller than `𝔪`. -/
theorem under_lt_maximalIdeal [IsLocalRing R] (hx : x ∈ maximalIdeal R)
    (Q : Ideal (Localization.Away x)) [Q.IsPrime] : Q.under R < maximalIdeal R := by
  refine lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.under R Q).ne_top) fun h => ?_
  have hxQ : algebraMap R (Localization.Away x) x ∈ Q := by
    change x ∈ Q.under R
    rw [h]
    exact hx
  exact Ideal.IsPrime.ne_top ‹_›
    (Ideal.eq_top_of_isUnit_mem _ hxQ (IsLocalization.Away.algebraMap_isUnit x))

variable [IsRegularLocalRing R]

/-- Let `x ∈ 𝔪` in a regular local ring `R`. For a prime ideal `Q` of `R[1/x]`, the local ring
of `R` at `Q ∩ R` has a smaller dimension than `R`. -/
theorem ringKrullDim_localization_lt (hx : x ∈ maximalIdeal R) (Q : Ideal (Localization.Away x))
    [Q.IsPrime] : ringKrullDim (Localization.AtPrime (Q.under R)) < ringKrullDim R := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Q.under R)
      (Localization.AtPrime (Q.under R)), ← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_lt_coe.mpr (Ideal.height_strict_mono_of_isPrime (under_lt_maximalIdeal hx Q))

/-- Let `x ∈ 𝔪` in a regular local ring `R` such that `R[1/x]` is a domain, and assume that each
regular local ring of a smaller dimension than `R` is factorial. Then for each prime ideal `Q` of
`R[1/x]`, the local ring of `R[1/x]` at `Q` is factorial. It is isomorphic to the local ring of
`R` at `Q ∩ R`, which is regular. -/
theorem uniqueFactorizationMonoid_localization_atPrime (hx : x ∈ maximalIdeal R)
    [IsDomain (Localization.Away x)]
    (ih : ∀ (R' : Type u) [CommRing R'] [IsRegularLocalRing R'] [IsDomain R'],
      ringKrullDim R' < ringKrullDim R → UniqueFactorizationMonoid R')
    (Q : Ideal (Localization.Away x)) [Q.IsPrime] :
    UniqueFactorizationMonoid (Localization.AtPrime Q) := by
  have := isRegularLocalRing_localization (Q.under R)
  have := isDomain_of_isRegularLocalRing (Localization.AtPrime (Q.under R))
  exact (IsLocalization.algEquiv (Q.under R).primeCompl (Localization.AtPrime (Q.under R))
    (Localization.AtPrime Q)).toRingEquiv.toMulEquiv.uniqueFactorizationMonoid
    (ih _ (ringKrullDim_localization_lt hx Q))

/-- Let `x ∈ 𝔪` in a regular local ring `R` such that `R[1/x]` is a domain, and assume that each
regular local ring of a smaller dimension than `R` is factorial. Let `P` be a prime ideal of
`R[1/x]` of height one. Then `P` is principal at each prime ideal `Q` of `R[1/x]`. -/
theorem isPrincipal_map_localization_atPrime (hx : x ∈ maximalIdeal R)
    [IsDomain (Localization.Away x)]
    (ih : ∀ (R' : Type u) [CommRing R'] [IsRegularLocalRing R'] [IsDomain R'],
      ringKrullDim R' < ringKrullDim R → UniqueFactorizationMonoid R')
    (P : Ideal (Localization.Away x)) [P.IsPrime] (hP : P.height = 1)
    (Q : Ideal (Localization.Away x)) [Q.IsPrime] :
    (P.map (algebraMap (Localization.Away x) (Localization.AtPrime Q))).IsPrincipal := by
  by_cases hPQ : P ≤ Q
  · have hd : Disjoint (Q.primeCompl : Set (Localization.Away x)) P :=
      Set.disjoint_left.mpr fun _ ha hb => ha (hPQ hb)
    have := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl (Localization.AtPrime Q) P
      ‹_› hd
    have := uniqueFactorizationMonoid_localization_atPrime hx ih Q
    refine UniqueFactorizationMonoid.isPrincipal_of_height_eq_one ?_
    rw [← IsLocalization.height_under Q.primeCompl,
      IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl _ ‹_› hd, hP]
  · rw [IsLocalization.map_eq_top_of_not_subset Q.primeCompl (Localization.AtPrime Q)
      fun h => hPQ fun a ha => not_not.mp (h ha)]
    infer_instance

end RegularUFD

/-! ### The prime ideal `P` is the localization of `P ∩ R` -/

namespace RegularUFD

variable {R : Type u} [CommRing R] {x : R}

/-- For an ideal `P` of `R[1/x]`, the map `P ∩ R → P` of `R`-modules. -/
noncomputable def underToIdeal (P : Ideal (Localization.Away x)) : P.under R →ₗ[R] P where
  toFun a := ⟨algebraMap R (Localization.Away x) a, a.2⟩
  map_add' a b := Subtype.ext (map_add _ _ _)
  map_smul' r a := Subtype.ext (by simp [Algebra.smul_def])

/-- For an ideal `P` of `R[1/x]`, the map `P ∩ R → P` is a localization of `R`-modules at the
powers of `x`. The ideal `P` is the ideal of `R[1/x]` that `P ∩ R` generates. -/
instance isLocalizedModule_underToIdeal (P : Ideal (Localization.Away x)) :
    IsLocalizedModule (Submonoid.powers x) (underToIdeal P) := by
  have h : (P.under R).localized' (Localization.Away x) (Submonoid.powers x)
      (Algebra.linearMap R (Localization.Away x)) = P := by
    rw [Ideal.localized'_eq_map, IsLocalization.map_under (Submonoid.powers x)]
  have heq : underToIdeal P = ((LinearEquiv.ofEq _ _ h).restrictScalars R).toLinearMap ∘ₗ
      (P.under R).toLocalized' (Localization.Away x) (Submonoid.powers x)
        (Algebra.linearMap R (Localization.Away x)) :=
    LinearMap.ext fun _ => rfl
  rw [heq]
  infer_instance

end RegularUFD

end Singularity.Algebra
