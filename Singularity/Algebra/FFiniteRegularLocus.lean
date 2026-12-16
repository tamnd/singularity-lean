/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FrobeniusLocalization
import Singularity.Algebra.FrobeniusPushforward
import Singularity.Algebra.KunzConverseGeneral
import Singularity.Algebra.KunzRegular
import Singularity.Monomialization.PBasis.Basic
import Singularity.Scheme.RegularLocusJ2
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The regular locus of an F-finite ring is open

This file proves the J-2 part of Theorem 3.4.5 of Volume 10 of the handbook, the theorem of Kunz [Kunz76, Theorem 2.5]. Let `R` be an F-finite Noetherian ring of characteristic `p`. Then the regular locus of `R` is open, and so is the regular locus of each finitely generated `R`-algebra: `R` is J-2.

## Main results

* `Singularity.Algebra.FrobeniusPushforward.isLocalizedModule`: for a prime `P` of `R`, the map `F_* R → F_* R_P` is the localization of the `R`-module `F_* R` at `P`.
* `Singularity.Algebra.mem_freeLocus_frobeniusPushforward_iff`: `P` lies in the free locus of `F_* R` if and only if `F_* R_P` is a free `R_P`-module.
* `Singularity.Algebra.regularLocus_eq_freeLocus_frobeniusPushforward`: for `R` F-finite and Noetherian, the regular locus of `R` is the free locus of the finite `R`-module `F_* R`.
* `Singularity.Algebra.isJ1_of_isFFinite`: an F-finite Noetherian ring is J-1.
* `Singularity.Algebra.isJ2_of_isFFinite`: an F-finite Noetherian ring is J-2.

## The proof

By the theorem of Kunz in both directions (`Singularity.Algebra.flat_frobenius_of_isRegularLocalRing` and `Singularity.Algebra.isRegularLocalRing_of_flat_frobenius`), a Noetherian local ring of characteristic `p` is regular if and only if its Frobenius is flat. For a prime `P` of `R`, the module `F_* R_P` is the localization of `F_* R` at `P`, since an element `s ∉ P` acts on `F_* R` as multiplication by `s ^ p`. It is a finite module over the Noetherian local ring `R_P`, so it is flat if and only if it is free. So the regular locus of `R` is the free locus of `F_* R`, which is open because `F_* R` is finitely presented (`Module.isOpen_freeLocus`). A finitely generated algebra over an F-finite ring is F-finite (`Singularity.IsFFinite.of_finiteType`), so the same holds for it.

## References

* [Kunz76] E. Kunz, On Noetherian rings of characteristic p, Amer. J. Math. 98 (1976).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

open FrobeniusPushforward

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- The Frobenius of `R` is flat if and only if `F_* R` is a flat `R`-module. -/
theorem flat_frobenius_iff_flat_frobeniusPushforward :
    (frobenius R p).Flat ↔ Module.Flat R (FrobeniusPushforward R p) :=
  Iff.rfl

/-- The ring `R` is F-finite if and only if `F_* R` is a finite `R`-module. -/
theorem isFFinite_iff_finite_frobeniusPushforward :
    IsFFinite R p ↔ Module.Finite R (FrobeniusPushforward R p) :=
  Iff.rfl

namespace FrobeniusPushforward

variable (P : Ideal R) [P.IsPrime]

/-- The module `F_* R_P` as an `R`-algebra through `R → R_P`. This is a local instance. -/
noncomputable abbrev algebraAtPrime :
    Algebra R (FrobeniusPushforward (Localization.AtPrime P) p) :=
  ((algebraMap (Localization.AtPrime P) (FrobeniusPushforward (Localization.AtPrime P) p)).comp
    (algebraMap R (Localization.AtPrime P))).toAlgebra

attribute [local instance] algebraAtPrime

instance : IsScalarTower R (Localization.AtPrime P)
    (FrobeniusPushforward (Localization.AtPrime P) p) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The map `F_* R → F_* R_P` induced by `R → R_P`. It is `R`-linear, since `a • x = a ^ p x` on both sides. -/
noncomputable def toAtPrime :
    FrobeniusPushforward R p →ₗ[R] FrobeniusPushforward (Localization.AtPrime P) p where
  toFun x := of _ p (algebraMap R (Localization.AtPrime P) ((of R p).symm x))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    change of _ p (algebraMap R (Localization.AtPrime P) (a ^ p * (of R p).symm x)) =
      of _ p (algebraMap R (Localization.AtPrime P) a ^ p) *
        of _ p (algebraMap R (Localization.AtPrime P) ((of R p).symm x))
    simp only [map_mul, map_pow]

/-- The map `F_* R → F_* R_P` is the localization of the `R`-module `F_* R` at `P`. An element `s ∉ P` acts on `F_* R_P` as multiplication by the unit `s ^ p`, the element `x / t` of `F_* R_P` is `t ^ (p - 1) x / t ^ p`, and `x / 1 = y / 1` gives `c x = c y`, hence `c ^ p x = c ^ p y`, for some `c ∉ P`. -/
instance isLocalizedModule : IsLocalizedModule P.primeCompl (toAtPrime (p := p) P) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  refine ⟨fun s => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
  · have hs : IsUnit (algebraMap R (FrobeniusPushforward (Localization.AtPrime P) p) s) :=
      ((IsLocalization.map_units (Localization.AtPrime P) s).pow p).map (of _ p)
    rw [Module.End.isUnit_iff]
    refine ⟨fun y z hyz => ?_, fun y => ⟨(hs.unit⁻¹ : _) * y, ?_⟩⟩
    · simp only [Module.algebraMap_end_apply, Algebra.smul_def] at hyz
      exact hs.mul_left_cancel hyz
    · rw [Module.algebraMap_end_apply, Algebra.smul_def, ← mul_assoc, hs.mul_val_inv, one_mul]
  · obtain ⟨⟨x, t⟩, hxt⟩ :=
      IsLocalization.mk'_surjective P.primeCompl ((of (Localization.AtPrime P) p).symm y)
    refine ⟨(of R p ((t : R) ^ (p - 1) * x), t), ?_⟩
    apply (of (Localization.AtPrime P) p).symm.injective
    change algebraMap R (Localization.AtPrime P) t ^ p * (of _ p).symm y =
      algebraMap R (Localization.AtPrime P) ((t : R) ^ (p - 1) * x)
    rw [← hxt, map_mul, map_pow, ← IsLocalization.mk'_spec' (Localization.AtPrime P) x t,
      ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
  · have h' : algebraMap R (Localization.AtPrime P) ((of R p).symm x₁) =
        algebraMap R (Localization.AtPrime P) ((of R p).symm x₂) :=
      (of (Localization.AtPrime P) p).injective h
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).1 h'
    refine ⟨c, ?_⟩
    apply (of R p).symm.injective
    change (c : R) ^ p * (of R p).symm x₁ = (c : R) ^ p * (of R p).symm x₂
    have hcp : (c : R) ^ p = (c : R) ^ (p - 1) * c := by rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [hcp, mul_assoc, mul_assoc, hc]

end FrobeniusPushforward

attribute [local instance] FrobeniusPushforward.algebraAtPrime

/-- A prime `P` of `R` lies in the free locus of `F_* R` if and only if `F_* R_P` is a free `R_P`-module. -/
theorem mem_freeLocus_frobeniusPushforward_iff (P : PrimeSpectrum R) :
    P ∈ Module.freeLocus R (FrobeniusPushforward R p) ↔
      Module.Free (Localization.AtPrime P.asIdeal)
        (FrobeniusPushforward (Localization.AtPrime P.asIdeal) p) :=
  Module.mem_freeLocus_of_isLocalization P _ _ (toAtPrime P.asIdeal)

/-- **Theorem 3.4.5, the regular locus.** Let `R` be an F-finite Noetherian ring of characteristic `p`. Then the regular locus of `R` is the free locus of the finite `R`-module `F_* R`: by the theorem of Kunz, `R_P` is regular if and only if `F_* R_P` is flat over `R_P`, and a finite module over a Noetherian local ring is flat if and only if it is free. -/
theorem regularLocus_eq_freeLocus_frobeniusPushforward [IsNoetherianRing R] (hR : IsFFinite R p) :
    regularLocus R = Module.freeLocus R (FrobeniusPushforward R p) := by
  ext P
  rw [mem_freeLocus_frobeniusPushforward_iff, mem_regularLocus]
  set S := Localization.AtPrime P.asIdeal
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing P.asIdeal.primeCompl S inferInstance
  have : Module.Finite R (FrobeniusPushforward R p) := hR
  have : Module.Finite S (FrobeniusPushforward S p) :=
    Module.Finite.of_isLocalizedModule P.asIdeal.primeCompl (toAtPrime (p := p) P.asIdeal)
  constructor
  · intro _
    have : Module.Flat S (FrobeniusPushforward S p) := flat_frobenius_of_isRegularLocalRing (R := S) p
    exact Module.free_of_flat_of_isLocalRing
  · intro _
    exact isRegularLocalRing_of_flat_frobenius (p := p)
      (flat_frobenius_iff_flat_frobeniusPushforward.2 Module.Flat.of_free)

/-- **Theorem 3.4.5, the J-1 property.** An F-finite Noetherian ring of characteristic `p` is J-1: its regular locus is open, since it is the free locus of the finitely presented module `F_* R`. -/
theorem isJ1_of_isFFinite [IsNoetherianRing R] (hR : IsFFinite R p) : IsJ1 R := by
  have : Module.Finite R (FrobeniusPushforward R p) := hR
  have : Module.FinitePresentation R (FrobeniusPushforward R p) :=
    Module.finitePresentation_of_finite R _
  rw [IsJ1, regularLocus_eq_freeLocus_frobeniusPushforward hR]
  exact Module.isOpen_freeLocus

/-- **Theorem 3.4.5, the J-2 property.** An F-finite Noetherian ring of characteristic `p` is J-2. A finitely generated `R`-algebra `B` is Noetherian and F-finite (Proposition 3.4.2(c)), so it is J-1. If `B = 0`, its regular locus is empty. -/
theorem isJ2_of_isFFinite [IsNoetherianRing R] (hR : IsFFinite R p) : IsJ2 R := by
  intro B _ _ _
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : regularLocus B = ∅ := Set.eq_empty_of_forall_notMem fun P _ =>
      P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (Subsingleton.elim (0 : B) 1 ▸ P.asIdeal.zero_mem))
    rw [IsJ1, this]
    exact isOpen_empty
  · have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (algebraMap R B), CharP.cast_eq_zero, map_zero])
    exact isJ1_of_isFFinite (p := p) (hR.of_finiteType (B := B))

end Singularity.Algebra
