/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.NagataMonogenic
import Singularity.Algebra.NagataLocalN1
import Singularity.Algebra.NagataBirationalLocal
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AsSubring

/-!
# The birational case of the theorem of Nagata, reduction to a local statement

This file proves part of Step 5 of [Stacks, Tag 0334], a step of the theorem of Nagata that a finite type algebra over a Nagata ring is a Nagata ring (Appendix A.1.19 of the handbook), used for Volume 10, Theorem 6.2.4. Let `R` be a normal Nagata domain with field of fractions `K`, and `x ∈ K`. The birational case `Singularity.Algebra.NagataBirationalN1` asks that `R[x]` is N-1. This file reduces it to the local statement `Singularity.Algebra.NagataBirationalLocalN1`: for every maximal ideal `m` of `R[x]` that contains `x ≠ 0`, the localization `R[x]_m` is N-1. As in the rest of the proof, the statements carry a natural number `n` that vanishes in `R`.

1. By the local criterion [Stacks, Tag 0333], in a form with a fixed denominator: if `x = r / d`, then every element of `K` integral over `R[x]` has the form `a / d ^ k` with `a ∈ R`, since the localization `R_d` contains `R[x]` and is normal. So it suffices that `R[x]_m` is N-1 for every maximal ideal `m`.
2. Let `p` be the prime ideal of `R` under `m`. Replacing `R` by `R_p`, which is again a normal Nagata domain, one may assume that `p` is maximal.
3. If `x` is integral over `R`, then `R[x] = R` is normal. Otherwise `R[x]/m` is a finite extension of `R/p` by the lemma of Zariski, so there is a monic `f ∈ R[X]` with `f(x) ∈ m`. Let `K''` be a splitting field of `f` over `K` and `R''` the integral closure of `R` in `K''`, a finite `R`-module and a normal Nagata domain. The ring `R''[x]` is finite over `R[x]`, and for each maximal ideal `m''` of it over `m` one root `α ∈ R''` of `f` has `x - α ∈ m''`. Since `R''[x] = R''[x - α]`, the local statement shows that the localizations of `R''[x]` at the maximal ideals over `m` are N-1, hence so is the semilocal ring `B = R''[x]_m`, and N-1 descends along the finite injective map `R[x]_m → B`.

## Main results

* `Singularity.Algebra.NagataBirationalLocalN1`: the local statement, proved from `CompleteLocalNagataOf n` in `Singularity.Algebra.NagataBirationalLocal`.
* `Singularity.Algebra.module_finite_integralClosure_of_ringEquiv`: being N-1 is invariant under ring isomorphisms.
* `Singularity.Algebra.module_finite_integralClosure_of_forall_isMaximal_of_pow`: the local criterion for N-1 with a fixed denominator.
* `Singularity.Algebra.exists_algebraMap_eq_pow_smul_of_isIntegral`: elements integral over a subring of `R_d` have the form `a / d ^ k`.
* `Singularity.Algebra.exists_monic_aeval_mem_of_isMaximal_comap`: the lemma of Zariski for `R[x]`.
* `Singularity.Algebra.NagataBirationalLocalN1.module_finite_localization_of_forall_isMaximal`: the local statement implies that a localization of `R[x]` is N-1 when its maximal ideals contain elements `x - a` with `a ∈ R`.
* `Singularity.Algebra.NagataBirationalLocalN1.module_finite_of_monic_aeval_mem`: the local statement implies that `R[x]_m` is N-1 when a monic `f` with `f(x) ∈ m` splits in a finite extension.
* `Singularity.Algebra.NagataBirationalLocalN1.module_finite_of_isMaximal_comap`: the local statement implies that `R[x]_m` is N-1 when `m` lies over a maximal ideal of `R`.
* `Singularity.Algebra.NagataBirationalLocalN1.module_finite_localization`: the local statement implies that `R[x]_m` is N-1 for every maximal ideal `m`.
* `Singularity.Algebra.NagataBirationalLocalN1.nagataBirationalN1`: `NagataBirationalLocalN1 n` implies `NagataBirationalN1 n`.
* `Singularity.Algebra.NagataBirationalN1.of_completeLocalNagata`: with the local case `Singularity.Algebra.module_finite_integralClosure_localization_adjoin`, `CompleteLocalNagataOf n` implies `NagataBirationalN1 n`.

## References

* [Stacks] The Stacks project, Section 10.162.
-/

open Polynomial nonZeroDivisors

universe u

namespace Singularity.Algebra

/-- **The local birational case of the theorem of Nagata** ([Stacks, Tag 0334], Step 5), for rings in which a natural number `n` vanishes. Let `R` be a Nagata domain that is integrally closed, with field of fractions `K`, such that `n = 0` in `R`, let `x ≠ 0` in `K` and let `m` be a maximal ideal of `R[x]` that contains `x`. Then the localization `R[x]_m` is N-1: the integral closure of `R[x]_m` in its field of fractions is a finite `R[x]_m`-module. This is a definition of a proposition. -/
def NagataBirationalLocalN1 (n : ℕ) : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
    [IsFractionRing R K] (x : K), x ≠ 0 → (n : R) = 0 → IsNagataRing R →
      ∀ (m : Ideal (Algebra.adjoin R {x})) [m.IsMaximal],
        (⟨x, Algebra.self_mem_adjoin_singleton R x⟩ : Algebra.adjoin R {x}) ∈ m →
          Module.Finite (Localization.AtPrime m)
            (integralClosure (Localization.AtPrime m) (FractionRing (Localization.AtPrime m)))

section N1

/-- **Being N-1 is invariant under ring isomorphisms.** Let `e : P ≃ Q` be an isomorphism of domains with `Q` Noetherian. If the integral closure of `P` in its field of fractions is a finite `P`-module, then the integral closure of `Q` in its field of fractions is a finite `Q`-module. -/
theorem module_finite_integralClosure_of_ringEquiv {P Q : Type*} [CommRing P] [IsDomain P]
    [CommRing Q] [IsDomain Q] [IsNoetherianRing Q] (e : P ≃+* Q)
    (h : Module.Finite P (integralClosure P (FractionRing P))) :
    Module.Finite Q (integralClosure Q (FractionRing Q)) := by
  let : Algebra Q P := e.symm.toRingHom.toAlgebra
  have : Module.Finite Q P := RingHom.Finite.of_surjective e.symm.toRingHom e.symm.surjective
  exact module_finite_integralClosure_of_ringHom (S := P)
    (IsFractionRing.ringEquivOfRingEquiv (K := FractionRing Q) (L := FractionRing P)
      e.symm).toRingHom
    (RingEquiv.injective _) (fun r => IsFractionRing.ringEquivOfRingEquiv_algebraMap e.symm r) h

/-- **Being N-1 does not depend on the choice of a localization at a prime.** Let `P` and `Q` be localizations of `A` at a prime ideal `p`, with `Q` Noetherian. If `P` is N-1, then so is `Q`. -/
theorem module_finite_integralClosure_of_isLocalization_atPrime {A P Q : Type*} [CommRing A]
    [CommRing P] [IsDomain P] [CommRing Q] [IsDomain Q] [IsNoetherianRing Q] [Algebra A P]
    [Algebra A Q] (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime P p]
    [IsLocalization.AtPrime Q p] (h : Module.Finite P (integralClosure P (FractionRing P))) :
    Module.Finite Q (integralClosure Q (FractionRing Q)) :=
  module_finite_integralClosure_of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl P Q).toRingEquiv h

/-- **An integrally closed domain is N-1.** -/
theorem module_finite_integralClosure_of_isIntegrallyClosed (P : Type*) [CommRing P] [IsDomain P]
    [IsIntegrallyClosed P] : Module.Finite P (integralClosure P (FractionRing P)) := by
  rw [IsIntegrallyClosed.integralClosure_eq_bot P (FractionRing P)]
  infer_instance

/-- **A normal domain with one integral element adjoined.** Let `R` be an integrally closed domain with field of fractions `K`, and let `x ∈ K` be integral over `R`. Then `R[x]` is integrally closed. -/
theorem isIntegrallyClosed_adjoin_of_isIntegral {R K : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {x : K}
    (hx : IsIntegral R x) : IsIntegrallyClosed (Algebra.adjoin R {x}) := by
  have : Algebra.IsIntegral R (Algebra.adjoin R {x}) :=
    Algebra.IsIntegral.adjoin fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hx
  rw [isIntegrallyClosed_iff K]
  intro c hc
  obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff (R := R) K).1 ‹_› (isIntegral_trans c hc)
  exact ⟨algebraMap R _ r, hr⟩

/-- **The local criterion for N-1 with a fixed denominator** ([Stacks, Tag 0333]). Let `A` be a Noetherian domain with field of fractions `L` and `d ≠ 0` in `A` such that every element of `L` integral over `A` has the form `a / d ^ k`. If `A_m` is N-1 for every maximal ideal `m`, then the integral closure of `A` in `L` is a finite `A`-module. -/
theorem module_finite_integralClosure_of_forall_isMaximal_of_pow {A L : Type u} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [Field L] [Algebra A L] [IsFractionRing A L] {d : A}
    (hd : d ≠ 0)
    (htors : ∀ c : L, IsIntegral A c → ∃ (k : ℕ) (a : A), algebraMap A L a = d ^ k • c)
    (hloc : ∀ (m : Ideal A) [m.IsMaximal], Module.Finite (Localization.AtPrime m)
      (integralClosure (Localization.AtPrime m) (FractionRing (Localization.AtPrime m)))) :
    Module.Finite A (integralClosure A L) := by
  have hinj : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  let ι : A →ₗ[A] integralClosure A L := Algebra.linearMap A (integralClosure A L)
  have hreg : IsSMulRegular (integralClosure A L) d := fun x y hxy => by
    have h1 : algebraMap A L d * x = algebraMap A L d * y := by
      simpa [Algebra.smul_def] using congrArg Subtype.val hxy
    exact Subtype.ext (mul_left_cancel₀ ((map_ne_zero_iff _ hinj).2 hd) h1)
  refine module_finite_of_isSMulRegular_of_forall_isMaximal hreg (N₀ := LinearMap.range ι)
    (by rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map ι) (fun c => ?_)
    (fun m hm => ?_)
  · obtain ⟨k, a, ha⟩ := htors c c.2
    refine ⟨k, a, Subtype.ext ?_⟩
    change algebraMap A L a = d ^ k • (c : L)
    exact ha
  · let Am := Localization.AtPrime m
    have hM : m.primeCompl ≤ A⁰ := Ideal.primeCompl_le_nonZeroDivisors m
    let := IsLocalization.localizationAlgebraOfSubmonoidLe Am L m.primeCompl A⁰ hM
    have := IsLocalization.localization_isScalarTower_of_submonoid_le Am L m.primeCompl A⁰ hM
    have : IsFractionRing Am L :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl Am L
    have : Module.Finite Am (integralClosure Am L) :=
      module_finite_integralClosure_of_isFractionRing Am (FractionRing Am) L (hloc m)
    obtain ⟨N, hN, hNm⟩ := exists_fg_forall_smul_mem_integralClosure (Dₘ := Am) (L := L)
      m.primeCompl
    exact ⟨N, hN, fun c => by
      obtain ⟨s, hs, hsc⟩ := hNm c
      exact ⟨s, hs, hsc⟩⟩

end N1

section Denominators

/-- **Elements with a power of `d` as denominator.** Let `R` be a domain with field of fractions `K` and `d ≠ 0` in `R`. If `d ^ k t = a` for some `a ∈ R`, then `t` lies in the subring `R_d` of `K`. -/
theorem mem_ofField_powers_of_algebraMap_eq {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {d : R} (hd : d ≠ 0) {t : K} {k : ℕ} {a : R}
    (ha : algebraMap R K a = d ^ k • t) :
    t ∈ Localization.subalgebra.ofField K (Submonoid.powers d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd) := by
  have h0 : algebraMap R K (d ^ k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (pow_ne_zero k hd)
  change ∃ (a s : R) (_ : s ∈ Submonoid.powers d), t = algebraMap R K a * (algebraMap R K s)⁻¹
  refine ⟨a, d ^ k, ⟨k, rfl⟩, ?_⟩
  rw [ha, Algebra.smul_def, mul_comm, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- **Denominators of integral elements** ([Stacks, Tag 0334], Step 5). Let `R` be an integrally closed domain with field of fractions `K`, `d ≠ 0` in `R` and `T` an `R`-subalgebra of `K` contained in `R_d`. Then every element `c` of `K` integral over `T` has the form `a / d ^ k` with `a ∈ R`, since `R_d` is integrally closed. -/
theorem exists_algebraMap_eq_pow_smul_of_isIntegral {R K : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {d : R} (hd : d ≠ 0)
    (T : Subalgebra R K)
    (hT : T ≤ Localization.subalgebra.ofField K (Submonoid.powers d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd))
    {c : K} (hc : IsIntegral T c) : ∃ (k : ℕ) (a : R), algebraMap R K a = d ^ k • c := by
  have hM : Submonoid.powers d ≤ R⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors hd
  let D := Localization.subalgebra.ofField K (Submonoid.powers d) hM
  have : IsIntegrallyClosed D := isIntegrallyClosed_of_isLocalization D (Submonoid.powers d) hM
  let : Algebra T D := (Subalgebra.inclusion hT).toRingHom.toAlgebra
  have : IsScalarTower T D K := .of_algebraMap_eq fun _ => rfl
  have hcD : IsIntegral D c := hc.tower_top
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).1 inferInstance hcD
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers d) y
  obtain ⟨k, hk⟩ := s.2
  have h1 := congrArg (algebraMap D K) hs
  rw [map_mul, hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    ← hk] at h1
  refine ⟨k, a, ?_⟩
  rw [← h1, Algebra.smul_def, mul_comm]

end Denominators

section Birational

/-- **The lemma of Zariski for `R[x]`.** Let `m` be a maximal ideal of `R[x]` that lies over a maximal ideal of `R`. Then `R[x]/m` is a finite extension of the residue field of `R`, so there is a monic polynomial `f` over `R` with `f(x) ∈ m`. -/
theorem exists_monic_aeval_mem_of_isMaximal_comap {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (x : K) (m : Ideal (Algebra.adjoin R {x})) [m.IsMaximal]
    (hm : (m.comap (algebraMap R (Algebra.adjoin R {x}))).IsMaximal) :
    ∃ f : R[X], f.Monic ∧
      aeval (⟨x, Algebra.self_mem_adjoin_singleton R x⟩ : Algebra.adjoin R {x}) f ∈ m := by
  let S := Algebra.adjoin R {x}
  let xS : S := ⟨x, Algebra.self_mem_adjoin_singleton R x⟩
  let := Ideal.Quotient.field (m.comap (algebraMap R S))
  let := Ideal.Quotient.field m
  let k := R ⧸ m.comap (algebraMap R S)
  let L := S ⧸ m
  have : IsScalarTower R k L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType R L :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R m) (Ideal.Quotient.mkₐ_surjective R m)
  have : Algebra.FiniteType k L := Algebra.FiniteType.of_restrictScalars_finiteType R k L
  have : Module.Finite k L := finite_of_finite_type_of_isJacobsonRing k L
  obtain ⟨g, hg, hgx⟩ : IsIntegral k (Ideal.Quotient.mk m xS) :=
    IsIntegral.of_finite (R := k) (B := L) _
  have hl : g ∈ Polynomial.lifts (algebraMap R k) := (Polynomial.lifts_iff_set_range g).2
    (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective g)
  obtain ⟨f, hfg, -, hf⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hg
  refine ⟨f, hf, ?_⟩
  have h1 : Ideal.Quotient.mk m (aeval xS f) = aeval (Ideal.Quotient.mk m xS) f :=
    (aeval_algHom_apply (Ideal.Quotient.mkₐ R m) xS f).symm
  rw [← Ideal.Quotient.eq_zero_iff_mem, h1, ← aeval_map_algebraMap k, hfg, aeval_def]
  exact hgx

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The semilocal step** ([Stacks, Tag 0334], Step 5). Assume the local statement `NagataBirationalLocalN1 n`. Let `R` be a normal Nagata domain with field of fractions `K` and `n = 0` in `R`, let `x = r / d` in `K` with `d ≠ 0`, and let `M` be a submonoid of nonzero elements of `R[x]`. Assume that every maximal ideal of the localization `R[x]_M` comes from a maximal ideal of `R[x]` containing `x - a` for some `a ∈ R` with `x - a ≠ 0`. Then `R[x]_M` is N-1. Since `R[x] = R[x - a]`, the local statement shows that the localizations of `R[x]_M` at maximal ideals are N-1, and every element of `K` integral over `R[x]_M` has the form `b / d ^ k` up to a unit, so the local criterion applies. -/
theorem NagataBirationalLocalN1.module_finite_localization_of_forall_isMaximal {n : ℕ}
    (H : NagataBirationalLocalN1.{u} n) {R K : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {x : K}
    (hn : (n : R) = 0) (hR : IsNagataRing R) {r d : R} (hd : d ≠ 0)
    (hdx : algebraMap R K r = d • x) (M : Submonoid (Algebra.adjoin R {x}))
    (hM : M ≤ (Algebra.adjoin R {x})⁰)
    (hroot : ∀ (P : Ideal (Localization M)) [P.IsMaximal],
      (P.comap (algebraMap (Algebra.adjoin R {x}) (Localization M))).IsMaximal ∧
        ∃ a : R, x - algebraMap R K a ≠ 0 ∧
          (⟨x - algebraMap R K a, sub_mem (Algebra.self_mem_adjoin_singleton R x)
            (Subalgebra.algebraMap_mem _ a)⟩ : Algebra.adjoin R {x}) ∈
            P.comap (algebraMap (Algebra.adjoin R {x}) (Localization M))) :
    Module.Finite (Localization M)
      (integralClosure (Localization M) (FractionRing (Localization M))) := by
  classical
  have := hR.1
  let S := Algebra.adjoin R {x}
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have hdx' : algebraMap R K r = d ^ 1 • x := by rw [pow_one]; exact hdx
  have hSle : S ≤ Localization.subalgebra.ofField K (Submonoid.powers d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (mem_ofField_powers_of_algebraMap_eq hd hdx'))
  let B := Localization M
  let : Algebra S B := inferInstanceAs (Algebra S (Localization M))
  have : IsLocalization M B := inferInstanceAs (IsLocalization M (Localization M))
  have : IsDomain B := IsLocalization.isDomain_localization hM
  let := IsLocalization.localizationAlgebraOfSubmonoidLe B K M S⁰ hM
  have := IsLocalization.localization_isScalarTower_of_submonoid_le B K M S⁰ hM
  have : IsFractionRing B K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M B K
  have hNB : Module.Finite B (integralClosure B K) := by
    refine module_finite_integralClosure_of_forall_isMaximal_of_pow
      (d := algebraMap S B (algebraMap R S d)) ?_ (fun c hc => ?_) (fun P _ => ?_)
    · intro h
      apply hd
      have h' := IsLocalization.injective B hM (h.trans (algebraMap S B).map_zero.symm)
      have h'' := congrArg Subtype.val h'
      exact (map_eq_zero_iff _ (IsFractionRing.injective R K)).1 h''
    · obtain ⟨⟨t, ht⟩, htc⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M c hc
      obtain ⟨k, a, ha⟩ := exists_algebraMap_eq_pow_smul_of_isIntegral hd S hSle htc
      replace ha : algebraMap R K a = d ^ k • ((⟨t, ht⟩ : M) • c) := ha
      have hu := IsLocalization.map_units B (⟨t, ht⟩ : M)
      refine ⟨k, ↑hu.unit⁻¹ * algebraMap S B (algebraMap R S a), ?_⟩
      have hv : algebraMap B K ↑hu.unit⁻¹ * (t : K) = 1 := by
        rw [show (t : K) = algebraMap B K (algebraMap S B t) from
          IsScalarTower.algebraMap_apply S B K t, ← map_mul,
          show (↑hu.unit⁻¹ : B) * algebraMap S B t = 1 from hu.val_inv_mul, map_one]
      have h3 : ∀ z : R, algebraMap B K (algebraMap S B (algebraMap R S z)) = algebraMap R K z :=
        fun z => (IsScalarTower.algebraMap_apply S B K _).symm
      have e1 : (⟨t, ht⟩ : M) • c = (t : K) * c := by
        rw [Submonoid.smul_def, Algebra.smul_def]
        rfl
      have e2 : ∀ z : K, d ^ k • z = algebraMap R K d ^ k * z :=
        fun z => by rw [Algebra.smul_def, map_pow]
      have e3 : (algebraMap S B (algebraMap R S d)) ^ k • c = algebraMap R K d ^ k * c := by
        rw [Algebra.smul_def, map_pow, h3]
      rw [map_mul, h3, ha, e1, e2, e3]
      linear_combination (algebraMap R K d ^ k * c) * hv
    · let P' := P.comap (algebraMap S B)
      obtain ⟨hP'max, a, hy0, hyP⟩ := hroot P
      have hT : Algebra.adjoin R {x - algebraMap R K a} = S := by
        apply le_antisymm
        · exact Algebra.adjoin_le (Set.singleton_subset_iff.2
            (sub_mem (Algebra.self_mem_adjoin_singleton R x) (S.algebraMap_mem a)))
        · refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
          have h := add_mem (Algebra.self_mem_adjoin_singleton R (x - algebraMap R K a))
            ((Algebra.adjoin R {x - algebraMap R K a}).algebraMap_mem a)
          rwa [sub_add_cancel] at h
      have key : ∀ (y : K) (T : Subalgebra R K) (hT : Algebra.adjoin R {y} = T)
          (N : Ideal T) [N.IsMaximal], y ≠ 0 →
          (⟨y, hT ▸ Algebra.self_mem_adjoin_singleton R y⟩ : T) ∈ N →
          Module.Finite (Localization.AtPrime N)
            (integralClosure (Localization.AtPrime N) (FractionRing (Localization.AtPrime N))) := by
        rintro y T rfl N _ hy hyN
        exact H R K y hy hn hR N hyN
      have := hP'max
      have : IsDomain (Localization.AtPrime P') :=
        IsLocalization.isDomain_localization P'.primeCompl_le_nonZeroDivisors
      have : IsDomain (Localization.AtPrime P) :=
        IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
      have hP'N1 := key (x - algebraMap R K a) S hT P' hy0 hyP
      have : IsLocalization.AtPrime (Localization.AtPrime P) P' :=
        IsLocalization.isLocalization_atPrime_localization_atPrime M P
      exact module_finite_integralClosure_of_isLocalization_atPrime (A := S)
        (P := Localization.AtPrime P') (Q := Localization.AtPrime P) P' hP'N1
  exact module_finite_integralClosure_of_isFractionRing B K (FractionRing B) hNB

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The local case for a monic polynomial** ([Stacks, Tag 0334], Step 5). Assume the local statement `NagataBirationalLocalN1 n`. Let `R` be a normal Nagata domain with field of fractions `K` and `n = 0` in `R`, let `x ∈ K` be not integral over `R`, let `m` be a maximal ideal of `R[x]`, and let `f ∈ R[X]` be monic with `f(x) ∈ m` and split in a finite extension `K''` of `K`. Then `R[x]_m` is N-1. With `R''` the integral closure of `R` in `K''`, the ring `B = R''[x]_m` is finite over `R[x]_m`, and each maximal ideal of `B` lies over a maximal ideal of `R''[x]` over `m`, which contains `x - α` for a root `α ∈ R''` of `f`. So `B` is N-1 by the semilocal step, and N-1 descends along the finite injective map `R[x]_m → B`. -/
theorem NagataBirationalLocalN1.module_finite_of_monic_aeval_mem {n : ℕ}
    (H : NagataBirationalLocalN1.{u} n) {R K K'' : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [Field K'']
    [Algebra K K''] [FiniteDimensional K K''] [Algebra R K''] [IsScalarTower R K K''] {x : K}
    (hint : ¬IsIntegral R x) (hn : (n : R) = 0) (hR : IsNagataRing R)
    (m : Ideal (Algebra.adjoin R {x})) [m.IsMaximal] {f : R[X]} (hfm : f.Monic)
    (hfx : aeval (⟨x, Algebra.self_mem_adjoin_singleton R x⟩ : Algebra.adjoin R {x}) f ∈ m)
    (hsplit : Splits (f.map (algebraMap R K''))) :
    Module.Finite (Localization.AtPrime m)
      (integralClosure (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))) := by
  classical
  have := hR.1
  let S := Algebra.adjoin R {x}
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  let xS : S := ⟨x, Algebra.self_mem_adjoin_singleton R x⟩
  -- The integral closure `R''` of `R` in `K''`.
  obtain ⟨r, d, hd, hrd⟩ := IsFractionRing.div_surjective (A := R) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hne : algebraMap R K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hd0
  have hdx : algebraMap R K r = d • x := by
    rw [← hrd, Algebra.smul_def]
    field_simp
  let R'' := integralClosure R K''
  have : Module.Finite R R'' :=
    (IsNagataRing.isJapanese_of_finite (R := R) (D := R) hR).module_finite_integralClosure (K := K)
  have : IsFractionRing R'' K'' := integralClosure.isFractionRing_of_finite_extension K K''
  have : IsIntegrallyClosed R'' := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have hR'' : IsNagataRing R'' := IsNagataRing.of_finite hR
  have hn'' : (n : R'') = 0 := by rw [← map_natCast (algebraMap R R''), hn, map_zero]
  have := hR''.1
  have hinjK'' : Function.Injective (algebraMap R K'') := by
    rw [IsScalarTower.algebraMap_eq R K K'']
    exact (algebraMap K K'').injective.comp (IsFractionRing.injective R K)
  have hd'' : algebraMap R R'' d ≠ 0 := by
    intro h
    apply hd0
    apply hinjK''
    rw [map_zero]
    exact congrArg Subtype.val h
  -- Step (iii): the ring `S'' = R''[x]`, finite over `S = R[x]`.
  let x'' : K'' := algebraMap K K'' x
  let S'' := Algebra.adjoin R'' {x''}
  have : IsNoetherianRing S'' := Algebra.FiniteType.isNoetherianRing R'' S''
  have hle : S ≤ ((S''.restrictScalars R).comap (IsScalarTower.toAlgHom R K K'')) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (Algebra.self_mem_adjoin_singleton R'' x''))
  let φ : S →+* S'' := ((algebraMap K K'').comp S.val.toRingHom).codRestrict S''
    fun s => hle s.2
  let : Algebra S S'' := φ.toAlgebra
  have hφinj : Function.Injective (algebraMap S S'') := fun a b h =>
    Subtype.ext ((algebraMap K K'').injective (congrArg Subtype.val h))
  have : IsScalarTower S S'' K'' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R S K'' := .of_algebraMap_eq fun r => IsScalarTower.algebraMap_apply R K K'' r
  have : Module.Finite S S'' := by
    obtain ⟨S0, hS0⟩ := Module.Finite.fg_top (R := R) (M := R'')
    let A := Algebra.adjoin S (Subtype.val '' (S0 : Set R''))
    have hA : (Subalgebra.toSubmodule A).FG := by
      refine fg_adjoin_of_finite (S0.finite_toSet.image _) ?_
      rintro _ ⟨s, -, rfl⟩
      exact (show IsIntegral R (s : K'') from s.2).tower_top
    have hR''A : ∀ t : R'', (t : K'') ∈ A := by
      intro t
      have ht : t ∈ Submodule.span R (S0 : Set R'') := hS0 ▸ Submodule.mem_top
      induction ht using Submodule.span_induction with
      | mem z hz => exact Algebra.subset_adjoin ⟨z, hz, rfl⟩
      | zero => exact zero_mem A
      | add _ _ _ _ h1 h2 => exact add_mem h1 h2
      | smul c z _ hz =>
        rw [Subalgebra.coe_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply R S K'']
        exact mul_mem (A.algebraMap_mem _) hz
    have hTA : ∀ t : S'', (t : K'') ∈ A := by
      rintro ⟨t, ht⟩
      exact Algebra.adjoin_induction (p := fun z _ => z ∈ A)
        (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact A.algebraMap_mem xS)
        (fun r => hR''A r) (fun _ _ _ _ h1 h2 => add_mem h1 h2)
        (fun _ _ _ _ h1 h2 => mul_mem h1 h2) ht
    let N := Subalgebra.toSubmodule A
    have : IsNoetherian S N := isNoetherian_of_fg_of_noetherian N hA
    let g : S'' →ₗ[S] N :=
      { toFun := fun t => ⟨t, hTA t⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun s t => Subtype.ext <| by
          change ((s • t : S'') : K'') = s • (t : K'')
          rw [Algebra.smul_def s t, Subalgebra.smul_def, Algebra.smul_def]
          rfl }
    exact Module.Finite.of_injective g fun a b h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
  have : Algebra.IsIntegral S S'' := inferInstance
  have hdx'' : algebraMap R'' K'' (algebraMap R R'' r) = algebraMap R R'' d • x'' := by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R K K'' r, IsScalarTower.algebraMap_apply R K K'' d, hdx,
      Algebra.smul_def, map_mul]
  -- Step (iv): the semilocal ring `B = S''_m`.
  let MB := Algebra.algebraMapSubmonoid S'' m.primeCompl
  have hMB : MB ≤ S''⁰ := by
    rintro _ ⟨s, hs, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => hs ?_
    rw [hφinj (h0.trans (map_zero _).symm)]
    exact zero_mem m
  let B := Localization MB
  let : Algebra S'' B := inferInstanceAs (Algebra S'' (Localization MB))
  have : IsLocalization MB B := inferInstanceAs (IsLocalization MB (Localization MB))
  have : IsDomain B := IsLocalization.isDomain_localization hMB
  have : Module.Finite (Localization.AtPrime m) B :=
    Module.Finite.of_isLocalization S S'' m.primeCompl
  have : Algebra.IsIntegral (Localization.AtPrime m) B := inferInstance
  have hinjB : Function.Injective (algebraMap (Localization.AtPrime m) B) := by
    have : IsLocalization (m.primeCompl.map (algebraMap S S'')) B := Localization.isLocalization
    exact IsLocalization.map_injective_of_injective m.primeCompl (Localization.AtPrime m) B hφinj
  -- The roots of `f` lie in `R''`.
  have hroots : ∀ α ∈ (f.map (algebraMap R K'')).roots, α ∈ R'' := fun α hα => by
    change IsIntegral R α
    exact ⟨f, hfm, by rw [eval₂_eq_eval_map]; exact isRoot_of_mem_roots hα⟩
  have hsub : ∀ α, α ∈ R'' → x'' - α ∈ S'' := fun α hα =>
    sub_mem (Algebra.self_mem_adjoin_singleton R'' x'') (S''.algebraMap_mem (⟨α, hα⟩ : R''))
  let rts : Multiset S'' := (f.map (algebraMap R K'')).roots.pmap (fun α hα => ⟨x'' - α, hsub α hα⟩) hroots
  have hprod : algebraMap S S'' (aeval xS f) = rts.prod := by
    apply Subtype.ext
    have h1 : (rts.map Subtype.val) = (f.map (algebraMap R K'')).roots.map (fun α => x'' - α) := by
      rw [Multiset.map_pmap]
      exact Multiset.pmap_eq_map _ _ _ _
    have h2 : ((rts.prod : S'') : K'') = (rts.map Subtype.val).prod :=
      map_multiset_prod S''.val rts
    rw [h2, h1, ← hsplit.eval_eq_prod_roots_of_monic (hfm.map _) x'', eval_map_algebraMap]
    change algebraMap K K'' ((aeval xS f : S) : K) = _
    rw [aeval_subalgebra_coe, ← aeval_algebraMap_apply]
  -- Each maximal ideal of `B` contains `x - α` for a root `α` of `f`.
  have hNB := NagataBirationalLocalN1.module_finite_localization_of_forall_isMaximal H hn'' hR''
    hd'' hdx'' MB hMB fun M _ => by
      let M' := M.comap (algebraMap S'' B)
      have hMm : (M.comap (algebraMap (Localization.AtPrime m) B)).IsMaximal :=
        Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Localization.AtPrime m) (S := B) M
      have h1 : M.comap (algebraMap (Localization.AtPrime m) B) = IsLocalRing.maximalIdeal _ :=
        IsLocalRing.eq_maximalIdeal hMm
      have hM'm : M'.comap (algebraMap S S'') = m := by
        change Ideal.comap _ (Ideal.comap _ M) = m
        rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq S S'' B,
          IsScalarTower.algebraMap_eq S (Localization.AtPrime m) B, ← Ideal.comap_comap, h1]
        exact Localization.AtPrime.under_maximalIdeal
      have : M'.IsPrime := Ideal.comap_isPrime _ M
      have hM'max : M'.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := S) M'
        (by change (M'.comap (algebraMap S S'')).IsMaximal; rw [hM'm]; infer_instance)
      have hprodM : rts.prod ∈ M' := by
        rw [← hprod, ← Ideal.mem_comap, hM'm]
        exact hfx
      obtain ⟨y, hy, hyM⟩ :=
        (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem hM'max.isPrime rts).1 hprodM
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_pmap.1 hy
      have hα' : α ∈ R'' := hroots α hα
      have hy0 : x'' - α ≠ 0 := by
        intro h0
        apply hint
        have hx'' : IsIntegral R x'' := by rw [sub_eq_zero.1 h0]; exact hα'
        exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K K'')
          (algebraMap K K'').injective).1 hx''
      exact ⟨hM'max, ⟨α, hα'⟩, hy0, hyM⟩
  exact module_finite_integralClosure_fractionRing_of_finite (S := Localization MB) hinjB hNB

set_option maxHeartbeats 400000 in
/-- **The local case over a maximal ideal of the base** ([Stacks, Tag 0334], Step 5). Assume the local statement `NagataBirationalLocalN1 n`. Let `R` be a normal Nagata domain with field of fractions `K` and `n = 0` in `R`, let `x ∈ K` and let `m` be a maximal ideal of `R[x]` lying over a maximal ideal of `R`. Then `R[x]_m` is N-1. If `x` is integral over `R`, then `R[x]` is normal. Otherwise there is a monic `f ∈ R[X]` with `f(x) ∈ m`, by the lemma of Zariski. With `R''` the integral closure of `R` in a splitting field `K''` of `f`, the ring `B = R''[x]_m` is finite over `R[x]_m`, and its localizations at maximal ideals are localizations of `R''[x] = R''[x - α]` at maximal ideals containing `x - α` for a root `α` of `f`. -/
theorem NagataBirationalLocalN1.module_finite_of_isMaximal_comap {n : ℕ}
    (H : NagataBirationalLocalN1.{u} n) {R K : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] (x : K)
    (hn : (n : R) = 0) (hR : IsNagataRing R) (m : Ideal (Algebra.adjoin R {x})) [m.IsMaximal]
    (hm : (m.comap (algebraMap R (Algebra.adjoin R {x}))).IsMaximal) :
    Module.Finite (Localization.AtPrime m)
      (integralClosure (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))) := by
  classical
  have := hR.1
  let S := Algebra.adjoin R {x}
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  by_cases hint : IsIntegral R x
  · have : IsIntegrallyClosed S := isIntegrallyClosed_adjoin_of_isIntegral hint
    have : IsIntegrallyClosed (Localization.AtPrime m) :=
      isIntegrallyClosed_of_isLocalization _ m.primeCompl m.primeCompl_le_nonZeroDivisors
    exact module_finite_integralClosure_of_isIntegrallyClosed _
  -- The lemma of Zariski gives a monic `f` with `f(x) ∈ m`; it splits in a splitting field.
  obtain ⟨f, hfm, hfx⟩ := exists_monic_aeval_mem_of_isMaximal_comap x m hm
  have hsplit := SplittingField.splits (f.map (algebraMap R K))
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hsplit
  exact H.module_finite_of_monic_aeval_mem hint hn hR m hfm hfx hsplit

/-- **The local case** ([Stacks, Tag 0334], Step 5). Assume the local statement `NagataBirationalLocalN1 n`. Let `R` be a normal Nagata domain with field of fractions `K` and `n = 0` in `R`, let `x ∈ K` and let `m` be a maximal ideal of `R[x]`. Then `R[x]_m` is N-1. With `p` the prime ideal of `R` under `m`, the ring `R_p[x]` is a localization of `R[x]`, and a maximal ideal of it over `m` lies over the maximal ideal of `R_p`. -/
theorem NagataBirationalLocalN1.module_finite_localization {n : ℕ}
    (H : NagataBirationalLocalN1.{u} n) {R K : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] (x : K)
    (hn : (n : R) = 0) (hR : IsNagataRing R) (m : Ideal (Algebra.adjoin R {x})) [m.IsMaximal] :
    Module.Finite (Localization.AtPrime m)
      (integralClosure (Localization.AtPrime m) (FractionRing (Localization.AtPrime m))) := by
  classical
  have := hR.1
  let S := Algebra.adjoin R {x}
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  let p := m.comap (algebraMap R S)
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  let R₁ := Localization.AtPrime p
  have hM : p.primeCompl ≤ R⁰ := Ideal.primeCompl_le_nonZeroDivisors p
  let := IsLocalization.localizationAlgebraOfSubmonoidLe R₁ K p.primeCompl R⁰ hM
  have := IsLocalization.localization_isScalarTower_of_submonoid_le R₁ K p.primeCompl R⁰ hM
  have : IsFractionRing R₁ K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl R₁ K
  have : IsIntegrallyClosed R₁ := isIntegrallyClosed_of_isLocalization R₁ p.primeCompl hM
  have hR₁ : IsNagataRing R₁ := IsNagataRing.of_isLocalization p.primeCompl hR
  have hn₁ : (n : R₁) = 0 := by rw [← map_natCast (algebraMap R R₁), hn, map_zero]
  let S₁ := Algebra.adjoin R₁ {x}
  have hle : ∀ s : S, (s : K) ∈ S₁ := fun s => by
    have h : S ≤ S₁.restrictScalars R :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (Algebra.self_mem_adjoin_singleton R₁ x))
    exact h s.2
  let ψ : S →+* S₁ := S.val.toRingHom.codRestrict S₁ hle
  let : Algebra S S₁ := ψ.toAlgebra
  have hψ : Function.Injective (algebraMap S S₁) := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  have hRS₁ : ∀ r : R, algebraMap S S₁ (algebraMap R S r) = algebraMap R₁ S₁ (algebraMap R R₁ r) :=
    fun r => Subtype.ext (IsScalarTower.algebraMap_apply R R₁ K r)
  have hp1 : (1 : R) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  -- `S₁ = R_p[x]` is the localization of `S` at the image of `R \ p`.
  have hsurj : ∀ z : K, z ∈ S₁ → ∃ (a : S) (s : R), s ∉ p ∧ z * algebraMap R K s = (a : K) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact ⟨⟨x, Algebra.self_mem_adjoin_singleton R x⟩, 1, hp1, by rw [map_one, mul_one]⟩
    | algebraMap r₁ =>
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj p.primeCompl r₁
      refine ⟨algebraMap R S a, s, s.2, ?_⟩
      have h := congrArg (algebraMap R₁ K) hs
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
      exact h
    | add y z _ _ hy hz =>
      obtain ⟨a, s, hs, ha⟩ := hy
      obtain ⟨b, t, ht, hb⟩ := hz
      refine ⟨a * algebraMap R S t + b * algebraMap R S s, s * t,
        fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
      change (y + z) * algebraMap R K (s * t) =
        (a : K) * algebraMap R K t + (b : K) * algebraMap R K s
      rw [← ha, ← hb, map_mul]
      ring
    | mul y z _ _ hy hz =>
      obtain ⟨a, s, hs, ha⟩ := hy
      obtain ⟨b, t, ht, hb⟩ := hz
      refine ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
      change (y * z) * algebraMap R K (s * t) = (a : K) * (b : K)
      rw [← ha, ← hb, map_mul]
      ring
  let M₁ := Algebra.algebraMapSubmonoid S p.primeCompl
  have : IsLocalization M₁ S₁ := by
    refine (isLocalization_iff M₁ S₁).2 ⟨?_, fun z => ?_, fun {a b} h => ⟨1, by rw [hψ h]⟩⟩
    · rintro ⟨_, r, hr, rfl⟩
      show IsUnit (algebraMap S S₁ (algebraMap R S r))
      rw [hRS₁]
      exact (IsLocalization.map_units R₁ (⟨r, hr⟩ : p.primeCompl)).map _
    · obtain ⟨a, s, hs, h⟩ := hsurj z z.2
      exact ⟨(a, ⟨algebraMap R S s, s, hs, rfl⟩), Subtype.ext h⟩
  -- A maximal ideal `m₁` of `S₁` over `m`; it lies over the maximal ideal of `R_p`.
  have hdisj : Disjoint (M₁ : Set S) (m : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hrm
    exact hr hrm
  have hmap := IsLocalization.isPrime_of_isPrime_disjoint M₁ S₁ m inferInstance hdisj
  obtain ⟨m₁, hm₁max, hm₁le⟩ := Ideal.exists_le_maximal _ hmap.ne_top
  have hm₁ : m₁.comap (algebraMap S S₁) = m :=
    (‹m.IsMaximal›.eq_of_le (Ideal.comap_ne_top _ hm₁max.ne_top)
      (Ideal.map_le_iff_le_comap.1 hm₁le)).symm
  have h1 : (m₁.comap (algebraMap R₁ S₁)).comap (algebraMap R R₁) = p := by
    rw [Ideal.comap_comap]
    have : (algebraMap R₁ S₁).comp (algebraMap R R₁) = (algebraMap S S₁).comp (algebraMap R S) :=
      RingHom.ext fun r => (hRS₁ r).symm
    rw [this, ← Ideal.comap_comap, hm₁]
  have h2 : m₁.comap (algebraMap R₁ S₁) = IsLocalRing.maximalIdeal R₁ := by
    refine (IsLocalization.map_under p.primeCompl R₁ (m₁.comap (algebraMap R₁ S₁))).symm.trans ?_
    change Ideal.map (algebraMap R R₁) ((m₁.comap (algebraMap R₁ S₁)).comap (algebraMap R R₁)) = _
    rw [h1]
    exact Localization.AtPrime.map_eq_maximalIdeal
  have hm₁R₁ : (m₁.comap (algebraMap R₁ S₁)).IsMaximal := by
    rw [h2]
    exact IsLocalRing.maximalIdeal.isMaximal R₁
  have hN := H.module_finite_of_isMaximal_comap x hn₁ hR₁ m₁ hm₁R₁
  have : IsLocalization.AtPrime (Localization.AtPrime m₁) m := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M₁
      (Localization.AtPrime m₁) m₁
    have e : m.primeCompl = (m₁.comap (algebraMap S S₁)).primeCompl := by
      ext a
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hm₁]
    change IsLocalization m.primeCompl _
    rw [e]
    exact this
  exact module_finite_integralClosure_of_isLocalization_atPrime m hN

/-- **The birational case from the local case** ([Stacks, Tag 0334], Step 5). The local statement `NagataBirationalLocalN1 n` implies the birational case `NagataBirationalN1 n`. Write `x = r / d`. Every element of `K` integral over `R[x]` has the form `a / d ^ k`, and `R[x]_m` is N-1 for every maximal ideal `m`, so the local criterion for N-1 applies. -/
theorem NagataBirationalLocalN1.nagataBirationalN1 {n : ℕ} (H : NagataBirationalLocalN1.{u} n) :
    NagataBirationalN1.{u} n := by
  intro R K _ _ _ _ _ _ x hn hR
  have := hR.1
  have : IsNoetherianRing (Algebra.adjoin R {x}) := Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨r, d, hd, hrd⟩ := IsFractionRing.div_surjective (A := R) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hne : algebraMap R K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hd0
  have hdx : algebraMap R K r = d ^ 1 • x := by
    rw [pow_one, ← hrd, Algebra.smul_def]
    field_simp
  have hle : Algebra.adjoin R {x} ≤ Localization.subalgebra.ofField K (Submonoid.powers d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd0) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (mem_ofField_powers_of_algebraMap_eq hd0 hdx))
  refine module_finite_integralClosure_of_forall_isMaximal_of_pow
    (d := algebraMap R (Algebra.adjoin R {x}) d) ?_ (fun c hc => ?_)
    (fun m _ => H.module_finite_localization x hn hR m)
  · intro h
    apply hd0
    apply IsFractionRing.injective R K
    rw [map_zero]
    exact congrArg Subtype.val h
  · obtain ⟨k, a, ha⟩ := exists_algebraMap_eq_pow_smul_of_isIntegral hd0 _ hle hc
    refine ⟨k, algebraMap R _ a, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, ha, ← map_pow, algebraMap_smul]

/-- **The birational case of the theorem of Nagata from complete local rings** ([Stacks, Tag 0334], Step 5). If complete local rings with `n = 0` are Nagata, then `NagataBirationalN1 n` holds. -/
theorem NagataBirationalN1.of_completeLocalNagata {n : ℕ} (h : CompleteLocalNagataOf.{u} n) :
    NagataBirationalN1.{u} n :=
  NagataBirationalLocalN1.nagataBirationalN1 fun _ _ _ _ _ _ _ _ _ hx hn hR m _ hxm =>
    module_finite_integralClosure_localization_adjoin h hx hn hR m hxm

end Birational

end Singularity.Algebra
