/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenMacaulayFormula
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Cohen-Macaulay rings are universally catenary

This file proves Volume 1, Theorem 5.2.5 of the handbook: a Cohen-Macaulay ring is universally catenary ([Mat, Theorem 17.9]).

A Noetherian local ring `R` is Cohen-Macaulay if `depth R = dim R`. Here the depth is the depth `IsLocalRing.depth` of Mathlib. A Noetherian ring `A` is Cohen-Macaulay if each local ring `A_p` at a prime `p` is a Cohen-Macaulay local ring.

The proof has four parts.

* A Noetherian local ring `R` is Cohen-Macaulay if and only if the maximal ideal contains an `R`-regular sequence of length `dim R`. The file `Singularity/Algebra/RegularSequenceLength.lean` shows that each maximal regular sequence in the maximal ideal has length `depth R`.
* A Cohen-Macaulay local ring satisfies `ht P + dim R/P = dim R` for each prime `P` (`Singularity/Algebra/CohenMacaulayFormula.lean`). So a Cohen-Macaulay ring is catenary (`Singularity/Algebra/CohenMacaulayCatenary.lean`).
* Let `R` be a Cohen-Macaulay local ring and let `p` be a prime of `R` ([Mat, Theorem 17.3 (iii)]). Then `p` contains an `R`-regular sequence of length `ht p`. The proof is by induction on the length. Let `x_1, ..., x_k` be an `R`-regular sequence in `p` with `k < ht p`, and put `M = R/(x_1, ..., x_k)`. Extend the sequence to a maximal `R`-regular sequence of length `dim R`. Then the rest of it is an `M`-regular sequence of length `dim R - k`. So `dim R/q ≥ dim R - k` for each associated prime `q` of `M`, and the dimension formula gives `ht q ≤ k < ht p`. Thus `p` is in no associated prime of `M`, and prime avoidance gives an `M`-regular element of `p`. The images of the sequence in `R_p` form a regular sequence of length `ht p = dim R_p`. So `R_p` is Cohen-Macaulay.
* Let `A` be a Cohen-Macaulay ring and let `P` be a prime of `A[X]` over the prime `p` of `A` ([Mat, Theorem 17.7]). Put `R = A_p` and `S = A[X]_P`. Then `S` is flat over `R`. A regular sequence `x_1, ..., x_n` of `R` with `n = dim R = ht p` maps to a regular sequence of `S`. If `P = pA[X]`, then `ht P ≤ ht p`, and this sequence has length at least `dim S`. Otherwise `P` contains a polynomial `f` of degree at most `m` such that the coefficient `c` of `X^m` is not in `p`. Let `I` be the contraction of `(x_1, ..., x_n)` to `A`. If `f g` is in `I[X]`, then `c^N g` is in `I[X]` for some `N`. Since `c` is not in `P`, the image of `f` is regular on `S/(x_1, ..., x_n)S`. Also `ht P ≤ ht p + 1`. So `S` has a regular sequence of length at least `dim S` in the maximal ideal, and `S` is Cohen-Macaulay.

By induction on `n`, the ring `A[X_1, ..., X_n]` is Cohen-Macaulay, so it is catenary. Thus `A` is universally catenary.

## Main results

* `Singularity.Algebra.IsCohenMacaulayLocalRing`: a Noetherian local ring `R` with `depth R = dim R`.
* `Singularity.Algebra.IsCohenMacaulayRing`: a Noetherian ring whose local rings at primes are Cohen-Macaulay local rings.
* `Singularity.Algebra.IsCohenMacaulayLocalRing.of_isWeaklyRegular`, `Singularity.Algebra.IsCohenMacaulayLocalRing.exists_isRegular`: a Noetherian local ring `R` is Cohen-Macaulay if and only if the maximal ideal contains an `R`-regular sequence of length `dim R`.
* `Singularity.Algebra.IsRegularLocalRing.isCohenMacaulayLocalRing`, `Singularity.Algebra.IsRegularRing.isCohenMacaulayRing`: a regular ring is Cohen-Macaulay ([Mat, Theorem 17.8]).
* `Singularity.Algebra.IsCohenMacaulayLocalRing.of_ringEquiv`, `Singularity.Algebra.IsCohenMacaulayRing.of_ringEquiv`: the properties are invariant under ring isomorphisms.
* `Singularity.Algebra.IsCohenMacaulayLocalRing.exists_isWeaklyRegular_of_le_height`: a prime `p` of a Cohen-Macaulay local ring contains a regular sequence of length `ht p`.
* `Singularity.Algebra.IsCohenMacaulayLocalRing.localization`, `Singularity.Algebra.IsCohenMacaulayLocalRing.isCohenMacaulayRing`: a localization of a Cohen-Macaulay local ring at a prime is Cohen-Macaulay ([Mat, Theorem 17.3 (iii)]).
* `Singularity.Algebra.IsCohenMacaulayRing.of_isMaximal`: a Noetherian ring is Cohen-Macaulay if its local rings at maximal ideals are Cohen-Macaulay.
* `Singularity.Algebra.IsCohenMacaulayLocalRing.of_isCohenMacaulayRing`: a local ring that is a Cohen-Macaulay ring is a Cohen-Macaulay local ring.
* `Singularity.Algebra.IsCohenMacaulayLocalRing.hasHeightDimFormula`, `Singularity.Algebra.IsCohenMacaulayRing.isCatenary`: a Cohen-Macaulay ring is catenary.
* `Singularity.Algebra.isCohenMacaulayRing_polynomial`, `Singularity.Algebra.isCohenMacaulayRing_mvPolynomial`: polynomial rings over a Cohen-Macaulay ring are Cohen-Macaulay ([Mat, Theorem 17.7]).
* `Singularity.Algebra.IsCohenMacaulayRing.isUniversallyCatenary`: a Cohen-Macaulay ring is universally catenary (Volume 1, Theorem 5.2.5 of the handbook).

## References

* [Mat] H. Matsumura, Commutative Ring Theory, Section 17.
-/

universe u

open IsLocalRing RingTheory.Sequence Polynomial

namespace Singularity.Algebra

/-! ### Definitions -/

/-- A Noetherian local ring `R` is a Cohen-Macaulay local ring if `depth R = dim R`. -/
class IsCohenMacaulayLocalRing (R : Type u) [CommRing R] : Prop extends
    IsLocalRing R, IsNoetherianRing R where
  depth_eq : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R

/-- A Noetherian ring `R` is a Cohen-Macaulay ring if the local ring `R_p` is a Cohen-Macaulay local ring for each prime `p`. -/
class IsCohenMacaulayRing (R : Type u) [CommRing R] : Prop extends IsNoetherianRing R where
  isCohenMacaulayLocalRing_localization (p : Ideal R) [p.IsPrime] :
    IsCohenMacaulayLocalRing (Localization.AtPrime p)

attribute [instance low] IsCohenMacaulayRing.isCohenMacaulayLocalRing_localization

variable {R : Type u} [CommRing R]

/-! ### Regular sequences of length `dim R` -/

/-- Let `R` be a Noetherian local ring. If the maximal ideal contains an `R`-regular sequence of length at least `dim R`, then `R` is a Cohen-Macaulay local ring. -/
theorem IsCohenMacaulayLocalRing.of_isWeaklyRegular [IsLocalRing R] [IsNoetherianRing R]
    (rs : List R) (reg : IsWeaklyRegular R rs) (mem : ∀ r ∈ rs, r ∈ maximalIdeal R)
    (hlen : ringKrullDim R ≤ rs.length) : IsCohenMacaulayLocalRing R := by
  have hreg : IsRegular R rs := IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R mem reg
  refine ⟨le_antisymm ?_ (hlen.trans ?_)⟩
  · exact (depth_le_supportDim (ModuleCat.of R R)).trans (Module.supportDim_self_eq_ringKrullDim (R := R)).le
  · have h : (rs.length : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of R R) := by
      rw [IsLocalRing.depth_eq_sSup_length_isRegular]
      exact le_sSup ⟨rs, hreg, mem, rfl⟩
    exact_mod_cast h

/-- The maximal ideal of a Cohen-Macaulay local ring `R` contains an `R`-regular sequence of length `dim R`. -/
theorem IsCohenMacaulayLocalRing.exists_isRegular [IsCohenMacaulayLocalRing R] :
    ∃ rs : List R, IsRegular R rs ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
      (rs.length : WithBot ℕ∞) = ringKrullDim R := by
  obtain ⟨rs, hreg, hmem, hmax⟩ := exists_isRegular_append_maximal (ModuleCat.of R R) []
    (IsRegular.nil R R) (by simp)
  rw [List.nil_append] at hreg hmem hmax
  refine ⟨rs, hreg, hmem, ?_⟩
  rw [← IsCohenMacaulayLocalRing.depth_eq,
    depth_eq_length_of_isRegular_of_maximal (ModuleCat.of R R) rs hreg hmem hmax]
  rfl

/-! ### Regular rings -/

/-- A regular local ring is a Cohen-Macaulay local ring ([Mat, Theorem 17.8]). -/
instance (priority := 100) IsRegularLocalRing.isCohenMacaulayLocalRing [IsRegularLocalRing R] :
    IsCohenMacaulayLocalRing R :=
  ⟨depth_eq_ringKrullDim_of_isRegularLocalRing R⟩

/-- A regular ring is a Cohen-Macaulay ring. -/
instance (priority := 100) IsRegularRing.isCohenMacaulayRing [IsRegularRing R] :
    IsCohenMacaulayRing R :=
  ⟨fun _ _ => inferInstance⟩

/-! ### Ring isomorphisms -/

/-- Let `e : R ≃+* R'` be a ring isomorphism. If `R` is a Cohen-Macaulay local ring, then `R'` is a Cohen-Macaulay local ring. -/
theorem IsCohenMacaulayLocalRing.of_ringEquiv [IsCohenMacaulayLocalRing R] {R' : Type u}
    [CommRing R'] (e : R ≃+* R') : IsCohenMacaulayLocalRing R' := by
  have := e.isLocalRing
  have := isNoetherianRing_of_ringEquiv R e
  obtain ⟨rs, hreg, hmem, hlen⟩ := IsCohenMacaulayLocalRing.exists_isRegular (R := R)
  refine IsCohenMacaulayLocalRing.of_isWeaklyRegular (rs.map e) ?_ (fun r hr => ?_) ?_
  · exact (e.toAddEquiv.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr fun r _ x => map_mul e r x))).mp hreg.toIsWeaklyRegular
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rw [← map_ringEquiv_maximalIdeal e]
    exact Ideal.mem_map_of_mem e (hmem s hs)
  · rw [List.length_map, hlen, ringKrullDim_eq_of_ringEquiv e]

/-- Let `e : R ≃+* R'` be a ring isomorphism. If `R` is a Cohen-Macaulay ring, then `R'` is a Cohen-Macaulay ring. -/
theorem IsCohenMacaulayRing.of_ringEquiv [IsCohenMacaulayRing R] {R' : Type u} [CommRing R']
    (e : R ≃+* R') : IsCohenMacaulayRing R' := by
  have := isNoetherianRing_of_ringEquiv R e
  refine ⟨fun p _ => ?_⟩
  exact IsCohenMacaulayLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (p.comap e)) (Localization.AtPrime p) e (e.map_primeCompl_comap_eq p))

/-! ### The dimension formula and catenarity -/

/-- A Cohen-Macaulay local ring `R` satisfies `ht P + dim R/P = dim R` for each prime `P` ([Mat, Theorem 17.4 (ii)]). -/
theorem IsCohenMacaulayLocalRing.hasHeightDimFormula [IsCohenMacaulayLocalRing R] :
    HasHeightDimFormula R :=
  hasHeightDimFormula_of_depth_eq IsCohenMacaulayLocalRing.depth_eq

/-- A Cohen-Macaulay ring is catenary ([Mat, Theorem 17.9]). -/
theorem IsCohenMacaulayRing.isCatenary (A : Type u) [CommRing A] [IsCohenMacaulayRing A] :
    IsCatenary A :=
  isCatenary_of_hasHeightDimFormula fun _ => IsCohenMacaulayLocalRing.hasHeightDimFormula

/-! ### Localization -/

/-- Let `R` be a Cohen-Macaulay local ring and let `p` be a prime of `R`. Then for each `k ≤ ht p`, the ideal `p` contains an `R`-regular sequence of length `k`. -/
theorem IsCohenMacaulayLocalRing.exists_isWeaklyRegular_of_le_height [IsCohenMacaulayLocalRing R]
    (p : Ideal R) [p.IsPrime] (k : ℕ) (hk : (k : ℕ∞) ≤ p.height) :
    ∃ rs : List R, IsWeaklyRegular R rs ∧ (∀ r ∈ rs, r ∈ p) ∧ rs.length = k := by
  induction k with
  | zero => exact ⟨[], IsWeaklyRegular.nil R R, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨rs, hw, hmem, hlen⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ k) hk)
    have hmemm : ∀ r ∈ rs, r ∈ maximalIdeal R :=
      fun r hr => le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) (hmem r hr)
    have hreg : IsRegular R rs := IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R hmemm hw
    -- Extend `rs` to a maximal regular sequence `rs ++ rs'`.
    obtain ⟨rs', hreg', hmem', hmax'⟩ :=
      exists_isRegular_append_maximal (ModuleCat.of R R) rs hreg hmemm
    have hdepth := depth_eq_length_of_isRegular_of_maximal (ModuleCat.of R R) (rs ++ rs') hreg'
      hmem' hmax'
    have hd : ringKrullDim R = ((k + rs'.length : ℕ) : WithBot ℕ∞) := by
      rw [← IsCohenMacaulayLocalRing.depth_eq, hdepth, List.length_append, hlen]
      rfl
    -- The sequence `rs'` is regular on `M = R/(rs)`.
    have : Nontrivial (R ⧸ (Ideal.ofList rs • ⊤ : Submodule R R)) :=
      hreg.quot_ofList_smul_nontrivial ⊤
    have hregM : IsRegular (R ⧸ (Ideal.ofList rs • ⊤ : Submodule R R)) rs' := by
      refine IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _
        (fun r hr => hmem' r (List.mem_append_right _ hr)) ?_
      exact ((isWeaklyRegular_append_iff R rs rs').mp hreg'.toIsWeaklyRegular).2
    -- The ideal `p` is in no associated prime of `M`.
    have hnot : ∀ q ∈ associatedPrimes R (R ⧸ (Ideal.ofList rs • ⊤ : Submodule R R)),
        ¬ p ≤ q := by
      intro q hq hpq
      have hqp : IsAssociatedPrime q (R ⧸ (Ideal.ofList rs • ⊤ : Submodule R R)) := hq
      have hqprime := hqp.isPrime
      have h1 := length_le_ringKrullDim_quotient_of_isRegular rs' hregM
        (fun r hr => hmem' r (List.mem_append_right _ hr)) hqp
      have h2 := IsCohenMacaulayLocalRing.hasHeightDimFormula (R := R) q hqprime
      have h3 : ((q.height + rs'.length : ℕ∞) : WithBot ℕ∞) ≤
          ((k + rs'.length : ℕ) : WithBot ℕ∞) := by
        rw [← hd, ← h2, WithBot.coe_add]
        gcongr
        exact_mod_cast h1
      have h4 : q.height + rs'.length ≤ ((k + rs'.length : ℕ) : ℕ∞) := by exact_mod_cast h3
      have h5 : p.height ≤ q.height := Ideal.height_mono hpq
      have h6 : ((k + 1 + rs'.length : ℕ) : ℕ∞) ≤ ((k + rs'.length : ℕ) : ℕ∞) := by
        calc ((k + 1 + rs'.length : ℕ) : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) + rs'.length := by
              push_cast; rfl
          _ ≤ q.height + rs'.length := by gcongr; exact hk.trans h5
          _ ≤ _ := h4
      have h7 : k + 1 + rs'.length ≤ k + rs'.length := by exact_mod_cast h6
      omega
    -- Prime avoidance gives an `M`-regular element of `p`.
    have hex : ∃ x ∈ p, IsSMulRegular (R ⧸ (Ideal.ofList rs • ⊤ : Submodule R R)) x := by
      by_contra! hcon
      have hsub : (p : Set R) ⊆
          ⋃ q ∈ associatedPrimes R (R ⧸ (Ideal.ofList rs • ⊤ : Submodule R R)), (q : Set R) := by
        rw [biUnion_associatedPrimes_eq_compl_regular R
          (R ⧸ (Ideal.ofList rs • ⊤ : Submodule R R))]
        exact fun r hr => hcon r hr
      obtain ⟨q, hq, hle⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite R _) p p
        (fun I hI _ _ => IsAssociatedPrime.isPrime hI)).mp hsub
      exact hnot q hq hle
    obtain ⟨x, hxp, hxreg⟩ := hex
    refine ⟨rs ++ [x], ?_, ?_, ?_⟩
    · exact (isWeaklyRegular_append_iff R rs [x]).mpr
        ⟨hw, (isWeaklyRegular_singleton_iff _ x).mpr hxreg⟩
    · intro r hr
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hmem r hr
      · exact hxp
    · simp [hlen]

/-- Let `R` be a Cohen-Macaulay local ring and let `p` be a prime of `R`. Then `R_p` is a Cohen-Macaulay local ring ([Mat, Theorem 17.3 (iii)]). -/
theorem IsCohenMacaulayLocalRing.localization [IsCohenMacaulayLocalRing R] (p : Ideal R)
    [p.IsPrime] : IsCohenMacaulayLocalRing (Localization.AtPrime p) := by
  have h1 := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top ‹p.IsPrime›)
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast R
  rw [hd] at h1
  have h2 : p.height ≤ d := by exact_mod_cast h1
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top d) h2)
  obtain ⟨rs, hw, hmem, hlen⟩ :=
    IsCohenMacaulayLocalRing.exists_isWeaklyRegular_of_le_height p k hk.le
  have hreg := hw.isRegular_of_isLocalization_of_mem (Localization.AtPrime p) p hmem
  refine IsCohenMacaulayLocalRing.of_isWeaklyRegular _ hreg.toIsWeaklyRegular (fun r hr => ?_) ?_
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p s).mpr
      (hmem s hs)
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, List.length_map, hlen, ← hk]
    rfl

/-- A Cohen-Macaulay local ring is a Cohen-Macaulay ring. -/
theorem IsCohenMacaulayLocalRing.isCohenMacaulayRing [IsCohenMacaulayLocalRing R] :
    IsCohenMacaulayRing R :=
  ⟨fun p _ => IsCohenMacaulayLocalRing.localization p⟩

/-- A local ring that is a Cohen-Macaulay ring is a Cohen-Macaulay local ring. -/
theorem IsCohenMacaulayLocalRing.of_isCohenMacaulayRing [IsLocalRing R] [IsCohenMacaulayRing R] :
    IsCohenMacaulayLocalRing R := by
  let e : R ≃ₐ[R] Localization.AtPrime (maximalIdeal R) :=
    IsLocalization.atUnits R (maximalIdeal R).primeCompl fun y hy => by
      by_contra h
      exact hy ((IsLocalRing.mem_maximalIdeal _).mpr h)
  exact IsCohenMacaulayLocalRing.of_ringEquiv e.toRingEquiv.symm

/-- Let `R` be a Noetherian ring such that `R_m` is a Cohen-Macaulay local ring for each maximal ideal `m`. Then `R` is a Cohen-Macaulay ring. -/
theorem IsCohenMacaulayRing.of_isMaximal [IsNoetherianRing R]
    (h : ∀ (m : Ideal R) [m.IsMaximal], IsCohenMacaulayLocalRing (Localization.AtPrime m)) :
    IsCohenMacaulayRing R := by
  refine ⟨fun p hp => ?_⟩
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  have hS := h m
  have hdisj : Disjoint (m.primeCompl : Set R) p :=
    Set.disjoint_left.mpr fun x hx hxp => hx (hpm hxp)
  have hP : (p.map (algebraMap R (Localization.AtPrime m))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ p hp hdisj
  have hcomap : (p.map (algebraMap R (Localization.AtPrime m))).comap
      (algebraMap R (Localization.AtPrime m)) = p :=
    IsLocalization.under_map_of_isPrime_disjoint m.primeCompl _ hp hdisj
  have h1 : IsLocalization.AtPrime
      (Localization.AtPrime (p.map (algebraMap R (Localization.AtPrime m))))
      ((p.map (algebraMap R (Localization.AtPrime m))).comap
        (algebraMap R (Localization.AtPrime m))) := inferInstance
  have hsub : ((p.map (algebraMap R (Localization.AtPrime m))).comap
      (algebraMap R (Localization.AtPrime m))).primeCompl = p.primeCompl := by
    ext x
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
  have h2 : IsLocalization p.primeCompl
      (Localization.AtPrime (p.map (algebraMap R (Localization.AtPrime m)))) := by
    rw [← hsub]
    exact h1
  have := IsCohenMacaulayLocalRing.localization (p.map (algebraMap R (Localization.AtPrime m)))
  exact IsCohenMacaulayLocalRing.of_ringEquiv (IsLocalization.algEquiv p.primeCompl
    (Localization.AtPrime (p.map (algebraMap R (Localization.AtPrime m))))
    (Localization.AtPrime p)).toRingEquiv

/-! ### Polynomial rings -/

/-- Let `f` and `g` be polynomials with `f g = 0`, and let `n ≥ deg f`. Then `c ^ N g = 0` for some `N`, where `c` is the coefficient of `X ^ n` in `f`. -/
theorem exists_C_coeff_pow_mul_eq_zero {B : Type*} [CommRing B] {f : B[X]} {n : ℕ}
    (hf : f.natDegree ≤ n) (m : ℕ) (g : B[X]) (hgm : g.natDegree ≤ m) (hfg : f * g = 0) :
    ∃ N : ℕ, C (f.coeff n) ^ N * g = 0 := by
  induction m using Nat.strong_induction_on generalizing g with
  | _ m ih =>
  have hc : f.coeff n * g.leadingCoeff = 0 := by
    have h := coeff_mul_add_eq_of_natDegree_le hf (le_refl g.natDegree)
    rw [hfg, coeff_zero] at h
    exact h.symm
  have hcg : C (f.coeff n) * g = C (f.coeff n) * g.eraseLead := by
    have e : C (f.coeff n) * (C g.leadingCoeff * X ^ g.natDegree) = 0 := by
      rw [← mul_assoc, ← C_mul, hc, C_0, zero_mul]
    calc C (f.coeff n) * g
        = C (f.coeff n) * (g.eraseLead + C g.leadingCoeff * X ^ g.natDegree) := by
          rw [g.eraseLead_add_C_mul_X_pow]
      _ = C (f.coeff n) * g.eraseLead := by rw [mul_add, e, add_zero]
  rcases g.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hlt | h0
  · obtain ⟨N, hN⟩ := ih g.eraseLead.natDegree (lt_of_lt_of_le hlt hgm)
      (C (f.coeff n) * g.eraseLead) (natDegree_C_mul_le _ _)
      (by rw [← hcg, mul_left_comm, hfg, mul_zero])
    refine ⟨N + 1, ?_⟩
    rw [pow_succ, mul_assoc, hcg]
    exact hN
  · refine ⟨1, ?_⟩
    rw [pow_one, hcg, h0, mul_zero]

/-- Let `I` be an ideal of `A`, and let `f` and `g` be polynomials with `f g ∈ I[X]`. Let `n ≥ deg f`, and let `c` be the coefficient of `X ^ n` in `f`. Then `c ^ N g ∈ I[X]` for some `N`. -/
theorem exists_C_coeff_pow_mul_mem_map_C {A : Type*} [CommRing A] {I : Ideal A} {f g : A[X]}
    {n : ℕ} (hf : f.natDegree ≤ n) (h : f * g ∈ I.map C) :
    ∃ N : ℕ, C (f.coeff n) ^ N * g ∈ I.map C := by
  have key : ∀ q : A[X], q ∈ I.map C ↔ q.map (Ideal.Quotient.mk I) = 0 := by
    intro q
    rw [Ideal.mem_map_C_iff, Polynomial.ext_iff]
    simp [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  rw [key, Polynomial.map_mul] at h
  obtain ⟨N, hN⟩ := exists_C_coeff_pow_mul_eq_zero (natDegree_map_le.trans hf) _
    (g.map (Ideal.Quotient.mk I)) le_rfl h
  refine ⟨N, ?_⟩
  rw [key, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
  rwa [Polynomial.coeff_map] at hN

/-- Let `p` be an ideal of `A` and let `P` be an ideal of `A[X]` with `p[X] < P`. Then `P` contains a polynomial `f` such that, for some `n ≥ deg f`, the coefficient of `X ^ n` in `f` is not in `p`. -/
theorem exists_mem_natDegree_le_coeff_notMem {A : Type*} [CommRing A] (p : Ideal A)
    (P : Ideal A[X]) (hle : p.map C ≤ P) (hne : P ≠ p.map C) :
    ∃ f ∈ P, ∃ n : ℕ, f.natDegree ≤ n ∧ f.coeff n ∉ p := by
  suffices key : ∀ m : ℕ, ∀ g ∈ P, g ∉ p.map C → g.natDegree ≤ m →
      ∃ f ∈ P, ∃ n : ℕ, f.natDegree ≤ n ∧ f.coeff n ∉ p by
    obtain ⟨g, hgP, hg⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
    exact key _ g hgP hg le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro g hgP hg hgm
  by_cases hlc : g.leadingCoeff ∈ p
  · have hC : C g.leadingCoeff * X ^ g.natDegree ∈ p.map C :=
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C hlc)
    have hE : g.eraseLead = g - C g.leadingCoeff * X ^ g.natDegree :=
      eq_sub_of_add_eq g.eraseLead_add_C_mul_X_pow
    have hEP : g.eraseLead ∈ P := by
      rw [hE]
      exact sub_mem hgP (hle hC)
    have hEn : g.eraseLead ∉ p.map C := by
      intro h
      apply hg
      have h' := add_mem h hC
      rwa [hE, sub_add_cancel] at h'
    rcases g.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hlt | h0
    · exact ih _ (lt_of_lt_of_le hlt hgm) _ hEP hEn le_rfl
    · exact (hEn (by rw [h0]; exact zero_mem _)).elim
  · exact ⟨g, hgP, g.natDegree, le_rfl, hlc⟩

/-- Let `A` be a Noetherian ring and let `P` be a prime of `A[X]` over the prime `p` of `A`. If `P = p[X]`, then `ht P ≤ ht p`. -/
theorem height_le_height_of_eq_map_algebraMap {A : Type u} [CommRing A] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] (P : Ideal A[X]) [P.IsPrime] [P.LiesOver p]
    (h : P = p.map (algebraMap A A[X])) : P.height ≤ p.height := by
  have h1 := Ideal.height_le_height_add_of_liesOver p P
  have h2 : P.map (Ideal.Quotient.mk (p.map (algebraMap A A[X]))) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact h.le
  have : Nontrivial (A[X] ⧸ p.map (algebraMap A A[X])) := by
    rw [Ideal.Quotient.nontrivial_iff, ← h]
    exact Ideal.IsPrime.ne_top inferInstance
  rw [h2, Ideal.height_bot, add_zero] at h1
  exact h1

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
/-- Let `A` be a Noetherian ring and let `P` be a prime of `A[X]` over the prime `p` of `A`. Then `ht P ≤ ht p + 1`. The proof passes to `A_p[X]`, where the image of `P` is in a maximal ideal over the maximal ideal of `A_p`. -/
theorem height_le_height_add_one_of_liesOver_polynomial {A : Type u} [CommRing A]
    [IsNoetherianRing A] (p : Ideal A) [p.IsPrime] (P : Ideal A[X]) [P.IsPrime] [P.LiesOver p] :
    P.height ≤ p.height + 1 := by
  let Rₚ := Localization.AtPrime p
  set p' : Ideal Rₚ := p.map (algebraMap A Rₚ) with p'_def
  have : p'.IsMaximal := by
    rw [p'_def, Localization.AtPrime.map_eq_maximalIdeal]
    exact IsLocalRing.maximalIdeal.isMaximal Rₚ
  let P' : Ideal Rₚ[X] := P.map (algebraMap A[X] Rₚ[X])
  have disj : Disjoint (p.primeCompl.map C : Set A[X]) P := by
    refine Set.disjoint_left.mpr fun a ⟨b, hb⟩ ha ↦ hb.1 ?_
    rwa [SetLike.mem_coe, Ideal.LiesOver.over (P := P) (p := p), Ideal.mem_comap,
      Polynomial.algebraMap_eq, hb.2]
  have hP' : P'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (p.primeCompl.map C) Rₚ[X] P ‹_› disj
  have hP'p' : P'.LiesOver p' := IsLocalization.liesOver_of_isPrime_of_disjoint p.primeCompl _ _ disj
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P' hP'.ne_top
  have : M.LiesOver p' := by
    constructor
    refine Ideal.IsMaximal.eq_of_le ‹p'.IsMaximal› (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [hP'p'.over]
    exact Ideal.comap_mono hPM
  have eq1 : p.height = p'.height := by
    rw [IsLocalization.height_map_of_disjoint p.primeCompl]
    exact Disjoint.symm <| Set.disjoint_left.mpr fun _ a b ↦ b a
  have eq2 : P.height = P'.height := by
    rw [IsLocalization.height_map_of_disjoint (Submonoid.map C p.primeCompl) _ disj]
  rw [eq1, eq2, ← Polynomial.height_eq_height_add_one p' M]
  exact Ideal.height_mono hPM

/-- Let `A` be a Noetherian ring, let `p` be a prime of `A` such that `A_p` is a Cohen-Macaulay local ring, and let `P` be a prime of `A[X]` over `p`. Then `A[X]_P` is a Cohen-Macaulay local ring ([Mat, Theorem 17.7]). -/
theorem isCohenMacaulayLocalRing_localization_polynomial {A : Type u} [CommRing A]
    [IsNoetherianRing A] (p : Ideal A) [p.IsPrime]
    [IsCohenMacaulayLocalRing (Localization.AtPrime p)] (P : Ideal A[X]) [P.IsPrime]
    [P.LiesOver p] : IsCohenMacaulayLocalRing (Localization.AtPrime P) := by
  let := Localization.AtPrime.algebraOfLiesOver p P
  obtain ⟨rs, hreg, hmem, hlen⟩ :=
    IsCohenMacaulayLocalRing.exists_isRegular (R := Localization.AtPrime p)
  have hdimp := IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)
  have hdimP := IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)
  -- The images of `rs` form a regular sequence of `A[X]_P`.
  have hw : IsWeaklyRegular (Localization.AtPrime P)
      (rs.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime P))) :=
    hreg.toIsWeaklyRegular.of_flat
  have hloc : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom p P (algebraMap A A[X]) Ideal.LiesOver.over
  have hmem' : ∀ r ∈ rs.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)),
      r ∈ maximalIdeal (Localization.AtPrime P) := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact map_nonunit _ s (hmem s hs)
  have hle : p.map (algebraMap A A[X]) ≤ P := by
    rw [Ideal.LiesOver.over (P := P) (p := p)]
    exact Ideal.map_comap_le
  by_cases hcase : P = p.map (algebraMap A A[X])
  · refine IsCohenMacaulayLocalRing.of_isWeaklyRegular _ hw hmem' ?_
    rw [hdimP, List.length_map, hlen, hdimp]
    exact_mod_cast height_le_height_of_eq_map_algebraMap p P hcase
  -- Otherwise `P` contains a polynomial `f` with a coefficient `c` outside `p` in the top place.
  rw [Polynomial.algebraMap_eq] at hle hcase
  obtain ⟨f, hfP, n, hfn, hfc⟩ := exists_mem_natDegree_le_coeff_notMem p P hle hcase
  have hc : C (f.coeff n) ∈ P.primeCompl := by
    rw [Ideal.mem_primeCompl_iff]
    intro hmemP
    apply hfc
    rw [Ideal.LiesOver.over (P := P) (p := p)]
    exact hmemP
  -- The ideal generated by the images of `rs` is extended from `I[X]` with `I` an ideal of `A`.
  have hJ : (Ideal.ofList (rs.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)))
      • ⊤ : Submodule (Localization.AtPrime P) (Localization.AtPrime P)) =
      ((((Ideal.ofList rs).under A).map C).map (algebraMap A[X] (Localization.AtPrime P)) :
        Ideal (Localization.AtPrime P)) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList]
    conv_lhs => rw [← IsLocalization.map_under (M := p.primeCompl)
      (S := Localization.AtPrime p) (Ideal.ofList rs)]
    rw [Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  -- The image of `f` is regular on the quotient by these images.
  have hx : IsSMulRegular (Localization.AtPrime P ⧸ (Ideal.ofList (rs.map (algebraMap
      (Localization.AtPrime p) (Localization.AtPrime P))) • ⊤ :
        Submodule (Localization.AtPrime P) (Localization.AtPrime P)))
      (algebraMap A[X] (Localization.AtPrime P) f) := by
    rw [hJ, isSMulRegular_iff_right_eq_zero_of_smul]
    intro z hz
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      smul_eq_mul] at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨g, t, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl y
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_map_algebraMap_iff] at hz
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    obtain ⟨u, hu, hufg⟩ := hz
    obtain ⟨N, hN⟩ := exists_C_coeff_pow_mul_mem_map_C hfn
      (show f * (u * g) ∈ ((Ideal.ofList rs).under A).map C by
        rw [mul_left_comm]
        exact hufg)
    refine ⟨C (f.coeff n) ^ N * u, mul_mem (pow_mem hc N) hu, ?_⟩
    rw [mul_assoc]
    exact hN
  refine IsCohenMacaulayLocalRing.of_isWeaklyRegular
    (rs.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) ++
      [algebraMap A[X] (Localization.AtPrime P) f]) ?_ ?_ ?_
  · rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
    exact ⟨hw, hx⟩
  · intro r hr
    rw [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hmem' r hr
    · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P f).mpr hfP
  · rw [hdimP, List.length_append, List.length_map, List.length_singleton, Nat.cast_add,
      Nat.cast_one, hlen, hdimp]
    exact_mod_cast height_le_height_add_one_of_liesOver_polynomial p P

/-- Let `A` be a Cohen-Macaulay ring. Then `A[X]` is a Cohen-Macaulay ring ([Mat, Theorem 17.7]). -/
theorem isCohenMacaulayRing_polynomial (A : Type u) [CommRing A] [IsCohenMacaulayRing A] :
    IsCohenMacaulayRing A[X] :=
  ⟨fun P _ => isCohenMacaulayLocalRing_localization_polynomial (P.under A) P⟩

/-- Let `A` be a Cohen-Macaulay ring. Then `A[X_1, ..., X_n]` is a Cohen-Macaulay ring. -/
theorem isCohenMacaulayRing_mvPolynomial (A : Type u) [CommRing A] [IsCohenMacaulayRing A]
    (n : ℕ) : IsCohenMacaulayRing (MvPolynomial (Fin n) A) := by
  induction n with
  | zero => exact IsCohenMacaulayRing.of_ringEquiv (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm
  | succ n ih =>
    have := isCohenMacaulayRing_polynomial (MvPolynomial (Fin n) A)
    exact IsCohenMacaulayRing.of_ringEquiv (MvPolynomial.finSuccEquiv A n).toRingEquiv.symm

/-- A Cohen-Macaulay ring is universally catenary (Volume 1, Theorem 5.2.5 of the handbook, [Mat, Theorem 17.9]). -/
theorem IsCohenMacaulayRing.isUniversallyCatenary (A : Type u) [CommRing A]
    [IsCohenMacaulayRing A] : IsUniversallyCatenary A :=
  isUniversallyCatenary_iff_forall_mvPolynomial.mpr fun n => by
    have := isCohenMacaulayRing_mvPolynomial A n
    exact IsCohenMacaulayRing.isCatenary _

end Singularity.Algebra
