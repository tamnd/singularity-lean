/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenMacaulayFormula
import Singularity.Algebra.HypersurfaceHeight
import Singularity.Algebra.RegularSequenceLength
import Singularity.Scheme.AffineDimension
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.EssentialFiniteness

/-!
# The two dimension formulas for a domain of finite type over a field

This file is part of the Lean work on Target T6 of milestone S15 (#687). It proves Lemma 3.43.2 of Volume 9 of the handbook, the formulas D1 and D2. This is box B1 of the target. Box B5, the proof of Proposition 3.43.8 and of Lemma 3.43.5, uses these formulas.

Let `k` be a field. Let `C` be a domain of finite type over `k`, and let `Q` be a prime of `C`. The formula D2 for `C` is `ht Q + dim C/Q = dim C`. Let `R` be a local domain essentially of finite type over `k`, with fraction field `F` and residue field `κ(R)`. The formula D1 is `dim R + trdeg_k κ(R) = trdeg_k F`. The formula D2 for `R` is `ht P + dim R/P = dim R` for each prime `P` of `R`. The file `Singularity/Scheme/AffineDimension.lean` already proves `dim C = trdeg_k C = trdeg_k Frac(C)`.

## Main results

* `Singularity.Algebra.height_add_ringKrullDim_quotient_le`: in each ring, `ht P + dim S/P ≤ dim S`.
* `Singularity.Algebra.hasHeightDimFormula_of_covBy`: let `S` be a Noetherian ring of dimension `d`. Assume that each maximal ideal has height `d`, and that `ht q = ht p + 1` when `q` covers `p`. Then `S` satisfies the formula D2.
* `Singularity.Algebra.hasHeightDimFormula_mvPolynomial`: the formula D2 for `k[X_1, ..., X_n]`.
* `Singularity.Algebra.hasHeightDimFormula_of_finiteType`: the formula D2 for a domain `C` of finite type over `k`.
* `Singularity.Algebra.height_eq_height_add_one_of_covBy_of_finiteType`: in such a `C`, `ht q = ht p + 1` when `q` covers `p`.
* `Singularity.Algebra.hasHeightDimFormula_of_isLocalization_atPrime`: the formula D2 for the local ring `C_Q`.
* `Singularity.Algebra.hasHeightDimFormula_of_essFiniteType`: the formula D2 for a local domain essentially of finite type over `k` (Lemma 3.43.2, D2).
* `Singularity.Algebra.exists_ringKrullDim_eq_and_trdeg_eq_add`, `Singularity.Algebra.ringKrullDim_add_trdeg_residueField`: the formula D1 for a local domain essentially of finite type over `k` (Lemma 3.43.2, D1).
* `Singularity.Algebra.ringKrullDim_add_trdeg_residueField_eq_trdeg`: the formula D1 in the form `dim R + trdeg_k κ(R) = trdeg_k R`.
* `Singularity.Algebra.height_add_trdeg_residueField`: the formula D1 at a prime. Let `R` be a domain essentially of finite type over `k`, and let `P` be a prime of `R`. Then `ht P + trdeg_k κ(P) = trdeg_k R`.

## The proof

First, a general step. Let `S` be a Noetherian ring of dimension `d`. Assume that each maximal ideal of `S` has height `d`, and that the height goes up by `1` along each covering relation of primes. Let `P` be a prime. The proof is by induction on `d - ht P`. If `P` is not maximal, choose a prime `q ⊋ P` of least height. Then `q` covers `P`, so `ht q = ht P + 1`, and induction gives `ht q + dim S/q = d`. Also `dim S/q + 1 ≤ dim S/P`. Thus `ht P + dim S/P ≥ d`. The other inequality holds in each ring.

For `A = k[X_1, ..., X_n]`, each maximal ideal has height `n` (`Singularity.height_isMaximal_mvPolynomial`). The local rings of `A` are regular, so they satisfy the formula D2 (`Singularity.Algebra.hasHeightDimFormula_of_isRegularLocalRing`). Thus `ht q = ht p + 1` when `q` covers `p` (`Singularity.Algebra.height_eq_height_add_one_of_covBy`). The general step gives D2 for `A`.

Let `C` be a domain of finite type over `k`. By Noether normalization, `C` is integral over a polynomial ring `A`, and `A → C` is injective. Let `Q` be a prime of `C` and let `P = Q ∩ A`. A chain of primes below `Q` maps to a chain of the same length below `P`, by incomparability. Going down holds, because `A` is integrally closed and `C` is a domain. Thus `ht Q = ht P`. The extension `A/P → C/Q` is injective and integral, so `dim C/Q = dim A/P`. Also `dim C = dim A`. So D2 for `A` gives D2 for `C`.

Let `p ⊂ q` be primes of `C` such that `q` covers `p`. In `C/p`, the prime `q/p` has height `1`. The formula D2 for `C`, for `C/p` and the formula `(C/p)/(q/p) = C/q` give `ht q = ht p + 1`. Let `R = C_Q`. The primes of `R` are the primes of `C` inside `Q`, with the same heights, and the covering relations are the same. The ring `R` has one maximal ideal, of height `dim R`. So the general step gives D2 for `R`.

Let `R` be a local domain essentially of finite type over `k`. Then `R = C_Q`, where `C ⊆ R` is a subalgebra of finite type and `Q` is the preimage of the maximal ideal. So `dim R = ht Q = dim C - dim C/Q`. The residue field `κ(R)` is algebraic over `C/Q`, and `F` is algebraic over `C`. Thus `trdeg_k κ(R) = trdeg_k C/Q = dim C/Q` and `trdeg_k F = trdeg_k C = dim C`. This is D1. Let `P` be a prime of a domain `R` essentially of finite type over `k`. The local ring `R_P` is essentially of finite type, `dim R_P = ht P`, and `R_P` is algebraic over `R`. So D1 for `R_P` gives `ht P + trdeg_k κ(P) = trdeg_k R`.

## References

* The handbook, Volume 9, Section 3.43, Lemma 3.43.2.
* [Har] R. Hartshorne, Algebraic Geometry, Chapter I, Theorem 1.8A.
* [Mat] H. Matsumura, Commutative Ring Theory, Section 5 and Section 15.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v w

open IsLocalRing

namespace Singularity.Algebra

/-! ### The general step -/

section General

variable {S : Type*} [CommRing S]

/-- Let `P` be a prime of a ring `S`. Then `ht P + dim S/P ≤ dim S`. A chain of primes below `P` and a chain of primes above `P` give a chain of primes of `S`. -/
theorem height_add_ringKrullDim_quotient_le (P : Ideal S) [hP : P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (S ⧸ P) ≤ ringKrullDim S := by
  let p : PrimeSpectrum S := ⟨P, hP⟩
  have hset : PrimeSpectrum.zeroLocus (P : Set S) = Set.Ici p := by
    ext q
    simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, ← PrimeSpectrum.asIdeal_le_asIdeal,
      SetLike.coe_subset_coe]
    rfl
  have h2 : ringKrullDim (S ⧸ P) = (Order.coheight p : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, hset, Order.coheight_eq_krullDim_Ici]
  have h1 : P.height = Order.height p := PrimeSpectrum.height_eq_orderHeight p
  have : Nonempty (PrimeSpectrum S) := ⟨p⟩
  rw [h1, h2, ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, ← WithBot.coe_add]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) p)

/-- Let `S` be a Noetherian ring of dimension `d`. Assume that each maximal ideal of `S` has height `d`, and that `ht q = ht p + 1` when the prime `q` covers the prime `p`. Then `ht P + dim S/P = d` for each prime `P` of `S`. -/
theorem hasHeightDimFormula_of_covBy [IsNoetherianRing S] (d : ℕ)
    (hdim : ringKrullDim S = d) (hmax : ∀ M : Ideal S, M.IsMaximal → M.height = d)
    (hcov : ∀ p q : PrimeSpectrum S, p ⋖ q → q.asIdeal.height = p.asIdeal.height + 1) :
    HasHeightDimFormula S := by
  have key : ∀ m : ℕ, ∀ P : Ideal S, P.IsPrime → P.height + m = d →
      (d : WithBot ℕ∞) ≤ (P.height : WithBot ℕ∞) + ringKrullDim (S ⧸ P) := by
    intro m
    induction m with
    | zero =>
      intro P hP h
      rw [Nat.cast_zero, add_zero] at h
      have : Nontrivial (S ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
      have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ P) := ringKrullDim_nonneg_of_nontrivial
      rw [h]
      calc ((d : ℕ∞) : WithBot ℕ∞) = (d : WithBot ℕ∞) := rfl
        _ = (d : WithBot ℕ∞) + 0 := (add_zero _).symm
        _ ≤ ((d : ℕ∞) : WithBot ℕ∞) + ringKrullDim (S ⧸ P) := add_le_add le_rfl h0
    | succ m ih =>
      intro P hP h
      obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := P))
      rw [← ht] at h
      have h' : t + (m + 1) = d := by exact_mod_cast h
      have hnm : ¬ P.IsMaximal := by
        intro hM
        have e := hmax P hM
        rw [← ht] at e
        have e' : t = d := by exact_mod_cast e
        omega
      obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
      have hlt : P < M := lt_of_le_of_ne hPM fun e => hnm (e ▸ hM)
      classical
      have hex : ∃ n : ℕ, ∃ q : Ideal S, q.IsPrime ∧ P < q ∧ q.height = n := by
        have := hM.isPrime
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := M))
        exact ⟨n, M, hM.isPrime, hlt, hn.symm⟩
      obtain ⟨q, hq, hPq, hqn⟩ := Nat.find_spec hex
      have hcv : (⟨P, hP⟩ : PrimeSpectrum S) ⋖ ⟨q, hq⟩ := by
        refine ⟨hPq, fun r hPr hrq => ?_⟩
        have hr : r.asIdeal.height < q.height :=
          Ideal.height_strict_mono_of_isPrime_of_isPrime (I := r.asIdeal) (J := q) hrq
        obtain ⟨n', hn'⟩ := ENat.ne_top_iff_exists.mp
          (Ideal.height_ne_top_of_isPrime (I := r.asIdeal))
        have hle := Nat.find_min' hex ⟨r.asIdeal, r.2, hPr, hn'.symm⟩
        rw [hqn, ← hn'] at hr
        have : n' < Nat.find hex := by exact_mod_cast hr
        omega
      have hqh : q.height = t + 1 := by
        rw [hcov _ _ hcv]
        show P.height + 1 = _
        rw [← ht]
      have hq' : q.height + m = d := by
        rw [hqh]
        norm_cast
        omega
      have ih' := ih q hq hq'
      have hd := ringKrullDim_quotient_add_one_le_of_lt hPq
      rw [← ht]
      calc (d : WithBot ℕ∞) ≤ (q.height : WithBot ℕ∞) + ringKrullDim (S ⧸ q) := ih'
        _ = ((t : ℕ∞) : WithBot ℕ∞) + (ringKrullDim (S ⧸ q) + 1) := by
          rw [hqh, WithBot.coe_add, WithBot.coe_one, add_assoc, add_comm 1]
        _ ≤ ((t : ℕ∞) : WithBot ℕ∞) + ringKrullDim (S ⧸ P) := add_le_add le_rfl hd
  intro P hP
  refine le_antisymm (height_add_ringKrullDim_quotient_le P) ?_
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := P))
  have hle : (P.height : WithBot ℕ∞) ≤ ringKrullDim S := Ideal.height_le_ringKrullDim_of_isPrime
  rw [hdim, ← ht] at hle
  have htd : t ≤ d := by exact_mod_cast hle
  rw [hdim]
  exact key (d - t) P hP (by rw [← ht]; norm_cast; omega)

end General

/-! ### Polynomial rings and domains of finite type -/

section FiniteType

variable (k : Type u) [Field k]

/-- The formula D2 for a polynomial ring: let `P` be a prime of `A = k[X_1, ..., X_n]`. Then `ht P + dim A/P = n = dim A`. -/
theorem hasHeightDimFormula_mvPolynomial (n : ℕ) : HasHeightDimFormula (MvPolynomial (Fin n) k) :=
  hasHeightDimFormula_of_covBy n
    (by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        Nat.card_eq_fintype_card, Fintype.card_fin, zero_add])
    (fun M hM => by have := hM; exact Singularity.height_isMaximal_mvPolynomial n M)
    (fun _ _ hpq => height_eq_height_add_one_of_covBy hpq
      (hasHeightDimFormula_of_isRegularLocalRing _))

variable (C : Type v) [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C]

include k

/-- **Lemma 3.43.2, the formula D2 for an affine domain.** Let `C` be a domain of finite type over a field `k`, and let `Q` be a prime of `C`. Then `ht Q + dim C/Q = dim C`. -/
theorem hasHeightDimFormula_of_finiteType : HasHeightDimFormula C := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k C
  let A := MvPolynomial (Fin s) k
  let : Algebra A C := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral A C := ⟨hint⟩
  have : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hC : ringKrullDim C = ringKrullDim A := ringKrullDim_eq_of_isIntegral
  intro Q hQ
  let P : Ideal A := Q.under A
  have : Q.LiesOver P := ⟨rfl⟩
  have hle1 : Q.height ≤ P.height := by
    obtain ⟨l, hl, hlen⟩ := Q.exists_ltSeries_length_eq_height
    have hmono : StrictMono (PrimeSpectrum.comap (algebraMap A C)) := fun x y h =>
      Ideal.IsIntegral.under_lt_under (R := A) (A := C) (I := x.asIdeal) (J := y.asIdeal) h
    rw [← hlen, (⟨P, inferInstance⟩ : PrimeSpectrum A).height_eq_orderHeight,
      ← LTSeries.map_length l _ hmono]
    apply Order.length_le_height
    rw [LTSeries.last_map, hl]
    exact le_rfl
  have hle2 : P.height ≤ Q.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown P Q]
    exact le_self_add
  have hdim : ringKrullDim (C ⧸ Q) = ringKrullDim (A ⧸ P) := ringKrullDim_eq_of_isIntegral
  rw [le_antisymm hle1 hle2, hdim, hC]
  exact hasHeightDimFormula_mvPolynomial k s P inferInstance

/-- Let `C` be a domain of finite type over a field `k`, and let `q` cover `p` in `Spec C`. Then `ht q = ht p + 1`. -/
theorem height_eq_height_add_one_of_covBy_of_finiteType {p q : PrimeSpectrum C} (hpq : p ⋖ q) :
    q.asIdeal.height = p.asIdeal.height + 1 := by
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hle : p.asIdeal ≤ q.asIdeal := (PrimeSpectrum.asIdeal_le_asIdeal p q).mpr hpq.le
  let q' : Ideal (C ⧸ p.asIdeal) := q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)
  have hker : RingHom.ker (Ideal.Quotient.mk p.asIdeal) ≤ q.asIdeal := by
    rw [Ideal.mk_ker]
    exact hle
  have hq' : q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  -- The prime `q/p` of `C/p` has height at most `1`.
  have hc : q'.height ≤ ((1 : ℕ) : ℕ∞) := by
    rw [Ideal.height_le_iff]
    intro r hr hrq
    have hr0 : r = ⊥ := by
      have hrp : (r.comap (Ideal.Quotient.mk p.asIdeal)).IsPrime := Ideal.comap_isPrime _ r
      have hpr : p.asIdeal ≤ r.comap (Ideal.Quotient.mk p.asIdeal) := by
        intro x hx
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact r.zero_mem
      have hrq' : r.comap (Ideal.Quotient.mk p.asIdeal) ≤ q.asIdeal := by
        intro x hx
        have hx' : Ideal.Quotient.mk p.asIdeal x ∈ q' := hrq.le hx
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx'
        obtain ⟨y, hy, hyx⟩ := hx'
        have hxy : x - y ∈ p.asIdeal := by
          rw [← Ideal.Quotient.eq]
          exact hyx.symm
        have := q.asIdeal.add_mem (hle hxy) hy
        rwa [sub_add_cancel] at this
      have hne : r.comap (Ideal.Quotient.mk p.asIdeal) ≠ q.asIdeal := by
        intro e
        apply hrq.ne
        rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective r, e]
      have heq : r.comap (Ideal.Quotient.mk p.asIdeal) = p.asIdeal := by
        by_contra hne'
        exact hpq.2 (c := ⟨_, hrp⟩)
          ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (lt_of_le_of_ne hpr (Ne.symm hne')))
          ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (lt_of_le_of_ne hrq' hne))
      rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective r, heq,
        Ideal.map_quotient_self]
    rw [hr0, Ideal.height_bot]
    norm_num
  -- The formula D2 for `C`, for `C/p` and the isomorphism `(C/p)/(q/p) = C/q`.
  have hD1 := hasHeightDimFormula_of_finiteType k C p.asIdeal inferInstance
  have hD2 := hasHeightDimFormula_of_finiteType k C q.asIdeal inferInstance
  have hD3 := hasHeightDimFormula_of_finiteType k (C ⧸ p.asIdeal) q' hq'
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle)] at hD3
  obtain ⟨n, hn, -⟩ := exists_ringKrullDim_eq_and_trdeg_eq k C
  obtain ⟨x, hx, -⟩ := exists_ringKrullDim_eq_and_trdeg_eq k (C ⧸ p.asIdeal)
  obtain ⟨y, hy, -⟩ := exists_ringKrullDim_eq_and_trdeg_eq k (C ⧸ q.asIdeal)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := p.asIdeal))
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := q.asIdeal))
  have hfin : q'.height ≠ ⊤ := ne_top_of_le_ne_top (by simp) hc
  obtain ⟨c, hc'⟩ := ENat.ne_top_iff_exists.mp hfin
  have hab : p.asIdeal.height < q.asIdeal.height :=
    Ideal.height_strict_mono_of_isPrime_of_isPrime
      ((PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr hpq.lt)
  rw [← ha, ← hb] at hab
  rw [← hc'] at hc
  rw [hn, hx, ← ha] at hD1
  rw [hn, hy, ← hb] at hD2
  rw [hx, hy, ← hc'] at hD3
  have e1 : a + x = n := by exact_mod_cast hD1
  have e2 : b + y = n := by exact_mod_cast hD2
  have e3 : c + y = x := by exact_mod_cast hD3
  have e4 : c ≤ 1 := by exact_mod_cast hc
  have e5 : a < b := by exact_mod_cast hab
  rw [← ha, ← hb]
  norm_cast
  omega

end FiniteType

/-! ### The local ring at a prime -/

section Local

variable (k : Type u) [Field k] {C : Type v} [CommRing C] [IsDomain C] [Algebra k C]
  [Algebra.FiniteType k C] (Q : Ideal C) [Q.IsPrime] (R : Type v) [CommRing R] [Algebra C R]
  [IsLocalization.AtPrime R Q]

include k Q in
/-- Let `C` be a domain of finite type over a field `k`, let `Q` be a prime of `C`, and let `R = C_Q`. Then `ht P + dim R/P = dim R` for each prime `P` of `R`. -/
theorem hasHeightDimFormula_of_isLocalization_atPrime : HasHeightDimFormula R := by
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing Q.primeCompl R inferInstance
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R Q
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := Q))
  have hdim : ringKrullDim R = d := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q R, ← hd]
    rfl
  refine hasHeightDimFormula_of_covBy d hdim (fun M hM => ?_) (fun p q hpq => ?_)
  · rw [IsLocalRing.eq_maximalIdeal hM]
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hdim] at h
    exact_mod_cast h
  · have h := height_eq_height_add_one_of_covBy_of_finiteType k C
      (covBy_comap_of_isLocalization Q.primeCompl hpq)
    have e1 := IsLocalization.height_under Q.primeCompl q.asIdeal
    have e2 := IsLocalization.height_under Q.primeCompl p.asIdeal
    rw [← e1, ← e2]
    exact h

end Local

/-! ### Local domains essentially of finite type -/

section EssFiniteType

variable (k : Type u) [Field k]

/-- Let `A → B` be an injective map of domains over `k` such that `B` is algebraic over `A`. Then `trdeg_k B = trdeg_k A`. -/
theorem trdeg_toENat_eq_of_isAlgebraic (A : Type v) (B : Type w) [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [FaithfulSMul A B] [Algebra.IsAlgebraic A B] :
    (Algebra.trdeg k B).toENat = (Algebra.trdeg k A).toENat := by
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have h := lift_trdeg_add_eq k A B
  rw [trdeg_eq_zero (R := A) (A := B), Cardinal.lift_zero, add_zero] at h
  have h' := congrArg Cardinal.toENat h
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift] at h'
  exact h'.symm

/-- Let `C` be a domain over `k`, let `Q` be a prime of `C`, and let `R = C_Q`. Then the residue field of `R` has the transcendence degree of `C/Q` over `k`, because it is algebraic over `C/Q`. -/
theorem trdeg_residueField_eq_quotient {C : Type v} [CommRing C] [IsDomain C] [Algebra k C]
    (Q : Ideal C) [Q.IsPrime] (R : Type w) [CommRing R] [IsLocalRing R] [Algebra C R]
    [Algebra k R] [IsScalarTower k C R] [IsLocalization.AtPrime R Q] :
    (Algebra.trdeg k (ResidueField R)).toENat = (Algebra.trdeg k (C ⧸ Q)).toENat := by
  have hQ := IsLocalization.AtPrime.under_maximalIdeal R Q
  have hmem : ∀ c : C, algebraMap C R c ∈ maximalIdeal R ↔ c ∈ Q := fun c => by
    rw [← hQ, Ideal.under, Ideal.mem_comap]
  let φ : C ⧸ Q →+* ResidueField R := Ideal.Quotient.lift Q ((residue R).comp (algebraMap C R))
    (fun c hc => (residue_eq_zero_iff _).mpr ((hmem c).mpr hc))
  let : Algebra (C ⧸ Q) (ResidueField R) := φ.toAlgebra
  have : IsScalarTower k (C ⧸ Q) (ResidueField R) := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k (ResidueField R) x = residue R (algebraMap C R (algebraMap k C x))
    rw [← IsScalarTower.algebraMap_apply k C R]
    rfl
  have : FaithfulSMul (C ⧸ Q) (ResidueField R) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hmem, ← residue_eq_zero_iff]
    exact hx
  have : Algebra.IsAlgebraic (C ⧸ Q) (ResidueField R) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨r, rfl⟩ := residue_surjective x
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl r
    have hs : Ideal.Quotient.mk Q (s : C) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact s.2
    refine ⟨Polynomial.C (Ideal.Quotient.mk Q (s : C)) * Polynomial.X -
      Polynomial.C (Ideal.Quotient.mk Q c), fun h0 => hs ?_, ?_⟩
    · have h1 := congrArg (fun f => Polynomial.coeff f 1) h0
      simpa [Polynomial.coeff_C] using h1
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
        sub_eq_zero]
      change residue R (algebraMap C R s) * residue R (IsLocalization.mk' R c s) =
        residue R (algebraMap C R c)
      rw [← map_mul, IsLocalization.mk'_spec']
  exact trdeg_toENat_eq_of_isAlgebraic k (C ⧸ Q) (ResidueField R)

variable {R : Type v} [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra k R]
  [Algebra.EssFiniteType k R]

omit [IsDomain R] in
/-- Let `R` be a local domain essentially of finite type over `k`. Let `C ⊆ R` be the subalgebra of finite type of `Algebra.EssFiniteType`, and let `Q` be the preimage of the maximal ideal of `R`. Then `R = C_Q`. -/
theorem isLocalization_atPrime_essFiniteType :
    IsLocalization.AtPrime R
      ((maximalIdeal R).comap (algebraMap (Algebra.EssFiniteType.subalgebra k R) R)) := by
  have h : Algebra.EssFiniteType.submonoid k R =
      ((maximalIdeal R).comap (algebraMap (Algebra.EssFiniteType.subalgebra k R) R)).primeCompl := by
    ext c
    simp [Algebra.EssFiniteType.submonoid, Ideal.primeCompl, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, IsUnit.mem_submonoid_iff]
  unfold IsLocalization.AtPrime
  rw [← h]
  infer_instance

include k in
/-- **Lemma 3.43.2, the formula D2.** Let `R` be a local domain essentially of finite type over a field `k`. Then `ht P + dim R/P = dim R` for each prime `P` of `R`. -/
theorem hasHeightDimFormula_of_essFiniteType : HasHeightDimFormula R := by
  have := isLocalization_atPrime_essFiniteType k (R := R)
  exact hasHeightDimFormula_of_isLocalization_atPrime k
    ((maximalIdeal R).comap (algebraMap (Algebra.EssFiniteType.subalgebra k R) R)) R

/-- **Lemma 3.43.2, the formula D1, with natural numbers.** Let `R` be a local domain essentially of finite type over a field `k`, with fraction field `F` and residue field `κ(R)`. Then there are natural numbers `d` and `t` with `dim R = d`, `trdeg_k κ(R) = t` and `trdeg_k F = d + t`. -/
theorem exists_ringKrullDim_eq_and_trdeg_eq_add (F : Type w) [Field F] [Algebra R F]
    [IsFractionRing R F] [Algebra k F] [IsScalarTower k R F] :
    ∃ d t : ℕ, ringKrullDim R = d ∧ Algebra.trdeg k (ResidueField R) = t ∧
      Algebra.trdeg k F = (d + t : ℕ) := by
  let C := Algebra.EssFiniteType.subalgebra k R
  let Q : Ideal C := (maximalIdeal R).comap (algebraMap C R)
  have : IsLocalization.AtPrime R Q := isLocalization_atPrime_essFiniteType k (R := R)
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  obtain ⟨n, hn1, hn2⟩ := exists_ringKrullDim_eq_and_trdeg_eq k C
  obtain ⟨m, hm1, hm2⟩ := exists_ringKrullDim_eq_and_trdeg_eq k (C ⧸ Q)
  have hD2 := hasHeightDimFormula_of_finiteType k C Q inferInstance
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := Q))
  rw [hn1, hm1, ← hh] at hD2
  have hhm : h + m = n := by exact_mod_cast hD2
  have hR : ringKrullDim R = h := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q R, ← hh]
    rfl
  have hκ := trdeg_residueField_eq_quotient k Q R
  have hCR : (Algebra.trdeg k R).toENat = (Algebra.trdeg k C).toENat := by
    have : FaithfulSMul C R :=
      (faithfulSMul_iff_algebraMap_injective C R).mpr Subtype.val_injective
    have : Algebra.IsAlgebraic C R := IsLocalization.isAlgebraic R Q.primeCompl
    exact trdeg_toENat_eq_of_isAlgebraic k C R
  have hRF : (Algebra.trdeg k F).toENat = (Algebra.trdeg k R).toENat := by
    have : FaithfulSMul R F :=
      (faithfulSMul_iff_algebraMap_injective R F).mpr (IsFractionRing.injective R F)
    have : Algebra.IsAlgebraic R F := IsLocalization.isAlgebraic F (nonZeroDivisors R)
    exact trdeg_toENat_eq_of_isAlgebraic k R F
  refine ⟨h, m, hR, ?_, ?_⟩
  · rw [← Cardinal.toENat_eq_natCast, hκ, hm2, Cardinal.toENat_nat]
  · rw [← Cardinal.toENat_eq_natCast, hRF, hCR, hn2, Cardinal.toENat_nat, ← hhm]

/-- **Lemma 3.43.2, the formula D1.** Let `R` be a local domain essentially of finite type over a field `k`, with fraction field `F` and residue field `κ(R)`. Then `dim R + trdeg_k κ(R) = trdeg_k F`. -/
theorem ringKrullDim_add_trdeg_residueField (F : Type w) [Field F] [Algebra R F]
    [IsFractionRing R F] [Algebra k F] [IsScalarTower k R F] :
    ringKrullDim R + ((Algebra.trdeg k (ResidueField R)).toENat : WithBot ℕ∞) =
      ((Algebra.trdeg k F).toENat : WithBot ℕ∞) := by
  obtain ⟨d, t, hd, ht, hF⟩ := exists_ringKrullDim_eq_and_trdeg_eq_add k (R := R) F
  rw [hd, ht, hF, Cardinal.toENat_nat, Cardinal.toENat_nat]
  norm_cast

/-- The formula D1 with the transcendence degree of `R` in place of that of its fraction field: `dim R + trdeg_k κ(R) = trdeg_k R`. -/
theorem ringKrullDim_add_trdeg_residueField_eq_trdeg :
    ringKrullDim R + ((Algebra.trdeg k (ResidueField R)).toENat : WithBot ℕ∞) =
      ((Algebra.trdeg k R).toENat : WithBot ℕ∞) := by
  rw [ringKrullDim_add_trdeg_residueField k (R := R) (FractionRing R)]
  have : FaithfulSMul R (FractionRing R) :=
    (faithfulSMul_iff_algebraMap_injective R _).mpr (IsFractionRing.injective R _)
  have : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic (FractionRing R) (nonZeroDivisors R)
  rw [trdeg_toENat_eq_of_isAlgebraic k R (FractionRing R)]

end EssFiniteType

/-! ### The local ring at a prime of a domain essentially of finite type -/

section AtPrime

variable (k : Type u) [Field k] {R : Type v} [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.EssFiniteType k R]

/-- **The formula D1 at a prime.** Let `R` be a domain essentially of finite type over a field `k`, and let `P` be a prime of `R`, with residue field `κ(P)`. Then `ht P + trdeg_k κ(P) = trdeg_k R`. This is the formula D1 for the local ring `R_P`. -/
theorem height_add_trdeg_residueField (P : Ideal R) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ((Algebra.trdeg k P.ResidueField).toENat : WithBot ℕ∞) =
      ((Algebra.trdeg k R).toENat : WithBot ℕ∞) := by
  have : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have h := ringKrullDim_add_trdeg_residueField_eq_trdeg k (R := Localization.AtPrime P)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)] at h
  rw [h]
  have : FaithfulSMul R (Localization.AtPrime P) :=
    (faithfulSMul_iff_algebraMap_injective R _).mpr
      (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)
  have : Algebra.IsAlgebraic R (Localization.AtPrime P) :=
    IsLocalization.isAlgebraic (Localization.AtPrime P) P.primeCompl
  rw [trdeg_toENat_eq_of_isAlgebraic k R (Localization.AtPrime P)]

end AtPrime

end Singularity.Algebra
