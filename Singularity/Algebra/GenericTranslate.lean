/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The generic translate of a flow and its extension to power series

Let `R` be a local ring and `Θ : R → R⟦X⟧` a ring map whose constant coefficient is the identity, that is a flow on `R`. This file defines the generic translate of `Θ`, the prime `𝔭_Θ` of the elements `f` such that every coefficient of `Θ f` lies in the maximal ideal, and the extension `Φ` of `Θ` to `R⟦X⟧`, linear in `X`: `Φ (∑ fᵢ Xⁱ) = ∑ Θ(fᵢ) Xⁱ`. The map `Φ` is a ring automorphism, since it is the identity modulo `X`. This is the first step of the proof of Lemma 11.1(d) of Volume 10 of the handbook (the bad locus of the boundary is cut out by a stable ideal), after Lemma 4.11 and Proposition 4.12 there.

## Main definitions

* `Singularity.Algebra.translatePrime Θ : Ideal R`: the kernel of `R → κ⟦X⟧`, `f ↦ Θ f mod 𝔪`.
* `Singularity.Algebra.flowExt Θ : R⟦X⟧ →+* R⟦X⟧`: the extension `Φ` of `Θ`, linear in `X`.
* `Singularity.Algebra.flowExtEquiv hΘ : R⟦X⟧ ≃+* R⟦X⟧`: the same map as a ring automorphism.

## Main results

* `isPrime_translatePrime Θ : (translatePrime Θ).IsPrime`.
* `translatePrime_le_maximalIdeal hΘ : translatePrime Θ ≤ maximalIdeal R`.
* `coeff_flowExt Θ n f : coeff n (flowExt Θ f) = ∑ i ∈ range (n + 1), coeff (n - i) (Θ (coeff i f))`.
* `flowExt_C Θ a : flowExt Θ (C a) = Θ a` and `flowExt_X Θ : flowExt Θ X = X`.
* `coeff_flowExt_eq_add hΘ n f : coeff n (flowExt Θ f) = coeff n f + ∑ i ∈ range n, coeff (n - i) (Θ (coeff i f))`.
* `bijective_flowExt hΘ : Function.Bijective (flowExt Θ)`.
* `mem_comap_flowExt_ker_iff Θ a : flowExt Θ (C a) ∈ ker (map (residue R)) ↔ a ∈ translatePrime Θ`.

## The proof

The coefficient `n` of `Φ f` is the coefficient `n` of the series `∑_{i ≤ n} Θ(fᵢ) Xⁱ`, the image of the truncation of `f` under the ring map `R[X] → R⟦X⟧`, `a ↦ Θ a`, `X ↦ X`. This ring map sends a polynomial divisible by `X^(n+1)` to a series divisible by `X^(n+1)`. So the coefficient `n` only depends on the truncation of `f` below `n + 1`, and the truncation of `f g` agrees with the product of the truncations there. This gives multiplicativity. The term `i = n` of the coefficient `n` is `fₙ`, since `Θ(fₙ)` has constant coefficient `fₙ`; the other terms only involve `fᵢ` with `i < n`. So `Φ` is injective by induction, and a preimage of `h` is built coefficient by coefficient.
-/

open PowerSeries Finset IsLocalRing

namespace Singularity.Algebra

variable {R : Type*} [CommRing R]

/-! ### The generic translate -/

section Translate

variable [IsLocalRing R] (Θ : R →+* PowerSeries R)

/-- The generic translate of a flow `Θ`: the elements `f` such that every coefficient of `Θ f` lies in the maximal ideal, the kernel of `R → κ⟦X⟧`. -/
noncomputable def translatePrime : Ideal R :=
  RingHom.ker ((PowerSeries.map (residue R)).comp Θ)

theorem mem_translatePrime_iff {f : R} :
    f ∈ translatePrime Θ ↔ ∀ n, coeff n (Θ f) ∈ maximalIdeal R := by
  simp only [translatePrime, RingHom.mem_ker, RingHom.comp_apply, PowerSeries.ext_iff,
    coeff_map, map_zero, residue_eq_zero_iff]

/-- The generic translate is a prime, since `κ⟦X⟧` is a domain. -/
instance isPrime_translatePrime : (translatePrime Θ).IsPrime :=
  RingHom.ker_isPrime _

variable {Θ}

/-- The generic translate lies in the maximal ideal: `f` is the constant coefficient of `Θ f`. -/
theorem translatePrime_le_maximalIdeal (hΘ : ∀ a, constantCoeff (Θ a) = a) :
    translatePrime Θ ≤ maximalIdeal R := fun f hf => by
  have := (mem_translatePrime_iff Θ).1 hf 0
  rwa [coeff_zero_eq_constantCoeff_apply, hΘ] at this

end Translate

/-! ### The extension of a flow to power series -/

section Extension

variable (Θ : R →+* PowerSeries R)

/-- The ring map `R[X] → R⟦X⟧`, `a ↦ Θ a`, `X ↦ X`, applied to a polynomial. -/
private noncomputable abbrev ev (P : Polynomial R) : PowerSeries R :=
  P.eval₂ Θ X

private theorem coeff_ev_eq_zero {P : Polynomial R} {m : ℕ} (hP : ∀ i ≤ m, P.coeff i = 0) :
    coeff m (ev Θ P) = 0 := by
  obtain ⟨Q, rfl⟩ := (Polynomial.X_pow_dvd_iff (n := m + 1)).2 fun d hd =>
    hP d (Nat.lt_succ_iff.1 hd)
  rw [ev, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, coeff_X_pow_mul',
    ite_eq_right (by omega)]

private theorem coeff_ev_congr {P P' : Polynomial R} {m : ℕ}
    (h : ∀ i ≤ m, P.coeff i = P'.coeff i) : coeff m (ev Θ P) = coeff m (ev Θ P') := by
  rw [← sub_eq_zero, ← map_sub, ev, ev, ← Polynomial.eval₂_sub]
  exact coeff_ev_eq_zero Θ fun i hi => by rw [Polynomial.coeff_sub, h i hi, sub_self]

/-- The extension `Φ` of `Θ` to `R⟦X⟧`, linear in `X`: `Φ (∑ fᵢ Xⁱ) = ∑ Θ(fᵢ) Xⁱ`. As a function: the coefficient `n` of `Φ f` is that of `∑_{i ≤ n} Θ(fᵢ) Xⁱ`. -/
private noncomputable def flowExtFun (f : PowerSeries R) : PowerSeries R :=
  mk fun n => coeff n (ev Θ (trunc (n + 1) f))

private theorem coeff_flowExtFun_eq (f : PowerSeries R) {m n : ℕ} (h : m < n) :
    coeff m (flowExtFun Θ f) = coeff m (ev Θ (trunc n f)) := by
  rw [flowExtFun, coeff_mk]
  exact coeff_ev_congr Θ fun i hi => by
    rw [coeff_trunc, coeff_trunc, ite_eq_left (by omega), ite_eq_left (by omega)]

/-- The extension `Φ` of `Θ` to `R⟦X⟧`, linear in `X`: `Φ (∑ fᵢ Xⁱ) = ∑ Θ(fᵢ) Xⁱ`. -/
noncomputable def flowExt : PowerSeries R →+* PowerSeries R where
  toFun := flowExtFun Θ
  map_one' := PowerSeries.ext fun n => by
    rw [coeff_flowExtFun_eq Θ 1 (Nat.lt_succ_self n), trunc_one, ev, Polynomial.eval₂_one]
  map_mul' f g := PowerSeries.ext fun n => by
    rw [coeff_flowExtFun_eq Θ (f * g) (Nat.lt_succ_self n), coeff_mul]
    have h : coeff n (ev Θ (trunc (n + 1) (f * g))) =
        coeff n (ev Θ (trunc (n + 1) f * trunc (n + 1) g)) := by
      refine coeff_ev_congr Θ fun i hi => ?_
      rw [← trunc_trunc_mul_trunc, coeff_trunc, ite_eq_left (by omega), ← Polynomial.coe_mul,
        Polynomial.coeff_coe]
    rw [h, ev, Polynomial.eval₂_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have := mem_antidiagonal.1 hp
    rw [coeff_flowExtFun_eq Θ f (by omega : p.1 < n + 1),
      coeff_flowExtFun_eq Θ g (by omega : p.2 < n + 1)]
  map_zero' := PowerSeries.ext fun n => by simp [flowExtFun, ev]
  map_add' f g := PowerSeries.ext fun n => by simp [flowExtFun, ev, Polynomial.eval₂_add]

theorem flowExt_apply (f : PowerSeries R) :
    flowExt Θ f = mk fun n => coeff n ((trunc (n + 1) f).eval₂ Θ X) :=
  rfl

/-- The coefficients of `Φ f`: `coeff n (Φ f) = ∑_{i ≤ n} coeff (n - i) (Θ fᵢ)`. -/
theorem coeff_flowExt (n : ℕ) (f : PowerSeries R) :
    coeff n (flowExt Θ f) = ∑ i ∈ range (n + 1), coeff (n - i) (Θ (coeff i f)) := by
  rw [flowExt_apply, coeff_mk, eval₂_trunc_eq_sum_range, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_mul_X_pow', ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hi))]

/-- `Φ` extends `Θ`. -/
@[simp]
theorem flowExt_C (a : R) : flowExt Θ (C a) = Θ a :=
  PowerSeries.ext fun n => by
    rw [flowExt_apply, coeff_mk, trunc_C, Polynomial.eval₂_C]

/-- `Φ` fixes `X`. -/
@[simp]
theorem flowExt_X : flowExt Θ X = X :=
  PowerSeries.ext fun n => by
    rcases n with _ | n
    · simp [coeff_flowExt]
    · rw [coeff_flowExt, sum_eq_single 1 (fun b _ hb => by simp [coeff_X, hb])
        (fun h => absurd (mem_range.2 (by omega)) h)]
      simp [coeff_X, coeff_one]

variable {Θ}

/-- The coefficient `n` of `Φ f` is `fₙ` plus terms in the `fᵢ` with `i < n`. -/
theorem coeff_flowExt_eq_add (hΘ : ∀ a, constantCoeff (Θ a) = a) (n : ℕ) (f : PowerSeries R) :
    coeff n (flowExt Θ f) = coeff n f + ∑ i ∈ range n, coeff (n - i) (Θ (coeff i f)) := by
  rw [coeff_flowExt, sum_range_succ, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hΘ,
    add_comm]

/-- The coefficients of a preimage under `Φ`, built by induction. -/
private noncomputable def invCoeff (Θ : R →+* PowerSeries R) (h : PowerSeries R) : ℕ → R
  | n => coeff n h - ∑ i : Fin n, coeff (n - i) (Θ (invCoeff Θ h i))
decreasing_by exact i.isLt

private theorem invCoeff_eq (h : PowerSeries R) (n : ℕ) :
    invCoeff Θ h n = coeff n h - ∑ i ∈ range n, coeff (n - i) (Θ (invCoeff Θ h i)) := by
  conv_lhs => rw [invCoeff]
  rw [sum_range]

/-- `Φ` is bijective: it is the identity modulo `X`, and triangular in the coefficients. -/
theorem bijective_flowExt (hΘ : ∀ a, constantCoeff (Θ a) = a) :
    Function.Bijective (flowExt Θ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => PowerSeries.ext fun n => ?_, fun h => ?_⟩
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h := coeff_flowExt_eq_add hΘ n f
      have hs : ∑ i ∈ range n, coeff (n - i) (Θ (coeff i f)) = 0 :=
        sum_eq_zero fun i hi => by simp [ih i (mem_range.1 hi)]
      rw [hf, hs] at h
      simpa using h.symm
  · refine ⟨mk (invCoeff Θ h), PowerSeries.ext fun n => ?_⟩
    rw [coeff_flowExt_eq_add hΘ]
    simp only [coeff_mk]
    rw [invCoeff_eq h n, sub_add_cancel]

/-- `Φ` as a ring automorphism of `R⟦X⟧`. -/
noncomputable def flowExtEquiv (hΘ : ∀ a, constantCoeff (Θ a) = a) :
    PowerSeries R ≃+* PowerSeries R :=
  RingEquiv.ofBijective (flowExt Θ) (bijective_flowExt hΘ)

@[simp]
theorem flowExtEquiv_apply (hΘ : ∀ a, constantCoeff (Θ a) = a) (f : PowerSeries R) :
    flowExtEquiv hΘ f = flowExt Θ f :=
  rfl

/-- The prime `Q' = Φ⁻¹(𝔪⟦X⟧)` of `R⟦X⟧` lies over the generic translate: `C a` lies in `Q'` exactly when `a ∈ 𝔭_Θ`. -/
theorem mem_comap_flowExt_ker_iff [IsLocalRing R] (Θ : R →+* PowerSeries R) (a : R) :
    flowExt Θ (C a) ∈ RingHom.ker (PowerSeries.map (residue R)) ↔ a ∈ translatePrime Θ := by
  rw [flowExt_C]
  exact Iff.rfl

end Extension

end Singularity.Algebra
