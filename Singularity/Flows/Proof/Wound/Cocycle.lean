/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Singularity.Flows.Proof.Wound.Kernel

/-!
# Cocycles are coboundaries for anisotropic forms

This file is part of item F32b-B of the plan for the proof of Statement F (issue #1434). It proves the input `Singularity.Wound.CocycleIsCoboundary`: if an additive polynomial `F` with anisotropic principal part, applied to polynomials `f l` in two variables without constant term, is the coboundary `δγ = γ (X 0 + X 1) - γ (X 0) - γ (X 1)` of a polynomial `γ` in one variable, then each `f l` is the coboundary of a polynomial without constant term.

The proof is an induction on a bound `M` for the numbers `p ^ d l * deg (f l)`. The coboundary `δ (t ^ n)` is homogeneous of degree `n` with coefficients in the prime field, and `δ (t ^ n) ^ p ^ k = δ (t ^ (n * p ^ k))`. At a monomial `m` of degree `M` the equation reads `∑ l, α l (d l) * w l m ^ p ^ d l = γ_M * β m`, where `β m` is the coefficient of `δ (t ^ M)` at `m` and `w l m` is the coefficient of `f l` at `m / p ^ d l`. Since the `β m` lie in the prime field, anisotropy gives a vector `ε` with `w l m = β m * ε l` for all `m`. So the part of degree `M / p ^ d l` of `f l` is `ε l * δ (t ^ (M / p ^ d l))`. Subtracting these parts, and correcting `γ` accordingly, lowers the bound.

## Main definitions

* `Singularity.Wound.coboundary`: the coboundary `g ↦ g (X 0 + X 1) - g (X 0) - g (X 1)` as a linear map.

## Main results

* `Singularity.Wound.coeff_coboundary`: the coefficient of `δγ` at `m` is the coefficient of `γ` at the degree of `m` times that of `δ (t ^ deg m)`.
* `Singularity.Wound.cocycleIsCoboundary`: the input `CocycleIsCoboundary p` holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity

namespace Wound

section Coboundary

variable {κ : Type*} [CommRing κ]

/-- The coboundary `g (X 0 + X 1) - g (X 0) - g (X 1)` of a polynomial in one variable. -/
noncomputable def coboundary : Polynomial κ →ₗ[κ] MvPolynomial (Fin 2) κ :=
  (Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ)).toLinearMap -
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ)).toLinearMap -
    (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ)).toLinearMap

theorem coboundary_apply (g : Polynomial κ) :
    coboundary g = Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) g -
      Polynomial.aeval (X 0) g - Polynomial.aeval (X 1) g := rfl

theorem coboundary_C_mul (a : κ) (g : Polynomial κ) :
    coboundary (Polynomial.C a * g) = C a * coboundary g := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]

theorem coboundary_X_pow (n : ℕ) :
    coboundary (Polynomial.X ^ n : Polynomial κ) =
      (X 0 + X 1 : MvPolynomial (Fin 2) κ) ^ n - X 0 ^ n - X 1 ^ n := by
  simp [coboundary_apply]

/-- The coboundary of `t ^ n` is homogeneous of degree `n`. -/
theorem isHomogeneous_coboundary_X_pow (n : ℕ) :
    (coboundary (Polynomial.X ^ n : Polynomial κ)).IsHomogeneous n := by
  rw [coboundary_X_pow]
  have h0 := isHomogeneous_X κ (0 : Fin 2)
  have h1 := isHomogeneous_X κ (1 : Fin 2)
  have h := (((h0.add h1).pow n).sub (h0.pow n)).sub (h1.pow n)
  rwa [one_mul] at h

theorem coeff_coboundary_X_pow_of_ne {n : ℕ} {m : Fin 2 →₀ ℕ} (h : m.degree ≠ n) :
    (coboundary (Polynomial.X ^ n : Polynomial κ)).coeff m = 0 :=
  (isHomogeneous_coboundary_X_pow n).coeff_eq_zero h

/-- The coefficient of `δγ` at `m` is the coefficient of `γ` at the degree of `m` times the
coefficient of `δ (t ^ deg m)` at `m`. -/
theorem coeff_coboundary (γ : Polynomial κ) (m : Fin 2 →₀ ℕ) :
    (coboundary γ).coeff m =
      γ.coeff m.degree * (coboundary (Polynomial.X ^ m.degree : Polynomial κ)).coeff m := by
  conv_lhs => rw [γ.as_sum_range_C_mul_X_pow]
  rw [map_sum, coeff_sum]
  simp only [coboundary_C_mul, coeff_C_mul]
  rw [Finset.sum_eq_single m.degree]
  · intro k _ hk
    rw [coeff_coboundary_X_pow_of_ne (Ne.symm hk), mul_zero]
  · intro hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hm), zero_mul]

variable {p : ℕ} [Fact p.Prime] [CharP κ p]

/-- In characteristic `p`, `δ (t ^ n) ^ p ^ k = δ (t ^ (n * p ^ k))`. -/
theorem coboundary_X_pow_pow_char_pow (n k : ℕ) :
    coboundary (Polynomial.X ^ n : Polynomial κ) ^ p ^ k =
      coboundary (Polynomial.X ^ (n * p ^ k) : Polynomial κ) := by
  rw [coboundary_X_pow, coboundary_X_pow, sub_pow_char_pow, sub_pow_char_pow, ← pow_mul, ← pow_mul,
    ← pow_mul]

/-- The coefficients of `δ (t ^ n)` lie in the prime field. -/
theorem coeff_coboundary_X_pow_pow_char (n : ℕ) (m : Fin 2 →₀ ℕ) :
    (coboundary (Polynomial.X ^ n : Polynomial κ)).coeff m ^ p =
      (coboundary (Polynomial.X ^ n : Polynomial κ)).coeff m := by
  have hmap : coboundary (Polynomial.X ^ n : Polynomial κ) =
      map (Int.castRingHom κ) ((X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ^ n - X 0 ^ n - X 1 ^ n) := by
    simp [coboundary_X_pow]
  rw [hmap, coeff_map, eq_intCast, ← frobenius_def, map_intCast]

omit [Fact p.Prime] [CharP κ p] in
theorem pow_pow_eq_self_of_pow_eq_self {x : κ} (h : x ^ p = x) (k : ℕ) : x ^ p ^ k = x := by
  induction k with
  | zero => rw [pow_zero, pow_one]
  | succ k ih => rw [pow_succ, pow_mul, ih, h]

end Coboundary

/-- **The input `CocycleIsCoboundary p` holds.** -/
theorem cocycleIsCoboundary {p : ℕ} [Fact p.Prime] : CocycleIsCoboundary.{u} p := by
  intro κ _ _ r d α hα
  have hp : p.Prime := Fact.out
  have hq : ∀ l, 0 < p ^ d l := fun l => pow_pos hp.pos _
  classical
  suffices H : ∀ (N : ℕ) (f : Fin r → MvPolynomial (Fin 2) κ) (γ : Polynomial κ),
      additivePolyEval p d α f = coboundary γ → (∀ l, constantCoeff (f l) = 0) →
      (∀ l, p ^ d l * totalDegree (f l) ≤ N) →
      ∃ e : Fin r → Polynomial κ, (∀ l, (e l).coeff 0 = 0) ∧ ∀ l, f l = coboundary (e l) by
    intro f γ hf hc
    exact H _ f γ hf hc fun l => Finset.single_le_sum
      (f := fun l => p ^ d l * totalDegree (f l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  intro N
  induction N with
  | zero =>
    intro f γ _ hc hN
    refine ⟨0, fun l => by simp, fun l => ?_⟩
    have h0 : totalDegree (f l) = 0 :=
      (Nat.mul_eq_zero.mp (Nat.le_zero.mp (hN l))).resolve_left (hq l).ne'
    rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← constantCoeff_eq, hc l, map_zero, Pi.zero_apply,
      map_zero]
  | succ N ih =>
  intro f γ hf hc hN
  -- The equation at the monomials of degree `M = N + 1`.
  have hid : ∀ m : Fin 2 →₀ ℕ, m.degree = N + 1 →
      ∑ l, α l (d l) * divCoeff p (d l) (f l) m ^ p ^ d l =
        γ.coeff (N + 1) * (coboundary (Polynomial.X ^ (N + 1) : Polynomial κ)).coeff m := by
    intro m hm
    rw [← coeff_additivePolyEval d α f hc (N + 1) hN m hm.ge, hf, coeff_coboundary, hm]
  -- A vector `ε` with `w l m = β m * ε l`.
  obtain ⟨ε, hε⟩ : ∃ ε : Fin r → κ, ∀ m : Fin 2 →₀ ℕ, m.degree = N + 1 → ∀ l,
      divCoeff p (d l) (f l) m =
        (coboundary (Polynomial.X ^ (N + 1) : Polynomial κ)).coeff m * ε l := by
    by_cases h : ∃ m₀ : Fin 2 →₀ ℕ, m₀.degree = N + 1 ∧
        γ.coeff (N + 1) * (coboundary (Polynomial.X ^ (N + 1) : Polynomial κ)).coeff m₀ ≠ 0
    · obtain ⟨m₀, hm₀, hne⟩ := h
      set β : (Fin 2 →₀ ℕ) → κ :=
        fun m => (coboundary (Polynomial.X ^ (N + 1) : Polynomial κ)).coeff m with hβdef
      have hβ0 : β m₀ ≠ 0 := right_ne_zero_of_mul hne
      refine ⟨fun l => divCoeff p (d l) (f l) m₀ / β m₀, fun m hm l => ?_⟩
      have hlam : ∀ k, (β m / β m₀) ^ p ^ k = β m / β m₀ := pow_pow_eq_self_of_pow_eq_self (by
        rw [div_pow, hβdef, coeff_coboundary_X_pow_pow_char, coeff_coboundary_X_pow_pow_char])
      have hu := hα (fun l => divCoeff p (d l) (f l) m - β m / β m₀ * divCoeff p (d l) (f l) m₀)
        (by
          have e1 : ∑ l, α l (d l) * (divCoeff p (d l) (f l) m -
              β m / β m₀ * divCoeff p (d l) (f l) m₀) ^ p ^ d l =
              ∑ l, α l (d l) * divCoeff p (d l) (f l) m ^ p ^ d l -
                β m / β m₀ * ∑ l, α l (d l) * divCoeff p (d l) (f l) m₀ ^ p ^ d l := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [sub_pow_char_pow, mul_pow, hlam]
            ring
          rw [e1, hid m hm, hid m₀ hm₀]
          field_simp
          ring)
      have h1 := congrFun hu l
      simp only [Pi.zero_apply, sub_eq_zero] at h1
      rw [h1]
      ring
    · simp only [not_exists, not_and, not_not] at h
      refine ⟨0, fun m hm l => ?_⟩
      have hu := hα (fun l => divCoeff p (d l) (f l) m) (by rw [hid m hm, h m hm])
      rw [Pi.zero_apply, mul_zero]
      exact congrFun hu l
  -- The parts of top degree.
  set n : Fin r → ℕ := fun l => (N + 1) / p ^ d l with hn
  set ε' : Fin r → κ := fun l => if p ^ d l * n l = N + 1 then ε l else 0 with hε'
  have hε'0 : ∀ l, n l = 0 → ε' l = 0 := by
    intro l h0
    rw [hε']
    dsimp only
    exact ite_eq_right_iff.mpr fun h => by rw [h0] at h; omega
  set g : Fin r → MvPolynomial (Fin 2) κ :=
    fun l => C (ε' l) * coboundary (Polynomial.X ^ n l : Polynomial κ) with hg
  set γ' : Polynomial κ := γ - ∑ l, ∑ i ∈ Finset.range (d l + 1),
    Polynomial.C (α l i * ε' l ^ p ^ i) * Polynomial.X ^ (n l * p ^ i) with hγ'
  have hgc : ∀ l, constantCoeff (g l) = 0 := by
    intro l
    rw [hg]
    dsimp only
    rw [map_mul, constantCoeff_C, constantCoeff_eq]
    by_cases h0 : n l = 0
    · rw [hε'0 l h0, zero_mul]
    · rw [coeff_coboundary_X_pow_of_ne (by simpa using Ne.symm h0), mul_zero]
  have hf' : additivePolyEval p d α (f - g) = coboundary γ' := by
    have hsub : additivePolyEval p d α (f - g) =
        additivePolyEval p d α f - additivePolyEval p d α g := by
      simp only [additivePolyEval, Pi.sub_apply, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]
    have hgeval : additivePolyEval p d α g = coboundary (∑ l, ∑ i ∈ Finset.range (d l + 1),
        Polynomial.C (α l i * ε' l ^ p ^ i) * Polynomial.X ^ (n l * p ^ i)) := by
      rw [additivePolyEval, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coboundary_C_mul, hg]
      dsimp only
      rw [mul_pow, ← map_pow, coboundary_X_pow_pow_char_pow, algebraMap_eq, map_mul]
      ring
    rw [hsub, hgeval, hf, hγ', map_sub]
  have hc' : ∀ l, constantCoeff ((f - g) l) = 0 := by
    intro l
    rw [Pi.sub_apply, map_sub, hc l, hgc l, sub_zero]
  have hN' : ∀ l, p ^ d l * totalDegree ((f - g) l) ≤ N := by
    intro l
    suffices hs : totalDegree ((f - g) l) ≤ N / p ^ d l by
      calc p ^ d l * totalDegree ((f - g) l) ≤ p ^ d l * (N / p ^ d l) :=
            Nat.mul_le_mul_left _ hs
        _ ≤ N := Nat.mul_div_le N _
    rw [totalDegree]
    refine Finset.sup_le fun m hm => ?_
    rw [Nat.le_div_iff_mul_le (hq l)]
    by_contra hlt
    push Not at hlt
    have hdeg : (m.sum fun _ e => e) = m.degree := rfl
    rw [hdeg] at hlt
    apply (mem_support_iff.mp hm)
    rw [Pi.sub_apply, coeff_sub, hg]
    dsimp only
    rw [coeff_C_mul]
    rcases (show N + 1 ≤ m.degree * p ^ d l from hlt).lt_or_eq with hgt | heq
    · -- Above the top degree both terms vanish.
      have hfz : (f l).coeff m = 0 := by
        refine coeff_eq_zero_of_totalDegree_lt ?_
        rw [← Finsupp.degree_apply]
        have := hN l
        by_contra hle
        push Not at hle
        have := Nat.mul_le_mul_left (p ^ d l) hle
        rw [mul_comm m.degree] at hgt
        omega
      rw [hfz, zero_sub, neg_eq_zero]
      by_cases hdiv : p ^ d l * n l = N + 1
      · rw [coeff_coboundary_X_pow_of_ne, mul_zero]
        intro h
        rw [h, mul_comm, hdiv] at hgt
        omega
      · rw [hε']
        dsimp only
        rw [ite_eq_right hdiv, zero_mul]
    · -- In the top degree the parts cancel.
      have hnm : n l = m.degree := by
        rw [hn]
        dsimp only
        rw [heq, Nat.mul_div_cancel _ (hq l)]
      have hdiv : p ^ d l * n l = N + 1 := by rw [hnm, mul_comm, heq]
      have hε'l : ε' l = ε l := by
        rw [hε']
        dsimp only
        rw [ite_eq_left hdiv]
      have hsm : (p ^ d l • m).degree = N + 1 := by
        rw [map_nsmul, smul_eq_mul, mul_comm, heq]
      have h1 := hε (p ^ d l • m) hsm l
      rw [divCoeff_smul] at h1
      rw [h1, hε'l, hnm, heq, ← coboundary_X_pow_pow_char_pow,
        coeff_smul_pow_char_pow, pow_pow_eq_self_of_pow_eq_self
          (coeff_coboundary_X_pow_pow_char _ _), mul_comm, sub_self]
  obtain ⟨e', he'0, he'⟩ := ih (f - g) γ' hf' hc' hN'
  refine ⟨fun l => e' l + Polynomial.C (ε' l) * Polynomial.X ^ n l, fun l => ?_, fun l => ?_⟩
  · rw [Polynomial.coeff_add, he'0 l, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h0 : n l = 0
    · rw [hε'0 l h0, zero_mul]
    · rw [ite_eq_right (Ne.symm h0), mul_zero]
  · rw [map_add, coboundary_C_mul, ← he' l, Pi.sub_apply, hg]
    ring

end Wound

end Singularity
