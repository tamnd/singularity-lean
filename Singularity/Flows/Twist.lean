/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.PowerSeries.Expand
import Singularity.Statements.Flow
import Singularity.Valuation.TaylorDominantIndex

/-!
# Frobenius twist and perturbation of approximate flows

This file proves Lemma 18.3.8 of Volume 10. Let `v` be a rank one valuation of a field `K` of characteristic `p`, written multiplicatively.

(a) The Frobenius twist of a ring map `θ : K → K[[t]]` is `θ^{[p]}(g)(t) = θ(g)(t^p)`. Its coefficients are `θ^{[p]}_{pm} = θ_m` and `θ^{[p]}_n = 0` for `p ∤ n`. If `θ` is an approximate flow of radius `Λ`, then `θ^{[p]}` is an approximate flow of radius `Λ^{1/p}` with the same constant `c₀`, and the same holds for approximate additive flows.

(b) If `θ` satisfies (F1) and (F2) at `Λ` with constant `c₀`, and `|θ'_m g - θ_m g| Λ^m ≤ ε |g|` for all `g` and `m` with `ε < 1`, then `θ'` satisfies (F1) and (F2) at `Λ` with constant `max(c₀, ε)`. Condition (F3) does not follow and has to be checked for `θ'`.

## Main definitions

* `Singularity.frobeniusTwist p hp θ`: the Frobenius twist `θ^{[p]}`, the map `θ` followed by the substitution `t ↦ t^p`.

## Main results

* `Singularity.coeff_frobeniusTwist`, `Singularity.coeff_mul_frobeniusTwist`, `Singularity.coeff_frobeniusTwist_of_not_dvd`, `Singularity.coeff_one_frobeniusTwist`: the coefficients of `θ^{[p]}`, and `θ^{[p]}_1 = 0`.
* `Singularity.choose_mul_add_mul_cast`, `Singularity.choose_cast_eq_zero_of_not_dvd`: the two consequences of Lucas' theorem used for (F2).
* `Singularity.almostAdditive_frobeniusTwist`: (F2) for `θ` with constant `c₀` gives (F2) for `θ^{[p]}` with the same constant.
* `Singularity.IsApproximateFlow.frobeniusTwist`, `Singularity.IsApproximateAdditiveFlow.frobeniusTwist`: Lemma 18.3.8(a).
* `Singularity.approximateFlow_of_near`, `Singularity.IsApproximateFlow.of_near`: Lemma 18.3.8(b).
-/

open PowerSeries NNReal Filter Topology

namespace Singularity

variable {K : Type*} [Field K]

/-- The Frobenius twist `θ^{[p]}(g)(t) = θ(g)(t^p)` of a ring map `θ : K → K[[t]]`: the map `θ` followed by the substitution `t ↦ t^p`. -/
noncomputable def frobeniusTwist (p : ℕ) (hp : p ≠ 0) (θ : K →+* K⟦X⟧) : K →+* K⟦X⟧ :=
  (PowerSeries.expand p hp).toRingHom.comp θ

section Twist

variable {p : ℕ} (hp : p ≠ 0) (θ : K →+* K⟦X⟧)

theorem frobeniusTwist_apply (g : K) : frobeniusTwist p hp θ g = expand p hp (θ g) := rfl

/-- The coefficients of the Frobenius twist: `θ^{[p]}_n` is `θ_{n/p}` if `p` divides `n`, and `0` otherwise. -/
theorem coeff_frobeniusTwist (g : K) (n : ℕ) :
    coeff n (frobeniusTwist p hp θ g) = if p ∣ n then coeff (n / p) (θ g) else 0 := by
  rw [frobeniusTwist_apply, coeff_expand]

/-- The coefficients of the Frobenius twist: `θ^{[p]}_{pm} = θ_m`. -/
theorem coeff_mul_frobeniusTwist (g : K) (m : ℕ) :
    coeff (p * m) (frobeniusTwist p hp θ g) = coeff m (θ g) := by
  rw [frobeniusTwist_apply, coeff_expand_mul]

/-- The coefficients of the Frobenius twist: `θ^{[p]}_n = 0` if `p` does not divide `n`. -/
theorem coeff_frobeniusTwist_of_not_dvd (g : K) {n : ℕ} (hn : ¬ p ∣ n) :
    coeff n (frobeniusTwist p hp θ g) = 0 := by
  rw [frobeniusTwist_apply, coeff_expand_of_not_dvd p hp _ hn]

/-- For `p ≠ 1` the first coefficient of the Frobenius twist vanishes: `θ^{[p]}_1 = 0`. -/
theorem coeff_one_frobeniusTwist (hp1 : p ≠ 1) (g : K) :
    coeff 1 (frobeniusTwist p hp θ g) = 0 :=
  coeff_frobeniusTwist_of_not_dvd hp θ g fun h => hp1 (Nat.dvd_one.1 h)

/-- The Frobenius twist of a polynomial map is polynomial: if `θ(g) = P(t)`, then `θ^{[p]}(g) = P(t^p)`. -/
theorem frobeniusTwist_eq_coe_expand {g : K} {P : Polynomial K} (h : θ g = (P : K⟦X⟧)) :
    frobeniusTwist p hp θ g = ((Polynomial.expand K p P : Polynomial K) : K⟦X⟧) := by
  ext n
  simp only [coeff_frobeniusTwist, h, Polynomial.coeff_coe,
    Polynomial.coeff_expand (Nat.pos_of_ne_zero hp)]

variable (v : Valuation K ℝ≥0) {Λ : ℝ≥0}

/-- Condition (F1) for `θ` at `Λ` gives (F1) for `θ^{[p]}` at `Λ^{1/p}`. -/
theorem lt_frobeniusTwist
    (hlt : ∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g) :
    ∀ g : K, g ≠ 0 → ∀ n : ℕ, 0 < n →
      v (coeff n (frobeniusTwist p hp θ g)) * (Λ ^ (p⁻¹ : ℝ)) ^ n < v g := by
  intro g hg n hn
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [coeff_mul_frobeniusTwist, pow_mul, NNReal.rpow_inv_natCast_pow _ hp]
    exact hlt g hg m (Nat.pos_of_ne_zero fun hm => by simp [hm] at hn)
  · rw [coeff_frobeniusTwist_of_not_dvd hp θ g hd, v.map_zero, zero_mul]
    exact v.pos_iff.2 hg

/-- Condition (F3) for `θ` at `Λ` gives (F3) for `θ^{[p]}` at `Λ^{1/p}`. -/
theorem sharp_frobeniusTwist
    (hsharp : ∀ Λ₁ : ℝ≥0, Λ < Λ₁ → ∃ g : K, g ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧
      v g ≤ v (coeff m (θ g)) * Λ₁ ^ m) :
    ∀ Λ₁ : ℝ≥0, Λ ^ (p⁻¹ : ℝ) < Λ₁ → ∃ g : K, g ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧
      v g ≤ v (coeff n (frobeniusTwist p hp θ g)) * Λ₁ ^ n := by
  intro Λ₁ h
  have hlt : Λ < Λ₁ ^ p :=
    calc Λ = (Λ ^ (p⁻¹ : ℝ)) ^ p := (NNReal.rpow_inv_natCast_pow Λ hp).symm
      _ < Λ₁ ^ p := pow_lt_pow_left₀ h zero_le hp
  obtain ⟨g, hg, m, hm, hle⟩ := hsharp _ hlt
  refine ⟨g, hg, p * m, Nat.mul_pos (Nat.pos_of_ne_zero hp) hm, ?_⟩
  rwa [coeff_mul_frobeniusTwist, pow_mul]

/-- Condition (F4) for `θ` at `Λ` gives (F4) for `θ^{[p]}` at `Λ^{1/p}`. -/
theorem tendsto_frobeniusTwist (g : K)
    (h : Tendsto (fun m : ℕ => v (coeff m (θ g)) * Λ ^ m) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => v (coeff n (frobeniusTwist p hp θ g)) * (Λ ^ (p⁻¹ : ℝ)) ^ n)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.comp (Nat.tendsto_div_const_atTop hp)) (fun _ => zero_le) fun n => ?_
  change _ ≤ v (coeff (n / p) (θ g)) * Λ ^ (n / p)
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp), coeff_mul_frobeniusTwist, pow_mul,
      NNReal.rpow_inv_natCast_pow _ hp]
  · rw [coeff_frobeniusTwist_of_not_dvd hp θ g hd, v.map_zero, zero_mul]
    exact zero_le

/-- Lucas' theorem in characteristic `p`: `binom(pm + pl, pl) = binom(m + l, l)` in `K`. -/
theorem choose_mul_add_mul_cast [Fact p.Prime] [CharP K p] (m l : ℕ) :
    ((p * m + p * l).choose (p * l) : K) = ((m + l).choose l : K) := by
  rw [← mul_add]
  exact CharP.natCast_eq_natCast' K p Choose.choose_mul_mul_modEq_choose_nat

/-- Lucas' theorem in characteristic `p`: `binom(n, c) = 0` in `K` if `p` divides `n` but not `c`. -/
theorem choose_cast_eq_zero_of_not_dvd [Fact p.Prime] [CharP K p] {n c : ℕ} (hn : p ∣ n)
    (hc : ¬ p ∣ c) :
    (n.choose c : K) = 0 := by
  rw [CharP.natCast_eq_natCast' K p (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n)
    (k := c)), Nat.mod_eq_zero_of_dvd hn,
    Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero fun h => hc (Nat.dvd_of_mod_eq_zero h)),
    zero_mul, Nat.cast_zero]

/-- Condition (F2) for `θ` at `Λ` with constant `c₀` gives (F2) for `θ^{[p]}` at `Λ^{1/p}` with the same constant. -/
theorem almostAdditive_frobeniusTwist [Fact p.Prime] [CharP K p] {c₀ : ℝ≥0}
    (hc : ∀ (g : K) (l m : ℕ),
      v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) * coeff (m + l) (θ g)) *
        Λ ^ (m + l) ≤ c₀ * v g)
    (g : K) (c a : ℕ) :
    v (coeff a (frobeniusTwist p hp θ (coeff c (frobeniusTwist p hp θ g))) -
        ((a + c).choose c : K) * coeff (a + c) (frobeniusTwist p hp θ g)) *
      (Λ ^ (p⁻¹ : ℝ)) ^ (a + c) ≤ c₀ * v g := by
  by_cases hca : p ∣ c ∧ p ∣ a
  · obtain ⟨⟨l, rfl⟩, ⟨m, rfl⟩⟩ := hca
    rw [choose_mul_add_mul_cast, ← mul_add]
    simp only [coeff_mul_frobeniusTwist]
    rw [pow_mul, NNReal.rpow_inv_natCast_pow _ hp]
    exact hc g l m
  · have h1 : coeff a (frobeniusTwist p hp θ (coeff c (frobeniusTwist p hp θ g))) = 0 := by
      by_cases hc' : p ∣ c
      · exact coeff_frobeniusTwist_of_not_dvd hp θ _ fun ha => hca ⟨hc', ha⟩
      · rw [coeff_frobeniusTwist_of_not_dvd hp θ g hc', map_zero, map_zero]
    have h2 : ((a + c).choose c : K) * coeff (a + c) (frobeniusTwist p hp θ g) = 0 := by
      by_cases hd : p ∣ a + c
      · have hc' : ¬ p ∣ c := fun hc' => hca ⟨hc', by simpa using Nat.dvd_sub hd hc'⟩
        rw [choose_cast_eq_zero_of_not_dvd hd hc', zero_mul]
      · rw [coeff_frobeniusTwist_of_not_dvd hp θ g hd, mul_zero]
    rw [h1, h2, sub_zero, v.map_zero, zero_mul]
    exact zero_le

end Twist

/-- Lemma 18.3.8(a): the Frobenius twist `θ^{[p]}` of an approximate flow `θ` of radius `Λ` is an approximate flow of radius `Λ^{1/p}`. By `almostAdditive_frobeniusTwist` it has the same constant `c₀`. -/
theorem IsApproximateFlow.frobeniusTwist {p : ℕ} (hp : p ≠ 0) [Fact p.Prime] [CharP K p]
    {v : Valuation K ℝ≥0} {θ : K →+* K⟦X⟧} {Λ : ℝ≥0} (h : IsApproximateFlow v θ Λ) :
    IsApproximateFlow v (Singularity.frobeniusTwist p hp θ) (Λ ^ (p⁻¹ : ℝ)) where
  pos := NNReal.rpow_pos h.pos
  constantCoeff_eq g := by rw [frobeniusTwist_apply, constantCoeff_expand, h.constantCoeff_eq]
  lt := lt_frobeniusTwist hp θ v h.lt
  almostAdditive := by
    obtain ⟨c₀, hc₀, hc⟩ := h.almostAdditive
    exact ⟨c₀, hc₀, almostAdditive_frobeniusTwist hp θ v hc⟩
  sharp := sharp_frobeniusTwist hp θ v h.sharp

/-- Lemma 18.3.8(a): the Frobenius twist `θ^{[p]}` of an approximate additive flow `θ` of radius `Λ` is an approximate additive flow of radius `Λ^{1/p}`, with the same `p`-basis in (F5). -/
theorem IsApproximateAdditiveFlow.frobeniusTwist {p : ℕ} (hp : p ≠ 0) [Fact p.Prime] [CharP K p]
    {v : Valuation K ℝ≥0} {θ : K →+* K⟦X⟧} {Λ : ℝ≥0}
    (h : IsApproximateAdditiveFlow p v θ Λ) :
    IsApproximateAdditiveFlow p v (Singularity.frobeniusTwist p hp θ) (Λ ^ (p⁻¹ : ℝ)) where
  toIsApproximateFlow := h.toIsApproximateFlow.frobeniusTwist hp
  tendsto g := tendsto_frobeniusTwist hp θ v g (h.tendsto g)
  polynomial := by
    obtain ⟨d, τ, hτ, hP⟩ := h.polynomial
    refine ⟨d, τ, hτ, fun i => ?_⟩
    obtain ⟨P, hP⟩ := hP i
    exact ⟨Polynomial.expand K p P, frobeniusTwist_eq_coe_expand hp θ hP⟩

section Perturbation

variable (v : Valuation K ℝ≥0)

theorem valuation_add_mul_le (x y : K) (L : ℝ≥0) : v (x + y) * L ≤ max (v x * L) (v y * L) := by
  rw [← max_mul_of_nonneg _ _ zero_le]
  exact mul_le_mul_of_nonneg_right (v.map_add x y) zero_le

theorem valuation_sub_mul_le (x y : K) (L : ℝ≥0) : v (x - y) * L ≤ max (v x * L) (v y * L) := by
  rw [← max_mul_of_nonneg _ _ zero_le]
  exact mul_le_mul_of_nonneg_right (v.map_sub x y) zero_le

variable {θ θ' : K →+* K⟦X⟧} {Λ ε c₀ : ℝ≥0}

/-- Lemma 18.3.8(b): let `θ` satisfy (F1) and (F2) at `Λ` with constant `c₀`, and let `θ'` be a ring map with `|θ'_m g - θ_m g| Λ^m ≤ ε |g|` for all `g` and `m`, where `ε < 1`. Then `θ'` satisfies (F1) and (F2) at `Λ`, with constant `max(c₀, ε)`. -/
theorem approximateFlow_of_near (h0 : ∀ g : K, constantCoeff (θ g) = g)
    (hlt : ∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g)
    (hc : ∀ (g : K) (l m : ℕ),
      v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) * coeff (m + l) (θ g)) *
        Λ ^ (m + l) ≤ c₀ * v g)
    (hε : ε < 1)
    (hnear : ∀ (g : K) (m : ℕ), v (coeff m (θ' g) - coeff m (θ g)) * Λ ^ m ≤ ε * v g) :
    (∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m → v (coeff m (θ' g)) * Λ ^ m < v g) ∧
      ∀ (g : K) (l m : ℕ),
        v (coeff m (θ' (coeff l (θ' g))) - ((m + l).choose l : K) * coeff (m + l) (θ' g)) *
          Λ ^ (m + l) ≤ max c₀ ε * v g := by
  have hθ : ∀ (h : K) (m : ℕ), v (coeff m (θ h)) * Λ ^ m ≤ v h := by
    intro h m
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [coeff_zero_eq_constantCoeff_apply, h0, pow_zero, mul_one]
    · exact (hlt h hh m hm).le
  have hsplit : ∀ (g : K) (m : ℕ),
      coeff m (θ' g) = (coeff m (θ' g) - coeff m (θ g)) + coeff m (θ g) :=
    fun _ _ => (sub_add_cancel _ _).symm
  have hθ' : ∀ (h : K) (m : ℕ), v (coeff m (θ' h)) * Λ ^ m ≤ v h := by
    intro h m
    rw [hsplit]
    exact (valuation_add_mul_le v _ _ _).trans
      (max_le ((hnear h m).trans (mul_le_of_le_one_left' hε.le)) (hθ h m))
  refine ⟨fun g hg m hm => ?_, fun g l m => ?_⟩
  · rw [hsplit]
    exact (valuation_add_mul_le v _ _ _).trans_lt (max_lt
      ((hnear g m).trans_lt (mul_lt_of_lt_one_left (v.pos_iff.2 hg) hε)) (hlt g hg m hm))
  have hε' : ∀ g : K, ε * v g ≤ max c₀ ε * v g :=
    fun g => mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
  have key : coeff m (θ' (coeff l (θ' g))) - ((m + l).choose l : K) * coeff (m + l) (θ' g) =
      ((coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) * coeff (m + l) (θ g)) +
          coeff m (θ' (coeff l (θ' g) - coeff l (θ g))) +
          (coeff m (θ' (coeff l (θ g))) - coeff m (θ (coeff l (θ g))))) -
        ((m + l).choose l : K) * (coeff (m + l) (θ' g) - coeff (m + l) (θ g)) := by
    simp only [map_sub]
    ring
  rw [key]
  refine (valuation_sub_mul_le v _ _ _).trans (max_le ((valuation_add_mul_le v _ _ _).trans
    (max_le ((valuation_add_mul_le v _ _ _).trans (max_le ?_ ?_)) ?_)) ?_)
  · exact (hc g l m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)
  · calc v (coeff m (θ' (coeff l (θ' g) - coeff l (θ g)))) * Λ ^ (m + l)
        = v (coeff m (θ' (coeff l (θ' g) - coeff l (θ g)))) * Λ ^ m * Λ ^ l := by
          rw [pow_add, mul_assoc]
      _ ≤ v (coeff l (θ' g) - coeff l (θ g)) * Λ ^ l :=
          mul_le_mul_of_nonneg_right (hθ' _ m) zero_le
      _ ≤ max c₀ ε * v g := (hnear g l).trans (hε' g)
  · calc v (coeff m (θ' (coeff l (θ g))) - coeff m (θ (coeff l (θ g)))) * Λ ^ (m + l)
        = v (coeff m (θ' (coeff l (θ g))) - coeff m (θ (coeff l (θ g)))) * Λ ^ m * Λ ^ l := by
          rw [pow_add, mul_assoc]
      _ ≤ ε * v (coeff l (θ g)) * Λ ^ l := mul_le_mul_of_nonneg_right (hnear _ m) zero_le
      _ = ε * (v (coeff l (θ g)) * Λ ^ l) := mul_assoc _ _ _
      _ ≤ ε * v g := mul_le_mul_of_nonneg_left (hθ g l) zero_le
      _ ≤ max c₀ ε * v g := hε' g
  · rw [v.map_mul, mul_assoc]
    exact (mul_le_of_le_one_left' (valuation_natCast_le_one v _)).trans
      ((hnear g (m + l)).trans (hε' g))

/-- Lemma 18.3.8(b) for an approximate flow: a ring map `θ'` with `θ'_0 = id` and `|θ'_m g - θ_m g| Λ^m ≤ ε |g|`, `ε < 1`, is an approximate flow of radius `Λ` as soon as it satisfies (F3), which does not follow from the bound. -/
theorem IsApproximateFlow.of_near (h : IsApproximateFlow v θ Λ)
    (h0 : ∀ g : K, constantCoeff (θ' g) = g) (hε : ε < 1)
    (hnear : ∀ (g : K) (m : ℕ), v (coeff m (θ' g) - coeff m (θ g)) * Λ ^ m ≤ ε * v g)
    (hsharp : ∀ Λ₁ : ℝ≥0, Λ < Λ₁ → ∃ g : K, g ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧
      v g ≤ v (coeff m (θ' g)) * Λ₁ ^ m) :
    IsApproximateFlow v θ' Λ := by
  obtain ⟨c₀, hc₀, hc⟩ := h.almostAdditive
  obtain ⟨hlt, hc'⟩ := approximateFlow_of_near v h.constantCoeff_eq h.lt hc hε hnear
  exact ⟨h.pos, h0, hlt, ⟨max c₀ ε, max_lt hc₀ hε, hc'⟩, hsharp⟩

end Perturbation

end Singularity
