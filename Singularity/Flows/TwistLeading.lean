/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.ArcPoint
import Singularity.Flows.CorankOneFrobenius
import Singularity.Flows.Twist

/-!
# The leading coefficient of a Frobenius twist

This file proves Example 18.5.2 of Volume 10. Let `θ` be an approximate flow of radius `Λ` on a field `K` of characteristic `p`, with leading index `m₀` and leading coefficient `θ_{m₀}` (Proposition 18.4.1). By Lemma 18.3.8(a) the Frobenius twist `θ^{[p]}(g)(t) = θ(g)(t^p)` is an approximate flow of radius `Λ^{1/p}`. Its coefficients are `θ^{[p]}_{pm} = θ_m` and `θ^{[p]}_n = 0` for `p ∤ n`, so its leading index is `p m₀` and its leading coefficient is the same derivation `θ_{m₀}`. If `θ` is iterative, so is `θ^{[p]}`, by Lucas' theorem. Twisting `e` times gives an approximate flow of radius `Λ^{1/p^e}` with leading index `p^e m₀`.

For the translation `θ(g)(t) = g(x, y + t)` of Example 18.3.9, of radius `e^{-1}` and leading index `1`, the twist has leading index `p` and leading coefficient `∂_y`, and Corollary 18.4.2 for the twist reads `|∂_y g| < (e^{-1/p})^{-p} |g| = e |g|`. Twisting `e` times gives an iterative approximate additive flow with leading index `p^e`. So the leading index of an iterative flow can be any power of `p`, and the derivation a flow defines is its leading coefficient, not its first coefficient.

## Main results

* `Singularity.IsApproximateFlow.leadingIndex_frobeniusTwist`: the leading index of `θ^{[p]}` is `p m₀`.
* `Singularity.IsApproximateFlow.leadingDerivation_frobeniusTwist`: the leading coefficient of `θ^{[p]}` is that of `θ`.
* `Singularity.IsApproximateFlow.isIterative_frobeniusTwist`: the twist of an iterative flow is iterative.
* `Singularity.IsApproximateFlow.iterateTwist`, `Singularity.IsApproximateAdditiveFlow.iterateTwist`: the `e`-fold twist is an approximate (additive) flow of radius `Λ^{1/p^e}`.
* `Singularity.IsApproximateFlow.leadingIndex_iterateTwist`: its leading index is `p^e m₀`.
* `Singularity.CorankOne.leadingIndex_twist`, `Singularity.CorankOne.leadingDerivation_twist`, `Singularity.CorankOne.derivY_lt`: Example 18.5.2 for the corank one point, leading index `p`, leading coefficient `∂_y`, and `|∂_y g| < e |g|`.
* `Singularity.CorankOne.leadingIndex_iterateTwist`: Example 18.5.2, twisting `e` times gives an iterative approximate additive flow with leading index `p^e`.
-/

open PowerSeries NNReal

namespace Singularity

section Twist

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {θ : K →+* K⟦X⟧} {Λ : ℝ≥0} {p : ℕ}
  (hp : p ≠ 0) [Fact p.Prime] [CharP K p]

namespace IsApproximateFlow

/-- `θ^{[p]}_{pm} = θ_m`, for the Hasse-Schmidt maps of the flows. -/
theorem frobeniusTwist_coeff_mul (h : IsApproximateFlow v θ Λ) (m : ℕ) :
    (h.frobeniusTwist hp).toHasseSchmidtMap.coeff (p * m) = h.toHasseSchmidtMap.coeff m :=
  AddMonoidHom.ext fun g => coeff_mul_frobeniusTwist hp θ g m

/-- `θ^{[p]}_n = 0` for `p ∤ n`, for the Hasse-Schmidt maps of the flows. -/
theorem frobeniusTwist_coeff_of_not_dvd (h : IsApproximateFlow v θ Λ) {n : ℕ} (hn : ¬ p ∣ n) :
    (h.frobeniusTwist hp).toHasseSchmidtMap.coeff n = 0 :=
  AddMonoidHom.ext fun g => coeff_frobeniusTwist_of_not_dvd hp θ g hn

/-- Example 18.5.2: the leading index of the Frobenius twist `θ^{[p]}` is `p m₀`. -/
theorem leadingIndex_frobeniusTwist (h : IsApproximateFlow v θ Λ) :
    (h.frobeniusTwist hp).toHasseSchmidtMap.leadingIndex
        (h.frobeniusTwist hp).exists_coeff_ne_zero =
      p * h.toHasseSchmidtMap.leadingIndex h.exists_coeff_ne_zero := by
  have h0 := h.toHasseSchmidtMap.leadingIndex_pos h.exists_coeff_ne_zero
  have h1 := h.toHasseSchmidtMap.coeff_leadingIndex_ne_zero h.exists_coeff_ne_zero
  have h0' := (h.frobeniusTwist hp).toHasseSchmidtMap.leadingIndex_pos
    (h.frobeniusTwist hp).exists_coeff_ne_zero
  have h1' := (h.frobeniusTwist hp).toHasseSchmidtMap.coeff_leadingIndex_ne_zero
    (h.frobeniusTwist hp).exists_coeff_ne_zero
  refine le_antisymm (Nat.sInf_le ⟨Nat.mul_pos (Nat.pos_of_ne_zero hp) h0, ?_⟩) ?_
  · rwa [h.frobeniusTwist_coeff_mul hp]
  · set n := (h.frobeniusTwist hp).toHasseSchmidtMap.leadingIndex
      (h.frobeniusTwist hp).exists_coeff_ne_zero
    by_cases hdvd : p ∣ n
    · obtain ⟨m, hm⟩ := hdvd
      rw [hm, h.frobeniusTwist_coeff_mul hp] at h1'
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · rw [hm0, mul_zero] at hm
          omega
        · exact hm0
      rw [hm]
      exact Nat.mul_le_mul_left p (Nat.sInf_le ⟨hm0, h1'⟩)
    · exact absurd (h.frobeniusTwist_coeff_of_not_dvd hp hdvd) h1'

/-- Example 18.5.2: the leading coefficient of the Frobenius twist `θ^{[p]}` is the leading coefficient of `θ`, `θ^{[p]}_{p m₀} = θ_{m₀}`. -/
theorem leadingDerivation_frobeniusTwist (h : IsApproximateFlow v θ Λ) :
    (h.frobeniusTwist hp).toHasseSchmidtMap.leadingDerivation
        (h.frobeniusTwist hp).exists_coeff_ne_zero =
      h.toHasseSchmidtMap.leadingDerivation h.exists_coeff_ne_zero := by
  ext g
  rw [HasseSchmidtMap.leadingDerivation_apply, HasseSchmidtMap.leadingDerivation_apply,
    h.leadingIndex_frobeniusTwist hp, h.frobeniusTwist_coeff_mul hp]

/-- The Frobenius twist of an iterative flow is iterative: `θ^{[p]}_a θ^{[p]}_c = C(a + c, c) θ^{[p]}_{a + c}`, by Lucas' theorem. -/
theorem isIterative_frobeniusTwist (h : IsApproximateFlow v θ Λ)
    (hit : h.toHasseSchmidtMap.IsIterative) : (h.frobeniusTwist hp).toHasseSchmidtMap.IsIterative := by
  intro a c g
  simp only [HasseSchmidtMap.coeff_apply]
  change coeff a (Singularity.frobeniusTwist p hp θ (coeff c (Singularity.frobeniusTwist p hp θ g))) =
    ((a + c).choose c : K) * coeff (a + c) (Singularity.frobeniusTwist p hp θ g)
  by_cases hca : p ∣ c ∧ p ∣ a
  · obtain ⟨⟨l, rfl⟩, ⟨m, rfl⟩⟩ := hca
    rw [choose_mul_add_mul_cast (K := K) m l, ← mul_add]
    simp only [coeff_mul_frobeniusTwist]
    exact hit m l g
  · have h1 : coeff a (Singularity.frobeniusTwist p hp θ (coeff c (Singularity.frobeniusTwist p hp θ g))) = 0 := by
      by_cases hc' : p ∣ c
      · exact coeff_frobeniusTwist_of_not_dvd hp θ _ fun ha => hca ⟨hc', ha⟩
      · rw [coeff_frobeniusTwist_of_not_dvd hp θ g hc', map_zero, map_zero]
    rw [h1]
    by_cases hd : p ∣ a + c
    · have hc' : ¬ p ∣ c := fun hc' => hca ⟨hc', by simpa using Nat.dvd_sub hd hc'⟩
      rw [choose_cast_eq_zero_of_not_dvd hd hc', zero_mul]
    · rw [coeff_frobeniusTwist_of_not_dvd hp θ g hd, mul_zero]

/-- Example 18.5.2: the `e`-fold Frobenius twist of an approximate flow of radius `Λ` is an approximate flow of radius `Λ^{1/p^e}`. -/
theorem iterateTwist (h : IsApproximateFlow v θ Λ) (e : ℕ) :
    IsApproximateFlow v ((Singularity.frobeniusTwist p hp)^[e] θ) (Λ ^ ((p⁻¹ : ℝ) ^ e)) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [Function.iterate_succ_apply', pow_succ, NNReal.rpow_mul]
    exact ih.frobeniusTwist hp

/-- The leading index depends only on the ring map `θ`, not on the radius. -/
theorem leadingIndex_congr {θ' : K →+* K⟦X⟧} {Λ' : ℝ≥0} (h : IsApproximateFlow v θ Λ)
    (h' : IsApproximateFlow v θ' Λ') (hθ : θ = θ') :
    h.toHasseSchmidtMap.leadingIndex h.exists_coeff_ne_zero =
      h'.toHasseSchmidtMap.leadingIndex h'.exists_coeff_ne_zero := by
  subst hθ
  rfl

/-- Example 18.5.2: the `e`-fold Frobenius twist has leading index `p^e m₀`. -/
theorem leadingIndex_iterateTwist (h : IsApproximateFlow v θ Λ) (e : ℕ) :
    (h.iterateTwist hp e).toHasseSchmidtMap.leadingIndex
        (h.iterateTwist hp e).exists_coeff_ne_zero =
      p ^ e * h.toHasseSchmidtMap.leadingIndex h.exists_coeff_ne_zero := by
  induction e with
  | zero => rw [leadingIndex_congr (h.iterateTwist hp 0) h rfl, pow_zero, one_mul]
  | succ e ih =>
    rw [leadingIndex_congr (h.iterateTwist hp (e + 1)) ((h.iterateTwist hp e).frobeniusTwist hp)
      (Function.iterate_succ_apply' _ _ _), leadingIndex_frobeniusTwist hp (h.iterateTwist hp e), ih,
      pow_succ, mul_comm _ p, mul_assoc]

/-- The `e`-fold Frobenius twist of an iterative flow is iterative. -/
theorem isIterative_iterateTwist (h : IsApproximateFlow v θ Λ)
    (hit : h.toHasseSchmidtMap.IsIterative) (e : ℕ) :
    (h.iterateTwist hp e).toHasseSchmidtMap.IsIterative := by
  induction e with
  | zero => exact hit
  | succ e ih =>
    have h2 := (h.iterateTwist hp e).isIterative_frobeniusTwist hp ih
    intro m l g
    have h3 := h2 m l g
    simp only [HasseSchmidtMap.coeff_apply] at h3 ⊢
    change coeff m ((Singularity.frobeniusTwist p hp)^[e + 1] θ (coeff l ((Singularity.frobeniusTwist p hp)^[e + 1] θ g))) =
      _ * coeff (m + l) ((Singularity.frobeniusTwist p hp)^[e + 1] θ g)
    rw [Function.iterate_succ_apply']
    exact h3

end IsApproximateFlow

/-- Example 18.5.2: the `e`-fold Frobenius twist of an approximate additive flow of radius `Λ` is an approximate additive flow of radius `Λ^{1/p^e}`. -/
theorem IsApproximateAdditiveFlow.iterateTwist (h : IsApproximateAdditiveFlow p v θ Λ) (e : ℕ) :
    IsApproximateAdditiveFlow p v ((Singularity.frobeniusTwist p hp)^[e] θ) (Λ ^ ((p⁻¹ : ℝ) ^ e)) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [Function.iterate_succ_apply', pow_succ, NNReal.rpow_mul]
    exact ih.frobeniusTwist hp

end Twist

namespace CorankOne

open RatFuncTranslation HahnSeries Charts

variable {κ : Type*} [Field κ] [IsAlgClosed κ] {k : Type*} [Field k] [Algebra k κ] {ℓ : ℕ → ℕ}
  (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime) (hchar : ∀ m, (ℓ m : k) ≠ 0)
  {p : ℕ} (hp : p ≠ 0) [Fact p.Prime] [CharP k p]

/-- The translation along `y` has leading index `1` as an approximate flow. -/
theorem leadingIndex_translation :
    (translation_isApproximateFlow (κ := κ) hℓ hprime hchar).toHasseSchmidtMap.leadingIndex
      (translation_isApproximateFlow hℓ hprime hchar).exists_coeff_ne_zero = 1 :=
  translation_leadingIndex

/-- Example 18.5.2: the Frobenius twist of the translation along `y` has leading index `p`. -/
theorem leadingIndex_twist :
    ((translation_isApproximateFlow (κ := κ) hℓ hprime hchar).frobeniusTwist hp).toHasseSchmidtMap.leadingIndex
      ((translation_isApproximateFlow hℓ hprime hchar).frobeniusTwist hp).exists_coeff_ne_zero = p := by
  rw [IsApproximateFlow.leadingIndex_frobeniusTwist hp
      (translation_isApproximateFlow (κ := κ) hℓ hprime hchar),
    leadingIndex_translation (κ := κ) hℓ hprime hchar, mul_one]

/-- Example 18.5.2: the leading coefficient of the Frobenius twist of the translation along `y` is `∂_y`. -/
theorem leadingDerivation_twist (g : RatFunc (RatFunc k)) :
    ((translation_isApproximateFlow (κ := κ) hℓ hprime hchar).frobeniusTwist hp).toHasseSchmidtMap.leadingDerivation
      ((translation_isApproximateFlow hℓ hprime hchar).frobeniusTwist hp).exists_coeff_ne_zero g =
      derivY g := by
  rw [IsApproximateFlow.leadingDerivation_frobeniusTwist hp
      (translation_isApproximateFlow (κ := κ) hℓ hprime hchar),
    HasseSchmidtMap.leadingDerivation_apply, leadingIndex_translation (κ := κ) hℓ hprime hchar]
  rfl

include hchar hp in
/-- Example 18.5.2: Corollary 18.4.2 for the twist of the translation along `y`, of radius `e^{-1/p}` and leading index `p`, reads `|∂_y g| < (e^{-1/p})^{-p} |g| = e |g|`, that is `|∂_y g| |x| < |g|`. -/
theorem derivY_lt {g : RatFunc (RatFunc k)} (hg : g ≠ 0) :
    absVal.comap (ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
        fun _ hP => eval₂_ne_zero hℓ hprime hP) (derivY g) *
      absVal (single (1 : ℝ) (1 : κ)) <
      absVal.comap (ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
        fun _ hP => eval₂_ne_zero hℓ hprime hP) g := by
  have h := ((translation_isApproximateFlow (κ := κ) hℓ hprime hchar).frobeniusTwist
    hp).leadingDerivation_lt hg
  rw [leadingDerivation_twist (κ := κ) hℓ hprime hchar hp,
    leadingIndex_twist (κ := κ) hℓ hprime hchar hp, NNReal.rpow_inv_natCast_pow _ hp] at h
  exact h

/-- Example 18.5.2: twisting the translation along `y` `e` times gives an iterative approximate additive flow of radius `e^{-1/p^e}` whose leading index is `p^e`. So the leading index of an iterative flow can be any power of `p`. -/
theorem leadingIndex_iterateTwist (hk : IsFFiniteField k p) (e : ℕ) :
    IsApproximateAdditiveFlow p (absVal.comap (ev (embed (k := k) κ)
        (tail κ (expo_strictMono hℓ hprime) 0) fun _ hP => eval₂_ne_zero hℓ hprime hP))
      ((Singularity.frobeniusTwist p hp)^[e] translate)
      (absVal (single (1 : ℝ) (1 : κ)) ^ ((p⁻¹ : ℝ) ^ e)) ∧
    ((translation_isApproximateFlow (κ := κ) hℓ hprime hchar).iterateTwist hp e).toHasseSchmidtMap.IsIterative ∧
    ((translation_isApproximateFlow (κ := κ) hℓ hprime hchar).iterateTwist hp e).toHasseSchmidtMap.leadingIndex
      ((translation_isApproximateFlow hℓ hprime hchar).iterateTwist hp e).exists_coeff_ne_zero = p ^ e := by
  refine ⟨(translation_isApproximateAdditiveFlow hℓ hprime hchar hk).iterateTwist hp e,
    (translation_isApproximateFlow hℓ hprime hchar).isIterative_iterateTwist hp
      translation_isIterative e, ?_⟩
  rw [IsApproximateFlow.leadingIndex_iterateTwist hp
      (translation_isApproximateFlow (κ := κ) hℓ hprime hchar) e,
    leadingIndex_translation (κ := κ) hℓ hprime hchar, mul_one]

end CorankOne

end Singularity
