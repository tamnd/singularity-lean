/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Vieta
import Singularity.Flows.TranslationPBasis

/-!
# The tame coordinate theorem for a rational function field

This file proves Theorem 19.2.6 of Volume 10 when `K = M(y)`, in the abstract form of `Singularity.Flows.Translation`. Let `F` be a field, `Ω` an algebraically closed field with a valuation `v : Ω → ℝ≥0`, `φ : F → Ω` a ring map and `y ∈ Ω` transcendental over `F`. The field `F(Y)` gets the valuation `|g| = v(g(y))`. In the book `F = M = k(x_1, ..., x_{n-1})`, the roots of the polynomials `P^φ` are the elements of `M̄`, and `ρ = dist(y, C)` for the closure `C` of `M̄`.

Suppose that every root `α` of every nonzero `P^φ` has `|y - α| > ρ`, which follows from hypothesis (b) of the book, and that for every `Λ₁ > ρ` some root `α` has `|y - α| ≤ Λ₁`, which holds since `M̄` is dense in `C`. Then the translation `θ(g)(t) = g(Y + t)` is an approximate flow of radius `ρ`, and an approximate additive flow when `F` is F-finite. Example 18.3.9 needs a root strictly nearer to `y` than the other roots of its polynomial; Step 5 of the proof of Theorem 19.2.6 removes this condition.

## Main results

* `Singularity.RatFuncTranslation.exists_le_valuation_coeff_taylor`: Step 5 of the proof. For a polynomial `P` over `Ω` with a root `α₀` and `P(y) ≠ 0` there is `m > 0` with `|P(y)| ≤ |D_m P(y)| |y - α₀|^m`, where `D_m P(y)` is the coefficient of `t^m` in `P(y + t)`.
* `Singularity.RatFuncTranslation.tameCoordinate_isApproximateFlow` and `Singularity.RatFuncTranslation.tameCoordinate_radius`: the translation is an approximate flow of radius `ρ`, with `c₀ = 0`.
* `Singularity.RatFuncTranslation.tameCoordinate_isApproximateAdditiveFlow`: Theorem 19.2.6 for `K = M(y)`, the translation is an approximate additive flow of radius `ρ`.

## Proof

The book's Step 5. Let `μ` be the least distance `|y - α|` over the roots `α` of `P`, and `S` the roots at distance `μ`, with `m = |S|`. Write `P(y + t) = a B(t) A(t)` with `B = ∏_{α ∈ S} ((y - α) + t)` and `A` the product over the other roots. Then `B` is monic of degree `m` with `|B_i| μ^i ≤ μ^m`, and `A` is dominated at some `c > μ`. In the coefficient `∑_{i ≤ m} B_i A_{m - i}` of `t^m` in `B A`, the term `B_m A_0 = A_0` is strictly larger than the others, so `|D_m P(y)| = |a| |A_0|`, while `|P(y)| = |a| |A_0| μ^m`.

The book proves the theorem for every finite separable extension `K` of `M(y)` inside the closure of `C(y)`. Steps 1 and 2 of that proof, the extension of the translation to the closure, are in `Known/TameClosure.lean`. Steps 3 to 5, the restriction to `K` through a `p`-basis, are in `Known/TameRestrict.lean`.
-/

open Polynomial NNReal Singularity.Algebra

noncomputable section

namespace Singularity

namespace RatFuncTranslation

section Step5

variable {L : Type*} [Field L] {v : Valuation L ℝ≥0}

/-- **Theorem 19.2.6, Step 5.** If `α₀` is a root of `P` and `P(y) ≠ 0`, there is `m > 0` with `|P(y)| ≤ |D_m P(y)| |y - α₀|^m`. Here `m` is the number of roots at the least distance from `y`. -/
theorem exists_le_valuation_coeff_taylor [IsAlgClosed L] {P : L[X]} {y α₀ : L}
    (hα₀ : α₀ ∈ P.roots) (hy : P.eval y ≠ 0) :
    ∃ m, 0 < m ∧ v (P.eval y) ≤ v ((taylor y P).coeff m) * v (y - α₀) ^ m := by
  classical
  obtain ⟨α₁, hα₁, hmin⟩ := Finset.exists_min_image P.roots.toFinset (fun α => v (y - α))
    ⟨α₀, Multiset.mem_toFinset.2 hα₀⟩
  rw [Multiset.mem_toFinset] at hα₁
  obtain ⟨μ, hμ⟩ : ∃ μ, v (y - α₁) = μ := ⟨_, rfl⟩
  have hle : ∀ α ∈ P.roots, μ ≤ v (y - α) := fun α hα => by
    rw [← hμ]
    exact hmin α (Multiset.mem_toFinset.2 hα)
  have hμ0 : 0 < μ := by
    rw [← hμ]
    refine v.pos_iff.2 fun h => hy ?_
    rw [sub_eq_zero.1 h]
    exact (mem_roots'.1 hα₁).2
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = P.roots.filter fun α => v (y - α) = μ := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s, s = P.roots.filter fun α => ¬v (y - α) = μ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : L[X], B = (s₁.map fun α => X + C (y - α)).prod := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : L[X], A = (s₂.map fun α => X + C (y - α)).prod := ⟨_, rfl⟩
  have hP : P = C P.leadingCoeff * ((s₁ + s₂).map fun α => X - C α).prod := by
    rw [hs₁, hs₂, Multiset.filter_add_not]
    exact (C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree).symm
  have htaylor : taylor y P = C P.leadingCoeff * (B * A) := by
    have ht : ∀ Q, taylor y Q = taylorAlgHom y Q := fun _ => rfl
    conv_lhs => rw [hP]
    rw [ht, map_mul, ← ht, taylor_C, Multiset.map_add, Multiset.prod_add, map_mul,
      map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map, hA, hB]
    congr 3 <;> refine Multiset.map_congr rfl fun α _ => ?_ <;>
      simp only [Function.comp_apply, map_sub, ← ht, taylor_X, taylor_C] <;> ring
  -- Both factors are dominated: `B` at `μ`, `A` at some `c > μ`.
  have hdom : ∀ (s : Multiset L) (c : ℝ≥0), (∀ α ∈ s, c ≤ v (y - α)) → ∀ i,
      v (((s.map fun α => X + C (y - α)).prod).coeff i) * c ^ i ≤
        v (((s.map fun α => X + C (y - α)).prod).coeff 0) := by
    intro s c h i
    have hd : IsDominated v c (((s.map fun α => X + C (y - α)).prod : L[X]) : PowerSeries L) := by
      rw [← coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
      refine isDominated_multiset_prod _ fun S hS => ?_
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hS
      exact isDominated_X_add_C (h α hα)
    have := hd i
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_coe] at this
  have hs₁μ : ∀ α ∈ s₁, v (y - α) = μ := fun α hα => by
    rw [hs₁] at hα
    exact (Multiset.mem_filter.1 hα).2
  have hBd : ∀ i, v (B.coeff i) * μ ^ i ≤ v (B.coeff 0) := hB ▸ hdom s₁ μ fun α hα =>
    (hs₁μ α hα).ge
  obtain ⟨c, hc, hcs⟩ := exists_lt_le_of_multiset (v := v) (y := y) μ s₂ fun α hα => by
    rw [hs₂] at hα
    obtain ⟨hα, hne⟩ := Multiset.mem_filter.1 hα
    exact lt_of_le_of_ne (hle α hα) (Ne.symm hne)
  have hAd : ∀ i, v (A.coeff i) * c ^ i ≤ v (A.coeff 0) := hA ▸ hdom s₂ c hcs
  obtain ⟨m, hm⟩ : ∃ m, m = Multiset.card s₁ := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    refine Multiset.card_pos_iff_exists_mem.2 ⟨α₁, ?_⟩
    rw [hs₁]
    exact Multiset.mem_filter.2 ⟨hα₁, hμ⟩
  have hB0 : v (B.coeff 0) = μ ^ m := by
    rw [hB, coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map, map_multiset_prod,
      Multiset.map_map, Multiset.map_congr rfl (g := fun _ => μ) fun α hα => by
        simp only [Function.comp_apply, eval_add, eval_X, eval_C, zero_add]
        exact hs₁μ α hα, Multiset.map_const', Multiset.prod_replicate, hm]
  have hBm : B.coeff m = 1 := by
    rw [hB, hm, Multiset.prod_X_add_C_coeff' s₁ (fun α => y - α) le_rfl, Nat.sub_self,
      Multiset.esymm_zero]
  have heval : P.eval y = P.leadingCoeff * (B.coeff 0 * A.coeff 0) := by
    rw [← taylor_coeff_zero, htaylor, coeff_C_mul, mul_coeff_zero]
  have hA0 : A.coeff 0 ≠ 0 := fun h => hy (by rw [heval, h, mul_zero, mul_zero])
  have hA0' : 0 < v (A.coeff 0) := v.pos_iff.2 hA0
  -- In the coefficient of `t^m` in `B A`, the term `B_m A_0 = A_0` dominates.
  have hcoef : (B * A).coeff m = (∑ i ∈ Finset.range m, B.coeff i * A.coeff (m - i)) +
      A.coeff 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Nat.sub_self, hBm, one_mul]
  have hsum : v (∑ i ∈ Finset.range m, B.coeff i * A.coeff (m - i)) < v (A.coeff 0) := by
    refine v.map_sum_lt hA0'.ne' fun i hi => ?_
    have him := Finset.mem_range.1 hi
    have hpos : 0 < μ ^ i * c ^ (m - i) := mul_pos (pow_pos hμ0 _) (pow_pos (hμ0.trans hc) _)
    refine lt_of_mul_lt_mul_right ?_ hpos.le
    calc v (B.coeff i * A.coeff (m - i)) * (μ ^ i * c ^ (m - i))
        = v (B.coeff i) * μ ^ i * (v (A.coeff (m - i)) * c ^ (m - i)) := by
          rw [map_mul]
          ring
      _ ≤ μ ^ m * v (A.coeff 0) := mul_le_mul' ((hBd i).trans hB0.le) (hAd (m - i))
      _ = v (A.coeff 0) * (μ ^ i * μ ^ (m - i)) := by
          rw [← pow_add, Nat.add_sub_cancel' him.le]
          ring
      _ < v (A.coeff 0) * (μ ^ i * c ^ (m - i)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hc hμ0.le (Nat.sub_pos_of_lt him).ne') (pow_pos hμ0 _)) hA0'
  have hvm : v ((B * A).coeff m) = v (A.coeff 0) := by
    rw [hcoef, v.map_add_eq_of_lt_right hsum]
  refine ⟨m, hm0, ?_⟩
  rw [heval, htaylor, coeff_C_mul, map_mul, map_mul, map_mul, hvm, hB0]
  calc v P.leadingCoeff * (μ ^ m * v (A.coeff 0))
      = v P.leadingCoeff * v (A.coeff 0) * μ ^ m := by ring
    _ ≤ v P.leadingCoeff * v (A.coeff 0) * v (y - α₀) ^ m :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le (hle α₀ hα₀) m) _

end Step5

section Valued

variable {F : Type*} [Field F] {L : Type*} [Field L] {φ : F →+* L} {y : L}
  (hy : ∀ P : F[X], P ≠ 0 → eval₂ φ y P ≠ 0) {v : Valuation L ℝ≥0} {ρ : ℝ≥0}

/-- **Theorem 19.2.6, Step 5**, for `F(Y)`. If `α₀` is a root of `P^φ` for a nonzero `P`, there is `m > 0` with `|P| ≤ |θ_m P| |y - α₀|^m`. -/
theorem exists_le_translation_coeff [IsAlgClosed L] {P : F[X]} (hP : P ≠ 0) {α₀ : L}
    (hα₀ : α₀ ∈ (P.map φ).roots) :
    ∃ m, 0 < m ∧ v (ev φ y hy (algebraMap F[X] (RatFunc F) P)) ≤
      v (ev φ y hy (translation.coeff m (algebraMap F[X] (RatFunc F) P))) * v (y - α₀) ^ m := by
  have h := exists_le_valuation_coeff_taylor (v := v) hα₀ (by rw [eval_map]; exact hy P hP)
  have hc : ∀ m, ev φ y hy (translation.coeff m (algebraMap F[X] (RatFunc F) P)) =
      (taylor y (P.map φ)).coeff m := fun m => by
    rw [HasseSchmidtMap.coeff_apply, translation_toRingHom, ← PowerSeries.coeff_map,
      map_ev_translate_algebraMap, Polynomial.coeff_coe]
  simpa only [hc, ev_algebraMap, eval_map] using h

/-- **Theorem 19.2.6** for `K = F(Y)`, the approximate flow. If every root `α` of every nonzero `P^φ` has `|y - α| > ρ`, and for every `Λ₁ > ρ` some root has `|y - α| ≤ Λ₁`, then the translation is an approximate flow of radius `ρ` for `|g| = v(g(y))`, with `c₀ = 0`. -/
theorem tameCoordinate_isApproximateFlow [IsAlgClosed L] (hρ : 0 < ρ)
    (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < v (y - α))
    (hnear : ∀ Λ₁, ρ < Λ₁ → ∃ P : F[X], P ≠ 0 ∧ ∃ α ∈ (P.map φ).roots, v (y - α) ≤ Λ₁) :
    IsApproximateFlow (v.comap (ev φ y hy)) translate ρ where
  pos := hρ
  constantCoeff_eq := constantCoeff_translate
  lt _ hg _ hm := translation_lt hy hdist hg hm
  almostAdditive := ⟨0, zero_lt_one, fun g l m => by
    have h := translation_isIterative m l g
    rw [HasseSchmidtMap.coeff_apply, HasseSchmidtMap.coeff_apply, HasseSchmidtMap.coeff_apply,
      translation_toRingHom] at h
    rw [h, sub_self, map_zero, zero_mul, zero_mul]⟩
  sharp Λ₁ hΛ := by
    obtain ⟨P, hP, α, hα, hle⟩ := hnear Λ₁ hΛ
    obtain ⟨m, hm, h⟩ := exists_le_translation_coeff hy hP hα
    refine ⟨algebraMap F[X] (RatFunc F) P, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hP), m, hm, ?_⟩
    rw [Valuation.comap_apply, Valuation.comap_apply]
    exact h.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le hle m) _)

/-- **Theorem 19.2.6** for `K = F(Y)`: under the hypotheses of `tameCoordinate_isApproximateFlow`, the radius of the translation is `ρ`. -/
theorem tameCoordinate_radius [IsAlgClosed L] (hρ : 0 < ρ)
    (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < v (y - α))
    (hnear : ∀ Λ₁, ρ < Λ₁ → ∃ P : F[X], P ≠ 0 ∧ ∃ α ∈ (P.map φ).roots, v (y - α) ≤ Λ₁) :
    translation.radius (v.comap (ev φ y hy)) = ρ := by
  have h := tameCoordinate_isApproximateFlow hy hρ hdist hnear
  refine ((HasseSchmidtMap.isApproxFlow_radius_iff hρ).1 ⟨fun g hg m hm => ?_, fun Λ₁ hΛ => ?_⟩).1
  · rw [HasseSchmidtMap.coeff_apply, translation_toRingHom]
    exact h.lt g hg m hm
  · simp only [HasseSchmidtMap.coeff_apply, translation_toRingHom]
    exact h.sharp Λ₁ hΛ

/-- **Theorem 19.2.6** for `K = F(Y)`. Under the hypotheses of `tameCoordinate_isApproximateFlow`, if `F` is F-finite of characteristic `p`, the translation is an approximate additive flow of radius `ρ`. It is iterative by `translation_isIterative`. -/
theorem tameCoordinate_isApproximateAdditiveFlow [IsAlgClosed L] {p : ℕ} [Fact p.Prime]
    [CharP F p] (hF : IsFFiniteField F p) (hρ : 0 < ρ)
    (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < v (y - α))
    (hnear : ∀ Λ₁, ρ < Λ₁ → ∃ P : F[X], P ≠ 0 ∧ ∃ α ∈ (P.map φ).roots, v (y - α) ≤ Λ₁) :
    IsApproximateAdditiveFlow p (v.comap (ev φ y hy)) translate ρ where
  toIsApproximateFlow := tameCoordinate_isApproximateFlow hy hρ hdist hnear
  tendsto g := translation_tendsto hy hdist g
  polynomial := exists_isAbsolutePBasis_translate hF

end Valued

end RatFuncTranslation

end Singularity
