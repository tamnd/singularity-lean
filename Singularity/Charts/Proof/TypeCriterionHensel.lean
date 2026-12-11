/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselWindow

/-!
# Criterion R inside the henselization: the formal core

Item SC-R-h of the plan for Statement C (Volume 10, Section 21.3) extends Criterion R (`Singularity/Charts/Proof/TypeCriterion.lean`) from `L = F(x)` to a finite extension `L₁ = L(α)` of `L` inside `L^h`, with the extension `Q₁` of the push from Lemma HW' (`Singularity/Charts/Proof/HenselWindow.lean`). For `g` with `|Q(g f)| = |Q(f)|` on `L` one wants `|Q₁(g f)| = |Q₁(f)|` on `L₁`.

This file proves the formal core of that step. The two valuations `|Q₁(·)|` and `|Q₁(g ·)|` on `L₁` agree on `L`. They agree on `L₁` as soon as one sequence in `L` tends to `α` for both of them, since every element of `L₁` is a polynomial in `α` over `L` and evaluation is continuous. The core says nothing about `g` or `Q₁`, so it is stated for two ring maps `φ, ψ : R → Ω`.

The remaining step, that the Newton construction of `Q₁` gives such a sequence, needs `g` to be an isometry of `Ω` and is not proved here.

## Main results

* `Singularity.Charts.exists_absVal_eval_sub_lt`: evaluation of a polynomial over `Ω` is continuous.
* `Singularity.Charts.map_aeval_eq_eval_map`: a ring map `χ : R → Ω` sends `p(α)` to `p^χ(χ(α))`.
* `Singularity.Charts.absVal_eq_of_approx`: the formal core. Let `R` be generated over `A` by `α`, and let `φ, ψ : R → Ω` be ring maps with `|φ(a)| = |ψ(a)|` for `a ∈ A`. If for every `ε > 0` some `a ∈ A` satisfies both `|φ(a) - φ(α)| < ε` and `|ψ(a) - ψ(α)| < ε`, then `|φ(y)| = |ψ(y)|` for every `y ∈ R`. `Singularity.Charts.absVal_eq_of_approx_of_pos` is the half where `|φ(y)| > 0`.
-/
open NNReal Polynomial

namespace Singularity.Charts

variable {κ : Type*} [Field κ]

/-- Evaluation of a polynomial over `Ω` is continuous: for `A > 0` there is `ε > 0` with `|P(u') - P(u)| < A` whenever `|u' - u| < ε`. -/
theorem exists_absVal_eval_sub_lt (P : (HahnSeries ℝ κ)[X]) (u : HahnSeries ℝ κ) {A : ℝ≥0}
    (hA : 0 < A) : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ u', absVal (u' - u) < ε →
      absVal (P.eval u' - P.eval u) < A := by
  obtain ⟨K, hK⟩ := exists_absVal_coeff_le (taylor u P)
  refine ⟨min 1 (A / (K + 1)), lt_min one_pos (div_pos hA (add_pos_of_nonneg_of_pos zero_le one_pos)),
    fun u' hu' => ?_⟩
  have h1 : absVal (u' - u) ≤ 1 := (hu'.trans_le (min_le_left _ _)).le
  have h := absVal_eval_sub_coeff_zero_le hK h1
  rw [taylor_eval, sub_add_cancel, taylor_coeff_zero] at h
  refine h.trans_lt ?_
  calc K * absVal (u' - u) ≤ K * (A / (K + 1)) :=
        mul_le_mul_right (hu'.le.trans (min_le_right _ _)) K
    _ < A := by
        rw [mul_div_assoc', div_lt_iff₀ (add_pos_of_nonneg_of_pos zero_le one_pos), mul_comm K A]
        exact mul_lt_mul_of_pos_left (lt_add_one K) hA

/-- A ring map `χ : R → Ω` sends `p(α)` to `p^χ(χ(α))`. -/
theorem map_aeval_eq_eval_map {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (χ : R →+* HahnSeries ℝ κ) (r : R) (p : A[X]) :
    χ (aeval r p) = (p.map (χ.comp (algebraMap A R))).eval (χ r) := by
  rw [aeval_def, hom_eval₂, eval_map]

/-- One half of `absVal_eq_of_approx`: if `|φ(y)| > 0` then `|ψ(y)| = |φ(y)|`. -/
theorem absVal_eq_of_approx_of_pos {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {α : R}
    (φ ψ : R →+* HahnSeries ℝ κ)
    (hA : ∀ a : A, absVal (φ (algebraMap A R a)) = absVal (ψ (algebraMap A R a)))
    (happrox : ∀ ε : ℝ≥0, 0 < ε → ∃ a : A, absVal (φ (algebraMap A R a) - φ α) < ε ∧
      absVal (ψ (algebraMap A R a) - ψ α) < ε) (p : A[X]) (hp : 0 < absVal (φ (aeval α p))) :
    absVal (ψ (aeval α p)) = absVal (φ (aeval α p)) := by
  rw [map_aeval_eq_eval_map] at hp ⊢
  rw [map_aeval_eq_eval_map]
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_absVal_eval_sub_lt _ (φ α) hp
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_absVal_eval_sub_lt (p.map (ψ.comp (algebraMap A R))) (ψ α) hp
  obtain ⟨a, ha₁, ha₂⟩ := happrox (min ε₁ ε₂) (lt_min hε₁ hε₂)
  have e₁ := Valuation.map_eq_of_sub_lt absVal (h₁ _ (ha₁.trans_le (min_le_left _ _)))
  have hval := hA (aeval a p)
  rw [← aeval_algebraMap_apply, map_aeval_eq_eval_map, map_aeval_eq_eval_map] at hval
  have h₃ := h₂ _ (ha₂.trans_le (min_le_right _ _))
  rw [← e₁, hval, Valuation.map_sub_swap] at h₃
  rw [Valuation.map_eq_of_sub_lt absVal h₃, ← hval, e₁]

/-- **The formal core of SC-R-h.** Let `R` be generated over `A` by `α`, and `φ, ψ : R → Ω` ring maps with `|φ(a)| = |ψ(a)|` on `A`. If for every `ε > 0` some `a ∈ A` satisfies `|φ(a) - φ(α)| < ε` and `|ψ(a) - ψ(α)| < ε`, then `|φ(y)| = |ψ(y)|` for every `y ∈ R`. -/
theorem absVal_eq_of_approx {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {α : R}
    (hα : ∀ y : R, ∃ p : A[X], y = aeval α p) (φ ψ : R →+* HahnSeries ℝ κ)
    (hA : ∀ a : A, absVal (φ (algebraMap A R a)) = absVal (ψ (algebraMap A R a)))
    (happrox : ∀ ε : ℝ≥0, 0 < ε → ∃ a : A, absVal (φ (algebraMap A R a) - φ α) < ε ∧
      absVal (ψ (algebraMap A R a) - ψ α) < ε) (y : R) :
    absVal (φ y) = absVal (ψ y) := by
  obtain ⟨p, rfl⟩ := hα y
  rcases (zero_le : 0 ≤ absVal (φ (aeval α p))).eq_or_lt with h | h
  · rcases (zero_le : 0 ≤ absVal (ψ (aeval α p))).eq_or_lt with h' | h'
    · rw [← h, ← h']
    · exact absVal_eq_of_approx_of_pos ψ φ (fun a => (hA a).symm)
        (fun ε hε => (happrox ε hε).imp fun _ h => h.symm) p h'
  · exact (absVal_eq_of_approx_of_pos φ ψ hA happrox p h).symm

end Singularity.Charts
