/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Singularity.Charts.RadiusPos
import Singularity.Monomialization.Induction.Newton

/-!
# Separating polynomials over an infinite field

A step towards the third claim after Statement 16.6.4 of Volume 10 of the handbook (Section 16.6, the inside case), which takes generic linear combinations when `k` is infinite. Let `Q ∈ Ω^2`, let `ρ ≥ 0`, and let `S` be a finite set of points `P ∈ Ω^2` with `max_ν |P_ν - Q_ν| ≥ ρ`. If `k` is infinite, there is `λ ∈ k` such that `q = X_0 + λ X_1` has `|q(P) - q(Q)| ≥ ρ` for every `P ∈ S`.

## Main results

* `eq_of_absVal_add_mul_lt`: if `max(|d_0|, |d_1|) ≥ ρ`, at most one `λ ∈ k` has `|d_0 + λ d_1| < ρ`.
* `exists_separatingLinear_of_infinite`: the linear form `X_0 + λ X_1`.
* `exists_separatingPoly_of_infinite`: some `q ∈ k[X_0, X_1]` separates `Q` from every `P ∈ S`.

## The proof

The proof is the book's. A nonzero element of `k` has absolute value `1` in `Ω`. Put `d = P - Q`. If `|d_0 + λ d_1| < ρ` and `|d_0 + μ d_1| < ρ` with `λ ≠ μ`, then `|d_1| = |(λ - μ) d_1| < ρ`, and then `|d_0| < ρ`, against `max(|d_0|, |d_1|) ≥ ρ`. So each `P` excludes at most one `λ`, and an infinite `k` has a `λ` that no `P ∈ S` excludes.

## Choices

The infinite case needs neither `|Q_ν| ≤ 1` nor the condition `|P_1 - Q_1| ≤ |P_0 - Q_0|` on the points with both differences less than `1`; these are used only when `k` is finite, which is not done here. The field `k` acts on `Ω` through `κ`, as in `Chart`.
-/

open NNReal MvPolynomial

namespace Singularity.Monomialization

open Charts

variable {k : Type*} [Field k] {κ : Type*} [Field κ] [Algebra k κ]

/-- A nonzero element of `k` has absolute value `1` in `Ω`. -/
theorem absVal_algebraMap_eq_one {c : k} (hc : c ≠ 0) :
    absVal (algebraMap k (HahnSeries ℝ κ) c) = 1 := by
  rw [HahnSeries.algebraMap_apply]
  exact absVal_C ((map_ne_zero _).2 hc)

/-- An element of `k` has absolute value at most `1` in `Ω`. -/
theorem absVal_algebraMap_le_one (c : k) : absVal (algebraMap k (HahnSeries ℝ κ) c) ≤ 1 := by
  rw [HahnSeries.algebraMap_apply]
  exact absVal_C_le_one _

/-- If `max(|d_0|, |d_1|) ≥ ρ`, at most one `λ ∈ k` has `|d_0 + λ d_1| < ρ`. -/
theorem eq_of_absVal_add_mul_lt {d₀ d₁ : HahnSeries ℝ κ} {ρ : ℝ≥0}
    (hd : ρ ≤ max (absVal d₀) (absVal d₁)) {a b : k}
    (ha : absVal (d₀ + algebraMap k (HahnSeries ℝ κ) a * d₁) < ρ)
    (hb : absVal (d₀ + algebraMap k (HahnSeries ℝ κ) b * d₁) < ρ) : a = b := by
  by_contra hab
  have h1 : absVal d₁ < ρ := by
    have key : (d₀ + algebraMap k (HahnSeries ℝ κ) a * d₁) -
        (d₀ + algebraMap k (HahnSeries ℝ κ) b * d₁) =
          algebraMap k (HahnSeries ℝ κ) (a - b) * d₁ := by
      rw [map_sub]
      ring
    have h := absVal.map_sub (d₀ + algebraMap k (HahnSeries ℝ κ) a * d₁)
      (d₀ + algebraMap k (HahnSeries ℝ κ) b * d₁)
    rw [key, map_mul, absVal_algebraMap_eq_one (sub_ne_zero.2 hab), one_mul] at h
    exact h.trans_lt (max_lt ha hb)
  have h0 : absVal d₀ < ρ := by
    have he : d₀ = (d₀ + algebraMap k (HahnSeries ℝ κ) a * d₁) -
        algebraMap k (HahnSeries ℝ κ) a * d₁ := by ring
    rw [he]
    refine (absVal.map_sub _ _).trans_lt (max_lt ha ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (absVal_algebraMap_le_one a)).trans_lt h1
  exact not_le.2 (max_lt h0 h1) hd

/-- `max(|v_0|, |v_1|)` is the norm of `v ∈ Ω^2`. -/
theorem vecAbs_le_max_fin_two (v : Fin 2 → HahnSeries ℝ κ) :
    vecAbs v ≤ max (absVal (v 0)) (absVal (v 1)) :=
  vecAbs_le_iff.2 fun j => by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- **Separating linear forms over an infinite field.** Let `k` be infinite, `Q ∈ Ω^2`, and `S` a finite set of points `P ∈ Ω^2` with `max_ν |P_ν - Q_ν| ≥ ρ`. Then there is `λ ∈ k` such that `q = X_0 + λ X_1` has `|q(P) - q(Q)| ≥ ρ` for every `P ∈ S`. -/
theorem exists_separatingLinear_of_infinite [Infinite k] (Q : Fin 2 → HahnSeries ℝ κ) {ρ : ℝ≥0}
    (S : Finset (Fin 2 → HahnSeries ℝ κ)) (hS : ∀ P ∈ S, ρ ≤ vecAbs (P - Q)) :
    ∃ c : k, ∀ P ∈ S, ρ ≤ absVal (aeval P (X 0 + C c * X 1 : MvPolynomial (Fin 2) k) -
      aeval Q (X 0 + C c * X 1 : MvPolynomial (Fin 2) k)) := by
  set B : (Fin 2 → HahnSeries ℝ κ) → Set k := fun P =>
    {c | absVal ((P 0 - Q 0) + algebraMap k (HahnSeries ℝ κ) c * (P 1 - Q 1)) < ρ}
  have hB : ∀ P ∈ S, (B P).Subsingleton := fun P hP a ha b hb =>
    eq_of_absVal_add_mul_lt ((hS P hP).trans (vecAbs_le_max_fin_two (P - Q))) ha hb
  have hfin : (⋃ P ∈ (S : Set (Fin 2 → HahnSeries ℝ κ)), B P).Finite :=
    S.finite_toSet.biUnion fun P hP => (hB P (Finset.mem_coe.1 hP)).finite
  obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
  refine ⟨c, fun P hP => not_lt.1 fun h => hc (Set.mem_iUnion₂.2 ⟨P, Finset.mem_coe.2 hP, ?_⟩)⟩
  change absVal _ < ρ
  convert h using 2
  simp only [map_add, map_mul, aeval_X, aeval_C]
  ring

/-- **Separating polynomials over an infinite field.** Let `k` be infinite, `Q ∈ Ω^2`, and `S` a finite set of points `P ∈ Ω^2` with `max_ν |P_ν - Q_ν| ≥ ρ`. Then some `q ∈ k[X_0, X_1]` has `|q(P) - q(Q)| ≥ ρ` for every `P ∈ S`. -/
theorem exists_separatingPoly_of_infinite [Infinite k] (Q : Fin 2 → HahnSeries ℝ κ) {ρ : ℝ≥0}
    (S : Finset (Fin 2 → HahnSeries ℝ κ)) (hS : ∀ P ∈ S, ρ ≤ vecAbs (P - Q)) :
    ∃ q : MvPolynomial (Fin 2) k, ∀ P ∈ S, ρ ≤ absVal (aeval P q - aeval Q q) :=
  (exists_separatingLinear_of_infinite Q S hS).imp fun _ h => h

end Singularity.Monomialization
