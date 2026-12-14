/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.TaylorDominantIndex
import Singularity.Valuation.TranslationCoefficients

/-!
# The uniform gain of the tie theorem

This file proves Step 3 of the tie theorem of the proof of Target T1 (A9.10 of the transcript, Theorem 4.4.2 of Volume 9 of the handbook). This is the uniform gain.

Let `N` be a field with a valuation `w`, let `f ∈ N[X]` have degree at most `d`, and let `t ∈ N`. Valuations are multiplicative, so an additive bound `v(y) ≥ γ` is `w y ≤ γ` here. Fix `Λ ≠ 0` (the monomial `x ^ λ`) and `m` (the monomial `x ^ μ`). For `x ∈ N` the tie coefficients are

`tieCoeff f Λ m x j = Λ ^ j * m⁻¹ * (D^[j] f)(x)`

with `D^[j]` the `j`-th Hasse derivative. In the handbook these are the elements `ε_{j,n}` for `x = a_n`. The hypothesis of the tie theorem is `w (tieCoeff f Λ m t j) ≤ 1` for each `j`, with equality exactly for `j ∈ M`.

Let `k` be a residue field with a ring homomorphism `ι : k →+* N` that is a section of the residue map. Then the tie coefficients at `t` have residues `e_j ∈ k`, and `e_j ≠ 0` exactly for `j ∈ M`. There is one `η₀ < 1` with `w (tieCoeff f Λ m t j - ι e_j) ≤ η₀` for each `j`. If `a` is close to `t` in the sense that `w ((D^[j] f)(a) - (D^[j] f)(t)) ≤ δ * w ((D^[j] f)(t))` for each `j`, then the same bound holds at `a` with `max δ η₀` in place of `η₀`. For `z = (t - a) / Λ` this gives

`w (m⁻¹ (f(t) - f(a)) - ∑_j ι(e_j) z ^ j) ≤ max δ η₀ * max 1 (w z) ^ d`.

This is the bound of Step 3 and Step 4 of the handbook. The closeness hypothesis follows from the root bound `valuation_eval_sub_eval_le_of_splits`. This is the bound `P(a) / P(t) = ∏ (1 + (a - t) / (t - α))` of the handbook.

## Main results

* `Singularity.valuation_eval_sub_eval_le_of_splits`: the root bound. Let `P` split, let `ε ≤ w (t - ρ)` for each root `ρ` of `P`, let `δ ≤ 1`, and let `w (a - t) ≤ δ * ε`. Then `w (P(a) - P(t)) ≤ δ * w (P(t))`.
* `Singularity.tieCoeff`: the tie coefficients.
* `Singularity.exists_residue_coeffs`: the residues `e_j` and the uniform bound `η₀ < 1` at `t`.
* `Singularity.valuation_tie_error_le`: the error bound at a close point `a`.
* `Singularity.exists_uniform_gain`: the uniform gain, the two results together.

## What is not proved

* The closeness of the approximants `a_n` to `t` comes from the transcendental type of the pseudo-Cauchy sequence. This file takes the closeness as a hypothesis. The root bound proves it from a lower bound on the distances to the roots.
* The rest of the tie theorem is in `Singularity/Valuation/T1TieTheorem.lean`.
* Target T1 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.4, Theorem 4.4.2, Step 3.
-/

open Finset Polynomial

namespace Singularity

section Gain

variable {N Γ₀ : Type*} [Field N] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation N Γ₀}

/-- If `δ ≤ 1` and `1 ≤ k`, then `δ ^ k ≤ δ`. -/
theorem pow_le_self_of_le_one {δ : Γ₀} (h : δ ≤ 1) {k : ℕ} (hk : 1 ≤ k) : δ ^ k ≤ δ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ']
  calc δ * δ ^ j ≤ δ * 1 := mul_le_mul' le_rfl (pow_le_one' h j)
    _ = δ := mul_one δ

/-- **valuation_eval_sub_eval_le_of_splits.** The root bound of Step 3 of Theorem 4.4.2 of Volume 9 of the handbook. Let `P` split over `N`, let `ε ≤ w (t - ρ)` for each root `ρ` of `P`, let `δ ≤ 1`, and let `w (a - t) ≤ δ * ε`. Then `w (P(a) - P(t)) ≤ δ * w (P(t))`. -/
theorem valuation_eval_sub_eval_le_of_splits {P : N[X]} (hP : P.Splits) {t a : N} {ε δ : Γ₀}
    (hr : ∀ ρ, P.IsRoot ρ → ε ≤ w (t - ρ)) (hδ : δ ≤ 1) (ha : w (a - t) ≤ δ * ε) :
    w (P.eval a - P.eval t) ≤ δ * w (P.eval t) := by
  rw [eval_sub_eval_eq_sum_hasseDeriv P le_rfl t a]
  refine w.map_sum_le fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
  rw [map_mul, map_pow]
  calc w ((hasseDeriv k P).eval t) * w (a - t) ^ k
      ≤ w ((hasseDeriv k P).eval t) * (δ * ε) ^ k :=
        mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ha k)
    _ = w ((hasseDeriv k P).eval t) * ε ^ k * δ ^ k := by rw [mul_pow, mul_comm (δ ^ k), mul_assoc]
    _ ≤ w (P.eval t) * δ ^ k :=
        mul_le_mul' (valuation_eval_hasseDeriv_mul_pow_le_of_splits hP hr k) le_rfl
    _ ≤ w (P.eval t) * δ := mul_le_mul' le_rfl (pow_le_self_of_le_one hδ hk1)
    _ = δ * w (P.eval t) := mul_comm _ _

/-- The tie coefficient `Λ ^ j * m⁻¹ * (D^[j] f)(x)`. In the handbook this is `ε_{j,n} = x ^ (jλ - μ) D^[j] f(a_n)` for `x = a_n`, `Λ = x ^ λ` and `m = x ^ μ`. -/
noncomputable def tieCoeff (f : N[X]) (Λ m x : N) (j : ℕ) : N :=
  Λ ^ j * m⁻¹ * (hasseDeriv j f).eval x

/-- A finite family of values below `1` has a common bound below `1`. -/
theorem exists_lt_one_forall_le {α : Type*} (s : Finset α) (g : α → Γ₀)
    (h : ∀ j ∈ s, g j < 1) : ∃ η₀ < 1, ∀ j ∈ s, g j ≤ η₀ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, zero_lt_one, by simp⟩
  · obtain ⟨j₀, hj₀, hmax⟩ := s.exists_max_image g hs
    exact ⟨g j₀, h j₀ hj₀, hmax⟩

variable {k : Type*} [Field k]

/-- **exists_residue_coeffs.** The residues of Step 3 of Theorem 4.4.2 of Volume 9 of the handbook. Let `ι : k →+* N` be a section of the residue map: each `y` with `w y ≤ 1` has `e ∈ k` with `w (y - ι e) < 1`, and `w (ι e) = 1` for `e ≠ 0`. Let `w (c j) ≤ 1` for each `j ∈ s`. Then there are `e : ℕ → k` and one `η₀ < 1` with `w (c j - ι (e j)) ≤ η₀` for each `j ∈ s`, and `e j ≠ 0` exactly when `w (c j) = 1`. -/
theorem exists_residue_coeffs (ι : k →+* N) (hι : ∀ e : k, e ≠ 0 → w (ι e) = 1)
    (hres : ∀ y : N, w y ≤ 1 → ∃ e : k, w (y - ι e) < 1) (s : Finset ℕ) (c : ℕ → N)
    (hc : ∀ j ∈ s, w (c j) ≤ 1) :
    ∃ e : ℕ → k, ∃ η₀ < 1, (∀ j ∈ s, w (c j - ι (e j)) ≤ η₀) ∧
      ∀ j ∈ s, (e j ≠ 0 ↔ w (c j) = 1) := by
  have hex : ∀ j ∈ s, ∃ e : k, w (c j - ι e) < 1 := fun j hj => hres (c j) (hc j hj)
  choose! e he using hex
  obtain ⟨η₀, hη₀, hle⟩ := exists_lt_one_forall_le s (fun j => w (c j - ι (e j))) he
  refine ⟨e, η₀, hη₀, hle, fun j hj => ⟨fun hne => ?_, fun h1 => ?_⟩⟩
  · rw [← hι _ hne]
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [hι _ hne]
    exact he j hj
  · intro h0
    have h := he j hj
    rw [h0, map_zero, sub_zero, h1] at h
    exact lt_irrefl _ h

/-- The difference of two tie coefficients. -/
theorem tieCoeff_sub_tieCoeff (f : N[X]) (Λ m a t : N) (j : ℕ) :
    tieCoeff f Λ m a j - tieCoeff f Λ m t j =
      Λ ^ j * m⁻¹ * ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) := by
  rw [tieCoeff, tieCoeff, mul_sub]

/-- The Taylor expansion in the rescaled variable: `m⁻¹ (f(t) - f(a)) = ∑_j tieCoeff f Λ m a j * z ^ j` with `z = (t - a) / Λ`. -/
theorem inv_mul_eval_sub_eval_eq_sum_tieCoeff (f : N[X]) {d : ℕ} (hd : f.natDegree ≤ d)
    {Λ : N} (hΛ : Λ ≠ 0) (m t a : N) :
    m⁻¹ * (f.eval t - f.eval a) =
      ∑ j ∈ Icc 1 d, tieCoeff f Λ m a j * ((t - a) * Λ⁻¹) ^ j := by
  rw [eval_sub_eval_eq_sum_hasseDeriv f hd a t, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [tieCoeff, mul_pow, inv_pow]
  calc m⁻¹ * ((hasseDeriv j f).eval a * (t - a) ^ j)
      = (Λ ^ j * (Λ ^ j)⁻¹) * (m⁻¹ * ((hasseDeriv j f).eval a * (t - a) ^ j)) := by
        rw [mul_inv_cancel₀ (pow_ne_zero j hΛ), one_mul]
    _ = Λ ^ j * m⁻¹ * (hasseDeriv j f).eval a * ((t - a) ^ j * (Λ ^ j)⁻¹) := by ring

/-- **valuation_tie_error_le.** The error bound of Step 3 of Theorem 4.4.2 of Volume 9 of the handbook. Let `w (tieCoeff f Λ m t j) ≤ 1` and `w (tieCoeff f Λ m t j - ι (e j)) ≤ η₀` for `1 ≤ j ≤ d`. Let `a` be close to `t`: `w ((D^[j] f)(a) - (D^[j] f)(t)) ≤ δ * w ((D^[j] f)(t))` for `1 ≤ j ≤ d`. Then for `z = (t - a) / Λ` the error `m⁻¹ (f(t) - f(a)) - ∑_j ι(e_j) z ^ j` has value at most `max δ η₀ * max 1 (w z) ^ d`. -/
theorem valuation_tie_error_le (f : N[X]) {d : ℕ} (hd : f.natDegree ≤ d) {Λ m t a : N}
    (hΛ : Λ ≠ 0) (ι : k →+* N) (e : ℕ → k) {η₀ δ : Γ₀}
    (hdom : ∀ j ∈ Icc 1 d, w (tieCoeff f Λ m t j) ≤ 1)
    (he : ∀ j ∈ Icc 1 d, w (tieCoeff f Λ m t j - ι (e j)) ≤ η₀)
    (hclose : ∀ j ∈ Icc 1 d,
      w ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) ≤ δ * w ((hasseDeriv j f).eval t)) :
    w (m⁻¹ * (f.eval t - f.eval a) - ∑ j ∈ Icc 1 d, ι (e j) * ((t - a) * Λ⁻¹) ^ j) ≤
      max δ η₀ * max 1 (w ((t - a) * Λ⁻¹)) ^ d := by
  rw [inv_mul_eval_sub_eval_eq_sum_tieCoeff f hd hΛ, ← sum_sub_distrib]
  refine w.map_sum_le fun j hj => ?_
  rw [← sub_mul, map_mul, map_pow]
  refine mul_le_mul' ?_ ?_
  · have hsplit : tieCoeff f Λ m a j - ι (e j) =
        (tieCoeff f Λ m a j - tieCoeff f Λ m t j) + (tieCoeff f Λ m t j - ι (e j)) := by ring
    rw [hsplit]
    refine w.map_add_le ?_ ((he j hj).trans (le_max_right _ _))
    rw [tieCoeff_sub_tieCoeff]
    calc w (Λ ^ j * m⁻¹ * ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t))
        = w (Λ ^ j * m⁻¹) * w ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) := map_mul _ _ _
      _ ≤ w (Λ ^ j * m⁻¹) * (δ * w ((hasseDeriv j f).eval t)) := mul_le_mul' le_rfl (hclose j hj)
      _ = δ * w (tieCoeff f Λ m t j) := by rw [mul_left_comm, ← map_mul]; rfl
      _ ≤ δ * 1 := mul_le_mul' le_rfl (hdom j hj)
      _ = δ := mul_one δ
      _ ≤ max δ η₀ := le_max_left _ _
  · calc w ((t - a) * Λ⁻¹) ^ j ≤ max 1 (w ((t - a) * Λ⁻¹)) ^ j :=
          pow_le_pow_left₀ zero_le (le_max_right _ _) j
      _ ≤ max 1 (w ((t - a) * Λ⁻¹)) ^ d := pow_le_pow_right₀ (le_max_left _ _) (mem_Icc.1 hj).2

/-- **exists_uniform_gain.** The uniform gain of Step 3 of Theorem 4.4.2 of Volume 9 of the handbook. Let `ι : k →+* N` be a section of the residue map, and let `w (tieCoeff f Λ m t j) ≤ 1` for `1 ≤ j ≤ d`. Then there are residues `e : ℕ → k` and one `η₀ < 1` with these properties. First, `e j ≠ 0` exactly when `w (tieCoeff f Λ m t j) = 1`. Second, for each `δ` and each `a` close to `t` with the constant `δ`, the error `m⁻¹ (f(t) - f(a)) - ∑_j ι(e_j) z ^ j` with `z = (t - a) / Λ` has value at most `max δ η₀ * max 1 (w z) ^ d`. The constant `η₀` does not depend on `a`. -/
theorem exists_uniform_gain (f : N[X]) {d : ℕ} (hd : f.natDegree ≤ d) {Λ m t : N}
    (hΛ : Λ ≠ 0) (ι : k →+* N) (hι : ∀ e : k, e ≠ 0 → w (ι e) = 1)
    (hres : ∀ y : N, w y ≤ 1 → ∃ e : k, w (y - ι e) < 1)
    (hdom : ∀ j ∈ Icc 1 d, w (tieCoeff f Λ m t j) ≤ 1) :
    ∃ e : ℕ → k, ∃ η₀ < 1, (∀ j ∈ Icc 1 d, (e j ≠ 0 ↔ w (tieCoeff f Λ m t j) = 1)) ∧
      ∀ (δ : Γ₀) (a : N), (∀ j ∈ Icc 1 d,
        w ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) ≤
          δ * w ((hasseDeriv j f).eval t)) →
        w (m⁻¹ * (f.eval t - f.eval a) - ∑ j ∈ Icc 1 d, ι (e j) * ((t - a) * Λ⁻¹) ^ j) ≤
          max δ η₀ * max 1 (w ((t - a) * Λ⁻¹)) ^ d := by
  obtain ⟨e, η₀, hη₀, he, hiff⟩ :=
    exists_residue_coeffs ι hι hres (Icc 1 d) (tieCoeff f Λ m t) hdom
  exact ⟨e, η₀, hη₀, hiff, fun δ a hclose =>
    valuation_tie_error_le f hd hΛ ι e hdom he hclose⟩

end Gain

end Singularity
