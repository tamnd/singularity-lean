/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.RootSeparation

/-!
# Small values of integral monic polynomials at a point

For the distance reduction for additive systems (item F33 of the plan for the proof of Statement F,
track T-D), a simple root `θ` of an integral monic polynomial over a subfield `E` gives a family of
powers `1, θ, ..., θ^(r - 1)` which is orthonormal over `E`. Here `r` is the least degree of an
integral monic polynomial over `E` whose value at `θ` has absolute value less than `1`. This file
proves the orthonormality and the existence of such an `r`; the density of the `E`-span of the
family comes later, from a Newton approximation.

Let `w` be a valuation on a field `P` with values in `ℝ≥0` and `E` a subfield of `P`. Say that `θ`
has a small integral monic value in degree `n` over `E` if some monic `X^n + c_{n-1} X^(n-1) + ... + c_0`
with `c_i ∈ E` and `|c_i| ≤ 1` has absolute value less than `1` at `θ`. Degree `0` never qualifies,
because that polynomial is `1`. If `|θ| ≤ 1` and no degree below `r` qualifies, then for every
`n ≤ r` and every `b_0, ..., b_{n-1}` in `E`, each `|b_i|` is at most `|∑ b_j θ^j|`. The proof is by
induction on `n`. Write the sum as `S + a θ^m`. When `|a| < |S|` the last term is too small to
matter. Otherwise divide by `a`: the quotient is monic of degree `m < r` with integral coefficients
in `E`, so it has absolute value at least `1`.

## Main definitions

* `Singularity.LargeField.HasSmallMonicValue`: some integral monic polynomial of degree `n` over
  `E` has absolute value less than `1` at `θ`.

## Main results

* `Singularity.LargeField.not_hasSmallMonicValue_zero`: degree `0` never qualifies.
* `Singularity.LargeField.hasSmallMonicValue_natDegree`: an integral monic polynomial over `E`
  vanishing at `θ` qualifies in its degree.
* `Singularity.LargeField.exists_minimal_hasSmallMonicValue`: so there is a least degree `r`, with
  `0 < r ≤ deg g`.
* `Singularity.LargeField.valuation_le_valuation_sum_pow`: below the least degree, the powers of
  `θ` are orthonormal over `E`.
* `Singularity.LargeField.valuation_coeff_le_valuation_eval`: the same for polynomials over `E` of
  degree less than the least degree.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.LargeField

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- `θ` **has a small integral monic value in degree `n` over `E`** if there are `c_0, ..., c_{n-1}`
in `E` of absolute value at most `1` with `|θ^n + ∑ c_i θ^i| < 1`. -/
def HasSmallMonicValue (E : Subfield P) (θ : P) (n : ℕ) : Prop :=
  ∃ c : Fin n → P, (∀ i, c i ∈ E ∧ w (c i) ≤ 1) ∧ w (θ ^ n + ∑ i, c i * θ ^ (i : ℕ)) < 1

variable {w}

/-- Degree `0` never gives a small value: the monic polynomial of degree `0` is `1`. -/
theorem not_hasSmallMonicValue_zero (E : Subfield P) (θ : P) : ¬ HasSmallMonicValue w E θ 0 := by
  rintro ⟨c, -, hc⟩
  simp at hc

/-- An integral monic polynomial `g` over `E` with `g(θ) = 0` gives a small value in its degree. -/
theorem hasSmallMonicValue_natDegree {E : Subfield P} {θ : P} {g : P[X]} (hg : g.Monic)
    (hgE : ∀ i, g.coeff i ∈ E ∧ w (g.coeff i) ≤ 1) (hgθ : g.eval θ = 0) :
    HasSmallMonicValue w E θ g.natDegree := by
  refine ⟨fun i => g.coeff i, fun i => hgE i, ?_⟩
  have h : θ ^ g.natDegree + ∑ i : Fin g.natDegree, g.coeff i * θ ^ (i : ℕ) = g.eval θ := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hg.coeff_natDegree, one_mul, add_comm,
      Fin.sum_univ_eq_sum_range (fun i => g.coeff i * θ ^ i)]
  rw [h, hgθ, map_zero]
  exact zero_lt_one

/-- **A least degree.** If an integral monic polynomial `g` over `E` vanishes at `θ`, there is a
least `r` in which `θ` has a small integral monic value over `E`, and `0 < r ≤ deg g`. -/
theorem exists_minimal_hasSmallMonicValue {E : Subfield P} {θ : P} {g : P[X]} (hg : g.Monic)
    (hgE : ∀ i, g.coeff i ∈ E ∧ w (g.coeff i) ≤ 1) (hgθ : g.eval θ = 0) :
    ∃ r, 0 < r ∧ r ≤ g.natDegree ∧ HasSmallMonicValue w E θ r ∧
      ∀ m < r, ¬ HasSmallMonicValue w E θ m := by
  classical
  have hex : ∃ n, HasSmallMonicValue w E θ n := ⟨_, hasSmallMonicValue_natDegree hg hgE hgθ⟩
  refine ⟨Nat.find hex, Nat.pos_of_ne_zero fun h0 => ?_, Nat.find_min' hex
    (hasSmallMonicValue_natDegree hg hgE hgθ), Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  exact not_hasSmallMonicValue_zero E θ (h0 ▸ Nat.find_spec hex)

/-- **Orthonormality below the least degree.** Let `|θ| ≤ 1` and suppose `θ` has no small integral
monic value over `E` in any degree below `r`. Then for `n ≤ r` and `b_0, ..., b_{n-1}` in `E`, every
`|b_i|` is at most `|∑ b_j θ^j|`. -/
theorem valuation_le_valuation_sum_pow {E : Subfield P} {θ : P} (hθ : w θ ≤ 1) {r : ℕ}
    (hmin : ∀ m < r, ¬ HasSmallMonicValue w E θ m) :
    ∀ n ≤ r, ∀ b : Fin n → P, (∀ i, b i ∈ E) → ∀ i, w (b i) ≤ w (∑ j, b j * θ ^ (j : ℕ)) := by
  intro n
  induction n with
  | zero => intro _ _ _ i; exact i.elim0
  | succ m ih =>
    intro hm b hb
    set S := ∑ j : Fin m, b j.castSucc * θ ^ (j : ℕ) with hS
    set a := b (Fin.last m)
    have hSb : ∀ j : Fin m, w (b j.castSucc) ≤ w S :=
      ih (Nat.le_of_succ_le hm) (fun j => b j.castSucc) fun j => hb _
    have hsplit : ∑ j, b j * θ ^ (j : ℕ) = S + a * θ ^ m := by
      rw [Fin.sum_univ_castSucc]
      simp [hS, a]
    have hlast : w (a * θ ^ m) ≤ w a := by
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hθ m)
    -- the key bound: both `|S|` and `|a|` are at most `|S + a θ^m|`
    have key : w S ≤ w (S + a * θ ^ m) ∧ w a ≤ w (S + a * θ ^ m) := by
      rcases lt_or_ge (w a) (w S) with hlt | hge
      · rw [Valuation.map_add_eq_of_lt_left _ (hlast.trans_lt hlt)]
        exact ⟨le_rfl, hlt.le⟩
      by_cases ha : a = 0
      · simp only [ha, zero_mul, add_zero, map_zero]
        exact ⟨le_rfl, zero_le⟩
      have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
      have hq : a⁻¹ * (S + a * θ ^ m) =
          θ ^ m + ∑ j : Fin m, (b j.castSucc / a) * θ ^ (j : ℕ) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, add_comm, hS, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_eq_inv_mul, mul_assoc]
      have hnot := hmin m (Nat.lt_of_succ_le hm)
      have h1 : 1 ≤ w (a⁻¹ * (S + a * θ ^ m)) := by
        rw [hq]
        refine not_lt.1 fun hlt => hnot ⟨fun j => b j.castSucc / a, fun j => ⟨E.div_mem (hb _)
          (hb _), ?_⟩, hlt⟩
        rw [map_div₀]
        exact div_le_one_of_le₀ ((hSb j).trans hge) zero_le
      rw [map_mul, map_inv₀] at h1
      have ha' : w a ≤ w (S + a * θ ^ m) := by
        have := mul_le_mul_of_nonneg_left h1 (zero_le (a := w a))
        rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hwa, one_mul] at this
      exact ⟨hge.trans ha', ha'⟩
    rw [hsplit]
    intro i
    refine Fin.lastCases key.2 (fun j => (hSb j).trans key.1) i

/-- **Orthonormality for polynomials.** Under the hypotheses of `valuation_le_valuation_sum_pow`,
a polynomial `f` with coefficients in `E` and degree less than `r` has `|f_i| ≤ |f(θ)|` for every
`i`. -/
theorem valuation_coeff_le_valuation_eval {E : Subfield P} {θ : P} (hθ : w θ ≤ 1) {r : ℕ}
    (hmin : ∀ m < r, ¬ HasSmallMonicValue w E θ m) {f : P[X]} (hf : f.natDegree < r)
    (hfE : ∀ i, f.coeff i ∈ E) (i : ℕ) : w (f.coeff i) ≤ w (f.eval θ) := by
  rcases lt_or_ge i r with hi | hi
  · have h := valuation_le_valuation_sum_pow hθ hmin r le_rfl (fun j => f.coeff j)
      (fun j => hfE j) ⟨i, hi⟩
    rwa [eval_eq_sum_range' hf, ← Fin.sum_univ_eq_sum_range (fun j => f.coeff j * θ ^ j) r]
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_le hi), map_zero]
    exact zero_le

end Singularity.LargeField
