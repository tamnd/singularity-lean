/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Krasner

/-!
# Density of separable elements

Two approximation facts in one big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed, used in the proof of Proposition 17.2.2 of Volume 10 of the handbook.

## Main results

* `exists_isSeparable_absVal_sub_lt`: (H7) of Section 14.1, if the absolute value is nontrivial on `F`, every element algebraic over `F` is a limit of elements separable over `F`.
* `exists_absVal_sub_lt_of_isAlgebraic`: the form of A.5.3 the book uses. If `C` is relatively algebraically closed in `Ω` and every element of `G` is a limit of elements of `C`, then so is every element algebraic over `G`.

## The proof

(H7) is the book's proof. If the minimal polynomial `g` of `α` over `F` is not separable, then `g' = 0` and `deg g ≥ 2`. For `c ∈ F` with `0 < |c| < 1` the polynomial `g_j = g + c^j Y` is monic of degree `deg g` with `g_j' = c^j ≠ 0`, so it is separable, and (H9) gives a root of `g_j` within `(|c|^j max(1, |α|)^m)^(1/m)` of `α`, `m = deg g`.

The book quotes A.5.3, that the completion of an algebraically closed valued field is algebraically closed. Only its consequence for single elements is used: an element `α` algebraic over the closure `G` of `C` is a limit of roots of monic polynomials over `C` (`exists_isRoot_near`), and those roots lie in `C`.
-/

open Polynomial
open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  [IsAlgClosed (HahnSeries ℝ κ)]

/-- **(H7) of Section 14.1, density**: let `F` be a subfield of `Ω` on which the absolute value is nontrivial, and `α ∈ Ω` algebraic over `F`. Then for every `γ > 0` there is `a ∈ Ω` separable over `F` with `|a - α| < γ`. -/
theorem exists_isSeparable_absVal_sub_lt {F : IntermediateField k (HahnSeries ℝ κ)}
    (hF : ∃ c ∈ F, absVal c ≠ 0 ∧ absVal c ≠ 1) {α : HahnSeries ℝ κ} (hα : IsAlgebraic F α)
    {γ : ℝ≥0} (hγ : 0 < γ) : ∃ a : HahnSeries ℝ κ, IsSeparable F a ∧ absVal (a - α) < γ := by
  classical
  by_cases hs : IsSeparable F α
  · exact ⟨α, hs, by rw [sub_self, map_zero]; exact hγ⟩
  have hint := hα.isIntegral
  set g := minpoly F α
  have hgm : g.Monic := minpoly.monic hint
  have hd : derivative g = 0 := by
    by_contra h
    exact hs ((separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 h)
  set n := g.natDegree
  have hn : 1 < n := by
    have hpos : 0 < n := minpoly.natDegree_pos hint
    have hne : n ≠ 1 := fun h => by
      have h0 : (derivative g).coeff 0 = g.coeff 1 := by simp [coeff_derivative]
      rw [hd, coeff_zero, ← h, hgm.coeff_natDegree] at h0
      exact zero_ne_one h0
    omega
  -- An element `c ∈ F` with `0 < |c| < 1`.
  obtain ⟨c, hc0, hc1⟩ : ∃ c : F, 0 < absVal (c : HahnSeries ℝ κ) ∧
      absVal (c : HahnSeries ℝ κ) < 1 := by
    obtain ⟨c, hcF, h0, h1⟩ := hF
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨⟨c, hcF⟩, pos_iff_ne_zero.2 h0, h⟩
    · refine ⟨⟨c, hcF⟩⁻¹, ?_, ?_⟩ <;> rw [IntermediateField.coe_inv, map_inv₀]
      · exact pos_iff_ne_zero.2 (inv_ne_zero h0)
      · exact inv_lt_one_of_one_lt₀ h
  have hc : c ≠ 0 := fun h => by rw [h, ZeroMemClass.coe_zero, map_zero] at hc0; exact hc0.false
  -- The exponent `j` with `|c|^j max(1, |α|)^n < γ^n`.
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, B = max 1 (absVal α) ^ n := ⟨_, rfl⟩
  have hB0 : 0 < B := hB ▸ pow_pos (one_pos.trans_le (le_max_left _ _)) n
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos (pow_pos hγ n) hB0) hc1
  -- The separable polynomial `g_j = g + c^j Y`.
  set gj := g + C (c ^ j) * X
  have hlt : (C (c ^ j) * X).degree < g.degree :=
    (degree_C_mul_X_le _).trans_lt (by rw [degree_eq_natDegree hgm.ne_zero]; exact_mod_cast hn)
  have hgjm : gj.Monic := hgm.add_of_left hlt
  have hgjn : gj.natDegree = n := natDegree_add_eq_left_of_degree_lt hlt
  have hsep : gj.Separable := by
    rw [Polynomial.Separable, derivative_add, hd, zero_add, derivative_C_mul_X]
    exact ⟨0, C (c ^ j)⁻¹, by
      rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ (pow_ne_zero j hc), C_1]⟩
  -- (H9) gives a root `a` of `g_j` near `α`.
  obtain ⟨a, ha, hle⟩ := exists_isRoot_valuation_sub_pow_le
    (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0) (hgm.map (algebraMap F (HahnSeries ℝ κ)))
    (hgjm.map (algebraMap F (HahnSeries ℝ κ)))
    (by rw [natDegree_map, natDegree_map, hgjn]) (by rw [natDegree_map, hgjn]; omega)
    (IsAlgClosed.splits _) (by rw [IsRoot, eval_map_algebraMap, minpoly.aeval])
  rw [natDegree_map, hgjn, ← hB] at hle
  have hgauss : gaussNorm absVal 1 (g.map (algebraMap F (HahnSeries ℝ κ)) -
      gj.map (algebraMap F (HahnSeries ℝ κ))) ≤ absVal (c : HahnSeries ℝ κ) ^ j := by
    rw [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, sub_add_cancel_left]
    refine Finset.sup_le fun i _ => ?_
    rw [one_pow, mul_one, coeff_neg, coeff_C_mul_X, Valuation.map_neg]
    split_ifs
    · rw [map_pow, map_pow]
      exact le_rfl
    · rw [map_zero]
      exact zero_le
  have haf : aeval a gj = 0 := by rwa [IsRoot, eval_map_algebraMap] at ha
  refine ⟨a, hsep.of_dvd (minpoly.dvd F a haf),
    lt_of_pow_lt_pow_left₀ n zero_le (hle.trans_lt ?_)⟩
  calc _ ≤ absVal (c : HahnSeries ℝ κ) ^ j * B := mul_le_mul_left hgauss B
    _ < γ ^ n := (lt_div_iff₀ hB0).1 hj

/-- **A.5.3 for single elements**: let `C` be a subfield of `Ω` that contains every element of `Ω` algebraic over it, and `G` a subfield of `Ω` all of whose elements are limits of elements of `C`. Then every `α ∈ Ω` algebraic over `G` is a limit of elements of `C`: for every `ε > 0` there is `c ∈ C` with `|α - c| < ε`. -/
theorem exists_absVal_sub_lt_of_isAlgebraic {C G : IntermediateField k (HahnSeries ℝ κ)}
    (hC : ∀ a : HahnSeries ℝ κ, IsAlgebraic C a → a ∈ C)
    (hG : ∀ z ∈ G, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ C, absVal (z - c) < ε)
    {α : HahnSeries ℝ κ} (hα : IsAlgebraic G α) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ c ∈ C, absVal (α - c) < ε := by
  obtain ⟨f, hfm, -, a, ha, hlt⟩ := exists_isRoot_near hG (minpoly.monic hα.isIntegral)
    (minpoly.natDegree_pos hα.isIntegral) (minpoly.aeval G α) hε
  exact ⟨a, hC a ⟨f, hfm.ne_zero, ha⟩, (Valuation.map_sub_swap _ _ _).trans_lt hlt⟩

end Singularity.Monomialization
