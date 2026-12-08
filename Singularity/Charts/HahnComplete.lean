/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Singularity.Charts.HahnField
import Singularity.Monomialization.Basic.Setting

/-!
# The Hahn field over the reals is complete

Theorem 5.1.5(b) of Volume 10 of the handbook for `Ω = κ((t^ℝ))` with its absolute value `|f| = exp(-ord f)` (`Singularity.Charts.absVal`): every Cauchy sequence in `Ω` has a limit.

The proof builds the limit coefficient by coefficient, as for Theorem 5.1.5(a) in `Charts/HahnField.lean`. Two series `f` and `g` with `|f - g| < |t^δ| = e^{-δ}` have the same coefficients at every `γ ≤ δ` (`coeff_eq_of_absVal_sub_lt`). So for a Cauchy sequence `(a_n)` and each `δ` the coefficients of `a_n` at `γ ≤ δ` are eventually constant, and the limit takes these coefficients. Its support meets each half line `(-∞, δ]` in a subset of the support of one `a_n`, so it is well ordered.

## Main results

* `Singularity.Charts.coeff_eq_of_absVal_sub_lt` and `Singularity.Charts.absVal_sub_le_of_coeff_eq`: `|f - g| < |t^δ|` gives equal coefficients up to `δ`, and equal coefficients up to `δ` give `|f - g| ≤ |t^δ|`.
* `Singularity.Charts.exists_absVal_single_lt`: the values `|t^δ|` become arbitrarily small.
* `Singularity.Charts.exists_limit_absVal`: Theorem 5.1.5(b), every Cauchy sequence in `Ω` has a limit.
* `Singularity.Monomialization.IsBigFieldConstants.exists_limit_absVal`: the completeness in Proposition 14.1.1(a), the same statement for the big field of Proposition 14.1.1.
-/

open HahnSeries NNReal

namespace Singularity.Charts

variable {κ : Type*} [Field κ]

/-- `|t^δ| = e^{-δ}` is positive. -/
theorem absVal_single_pos (δ : ℝ) : 0 < absVal (single δ (1 : κ)) :=
  (Valuation.pos_iff _).2 (single_ne_zero one_ne_zero)

/-- Two series `f, g` with `|f - g| < |t^δ|` have the same coefficient at every `γ ≤ δ`. -/
theorem coeff_eq_of_absVal_sub_lt {f g : HahnSeries ℝ κ} {δ : ℝ}
    (h : absVal (f - g) < absVal (single δ (1 : κ))) {γ : ℝ} (hγ : γ ≤ δ) :
    f.coeff γ = g.coeff γ := by
  rw [← sub_eq_zero, ← coeff_sub]
  refine coeff_eq_zero_of_lt_orderTop ?_
  have h' : (single δ (1 : κ)).orderTop < (f - g).orderTop :=
    lt_of_not_ge fun h'' => h.not_ge (absVal_le_iff.2 h'')
  rw [orderTop_single one_ne_zero] at h'
  exact lt_of_le_of_lt (WithTop.coe_le_coe.2 hγ) h'

/-- Two series `f, g` with the same coefficient at every `γ ≤ δ` have `|f - g| ≤ |t^δ|`. -/
theorem absVal_sub_le_of_coeff_eq {f g : HahnSeries ℝ κ} {δ : ℝ}
    (h : ∀ γ ≤ δ, f.coeff γ = g.coeff γ) : absVal (f - g) ≤ absVal (single δ (1 : κ)) := by
  refine absVal_le_iff.2 ?_
  rw [orderTop_single one_ne_zero]
  by_cases h0 : f - g = 0
  · rw [h0, orderTop_zero]
    exact le_top
  rw [← order_eq_orderTop_of_ne_zero h0, WithTop.coe_le_coe]
  by_contra hlt
  exact h0 (coeff_order_eq_zero.1 (by rw [coeff_sub, h _ (not_le.1 hlt).le, sub_self]))

/-- The values `|t^δ| = e^{-δ}` become arbitrarily small. -/
theorem exists_absVal_single_lt {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ, absVal (single δ (1 : κ)) < ε := by
  refine ⟨-Real.log ε + 1, ?_⟩
  have hne : single (-Real.log ε + 1) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  have habs : absVal (single (-Real.log ε + 1) (1 : κ)) =
      (Real.exp (-(single (-Real.log ε + 1) (1 : κ)).order)).toNNReal := by
    classical
    change (if _ = 0 then 0 else _) = _
    exact ite_eq_right_iff.2 fun h => absurd h hne
  rw [habs, order_single one_ne_zero,
    Real.toNNReal_lt_iff_lt_coe (Real.exp_pos _).le, neg_add, neg_neg, Real.exp_add,
    Real.exp_log (by exact_mod_cast hε)]
  have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  nlinarith

/-- **Theorem 5.1.5(b)** for `Ω = κ((t^ℝ))`: every Cauchy sequence for the absolute value has a limit. -/
theorem exists_limit_absVal (a : ℕ → HahnSeries ℝ κ)
    (ha : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → absVal (a i - a j) < ε) :
    ∃ x : HahnSeries ℝ κ, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i → absVal (a i - x) < ε := by
  choose N hN using fun δ : ℝ => ha _ (absVal_single_pos (κ := κ) δ)
  have key : ∀ δ γ : ℝ, γ ≤ δ → ∀ i, N δ ≤ i → (a i).coeff γ = (a (N γ)).coeff γ := by
    intro δ γ hγ i hi
    have h1 := coeff_eq_of_absVal_sub_lt
      (hN δ i (max i (N γ)) hi (hi.trans (le_max_left _ _))) hγ
    have h2 := coeff_eq_of_absVal_sub_lt
      (hN γ (max i (N γ)) (N γ) (le_max_right _ _) le_rfl) le_rfl
    rw [h1, h2]
  have hsub : ∀ δ, {γ | (a (N γ)).coeff γ ≠ 0} ∩ Set.Iic δ ⊆ (a (N δ)).support := by
    rintro δ γ ⟨hγ, hγδ⟩
    rwa [mem_support, key δ γ hγδ (N δ) le_rfl]
  have hwf : Set.IsWF {γ | (a (N γ)).coeff γ ≠ 0} := by
    rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    have hwf0 := (a (N (f 0))).isPWO_support.isWF
    rw [Set.isWF_iff_no_descending_seq] at hwf0
    exact hwf0 f hf fun n => hsub (f 0) ⟨hmem n, hf.antitone (Nat.zero_le n)⟩
  let x : HahnSeries ℝ κ := ⟨fun γ => (a (N γ)).coeff γ, hwf.isPWO⟩
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_absVal_single_lt (κ := κ) hε
  exact ⟨N δ, fun i hi => (absVal_sub_le_of_coeff_eq fun γ hγ => key δ γ hγ i hi).trans_lt hδ⟩

end Singularity.Charts

namespace Singularity.Monomialization

open Charts

universe u

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Proposition 14.1.1(a), the completeness: if `κ` satisfies the hypotheses of Proposition 14.1.1, then every Cauchy sequence in the big field `Ω = κ((t^ℝ))` for `|·|` has a limit. This is Theorem 5.1.5(b), which needs no hypothesis on `κ`. -/
theorem IsBigFieldConstants.exists_limit_absVal (_ : IsBigFieldConstants k κ)
    (a : ℕ → HahnSeries ℝ κ)
    (ha : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → absVal (a i - a j) < ε) :
    ∃ x : HahnSeries ℝ κ, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i → absVal (a i - x) < ε :=
  Charts.exists_limit_absVal a ha

end Singularity.Monomialization
