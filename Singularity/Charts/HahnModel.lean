/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnComplete
import Singularity.Charts.HahnField
import Singularity.Monomialization.Chart.Refinement
import Singularity.Valuation.HahnAlgClosed.Basic

/-!
# The model

Proposition 20.2.2(a) and (b) of Volume 10, for the model `Ω = κ((t^ℝ))` with the absolute value `|f| = exp (-ord f)` (`Charts.absVal`).

(a) If `κ` is algebraically closed, then `Ω` is algebraically closed, hence perfect. This is Theorem 5.1.6(a), `T5HahnAlgClosed.isAlgClosed_hahnSeries`.

(b) `Ω` is maximal, that is, it has no proper immediate extension (Theorem 5.1.5(a), `Charts.isMaximallyComplete_absVal`), and complete (Theorem 5.1.5(b), `Charts.exists_limit_absVal`). Its value group is `ℝ`: every non-zero `f` has `|f| = exp (-ord f)` (`Charts.absVal_of_ne_zero`), and every positive real number is an absolute value (`Charts.exists_absVal_eq`). Its residue field is `κ`: the residue of `f` with `|f| ≤ 1` is its constant coefficient (`Charts.residue`), and this map is a surjective ring map from the valuation ring to `κ` whose kernel is `{f : |f| < 1}`.

## Main results

* `Charts.isAlgClosed_model`: Proposition 20.2.2(a).
* `Charts.absVal_single_neg_log`: Theorem 5.2.5(c), `|t^{-log c}| = c` for every real `c > 0`.
* `Charts.exists_absVal_eq`: every positive real number is the absolute value of an element of `Ω`.
* `Charts.residueRingHom`, `Charts.residueRingHom_surjective`, `Charts.residueRingHom_eq_zero_iff`: the residue map from the valuation ring of `Ω` onto `κ`, with kernel the elements of absolute value less than `1`.
* `Charts.IsNearIdentityOn.residue_eq`: an automorphism of `Ω` near the identity on `k` (Definition 20.3.6) induces the identity on `k` modulo the maximal ideal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

/-- **Proposition 20.2.2(a).** If `κ` is algebraically closed, then the model `Ω = κ((t^ℝ))` is algebraically closed (Theorem 5.1.6(a)), hence perfect. -/
theorem isAlgClosed_model [IsAlgClosed κ] :
    IsAlgClosed (HahnSeries ℝ κ) ∧ PerfectField (HahnSeries ℝ κ) :=
  ⟨inferInstance, inferInstance⟩

/-- **Theorem 5.2.5(c)**, (I2): for every real number `c > 0` the element `t^{-log c}` of `Ω` has absolute value `c`, since `|t^{-log c}| = e^{log c} = c`. -/
theorem absVal_single_neg_log {c : ℝ≥0} (hc : 0 < c) :
    absVal (HahnSeries.single (-Real.log c) (1 : κ)) = c := by
  rw [absVal_of_ne_zero (HahnSeries.single_ne_zero one_ne_zero), HahnSeries.order_single one_ne_zero,
    neg_neg, Real.exp_log (NNReal.coe_pos.2 hc), Real.toNNReal_coe]

/-- Proposition 20.2.2(b), the value group: every positive real number `x` is the absolute value of an element of `Ω`, namely of `t^{-log x}` (Theorem 5.2.5(c), `Charts.absVal_single_neg_log`). -/
theorem exists_absVal_eq {x : ℝ≥0} (hx : 0 < x) : ∃ f : HahnSeries ℝ κ, absVal f = x :=
  ⟨_, absVal_single_neg_log hx⟩

/-- An element `f` with `|f| ≤ 1` has residue `0` exactly when `|f| < 1`. -/
theorem residue_eq_zero_iff {f : HahnSeries ℝ κ} (hf : absVal f ≤ 1) : residue f = 0 ↔ absVal f < 1 :=
  ⟨fun h => lt_of_le_of_ne hf fun h1 => Monomialization.residue_ne_zero_of_absVal_eq_one h1 h,
    Monomialization.residue_eq_zero_of_absVal_lt_one⟩

/-- An automorphism `g` of `Ω` near the identity on `k` induces the identity on `k` modulo the maximal ideal: the residue of `g(c)` is `c` for `c ∈ k` (the remark after Definition 20.3.6), since `|g(c) - c| < 1`. -/
theorem IsNearIdentityOn.residue_eq {k : Type u} [Field k] [Algebra k κ]
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (h : IsNearIdentityOn k g) (c : k) :
    residue (g (algebraMap k (HahnSeries ℝ κ) c)) = algebraMap k κ c := by
  obtain ⟨ϑ, hϑ, hle⟩ := h
  rw [Monomialization.residue_eq_of_absVal_sub_lt_one ((hle c).trans_lt hϑ),
    HahnSeries.algebraMap_apply, Monomialization.residue_C]

/-- The residue map from the valuation ring `{f : |f| ≤ 1}` of `Ω` to `κ`, `f ↦` its constant coefficient (Proposition 20.2.2(b)). -/
noncomputable def residueRingHom : (absVal (κ := κ)).integer →+* κ where
  toFun f := residue (f : HahnSeries ℝ κ)
  map_one' := by simpa using Monomialization.residue_C (1 : κ)
  map_mul' f g := Monomialization.residue_mul f.2 g.2
  map_zero' := by simpa using Monomialization.residue_C (0 : κ)
  map_add' f g := Monomialization.residue_add _ _

theorem residueRingHom_apply (f : (absVal (κ := κ)).integer) :
    residueRingHom f = residue (f : HahnSeries ℝ κ) :=
  rfl

/-- **Proposition 20.2.2(b), the residue field.** The residue map of `Ω` is onto `κ`. -/
theorem residueRingHom_surjective : Function.Surjective (residueRingHom (κ := κ)) := fun c =>
  ⟨⟨HahnSeries.C c, absVal_C_le_one c⟩, Monomialization.residue_C c⟩

/-- **Proposition 20.2.2(b), the residue field.** The kernel of the residue map of `Ω` is the set of elements of absolute value less than `1`, the maximal ideal of the valuation ring. -/
theorem residueRingHom_eq_zero_iff {f : (absVal (κ := κ)).integer} :
    residueRingHom f = 0 ↔ absVal (f : HahnSeries ℝ κ) < 1 :=
  residue_eq_zero_iff f.2

end Singularity.Charts
