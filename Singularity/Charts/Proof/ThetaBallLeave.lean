/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.Proof.ThetaBallMove
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Visible translates of ball points leave the ball

Let `π'` be a flow translate of a ball point `π` along a translation `α`, rescaled by `v`, at a parameter `c` (`Charts.IsFlowTranslate`), and write `co e = v^e coeff_e α(f)` for the scaled coefficients of `f`. This file compares the move `π'(f) - π(f)` with the open unit ball. This is item E1-Da β2 of Statement C: the translation is visible at `f` exactly when the translates at unit parameters off finitely many residue classes leave the ball around `π` at `f`.

* If every `co e` of positive degree has `|co e| < 1`, then `|π'(f) - π(f)| < 1` for every `|c| ≤ 1`.
* If some `co e₀` with `e₀ ≥ 1` has `|co e₀| = 1`, the residue polynomial `P = Σ_{e=1}^{N} res(co e) X^e` is nonzero, and `|π'(f) - π(f)| = 1` for every unit `c` whose residue is not a root of `P`.

For example, take `t` with `|t| = 1` and a transcendental residue, `L = k(t)`, the Taylor shift `α(f) = f(t + X)`, `v = 1` and `π` the inclusion, so that `π'(f) = f(t + c)`. For `f = t^2` the scaled coefficients are `2t`, `1` and `0` from degree `3` on, so `P = 2 res(t) X + X^2` with roots `0` and `-2 res(t)`. Indeed `π'(t^2) - t^2 = c (2t + c)`, which has absolute value `1` for a unit `c` unless `res(c) = -2 res(t)`, and vanishes at `c = -2t`.

## Main results

* `Charts.IsFlowTranslate.absVal_sub_lt_one`, `absVal_sub_coord_lt`: invisible translates stay in the ball.
* `Charts.scaledResiduePoly`: the residue polynomial of the scaled coefficients.
* `Charts.IsFlowTranslate.absVal_sub_eq_one`: visible translates leave the ball off the roots of the residue polynomial.
* `Charts.IsFlowTranslate.exists_tame`: one unit translate bounds the degrees with `|co e| = 1`.
* `Charts.IsFlowTranslate.exists_finset_absVal_sub_eq_one_of_unit`: the form with the finite set of residues first.

## The proof

`π'(f) - π(f)` is the sum of the terms `π(co e) c^e` of positive degree. A small family attains the absolute value of its sum at one of its terms (`Charts.exists_absVal_hsum_le`), which gives the strict bound. A ball point moves the closed unit ball by less than `1`, so it keeps residues, and for `|c| = 1` the residue of the sum is the finite sum of the residues of the terms, that is `P(res c)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {L : IntermediateField k (HahnSeries ℝ κ)} {α : L → PowerSeries L}
  {S : Subring (HahnSeries ℝ κ)} {v c : HahnSeries ℝ κ} {Z : Set (HahnSeries ℝ κ)}
  {π π' : S →+* HahnSeries ℝ κ} {r : ℕ} {z : Fin r → HahnSeries ℝ κ} {η : ℝ≥0}

/-- The **residue polynomial** `Σ_{e=1}^{N} res(v^e coeff_e α(f)) X^e` of the scaled coefficients of `f` of degrees `1` to `N`. -/
noncomputable def scaledResiduePoly (L : IntermediateField k Ω) (α : L → PowerSeries L) (v f : Ω)
    (N : ℕ) : Polynomial κ :=
  ∑ e ∈ Finset.Icc 1 N, Polynomial.C (residue (v ^ e * seriesCoeff L α e f)) * Polynomial.X ^ e

/-- The coefficient of degree `1 ≤ e ≤ N` of the residue polynomial is the residue of the scaled coefficient of degree `e`. -/
theorem coeff_scaledResiduePoly {f : HahnSeries ℝ κ} {N e : ℕ} (he1 : 1 ≤ e) (heN : e ≤ N) :
    (scaledResiduePoly L α v f N).coeff e = residue (v ^ e * seriesCoeff L α e f) := by
  classical
  rw [scaledResiduePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_Icc.2 ⟨he1, heN⟩)

/-- The residue polynomial is nonzero when a scaled coefficient of degree `1 ≤ e ≤ N` has absolute value `1`. -/
theorem scaledResiduePoly_ne_zero {f : HahnSeries ℝ κ} {N e : ℕ} (he1 : 1 ≤ e) (heN : e ≤ N)
    (h1 : absVal (v ^ e * seriesCoeff L α e f) = 1) : scaledResiduePoly L α v f N ≠ 0 :=
  fun h0 => Monomialization.residue_ne_zero_of_absVal_eq_one h1 (by
    rw [← coeff_scaledResiduePoly he1 heN, h0, Polynomial.coeff_zero])

/-- The value of the residue polynomial at `x ∈ κ`. -/
theorem eval_scaledResiduePoly {f : HahnSeries ℝ κ} {N : ℕ} (x : κ) :
    (scaledResiduePoly L α v f N).eval x =
      ∑ e ∈ Finset.Icc 1 N, residue (v ^ e * seriesCoeff L α e f) * x ^ e := by
  simp only [scaledResiduePoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

namespace IsFlowTranslate

/-- The translate moves `f ∈ S ∩ L` by less than any `M > 0` that bounds the terms of positive degree strictly. -/
theorem absVal_sub_lt_of_terms (ht : IsFlowTranslate L α S v c Z π π')
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) {f : S} (hf : (f : Ω) ∈ L)
    (co : ℕ → S) (hco : ∀ e, (co e : Ω) = v ^ e * seriesCoeff L α e f) {M : ℝ≥0}
    (hM0 : 0 < M) (hM : ∀ e, 1 ≤ e → absVal (π (co e) * c ^ e) < M) :
    absVal (π' f - π f) < M := by
  classical
  obtain ⟨h, hπ'⟩ := ht.2 f hf co hco
  have h0 : co 0 = f := Subtype.ext (by rw [hco, scaledCoeff_zero hα0 hf])
  have hsub : π' f - π f = (h.family - HahnSeries.SummableFamily.single 0 (π f)).hsum := by
    rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single, hπ']
  rw [hsub]
  by_cases hs0 : (h.family - HahnSeries.SummableFamily.single 0 (π f)).hsum = 0
  · rw [hs0, map_zero]
    exact hM0
  obtain ⟨e, he⟩ := exists_absVal_hsum_le _ hs0
  refine he.trans_lt ?_
  simp only [HahnSeries.SummableFamily.sub_apply, IsSmall.family_apply,
    HahnSeries.SummableFamily.single_toFun]
  rcases eq_or_ne e 0 with rfl | he0
  · rw [Pi.single_eq_same, h0, pow_zero, mul_one, sub_self, map_zero]
    exact hM0
  · rw [Pi.single_eq_of_ne he0, sub_zero]
    exact hM e (Nat.one_le_iff_ne_zero.2 he0)

/-- **An invisible translate stays in the ball.** For `|c| ≤ 1`, if the scaled coefficients of positive degree of `f ∈ S ∩ L` have absolute value less than `1`, the translate of a ball point moves `f` by less than `1`. -/
theorem absVal_sub_lt_one (ht : IsFlowTranslate L α S v c Z π π')
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (hπ : IsBallPoint k S z η π)
    (hc : absVal c ≤ 1) {f : S} (hf : (f : Ω) ∈ L) (co : ℕ → S)
    (hco : ∀ e, (co e : Ω) = v ^ e * seriesCoeff L α e f)
    (hnv : ∀ e, 1 ≤ e → absVal (co e : Ω) < 1) : absVal (π' f - π f) < 1 :=
  ht.absVal_sub_lt_of_terms hα0 hf co hco one_pos fun e he => by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hc)).trans_lt
      (hπ.absVal_map_lt_one (hnv e he))

/-- **An invisible translate keeps the coordinates.** For `|c| ≤ 1`, if the scaled coefficients of positive degree of a coordinate `z_i ∈ S ∩ L`, divided by `z_i`, lie in `S` and have absolute value less than `1`, the translate of a ball point moves `z_i` by less than `|z_i|`. -/
theorem absVal_sub_coord_lt (ht : IsFlowTranslate L α S v c Z π π')
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (hπ : IsBallPoint k S z η π)
    (hc : absVal c ≤ 1) {i : Fin r} (hz : z i ∈ S) (hzL : z i ∈ L)
    (hint_z : ∀ e, v ^ e * seriesCoeff L α e (z i) / z i ∈ S)
    (hnv_z : ∀ e, 1 ≤ e → absVal (v ^ e * seriesCoeff L α e (z i) / z i) < 1) :
    absVal (π' ⟨z i, hz⟩ - π ⟨z i, hz⟩) < absVal (z i) := by
  have hpos : 0 < absVal (z i) := zero_le.trans_lt (hπ.coord i hz)
  have hz0 : z i ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hpos
    exact lt_irrefl _ hpos
  have hmem : ∀ e, v ^ e * seriesCoeff L α e (z i) ∈ S := fun e => by
    rw [← div_mul_cancel₀ (v ^ e * seriesCoeff L α e (z i)) hz0]
    exact S.mul_mem (hint_z e) hz
  have hsplit : ∀ e, (⟨_, hmem e⟩ : S) = ⟨_, hint_z e⟩ * ⟨z i, hz⟩ := fun e => by
    apply Subtype.ext
    rw [Subring.coe_mul]
    exact (div_mul_cancel₀ _ hz0).symm
  refine ht.absVal_sub_lt_of_terms (f := ⟨z i, hz⟩) hα0 hzL (fun e => ⟨_, hmem e⟩)
    (fun _ => rfl) hpos fun e he => ?_
  show absVal (π ⟨_, hmem e⟩ * c ^ e) < absVal (z i)
  rw [hsplit e, map_mul, map_mul, map_mul, map_pow, hπ.absVal_map_coord i hz]
  calc absVal (π ⟨_, hint_z e⟩) * absVal (z i) * absVal c ^ e
        ≤ absVal (π ⟨_, hint_z e⟩) * absVal (z i) :=
        mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hc)
    _ < 1 * absVal (z i) := mul_lt_mul_of_pos_right (hπ.absVal_map_lt_one (hnv_z e he)) hpos
    _ = absVal (z i) := one_mul _

/-- **A visible translate leaves the ball.** Let `π` be a ball point of a ring `S` with `|S| ≤ 1`, and `f ∈ S ∩ L` with scaled coefficients `co e` in `S`, of absolute value less than `1` beyond `N`, and `|co e₀| = 1` for some `1 ≤ e₀ ≤ N`. Then every flow translate at a parameter `c` with `|c| = 1`, whose residue is not a root of the residue polynomial, moves `f` by exactly `1`. -/
theorem absVal_sub_eq_one (ht : IsFlowTranslate L α S v c Z π π')
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (hπ : IsBallPoint k S z η π)
    (hS1 : ∀ f ∈ S, absVal f ≤ 1) {f : S} (hf : (f : Ω) ∈ L) (co : ℕ → S)
    (hco : ∀ e, (co e : Ω) = v ^ e * seriesCoeff L α e f) {N e₀ : ℕ}
    (hN : ∀ e, N < e → absVal (co e : Ω) < 1) (he1 : 1 ≤ e₀) (heN : e₀ ≤ N)
    (h1 : absVal (co e₀ : Ω) = 1) (hc : absVal c = 1)
    (hres : residue c ∉ (scaledResiduePoly L α v f N).roots) : absVal (π' f - π f) = 1 := by
  classical
  obtain ⟨h, hπ'⟩ := ht.2 f hf co hco
  have h0 : co 0 = f := Subtype.ext (by rw [hco, scaledCoeff_zero hα0 hf])
  set s := h.family - HahnSeries.SummableFamily.single 0 (π f) with hs_def
  have hsub : π' f - π f = s.hsum := by
    rw [hs_def, HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single, hπ']
  have hs0 : s 0 = 0 := by
    simp only [hs_def, HahnSeries.SummableFamily.sub_apply, IsSmall.family_apply,
      HahnSeries.SummableFamily.single_toFun, Pi.single_eq_same]
    rw [h0, pow_zero, mul_one, sub_self]
  have hs1 : ∀ e, e ≠ 0 → s e = π (co e) * c ^ e := fun e he => by
    simp only [hs_def, HahnSeries.SummableFamily.sub_apply, IsSmall.family_apply,
      HahnSeries.SummableFamily.single_toFun, Pi.single_eq_of_ne he, sub_zero]
  have habs : ∀ e, absVal (π (co e) * c ^ e) = absVal (π (co e)) := fun e => by
    rw [map_mul, map_pow, hc, one_pow, mul_one]
  have hle : ∀ e, absVal (π (co e)) ≤ 1 := fun e => hπ.absVal_map_le_one (hS1 _ (co e).2)
  have hsupp : {e | (s e).coeff 0 ≠ 0} ⊆ ↑(Finset.Icc 1 N) := by
    intro e he
    simp only [Set.mem_ofPred_eq] at he
    rw [Finset.coe_Icc, Set.mem_Icc]
    rcases eq_or_ne e 0 with rfl | he0
    · rw [hs0, HahnSeries.coeff_zero] at he
      exact absurd rfl he
    refine ⟨Nat.one_le_iff_ne_zero.2 he0, not_lt.1 fun hNe => he ?_⟩
    rw [hs1 e he0]
    exact Monomialization.residue_eq_zero_of_absVal_lt_one
      (by rw [habs]; exact hπ.absVal_map_lt_one (hN e hNe))
  have hresd : residue (π' f - π f) = (scaledResiduePoly L α v f N).eval (residue c) := by
    rw [eval_scaledResiduePoly, hsub]
    show s.hsum.coeff 0 = _
    rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hsupp]
    refine Finset.sum_congr rfl fun e he => ?_
    show residue (s e) = _
    rw [hs1 e (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 he).1),
      Monomialization.residue_mul (hle e) (by rw [map_pow, hc, one_pow]),
      Monomialization.residue_eq_of_absVal_sub_lt_one (hπ.near (co e)), hco,
      Monomialization.residue_pow hc.le]
  have hP : scaledResiduePoly L α v f N ≠ 0 :=
    scaledResiduePoly_ne_zero he1 heN (by rw [← hco]; exact h1)
  have hne : residue (π' f - π f) ≠ 0 := by
    rw [hresd]
    exact fun h0 => hres ((Polynomial.mem_roots hP).2 h0)
  have hdle : absVal (π' f - π f) ≤ 1 := by
    rw [hsub]
    refine absVal_hsum_le s fun e => ?_
    rcases eq_or_ne e 0 with rfl | he0
    · rw [hs0, map_zero]
      exact zero_le
    · rw [hs1 e he0, habs]
      exact hle e
  exact le_antisymm hdle (not_lt.1 fun hlt =>
    hne (Monomialization.residue_eq_zero_of_absVal_lt_one hlt))

/-- **Tameness from one unit translate.** If `π` has a flow translate at a parameter `c` with `|c| = 1`, only finitely many scaled coefficients of `f` have absolute value `1`, since the terms of the translate form a small family. -/
theorem exists_tame (ht : IsFlowTranslate L α S v c Z π π') (hπ : IsBallPoint k S z η π)
    (hS1 : ∀ f ∈ S, absVal f ≤ 1) (hc : absVal c = 1) {f : S} (hf : (f : Ω) ∈ L)
    (co : ℕ → S) (hco : ∀ e, (co e : Ω) = v ^ e * seriesCoeff L α e f) :
    ∃ N, ∀ e, N < e → absVal (co e : Ω) < 1 := by
  obtain ⟨h, -⟩ := ht.2 f hf co hco
  obtain ⟨N, hN⟩ := (h 1 one_pos).bddAbove
  refine ⟨N, fun e he => lt_of_le_of_ne (hS1 _ (co e).2) fun h1 => ?_⟩
  have hmem : e ∈ {i | (1 : ℝ≥0) ≤ absVal (π (co i) * c ^ i)} := by
    show 1 ≤ absVal (π (co e) * c ^ e)
    rw [map_mul, map_pow, hc, one_pow, mul_one, hπ.absVal_map_of_absVal_eq_one h1]
  exact absurd (hN hmem) (not_le.2 he)

/-- **Visible translates leave the ball off finitely many residue classes**, with a bound `N` on the degrees of the scaled coefficients of absolute value `1`. -/
theorem exists_finset_absVal_sub_eq_one
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (hπ : IsBallPoint k S z η π)
    (hS1 : ∀ f ∈ S, absVal f ≤ 1) {f : S} (hf : (f : Ω) ∈ L) (co : ℕ → S)
    (hco : ∀ e, (co e : Ω) = v ^ e * seriesCoeff L α e f) {N e₀ : ℕ}
    (hN : ∀ e, N < e → absVal (co e : Ω) < 1) (he1 : 1 ≤ e₀) (h1 : absVal (co e₀ : Ω) = 1) :
    ∃ T : Finset κ, ∀ (c₁ : Ω) (π₁ : S →+* Ω), absVal c₁ = 1 → residue c₁ ∉ T →
      IsFlowTranslate L α S v c₁ Z π π₁ → absVal (π₁ f - π f) = 1 := by
  classical
  have heN : e₀ ≤ N := not_lt.1 fun h => (hN e₀ h).ne h1
  exact ⟨(scaledResiduePoly L α v f N).roots.toFinset, fun c₁ π₁ hc hres ht =>
    ht.absVal_sub_eq_one hα0 hπ hS1 hf co hco hN he1 heN h1 hc
      fun hmem => hres (Multiset.mem_toFinset.2 hmem)⟩

/-- **Visible translates leave the ball off finitely many residue classes** (item E1-Da β2 of Statement C). If a scaled coefficient of positive degree of `f ∈ S ∩ L` has absolute value `1` and the ball point `π` has a flow translate at one parameter of absolute value `1`, there is a finite set `T` of residues such that every flow translate of `π` at a parameter `c` with `|c| = 1` and residue outside `T` moves `f` by exactly `1`. -/
theorem exists_finset_absVal_sub_eq_one_of_unit (ht : IsFlowTranslate L α S v c Z π π')
    (hc : absVal c = 1) (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f)
    (hπ : IsBallPoint k S z η π) (hS1 : ∀ f ∈ S, absVal f ≤ 1) {f : S} (hf : (f : Ω) ∈ L)
    (co : ℕ → S) (hco : ∀ e, (co e : Ω) = v ^ e * seriesCoeff L α e f) {e₀ : ℕ}
    (he1 : 1 ≤ e₀) (h1 : absVal (co e₀ : Ω) = 1) :
    ∃ T : Finset κ, ∀ (c₁ : Ω) (π₁ : S →+* Ω), absVal c₁ = 1 → residue c₁ ∉ T →
      IsFlowTranslate L α S v c₁ Z π π₁ → absVal (π₁ f - π f) = 1 := by
  obtain ⟨N, hN⟩ := ht.exists_tame hπ hS1 hc hf co hco
  exact exists_finset_absVal_sub_eq_one hα0 hπ hS1 hf co hco hN he1 h1

end IsFlowTranslate

end Singularity.Charts
