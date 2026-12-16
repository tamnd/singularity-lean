/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Translation
import Singularity.Charts.Proof.BallPoint
import Singularity.Charts.Proof.FlowFamilyLaw

/-!
# Flow translates of ball points

Let `α : L → L⟦X⟧` be a translation of a subfield `L` of `Ω`, `S` a subring of `Ω`, `v ∈ Ω` and `c ∈ Ω`. A ring hom `π' : S → Ω` is a flow translate of a ring hom `π : S → Ω` along `α`, rescaled by `v`, at the parameter `c`, when `π'(f) = Σ_e π(v^e coeff_e α(f)) c^e` for every `f ∈ S ∩ L` whose scaled coefficients `v^e coeff_e α(f)` lie in `S`. The terms must form a small family, and `π'` must agree with `π` on a given set `Z` of fixed elements. This file shows that a flow translate of a ball point is again a ball point when `|c| < 1` and the scaled coefficients are integral, in the sense of clause (3b) of Statement C. This is item E1-Da α of Statement C: such a translate is a move inside the unit ball.

For example, take `L = k(t)`, the ring `S` of the chart with coordinate `t`, the Taylor shift `α(f) = f(t + X)`, `v = t` and `π` the inclusion. Then `π'(f) = f(t (1 + c))`, which for `|c| < 1` moves `t` by `|c t| < |t|`.

## Main results

* `Charts.IsFlowTranslate`: the definition.
* `Charts.isFlowTranslate_zero`: every ring hom is a flow translate of itself at `c = 0`.
* `Charts.IsFlowTranslate.absVal_sub_le`, `absVal_sub_coord_le`: for `|c| ≤ 1` the translate moves each element of `S ∩ L` by at most `|c|` and each coordinate `z_i` by at most `|c| |z_i|`.
* `Charts.IsFlowTranslate.isBallPoint`: for `|c| < 1` a flow translate of a ball point is a ball point, with the same bound on `k`.

## The proof

`π'(f) - π(f)` is the sum of the terms of index `e ≥ 1`, and the sum of a summable family is at most its largest term (`Charts.absVal_hsum_le`). A ball point keeps the closed unit ball, so for `e ≥ 1` the term `π(v^e coeff_e α(f)) c^e` has absolute value at most `|c|^e ≤ |c|`. For a coordinate, write the scaled coefficient as `(v^e coeff_e α(z_i) / z_i) z_i`. Elements of `k` have no terms of positive degree, so the translate fixes them.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- The ring hom `π'` is a **flow translate** of `π` along `α`, rescaled by `v`, at the parameter `c`, fixing `Z`: `π'` agrees with `π` on `S ∩ Z`, and for `f ∈ S ∩ L` and scaled coefficients `co e = v^e coeff_e α(f)` in `S`, the terms `π(co e) c^e` form a small family with sum `π'(f)`. -/
def IsFlowTranslate (L : IntermediateField k Ω) (α : L → PowerSeries L) (S : Subring Ω)
    (v c : Ω) (Z : Set Ω) (π π' : S →+* Ω) : Prop :=
  (∀ f : S, (f : Ω) ∈ Z → π' f = π f) ∧
  ∀ f : S, (f : Ω) ∈ L → ∀ co : ℕ → S, (∀ e, (co e : Ω) = v ^ e * seriesCoeff L α e f) →
    ∃ h : IsSmall (fun e => π (co e) * c ^ e), π' f = h.family.hsum

variable {L : IntermediateField k (HahnSeries ℝ κ)} {α : L → PowerSeries L}
  {S : Subring (HahnSeries ℝ κ)} {v c : HahnSeries ℝ κ} {Z : Set (HahnSeries ℝ κ)}
  {π π' : S →+* HahnSeries ℝ κ}

/-- The scaled coefficient of degree `0` is `f` itself, when `α` has constant coefficient the identity. -/
theorem scaledCoeff_zero (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) {f : Ω}
    (hf : f ∈ L) : v ^ 0 * seriesCoeff L α 0 f = f := by
  rw [pow_zero, one_mul, seriesCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0,
    ofAmbient_of_mem hf]

/-- Every ring hom is a flow translate of itself at the parameter `0`. -/
theorem isFlowTranslate_zero (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (v : Ω)
    (Z : Set Ω) (π : S →+* Ω) : IsFlowTranslate L α S v 0 Z π π := by
  classical
  refine ⟨fun _ _ => rfl, fun f hf co hco => ?_⟩
  have h0 : co 0 = f := Subtype.ext (by rw [hco, scaledCoeff_zero hα0 hf])
  have hterm : (fun e => π (co e) * (0 : Ω) ^ e) = Pi.single 0 (π f) := by
    funext e
    rcases eq_or_ne e 0 with rfl | he
    · rw [Pi.single_eq_same, pow_zero, mul_one, h0]
    · rw [Pi.single_eq_of_ne he, zero_pow he, mul_zero]
  have hs : IsSmall (fun e => π (co e) * (0 : Ω) ^ e) := by
    intro ε hε
    refine (Set.finite_singleton 0).subset fun e he => ?_
    by_contra hne
    have he' : ε ≤ absVal (π (co e) * (0 : Ω) ^ e) := he
    rw [zero_pow hne, mul_zero, map_zero] at he'
    exact hε.not_ge he'
  refine ⟨hs, ?_⟩
  have hfam : hs.family = HahnSeries.SummableFamily.single 0 (π f) := by
    ext1 e
    simp only [IsSmall.family_apply, HahnSeries.SummableFamily.single_toFun]
    exact congrFun hterm e
  rw [hfam, HahnSeries.SummableFamily.hsum_single]

namespace IsFlowTranslate

/-- The translate moves `f ∈ S ∩ L` by at most any bound `M` on the terms of positive degree. -/
theorem absVal_sub_le_of_terms (ht : IsFlowTranslate L α S v c Z π π')
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) {f : S} (hf : (f : Ω) ∈ L)
    (co : ℕ → S) (hco : ∀ e, (co e : Ω) = v ^ e * seriesCoeff L α e f) {M : ℝ≥0}
    (hM : ∀ e, 1 ≤ e → absVal (π (co e) * c ^ e) ≤ M) : absVal (π' f - π f) ≤ M := by
  classical
  obtain ⟨h, hπ'⟩ := ht.2 f hf co hco
  have h0 : co 0 = f := Subtype.ext (by rw [hco, scaledCoeff_zero hα0 hf])
  have hsub : π' f - π f = (h.family - HahnSeries.SummableFamily.single 0 (π f)).hsum := by
    rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single, hπ']
  rw [hsub]
  refine absVal_hsum_le _ fun e => ?_
  simp only [HahnSeries.SummableFamily.sub_apply, IsSmall.family_apply,
    HahnSeries.SummableFamily.single_toFun]
  rcases eq_or_ne e 0 with rfl | he
  · rw [Pi.single_eq_same, h0, pow_zero, mul_one, sub_self, map_zero]
    exact zero_le
  · rw [Pi.single_eq_of_ne he, sub_zero]
    exact hM e (Nat.one_le_iff_ne_zero.2 he)

variable {r : ℕ} {z : Fin r → HahnSeries ℝ κ} {η : ℝ≥0}

/-- For `|c| ≤ 1` the translate of a ball point moves each `f ∈ S ∩ L` by at most `|c|`, when the scaled coefficients lie in `S` and `|S| ≤ 1`. -/
theorem absVal_sub_le (ht : IsFlowTranslate L α S v c Z π π')
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (hπ : IsBallPoint k S z η π)
    (hS1 : ∀ f ∈ S, absVal f ≤ 1) (hint : ∀ f ∈ S, ∀ e, v ^ e * seriesCoeff L α e f ∈ S)
    (hc : absVal c ≤ 1) {f : S} (hf : (f : Ω) ∈ L) : absVal (π' f - π f) ≤ absVal c := by
  refine ht.absVal_sub_le_of_terms hα0 hf (fun e => ⟨_, hint f f.2 e⟩) (fun _ => rfl)
    fun e he => ?_
  show absVal (π ⟨_, hint f f.2 e⟩ * c ^ e) ≤ absVal c
  rw [map_mul, map_pow]
  calc absVal (π ⟨_, hint f f.2 e⟩) * absVal c ^ e ≤ 1 * absVal c :=
        mul_le_mul' (hπ.absVal_map_le_one (hS1 _ (hint f f.2 e)))
          (pow_le_of_le_one zero_le hc (Nat.one_le_iff_ne_zero.1 he))
    _ = absVal c := one_mul _

/-- For `|c| ≤ 1` the translate of a ball point moves each coordinate `z_i ∈ S ∩ L` by at most `|c| |z_i|`, when its scaled coefficients divided by `z_i` lie in `S`. -/
theorem absVal_sub_coord_le (ht : IsFlowTranslate L α S v c Z π π')
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (hπ : IsBallPoint k S z η π)
    (hS1 : ∀ f ∈ S, absVal f ≤ 1) (hc : absVal c ≤ 1) {i : Fin r} (hz : z i ∈ S)
    (hzL : z i ∈ L) (hint_z : ∀ e, v ^ e * seriesCoeff L α e (z i) / z i ∈ S) :
    absVal (π' ⟨z i, hz⟩ - π ⟨z i, hz⟩) ≤ absVal c * absVal (z i) := by
  have hz0 : z i ≠ 0 := fun h0 => by
    have h := zero_le.trans_lt (hπ.coord i hz)
    rw [h0, map_zero] at h
    exact lt_irrefl _ h
  have hmem : ∀ e, v ^ e * seriesCoeff L α e (z i) ∈ S := fun e => by
    rw [← div_mul_cancel₀ (v ^ e * seriesCoeff L α e (z i)) hz0]
    exact S.mul_mem (hint_z e) hz
  have hsplit : ∀ e, (⟨_, hmem e⟩ : S) = ⟨_, hint_z e⟩ * ⟨z i, hz⟩ := fun e => by
    apply Subtype.ext
    rw [Subring.coe_mul]
    exact (div_mul_cancel₀ _ hz0).symm
  refine ht.absVal_sub_le_of_terms (f := ⟨z i, hz⟩) (M := absVal c * absVal (z i)) hα0 hzL
    (fun e => ⟨_, hmem e⟩) (fun _ => rfl) fun e he => ?_
  show absVal (π ⟨_, hmem e⟩ * c ^ e) ≤ absVal c * absVal (z i)
  rw [hsplit e, map_mul, map_mul, map_mul, map_pow, hπ.absVal_map_coord i hz]
  calc absVal (π ⟨_, hint_z e⟩) * absVal (z i) * absVal c ^ e
        ≤ 1 * absVal (z i) * absVal c :=
        mul_le_mul' (mul_le_mul' (hπ.absVal_map_le_one (hS1 _ (hint_z e))) le_rfl)
          (pow_le_of_le_one zero_le hc (Nat.one_le_iff_ne_zero.1 he))
    _ = absVal c * absVal (z i) := by rw [one_mul, mul_comm]

/-- The translate fixes `k` when the translation has no terms of positive degree on `k`. -/
theorem map_algebraMap (ht : IsFlowTranslate L α S v c Z π π')
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f)
    (hk : ∀ (a : k) e, 1 ≤ e → seriesCoeff L α e (algebraMap k Ω a) = 0) (a : k)
    (h : algebraMap k Ω a ∈ S) : π' ⟨_, h⟩ = π ⟨_, h⟩ := by
  have hmem : ∀ e, v ^ e * seriesCoeff L α e (algebraMap k Ω a) ∈ S := fun e => by
    rcases eq_or_ne e 0 with rfl | he
    · rwa [scaledCoeff_zero hα0 (IntermediateField.algebraMap_mem L a)]
    · rw [hk a e (Nat.one_le_iff_ne_zero.2 he), mul_zero]
      exact S.zero_mem
  have hle := ht.absVal_sub_le_of_terms (M := 0) hα0 (f := ⟨_, h⟩)
    (IntermediateField.algebraMap_mem L a) (fun e => ⟨_, hmem e⟩) (fun _ => rfl) fun e he => by
      show absVal (π ⟨_, hmem e⟩ * c ^ e) ≤ 0
      have hz : (⟨_, hmem e⟩ : S) = 0 := Subtype.ext (by
        change v ^ e * seriesCoeff L α e (algebraMap k Ω a) = 0
        rw [hk a e he, mul_zero])
      rw [hz, map_zero, zero_mul, map_zero]
  exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))

/-- **A translate is a ball move** (item E1-Da α of Statement C). For `|c| < 1`, a flow translate of a ball point of a ring `S ⊆ L` with `|S| ≤ 1` is a ball point with the same bound on `k`, when the scaled coefficients `v^e coeff_e α(f)` of `f ∈ S`, and `v^e coeff_e α(z_i) / z_i` of the coordinates in `S`, lie in `S`. -/
theorem isBallPoint (ht : IsFlowTranslate L α S v c Z π π')
    (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f)
    (hk : ∀ (a : k) e, 1 ≤ e → seriesCoeff L α e (algebraMap k Ω a) = 0)
    (hπ : IsBallPoint k S z η π) (hSL : ∀ f ∈ S, f ∈ L) (hS1 : ∀ f ∈ S, absVal f ≤ 1)
    (hint : ∀ f ∈ S, ∀ e, v ^ e * seriesCoeff L α e f ∈ S)
    (hint_z : ∀ i, z i ∈ S → ∀ e, v ^ e * seriesCoeff L α e (z i) / z i ∈ S)
    (hc : absVal c < 1) : IsBallPoint k S z η π' where
  near f := by
    rw [← sub_add_sub_cancel (π' f) (π f) (f : Ω)]
    exact Valuation.map_add_lt _
      ((ht.absVal_sub_le hα0 hπ hS1 hint hc.le (hSL f f.2)).trans_lt hc) (hπ.near f)
  coord i h := by
    rw [← sub_add_sub_cancel (π' ⟨z i, h⟩) (π ⟨z i, h⟩) (z i)]
    have hpos : 0 < absVal (z i) := (zero_le.trans_lt (hπ.coord i h))
    exact Valuation.map_add_lt _ ((ht.absVal_sub_coord_le hα0 hπ hS1 hc.le h (hSL _ h)
      (hint_z i h)).trans_lt (mul_lt_of_lt_one_left hpos hc)) (hπ.coord i h)
  ground a h := by
    rw [ht.map_algebraMap hα0 hk a h]
    exact hπ.ground a h

end IsFlowTranslate

end Singularity.Charts
