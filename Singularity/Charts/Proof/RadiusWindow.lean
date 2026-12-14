/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CorankDrop

/-!
# The radius step of the push window

The proof of Statement C (Volume 10, Chapter 21) moves the old flows of a configuration across a push of radius `c` just above the radius `r` of a formal flow `α` (Section 21.3, Part 4, move 3). The push window asks for `r < c < min ρ(δ_{t, i})`, where `δ_{t, i}` are finitely many elements and `ρ(δ)` is the own radius of `δ`, the largest `s` with `|coeff_e α(δ)| s^e ≤ |δ|` for all `e`. This file proves the radius step of that window: if `α` is not tight at `r`, every element whose coefficients are bounded at some radius above `r` has its own radius above `r`, and finitely many of them have a common one.

**The proof.** The constant coefficient is `f`, so the bound at `e = 0` is an equality. For `e ≥ 1` the inequality `|coeff_e α(f)| r^e < |f|` is strict for `f ≠ 0`, since `α` is not tight at `r` (`Charts.FormalFlow.absVal_coeff_mul_radius_lt`). Fix `s₁` with `r < s₁ < s₀`. For `s ≤ s₁` the bound `M` at `s₀` gives `|coeff_e α(f)| s^e ≤ M (s₁ / s₀)^e`, which is below `|f|` for all `e ≥ E`. Each of the finitely many `e < E` keeps its strict inequality for `s` near `r`.

## Main results

* `Charts.FormalFlow.eventually_absVal_coeff_mul_le_of_not_isTightAt`: for `s > r` close enough to `r`, `|coeff_e α(f)| s^e ≤ |f|` for all `e`.
* `Charts.FormalFlow.exists_lt_absVal_coeff_mul_le_of_not_isTightAt`: such an `s` exists below any given bound `b > r`.
* `Charts.FormalFlow.exists_lt_forall_finset_absVal_coeff_mul_le_of_not_isTightAt`: one such `s` below `b` serves a finite set of elements.
* `Charts.FormalFlow.absVal_coeff_mul_le_of_le`: the bounds pass to smaller radii.

## The choices

There is no definition of the own radius `ρ(f)` here. The statements give the bounds at `s` directly, which is what the window uses: the window intersects the interval `(r, s)` with the other constraints on `c`, and the bounds pass to every `c ≤ s`. The bound at `s₀` is a hypothesis, since it does not follow from the flow alone. The element `f = 0` is allowed, since every bound holds for it.
-/

open NNReal Filter Topology

universe u

namespace Singularity.Charts

namespace FormalFlow

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {F : FormalFlow L}

/-- The bounds `|coeff_e α(f)| s^e ≤ |f|` pass from `s` to every `t ≤ s`. -/
theorem absVal_coeff_mul_le_of_le {f : L} {s t : ℝ≥0} (hts : t ≤ s)
    (h : ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s ^ e ≤
      absVal (f : HahnSeries ℝ κ)) (e : ℕ) :
    absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * t ^ e ≤
      absVal (f : HahnSeries ℝ κ) :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hts e) zero_le).trans (h e)

/-- Lemma (L) of the push window: if `α` is not tight at its radius `r` and the coefficients of
`α(f)` are bounded at some `s₀ > r`, then `|coeff_e α(f)| s^e ≤ |f|` for all `e` and all `s > r`
close enough to `r`. -/
theorem eventually_absVal_coeff_mul_le_of_not_isTightAt (ht : ¬ IsTightAt L F.toAlgHom F.radius)
    (f : L) {s₀ M : ℝ≥0} (hs₀ : F.radius < s₀)
    (hM : ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s₀ ^ e ≤ M) :
    ∀ᶠ s in 𝓝[>] F.radius, ∀ e,
      absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s ^ e ≤
        absVal (f : HahnSeries ℝ κ) := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact Eventually.of_forall fun s e => by simp
  have hf' : (f : HahnSeries ℝ κ) ≠ 0 := by exact_mod_cast hf
  have hA : 0 < absVal (f : HahnSeries ℝ κ) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hf')
  obtain ⟨s₁, hrs₁, hs₁⟩ := exists_between hs₀
  have hs₀0 : s₀ ≠ 0 := (lt_of_le_of_lt zero_le hs₀).ne'
  have hq : s₁ / s₀ < 1 := (div_lt_one (pos_iff_ne_zero.2 hs₀0)).2 hs₁
  have htend : Tendsto (fun e : ℕ => M * (s₁ / s₀) ^ e) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).const_mul M
  obtain ⟨E, hE⟩ := eventually_atTop.1 (htend.eventually_lt_const hA)
  have hhead : ∀ e ∈ Finset.range E, ∀ᶠ s in 𝓝 F.radius,
      absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s ^ e ≤
        absVal (f : HahnSeries ℝ κ) := by
    intro e _
    rcases Nat.eq_zero_or_pos e with rfl | he
    · refine Eventually.of_forall fun s => ?_
      simpa using F.absVal_coeff_mul_le F.isNormNonincreasingAt_radius f 0
    · have hcont : Continuous fun s : ℝ≥0 =>
          absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s ^ e :=
        continuous_const.mul (continuous_pow e)
      exact ((hcont.tendsto F.radius).eventually_lt_const
        (absVal_coeff_mul_radius_lt ht hf he)).mono fun s hs => hs.le
  filter_upwards [nhdsWithin_le_nhds (((eventually_all_finset _).2 hhead).and
    (eventually_lt_nhds hrs₁))] with s ⟨hs, hss₁⟩ e
  by_cases he : e < E
  · exact hs e (Finset.mem_range.2 he)
  calc absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s ^ e
      ≤ absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s₁ ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hss₁.le e) zero_le
    _ = absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s₀ ^ e *
          (s₁ / s₀) ^ e := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ s₁ hs₀0]
    _ ≤ M * (s₁ / s₀) ^ e := mul_le_mul_of_nonneg_right (hM e) zero_le
    _ ≤ absVal (f : HahnSeries ℝ κ) := (hE e (not_lt.1 he)).le

/-- Lemma (L) of the push window: if `α` is not tight at its radius `r` and the coefficients of
`α(f)` are bounded at some `s₀ > r`, then below any bound `b > r` there is `s > r` with
`|coeff_e α(f)| s^e ≤ |f|` for all `e`. -/
theorem exists_lt_absVal_coeff_mul_le_of_not_isTightAt (ht : ¬ IsTightAt L F.toAlgHom F.radius)
    (f : L) {s₀ M b : ℝ≥0} (hs₀ : F.radius < s₀)
    (hM : ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s₀ ^ e ≤ M)
    (hb : F.radius < b) :
    ∃ s, F.radius < s ∧ s < b ∧ ∀ e,
      absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s ^ e ≤
        absVal (f : HahnSeries ℝ κ) := by
  have hgt : ∀ᶠ s in 𝓝[>] F.radius, F.radius < s := self_mem_nhdsWithin
  have hlt : ∀ᶠ s in 𝓝[>] F.radius, s < b := nhdsWithin_le_nhds (eventually_lt_nhds hb)
  exact (hgt.and (hlt.and
    (eventually_absVal_coeff_mul_le_of_not_isTightAt ht f hs₀ hM))).exists

/-- Lemma (L) of the push window for finitely many elements: if `α` is not tight at its radius
`r` and the coefficients of `α(f)` are bounded at some radius above `r` for each `f` in a finite
set `S`, then below any bound `b > r` there is one `s > r` with `|coeff_e α(f)| s^e ≤ |f|` for all
`f ∈ S` and all `e`. -/
theorem exists_lt_forall_finset_absVal_coeff_mul_le_of_not_isTightAt
    (ht : ¬ IsTightAt L F.toAlgHom F.radius) (S : Finset L)
    (hS : ∀ f ∈ S, ∃ s₀ M : ℝ≥0, F.radius < s₀ ∧
      ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s₀ ^ e ≤ M)
    {b : ℝ≥0} (hb : F.radius < b) :
    ∃ s, F.radius < s ∧ s < b ∧ ∀ f ∈ S, ∀ e,
      absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s ^ e ≤
        absVal (f : HahnSeries ℝ κ) := by
  have hall : ∀ᶠ s in 𝓝[>] F.radius, ∀ f ∈ S, ∀ e,
      absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * s ^ e ≤
        absVal (f : HahnSeries ℝ κ) := by
    refine (eventually_all_finset S).2 fun f hf => ?_
    obtain ⟨s₀, M, hs₀, hM⟩ := hS f hf
    exact eventually_absVal_coeff_mul_le_of_not_isTightAt ht f hs₀ hM
  have hgt : ∀ᶠ s in 𝓝[>] F.radius, F.radius < s := self_mem_nhdsWithin
  have hlt : ∀ᶠ s in 𝓝[>] F.radius, s < b := nhdsWithin_le_nhds (eventually_lt_nhds hb)
  exact (hgt.and (hlt.and hall)).exists

end FormalFlow

end Singularity.Charts
