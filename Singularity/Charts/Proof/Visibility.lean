/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.CorankZeroValues
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Rescaled

/-!
# Visibility of a tight translation

Clause (3c) of a solution of Statement C (Definition 21.1.2 of Volume 10, the field `visible` of `Charts.Datum.Solution.IsSolution`) asks, for a translation `α` rescaled by a new variable `v` of radius `c` below the cap, for some `e ≥ 1` with `|v^e coeff_e α'(f)| = 1` for some `f ∈ R`, or `|v^e coeff_e α'(z_i) / z_i| = 1` for some monomial coordinate `z_i`. This file derives the clause from tightness of `α` at `c` (Definition 20.1.7(d)).

**Witnesses.** An element `f` witnesses tightness of `α` at `ρ` when `|coeff_e α(f)| ρ^e = |f|` for some `e ≥ 1` (`Charts.IsTightWitness`); `α` is tight at `ρ` when it is norm-nonincreasing at `ρ` and has a nonzero witness (`Charts.isTightAt_iff`). If `|v| = ρ`, a witness `f` gives `|v^e coeff_e α(f)| = |f|`. So a witness in `R` of absolute value `1`, or a witness `z_i`, gives clause (3c) (`Charts.visible_of_hasChartTightWitness`).

**From any witness to a witness of the two shapes.** Let `α` be a ring map with constant coefficient the identity, norm-nonincreasing at `ρ`. Call `x` slack when `|coeff_e α(x)| ρ^e < |x|` for every `e ≥ 1` (`Charts.IsSlackAt`); for `α` norm-nonincreasing at `ρ`, this says that `x` is not a witness. Slack elements are closed under products, inverses and perturbations by smaller elements: if `x` is slack and `|y - x| < |x|`, then `y` is slack. For a product, the coefficient `coeff_e α(xy) = ∑_{a + b = e} coeff_a α(x) coeff_b α(y)` has, for `e ≥ 1`, a factor of positive index in each term. For an inverse, `α(x) α(x⁻¹) = 1` gives `x coeff_e α(x⁻¹) = -∑_{a ≥ 1} coeff_a α(x) coeff_{e - a} α(x⁻¹)`. Hence:

* a monomial `u z^m` of a regular local chart that is a witness forces the unit `u`, which lies in `R` and has absolute value `1`, or some `z_i` to be a witness (`Charts.IsRegularLocalChart.hasChartTightWitness_of_isMonomial`);
* for a monomial chart with no non-monomial coordinates (`c = 0`), every nonzero `f ∈ L` has a leading monomial `u z^m` with `|f - u z^m| < |f|` (`Charts.IsMonomialChart.exists_absVal_sub_lt`), so every nonzero witness gives one of the two shapes, and tightness at `ρ` gives a witness of the two shapes (`Charts.IsTightAt.hasChartTightWitness`).

**The extension to `K(u)`.** Let `u` be a Gauss tuple over `K` and `β` a ring map of `K(u)` that agrees with `α` on `K` and fixes `u`, as in clause (3) of a solution. Tightness at `ρ` passes from `α` to `β` (`Charts.isTightAt_adjoinTuple`), and for positive radii `β` has constant coefficient the identity (`Charts.constantCoeff_of_extension`). So with a monomial chart of `K(u)` with `c = 0` and tightness of `α` at the radius `c_b` of `u_b`, clause (3c) holds (`Charts.visible_of_isTightAt`, and `Charts.Datum.Solution.visible_of_isTightAt` in the notation of Statement C). For a chart with non-monomial coordinates, a witness of `α` of one of the two shapes still gives the clause (`Charts.visible_of_isTightWitness`).

## Main definitions and results

* `Charts.IsTightWitness`, `Charts.isTightAt_iff`: witnesses of tightness.
* `Charts.HasChartTightWitness`, `Charts.visible_of_hasChartTightWitness`: a witness of one of the two shapes of clause (3c) gives the clause.
* `Charts.IsSlackAt`, `Charts.isSlackAt_iff_not_isTightWitness`, `Charts.IsSlackAt.mul`, `Charts.IsSlackAt.inv`, `Charts.IsSlackAt.zpow`, `Charts.IsSlackAt.of_absVal_sub_lt`: slack elements.
* `Charts.IsRegularLocalChart.hasChartTightWitness_of_isMonomial`: the reduction for a monomial witness.
* `Charts.IsMonomialChart.hasChartTightWitness`, `Charts.IsTightAt.hasChartTightWitness`: the reduction for a chart with `c = 0`.
* `Charts.isTightAt_adjoinTuple`, `Charts.constantCoeff_of_extension`: the extension to `K(u)`.
* `Charts.visible_of_isTightAt`, `Charts.visible_of_isTightWitness`, `Charts.Datum.Solution.visible_of_isTightAt`: clause (3c).

## The choices

The map `α` is any map `L → L⟦X⟧`, and a ring map with constant coefficient the identity where products and sums are used, so the results serve the coordinate translations of a datum and the formal flows of a configuration alike. The reduction to the two shapes is proved for a monomial witness in every regular local chart, and for every witness in a monomial chart with `c = 0`. For a chart with non-monomial coordinates `y_j`, an element of `R` need not have a leading monomial, and the reduction is not proved; there the witness of the right shape is a hypothesis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Finset

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-! ### Witnesses of tightness -/

section Witness

/-- The element `f` witnesses that `α` is tight at `ρ` (Definition 20.1.7(d)): `|coeff_e α(f)| ρ^e = |f|` for some `e ≥ 1`. -/
def IsTightWitness (L : IntermediateField k (HahnSeries ℝ κ)) (α : L → PowerSeries L) (ρ : ℝ≥0)
    (f : HahnSeries ℝ κ) : Prop :=
  ∃ e, 1 ≤ e ∧ absVal (seriesCoeff L α e f) * ρ ^ e = absVal f

/-- `α` is tight at `ρ` when it is norm-nonincreasing at `ρ` and some nonzero `f ∈ L` is a witness. -/
theorem isTightAt_iff {α : L → PowerSeries L} {ρ : ℝ≥0} :
    IsTightAt L α ρ ↔ IsNormNonincreasingAt L α ρ ∧ ∃ f ∈ L, f ≠ 0 ∧ IsTightWitness L α ρ f := by
  constructor
  · rintro ⟨h, f, hf, e, he, heq⟩
    exact ⟨h, f, f.2, fun h0 => hf (by exact_mod_cast h0), e, he, heq⟩
  · rintro ⟨h, f, hfL, hf0, e, he, heq⟩
    exact ⟨h, ⟨f, hfL⟩, fun h0 => hf0 (by simpa using congrArg Subtype.val h0), e, he, heq⟩

variable (L) in
/-- `α` has a witness of tightness at `ρ` of one of the two shapes of clause (3c) for the chart `C`: an element of `R` of absolute value `1`, or a monomial coordinate `z_i`. -/
def HasChartTightWitness (α : L → PowerSeries L) (ρ : ℝ≥0) (C : Chart k κ) : Prop :=
  (∃ f ∈ C.ring, absVal f = 1 ∧ IsTightWitness L α ρ f) ∨ ∃ i, IsTightWitness L α ρ (C.z i)

/-- **Clause (3c) from a witness.** If `|v| = ρ` and `α` has a witness of tightness at `ρ` in `R` of absolute value `1`, or a witness `z_i ≠ 0`, then some `e ≥ 1` has `|v^e coeff_e α(f)| = 1` for some `f ∈ R`, or `|v^e coeff_e α(z_i) / z_i| = 1` for some `i`. -/
theorem visible_of_hasChartTightWitness {α : L → PowerSeries L} {ρ : ℝ≥0} {C : Chart k κ}
    {v : HahnSeries ℝ κ} (hv : absVal v = ρ) (hz : ∀ i, C.z i ≠ 0)
    (h : HasChartTightWitness L α ρ C) :
    ∃ e, 1 ≤ e ∧ ((∃ f ∈ C.ring, absVal (v ^ e * seriesCoeff L α e f) = 1) ∨
      ∃ i, absVal (v ^ e * seriesCoeff L α e (C.z i) / C.z i) = 1) := by
  rcases h with ⟨f, hf, hf1, e, he, heq⟩ | ⟨i, e, he, heq⟩
  · refine ⟨e, he, Or.inl ⟨f, hf, ?_⟩⟩
    rw [map_mul, map_pow, hv, mul_comm (ρ ^ e), heq, hf1]
  · refine ⟨e, he, Or.inr ⟨i, ?_⟩⟩
    rw [map_div₀, map_mul, map_pow, hv, mul_comm (ρ ^ e), heq,
      div_self ((map_ne_zero absVal).2 (hz i))]

end Witness

/-! ### Slack elements -/

section Slack

/-- The coefficient of `X^e` in `α(x)` for `x ∈ L`, read in `Ω`. -/
private theorem seriesCoeff_coe' (α : L → PowerSeries L) (e : ℕ) (x : L) :
    seriesCoeff L α e (x : HahnSeries ℝ κ) = ((PowerSeries.coeff e (α x) : L) : HahnSeries ℝ κ) := by
  rw [seriesCoeff, ofAmbient_coe]

/-- The element `x` of `L` is slack for `α` at `ρ`: `|coeff_e α(x)| ρ^e < |x|` for every `e ≥ 1`. When `α` is norm-nonincreasing at `ρ`, this says that `x` is not a witness of tightness (`Charts.isSlackAt_iff_not_isTightWitness`). -/
def IsSlackAt (α : L → PowerSeries L) (ρ : ℝ≥0) (x : L) : Prop :=
  ∀ e, 1 ≤ e → absVal ((PowerSeries.coeff e (α x) : L) : HahnSeries ℝ κ) * ρ ^ e <
    absVal (x : HahnSeries ℝ κ)

variable {ρ : ℝ≥0}

/-- A slack element is nonzero. -/
theorem IsSlackAt.ne_zero {α : L → PowerSeries L} {x : L} (h : IsSlackAt α ρ x) : x ≠ 0 := by
  rintro rfl
  have := h 1 le_rfl
  simp at this

/-- For `α` norm-nonincreasing at `ρ`, an element of `L` is slack exactly when it is not a witness of tightness. -/
theorem isSlackAt_iff_not_isTightWitness {α : L → PowerSeries L} (hn : IsNormNonincreasingAt L α ρ)
    (x : L) : IsSlackAt α ρ x ↔ ¬ IsTightWitness L α ρ (x : HahnSeries ℝ κ) := by
  simp only [IsTightWitness, seriesCoeff_coe', not_exists, not_and]
  refine ⟨fun h e he heq => (h e he).ne heq, fun h e he => lt_of_le_of_ne ?_ (h e he)⟩
  rw [← seriesCoeff_coe']
  exact hn x e

/-- `|a| ρ^e < g` and `|b| ρ^e < g` give `|a + b| ρ^e < g`. -/
private theorem absVal_add_mul_pow_lt {a b : HahnSeries ℝ κ} {g : ℝ≥0} {e : ℕ}
    (ha : absVal a * ρ ^ e < g) (hb : absVal b * ρ ^ e < g) : absVal (a + b) * ρ ^ e < g := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add absVal a b) zero_le) ?_
  rcases le_total (absVal a) (absVal b) with hab | hab
  · rwa [max_eq_right hab]
  · rwa [max_eq_left hab]

/-- A sum of terms with `|t_i| ρ^e < g` has `|∑ t_i| ρ^e < g`. -/
private theorem absVal_sum_mul_pow_lt {ι : Type*} (s : Finset ι) (t : ι → HahnSeries ℝ κ)
    {g : ℝ≥0} (hg : 0 < g) (e : ℕ) (h : ∀ i ∈ s, absVal (t i) * ρ ^ e < g) :
    absVal (∑ i ∈ s, t i) * ρ ^ e < g :=
  Finset.sum_induction t (fun x => absVal x * ρ ^ e < g)
    (fun _ _ ha hb => absVal_add_mul_pow_lt ha hb) (by simpa using hg) h

/-- `A ρ^a < X` and `B ρ^b ≤ Y` with `Y > 0` give `A B ρ^(a + b) < X Y`. -/
private theorem mul_mul_pow_lt {A B X Y : ℝ≥0} {a b : ℕ} (hA : A * ρ ^ a < X) (hB : B * ρ ^ b ≤ Y)
    (hY : 0 < Y) : A * B * ρ ^ (a + b) < X * Y := by
  rw [pow_add, mul_mul_mul_comm]
  calc A * ρ ^ a * (B * ρ ^ b) ≤ A * ρ ^ a * Y := mul_le_mul_of_nonneg_left hB zero_le
    _ < X * Y := mul_lt_mul_of_pos_right hA hY

variable {α : L →+* PowerSeries L}

/-- `1` is slack. -/
theorem isSlackAt_one : IsSlackAt α ρ 1 := by
  intro e he
  simp [PowerSeries.coeff_one, show e ≠ 0 by omega]

/-- **Products of slack elements are slack.** In `coeff_e α(xy) = ∑_{a + b = e} coeff_a α(x) coeff_b α(y)` with `e ≥ 1`, each term has a factor of positive index. -/
theorem IsSlackAt.mul (hn : IsNormNonincreasingAt L α ρ) {x y : L} (hx : IsSlackAt α ρ x)
    (hy : IsSlackAt α ρ y) : IsSlackAt α ρ (x * y) := by
  intro e he
  have hx0 : 0 < absVal (x : HahnSeries ℝ κ) :=
    pos_iff_ne_zero.2 ((map_ne_zero absVal).2 (by exact_mod_cast hx.ne_zero))
  have hy0 : 0 < absVal (y : HahnSeries ℝ κ) :=
    pos_iff_ne_zero.2 ((map_ne_zero absVal).2 (by exact_mod_cast hy.ne_zero))
  have hle : ∀ (z : L) n, absVal ((PowerSeries.coeff n (α z) : L) : HahnSeries ℝ κ) * ρ ^ n ≤
      absVal (z : HahnSeries ℝ κ) := fun z n => by
    rw [← seriesCoeff_coe']
    exact hn z n
  rw [map_mul, PowerSeries.coeff_mul]
  push_cast
  rw [map_mul]
  refine absVal_sum_mul_pow_lt _ _ (mul_pos hx0 hy0) e fun p hp => ?_
  have hpe := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [map_mul, ← hpe]
  rcases Nat.eq_zero_or_pos p.1 with h1 | h1
  · rw [mul_comm (absVal _), mul_comm (absVal (x : HahnSeries ℝ κ)), add_comm]
    exact mul_mul_pow_lt (hy p.2 (by omega)) (hle x p.1) hx0
  · exact mul_mul_pow_lt (hx p.1 h1) (hle y p.2) hy0

/-- **Inverses of slack elements are slack.** From `α(x) α(x⁻¹) = 1`, for `e ≥ 1`, `x coeff_e α(x⁻¹) = -∑_{a ≥ 1} coeff_a α(x) coeff_{e - a} α(x⁻¹)`. -/
theorem IsSlackAt.inv (hα0 : ∀ x, PowerSeries.constantCoeff (α x) = x)
    (hn : IsNormNonincreasingAt L α ρ) {x : L} (hx : IsSlackAt α ρ x) : IsSlackAt α ρ x⁻¹ := by
  intro e he
  have hx0' := hx.ne_zero
  have hx0 : 0 < absVal (x : HahnSeries ℝ κ) :=
    pos_iff_ne_zero.2 ((map_ne_zero absVal).2 (by exact_mod_cast hx0'))
  have hy0 : 0 < absVal ((x⁻¹ : L) : HahnSeries ℝ κ) :=
    pos_iff_ne_zero.2 ((map_ne_zero absVal).2 (by exact_mod_cast inv_ne_zero hx0'))
  have hle : ∀ (z : L) n, absVal ((PowerSeries.coeff n (α z) : L) : HahnSeries ℝ κ) * ρ ^ n ≤
      absVal (z : HahnSeries ℝ κ) := fun z n => by
    rw [← seriesCoeff_coe']
    exact hn z n
  have h1 : α x * α x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0', map_one]
  have h2 := congrArg (PowerSeries.coeff e) h1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h2
  simp only [show e ≠ 0 by omega, ↓reduceIte] at h2
  rw [← Finset.add_sum_erase _ _ (show ((0 : ℕ), e) ∈ antidiagonal e by simp)] at h2
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0] at h2
  set cy : HahnSeries ℝ κ := ((PowerSeries.coeff e (α x⁻¹) : L) : HahnSeries ℝ κ) with hcy
  have h3 : (x : HahnSeries ℝ κ) * cy =
      -∑ p ∈ (antidiagonal e).erase (0, e),
        ((PowerSeries.coeff p.1 (α x) : L) : HahnSeries ℝ κ) *
          ((PowerSeries.coeff p.2 (α x⁻¹) : L) : HahnSeries ℝ κ) := by
    have := congrArg (fun z : L => (z : HahnSeries ℝ κ)) h2
    push_cast at this
    rw [eq_neg_iff_add_eq_zero]
    exact this
  have h4 : absVal ((x : HahnSeries ℝ κ) * cy) * ρ ^ e <
      absVal (x : HahnSeries ℝ κ) * absVal ((x⁻¹ : L) : HahnSeries ℝ κ) := by
    rw [h3, Valuation.map_neg]
    refine absVal_sum_mul_pow_lt _ _ (mul_pos hx0 hy0) e fun p hp => ?_
    obtain ⟨hp0, hp⟩ := Finset.mem_erase.1 hp
    have hpe := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have hp1 : 1 ≤ p.1 := by
      by_contra h
      exact hp0 (Prod.ext_iff.2 ⟨by show p.1 = 0; omega, by show p.2 = e; omega⟩)
    rw [map_mul, ← hpe]
    exact mul_mul_pow_lt (hx p.1 hp1) (hle _ p.2) hy0
  rw [map_mul, mul_assoc] at h4
  exact lt_of_mul_lt_mul_left h4 zero_le

/-- Powers of slack elements are slack. -/
theorem IsSlackAt.pow (hn : IsNormNonincreasingAt L α ρ) {x : L} (hx : IsSlackAt α ρ x) (n : ℕ) :
    IsSlackAt α ρ (x ^ n) := by
  induction n with
  | zero => simpa using isSlackAt_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hn hx

/-- Integer powers of slack elements are slack. -/
theorem IsSlackAt.zpow (hα0 : ∀ x, PowerSeries.constantCoeff (α x) = x)
    (hn : IsNormNonincreasingAt L α ρ) {x : L} (hx : IsSlackAt α ρ x) (n : ℤ) :
    IsSlackAt α ρ (x ^ n) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hx.pow hn n
  | negSucc n =>
    rw [zpow_negSucc]
    exact (hx.pow hn (n + 1)).inv hα0 hn

/-- **Slackness is stable under smaller perturbations.** If `x` is slack and `|y - x| < |x|`, then `y` is slack: `coeff_e α(y) = coeff_e α(x) + coeff_e α(y - x)`, the second term has `|coeff_e α(y - x)| ρ^e ≤ |y - x| < |x|`, and `|y| = |x|`. -/
theorem IsSlackAt.of_absVal_sub_lt (hn : IsNormNonincreasingAt L α ρ) {x y : L}
    (hx : IsSlackAt α ρ x)
    (h : absVal ((y : HahnSeries ℝ κ) - (x : HahnSeries ℝ κ)) < absVal (x : HahnSeries ℝ κ)) :
    IsSlackAt α ρ y := by
  intro e he
  rw [Valuation.map_eq_of_sub_lt _ h]
  have hy : y = x + (y - x) := by ring
  rw [hy, map_add, map_add]
  push_cast
  refine absVal_add_mul_pow_lt (hx e he) ?_
  have := hn (y - x) e
  rw [seriesCoeff_coe'] at this
  push_cast at this
  exact lt_of_le_of_lt this h

/-- **The reduction for a monomial witness.** Let `C` be a regular local chart of `L` and `α` a ring map with constant coefficient the identity, norm-nonincreasing at `ρ`. If a monomial `u z^m` of `C` witnesses tightness at `ρ`, then so does the unit `u`, an element of `R` of absolute value `1`, or some `z_i`. -/
theorem IsRegularLocalChart.hasChartTightWitness_of_isMonomial {C : Chart k κ}
    (hC : IsRegularLocalChart L C) (hα0 : ∀ x, PowerSeries.constantCoeff (α x) = x)
    (hn : IsNormNonincreasingAt L α ρ) {f : HahnSeries ℝ κ} (hf : IsMonomial C f)
    (hw : IsTightWitness L α ρ f) : HasChartTightWitness L α ρ C := by
  by_contra hno
  simp only [HasChartTightWitness, not_or, not_exists, not_and] at hno
  obtain ⟨hR, hz⟩ := hno
  obtain ⟨u, hu, m, rfl⟩ := hf
  have hRL : ∀ g ∈ C.ring, g ∈ L := by
    rintro _ ⟨a, ha, s, hs, -, rfl⟩
    exact div_mem (hC.model.2.1 ha) (hC.model.2.1 hs)
  have hu1 := ((isUnitIn_localRing_iff hC.model.2.2.2).1 hu).2
  let U : L := ⟨u, hRL u hu.1⟩
  let Z : Fin C.r → L := fun i => ⟨C.z i, hRL _ (hC.z_mem i)⟩
  have hU : IsSlackAt α ρ U := (isSlackAt_iff_not_isTightWitness hn U).2 (hR u hu.1 hu1)
  have hZ : ∀ i, IsSlackAt α ρ (Z i) := fun i => (isSlackAt_iff_not_isTightWitness hn _).2 (hz i)
  have hP : IsSlackAt α ρ (∏ i, Z i ^ m i) :=
    Finset.prod_induction _ (IsSlackAt α ρ) (fun a b ha hb => ha.mul hn hb) isSlackAt_one
      fun i _ => (hZ i).zpow hα0 hn (m i)
  have hcoe : ((U * ∏ i, Z i ^ m i : L) : HahnSeries ℝ κ) = u * ∏ i, C.z i ^ m i := by
    push_cast
    rfl
  have := (isSlackAt_iff_not_isTightWitness hn _).1 (hU.mul hn hP)
  rw [hcoe] at this
  exact this hw

/-- **The reduction for a chart with `c = 0`.** Let `C` be a monomial chart of `L` with no non-monomial coordinates and `α` a ring map with constant coefficient the identity, norm-nonincreasing at `ρ`. If a nonzero `f ∈ L` witnesses tightness at `ρ`, then some element of `R` of absolute value `1` or some `z_i` does. The leading monomial `u z^m` of `f` (`Charts.IsMonomialChart.exists_absVal_sub_lt`) is a witness, since slackness is stable under smaller perturbations. -/
theorem IsMonomialChart.hasChartTightWitness {C : Chart k κ} (hC : IsMonomialChart L C)
    (hc : C.c = 0) (hα0 : ∀ x, PowerSeries.constantCoeff (α x) = x)
    (hn : IsNormNonincreasingAt L α ρ) {f : HahnSeries ℝ κ} (hf : f ∈ L) (hf0 : f ≠ 0)
    (hw : IsTightWitness L α ρ f) : HasChartTightWitness L α ρ C := by
  obtain ⟨u, hu, m, hm⟩ := hC.exists_absVal_sub_lt hc hf hf0
  refine hC.toIsRegularLocalChart.hasChartTightWitness_of_isMonomial hα0 hn ⟨u, hu, m, rfl⟩ ?_
  have hRL : ∀ g ∈ C.ring, g ∈ L := by
    rintro _ ⟨a, ha, s, hs, -, rfl⟩
    exact div_mem (hC.model.2.1 ha) (hC.model.2.1 hs)
  have hgL : u * ∏ i, C.z i ^ m i ∈ L :=
    mul_mem (hRL u hu.1) (prod_mem fun i _ => zpow_mem (hRL _ (hC.z_mem i)) _)
  by_contra hg
  have hG := (isSlackAt_iff_not_isTightWitness hn ⟨_, hgL⟩).2 hg
  have hfg : absVal (f - u * ∏ i, C.z i ^ m i) < absVal (u * ∏ i, C.z i ^ m i) := by
    rwa [Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap] :
      absVal (u * ∏ i, C.z i ^ m i - f) < absVal f)]
  exact (isSlackAt_iff_not_isTightWitness hn ⟨f, hf⟩).1 (hG.of_absVal_sub_lt hn hfg) hw

/-- **Tightness gives a witness of the two shapes**, for a monomial chart with `c = 0` and a ring map with constant coefficient the identity. -/
theorem IsTightAt.hasChartTightWitness (ht : IsTightAt L α ρ) {C : Chart k κ}
    (hC : IsMonomialChart L C) (hc : C.c = 0) (hα0 : ∀ x, PowerSeries.constantCoeff (α x) = x) :
    HasChartTightWitness L α ρ C := by
  obtain ⟨hn, f, hf, hf0, hw⟩ := isTightAt_iff.1 ht
  exact hC.hasChartTightWitness hc hα0 hn hf hf0 hw

end Slack

/-! ### The extension to `K(u)` and clause (3c) -/

section Extension

variable {K : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {u : ι → HahnSeries ℝ κ}
  {c : ι → ℝ≥0} {α : K → PowerSeries K}
  {β : adjoinTuple K u →+* PowerSeries (adjoinTuple K u)}

/-- **Tightness passes to the extension.** Let `u` be a Gauss tuple over `K`, `α : K → K⟦X⟧` with constant coefficient the identity, and `β` a ring map of `K(u)` that agrees with `α` on `K` and fixes `u`. If `α` is tight at `ρ`, so is `β`. -/
theorem isTightAt_adjoinTuple (hu : IsGaussTuple K u c)
    (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hext : ∀ f ∈ K, ∀ e, seriesCoeff (adjoinTuple K u) β e f = seriesCoeff K α e f)
    (hfix : ∀ i, β (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i))) {ρ : ℝ≥0}
    (ht : IsTightAt K α ρ) : IsTightAt (adjoinTuple K u) β ρ := by
  obtain ⟨hn, f, hf, hf0, e, he, heq⟩ := isTightAt_iff.1 ht
  refine isTightAt_iff.2 ⟨IsNormNonincreasingAt.adjoinTuple hu hα0 hext hfix hn, f,
    le_adjoinTuple K u hf, hf0, e, he, ?_⟩
  rw [hext f hf e]
  exact heq

/-- A witness in `K` of tightness of `α` is a witness for the extension `β`. -/
theorem IsTightWitness.adjoinTuple
    (hext : ∀ f ∈ K, ∀ e, seriesCoeff (adjoinTuple K u) β e f = seriesCoeff K α e f)
    {ρ : ℝ≥0} {f : HahnSeries ℝ κ} (hf : f ∈ K) (hw : IsTightWitness K α ρ f) :
    IsTightWitness (adjoinTuple K u) β ρ f := by
  obtain ⟨e, he, heq⟩ := hw
  exact ⟨e, he, by rw [hext f hf e]; exact heq⟩

/-- **The extension has constant coefficient the identity.** For a tuple `u` algebraically independent over `K` and `α` with constant coefficient the identity, a ring map `β` of `K(u)` that agrees with `α` on `K` and fixes `u` has constant coefficient the identity: both `x ↦ coeff_0 β(x)` and the identity are ring maps of `K(u)` that agree on `K` and on `u`. -/
theorem constantCoeff_of_extension (hind : AlgebraicIndependent K u)
    (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hext : ∀ f ∈ K, ∀ e, seriesCoeff (adjoinTuple K u) β e f = seriesCoeff K α e f)
    (hfix : ∀ i, β (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i)))
    (x : adjoinTuple K u) : PowerSeries.constantCoeff (β x) = x := by
  suffices h : PowerSeries.constantCoeff.comp β = RingHom.id _ from congrArg (fun γ => γ x) h
  refine ringHom_ext_adjoinTuple hind (fun f => ?_) (fun i => ?_) <;>
    simp only [RingHom.comp_apply, RingHom.id_apply]
  · have h0 := hext f f.2 0
    rw [seriesCoeff, seriesCoeff, ofAmbient_coe, ofAmbient_of_mem (le_adjoinTuple K u f.2),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hα0] at h0
    exact Subtype.ext h0
  · have h0 : β (genAdjoinTuple K u i) = PowerSeries.C (genAdjoinTuple K u i) := by
      simpa only [ofAmbient_of_mem (mem_adjoinTuple K u i)] using hfix i
    rw [h0, PowerSeries.constantCoeff_C]

/-- **Clause (3c) from tightness.** Let `u` be a Gauss tuple over `K` of positive radii `c`, `α : K → K⟦X⟧` with constant coefficient the identity, and `β` a ring map of `K(u)` that agrees with `α` on `K` and fixes `u`. If `C` is a monomial chart of `K(u)` with `c = 0` and `α` is tight at the radius `c_b` of `u_b`, then some `e ≥ 1` has `|u_b^e coeff_e β(f)| = 1` for some `f ∈ R`, or `|u_b^e coeff_e β(z_i) / z_i| = 1` for some `i`. -/
theorem visible_of_isTightAt (hu : IsGaussTuple K u c) (hc : ∀ i, 0 < c i)
    (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hext : ∀ f ∈ K, ∀ e, seriesCoeff (adjoinTuple K u) β e f = seriesCoeff K α e f)
    (hfix : ∀ i, β (ofAmbient _ (u i)) = PowerSeries.C (ofAmbient _ (u i))) {C : Chart k κ}
    (hC : IsMonomialChart (adjoinTuple K u) C) (hC0 : C.c = 0) (b : ι)
    (ht : IsTightAt K α (c b)) :
    ∃ e, 1 ≤ e ∧
      ((∃ f ∈ C.ring, absVal (u b ^ e * seriesCoeff (adjoinTuple K u) β e f) = 1) ∨
        ∃ i, absVal (u b ^ e * seriesCoeff (adjoinTuple K u) β e (C.z i) / C.z i) = 1) :=
  visible_of_hasChartTightWitness (hu.absVal_eq b) hC.z_ne_zero
    ((isTightAt_adjoinTuple hu hα0 hext hfix ht).hasChartTightWitness hC hC0
      (constantCoeff_of_extension (hu.algebraicIndependent hc) hα0 hext hfix))

/-- **Clause (3c) from a witness of `α`.** Let `u` be a Gauss tuple over `K` with radii `c` and `β` a ring map of `K(u)` that agrees with `α` on `K`. If some `f ∈ K ∩ R` of absolute value `1`, or some `z_i ∈ K`, witnesses tightness of `α` at `c_b`, then clause (3c) holds for `β` rescaled by `u_b`. This form needs no condition on the chart beyond `z_i ≠ 0`. -/
theorem visible_of_isTightWitness (hu : IsGaussTuple K u c)
    (hext : ∀ f ∈ K, ∀ e, seriesCoeff (adjoinTuple K u) β e f = seriesCoeff K α e f)
    {C : Chart k κ} (hz : ∀ i, C.z i ≠ 0) (b : ι)
    (hw : (∃ f ∈ K, f ∈ C.ring ∧ absVal f = 1 ∧ IsTightWitness K α (c b) f) ∨
      ∃ i, C.z i ∈ K ∧ IsTightWitness K α (c b) (C.z i)) :
    ∃ e, 1 ≤ e ∧
      ((∃ f ∈ C.ring, absVal (u b ^ e * seriesCoeff (adjoinTuple K u) β e f) = 1) ∨
        ∃ i, absVal (u b ^ e * seriesCoeff (adjoinTuple K u) β e (C.z i) / C.z i) = 1) := by
  refine visible_of_hasChartTightWitness (hu.absVal_eq b) hz ?_
  rcases hw with ⟨f, hfK, hfR, hf1, hw⟩ | ⟨i, hiK, hw⟩
  · exact Or.inl ⟨f, hfR, hf1, hw.adjoinTuple hext hfK⟩
  · exact Or.inr ⟨i, hw.adjoinTuple hext hiK⟩

/-- **Clause (3c) for a candidate solution of Statement C.** Let `S` be a candidate solution of a datum whose new variables form a Gauss tuple of positive radii over `K(a)`, whose chart is a monomial chart of `K(u)` with `c = 0`, and whose map `α'_l` agrees with `α_l` on `K` and fixes `u`. If `α_l` has constant coefficient the identity and is tight at the radius `c_b` of `b = ℓ(l)`, the field `visible` of `Charts.Datum.Solution.IsSolution` holds at `l`. -/
theorem Datum.Solution.visible_of_isTightAt {D : Datum k κ} (S : D.Solution)
    (hpos : ∀ b, 0 < S.c b) (hgauss : IsGaussTuple (adjoinTuple D.field D.a) S.u S.c)
    (hC : IsMonomialChart S.field S.C) (hC0 : S.C.c = 0) (l : Fin D.m)
    (hα0 : ∀ f, PowerSeries.constantCoeff (D.α l f) = f)
    (hext : ∀ f ∈ D.field, ∀ e,
      seriesCoeff S.field (S.α' l) e f = seriesCoeff D.field (D.α l) e f)
    (hfix : ∀ b, S.α' l (ofAmbient S.field (S.u b)) = PowerSeries.C (ofAmbient S.field (S.u b)))
    (ht : IsTightAt D.field (D.α l) (S.c (S.ℓ l))) :
    ∃ e, 1 ≤ e ∧
      ((∃ f ∈ S.C.ring, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e f) = 1) ∨
        ∃ i, absVal (S.u (S.ℓ l) ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) / S.C.z i) = 1) :=
  Charts.visible_of_isTightAt (hgauss.mono (le_adjoinTuple D.field D.a)) hpos hα0 hext hfix hC hC0 (S.ℓ l)
    ht

end Extension

end Singularity.Charts
