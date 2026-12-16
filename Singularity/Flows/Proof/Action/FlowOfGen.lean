/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Closeness

/-!
# The value of a flow from the generators

This file is a step of part C3c of item F41 of the plan for Statement F (issue #1434). Let `A` be a
ring with an affinoid presentation `a` over a field `K'`, let `D` lift an action of the additive
group on the reduction of `A`, let `|t| ≤ 1`, and let `x : A → P` be a ring map bounded and close
to the inclusion on `K'`. If `x(a_ν)` is congruent to the partial sums `∑_{m < M} D_m(a_ν) t^m`
for large `M` at every generator, then `D` has the value `t` at `x`
(`Singularity.Arc.hasResidueFlowAt_of_gen`).

## Main definitions

* `Singularity.Arc.flowSeries`: the series `∑_m D_m(y) X^m`.
* `Singularity.Arc.HasResidueFlowAtElem`: the flow `D` has the value `t` at `x` on one element.

## Main results

* `Singularity.Arc.hasResidueFlowAt_of_gen`: the flow has the value `t` at `x` when it does on
  the generators.

## Proof

The elements `y` of the closed unit ball on which the flow has the value `t` at `x` form a
subsemiring. Sums: `D_m` is additive modulo the open unit ball. Products: by the Leibniz rule the
series of `y y'` is congruent termwise to the product of the series of `y` and of `y'`, and the
product of the partial sums differs from the partial sum of the product by terms
`D_i(y) D_j(y') t^(i + j)` with `i + j ≥ M`, where `D_i(y)` or `D_j(y')` is small. Elements of
`K'`: `D_0` is the identity, `D_m` is small on `K'` for `m > 0`, and `x` is close to the inclusion
on `K'`. Elements of the open unit ball: both `x` and all `D_m` keep them small. Every `y` of the
closed unit ball is congruent to a finite sum `∑ c_u a^u` with `c_u ∈ K'` and `|c_u| ≤ 1`, which
lies in the subsemiring.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal

noncomputable section

namespace Singularity

namespace Arc

open Polydisc Hull

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {K' : Subfield P} {A : Subring P}
  {D : ℕ → A → A} {t : P} {x : A →+* P}

/-- The series `∑_m D_m(y) X^m` of the flow `D` at `y`. -/
def flowSeries (D : ℕ → A → A) (y : A) : PowerSeries P :=
  PowerSeries.mk fun m => (D m y : P)

theorem coeff_flowSeries (y : A) (m : ℕ) : coeff m (flowSeries D y) = D m y :=
  coeff_mk _ _

theorem partialSum_flowSeries (y : A) (M : ℕ) :
    partialSum (flowSeries D y) t M = ∑ m ∈ Finset.range M, (D m y : P) * t ^ m := by
  simp only [partialSum, coeff_flowSeries]

variable (w) in
/-- The flow `D` has the value `t` at `x` on the element `y`: `x(y)` is congruent to the partial
sums `∑_{m < M} D_m(y) t^m` for large `M`, modulo elements of absolute value less than `1`. -/
def HasResidueFlowAtElem (D : ℕ → A → A) (t : P) (x : A →+* P) (y : A) : Prop :=
  ∃ M₀, ∀ M, M₀ ≤ M → w (x y - partialSum (flowSeries D y) t M) < 1

/-- The flow `D` has the value `t` at `x` when it has this value on every element of the closed
unit ball. -/
theorem hasResidueFlowAt_iff_forall :
    HasResidueFlowAt w D t x ↔ ∀ y : A, w y ≤ 1 → HasResidueFlowAtElem w D t x y := by
  simp only [HasResidueFlowAt, HasResidueFlowAtElem, partialSum_flowSeries]

/-- A term `a t^m` with `|a| < 1` and `|t| ≤ 1` has absolute value less than `1`. -/
theorem valuation_mul_pow_lt_one {a : P} (ha : w a < 1) (ht : w t ≤ 1) (m : ℕ) :
    w (a * t ^ m) < 1 := by
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ht)).trans_lt ha

/-- The flow has every value on the elements of the open unit ball. -/
theorem hasResidueFlowAtElem_of_lt_one (hD : IsLiftOfGaAction w K' A D) (ht : w t ≤ 1)
    (hx : ∀ y : A, w (x y) ≤ w y) {z : A} (hz : w z < 1) : HasResidueFlowAtElem w D t x z := by
  refine ⟨0, fun M _ => ?_⟩
  rw [partialSum_flowSeries]
  exact (w.map_sub _ _).trans_lt (max_lt ((hx z).trans_lt hz) (w.map_sum_lt one_ne_zero
    fun m _ => valuation_mul_pow_lt_one ((hD.le m z hz.le).2 hz) ht m))

/-- The flow has the value `t` at `x` on the elements of `K'` in the closed unit ball. -/
theorem hasResidueFlowAtElem_of_mem (hD : IsLiftOfGaAction w K' A D) (ht : w t ≤ 1)
    (hx : IsBoundedCloseToInclusion w K' A x) {c : A} (hc : (c : P) ∈ K') (hc1 : w c ≤ 1) :
    HasResidueFlowAtElem w D t x c := by
  obtain ⟨c₀, hc₀, hxc⟩ := hx.2
  refine ⟨1, fun M hM => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have e : x c - partialSum (flowSeries D c) t (M + 1) =
      (x c - c) - ∑ m ∈ Finset.range M, (D (m + 1) c : P) * t ^ (m + 1) := by
    rw [partialSum_flowSeries, Finset.sum_range_succ', hD.zero, pow_zero, mul_one]
    ring
  rw [e]
  refine (w.map_sub _ _).trans_lt (max_lt ((hxc c hc).trans_lt ?_) (w.map_sum_lt one_ne_zero
    fun m _ => valuation_mul_pow_lt_one (hD.base (m + 1) c m.succ_pos hc hc1) ht _))
  exact (mul_le_of_le_one_right (by positivity) hc1).trans_lt hc₀

/-- The flow has the value `t` at `x` on a sum of elements of the closed unit ball on which it
has the value `t` at `x`. -/
theorem HasResidueFlowAtElem.add (hD : IsLiftOfGaAction w K' A D) (ht : w t ≤ 1) {y y' : A}
    (hy : w y ≤ 1) (hy' : w y' ≤ 1) (h : HasResidueFlowAtElem w D t x y)
    (h' : HasResidueFlowAtElem w D t x y') : HasResidueFlowAtElem w D t x (y + y') := by
  obtain ⟨M₁, h₁⟩ := h
  obtain ⟨M₂, h₂⟩ := h'
  refine ⟨max M₁ M₂, fun M hM => ?_⟩
  have e : x (y + y') - partialSum (flowSeries D (y + y')) t M =
      (x y - partialSum (flowSeries D y) t M) + (x y' - partialSum (flowSeries D y') t M) -
        ∑ m ∈ Finset.range M, ((D m (y + y') - D m y - D m y' : A) : P) * t ^ m := by
    simp only [partialSum_flowSeries, map_add]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [e]
  exact (w.map_sub _ _).trans_lt (max_lt (w.map_add_lt (h₁ M (le_of_max_le_left hM))
    (h₂ M (le_of_max_le_right hM))) (w.map_sum_lt one_ne_zero
      fun m _ => valuation_mul_pow_lt_one (hD.add m y y' hy hy') ht m))

/-- The flow has the value `t` at `x` on a product of elements of the closed unit ball on which
it has the value `t` at `x`. -/
theorem HasResidueFlowAtElem.mul (hD : IsLiftOfGaAction w K' A D) (ht : w t ≤ 1)
    (hx : ∀ y : A, w (x y) ≤ w y) {y y' : A} (hy : w y ≤ 1) (hy' : w y' ≤ 1)
    (h : HasResidueFlowAtElem w D t x y) (h' : HasResidueFlowAtElem w D t x y') :
    HasResidueFlowAtElem w D t x (y * y') := by
  classical
  obtain ⟨M₁, h₁⟩ := h
  obtain ⟨M₂, h₂⟩ := h'
  obtain ⟨N₁, hN₁⟩ := hD.fin y hy
  obtain ⟨N₂, hN₂⟩ := hD.fin y' hy'
  refine ⟨M₁ + M₂ + N₁ + N₂ + 1, fun M hM => ?_⟩
  set f := flowSeries D y
  set g := flowSeries D y'
  have hcf : ∀ m, coeff m f = D m y := fun m => coeff_flowSeries y m
  have hcg : ∀ m, coeff m g = D m y' := fun m => coeff_flowSeries y' m
  have hf : ∀ m, w (coeff m f) ≤ 1 := fun m => by
    rw [hcf]
    exact (hD.le m y hy).1
  have hg : ∀ m, w (coeff m g) ≤ 1 := fun m => by
    rw [hcg]
    exact (hD.le m y' hy').1
  have hle : ∀ (a : P) (n : ℕ), w (a * t ^ n) ≤ w a := fun a n => by
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ht)
  -- The series of `y y'` is congruent termwise to `f g`, by the Leibniz rule.
  have hfg : ∀ m, w (coeff m (flowSeries D (y * y')) - coeff m (f * g)) < 1 := fun m => by
    have h0 := hD.mul m y y' hy hy'
    push_cast at h0
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa only [hcf, hcg, coeff_flowSeries, Nat.succ_eq_add_one] using h0
  have hPS : partialSum (flowSeries D (y * y')) t M - partialSum (f * g) t M =
      ∑ m ∈ Finset.range M, (coeff m (flowSeries D (y * y')) - coeff m (f * g)) * t ^ m := by
    simp only [partialSum, ← Finset.sum_sub_distrib, sub_mul]
  have e : x (y * y') - partialSum (flowSeries D (y * y')) t M =
      (x y - partialSum f t M) * x y' + partialSum f t M * (x y' - partialSum g t M) +
        (∑ q ∈ Finset.range M ×ˢ Finset.range M with M ≤ q.1 + q.2,
          coeff q.1 f * t ^ q.1 * (coeff q.2 g * t ^ q.2)) -
        ∑ m ∈ Finset.range M, (coeff m (flowSeries D (y * y')) - coeff m (f * g)) * t ^ m := by
    rw [map_mul]
    linear_combination partialSum_mul_partialSum f g t M - hPS
  rw [e]
  refine (w.map_sub _ _).trans_lt (max_lt (w.map_add_lt (w.map_add_lt ?_ ?_)
    (w.map_sum_lt one_ne_zero fun q hq => ?_)) (w.map_sum_lt one_ne_zero
      fun m _ => valuation_mul_pow_lt_one (hfg m) ht m))
  · rw [map_mul]
    exact (mul_le_of_le_one_right (by positivity) ((hx y').trans hy')).trans_lt
      (h₁ M (by omega))
  · rw [map_mul, mul_comm]
    exact (mul_le_of_le_one_right (by positivity) (valuation_partialSum_le ht hf M)).trans_lt
      (h₂ M (by omega))
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    rw [map_mul]
    rcases lt_or_ge N₁ q.1 with hq1 | hq1
    · refine (mul_le_of_le_one_right (by positivity) ((hle _ _).trans (hg _))).trans_lt ?_
      refine (hle _ _).trans_lt ?_
      rw [hcf]
      exact hN₁ _ hq1
    · have hq2 : N₂ < q.2 := by omega
      rw [mul_comm]
      refine (mul_le_of_le_one_right (by positivity) ((hle _ _).trans (hf _))).trans_lt ?_
      refine (hle _ _).trans_lt ?_
      rw [hcg]
      exact hN₂ _ hq2

/-- **The value of a flow from the generators.** Let `a` be an affinoid presentation of `A` over
`K'`, let `D` lift an action of the additive group, let `|t| ≤ 1`, and let `x` be bounded and
close to the inclusion on `K'`. If the flow `D` has the value `t` at `x` on every generator
`a_ν`, then it has the value `t` at `x`. -/
theorem hasResidueFlowAt_of_gen {r : ℕ} {a : Fin r → P} (haff : IsAffinoidPresentation w K' A a)
    (hD : IsLiftOfGaAction w K' A D) (ht : w t ≤ 1) (hx : IsBoundedCloseToInclusion w K' A x)
    (hgen : ∀ ν, HasResidueFlowAtElem w D t x ⟨a ν, (haff.1 ν).1⟩) :
    HasResidueFlowAt w D t x := by
  classical
  -- The elements of the closed unit ball on which the flow has the value `t` at `x`.
  let G : Subsemiring A :=
    { carrier := {y | w (y : P) ≤ 1 ∧ HasResidueFlowAtElem w D t x y}
      zero_mem' := ⟨by simp, hasResidueFlowAtElem_of_mem hD ht hx (by simp) (by simp)⟩
      one_mem' := ⟨by simp, hasResidueFlowAtElem_of_mem hD ht hx (by simp) (by simp)⟩
      add_mem' := fun {y y'} hy hy' => ⟨by
          push_cast
          exact (w.map_add _ _).trans (max_le hy.1 hy'.1),
        hy.2.add hD ht hy.1 hy'.1 hy'.2⟩
      mul_mem' := fun {y y'} hy hy' => ⟨by
          push_cast
          rw [map_mul]
          exact mul_le_one' hy.1 hy'.1,
        hy.2.mul hD ht hx.1 hy.1 hy'.1 hy'.2⟩ }
  have hG : ∀ y : A, y ∈ G ↔ w (y : P) ≤ 1 ∧ HasResidueFlowAtElem w D t x y := fun _ => Iff.rfl
  rw [hasResidueFlowAt_iff_forall]
  intro y hy
  obtain ⟨c, -, hc, hval⟩ := haff.2.2.2 y y.2
  obtain ⟨S, hS⟩ := hval 1 one_pos
  have hcA : ∀ u, MvPowerSeries.coeff u c ∈ A := fun u => haff.2.2.1 (hc u).1
  -- The finite sum `∑_{u ∈ S} c_u a^u` as an element of `A`.
  set s : A := ∑ u ∈ S, ⟨MvPowerSeries.coeff u c, hcA u⟩ *
    ∏ i ∈ u.support, (⟨a i, (haff.1 i).1⟩ : A) ^ u i with hs_def
  have hs : (s : P) = ∑ u ∈ S, MvPowerSeries.coeff u c * u.prod fun i e => a i ^ e := by
    simp only [hs_def, Finsupp.prod]
    push_cast
    rfl
  have hsG : s ∈ G := G.sum_mem fun u _ => G.mul_mem
    ((hG _).2 ⟨(hc u).2.trans hy, hasResidueFlowAtElem_of_mem hD ht hx (hc u).1
      ((hc u).2.trans hy)⟩)
    (G.prod_mem fun i _ => G.pow_mem ((hG _).2 ⟨(haff.1 i).2, hgen i⟩) _)
  have hys : w ((y - s : A) : P) < 1 := by
    push_cast
    rw [hs]
    exact hS S subset_rfl
  have h := ((hG s).1 hsG).2.add hD ht ((hG s).1 hsG).1 hys.le
    (hasResidueFlowAtElem_of_lt_one hD ht hx.1 hys)
  rwa [show s + (y - s) = y by abel] at h

end Arc

end Singularity
