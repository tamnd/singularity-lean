/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Rescaled
import Singularity.Charts.Examples.CorankOneRadius
import Singularity.Charts.Examples.CorankOneSolution

/-!
# Clause (3a) and the levels at the corank one point

Step 1 of the worked example 20.4.6 of Volume 10 of the handbook, for the tuple of Example 21.2.3 at the corank one point. Let `x = t`, let `y = ∑_m t^{q_m}` be the point of Example 18.3.9, with `q_m = 1 - 1/ℓ_m`, and let `α` be the coordinate translation of `K = k(x, y)` along `y` for the chart `(k[x, y]_{(x, y)}; x; y; )`. Its radius is `r(α) = |x|` by Example 20.1.10(2) (`CorankOnePoint.radius_eq_absVal_x`).

* Clause (3a) for a radius `c` says `c ≤ cap(α)` and `c ≤ γ |x|`, by Remark 21.1.6(a) (`CorankOneSolution.forall_lt_mul_iff`).
* A solution needs `c > |x|` when `cap(α) > |x|` and `c ≠ |x|`, as when `c` is the radius of a Gauss element of irrational order (`CorankOneSolution.absVal_x_lt_c`). Below the cap this is `r(α) ≤ c` (`Charts.Datum.Solution.IsSolution.radius_le_c`).
* The numbers `|x|^{q_m} = |y - c_m|` decrease to `|x|`, and `|x|^{q_0} = |y|` (`CorankOne.absVal_tail_strictAnti`). A radius `c > |x|` that is none of them has a level: either `c > |y|`, level `0`, or `|x|^{q_{m+1}} < c < |x|^{q_m}` for exactly one `m` (`CorankOne.exists_level`). The book numbers the exponents from `1`, so this is its level `m + 1`. A radius of irrational order is none of these numbers (`CorankOne.absVal_ne_absVal_tail`).
-/

open HahnSeries Filter Topology
open scoped NNReal

universe u

namespace Singularity

namespace CorankOne

open Charts

section Levels

variable {κ : Type*} [Field κ] {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)
include hℓ hprime

/-- The numbers `|y - c_N| = |x|^{q_N}` decrease strictly. -/
theorem absVal_tail_strictAnti :
    StrictAnti fun N => absVal (tail κ (expo_strictMono hℓ hprime) N) := fun a b hab => by
  rw [← not_le, Charts.absVal_le_iff, not_le,
    ← order_eq_orderTop_of_ne_zero (tail_ne_zero _ a), ← order_eq_orderTop_of_ne_zero (tail_ne_zero _ b),
    order_tail, order_tail, WithTop.coe_lt_coe]
  exact expo_strictMono hℓ hprime hab

/-- A series of irrational order has absolute value none of the `|x|^{q_N}`, since the `q_N` are rational. -/
theorem absVal_ne_absVal_tail {u : HahnSeries ℝ κ} (hu : Irrational u.order) (N : ℕ) :
    absVal u ≠ absVal (tail κ (expo_strictMono hℓ hprime) N) := fun h => by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [order_zero] at hu
    exact not_irrational_zero hu
  rw [absVal_eq_iff, ← order_eq_orderTop_of_ne_zero hu0,
    ← order_eq_orderTop_of_ne_zero (tail_ne_zero _ N), order_tail, WithTop.coe_inj] at h
  exact hu ⟨1 - ((ℓ N : ℚ))⁻¹, by rw [h, expo]; push_cast; ring⟩

/-- **The levels** (Volume 10, Worked example 20.4.6, Step 1). The numbers `|x|^{q_N} = |y - c_N|` decrease to `|x|`, with `|x|^{q_0} = |y|`. A radius `c > |x|` that is none of them has a level: either `c > |y|`, level `0`, or `|x|^{q_{m+1}} < c < |x|^{q_m}` for exactly one `m`, level `m + 1` in the numbering of the book. -/
theorem exists_level {c : ℝ≥0} (hxc : absVal (single (1 : ℝ) (1 : κ)) < c)
    (hc : ∀ N, c ≠ absVal (tail κ (expo_strictMono hℓ hprime) N)) :
    absVal (tail κ (expo_strictMono hℓ hprime) 0) < c ∨
      ∃! m, absVal (tail κ (expo_strictMono hℓ hprime) (m + 1)) < c ∧
        c < absVal (tail κ (expo_strictMono hℓ hprime) m) := by
  classical
  have hex : ∃ N, absVal (tail κ (expo_strictMono hℓ hprime) N) < c :=
    ((tendsto_absVal_tail hℓ hprime).eventually (gt_mem_nhds hxc)).exists
  have hanti := absVal_tail_strictAnti (κ := κ) hℓ hprime
  have hspec := Nat.find_spec hex
  rcases h0 : Nat.find hex with _ | m
  · rw [h0] at hspec
    exact Or.inl hspec
  rw [h0] at hspec
  have hm : c < absVal (tail κ (expo_strictMono hℓ hprime) m) :=
    lt_of_le_of_ne (not_lt.1 (Nat.find_min hex (by omega))) (hc m)
  refine Or.inr ⟨m, ⟨hspec, hm⟩, fun m' hm' => ?_⟩
  have h1 : m' < m + 1 := not_le.1 fun h => not_lt.2 (hanti.antitone h) (hspec.trans hm'.2)
  have h2 : m < m' + 1 := not_le.1 fun h => not_lt.2 (hanti.antitone h) (hm'.1.trans hm)
  omega

end Levels

end CorankOne

namespace Charts.CorankOneSolution

open CorankOne CorankOnePoint
attribute [local instance 2000] HahnSeries.instAlgebra
open AbhyankarPoint (x)

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] [IsAlgClosed κ]
  {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime) (hchar : ∀ m, (ℓ m : k) ≠ 0)
  {a : HahnSeries ℝ κ}
  {α : adjoinTuple (IntermediateField.adjoin k {x κ, tail κ (expo_strictMono hℓ hprime) 0})
      (Fin.elim0 : Fin 0 → HahnSeries ℝ κ) →ₐ[k]
    PowerSeries (adjoinTuple (IntermediateField.adjoin k {x κ, tail κ (expo_strictMono hℓ hprime) 0})
      (Fin.elim0 : Fin 0 → HahnSeries ℝ κ))}
  {cap γ : ℝ≥0}
include hchar

/-- **Clause (3a)** of Statement C for the tuple of Example 21.2.3 at the corank one point (Volume 10, Worked example 20.4.6, Step 1). For `γ > 0`, a radius `c` has `c < γ s` for every `s > 0` at which `α` is not norm-nonincreasing if and only if `c ≤ γ |x|`, by Remark 21.1.6(a) and `r(α) = |x|`. With `c ≤ cap(α)` this is clause (3a), `c ≤ min(cap(α), γ |x|)`. -/
theorem forall_lt_mul_iff
    (hα : IsCoordinateTranslation (datum k (tail κ (expo_strictMono hℓ hprime) 0) a α cap γ).field
      (chart k (tail κ (expo_strictMono hℓ hprime) 0)) (Sum.inr (Sum.inl (0 : Fin 1))) α)
    (hγ : 0 < γ) {c : ℝ≥0} :
    (∀ s : ℝ≥0, 0 < s → ¬ IsNormNonincreasingAt
        (datum k (tail κ (expo_strictMono hℓ hprime) 0) a α cap γ).field α s → c < γ * s) ↔
      c ≤ γ * absVal (x κ) := by
  have hL : (datum k (tail κ (expo_strictMono hℓ hprime) 0) a α cap γ).field =
      IntermediateField.adjoin k {x κ, tail κ (expo_strictMono hℓ hprime) 0} :=
    adjoinTuple_of_isEmpty (ι := Fin 0) _ Fin.elim0
  have hσ : IsRegularLocalChart (datum k (tail κ (expo_strictMono hℓ hprime) 0) a α cap γ).field
      (chart k (tail κ (expo_strictMono hℓ hprime) 0)) := by
    rw [hL]
    exact (isMonomialChart_corankOne hℓ hprime).toIsRegularLocalChart
  have hr : hα.radius = (absVal (x κ) : ENNReal) := radius_eq_absVal_x hℓ hprime hchar hL hα
  calc _ ↔ (c : ENNReal) ≤ γ * hα.radius := hα.forall_lt_mul_iff hσ hγ
    _ ↔ (c : ENNReal) ≤ γ * (absVal (x κ) : ENNReal) := by rw [hr]
    _ ↔ _ := by rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]

/-- **A solution needs `c > r(α)`** (Volume 10, Worked example 20.4.6, Step 1). Let `S` be a solution of the tuple of Example 21.2.3 at the corank one point, with `cap(α) > |x|` and `c ≠ |x|`, as when `c` is the radius of a Gauss element of irrational order. Then `c > |x| = r(α)`: if `c < cap(α)`, then `r(α) ≤ c` by Example 21.1.9, Step 8, and otherwise `c = cap(α)`. -/
theorem absVal_x_lt_c {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {S : (datum k (tail κ (expo_strictMono hℓ hprime) 0) a α cap γ).Solution} (hS : S.IsSolution G)
    (hα : IsCoordinateTranslation (datum k (tail κ (expo_strictMono hℓ hprime) 0) a α cap γ).field
      (chart k (tail κ (expo_strictMono hℓ hprime) 0)) (Sum.inr (Sum.inl (0 : Fin 1))) α)
    (hcap : absVal (x κ) < cap) (hc : S.c (S.ℓ (0 : Fin 1)) ≠ absVal (x κ)) :
    absVal (x κ) < S.c (S.ℓ (0 : Fin 1)) := by
  rcases (hS.cap (0 : Fin 1)).lt_or_eq with hlt | heq
  · have hr : hα.radius = (absVal (x κ) : ENNReal) :=
      radius_eq_absVal_x hℓ hprime hchar (adjoinTuple_of_isEmpty (ι := Fin 0) _ Fin.elim0) hα
    exact lt_of_le_of_ne (ENNReal.coe_le_coe.1 (hr.symm.trans_le
      (hS.radius_le_c (l := (0 : Fin 1)) hα hlt))) hc.symm
  · rw [heq]
    exact hcap

end Charts.CorankOneSolution

end Singularity
