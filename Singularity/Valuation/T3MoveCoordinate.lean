/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PDegreeAtMostM

/-!
# Moving the coordinate

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Lemma 7.4.16 of Volume 9 of the handbook (Lemma 6.9.6). Let `l ⊆ Ω` be a subfield, let `T ∈ Ω` have a positive distance `ρ` to the algebraic closure `l̃` of `l`, and let `L` be the closure of `l(T)`. If `T' ∈ L` is closer to `T` than `ρ`, then `T` and `T'` are transcendental over `l`, the closure of `l(T')` is `L`, and `T'` has the same distance `ρ` to `l̃`. Step 5 of the proof of Proposition 7.4.18 (Proposition 6.9.8) uses it.

## Main results

* `Singularity.T3MoveCoordinate.valuation_aeval_sub_mul_le`: for a polynomial `f` over `l`, `v (f(T') - f(T)) * ρ ≤ v (T' - T) * v (f(T))`. In the additive notation of the handbook, `ν(f(T') - f(T)) ≥ ν(f(T)) + δ` with `δ = ν(T' - T) - ρ`.
* `Singularity.T3MoveCoordinate.transcendental_left` and `Singularity.T3MoveCoordinate.transcendental_right`: `T` and `T'` are transcendental over `l`.
* `Singularity.T3MoveCoordinate.valuation_sub_eq`: `v (T' - c) = v (T - c)` for each `c` that is algebraic over `l`. So `T'` has the same distance `ρ` to `l̃`.
* `Singularity.T3MoveCoordinate.closure_adjoin_eq`: Lemma 7.4.16. The closure of `l(T')` is the closure of `l(T)`.

## The proof

In multiplicative notation, `ρ` is a lower bound of `v (T - c)` for the `c ∈ Ω` that are algebraic over `l`, and `h = T' - T` has `v h < ρ`. Let `f` be a polynomial over `l`. The field `Ω` is algebraically closed, so `f = a Π_i (X - c_i)` with roots `c_i` that are algebraic over `l`. Each factor satisfies `v ((T' - c_i) - (T - c_i)) * ρ ≤ v h * v (T - c_i)`, and this bound passes to products. So `v (f(T') - f(T)) * ρ ≤ v h * v (f(T))`, and the same bound holds for quotients `f(T)/g(T)`. These quotients are the elements of `l(T)`.

The handbook extends `σ : l(T) → l(T')` by continuity and sums a geometric series. Here we take a shorter route with the same estimate. Let `w ∈ L`. Take `u ∈ l(T)` near `w`, and put `w' = f(T')/g(T') ∈ l(T')` for `u = f(T)/g(T)`. Then `v (w - w') * ρ ≤ v h * v w`. Repeat this with `w - w'` in place of `w`. After `N` steps we have `s ∈ l(T')` with `v (w - s) * ρ ^ N ≤ v h ^ N * v w`. Since `v h < ρ`, the right side divided by `ρ ^ N` tends to `0`. So `w` lies in the closure of `l(T')`.

## The scope

* The field `Ω` is algebraically closed, as in the handbook, where `Ω` is the completion of an algebraic closure of `F̂`. Completeness is not needed.
* The distance `dist(T, l̃) = ρ < ∞` of the handbook is used through its two consequences: `ρ ≤ ν(T - c)` for each `c ∈ l̃` (in multiplicative notation `ρ ≤ v (T - c)`), and `ν(T' - T) > ρ` (in multiplicative notation `v (T' - T) < ρ`).
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.16 and Proposition 7.4.18, Step 5.
* The handbook, Volume 9, Section 6.9: Lemma 6.9.6.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField

namespace Singularity

namespace T3MoveCoordinate

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

section Estimate

variable {ρ ε : ℝ≥0}

/-- The relation `v (x' - x) * ρ ≤ ε * v x`: in the additive notation, `x'` is `x` times a factor `1 + η` with `ν(η) ≥ δ`. -/
def Near (ρ ε : ℝ≥0) (x' x : Ω) : Prop :=
  Valued.v (x' - x) * ρ ≤ ε * Valued.v x

theorem near_self (x : Ω) : Near ρ ε x x := by
  simp [Near]

theorem Near.valuation_le (hε : ε < ρ) {x' x : Ω} (h : Near ρ ε x' x) :
    Valued.v (x' - x) ≤ Valued.v x := by
  have hρ : 0 < ρ := lt_of_le_of_lt zero_le hε
  refine le_of_mul_le_mul_right ?_ hρ
  calc Valued.v (x' - x) * ρ ≤ ε * Valued.v x := h
    _ ≤ ρ * Valued.v x := mul_le_mul_of_nonneg_right hε.le zero_le
    _ = Valued.v x * ρ := mul_comm _ _

theorem Near.valuation_lt (hε : ε < ρ) {x' x : Ω} (hx : x ≠ 0) (h : Near ρ ε x' x) :
    Valued.v (x' - x) < Valued.v x := by
  have hx0 : 0 < Valued.v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  refine lt_of_mul_lt_mul_right ?_ (show (0 : ℝ≥0) ≤ ρ from zero_le)
  calc Valued.v (x' - x) * ρ ≤ ε * Valued.v x := h
    _ < ρ * Valued.v x := mul_lt_mul_of_pos_right hε hx0
    _ = Valued.v x * ρ := mul_comm _ _

theorem Near.valuation_eq (hε : ε < ρ) {x' x : Ω} (hx : x ≠ 0) (h : Near ρ ε x' x) :
    Valued.v x' = Valued.v x := by
  have := Valuation.map_add_eq_of_lt_left (Valued.v : Valuation Ω ℝ≥0) (h.valuation_lt hε hx)
  rwa [add_sub_cancel] at this

theorem Near.mul (hε : ε < ρ) {a' a b' b : Ω} (ha : Near ρ ε a' a) (hb : Near ρ ε b' b) :
    Near ρ ε (a' * b') (a * b) := by
  have hb' : Valued.v b' ≤ Valued.v b := by
    have := Valuation.map_add (Valued.v : Valuation Ω ℝ≥0) (b' - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hb.valuation_le hε) le_rfl)
  have e : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  unfold Near
  rw [e]
  refine (mul_le_mul_of_nonneg_right (Valuation.map_add _ _ _) zero_le).trans ?_
  rw [max_mul_of_nonneg _ _ zero_le]
  refine max_le ?_ ?_
  · rw [map_mul, map_mul, mul_right_comm]
    calc Valued.v (a' - a) * ρ * Valued.v b' ≤ ε * Valued.v a * Valued.v b' :=
          mul_le_mul_of_nonneg_right ha zero_le
      _ ≤ ε * Valued.v a * Valued.v b := mul_le_mul_of_nonneg_left hb' zero_le
      _ = ε * (Valued.v a * Valued.v b) := mul_assoc _ _ _
  · rw [map_mul, map_mul, mul_assoc]
    calc Valued.v a * (Valued.v (b' - b) * ρ) ≤ Valued.v a * (ε * Valued.v b) :=
          mul_le_mul_of_nonneg_left hb zero_le
      _ = ε * (Valued.v a * Valued.v b) := by ring

theorem Near.inv (hε : ε < ρ) {b' b : Ω} (hb0 : b ≠ 0) (hb : Near ρ ε b' b) :
    Near ρ ε b'⁻¹ b⁻¹ := by
  have hv := hb.valuation_eq hε hb0
  have hb'0 : b' ≠ 0 := by
    rw [← (Valuation.ne_zero_iff (Valued.v : Valuation Ω ℝ≥0)), hv]
    exact (Valuation.ne_zero_iff _).2 hb0
  have hvb : Valued.v b ≠ 0 := (Valuation.ne_zero_iff _).2 hb0
  have e : b'⁻¹ - b⁻¹ = -(b' - b) * (b'⁻¹ * b⁻¹) := by
    field_simp
    ring
  unfold Near
  rw [e, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, hv, mul_right_comm]
  calc Valued.v (b' - b) * ρ * ((Valued.v b)⁻¹ * (Valued.v b)⁻¹)
      ≤ ε * Valued.v b * ((Valued.v b)⁻¹ * (Valued.v b)⁻¹) :=
        mul_le_mul_of_nonneg_right hb zero_le
    _ = ε * (Valued.v b)⁻¹ := by field_simp

theorem Near.div (hε : ε < ρ) {a' a b' b : Ω} (hb0 : b ≠ 0) (ha : Near ρ ε a' a)
    (hb : Near ρ ε b' b) : Near ρ ε (a' / b') (a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ha.mul hε (hb.inv hε hb0)

theorem Near.multiset_prod (hε : ε < ρ) {ι : Type*} (s : Multiset ι) (f' f : ι → Ω)
    (h : ∀ i ∈ s, Near ρ ε (f' i) (f i)) :
    Near ρ ε (s.map f').prod (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => exact near_self _
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul hε
      (ih fun i hi => h i (Multiset.mem_cons_of_mem hi))

end Estimate

variable [IsAlgClosed Ω] {l : Subfield Ω} {T T' : Ω} {ρ : ℝ≥0}

/-- **The estimate for polynomials.** Let `ρ ≤ v (T - c)` for each `c` algebraic over `l`, and let `v (T' - T) < ρ`. Then `v (f(T') - f(T)) * ρ ≤ v (T' - T) * v (f(T))` for each polynomial `f` over `l`. -/
theorem valuation_aeval_sub_mul_le (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hh : Valued.v (T' - T) < ρ) (f : l[X]) :
    Near ρ (Valued.v (T' - T)) (aeval T' f) (aeval T f) := by
  by_cases hf : f = 0
  · simp [hf, near_self]
  set g := f.map (algebraMap l Ω) with hg
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap l Ω).injective).2 hf
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := g) IsAlgClosed.card_roots_eq_natDegree
  have hev : ∀ z : Ω, aeval z f =
      g.leadingCoeff * (g.roots.map fun c => z - c).prod := fun z => by
    rw [aeval_def, eval₂_eq_eval_map, ← hg]
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun c _ => by simp
  rw [hev T', hev T]
  refine (near_self _).mul hh (Near.multiset_prod hh _ _ _ fun c hc => ?_)
  have hcalg : IsAlgebraic l c :=
    ⟨f, hf, by rw [aeval_def, eval₂_eq_eval_map, ← hg]; exact (mem_roots hg0).1 hc⟩
  unfold Near
  rw [sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (hρ c hcalg) zero_le

omit [IsAlgClosed Ω] in
/-- **`T` is transcendental over `l`.** -/
theorem transcendental_left (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hh : Valued.v (T' - T) < ρ) : Transcendental l T := fun hT => by
  have := hρ T hT
  rw [sub_self, map_zero] at this
  exact absurd (hh.trans_le this) (not_lt.2 zero_le)

omit [IsAlgClosed Ω] in
/-- **`T'` is transcendental over `l`.** -/
theorem transcendental_right (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hh : Valued.v (T' - T) < ρ) : Transcendental l T' := fun hT' => by
  have := hρ T' hT'
  rw [Valuation.map_sub_swap] at this
  exact absurd (hh.trans_le this) (lt_irrefl _)

omit [IsAlgClosed Ω] in
/-- **`T'` has the same distance to `l̃`.** For each `c` algebraic over `l`, `v (T' - c) = v (T - c)`. -/
theorem valuation_sub_eq (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hh : Valued.v (T' - T) < ρ) {c : Ω} (hc : IsAlgebraic l c) :
    Valued.v (T' - c) = Valued.v (T - c) := by
  have := Valuation.map_add_eq_of_lt_left (Valued.v : Valuation Ω ℝ≥0)
    (hh.trans_le (hρ c hc))
  rwa [sub_add_sub_cancel'] at this

/-- **The estimate for `l(T)`.** Each `u ∈ l(T)` has a partner `u' ∈ l(T')` with `v (u' - u) * ρ ≤ v (T' - T) * v u`. -/
theorem exists_near_of_mem_adjoin (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hh : Valued.v (T' - T) < ρ) {u : Ω} (hu : u ∈ l⟮T⟯) :
    ∃ u' ∈ l⟮T'⟯, Near ρ (Valued.v (T' - T)) u' u := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff l u).1 hu
  by_cases hs : aeval T s = 0
  · refine ⟨0, zero_mem _, ?_⟩
    rw [hs, div_zero]
    exact near_self _
  refine ⟨aeval T' r / aeval T' s, div_mem
    (algebra_adjoin_le_adjoin l _ (aeval_mem_adjoin_singleton l T'))
    (algebra_adjoin_le_adjoin l _ (aeval_mem_adjoin_singleton l T')), ?_⟩
  exact (valuation_aeval_sub_mul_le hρ hh r).div hh hs (valuation_aeval_sub_mul_le hρ hh s)

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **Moving the coordinate.** Lemma 7.4.16 of Volume 9 of the handbook (Lemma 6.9.6). Let `ρ ≤ v (T - c)` for each `c ∈ Ω` algebraic over `l`, and let `T'` lie in the closure of `l(T)` with `v (T' - T) < ρ`. Then the closure of `l(T')` is the closure of `l(T)`. -/
theorem closure_adjoin_eq (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hh : Valued.v (T' - T) < ρ) (hT' : T' ∈ closure (l⟮T⟯ : Set Ω)) :
    closure (l⟮T'⟯ : Set Ω) = closure (l⟮T⟯ : Set Ω) := by
  set C : Subfield Ω := (l⟮T⟯.toSubfield).topologicalClosure with hC
  have hCset : (C : Set Ω) = closure (l⟮T⟯ : Set Ω) := rfl
  have hlC : ∀ x : l, algebraMap l Ω x ∈ C := fun x =>
    Subfield.le_topologicalClosure _ (l⟮T⟯.algebraMap_mem x)
  have hT'C : l⟮T'⟯ ≤ C.toIntermediateField hlC :=
    adjoin_simple_le_iff.2 (by change T' ∈ (C : Set Ω); rw [hCset]; exact hT')
  have hsub : (l⟮T'⟯ : Set Ω) ⊆ closure (l⟮T⟯ : Set Ω) := fun x hx => hT'C hx
  refine subset_antisymm (closure_minimal hsub isClosed_closure) fun w hw => ?_
  have hwC : w ∈ C := by change w ∈ (C : Set Ω); rw [hCset]; exact hw
  by_cases hε0 : Valued.v (T' - T) = 0
  · obtain rfl : T' = T := sub_eq_zero.1 ((Valuation.zero_iff _).1 hε0)
    exact hw
  set ε := Valued.v (T' - T)
  -- One step: each `w ∈ C` has `w' ∈ l(T')` with `v (w - w') * ρ ≤ ε * v w`.
  have hρ0 : 0 < ρ := lt_of_le_of_lt zero_le hh
  have step : ∀ w ∈ C, ∃ w' ∈ l⟮T'⟯, Valued.v (w - w') * ρ ≤ ε * Valued.v w := by
    intro w hw
    by_cases hw0 : w = 0
    · exact ⟨0, zero_mem _, by simp [hw0]⟩
    have hvw : 0 < Valued.v w := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hw0)
    obtain ⟨u, hu, hwu⟩ := (T3PDegreeAtMostM.mem_closure_iff_valuation.1 (by rw [← hCset]; exact hw))
      (ε * Valued.v w / ρ) (div_pos (mul_pos (zero_lt_iff.2 hε0) hvw) hρ0)
    obtain ⟨u', hu', hn⟩ := exists_near_of_mem_adjoin hρ hh hu
    have hwu' : Valued.v (w - u) * ρ ≤ ε * Valued.v w := by
      have := mul_lt_mul_of_pos_right hwu hρ0
      rw [div_mul_cancel₀ _ hρ0.ne'] at this
      exact this.le
    have hvu : Valued.v u = Valued.v w := by
      have hlt : Valued.v (w - u) < Valued.v w := by
        refine lt_of_mul_lt_mul_right ?_ (show (0 : ℝ≥0) ≤ ρ from zero_le)
        calc Valued.v (w - u) * ρ ≤ ε * Valued.v w := hwu'
          _ < ρ * Valued.v w := mul_lt_mul_of_pos_right hh hvw
          _ = Valued.v w * ρ := mul_comm _ _
      have := Valuation.map_sub_swap (Valued.v : Valuation Ω ℝ≥0) w u
      have h2 := Valuation.map_add_eq_of_lt_left (Valued.v : Valuation Ω ℝ≥0)
        (x := w) (y := u - w) (by rw [Valuation.map_sub_swap]; exact hlt)
      rwa [add_sub_cancel] at h2
    refine ⟨u', hu', ?_⟩
    have e : w - u' = (w - u) + -(u' - u) := by ring
    rw [e]
    refine (mul_le_mul_of_nonneg_right (Valuation.map_add _ _ _) zero_le).trans ?_
    rw [max_mul_of_nonneg _ _ zero_le, Valuation.map_neg]
    refine max_le hwu' ?_
    have := hn
    unfold Near at this
    rwa [hvu] at this
  -- Iterate the step.
  have iter : ∀ N : ℕ, ∃ s ∈ l⟮T'⟯, Valued.v (w - s) * ρ ^ N ≤ ε ^ N * Valued.v w := by
    intro N
    induction N with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ N ih =>
      obtain ⟨s, hs, hsN⟩ := ih
      have hwsC : w - s ∈ C := sub_mem hwC (hT'C hs)
      obtain ⟨w', hw', hw'b⟩ := step (w - s) hwsC
      refine ⟨s + w', add_mem hs hw', ?_⟩
      rw [show w - (s + w') = w - s - w' by ring, pow_succ, pow_succ]
      calc Valued.v (w - s - w') * (ρ ^ N * ρ) = Valued.v (w - s - w') * ρ * ρ ^ N := by ring
        _ ≤ ε * Valued.v (w - s) * ρ ^ N := mul_le_mul_of_nonneg_right hw'b zero_le
        _ = ε * (Valued.v (w - s) * ρ ^ N) := by ring
        _ ≤ ε * (ε ^ N * Valued.v w) := mul_le_mul_of_nonneg_left hsN zero_le
        _ = ε ^ N * ε * Valued.v w := by ring
  -- Conclude with the closure criterion.
  refine T3PDegreeAtMostM.mem_closure_iff_valuation.2 fun δ hδ => ?_
  by_cases hw0 : Valued.v w = 0
  · obtain ⟨s, hs, hsN⟩ := iter 0
    refine ⟨s, hs, ?_⟩
    simp only [pow_zero, mul_one, one_mul, hw0] at hsN
    exact hsN.trans_lt hδ
  have hq : ε / ρ < 1 := (div_lt_one hρ0).2 hh
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ (zero_lt_iff.2 hw0)) hq
  obtain ⟨s, hs, hsN⟩ := iter N
  refine ⟨s, hs, ?_⟩
  have hρN : 0 < ρ ^ N := pow_pos hρ0 N
  calc Valued.v (w - s) = Valued.v (w - s) * ρ ^ N / ρ ^ N := by
        rw [mul_div_cancel_right₀ _ hρN.ne']
    _ ≤ ε ^ N * Valued.v w / ρ ^ N := div_le_div_of_nonneg_right hsN zero_le
    _ = (ε / ρ) ^ N * Valued.v w := by rw [div_pow]; ring
    _ < δ / Valued.v w * Valued.v w := mul_lt_mul_of_pos_right hN (zero_lt_iff.2 hw0)
    _ = δ := div_mul_cancel₀ _ hw0

end T3MoveCoordinate

end Singularity
