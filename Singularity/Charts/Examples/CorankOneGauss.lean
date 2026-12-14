/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussExtension
import Singularity.Charts.Examples.CorankOneLevels
import Singularity.Charts.Examples.TerminalPair

/-!
# The Gauss element of Step 1 at the corank one point

Step 1 of the worked example 20.4.6 of Volume 10 of the handbook, for the tuple of Example 21.2.3 at the corank one point. Let `x = t`, let `y = ∑_m t^{q_m}` be the point of Example 18.3.9, let `K = k(x, y)`, let `a` be a Gauss element of radius `1` over `K`, and let `α` be the coordinate translation of `K` along `y`, with radius `r(α) = |x|`.

* The largest radius allowed by clause (3a), `c_max = min(cap(α), γ |x|)`, is larger than `|x|` when `cap(α) > |x|` and `γ > 1` (`CorankOneSolution.absVal_x_lt_min`).
* A radius `c` with `ϑ = -log c` irrational is not `|x| = e^{-1}` (`CorankOneSolution.ne_absVal_x`), so it is not `r(α)` (`CorankOneSolution.coe_ne_radius`).
* For a large `κ`, a Gauss element `u` of radius `c` over `K(a)` exists, by Proposition 20.2.4(b) as `Charts.IsLarge`, and its order is `ϑ` (`CorankOneSolution.exists_isGaussTuple_adjoin`). For `c < 1` with `ϑ` irrational this gives the hypotheses `0 < u.order` and `Irrational u.order` of the levels (`CorankOneSolution.exists_isGaussTuple_irrational`).
* By Lemma 20.2.9(a), applied to `u` over `K`, `rr(K(u)) = 2`, `s(K(u)) = 0` and `cork(K(u)) = 1` (`CorankOneSolution.ratRank_residueTrdeg_corank_adjoinOne`). Here `K` has rational exponents, so no positive power of `c` is an absolute value of `K`. The statement holds for any `y` with rational exponents and coefficients in `k` that is transcendental over `k[x]`, and for the point of Example 18.3.9 it is `CorankOneSolution.ratRank_residueTrdeg_corank_adjoinOne_tail`.
-/

open HahnSeries
open scoped NNReal

universe u

namespace Singularity.Charts.CorankOneSolution

open Monomialization CorankOne CorankOnePoint
open AbhyankarPoint (x)

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

attribute [local instance 2000] HahnSeries.instAlgebra

/-- **`c_max > |x|`** (Volume 10, Worked example 20.4.6, item 1). If `cap(α) > |x|` and `γ > 1`, then `min(cap(α), γ |x|) > |x|`. -/
theorem absVal_x_lt_min {cap γ : ℝ≥0} (hcap : absVal (x κ) < cap) (hγ : 1 < γ) :
    absVal (x κ) < min cap (γ * absVal (x κ)) :=
  lt_min hcap (lt_mul_of_one_lt_left (absVal_single_pos 1) hγ)

/-- The order of a non-zero series is `-log` of its absolute value. -/
theorem neg_log_absVal {u : HahnSeries ℝ κ} (hu0 : u ≠ 0) : -Real.log (absVal u) = u.order := by
  rw [absVal_of_ne_zero hu0, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp, neg_neg]

/-- **`c ≠ |x|`** (Volume 10, Worked example 20.4.6, Step 1). A radius `c` with `ϑ = -log c` irrational is not `|x| = e^{-1}`. -/
theorem ne_absVal_x {c : ℝ≥0} (hc : Irrational (-Real.log c)) : c ≠ absVal (x κ) := fun h => by
  rw [h, neg_log_absVal (u := x κ) (single_ne_zero one_ne_zero), AbhyankarPoint.order_x] at hc
  exact hc ⟨1, Rat.cast_one⟩

/-- The order of a Gauss element of radius `c > 0` is `-log c`. -/
theorem order_eq_neg_log {F : IntermediateField k (HahnSeries ℝ κ)} {u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : IsGaussTuple F ![u] fun _ => c) (hc : 0 < c) : u.order = -Real.log c := by
  have h1 : absVal u = c := hu.absVal_eq 0
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact hc.ne h1
  rw [← h1, neg_log_absVal hu0]

/-- **The Gauss element exists** (Volume 10, Worked example 20.4.6, Step 1). For a large `κ`, `K = k(x, y)` and any `a`, there is a Gauss element `u` of radius `c > 0` over `K(a)`, by Proposition 20.2.4(b), and its order is `ϑ = -log c`. -/
theorem exists_isGaussTuple_adjoin (hκ : IsLarge k κ) (y a : HahnSeries ℝ κ) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ u : HahnSeries ℝ κ,
      IsGaussTuple (adjoinTuple (IntermediateField.adjoin k {x κ, y}) ![a]) ![u] (fun _ => c) ∧
        u.order = -Real.log c := by
  classical
  have hfg : (IntermediateField.adjoin k {x κ, y}).FG := ⟨{x κ, y}, by simp⟩
  have hF := trdeg_adjoinTuple_le_aleph0 (trdeg_lt_aleph0_of_fg hfg).le ![a]
  obtain ⟨b, hb⟩ := (hκ _ hF).2 1 one_pos (fun _ => c) fun _ => hc
  have hb' : IsGaussTuple (adjoinTuple (IntermediateField.adjoin k {x κ, y}) ![a]) ![b 0]
      (fun _ => c) := by
    convert hb using 1
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  exact ⟨b 0, hb', order_eq_neg_log hb' hc⟩

/-- **The Gauss element of Step 1** (Volume 10, Worked example 20.4.6). For a large `κ` and a radius `0 < c < 1` with `ϑ = -log c` irrational, there is a Gauss element `u` of radius `c` over `K(a)` with `0 < u.order` and `u.order` irrational, the hypotheses of the levels. -/
theorem exists_isGaussTuple_irrational (hκ : IsLarge k κ) (y a : HahnSeries ℝ κ) {c : ℝ≥0}
    (hc : 0 < c) (hc1 : c < 1) (hθ : Irrational (-Real.log c)) :
    ∃ u : HahnSeries ℝ κ,
      IsGaussTuple (adjoinTuple (IntermediateField.adjoin k {x κ, y}) ![a]) ![u] (fun _ => c) ∧
        0 < u.order ∧ Irrational u.order := by
  obtain ⟨u, hu, hord⟩ := exists_isGaussTuple_adjoin hκ y a hc
  refine ⟨u, hu, ?_, hord ▸ hθ⟩
  rw [hord, neg_pos]
  exact Real.log_neg (NNReal.coe_pos.2 hc) (by exact_mod_cast hc1)

/-- **The invariants of `K(u)`** (Volume 10, Worked example 20.4.6, Step 1, by Lemma 20.2.9(a)). Let `y` have rational exponents and coefficients in `k` and be transcendental over `k[x]`, so that `K = k(x, y)` has `rr(K) = 1`, `s(K) = 0` and `cork(K) = 1`. If `u` is a Gauss element over `K(a)` of irrational order, then `rr(K(u)) = 2`, `s(K(u)) = 0` and `cork(K(u)) = 1`: a Gauss element over `K(a)` is one over `K`, and no positive power of `|u|` is an absolute value of `K`, since `|K^×| ⊆ e^ℚ`. -/
theorem ratRank_residueTrdeg_corank_adjoinOne {y a u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hy : y ∈ ratSeries k κ)
    (hxy : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x κ)) y)
    (hu : IsGaussTuple (adjoinTuple (IntermediateField.adjoin k {x κ, y}) ![a]) ![u] fun _ => c)
    (hθ : Irrational u.order) :
    ratRank (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) = 2 ∧
      residueTrdeg (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) = 0 ∧
        corank (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) = 1 := by
  classical
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [order_zero] at hθ
    exact hθ ⟨0, Rat.cast_zero⟩
  have hG := isGaussTuple_unit hu
  have hpos : 0 < absVal u := by
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hu0)
  obtain ⟨hr, hs, hcork⟩ :
      ratRank (IntermediateField.adjoin k {x κ, y}) = 1 ∧
        residueTrdeg (IntermediateField.adjoin k {x κ, y}) = 0 ∧
          corank (IntermediateField.adjoin k {x κ, y}) = 1 :=
    corank_adjoin_pair hy hxy
  have hS : ({x κ, y} : Set (HahnSeries ℝ κ)) ⊆ ratSeries k κ :=
    Set.insert_subset_iff.2 ⟨x_mem_ratSeries, Set.singleton_subset_iff.2 hy⟩
  have hno : ∀ m : ℕ, 0 < m → ∀ z ∈ IntermediateField.adjoin k {x κ, y},
      absVal z ≠ absVal u ^ m := by
    intro m hm z hz h
    obtain ⟨a', ha', b', hb', rfl⟩ := exists_eq_div_of_mem_adjoin hS hz
    have hz0 : a' / b' ≠ 0 := by
      rintro h0
      rw [h0, map_zero] at h
      exact (pow_pos hpos m).ne' h.symm
    obtain ⟨q, hq⟩ := order_div_mem_range ha' hb' hz0
    rw [← map_pow, Singularity.CorankOne.absVal_eq_iff, ← order_eq_orderTop_of_ne_zero hz0,
      ← order_eq_orderTop_of_ne_zero (pow_ne_zero m hu0), WithTop.coe_inj, order_pow, ← hq,
      nsmul_eq_mul] at h
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    refine hθ ⟨q / m, ?_⟩
    rw [Rat.cast_div, Rat.cast_natCast, h]
    field_simp
  have hfg : (IntermediateField.adjoin k {x κ, y}).FG := ⟨{x κ, y}, by simp⟩
  obtain ⟨h1, h2⟩ := hG.ratRank_residueTrdeg_adjoinOne_of_forall hpos hno
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hr, one_add_one_eq_two]
  · rw [h2, hs]
  · rw [hG.corank_adjoinOne hpos hfg, hcork]

/-- **The invariants of `K(u)` at the corank one point** (Volume 10, Worked example 20.4.6, Step 1). For the point `y = ∑_m t^{q_m}` of Example 18.3.9 and a Gauss element `u` over `K(a)` of irrational order, `rr(K(u)) = 2`, `s(K(u)) = 0` and `cork(K(u)) = 1`. -/
theorem ratRank_residueTrdeg_corank_adjoinOne_tail {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ)
    (hprime : ∀ m, (ℓ m).Prime) {a u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : IsGaussTuple
      (adjoinTuple (IntermediateField.adjoin k {x κ, tail κ (expo_strictMono hℓ hprime) 0}) ![a])
      ![u] fun _ => c)
    (hθ : Irrational u.order) :
    ratRank (adjoinOne (IntermediateField.adjoin k {x κ, tail κ (expo_strictMono hℓ hprime) 0}) u) =
        2 ∧
      residueTrdeg
          (adjoinOne (IntermediateField.adjoin k {x κ, tail κ (expo_strictMono hℓ hprime) 0}) u) =
        0 ∧
        corank
            (adjoinOne (IntermediateField.adjoin k {x κ, tail κ (expo_strictMono hℓ hprime) 0}) u) =
          1 :=
  ratRank_residueTrdeg_corank_adjoinOne (tail_mem_ratSeries hℓ hprime) (transcendental_tail hℓ hprime)
    hu hθ

section Radius

variable [IsAlgClosed κ] {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)
  (hchar : ∀ m, (ℓ m : k) ≠ 0) {a : HahnSeries ℝ κ}
  {α : adjoinTuple (IntermediateField.adjoin k {x κ, tail κ (expo_strictMono hℓ hprime) 0})
      (Fin.elim0 : Fin 0 → HahnSeries ℝ κ) →ₐ[k]
    PowerSeries (adjoinTuple (IntermediateField.adjoin k {x κ, tail κ (expo_strictMono hℓ hprime) 0})
      (Fin.elim0 : Fin 0 → HahnSeries ℝ κ))}
  {cap γ : ℝ≥0}
include hchar

/-- **`c ≠ r(α)`** (Volume 10, Worked example 20.4.6, Step 1). For the tuple of Example 21.2.3 at the corank one point, a radius `c` with `ϑ = -log c` irrational is not the radius `r(α) = |x|` of the coordinate translation. -/
theorem coe_ne_radius
    (hα : IsCoordinateTranslation (datum k (tail κ (expo_strictMono hℓ hprime) 0) a α cap γ).field
      (chart k (tail κ (expo_strictMono hℓ hprime) 0)) (Sum.inr (Sum.inl (0 : Fin 1))) α)
    {c : ℝ≥0} (hc : Irrational (-Real.log c)) : (c : ENNReal) ≠ hα.radius := by
  have hr : hα.radius = (absVal (x κ) : ENNReal) :=
    radius_eq_absVal_x hℓ hprime hchar (adjoinTuple_of_isEmpty (ι := Fin 0) _ Fin.elim0) hα
  exact fun h => ne_absVal_x hc (ENNReal.coe_inj.1 (h.trans hr))

end Radius

end Singularity.Charts.CorankOneSolution
