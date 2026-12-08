/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.CorankOne
import Singularity.Monomialization.Chart.Monomial
import Singularity.Valuation.GroundFieldTrdeg

/-!
# The chart at the corank one point

Example 20.1.10(1) of Volume 10 of the handbook, the first part of the worked example 20.4.6. Let `ℓ_0 < ℓ_1 < ⋯` be primes, `q_m = 1 - 1/ℓ_m`, and in `Ω = κ((t^ℝ))` let `x = t` and `y = ∑_m t^{q_m}`, the point of Example 18.3.9 (`Singularity.CorankOne.tail`). Let `L = k(x, y)`. Then the chart `C = (k[x, y]_{(x, y)}; x; y; )`, with one monomial coordinate `x`, one non-monomial coordinate `y` and no residue coordinates, is a monomial chart of `L` (`isMonomialChart_corankOne`).

The proof follows the book. The point `y` is transcendental over `k(x)` by Example 18.3.9(1) (`Singularity.CorankOne.eval₂_ne_zero`), so `trdeg_k L = 2`. Every element of `k[x, y]` is `c + g x + h y` with `c ∈ k` and `g, h ∈ k[x, y]`, so an element of `R = k[x, y]_{(x, y)}` of absolute value less than `1` lies in the ideal `(x, y)` of `R`, which is (C1). The field `L` lies, up to fractions, in the series with rational exponents and coefficients in `k` (`ratSeries`). So the values of `L` lie in `e^ℚ`, which gives `rr(L) = 1` and (C2), and the residues of `L` lie in `k`, which gives `s(L) = 0` and (C3).

The general statement `isMonomialChart_chart` takes any `y` of positive order with rational exponents and coefficients in `k` that is transcendental over `k[x]`.

## Main definitions

* `ratSeries k κ`: the series with rational exponents and all coefficients in `k`.
* `chart k y`: the chart `(k[x, y]_{(x, y)}; x; y; )`.

## Main results

* `isMonomialChart_chart`: `(k[x, y]_{(x, y)}; x; y; )` is a monomial chart of `k(x, y)` for such a `y`.
* `transcendental_tail`: the point `y` of Example 18.3.9 is transcendental over `k[x]`.
* `isMonomialChart_corankOne`: Example 20.1.10(1).
-/

open Polynomial HahnSeries

universe u

namespace Singularity.Charts.CorankOnePoint

open Monomialization CorankOne

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

open scoped RatFunc in
/-- The embedding of `k(x)` in `Ω` sends a polynomial `p` to `p(t)`. -/
theorem embed_algebraMap (p : k[X]) : embed κ (algebraMap k[X] (RatFunc k) p) =
    p.eval₂ (HahnSeries.C.comp (algebraMap k κ)) (single (1 : ℝ) (1 : κ)) := by
  refine RingHom.congr_fun (f := (embed κ).comp (algebraMap k[X] (RatFunc k)))
    (g := eval₂RingHom (HahnSeries.C.comp (algebraMap k κ)) (single (1 : ℝ) (1 : κ)))
    (Polynomial.ringHom_ext (fun c => ?_) ?_) p
  all_goals
    simp only [RingHom.comp_apply, embed]
    rw [← div_one (algebraMap k[X] (RatFunc k) _), ← map_one (algebraMap k[X] (RatFunc k))]
    erw [RatFunc.map_apply_div]
    rw [map_one, map_one, div_one,
      ← IsScalarTower.algebraMap_apply κ[X] (RatFunc κ) (LaurentSeries κ)]
  all_goals first
    | exact fun _ hp =>
        mem_nonZeroDivisors_of_ne_zero (Polynomial.map_ne_zero (nonZeroDivisors.ne_zero hp))
    | simp [Polynomial.algebraMap_hahnSeries_apply, embDomainRingHom]

/- The `k`-algebra structure on `Ω` coming from `k → κ`, the one of `Chart`, rather than the one through power series. -/
attribute [local instance 2000] HahnSeries.instAlgebra

section RatSeries

variable (k κ) in
/-- The series of `Ω` with rational exponents and all coefficients in `k`, a `k`-subalgebra of `Ω`. -/
def ratSeries : Subalgebra k (HahnSeries ℝ κ) where
  carrier := {f | ∀ r, f.coeff r ∈ (algebraMap k κ).range ∧
    (f.coeff r ≠ 0 → r ∈ Set.range ((↑) : ℚ → ℝ))}
  mul_mem' {a b} ha hb r := by
    rw [HahnSeries.coeff_mul]
    refine ⟨Subring.sum_mem _ fun ij _ => Subring.mul_mem _ (ha _).1 (hb _).1, fun h => ?_⟩
    obtain ⟨ij, hij, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨q₁, h₁⟩ := (ha ij.1).2 (left_ne_zero_of_mul h0)
    obtain ⟨q₂, h₂⟩ := (hb ij.2).2 (right_ne_zero_of_mul h0)
    exact ⟨q₁ + q₂, by rw [Rat.cast_add, h₁, h₂, (Finset.mem_antidiagonal.1 hij).2.2]⟩
  add_mem' {a b} ha hb r := by
    rw [HahnSeries.coeff_add]
    refine ⟨Subring.add_mem _ (ha r).1 (hb r).1, fun h => ?_⟩
    by_cases h' : a.coeff r = 0
    · rw [h', zero_add] at h
      exact (hb r).2 h
    · exact (ha r).2 h'
  algebraMap_mem' c r := by
    rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs with h
    · exact ⟨⟨c, rfl⟩, fun _ => ⟨0, by rw [h, Rat.cast_zero]⟩⟩
    · exact ⟨Subring.zero_mem _, fun h' => absurd rfl h'⟩

/-- The monomial `t^q c`, for `q` rational and `c ∈ k`, has rational exponents and coefficients in `k`. -/
theorem single_mem_ratSeries (q : ℚ) (c : k) :
    single (q : ℝ) (algebraMap k κ c) ∈ ratSeries k κ := fun r => by
  rw [HahnSeries.coeff_single]
  split_ifs with h
  · exact ⟨⟨c, rfl⟩, fun _ => ⟨q, h.symm⟩⟩
  · exact ⟨Subring.zero_mem _, fun h' => absurd rfl h'⟩

/-- The coordinate `x = t` has rational exponents and coefficients in `k`. -/
theorem x_mem_ratSeries : single (1 : ℝ) (1 : κ) ∈ ratSeries k κ := by
  simpa using single_mem_ratSeries (k := k) (κ := κ) 1 1

/-- A non-zero series with rational exponents has rational order. -/
theorem order_mem_range {a : HahnSeries ℝ κ} (ha : a ∈ ratSeries k κ) (ha0 : a ≠ 0) :
    a.order ∈ Set.range ((↑) : ℚ → ℝ) :=
  (ha _).2 fun h => ha0 (coeff_order_eq_zero.1 h)

/-- A non-zero quotient `a / b` of series with rational exponents has rational order. -/
theorem order_div_mem_range {a b : HahnSeries ℝ κ} (ha : a ∈ ratSeries k κ)
    (hb : b ∈ ratSeries k κ) (hf : a / b ≠ 0) : (a / b).order ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hf
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hf
  have h := order_mul hf hb0
  rw [div_mul_cancel₀ a hb0] at h
  obtain ⟨q₁, h₁⟩ := order_mem_range ha ha0
  obtain ⟨q₂, h₂⟩ := order_mem_range hb hb0
  exact ⟨q₁ - q₂, by rw [Rat.cast_sub, h₁, h₂, h]; ring⟩

/-- A quotient `a / b` of series with rational exponents and coefficients in `k`, with `|a / b| ≤ 1`, has its residue in `k`. -/
theorem residue_div_mem_range {a b : HahnSeries ℝ κ} (ha : a ∈ ratSeries k κ)
    (hb : b ∈ ratSeries k κ) (hf : absVal (a / b) ≤ 1) :
    residue (a / b) ∈ (algebraMap k κ).range := by
  by_cases hf0 : a / b = 0
  · rw [hf0, residue, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hf0
  rcases (Charts.order_nonneg_of_absVal_le_one hf0 hf).lt_or_eq with hpos | hzero
  · rw [residue, coeff_eq_zero_of_lt_order hpos]
    exact Subring.zero_mem _
  · have h := coeff_mul_order_add_order (a / b) b
    rw [div_mul_cancel₀ a hb0, ← order_mul hf0 hb0, div_mul_cancel₀ a hb0, leadingCoeff_eq,
      leadingCoeff_eq, ← hzero] at h
    obtain ⟨c₁, hc₁⟩ := (ha a.order).1
    obtain ⟨c₂, hc₂⟩ := (hb b.order).1
    have hc : b.coeff b.order ≠ 0 := fun h => hb0 (coeff_order_eq_zero.1 h)
    exact ⟨c₁ / c₂, by rw [map_div₀, hc₁, hc₂, h, mul_div_cancel_right₀ _ hc, residue]⟩

end RatSeries

section Chart

/-- The coordinate `x = t` has order `1`. -/
theorem order_x : (single (1 : ℝ) (1 : κ)).order = 1 :=
  order_single one_ne_zero

/-- The coordinate `x = t` has `|x| = e^{-1} < 1`. -/
theorem absVal_x_lt_one : absVal (single (1 : ℝ) (1 : κ)) < 1 :=
  absVal_lt_one_of_order_pos (by rw [order_x]; exact one_pos)

/-- Every element of `k[x, y]` is `c + (g x + h y)` with `c ∈ k` and `g, h ∈ k[x, y]`. -/
theorem exists_eq_add_of_mem {y a : HahnSeries ℝ κ}
    (ha : a ∈ Algebra.adjoin k {single (1 : ℝ) (1 : κ), y}) :
    ∃ c : k, ∃ g ∈ Algebra.adjoin k {single (1 : ℝ) (1 : κ), y},
      ∃ h ∈ Algebra.adjoin k {single (1 : ℝ) (1 : κ), y},
        a = algebraMap k _ c + (g * single (1 : ℝ) (1 : κ) + h * y) := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl
    · exact ⟨0, 1, Subalgebra.one_mem _, 0, Subalgebra.zero_mem _, by simp⟩
    · exact ⟨0, 0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, by simp⟩
  | algebraMap c => exact ⟨c, 0, Subalgebra.zero_mem _, 0, Subalgebra.zero_mem _, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨c, g, hg, h, hh, rfl⟩ := iha
    obtain ⟨c', g', hg', h', hh', rfl⟩ := ihb
    exact ⟨c + c', g + g', Subalgebra.add_mem _ hg hg', h + h', Subalgebra.add_mem _ hh hh',
      by rw [map_add]; ring⟩
  | mul a b _ hb iha ihb =>
    obtain ⟨c, g, hg, h, hh, rfl⟩ := iha
    obtain ⟨c', g', hg', h', hh', hb'⟩ := ihb
    refine ⟨c * c', algebraMap k _ c * g' + g * b,
      Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hg')
        (Subalgebra.mul_mem _ hg hb), algebraMap k _ c * h' + h * b,
      Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hh')
        (Subalgebra.mul_mem _ hh hb), ?_⟩
    rw [map_mul]
    linear_combination (algebraMap k (HahnSeries ℝ κ) c) * hb'

/-- If `|y| ≤ 1`, then `|a| ≤ 1` on `k[x, y]`. -/
theorem absVal_le_one_of_mem {y a : HahnSeries ℝ κ} (hy : absVal y ≤ 1)
    (ha : a ∈ Algebra.adjoin k {single (1 : ℝ) (1 : κ), y}) : absVal a ≤ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl
    · exact absVal_x_lt_one.le
    · exact hy
  | algebraMap c =>
    rw [HahnSeries.algebraMap_apply]
    exact absVal_C_le_one _
  | add a b _ _ ha hb => exact absVal.map_add_le ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_le_one' ha hb

/-- `trdeg_k k(x, y) = 2` when `x` is transcendental over `k` and `y` over `k[x]`. -/
theorem trdeg_adjoin_pair {x y : HahnSeries ℝ κ} (hx : Transcendental k x)
    (hy : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x)) y) :
    Algebra.trdeg k (IntermediateField.adjoin k {x, y}) = 2 := by
  have hv : AlgebraicIndependent k fun o : Option Unit => o.elim y fun _ => x :=
    AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 hx, hy⟩
  have hr : Set.range (fun o : Option Unit => o.elim y fun _ => x) = {x, y} := by
    ext f
    simp only [Set.mem_range, Option.exists, Option.elim_none, Option.elim_some, exists_const,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl
  have h := (isTranscendenceBasis_adjoinRangeElem hv).lift_cardinalMk_eq_trdeg
  rw [hr] at h
  simp at h
  rw [← h]

variable (k) in
/-- The chart `(k[x, y]_{(x, y)}; x; y; )` of Example 20.1.10(1), with `x = t`, one monomial coordinate `x`, one non-monomial coordinate `y` and no residue coordinates. -/
noncomputable def chart (y : HahnSeries ℝ κ) : Chart k κ :=
  ⟨Algebra.adjoin k {single (1 : ℝ) (1 : κ), y}, 1, 1, 0, fun _ => single (1 : ℝ) (1 : κ),
    fun _ => y, Fin.elim0⟩

/-- Example 20.1.10(1) for a general point `y`: if `y` has positive order, rational exponents and coefficients in `k`, and `x = t` and `y` are algebraically independent over `k`, then `(k[x, y]_{(x, y)}; x; y; )` is a monomial chart of `k(x, y)`. -/
theorem isMonomialChart_chart {y : HahnSeries ℝ κ} (hy : y ∈ ratSeries k κ) (hy0 : 0 < y.order)
    (hx : Transcendental k (single (1 : ℝ) (1 : κ)))
    (hxy : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ))) y) :
    IsMonomialChart (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y}) (chart k y) := by
  set x : HahnSeries ℝ κ := single (1 : ℝ) (1 : κ) with hxdef
  set L := IntermediateField.adjoin k {x, y}
  set A := Algebra.adjoin k {x, y}
  have hx0 : x ≠ 0 := single_ne_zero one_ne_zero
  have hy1 : absVal y < 1 := absVal_lt_one_of_order_pos hy0
  have hAS : ∀ a ∈ A, a ∈ ratSeries k κ := fun a ha =>
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨x_mem_ratSeries, Set.singleton_subset_iff.2 hy⟩) ha
  have hA1 : ∀ a ∈ A, absVal a ≤ 1 := fun a ha => absVal_le_one_of_mem hy1.le ha
  have hR1 : ∀ f ∈ (chart k y).ring, absVal f ≤ 1 := fun f hf =>
    absVal_le_one_of_mem_localRing hA1 hf
  have hAL : ∀ a ∈ A, a ∈ L := fun a ha => IntermediateField.algebra_adjoin_le_adjoin k _ ha
  have hdiv : ∀ f ∈ L, ∃ a ∈ A, ∃ b ∈ A, f = a / b := fun f hf =>
    IntermediateField.mem_adjoin_iff_div.1 hf
  have hring : ∀ a ∈ A, a ∈ (chart k y).ring := fun a ha => mem_localRing_of_mem ha
  have hxA : x ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hyA : y ∈ A := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hmodel : IsAffineModelIn L A := by
    refine ⟨?_, hAL, fun f hf => ?_, hA1⟩
    · classical
      exact ⟨{x, y}, by simp [A]⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := hdiv f hf
      by_cases hb0 : b = 0
      · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [hb0]⟩
      · exact ⟨a, ha, b, hb, hb0, rfl⟩
  have hspan : Submodule.span ℚ {r : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = r} = ℚ ∙ (1 : ℝ) := by
    refine le_antisymm (Submodule.span_le.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.subset_span ⟨x, hAL x hxA, hx0, order_x⟩))
    rintro _ ⟨f, hf, hf0, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hdiv f hf
    obtain ⟨q, hq⟩ := order_div_mem_range (hAS a ha) (hAS b hb) hf0
    exact Submodule.mem_span_singleton.2 ⟨q, by rw [← hq, Rat.smul_def, mul_one]⟩
  have hres : IntermediateField.adjoin k (residueSet L) = ⊥ := by
    refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨f, ⟨hf, hf1⟩, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hdiv f hf
    obtain ⟨c, hc⟩ := residue_div_mem_range (hAS a ha) (hAS b hb) hf1
    exact IntermediateField.mem_bot.2 ⟨c, hc⟩
  have : Unique (Fin (chart k y).r) := inferInstanceAs (Unique (Fin 1))
  have : IsEmpty (Fin (chart k y).s) := inferInstanceAs (IsEmpty (Fin 0))
  exact
    { model := hmodel
      z_mem := fun _ => hring x hxA
      y_mem := fun _ => hring y hyA
      w_mem := fun l => l.elim0
      z_ne_zero := fun _ => hx0
      absVal_z_lt_one := fun _ => absVal_x_lt_one
      absVal_y_lt_one := fun _ => hy1
      maximalIdeal := fun f hf => by
        constructor
        · intro hf1
          obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
          have ha1 : absVal a < 1 := by rwa [map_div₀, hs1, div_one] at hf1
          obtain ⟨c, g, hg, h, hh, rfl⟩ := exists_eq_add_of_mem ha
          have hgh : absVal (g * x + h * y) < 1 := by
            refine absVal.map_add_lt ?_ ?_
            · rw [map_mul]
              exact (mul_le_of_le_one_left zero_le (hA1 g hg)).trans_lt absVal_x_lt_one
            · rw [map_mul]
              exact (mul_le_of_le_one_left zero_le (hA1 h hh)).trans_lt hy1
          have hc : algebraMap k (HahnSeries ℝ κ) c = 0 := by
            by_contra hc
            have hc1 : absVal (algebraMap k (HahnSeries ℝ κ) c) = 1 := by
              rw [HahnSeries.algebraMap_apply] at hc ⊢
              exact absVal_C fun h => hc (by rw [h, map_zero])
            have h2 := absVal.map_add_eq_of_lt_left (hgh.trans_eq hc1.symm)
            rw [h2, hc1] at ha1
            exact lt_irrefl _ ha1
          refine ⟨fun _ => g / s, fun _ => h / s, fun _ => ⟨g, hg, s, hs, hs1, rfl⟩,
            fun _ => ⟨h, hh, s, hs, hs1, rfl⟩, ?_⟩
          show _ = ∑ _i : Fin 1, g / s * x + ∑ _j : Fin 1, h / s * y
          rw [Fin.sum_univ_one, Fin.sum_univ_one, hc, zero_add]
          ring
        · rintro ⟨g, h, hg, hh, rfl⟩
          change absVal (∑ i : Fin 1, g i * x + ∑ j : Fin 1, h j * y) < 1
          rw [Fin.sum_univ_one, Fin.sum_univ_one]
          refine absVal.map_add_lt ?_ ?_
          · rw [map_mul]
            exact (mul_le_of_le_one_left zero_le (hR1 _ (hg _))).trans_lt absVal_x_lt_one
          · rw [map_mul]
            exact (mul_le_of_le_one_left zero_le (hR1 _ (hh _))).trans_lt hy1
      residue_algebraicIndependent := algebraicIndependent_empty_type
      residue_isSeparable := fun f hf => by
        obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
        obtain ⟨c, hc⟩ := residue_div_mem_range (hAS a ha) (hAS s hs)
          (hR1 _ ⟨a, ha, s, hs, hs1, rfl⟩)
        rw [← hc, IsScalarTower.algebraMap_apply k
          (IntermediateField.adjoin k (Set.range fun l => residue ((chart k y).w l))) κ]
        exact isSeparable_algebraMap _
      card_eq_trdeg := by
        change ((1 + 1 + 0 : ℕ) : Cardinal) = _
        rw [trdeg_adjoin_pair hx hxy]
        norm_num
      order_linearIndependent := linearIndependent_unique_iff.2 (by
        change x.order ≠ 0
        rw [order_x]
        exact one_ne_zero)
      r_eq := by
        change ((1 : ℕ) : Cardinal) = ratRank L
        rw [ratRank, hspan, ← Module.finrank_eq_rank, finrank_span_singleton one_ne_zero,
          Nat.cast_one]
      s_eq := by
        change ((0 : ℕ) : Cardinal) = residueTrdeg L
        rw [residueTrdeg, hres, Nat.cast_zero]
        exact trdeg_eq_zero.symm }

end Chart

section CorankOne

/-- The coordinate `x = t` is transcendental over `k`. -/
theorem transcendental_x : Transcendental k (single (1 : ℝ) (1 : κ)) := by
  rw [transcendental_iff]
  intro p hp
  have h : embed κ (algebraMap k[X] (RatFunc k) p) = 0 := by
    rw [embed_algebraMap]
    exact hp
  rw [map_eq_zero_iff _ (embed (k := k) κ).injective] at h
  exact (map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).1 h

variable {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)
include hℓ hprime

/-- Example 18.3.9(1): the point `y = ∑_m t^{q_m}` is transcendental over `k[x]`. -/
theorem transcendental_tail :
    Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ)))
      (tail κ (expo_strictMono hℓ hprime) 0) := by
  rw [transcendental_iff]
  intro p hp
  have hlift : p.map (algebraMap
      (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ))) (HahnSeries ℝ κ)) ∈
      Polynomial.lifts (embed (k := k) κ) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    rw [coeff_map]
    have hS : Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ)) =
        (aeval (single (1 : ℝ) (1 : κ))).range := by
      rw [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval]
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 ((SetLike.ext_iff.1 hS _).1 (p.coeff n).2)
    exact ⟨algebraMap k[X] (RatFunc k) q, by rw [embed_algebraMap]; exact hq⟩
  obtain ⟨P, hP⟩ := (mem_lifts _).1 hlift
  by_contra hp0
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hP
    exact hp0 ((Polynomial.map_eq_zero_iff Subtype.val_injective).1 hP.symm)
  refine eval₂_ne_zero (κ := κ) hℓ hprime hP0 ?_
  rw [← eval_map, hP, eval_map, ← aeval_def]
  exact hp

/-- The point `y = ∑_m t^{q_m}` has rational exponents and coefficients in `k`. -/
theorem tail_mem_ratSeries : tail κ (expo_strictMono hℓ hprime) 0 ∈ ratSeries k κ := fun r => by
  rw [coeff_tail]
  by_cases hr : r ∈ expo ℓ '' Set.Ici 0
  · rw [Set.indicator_of_mem hr, Pi.one_apply]
    obtain ⟨m, -, rfl⟩ := hr
    exact ⟨Subring.one_mem _, fun _ => ⟨1 - (ℓ m : ℚ)⁻¹, by norm_num [expo]⟩⟩
  · rw [Set.indicator_of_notMem hr]
    exact ⟨Subring.zero_mem _, fun h' => absurd rfl h'⟩

/-- **Example 20.1.10(1).** For the point `y = ∑_m t^{q_m}` of Example 18.3.9 and `x = t`, the chart `(k[x, y]_{(x, y)}; x; y; )` is a monomial chart of `L = k(x, y)`, with `r = 1`, `c = 1` and `s = 0`. -/
theorem isMonomialChart_corankOne :
    IsMonomialChart
      (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), tail κ (expo_strictMono hℓ hprime) 0})
      (chart k (tail κ (expo_strictMono hℓ hprime) 0)) := by
  refine isMonomialChart_chart (tail_mem_ratSeries hℓ hprime) ?_ transcendental_x
    (transcendental_tail hℓ hprime)
  rw [order_tail]
  exact sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hprime 0).one_lt))

end CorankOne

end Singularity.Charts.CorankOnePoint
