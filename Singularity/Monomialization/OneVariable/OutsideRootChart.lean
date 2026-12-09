/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.OutsideRootState

/-!
# The chart of the `p`-th root example

Example 16.5.4 of Volume 10 of the handbook, the chart. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)` for a subfield `k` of `κ`, `f ∈ Ω` of order `m ≥ 1` with rational exponents and coefficients in `k`, transcendental over `l`, with leading coefficient `f_m`, `U = x^{1/p}(1 + f)`, `ζ = U^p / x` and `ζ_2 = (ζ - 1) / U^{p^2 m}`. Then the ring `R = k[U, ζ_2]_{(U, ζ_2 - f_m^p)}`, with monomial coordinate `U` and non-monomial coordinate `ζ_2 - f_m^p`, is a monomial chart of `l(U)`:

* `k(U, ζ_2 - f_m^p) = k(x, U) = l(U)`, since `ζ_2` is built from `x` and `U`, and `x = U^p (1 + U^{p^2 m} ζ_2)^{-1}`;
* `|U| < 1`, and `|ζ_2 - f_m^p| < 1` since the residue of `ζ_2` is `f_m^p`;
* `U` is transcendental over `k`, and `ζ_2 - f_m^p` over `k(U)`, since `ζ - 1 = U^{p^2 m} ζ_2` is (`OneVariable/OutsideRootState.lean`);
* `l(U)` lies in `k(x, U)`, whose elements are quotients of series with rational exponents and coefficients in `k`, so its rational rank is `1` and its residue field is `k`, and `1 + 1 + 0 = 2`.

## Main results

* `transcendental_ground_rootExample`: `U` is transcendental over `k`.
* `transcendental_secondCoord_rootExample`: `ζ_2 - f_m^p` is transcendental over `k[U]`.
* `adjoin_secondCoord_rootExample`: `k(U, ζ_2 - f_m^p) = l(U)`.
* `isMonomialChart_secondCoord_rootExample`: `R` is a monomial chart of `l(U)`.

## Choices

As in `OneVariable/RootExampleState.lean`, `k` is any subfield of `κ` and `f` is any series of positive integer order in `ratSeries k κ`, transcendental over `l`. The chart is `CorankOnePoint.pointChart k U (ζ_2 - f_m^p)`, the chart `(k[z, y]_{(z, y)}; z; y; )` at the point `(U, ζ_2 - f_m^p)`, as in Example 20.1.10(1).

## Related files

The monomial denominators of `C` over `k[x, U]`, condition (iv) of Definition 15.2.1 with `β = U`, and the factorization `U^p - x = β' r` with `β' = U^{p + p^2 m}` and `r` a unit of `R` are in `OneVariable/OutsideRootResolving.lean`.
-/

open NNReal HahnSeries

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Charts/Examples/CorankOne.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {p : ℕ} {x U f : HahnSeries ℝ κ}

/-- Example 16.5.4 of Volume 10: `U` is transcendental over `k`. -/
theorem transcendental_ground_rootExample [Fact p.Prime] [CharP κ p] (hx : x = single 1 1)
    (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f))
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    Transcendental k U :=
  algebraicIndependent_unique_type_iff.1
    (AlgebraicIndependent.option_iff.1 (algebraicIndependent_rootExample hx hU hft)).1

/-- Example 16.5.4 of Volume 10: the leading coefficient `f_m` of `f` lies in `k` when `f` has coefficients in `k`. -/
theorem leadingCoeff_mem_range_of_mem_ratSeries (hfk : f ∈ ratSeries k κ) :
    f.leadingCoeff ∈ (algebraMap k κ).range := by
  rw [leadingCoeff_eq]
  exact (hfk _).1

/-- Example 16.5.4 of Volume 10: `ζ_2 - f_m^p` is transcendental over `k[U]`, since `ζ - 1 = U^{p^2 m} ζ_2` is transcendental over `k(U)`. -/
theorem transcendental_secondCoord_rootExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (hf : 0 < f.order)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) (N : ℕ)
    {c : k} :
    Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => U))
      ((U ^ p / x - 1) / U ^ N - algebraMap k (HahnSeries ℝ κ) c) := by
  have hU0 : U ≠ 0 := (Valuation.ne_zero_iff absVal).1 (by
    rw [absVal_rootExample hU hf]
    exact (Valuation.ne_zero_iff _).2 (single_ne_zero one_ne_zero))
  rw [← IntermediateField.transcendental_adjoin_iff]
  intro hy
  refine transcendental_div_sub_one_rootExample hx hU hf hft ?_
  have hUa : IsAlgebraic (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) U) U :=
    isAlgebraic_algebraMap (⟨U, mem_adjoinOne_self⟩ :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) U)
  rw [adjoinOne_bot_eq_adjoin_range, Set.range_const] at hUa ⊢
  rw [Set.range_const] at hy
  have hc : IsAlgebraic (IntermediateField.adjoin k {U}) (algebraMap k (HahnSeries ℝ κ) c) := by
    rw [IsScalarTower.algebraMap_apply k (IntermediateField.adjoin k {U})]
    exact isAlgebraic_algebraMap _
  have h := (hUa.pow N).mul (hy.add hc)
  rwa [sub_add_cancel, mul_div_cancel₀ _ (pow_ne_zero N hU0)] at h

/-- Example 16.5.4 of Volume 10: `k(U, ζ_2 - f_m^p) = k(x, U) = l(U)`, since `x = U^p (1 + U^N ζ_2)^{-1}`. -/
theorem adjoin_secondCoord_rootExample (hx : x = single 1 1) (hU0 : U ≠ 0) (N : ℕ) (c : k) :
    IntermediateField.adjoin k {U, (U ^ p / x - 1) / U ^ N - algebraMap k (HahnSeries ℝ κ) c} =
      adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U := by
  set M := IntermediateField.adjoin k
    {U, (U ^ p / x - 1) / U ^ N - algebraMap k (HahnSeries ℝ κ) c}
  set l := adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hxl : x ∈ l := le_adjoinOne _ U mem_adjoinOne_self
  have hUl : U ∈ l := mem_adjoinOne_self
  have hUM : U ∈ M := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hyM : (U ^ p / x - 1) / U ^ N - algebraMap k (HahnSeries ℝ κ) c ∈ M :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2
    ⟨hUl, Set.singleton_subset_iff.2 (sub_mem (div_mem (sub_mem (div_mem (pow_mem hUl p) hxl)
      (one_mem _)) (pow_mem hUl N)) (IntermediateField.algebraMap_mem _ c))⟩)) ?_
  have hζM : (U ^ p / x - 1) / U ^ N ∈ M := by
    simpa using add_mem hyM (IntermediateField.algebraMap_mem M c)
  have hxM : x ∈ M := by
    rw [(eq_pow_mul_inv_of_secondCoord (p := p) (N := N) hx0 hU0 rfl).1]
    exact mul_mem (pow_mem hUM p) (inv_mem (add_mem (one_mem _) (mul_mem (pow_mem hUM N) hζM)))
  exact adjoinOne_le (adjoinOne_le bot_le hxM) hUM

/-- **Example 16.5.4 of Volume 10, the chart.** For `x = t`, `U = x^{1/p}(1 + f)` with `f` of order `m ≥ 1`, rational exponents and coefficients in `k`, transcendental over `l = k(x)`, and leading coefficient `f_m`, and `ζ_2 = (U^p / x - 1) / U^{p^2 m}`, the ring `R = k[U, ζ_2]_{(U, ζ_2 - f_m^p)}` with monomial coordinate `U` and non-monomial coordinate `ζ_2 - f_m^p` is a monomial chart of `l(U)`. -/
theorem isMonomialChart_secondCoord_rootExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (m : ℕ)
    (hm : f.order = m) (hm0 : 0 < m) (hfk : f ∈ ratSeries k κ)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    IsMonomialChart (adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U)
      (pointChart k U ((U ^ p / x - 1) / U ^ (p ^ 2 * m) - HahnSeries.C (f.leadingCoeff ^ p))) := by
  have hf : 0 < f.order := by
    rw [hm]
    exact_mod_cast hm0
  obtain ⟨a, ha⟩ := leadingCoeff_mem_range_of_mem_ratSeries hfk
  have hC : HahnSeries.C (f.leadingCoeff ^ p) = algebraMap k (HahnSeries ℝ κ) (a ^ p) := by
    rw [HahnSeries.algebraMap_apply, map_pow (algebraMap k κ), ha]
  have hs0 : single ((p : ℝ)⁻¹) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  have hU0 : U ≠ 0 := (Valuation.ne_zero_iff absVal).1 (by
    rw [absVal_rootExample hU hf]
    exact (Valuation.ne_zero_iff _).2 hs0)
  have hUo : 0 < U.order := by
    rw [order_eq_of_absVal_eq hU0 hs0 (absVal_rootExample hU hf), order_single one_ne_zero]
    exact inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  have hS : ({x, U} : Set (HahnSeries ℝ κ)) ⊆ ratSeries k κ := Set.insert_subset_iff.2
    ⟨hx ▸ x_mem_ratSeries, Set.singleton_subset_iff.2 (mem_ratSeries_rootExample hU hfk)⟩
  have hl := adjoin_secondCoord_rootExample (p := p) hx hU0 (p ^ 2 * m) (a ^ p)
  have hle : adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U ≤
      IntermediateField.adjoin k {x, U} :=
    adjoinOne_le_adjoin_rootExample x U
  have hy1 : absVal ((U ^ p / x - 1) / U ^ (p ^ 2 * m) - HahnSeries.C (f.leadingCoeff ^ p)) <
      1 := by
    rw [← residue_secondCoord hx hU m hm hm0]
    exact absVal_sub_C_residue_lt_one (absVal_secondCoord hx hU m hm hm0).le
  rw [hC] at hy1 ⊢
  rw [← hl] at hle ⊢
  exact isMonomialChart_pointChart hS
    (hle (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)))
    (hle (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))) hUo hy1
    (transcendental_ground_rootExample hx hU hft)
    (transcendental_secondCoord_rootExample hx hU hf hft _)

end Singularity.Monomialization
