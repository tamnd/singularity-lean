/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierReduced
import Singularity.Monomialization.OneVariable.OutsideRootChart

/-!
# The chart of the ramified Artin-Schreier example

Example 16.5.5 of Volume 10 of the handbook, step 9, the chart. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)` for a subfield `k` of `κ`, `τ = ∑_{n ≥ 1} x^{-1/p^n}`, `f ∈ Ω` of order `m ≥ 1` with rational exponents and coefficients in `k`, transcendental over `l`, with leading coefficient `f_m`, and `U = xτ + xf`. Put `x' = x / U`, `ζ = U^p / x^{p-1}`, `Z_0 = (1 - x'^{p-1})^{-1}` and `ζ_2 = (ζ - Z_0) / x'^{p(1+m)}`. Then:

* `ζ_2 = ζ^{1+m} (f^p - f) x^{-m} / (1 - x'^{p-1})`, from `ψ(U) = x^p (f^p - f)` of step 8 and `x = x'^p ζ`;
* `|ζ_2| = 1` and the residue of `ζ_2` is `-f_m`, so `|ζ_2 + f_m| < 1`;
* `x'` is transcendental over `k`, and `ζ_2 + f_m` over `k(x')`, since `ζ - Z_0 = x'^{p(1+m)} ζ_2` is (`OneVariable/OutsideArtinSchreierReduced.lean`);
* `k(x', ζ_2 + f_m) = k(x', ζ) = k(x, U) = l(U)`, because `Z_0 ∈ k(x')`;

so the ring `R = k[x', ζ_2]_{(x', ζ_2 + f_m)}`, with monomial coordinate `x'` and corank coordinate `ζ_2 + f_m`, is a monomial chart of `l(U)`. In particular `R` is regular.

## Main results

* `algebraicIndependent_div_artinSchreierExample` and `transcendental_ground_artinSchreierExample`: `ζ` and `x'` are algebraically independent over `k`, so `x'` is transcendental over `k`.
* `secondCoord_artinSchreierExample`: `ζ_2 = ζ^{1+m} (f^p - f) x^{-m} / (1 - x'^{p-1})`.
* `absVal_secondCoord_artinSchreierExample` and `residue_secondCoord_artinSchreierExample`: `|ζ_2| = 1` and `ζ̄_2 = -f_m`.
* `transcendental_secondCoord_artinSchreierExample`: `ζ_2 + c` is transcendental over `k[x']` for every `c ∈ k`.
* `adjoin_secondCoord_artinSchreierExample`: `k(x', ζ_2 + c) = l(U)`.
* `isMonomialChart_secondCoord_artinSchreierExample`: `R` is a monomial chart of `l(U)`.

## Choices

As in `OneVariable/OutsideRootChart.lean`, the chart is `CorankOnePoint.pointChart k x' (ζ_2 + f_m)`, the chart `(k[z, y]_{(z, y)}; z; y; )` at the point `(x', ζ_2 + f_m)`, and `f_m` enters as the constant series `HahnSeries.C f_m`. The exponent of `ζ_2` is written `p (m + 1)`.

## What is not proved

That `ψ(U)` is a monomial of the chart, condition (iv) of Definition 15.2.1 with `β = x'^{p-1}`, the factorization `U^p - x^{p-1} = β' r` with `β' = x'^{p^2 - 1}` and the monomial denominators of the chart over `k[x, U]`, the rest of step 9, are not formalized; the identities behind them are in `OneVariable/OutsideArtinSchreier.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Charts/Examples/CorankOne.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {p : ℕ} {x U f : HahnSeries ℝ κ}

/-- Example 16.5.5 of Volume 10, step 6: `ζ = U^p / x^{p-1}` and `x' = x / U` are algebraically independent over `k`, since they generate `k(x, U)`. -/
theorem algebraicIndependent_div_artinSchreierExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    AlgebraicIndependent k fun o : Option Unit => o.elim (U ^ p / x ^ (p - 1)) fun _ => x / U := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  refine algebraicIndependent_of_adjoin_eq (algebraicIndependent_artinSchreierExample hx hU hft) ?_
  rw [range_optionElim_unit, range_optionElim_unit]
  exact adjoin_div_eq_artinSchreierExample hx0 (ne_zero_artinSchreierExample hx hU hf)

/-- Example 16.5.5 of Volume 10, step 9: `x' = x / U` is transcendental over `k`. -/
theorem transcendental_ground_artinSchreierExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    Transcendental k (x / U) :=
  algebraicIndependent_unique_type_iff.1
    (AlgebraicIndependent.option_iff.1
      (algebraicIndependent_div_artinSchreierExample hx hU hf hft)).1

/-- **Example 16.5.5 of Volume 10, step 9.** For `ζ_2 = (ζ - Z_0) / x'^{p(m+1)}`, `ζ_2 = ζ^{m+1} (f^p - f) x^{-m} / (1 - x'^{p-1})`, from `ψ(U) = x^p (f^p - f)` and `x = x'^p ζ`. -/
theorem secondCoord_artinSchreierExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order)
    (m : ℕ) :
    (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ (p * (m + 1)) =
      (U ^ p / x ^ (p - 1)) ^ (m + 1) * ((f ^ p - f) * single (-(m : ℝ)) 1) /
        (1 - (x / U) ^ (p - 1)) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hp1 := hp.out.one_le
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hU0 := ne_zero_artinSchreierExample hx hU hf
  have h1 := one_sub_pow_ne_zero_artinSchreierExample hx hU hf
  set x' := x / U with hx'
  set ζ := U ^ p / x ^ (p - 1) with hζ
  have hx'0 : x' ≠ 0 := div_ne_zero hx0 hU0
  have hxζ : x = x' ^ p * ζ := (pow_mul_div_eq hx0 hU0).symm
  have hUζ : U = x' ^ (p - 1) * ζ := (pow_sub_one_mul_div_eq hx0 hU0).symm
  have H1 : x ^ p * (f ^ p - f) = (x' ^ p) ^ (p + m) * ζ ^ (p - 1) * (1 - x' ^ (p - 1)) *
      ((ζ - (1 - x' ^ (p - 1))⁻¹) / x' ^ (p * (m + 1))) := by
    rw [← eval_artinSchreierExample hx0 (pow_sub_artinSchreierRoot_eq_inv hx) hU,
      eval_eq_mul_secondCoord hxζ hUζ h1 hx'0 (p * (m + 1)), ← _root_.pow_mul, ← mul_add,
      show p - 1 + (m + 1) = p + m by omega]
  have H4 : x ^ p * x ^ m = (x' ^ p) ^ (p + m) * ζ ^ (p - 1) * ζ ^ (m + 1) := by
    rw [← _root_.pow_add, hxζ, mul_pow, mul_assoc, ← _root_.pow_add, show p - 1 + (m + 1) = p + m by omega]
  have H3 : x ^ m * single (-(m : ℝ)) (1 : κ) = 1 := by
    rw [hx, single_pow, one_pow, single_mul_single, mul_one, nsmul_eq_mul, mul_one,
      add_neg_cancel, single_zero_one]
  rw [eq_div_iff h1]
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero p hx0) (pow_ne_zero m hx0)) ?_
  linear_combination (ζ - (1 - x' ^ (p - 1))⁻¹) / x' ^ (p * (m + 1)) * (1 - x' ^ (p - 1)) * H4 -
    ζ ^ (m + 1) * H1 - x ^ p * ζ ^ (m + 1) * (f ^ p - f) * H3

/-- The element `(f^p - f) t^{-m}` has absolute value `1` when `f ≠ 0` has order `m ≥ 1`. -/
theorem absVal_pow_sub_self_mul_single_neg [Fact p.Prime] (m : ℕ) (hf0 : f ≠ 0)
    (hm : f.order = m) (hm0 : 0 < m) :
    absVal ((f ^ p - f) * single (-(m : ℝ)) (1 : κ)) = 1 := by
  have hf : absVal f < 1 := absVal_lt_one_of_order_pos (by rw [hm]; exact_mod_cast hm0)
  rw [map_mul, absVal_pow_sub_self hf, ← map_mul, absVal_mul_single_neg m hf0 hm]

/-- The residue of `(f^p - f) t^{-m}` is `-f_m` when `f ≠ 0` has order `m ≥ 1`. -/
theorem residue_pow_sub_self_mul_single_neg [hp : Fact p.Prime] (m : ℕ) (hf0 : f ≠ 0)
    (hm : f.order = m) (hm0 : 0 < m) :
    residue ((f ^ p - f) * single (-(m : ℝ)) (1 : κ)) = -f.leadingCoeff := by
  have hf : absVal f < 1 := absVal_lt_one_of_order_pos (by rw [hm]; exact_mod_cast hm0)
  have hh := absVal_mul_single_neg m hf0 hm
  have hfp : absVal (f ^ (p - 1)) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ (by positivity) hf (by have := hp.out.two_le; omega)
  have he : f ^ p * single (-(m : ℝ)) (1 : κ) = f ^ (p - 1) * (f * single (-(m : ℝ)) 1) := by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  have h0 : residue (f ^ p * single (-(m : ℝ)) (1 : κ)) = 0 := by
    refine residue_eq_zero_of_absVal_lt_one ?_
    rw [he, map_mul, hh, mul_one]
    exact hfp
  rw [sub_mul, sub_eq_add_neg, residue_add, h0, zero_add, ← neg_one_mul, residue_mul
    (by rw [Valuation.map_neg, Valuation.map_one]) hh.le, residue_mul_single_neg m hm]
  simp [residue, HahnSeries.coeff_one]

/-- Example 16.5.5 of Volume 10: `|1 - x'^{p-1}| = 1`. -/
theorem absVal_one_sub_pow_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    absVal (1 - (x / U) ^ (p - 1)) = 1 := by
  rw [sub_eq_add_neg]
  refine absVal_one_add_of_absVal_lt_one ?_
  rw [Valuation.map_neg]
  exact absVal_pow_div_lt_one_artinSchreierExample hx hU hf

/-- **Example 16.5.5 of Volume 10, step 9.** `|ζ_2| = 1` for `ζ_2 = (ζ - Z_0) / x'^{p(m+1)}`, `m ≥ 1` the order of `f`. -/
theorem absVal_secondCoord_artinSchreierExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (m : ℕ)
    (hm : f.order = m) (hm0 : 0 < m) :
    absVal ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ (p * (m + 1))) = 1 := by
  have hf : 0 < f.order := by
    rw [hm]
    exact_mod_cast hm0
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  rw [secondCoord_artinSchreierExample hx hU hf, map_div₀, map_mul, map_pow,
    absVal_div_artinSchreierExample hx hU hf,
    absVal_pow_sub_self_mul_single_neg (p := p) m hf0 hm hm0,
    absVal_one_sub_pow_artinSchreierExample hx hU hf, one_pow, one_mul, div_one]

/-- **Example 16.5.5 of Volume 10, step 9.** The residue of `ζ_2 = (ζ - Z_0) / x'^{p(m+1)}` is `-f_m`, `m ≥ 1` the order of `f`. -/
theorem residue_secondCoord_artinSchreierExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (m : ℕ)
    (hm : f.order = m) (hm0 : 0 < m) :
    residue ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ (p * (m + 1))) =
      -f.leadingCoeff := by
  have hf : 0 < f.order := by
    rw [hm]
    exact_mod_cast hm0
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hζ := absVal_div_artinSchreierExample hx hU hf
  have hg := absVal_pow_sub_self_mul_single_neg (p := p) m hf0 hm hm0
  rw [secondCoord_artinSchreierExample hx hU hf,
    residue_div (by rw [map_mul, map_pow, hζ, hg, one_pow, one_mul])
      (absVal_one_sub_pow_artinSchreierExample hx hU hf),
    residue_mul (by rw [map_pow, hζ, one_pow]) hg.le, residue_pow hζ.le,
    residue_div_artinSchreierExample hx hU hf,
    residue_pow_sub_self_mul_single_neg (p := p) m hf0 hm hm0,
    residue_one_sub_pow_artinSchreierExample hx hU hf, one_pow, one_mul, div_one]

/-- Example 16.5.5 of Volume 10, step 9: `ζ_2 + c` is transcendental over `k[x']` for `c ∈ k`, since `ζ - Z_0 = x'^N ζ_2` is transcendental over `k(x')`. -/
theorem transcendental_secondCoord_artinSchreierExample [Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) (N : ℕ)
    {c : k} :
    Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x / U))
      ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ N +
        algebraMap k (HahnSeries ℝ κ) c) := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hx'0 : x / U ≠ 0 := div_ne_zero hx0 (ne_zero_artinSchreierExample hx hU hf)
  rw [← IntermediateField.transcendental_adjoin_iff]
  intro hy
  refine transcendental_sub_inv_artinSchreierExample hx hU hf hft ?_
  have hx'a : IsAlgebraic (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U))
      (x / U) :=
    isAlgebraic_algebraMap (⟨x / U, mem_adjoinOne_self⟩ :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) (x / U))
  rw [adjoinOne_bot_eq_adjoin_range, Set.range_const] at hx'a ⊢
  rw [Set.range_const] at hy
  have hc : IsAlgebraic (IntermediateField.adjoin k {x / U})
      (algebraMap k (HahnSeries ℝ κ) c) := by
    rw [IsScalarTower.algebraMap_apply k (IntermediateField.adjoin k {x / U})]
    exact isAlgebraic_algebraMap _
  have h := (hx'a.pow N).mul (hy.sub hc)
  rwa [add_sub_cancel_right, mul_div_cancel₀ _ (pow_ne_zero N hx'0)] at h

/-- Example 16.5.5 of Volume 10, step 9: `k(x', ζ_2 + c) = k(x', ζ) = k(x, U) = l(U)`, since `Z_0 ∈ k(x')`, `ζ = Z_0 + x'^N ζ_2`, `x = x'^p ζ` and `U = x'^{p-1} ζ`. -/
theorem adjoin_secondCoord_artinSchreierExample [Fact p.Prime] (hx0 : x ≠ 0) (hU0 : U ≠ 0)
    (N : ℕ) (c : k) :
    IntermediateField.adjoin k {x / U, ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) /
        (x / U) ^ N + algebraMap k (HahnSeries ℝ κ) c)} =
      adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U := by
  set M := IntermediateField.adjoin k {x / U, ((U ^ p / x ^ (p - 1) -
    (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ N + algebraMap k (HahnSeries ℝ κ) c)}
  set l := adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
  have hx'0 : x / U ≠ 0 := div_ne_zero hx0 hU0
  have hxl : x ∈ l := le_adjoinOne _ U mem_adjoinOne_self
  have hUl : U ∈ l := mem_adjoinOne_self
  have hx'l : x / U ∈ l := div_mem hxl hUl
  have hx'M : x / U ∈ M := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hyM : (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ N +
      algebraMap k (HahnSeries ℝ κ) c ∈ M :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 (Set.insert_subset_iff.2
    ⟨hx'l, Set.singleton_subset_iff.2 (add_mem (div_mem (sub_mem
      (div_mem (pow_mem hUl p) (pow_mem hxl _)) (inv_mem (sub_mem (one_mem _)
        (pow_mem hx'l _)))) (pow_mem hx'l N)) (IntermediateField.algebraMap_mem _ c))⟩)) ?_
  have hz2M : (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ N ∈ M := by
    simpa using sub_mem hyM (IntermediateField.algebraMap_mem M c)
  have hζM : U ^ p / x ^ (p - 1) ∈ M := by
    have h := add_mem (inv_mem (sub_mem (one_mem M) (pow_mem hx'M (p - 1))))
      (mul_mem (pow_mem hx'M N) hz2M)
    rwa [mul_div_cancel₀ _ (pow_ne_zero N hx'0), add_sub_cancel] at h
  have hxM : x ∈ M := by
    rw [← pow_mul_div_eq (p := p) hx0 hU0]
    exact mul_mem (pow_mem hx'M p) hζM
  have hUM : U ∈ M := by
    rw [← pow_sub_one_mul_div_eq (p := p) hx0 hU0]
    exact mul_mem (pow_mem hx'M (p - 1)) hζM
  exact adjoinOne_le (adjoinOne_le bot_le hxM) hUM

/-- **Example 16.5.5 of Volume 10, step 9, the chart.** For `x = t`, `U = xτ + xf` with `f` of order `m ≥ 1`, rational exponents and coefficients in `k`, transcendental over `l = k(x)`, and leading coefficient `f_m`, `x' = x / U`, `ζ = U^p / x^{p-1}`, `Z_0 = (1 - x'^{p-1})^{-1}` and `ζ_2 = (ζ - Z_0) / x'^{p(m+1)}`, the ring `R = k[x', ζ_2]_{(x', ζ_2 + f_m)}` with monomial coordinate `x'` and corank coordinate `ζ_2 + f_m` is a monomial chart of `l(U)`. -/
theorem isMonomialChart_secondCoord_artinSchreierExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (m : ℕ)
    (hm : f.order = m) (hm0 : 0 < m) (hfk : f ∈ ratSeries k κ)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    IsMonomialChart (adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U)
      (pointChart k (x / U) ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) /
        (x / U) ^ (p * (m + 1)) + HahnSeries.C f.leadingCoeff)) := by
  have hf : 0 < f.order := by
    rw [hm]
    exact_mod_cast hm0
  obtain ⟨a, ha⟩ := leadingCoeff_mem_range_of_mem_ratSeries hfk
  have hC : HahnSeries.C f.leadingCoeff = algebraMap k (HahnSeries ℝ κ) a := by
    rw [HahnSeries.algebraMap_apply, ha]
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hU0 := ne_zero_artinSchreierExample hx hU hf
  have hx'o : 0 < (x / U).order := by
    rw [order_div_artinSchreierExample hx hU hf]
    exact inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  have hS : ({x, U} : Set (HahnSeries ℝ κ)) ⊆ ratSeries k κ := Set.insert_subset_iff.2
    ⟨hx ▸ x_mem_ratSeries,
      Set.singleton_subset_iff.2 (mem_ratSeries_artinSchreierExample hx hU hfk)⟩
  have hl := adjoin_secondCoord_artinSchreierExample (k := k) (p := p) hx0 hU0 (p * (m + 1)) a
  have hle : adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U ≤
      IntermediateField.adjoin k {x, U} :=
    adjoinOne_le_adjoin_rootExample x U
  have hy1 : absVal ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) /
      (x / U) ^ (p * (m + 1)) + HahnSeries.C f.leadingCoeff) < 1 := by
    have h := absVal_sub_C_residue_lt_one
      (absVal_secondCoord_artinSchreierExample hx hU m hm hm0).le
    rwa [residue_secondCoord_artinSchreierExample hx hU m hm hm0, map_neg, sub_neg_eq_add] at h
  rw [hC] at hy1 ⊢
  rw [← hl] at hle ⊢
  exact isMonomialChart_pointChart hS
    (hle (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)))
    (hle (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))) hx'o hy1
    (transcendental_ground_artinSchreierExample hx hU hf hft)
    (transcendental_secondCoord_artinSchreierExample hx hU hf hft _)

end Singularity.Monomialization
