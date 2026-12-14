/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierChart
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# The resolving chart of the ramified Artin-Schreier example

Example 16.5.5 of Volume 10 of the handbook, step 9, the end. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)` for a subfield `k` of `κ`, `τ = ∑_{n ≥ 1} x^{-1/p^n}`, `f ∈ Ω` of order `m ≥ 1` with rational exponents and coefficients in `k`, transcendental over `l`, with leading coefficient `f_m`, `U = xτ + xf` and `ψ = Y^p - x^{p-1} Y - x^{p-1}`. Put `x' = x / U`, `ζ = U^p / x^{p-1}`, `Z_0 = (1 - x'^{p-1})^{-1}`, `N = p(1 + m)` and `ζ_2 = (ζ - Z_0) / x'^N`. The monomial chart `C` of `l(U)` with ring `R = k[x', ζ_2]_{(x', ζ_2 + f_m)}` (`OneVariable/OutsideArtinSchreierChart.lean`) is a resolving chart for `(l, U, ψ; k[x], {x})` (Definition 15.2.1):

* `ζ_2` and `1 - x'^{p-1}` lie in `k[x', ζ_2]` and have absolute value `1`, so they are units of `R`, and so is `ζ = Z_0 + x'^N ζ_2`;
* `x = x'^p ζ` is an adapted monomial of `C`, since `x / x' = U = x'^{p-1} ζ ∈ R`;
* `x' U = x` and `ζ_2 (x^{p-1} x^N (U^{p-1} - x^{p-1})) = (U^p (U^{p-1} - x^{p-1}) - x^{p-1} U^{p-1}) U^N`, where `U^{p-1} - x^{p-1} = U^{p-1} (1 - x'^{p-1})` is a monomial, so the generators `x'` and `ζ_2 + f_m` of `k[x', ζ_2]` have monomial multipliers in `k[x, U]`, and `C` has monomial denominators over `k[x, U]`;
* `ψ(U) = x'^{p(p-1) + N} ζ^{p-1} (1 - x'^{p-1}) ζ_2` is a monomial;
* condition (iv) holds with `β = x'^{p-1}`, since `U / β = ζ` is a unit.

Moreover `U^p - x^{p-1} = β' r` with `β' = x'^{p^2 - 1}` and `r = ζ^{p-1} (Z_0 + x'^{N - (p-1)} ζ_2)` a unit of `R`, and `|β'| = |x|^{p - 1/p} < |x|^{p-1} = δ^p`.

## Main results

* `isUnitIn_secondCoord_artinSchreierExample`: `ζ_2`, `1 - x'^{p-1}`, `ζ` and `Z_0 + x'^{N - (p-1)} ζ_2` are units of `R`.
* `secondCoord_mul_eq`: the monomial multiplier of `ζ_2` in `k[x, U]`.
* `isResolvingChart_artinSchreierExample`: `C` is a resolving chart for `(l, U, ψ; k[x], {x})`.
* `exists_isUnitIn_pow_sub_artinSchreierExample`: `U^p - x^{p-1} = x'^{p^2 - 1} r` with `r` a unit of `R` and `|x'^{p^2 - 1}| < |x^{p-1}|`.

## Choices

The chart takes the new coordinate `x' = x / U = U^{-1} x` of the book directly. The exchange exponents of Definition 16.5.3(a) for `g = p - 1` and `e = p` computed by `newCoord` from `Nat.xgcd` are `A = -1` and `B = 1` for `p ≥ 3`, but `A = 1` and `B = 0` for `p = 2`, so `newCoord` is not used here.

## What is not proved

The degree `p` extensions and `μ = (2p, p^2)` of step 2 are in `OneVariable/OutsideArtinSchreierDegree.lean`. The Frobenius barycentre of step 3 and the count of step 4 are in `OneVariable/OutsideArtinSchreierMacLane.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Charts/Examples/CorankOne.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {p : ℕ} {x U f : HahnSeries ℝ κ}

/-- Example 16.5.5 of Volume 10, step 9: `p (p - 1) + (p - 1) = p^2 - 1`. -/
theorem mul_sub_one_add_sub_one_of_prime [hp : Fact p.Prime] :
    p * (p - 1) + (p - 1) = p ^ 2 - 1 := by
  have h1 := hp.out.one_le
  have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.out.pos
  zify [h1, h2]
  ring

/-- **Example 16.5.5 of Volume 10, step 9.** In `R = k[x', ζ_2]_{(x', ζ_2 + f_m)}`, the elements `ζ_2 = (ζ - Z_0) / x'^{p(m+1)}`, `1 - x'^{p-1}`, `ζ = U^p / x^{p-1}` and `Z_0 + x'^{p(m+1) - (p-1)} ζ_2` are units. -/
theorem isUnitIn_secondCoord_artinSchreierExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (m : ℕ)
    (hm : f.order = m) (hm0 : 0 < m) (hfk : f ∈ ratSeries k κ) :
    IsUnitIn (pointChart k (x / U) ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) /
        (x / U) ^ (p * (m + 1)) + HahnSeries.C f.leadingCoeff)).ring
        ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ (p * (m + 1))) ∧
      IsUnitIn (pointChart k (x / U) ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) /
        (x / U) ^ (p * (m + 1)) + HahnSeries.C f.leadingCoeff)).ring (1 - (x / U) ^ (p - 1)) ∧
      IsUnitIn (pointChart k (x / U) ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) /
        (x / U) ^ (p * (m + 1)) + HahnSeries.C f.leadingCoeff)).ring (U ^ p / x ^ (p - 1)) ∧
      IsUnitIn (pointChart k (x / U) ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) /
        (x / U) ^ (p * (m + 1)) + HahnSeries.C f.leadingCoeff)).ring
        ((1 - (x / U) ^ (p - 1))⁻¹ + (x / U) ^ (p * (m + 1) - (p - 1)) *
          ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ (p * (m + 1)))) := by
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
  have hx'0 : x / U ≠ 0 := div_ne_zero hx0 hU0
  have hx'1 := absVal_div_lt_one_artinSchreierExample hx hU hf
  have hζ₂1 := absVal_secondCoord_artinSchreierExample hx hU m hm hm0
  have hy1 : absVal ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) /
      (x / U) ^ (p * (m + 1)) + HahnSeries.C f.leadingCoeff) < 1 := by
    have h := absVal_sub_C_residue_lt_one hζ₂1.le
    rwa [residue_secondCoord_artinSchreierExample hx hU m hm hm0, map_neg, sub_neg_eq_add] at h
  have hw1 := absVal_one_sub_pow_artinSchreierExample hx hU hf
  have hζ1 := absVal_div_artinSchreierExample hx hU hf
  have hζe : U ^ p / x ^ (p - 1) = (1 - (x / U) ^ (p - 1))⁻¹ + (x / U) ^ (p * (m + 1)) *
      ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ (p * (m + 1))) := by
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hx'0), add_sub_cancel]
  have hpN : p ≤ p * (m + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos m)
  have hNpos : 0 < p * (m + 1) - (p - 1) :=
    Nat.sub_pos_of_lt (lt_of_lt_of_le (Nat.sub_lt hp.out.pos one_pos) hpN)
  rw [hC] at hy1 ⊢
  set N := p * (m + 1) with hN
  set x' := x / U with hx'
  set ζ := U ^ p / x ^ (p - 1) with hζ
  set ζ₂ := (ζ - (1 - x' ^ (p - 1))⁻¹) / x' ^ N with hζ₂
  set y := ζ₂ + algebraMap k (HahnSeries ℝ κ) a with hy
  have hC1 : ∀ b ∈ (pointChart k x' y).model, absVal b ≤ 1 := fun _ hb =>
    absVal_le_one_of_mem hx'1.le hy1.le hb
  have hx'mod : x' ∈ (pointChart k x' y).model := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hymod : y ∈ (pointChart k x' y).model :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hζ₂mod : ζ₂ ∈ (pointChart k x' y).model := by
    have h := Subalgebra.sub_mem _ hymod
      (Subalgebra.algebraMap_mem (pointChart k x' y).model a)
    have e : y - algebraMap k (HahnSeries ℝ κ) a = ζ₂ := by rw [hy, add_sub_cancel_right]
    rwa [e] at h
  have hwmod : 1 - x' ^ (p - 1) ∈ (pointChart k x' y).model :=
    Subalgebra.sub_mem _ (Subalgebra.one_mem _) (Subalgebra.pow_mem _ hx'mod _)
  have hx'R : x' ∈ (pointChart k x' y).ring := mem_localRing_of_mem hx'mod
  have hζ₂u : IsUnitIn (pointChart k x' y).ring ζ₂ :=
    (isUnitIn_localRing_iff hC1).2 ⟨mem_localRing_of_mem hζ₂mod, hζ₂1⟩
  have hwu : IsUnitIn (pointChart k x' y).ring (1 - x' ^ (p - 1)) :=
    (isUnitIn_localRing_iff hC1).2 ⟨mem_localRing_of_mem hwmod, hw1⟩
  have hζR : ζ ∈ (pointChart k x' y).ring := by
    rw [hζe]
    exact Subalgebra.add_mem _ (isUnitIn_inv hwu).1
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx'R _) hζ₂u.1)
  have hZ1 : absVal (1 - x' ^ (p - 1))⁻¹ = 1 := by rw [map_inv₀, hw1, inv_one]
  have hs1 : absVal (x' ^ (N - (p - 1)) * ζ₂) < absVal (1 - x' ^ (p - 1))⁻¹ := by
    rw [hZ1, map_mul, map_pow, hζ₂1, mul_one]
    exact pow_lt_one₀ (by positivity) hx'1 hNpos.ne'
  refine ⟨hζ₂u, hwu, (isUnitIn_localRing_iff hC1).2 ⟨hζR, hζ1⟩,
    (isUnitIn_localRing_iff hC1).2 ⟨Subalgebra.add_mem _ (isUnitIn_inv hwu).1
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx'R _) hζ₂u.1), ?_⟩⟩
  rw [absVal.map_add_eq_of_lt_left hs1, hZ1]

/-- Example 16.5.5 of Volume 10, step 9, the monomial multiplier of `ζ_2 = (ζ - Z_0) / x'^N`: `ζ_2 (x^{p-1} x^N (U^{p-1} - x^{p-1})) = (U^p (U^{p-1} - x^{p-1}) - x^{p-1} U^{p-1}) U^N`, for `x' = x / U`, `ζ = U^p / x^{p-1}` and `Z_0 = (1 - x'^{p-1})^{-1}`. -/
theorem secondCoord_mul_eq {K : Type*} [Field K] {x U : K} (hx : x ≠ 0) (hU : U ≠ 0)
    (h1 : 1 - (x / U) ^ (p - 1) ≠ 0) (N : ℕ) :
    (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ N *
        (x ^ (p - 1) * x ^ N * (U ^ (p - 1) - x ^ (p - 1))) =
      (U ^ p * (U ^ (p - 1) - x ^ (p - 1)) - x ^ (p - 1) * U ^ (p - 1)) * U ^ N := by
  have hq : (x / U) ^ N * ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ N) =
      U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹ :=
    mul_div_cancel₀ _ (pow_ne_zero _ (div_ne_zero hx hU))
  have hxN : x ^ N = (x / U) ^ N * U ^ N := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hU)]
  have hw : U ^ (p - 1) - x ^ (p - 1) = U ^ (p - 1) * (1 - (x / U) ^ (p - 1)) := by
    rw [mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hU)]
  have hζx : x ^ (p - 1) * (U ^ p / x ^ (p - 1)) = U ^ p :=
    mul_div_cancel₀ _ (pow_ne_zero _ hx)
  have hZ : (1 - (x / U) ^ (p - 1)) * (1 - (x / U) ^ (p - 1))⁻¹ = 1 := mul_inv_cancel₀ h1
  rw [hxN, hw]
  linear_combination (x ^ (p - 1) * U ^ N * U ^ (p - 1) * (1 - (x / U) ^ (p - 1))) * hq +
    (U ^ N * U ^ (p - 1) * (1 - (x / U) ^ (p - 1))) * hζx -
    (x ^ (p - 1) * U ^ N * U ^ (p - 1)) * hZ

/-- **Example 16.5.5 of Volume 10, step 9, the resolving chart.** For `x = t`, `U = xτ + xf` with `f` of order `m ≥ 1`, rational exponents and coefficients in `k`, transcendental over `l = k(x)`, and leading coefficient `f_m`, `ψ = Y^p - x^{p-1} Y - x^{p-1}`, `x' = x / U`, `ζ = U^p / x^{p-1}`, `Z_0 = (1 - x'^{p-1})^{-1}` and `ζ_2 = (ζ - Z_0) / x'^{p(m+1)}`, the chart `C` with ring `k[x', ζ_2]_{(x', ζ_2 + f_m)}`, monomial coordinate `x'` and non-monomial coordinate `ζ_2 + f_m` is a resolving chart for `(l, U, ψ; k[x], {x})`: it has monomial denominators over `k[x, U]`, `x` is an adapted monomial, `ψ(U) = x'^{p(p-1) + p(m+1)} ζ^{p-1} (1 - x'^{p-1}) ζ_2` is a monomial, and (iv) holds with `β = x'^{p-1}`. -/
theorem isResolvingChart_artinSchreierExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (m : ℕ)
    (hm : f.order = m) (hm0 : 0 < m) (hfk : f ∈ ratSeries k κ)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    IsResolvingChart (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
      (artinSchreierExamplePoly k x p) (Algebra.adjoin k {x}) {x}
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
  have hx'0 : x / U ≠ 0 := div_ne_zero hx0 hU0
  have hx'1 := absVal_div_lt_one_artinSchreierExample hx hU hf
  have h1 := one_sub_pow_ne_zero_artinSchreierExample hx hU hf
  have hζ1 := absVal_div_artinSchreierExample hx hU hf
  have hy1 : absVal ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) /
      (x / U) ^ (p * (m + 1)) + HahnSeries.C f.leadingCoeff) < 1 := by
    have h := absVal_sub_C_residue_lt_one
      (absVal_secondCoord_artinSchreierExample hx hU m hm hm0).le
    rwa [residue_secondCoord_artinSchreierExample hx hU m hm hm0, map_neg, sub_neg_eq_add] at h
  have hchart := isMonomialChart_secondCoord_artinSchreierExample hx hU m hm hm0 hfk hft
  obtain ⟨hζ₂u, hwu, hζu, -⟩ := isUnitIn_secondCoord_artinSchreierExample hx hU m hm hm0 hfk
  have hxζ : x = (x / U) ^ p * (U ^ p / x ^ (p - 1)) := (pow_mul_div_eq hx0 hU0).symm
  have hUζ : U = (x / U) ^ (p - 1) * (U ^ p / x ^ (p - 1)) :=
    (pow_sub_one_mul_div_eq hx0 hU0).symm
  have hpsi : aeval U (artinSchreierExamplePoly k x p) =
      (x / U) ^ (p * (p - 1) + p * (m + 1)) * (U ^ p / x ^ (p - 1)) ^ (p - 1) *
        (1 - (x / U) ^ (p - 1)) *
          ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ (p * (m + 1))) := by
    rw [artinSchreierExamplePoly, map_sub, map_add, map_mul, aeval_X_pow, aeval_X, aeval_C,
      IntermediateField.algebraMap_apply]
    show U ^ p - (x ^ (p - 1) * U + x ^ (p - 1)) = _
    rw [← sub_sub]
    exact eval_eq_mul_secondCoord hxζ hUζ h1 hx'0 _
  have hmul := secondCoord_mul_eq hx0 hU0 h1 (p * (m + 1))
  rw [hC] at hy1 hchart hζ₂u hwu hζu ⊢
  set N := p * (m + 1) with hN
  set x' := x / U with hx'
  set ζ := U ^ p / x ^ (p - 1) with hζ
  set ζ₂ := (ζ - (1 - x' ^ (p - 1))⁻¹) / x' ^ N with hζ₂
  set y := ζ₂ + algebraMap k (HahnSeries ℝ κ) a with hy
  set D := pointChart k x' y with hD
  have hC1 : ∀ b ∈ D.model, absVal b ≤ 1 := fun _ hb => absVal_le_one_of_mem hx'1.le hy1.le hb
  have hz : ∀ i, D.z i ≠ 0 := fun _ => hx'0
  have hx'R : x' ∈ D.ring := mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hx'mon : IsMonomial D x' := isMonomial_z (C := D) (0 : Fin 1)
  have hζmon : IsMonomial D ζ := isMonomial_of_isUnitIn hζu
  have hxmon : IsMonomial D x := by
    rw [hxζ]
    exact isMonomial_mul hz (isMonomial_pow hz hx'mon p) hζmon
  have hUmon : IsMonomial D U := by
    rw [hUζ]
    exact isMonomial_mul hz (isMonomial_pow hz hx'mon _) hζmon
  have hxR : x ∈ D.ring := by
    rw [hxζ]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx'R p) hζu.1
  have hUR : U ∈ D.ring := by
    rw [hUζ]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx'R _) hζu.1
  have hAR : Algebra.adjoin k (insert U (Algebra.adjoin k {x} : Set (HahnSeries ℝ κ))) ≤
      D.ring :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hUR, fun _ hb =>
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hxR) : Algebra.adjoin k {x} ≤ D.ring) hb⟩)
  have hUA : U ∈ Algebra.adjoin k (insert U (Algebra.adjoin k {x} : Set (HahnSeries ℝ κ))) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hxA : x ∈ Algebra.adjoin k (insert U (Algebra.adjoin k {x} : Set (HahnSeries ℝ κ))) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)))
  have hw : U ^ (p - 1) - x ^ (p - 1) = U ^ (p - 1) * (1 - x' ^ (p - 1)) := by
    rw [mul_sub, mul_one, hx', div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hU0)]
  have hden : HasMonomialDenominators D
      (Algebra.adjoin k (insert U (Algebra.adjoin k {x} : Set (HahnSeries ℝ κ)))) := by
    refine hasMonomialDenominators_of_adjoin (S := {x', y}) hz hC1 rfl hAR ?_
    intro s hs
    rcases Set.mem_insert_iff.1 hs with hs | hs
    · rw [hs]
      refine ⟨U, hUA, hUmon, ?_⟩
      rw [hx', div_mul_cancel₀ x hU0]
      exact hxA
    · rw [Set.mem_singleton_iff.1 hs]
      refine ⟨x ^ (p - 1) * x ^ N * (U ^ (p - 1) - x ^ (p - 1)),
        Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hxA _)
          (Subalgebra.pow_mem _ hxA _))
          (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ hUA _) (Subalgebra.pow_mem _ hxA _)),
        isMonomial_mul hz (isMonomial_mul hz (isMonomial_pow hz hxmon _)
          (isMonomial_pow hz hxmon _)) (by
            rw [hw]
            exact isMonomial_mul hz (isMonomial_pow hz hUmon _) (isMonomial_of_isUnitIn hwu)), ?_⟩
      have h : y * (x ^ (p - 1) * x ^ N * (U ^ (p - 1) - x ^ (p - 1))) =
          (U ^ p * (U ^ (p - 1) - x ^ (p - 1)) - x ^ (p - 1) * U ^ (p - 1)) * U ^ N +
            algebraMap k _ a * (x ^ (p - 1) * x ^ N * (U ^ (p - 1) - x ^ (p - 1))) := by
        rw [hy, add_mul, hmul]
      rw [h]
      have hwA : U ^ (p - 1) - x ^ (p - 1) ∈
          Algebra.adjoin k (insert U (Algebra.adjoin k {x} : Set (HahnSeries ℝ κ))) :=
        Subalgebra.sub_mem _ (Subalgebra.pow_mem _ hUA _) (Subalgebra.pow_mem _ hxA _)
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hUA _) hwA)
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hxA _) (Subalgebra.pow_mem _ hUA _)))
        (Subalgebra.pow_mem _ hUA _))
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
          (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hxA _) (Subalgebra.pow_mem _ hxA _)) hwA))
  have hadapt : ∀ g ∈ ({x} : Finset (HahnSeries ℝ κ)), IsAdapted D g := by
    intro g hg
    rw [Finset.mem_singleton.1 hg]
    refine ⟨hxmon, fun _ => hxR, fun _ => ?_⟩
    show x / ∏ _i : Fin 1, x' ∈ D.ring
    rw [Fin.prod_univ_one, hx', div_div_cancel₀ hx0]
    exact hUR
  have hmon : IsMonomial D (aeval U (artinSchreierExamplePoly k x p)) := by
    rw [hpsi]
    exact isMonomial_mul hz (isMonomial_mul hz (isMonomial_mul hz (isMonomial_pow hz hx'mon _)
      (isMonomial_pow hz hζmon _)) (isMonomial_of_isUnitIn hwu)) (isMonomial_of_isUnitIn hζ₂u)
  refine ⟨hchart, hden, hadapt, hmon, fun _ => ⟨x' ^ (p - 1), isMonomial_pow hz hx'mon _, ?_, ?_⟩⟩
  · rw [hUζ, map_mul, hζ1, mul_one]
  · rw [hUζ, mul_div_cancel_left₀ _ (pow_ne_zero _ hx'0)]
    exact hζu.1

/-- **Example 16.5.5 of Volume 10, step 9, the approximant.** In the resolving chart `C` of `isResolvingChart_artinSchreierExample`, `U^p - x^{p-1} = β' r` with `β' = x'^{p^2 - 1}` and `r = ζ^{p-1} (Z_0 + x'^{p(m+1) - (p-1)} ζ_2)` a unit of `R`, and `|β'| = |x|^{p - 1/p} < |x|^{p-1} = δ^p`. -/
theorem exists_isUnitIn_pow_sub_artinSchreierExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (m : ℕ)
    (hm : f.order = m) (hm0 : 0 < m) (hfk : f ∈ ratSeries k κ) :
    ∃ r, IsUnitIn (pointChart k (x / U) ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) /
        (x / U) ^ (p * (m + 1)) + HahnSeries.C f.leadingCoeff)).ring r ∧
      U ^ p - x ^ (p - 1) = (x / U) ^ (p ^ 2 - 1) * r ∧
        absVal ((x / U) ^ (p ^ 2 - 1)) < absVal (x ^ (p - 1)) := by
  have hf : 0 < f.order := by
    rw [hm]
    exact_mod_cast hm0
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hU0 := ne_zero_artinSchreierExample hx hU hf
  have hx'0 : x / U ≠ 0 := div_ne_zero hx0 hU0
  have hx'1 := absVal_div_lt_one_artinSchreierExample hx hU hf
  have h1 := one_sub_pow_ne_zero_artinSchreierExample hx hU hf
  have hζ1 := absVal_div_artinSchreierExample hx hU hf
  obtain ⟨-, -, hζu, hsu⟩ := isUnitIn_secondCoord_artinSchreierExample hx hU m hm hm0 hfk
  have hpow : ∀ n : ℕ, IsUnitIn (pointChart k (x / U) ((U ^ p / x ^ (p - 1) -
      (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ (p * (m + 1)) + HahnSeries.C f.leadingCoeff)).ring
      ((U ^ p / x ^ (p - 1)) ^ n) := fun n => by
    induction n with
    | zero =>
      rw [pow_zero]
      exact isUnitIn_one
    | succ n ih =>
      rw [pow_succ]
      exact isUnitIn_mul ih hζu
  have hN : p - 1 ≤ p * (m + 1) :=
    (Nat.sub_le p 1).trans (Nat.le_mul_of_pos_right p (Nat.succ_pos m))
  have e1 := pow_sub_eq_mul_div_sub_one (p := p) (U := U) hx0
  have e2 := sub_one_eq_mul_secondCoord (ζ := U ^ p / x ^ (p - 1)) h1 hx'0 hN
  have e3 : x ^ (p - 1) = (x / U) ^ (p * (p - 1)) * (U ^ p / x ^ (p - 1)) ^ (p - 1) := by
    conv_lhs => rw [← pow_mul_div_eq (p := p) hx0 hU0]
    rw [mul_pow, ← _root_.pow_mul]
  have hx'x : absVal (x / U) ^ p = absVal x := by
    have h := congrArg absVal (pow_mul_div_eq (p := p) hx0 hU0)
    rwa [map_mul, map_pow, hζ1, mul_one] at h
  refine ⟨_, isUnitIn_mul (hpow (p - 1)) hsu, ?_, ?_⟩
  · rw [← mul_sub_one_add_sub_one_of_prime, _root_.pow_add]
    linear_combination e1 + x ^ (p - 1) * e2 + ((x / U) ^ (p - 1) *
      ((1 - (x / U) ^ (p - 1))⁻¹ + (x / U) ^ (p * (m + 1) - (p - 1)) *
        ((U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) / (x / U) ^ (p * (m + 1))))) * e3
  · rw [map_pow, map_pow, ← hx'x, ← _root_.pow_mul, ← mul_sub_one_add_sub_one_of_prime]
    exact pow_lt_pow_right_of_lt_one₀ ((Valuation.pos_iff _).2 hx'0) hx'1
      (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hp.out.one_lt))

end Singularity.Monomialization
