/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.OneVariable.OutsideRootChart
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# The new coordinate and the resolving chart of the `p`-th root example

Example 16.5.4 of Volume 10 of the handbook, the end of the outside step. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)` for a subfield `k` of `κ`, `f ∈ Ω` of order `m ≥ 1` with rational exponents and coefficients in `k`, transcendental over `l`, with leading coefficient `f_m`, `U = x^{1/p}(1 + f)`, `ψ = Y^p - x`, `ζ = U^p / x`, `N = p^2 m` and `ζ_2 = (ζ - 1) / U^N`. The exchange exponents of Definition 16.5.3(a) are `A = 1` and `B = 0`, so the new coordinate is `x' = U`. The monomial chart `C` of `l(U)` with ring `R = k[U, ζ_2]_{(U, ζ_2 - f_m^p)}` (`OneVariable/OutsideRootChart.lean`) is a resolving chart for `(l, U, ψ; k[x], {x})` (Definition 15.2.1):

* `ζ_2` and `1 + U^N ζ_2` lie in `k[U, ζ_2]` and have absolute value `1`, so they are units of `R`;
* `x = U^p (1 + U^N ζ_2)^{-1}` is an adapted monomial of `C`;
* `ζ_2 (x U^N) = U^p - x`, so the generators `U` and `ζ_2 - f_m^p` of `k[U, ζ_2]` have monomial multipliers `1` and `x U^N` in `k[x, U]`, and `C` has monomial denominators over `k[x, U]`;
* `ψ(U) = U^p - x = U^{p + N} ζ_2 (1 + U^N ζ_2)^{-1}` is a monomial;
* condition (iv) holds with `β = U`.

Moreover `U^p - x = β' r` with `β' = U^{p + N}` and `r` a unit of `R`, and `|β'| < |x| = δ^p`. With `isState_div_sub_one_rootExample` and `pot_div_rootExample` (`OneVariable/OutsideRootState.lean`) this is the conclusion of Statement O for the state of Example 16.5.4, for `A = k[x]` and `Ψ = {x}`.

## Main results

* `newCoord_rootExample`: the exchange exponents are `A = 1` and `B = 0`, so `x' = U`.
* `isUnitIn_secondCoord_rootExample`: `ζ_2` and `1 + U^N ζ_2` are units of `R`.
* `isResolvingChart_rootExample`: `C` is a resolving chart for `(l, U, ψ; k[x], {x})`.
* `exists_isUnitIn_pow_sub_rootExample`: `U^p - x = U^{p + N} r` with `r` a unit of `R` and `|U^{p + N}| < |x|`.
-/

open Polynomial NNReal HahnSeries

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Charts/Examples/CorankOne.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {p : ℕ} {x U f : HahnSeries ℝ κ}

/-- Example 16.5.4 of Volume 10, the new coordinate: for `g = 1` and `e = p` the exchange exponents of Definition 16.5.3(a) are `A = 1` and `B = 0`, so `x' = U^A x^B = U`, and the exchanged field is `l' = k(x') = k(U)`. -/
theorem newCoord_rootExample (x U : HahnSeries ℝ κ) (p : ℕ) :
    newCoord (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x) U (fun _ => 1) p (0 : Fin 1) = U := by
  have h : Nat.xgcd 1 p = (1, 0) := by
    rw [Nat.xgcd, Nat.xgcdAux_rec one_pos, Nat.mod_one, Nat.xgcd_zero_left]
  have hA : Int.gcdA 1 (p : ℤ) = 1 := by
    change Nat.gcdA 1 p = 1
    rw [Nat.gcdA, h]
  have hB : Int.gcdB 1 (p : ℤ) = 0 := by
    change Nat.gcdB 1 p = 0
    rw [Nat.gcdB, h]
  change U ^ Int.gcdA 1 (p : ℤ) * x ^ Int.gcdB 1 (p : ℤ) = U
  rw [hA, hB, zpow_one, zpow_zero, mul_one]

/-- Example 16.5.4 of Volume 10: `ζ_2 = (U^p / x - 1) / U^{p^2 m}` and `1 + U^{p^2 m} ζ_2` are units of the ring `R = k[U, ζ_2]_{(U, ζ_2 - f_m^p)}`, since they lie in `k[U, ζ_2]` and have absolute value `1`. -/
theorem isUnitIn_secondCoord_rootExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (m : ℕ)
    (hm : f.order = m) (hm0 : 0 < m) (hfk : f ∈ ratSeries k κ) :
    IsUnitIn (pointChart k U ((U ^ p / x - 1) / U ^ (p ^ 2 * m) -
        HahnSeries.C (f.leadingCoeff ^ p))).ring ((U ^ p / x - 1) / U ^ (p ^ 2 * m)) ∧
      IsUnitIn (pointChart k U ((U ^ p / x - 1) / U ^ (p ^ 2 * m) -
        HahnSeries.C (f.leadingCoeff ^ p))).ring
        (1 + U ^ (p ^ 2 * m) * ((U ^ p / x - 1) / U ^ (p ^ 2 * m))) := by
  have hf : 0 < f.order := by
    rw [hm]
    exact_mod_cast hm0
  obtain ⟨a, ha⟩ := leadingCoeff_mem_range_of_mem_ratSeries hfk
  have hC : HahnSeries.C (f.leadingCoeff ^ p) = algebraMap k (HahnSeries ℝ κ) (a ^ p) := by
    rw [HahnSeries.algebraMap_apply, map_pow (algebraMap k κ), ha]
  have hU1 : absVal U < 1 := absVal_lt_one_rootExample hU hf
  have hζ1 := absVal_secondCoord hx hU m hm hm0
  have hy1 : absVal ((U ^ p / x - 1) / U ^ (p ^ 2 * m) - HahnSeries.C (f.leadingCoeff ^ p)) <
      1 := by
    rw [← residue_secondCoord hx hU m hm hm0]
    exact absVal_sub_C_residue_lt_one hζ1.le
  have hNpos : 0 < p ^ 2 * m := Nat.mul_pos (pow_pos hp.out.pos 2) hm0
  set ζ₂ := (U ^ p / x - 1) / U ^ (p ^ 2 * m) with hζ₂
  set y := ζ₂ - HahnSeries.C (f.leadingCoeff ^ p) with hydef
  have hC1 : ∀ b ∈ (pointChart k U y).model, absVal b ≤ 1 := fun _ hb =>
    absVal_le_one_of_mem hU1.le hy1.le hb
  have hUmod : U ∈ (pointChart k U y).model := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hymod : y ∈ (pointChart k U y).model :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hζmod : ζ₂ ∈ (pointChart k U y).model := by
    have h := Subalgebra.add_mem _ hymod
      (Subalgebra.algebraMap_mem (pointChart k U y).model (a ^ p))
    have e : y + algebraMap k (HahnSeries ℝ κ) (a ^ p) = ζ₂ := by rw [hydef, hC, sub_add_cancel]
    rwa [e] at h
  have hs1 : absVal (1 + U ^ (p ^ 2 * m) * ζ₂) = 1 := absVal_one_add_of_absVal_lt_one (by
    rw [map_mul, map_pow, hζ1, mul_one]
    exact pow_lt_one₀ (by positivity) hU1 hNpos.ne')
  exact ⟨(isUnitIn_localRing_iff hC1).2 ⟨mem_localRing_of_mem hζmod, hζ1⟩,
    (isUnitIn_localRing_iff hC1).2 ⟨mem_localRing_of_mem (Subalgebra.add_mem _
      (Subalgebra.one_mem _) (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hUmod _) hζmod)), hs1⟩⟩

/-- **Example 16.5.4 of Volume 10, the resolving chart.** For `x = t`, `U = x^{1/p}(1 + f)` with `f` of order `m ≥ 1`, rational exponents and coefficients in `k`, transcendental over `l = k(x)`, and leading coefficient `f_m`, `ψ = Y^p - x` and `ζ_2 = (U^p / x - 1) / U^{p^2 m}`, the chart `C` with ring `k[U, ζ_2]_{(U, ζ_2 - f_m^p)}`, monomial coordinate `U` and non-monomial coordinate `ζ_2 - f_m^p` is a resolving chart for `(l, U, ψ; k[x], {x})`: it has monomial denominators over `k[x, U]`, `x` is an adapted monomial, `ψ(U) = U^{p + p^2 m} ζ_2 (1 + U^{p^2 m} ζ_2)^{-1}` is a monomial, and (iv) holds with `β = U`. -/
theorem isResolvingChart_rootExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (m : ℕ)
    (hm : f.order = m) (hm0 : 0 < m) (hfk : f ∈ ratSeries k κ)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    IsResolvingChart (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
      (X ^ p - Polynomial.C ⟨x, mem_adjoinOne_self⟩) (Algebra.adjoin k {x}) {x}
      (pointChart k U ((U ^ p / x - 1) / U ^ (p ^ 2 * m) - HahnSeries.C (f.leadingCoeff ^ p))) := by
  have hf : 0 < f.order := by
    rw [hm]
    exact_mod_cast hm0
  obtain ⟨a, ha⟩ := leadingCoeff_mem_range_of_mem_ratSeries hfk
  have hC : HahnSeries.C (f.leadingCoeff ^ p) = algebraMap k (HahnSeries ℝ κ) (a ^ p) := by
    rw [HahnSeries.algebraMap_apply, map_pow (algebraMap k κ), ha]
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hU0 : U ≠ 0 := (Valuation.ne_zero_iff absVal).1 (by
    rw [absVal_rootExample hU hf]
    exact (Valuation.ne_zero_iff _).2 (single_ne_zero one_ne_zero))
  have hU1 : absVal U < 1 := absVal_lt_one_rootExample hU hf
  have hy1 : absVal ((U ^ p / x - 1) / U ^ (p ^ 2 * m) - HahnSeries.C (f.leadingCoeff ^ p)) <
      1 := by
    rw [← residue_secondCoord hx hU m hm hm0]
    exact absVal_sub_C_residue_lt_one (absVal_secondCoord hx hU m hm hm0).le
  have hchart := isMonomialChart_secondCoord_rootExample hx hU m hm hm0 hfk hft
  obtain ⟨hζu, hs⟩ := isUnitIn_secondCoord_rootExample hx hU m hm hm0 hfk
  set N := p ^ 2 * m with hN
  set ζ₂ := (U ^ p / x - 1) / U ^ N with hζ₂
  set y := ζ₂ - HahnSeries.C (f.leadingCoeff ^ p) with hydef
  set D := pointChart k U y with hD
  obtain ⟨hxeq, hpsi, hζeq⟩ := eq_pow_mul_inv_of_secondCoord hx0 hU0 hζ₂
  have hC1 : ∀ b ∈ D.model, absVal b ≤ 1 := fun _ hb => absVal_le_one_of_mem hU1.le hy1.le hb
  have hz : ∀ i, D.z i ≠ 0 := fun _ => hU0
  have hUR : U ∈ D.ring := mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hUmon : IsMonomial D U := isMonomial_z (C := D) (0 : Fin 1)
  have hxmon : IsMonomial D x := by
    rw [hxeq, mul_comm (U ^ p)]
    exact isMonomial_mul hz (isMonomial_of_isUnitIn (isUnitIn_inv hs)) (isMonomial_pow hz hUmon p)
  have hxR : x ∈ D.ring := by
    rw [hxeq]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hUR p) (isUnitIn_inv hs).1
  have hAR : Algebra.adjoin k (insert U (Algebra.adjoin k {x} : Set (HahnSeries ℝ κ))) ≤
      D.ring :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hUR, fun _ hb =>
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hxR) : Algebra.adjoin k {x} ≤ D.ring) hb⟩)
  have hUA : U ∈ Algebra.adjoin k (insert U (Algebra.adjoin k {x} : Set (HahnSeries ℝ κ))) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hxA : x ∈ Algebra.adjoin k (insert U (Algebra.adjoin k {x} : Set (HahnSeries ℝ κ))) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Algebra.subset_adjoin (Set.mem_singleton x)))
  have hden : HasMonomialDenominators D
      (Algebra.adjoin k (insert U (Algebra.adjoin k {x} : Set (HahnSeries ℝ κ)))) := by
    refine hasMonomialDenominators_of_adjoin (S := {U, y}) hz hC1 rfl hAR ?_
    intro s hs
    rcases Set.mem_insert_iff.1 hs with hs | hs
    · rw [hs]
      exact .of_mem hUA
    · rw [Set.mem_singleton_iff.1 hs]
      refine ⟨x * U ^ N, Subalgebra.mul_mem _ hxA (Subalgebra.pow_mem _ hUA N),
        isMonomial_mul hz hxmon (isMonomial_pow hz hUmon N), ?_⟩
      have h : y * (x * U ^ N) = U ^ p - x - algebraMap k _ (a ^ p) * (x * U ^ N) := by
        rw [hydef, hC, sub_mul, hζeq, div_mul_cancel₀ _ (mul_ne_zero hx0 (pow_ne_zero N hU0))]
      rw [h]
      exact Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ hUA p) hxA)
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.mul_mem _ hxA (Subalgebra.pow_mem _ hUA N)))
  have hadapt : ∀ g ∈ ({x} : Finset (HahnSeries ℝ κ)), IsAdapted D g := by
    intro g hg
    rw [Finset.mem_singleton.1 hg]
    refine ⟨hxmon, fun _ => hxR, fun _ => ?_⟩
    have hxU : x / U = U ^ (p - 1) * (1 + U ^ N * ζ₂)⁻¹ := by
      rw [div_eq_iff hU0, hxeq, ← pow_sub_one_mul hp.out.ne_zero U]
      ring
    show x / ∏ _i : Fin 1, U ∈ D.ring
    rw [Fin.prod_univ_one, hxU]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hUR _) (isUnitIn_inv hs).1
  have haeval : Polynomial.aeval U (X ^ p - Polynomial.C (⟨x, mem_adjoinOne_self⟩ :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x)) = U ^ p - x := by
    simp
  have hmon : IsMonomial D (U ^ p - x) := by
    have h : U ^ (p + N) * ζ₂ / (1 + U ^ N * ζ₂) = ζ₂ * (1 + U ^ N * ζ₂)⁻¹ * U ^ (p + N) := by
      rw [div_eq_mul_inv]
      ring
    rw [hpsi, h]
    exact isMonomial_mul hz (isMonomial_mul hz (isMonomial_of_isUnitIn hζu)
      (isMonomial_of_isUnitIn (isUnitIn_inv hs))) (isMonomial_pow hz hUmon _)
  exact ⟨hchart, hden, hadapt, by rw [haeval]; exact hmon,
    fun _ => ⟨U, hUmon, rfl, by rw [div_self hU0]; exact Subalgebra.one_mem _⟩⟩

/-- **Example 16.5.4 of Volume 10, the approximant.** In the resolving chart `C` of `isResolvingChart_rootExample`, `U^p - x = β' r` with `β' = U^{p + p^2 m}` and `r = ζ_2 (1 + U^{p^2 m} ζ_2)^{-1}` a unit of `R`, and `|β'| < |x| = δ^p`. -/
theorem exists_isUnitIn_pow_sub_rootExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x = single 1 1) (hU : U = single ((p : ℝ)⁻¹) 1 * (1 + f)) (m : ℕ)
    (hm : f.order = m) (hm0 : 0 < m) (hfk : f ∈ ratSeries k κ) :
    ∃ r, IsUnitIn (pointChart k U ((U ^ p / x - 1) / U ^ (p ^ 2 * m) -
        HahnSeries.C (f.leadingCoeff ^ p))).ring r ∧
      U ^ p - x = U ^ (p + p ^ 2 * m) * r ∧ absVal (U ^ (p + p ^ 2 * m)) < absVal x := by
  have hf : 0 < f.order := by
    rw [hm]
    exact_mod_cast hm0
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hU0 : U ≠ 0 := (Valuation.ne_zero_iff absVal).1 (by
    rw [absVal_rootExample hU hf]
    exact (Valuation.ne_zero_iff _).2 (single_ne_zero one_ne_zero))
  have hU1 : absVal U < 1 := absVal_lt_one_rootExample hU hf
  have hNpos : 0 < p ^ 2 * m := Nat.mul_pos (pow_pos hp.out.pos 2) hm0
  obtain ⟨hζu, hs⟩ := isUnitIn_secondCoord_rootExample hx hU m hm hm0 hfk
  obtain ⟨-, hpsi, -⟩ := eq_pow_mul_inv_of_secondCoord (N := p ^ 2 * m) hx0 hU0 rfl
  refine ⟨_, isUnitIn_mul hζu (isUnitIn_inv hs), by rw [hpsi, div_eq_mul_inv, mul_assoc], ?_⟩
  rw [map_pow, _root_.pow_add, ← absVal_pow_eq_absVal hx hU hf]
  exact mul_lt_of_lt_one_right (pow_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hU0)) p)
    (pow_lt_one₀ (by positivity) hU1 hNpos.ne')

end Singularity.Monomialization
