/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Examples.KuhlmannInvariants
import Singularity.Monomialization.OneVariable.Inside

/-!
# The normalization of the dependent defect example

Example 16.6.5 of Volume 10 of the handbook, the state `D^∞`, the values of step 7, in the setting of `OneVariable/InsideDefectState.lean`: `u = t` in `Ω = κ((t^ℝ))`, `l = E_0 = k(u, w)`, `s` with the facts of Example 16.1.5 as hypotheses, `U = u(s + χ)` and `a = u^{p-1}`. The book normalizes at `c = 0` and `b = w`.

* `w = ∑_{i ≥ 1} u^i a_i` with `ν(u^i a_i) = i - p^{-i}`, so `ν(w) = 1 - 1/p = ν(U)`. The first term `u a_1` has value `1 - 1/p`, and the rest `w - u a_1` has no terms at exponents `≤ 1` (`coeff_kuhlmannW_sub_sum`).
* `T = U/w` and `ã = u^{p-1} w^{-p}` have `|T| = |ã| = 1`.
* The number `σ_1 = |T^p - ã|` of Definition 16.6.1 is `|U^p - u^{p-1}| / |U|^p = |u^{2 - 1/p}|`.
* `dist(T, E_0) = dist(U, E_0) / |w| = |u| / |u^{1 - 1/p}| = |u^{1/p}|`.

## Main results

* `absVal_kuhlmannW`: `|w| = |u^{1 - 1/p}|`.
* `absVal_kuhlmannW_eq_defectExample`: `|w| = |U|`.
* `absVal_normalizedVar_defectExample` and `absVal_normalizedApprox_defectExample`: `|T| = 1` and `|ã| = 1`.
* `normalizedGap_defectExample`: `σ_1 = |u^{2 - 1/p}|`.
* `distance_normalizedVar_defectExample`: `dist(T, E_0) = |u^{1/p}|`.

## Related files

The exchange direction `u` of step 7, in the regular local chart `(k[u, w]_{(u, w)}; u; w; )` of `E_0` with the `p`-basis `u, w`, is in `OneVariable/InsideDefectDirection.lean`; the polynomial derivatives behind it are `div_pow_sub_defectExample` and the lemmas after it in `OneVariable/InsideDefect.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] {u s χ U : HahnSeries ℝ κ}

/-- `ν(w) = 1 - 1/p`, in the coefficients `k`: the first term `u a_1` of `w` has value `1 + ν(a_1) = 1 - 1/p`, and the rest has no terms at exponents `≤ 1`. -/
private theorem absVal_kuhlmannW_aux :
    absVal (kuhlmannW k p) = (Real.exp (-(1 - (p : ℝ)⁻¹))).toNNReal := by
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  have hW0 : wFamily k p 0 ≠ 0 :=
    show single (((0 : ℕ) : ℝ) + 1) (1 : k) * kuhlmannA k p (0 + 1) ≠ 0 from
      mul_ne_zero (single_ne_zero one_ne_zero) (kuhlmannA_ne_zero _)
  have hord : (wFamily k p 0).order = 1 - (p : ℝ)⁻¹ := by
    change (single (((0 : ℕ) : ℝ) + 1) (1 : k) * kuhlmannA k p (0 + 1)).order = _
    rw [HahnSeries.order_mul (single_ne_zero one_ne_zero) (kuhlmannA_ne_zero _),
      order_single one_ne_zero, order_kuhlmannA]
    simp only [kExp, Nat.cast_zero]
    ring
  have hsplit : kuhlmannW k p = wFamily k p 0 +
      (kuhlmannW k p - ∑ j ∈ Finset.range 1, wFamily k p j) := by
    rw [Finset.sum_range_one]
    abel
  have hlt : absVal (kuhlmannW k p - ∑ j ∈ Finset.range 1, wFamily k p j) <
      absVal (wFamily k p 0) := by
    set D := kuhlmannW k p - ∑ j ∈ Finset.range 1, wFamily k p j
    by_cases hD0 : D = 0
    · rw [hD0, map_zero]
      exact absVal_pos_of_ne_zero hW0
    have h1 : ((1 : ℕ) : ℝ) < D.order :=
      not_le.1 fun h => mt coeff_order_eq_zero.1 hD0 (coeff_kuhlmannW_sub_sum h)
    rw [Nat.cast_one] at h1
    rw [absVal_of_ne_zero hD0, absVal_of_ne_zero hW0, hord]
    exact (Real.toNNReal_lt_toNNReal_iff (Real.exp_pos _)).2
      (Real.exp_lt_exp.2 (neg_lt_neg (by linarith)))
  rw [hsplit, absVal.map_add_eq_of_lt_left hlt, absVal_of_ne_zero hW0, hord]

/-- **Example 16.6.5 of Volume 10, step 7.** `|w| = |u^{1 - 1/p}|`, that is `ν(w) = 1 - 1/p`, by Example 16.1.2: `w = ∑_{i ≥ 1} u^i a_i` with `ν(u^i a_i) = i - p^{-i}`. -/
theorem absVal_kuhlmannW :
    absVal (mapCoeff (algebraMap k κ) (kuhlmannW k p)) =
      absVal (single (1 - (p : ℝ)⁻¹) (1 : κ)) := by
  rw [absVal_mapCoeff, absVal_kuhlmannW_aux, absVal_of_ne_zero (single_ne_zero one_ne_zero),
    order_single one_ne_zero]

/-- `w` lies in `E_0`. -/
theorem mapCoeff_kuhlmannW_mem_kuhlmannBase :
    mapCoeff (algebraMap k κ) (kuhlmannW k p) ∈ kuhlmannBase k κ p := by
  rw [kuhlmannBase_eq]
  exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- `w ≠ 0`. -/
theorem mapCoeff_kuhlmannW_ne_zero : mapCoeff (algebraMap k κ) (kuhlmannW k p) ≠ 0 := by
  intro h
  have := absVal_kuhlmannW (k := k) (κ := κ) (p := p)
  rw [h, map_zero] at this
  exact (absVal_pos_of_ne_zero (single_ne_zero (one_ne_zero (α := κ)))).ne this

/-- **Example 16.6.5 of Volume 10, step 7.** `|w| = |U|`, both being `|u^{1 - 1/p}|`, so `b = w` normalizes the state `(l, U)` at `c = 0`. -/
theorem absVal_kuhlmannW_eq_defectExample (hu : u = single 1 1) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 0 < χ.order) :
    absVal (mapCoeff (algebraMap k κ) (kuhlmannW k p)) = absVal U := by
  rw [absVal_kuhlmannW, absVal_defectExample hso hU hχ, absVal_sigma_defectExample hu hso]

/-- Example 16.6.5 of Volume 10, step 7: `|T| = 1` for `T = U/w`. -/
theorem absVal_normalizedVar_defectExample (hu : u = single 1 1) (hso : s.order = -(p : ℝ)⁻¹)
    (hU : U = u * (s + χ)) (hχ : 0 < χ.order) :
    absVal (normalizedVar U 0 (mapCoeff (algebraMap k κ) (kuhlmannW k p))) = 1 :=
  absVal_normalizedVar mapCoeff_kuhlmannW_ne_zero
    (by rw [sub_zero]; exact absVal_kuhlmannW_eq_defectExample hu hso hU hχ)

/-- **Example 16.6.5 of Volume 10, step 7.** `|ã| = 1` for `ã = u^{p-1} w^{-p}`, that is `ν(ã) = 0`. -/
theorem absVal_normalizedApprox_defectExample (hu : u = single 1 1) :
    absVal (normalizedApprox p 1 (u ^ (p - 1)) 0 (mapCoeff (algebraMap k κ) (kuhlmannW k p))) =
      1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [normalizedApprox, pow_one, zero_pow hp.out.ne_zero, sub_zero, map_div₀, map_pow, map_pow,
    absVal_kuhlmannW, div_eq_one_iff_eq (pow_pos (absVal_pos_of_ne_zero
      (single_ne_zero (one_ne_zero (α := κ)))) _).ne', ← map_pow, ← map_pow, hu, single_pow,
    single_pow, one_pow, one_pow, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    Nat.cast_sub hp.out.one_le, Nat.cast_one, mul_sub, mul_one, mul_inv_cancel₀ hp0]

/-- **Example 16.6.5 of Volume 10, step 7.** The number of Definition 16.6.1 at `(c, b) = (0, w)`, `σ_1 = |T^p - ã| = |U^p - u^{p-1}| / |U|^p`, is `|u^{2 - 1/p}|`, that is `ν(σ_1) = (p + 1 - 1/p) - p(1 - 1/p) = 2 - 1/p`. -/
theorem normalizedGap_defectExample [CharP κ p] (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hso : s.order = -(p : ℝ)⁻¹) (hU : U = u * (s + χ)) (hχ : 1 ≤ χ.order) :
    normalizedGap p 1 U (u ^ (p - 1)) 0 (mapCoeff (algebraMap k κ) (kuhlmannW k p)) =
      absVal (single (2 - (p : ℝ)⁻¹) (1 : κ)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hwU := absVal_kuhlmannW_eq_defectExample (k := k) hu hso hU (by linarith)
  have hb : absVal (mapCoeff (algebraMap k κ) (kuhlmannW k p)) = absVal (U - 0) := by
    rw [sub_zero, hwU]
  have he : (p : ℝ) + 1 - (p : ℝ)⁻¹ = (2 - (p : ℝ)⁻¹) + p * (1 - (p : ℝ)⁻¹) := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hp0]
    ring
  rw [normalizedGap_eq (k := k) mapCoeff_kuhlmannW_ne_zero hb, pow_one, sub_zero,
    absVal_pow_sub_eq_defectExample hu hs hso hU hχ, ← hwU, absVal_kuhlmannW,
    div_eq_iff (pow_pos (absVal_pos_of_ne_zero (single_ne_zero (one_ne_zero (α := κ)))) _).ne',
    ← map_pow, ← map_mul, single_pow, single_mul_single, one_pow, mul_one, nsmul_eq_mul, he]

/-- **Example 16.6.5 of Volume 10, step 7.** `dist(T, E_0) = dist(U, E_0) / |w| = |u^{1/p}|`, that is `ν(dist(T, E_0)) = 1 - ν(w) = 1/p`. -/
theorem distance_normalizedVar_defectExample [IsAlgClosed (HahnSeries ℝ κ)]
    (hu : u = single 1 1)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hsd : distance (henselizationIn (kuhlmannBase k κ p)) s = 1) (hU : U = u * (s + χ))
    (hχ : 0 < χ.order) :
    distance (kuhlmannBase k κ p) (normalizedVar U 0 (mapCoeff (algebraMap k κ) (kuhlmannW k p))) =
      absVal (single (p : ℝ)⁻¹ (1 : κ)) := by
  rw [distance_normalizedVar (zero_mem _) mapCoeff_kuhlmannW_mem_kuhlmannBase
    mapCoeff_kuhlmannW_ne_zero, distance_defectExample hu hsc hsd hU hχ, absVal_kuhlmannW,
    div_eq_iff (absVal_pos_of_ne_zero (single_ne_zero (one_ne_zero (α := κ)))).ne', hu,
    ← map_mul, single_mul_single, mul_one, show (p : ℝ)⁻¹ + (1 - (p : ℝ)⁻¹) = 1 by ring]

end Singularity.Monomialization
