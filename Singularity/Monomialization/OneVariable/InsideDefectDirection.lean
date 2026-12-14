/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.InsideDefectNormalize

/-!
# The exchange direction of the dependent defect example

Example 16.6.5 of Volume 10 of the handbook, step 7, the exchange direction. The book normalizes the state `(l, U)` at `c = 0` and `b = w`, so `ã = u^{p-1} w^{-p}`, and takes the `p`-basis `u, w` of `E_0 = k(u, w)`, with the log derivation `u ∂/∂u` in the monomial coordinate `u` and `∂/∂w`. Then `u ∂ã/∂u = (p - 1) ã = -ã ≠ 0` and `∂ã/∂w = -p u^{p-1} w^{-p-1} = 0`, so the exchange direction is `u`.

* The chart `(k[u, w]_{(u, w)}; u; w; )` of `E_0`, with the monomial coordinate `u = t`, the non-monomial coordinate `w` and no residue coordinates, is the chart of Example 20.1.10(1) at the point `w` (`kuhlmannChart`). It is a monomial chart of `E_0`, so a regular local chart, when `Ω` is algebraically closed: `w` has value `1 - 1/p > 0`, rational exponents and coefficients in `k`, and it is transcendental over `k(u)` by Example 16.1.2, fact 2 (`isMonomialChart_kuhlmannChart`).
* In any regular local chart of `E_0` of this shape, the log-dual derivations of Lemma 13.3.6 are `d_u = u ∂/∂u` and `d_w = ∂/∂w`, and they take the values `d_u(ã) = -ã` and `d_w(ã) = 0` (`logDual_u_defectApprox`, `logDual_w_defectApprox`). Both kill `w^p` in characteristic `p`, so `d(ã) = d(u^{p-1}) / w^p`.
* As `|ã| = 1`, `u` is an exchange direction of `ã` in the sense of Definition 16.6.2(a), and the only one (`isExchangeDirection_defectApprox_iff`, `isExchangeDirection_defectExample`).

## Main definitions

* `kuhlmannChart k κ p`: the chart `(k[u, w]_{(u, w)}; u; w; )` of `E_0`.
* `kuhlmannChartU` and `kuhlmannChartW`: the indices of the coordinates `u` and `w`.
* `defectApprox k κ p`: the normalized approximant `ã = u^{p-1} w^{-p}` at `(c, b) = (0, w)`, as an element of `E_0`.

## Main results

* `isMonomialChart_kuhlmannChart`: `kuhlmannChart k κ p` is a monomial chart of `E_0`.
* `defectApprox_eq`: `ã = u^{p-1} / w^p` in `E_0`.
* `logDual_u_defectApprox` and `logDual_w_defectApprox`: `d_u(ã) = -ã` and `d_w(ã) = 0`.
* `isExchangeDirection_defectApprox_iff`: `u` is the only exchange direction of `ã`.
* `isExchangeDirection_defectExample`: step 7, the exchange direction is `u`.
-/

open HahnSeries

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase IsRegularLocalChart

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

variable (k κ p) in
/-- Example 16.6.5 of Volume 10, step 7: the chart `(k[u, w]_{(u, w)}; u; w; )` of `E_0 = k(u, w)`, with the monomial coordinate `u = t`, the non-monomial coordinate `w` and no residue coordinates. -/
noncomputable abbrev kuhlmannChart : Chart k κ :=
  chart k (mapCoeff (algebraMap k κ) (kuhlmannW k p))

/-- The index of the monomial coordinate `u` of `kuhlmannChart k κ p`. -/
abbrev kuhlmannChartU : (kuhlmannChart k κ p).Idx :=
  .inl ⟨0, Nat.one_pos⟩

/-- The index of the non-monomial coordinate `w` of `kuhlmannChart k κ p`. -/
abbrev kuhlmannChartW : (kuhlmannChart k κ p).Idx :=
  .inr (.inl ⟨0, Nat.one_pos⟩)

/-- The coordinates of `kuhlmannChart k κ p` are `u` and `w`. -/
theorem kuhlmannChart_idx (i : (kuhlmannChart k κ p).Idx) :
    i = kuhlmannChartU ∨ i = kuhlmannChartW := by
  rcases i with i | i | i
  · left
    have h : (i : ℕ) < 1 := i.2
    exact congrArg Sum.inl (Fin.ext (by show (i : ℕ) = 0; omega))
  · right
    have h : (i : ℕ) < 1 := i.2
    exact congrArg (fun j => Sum.inr (Sum.inl j)) (Fin.ext (by show (i : ℕ) = 0; omega))
  · have h : (i : ℕ) < 0 := i.2
    exact absurd h (Nat.not_lt_zero _)

/-- **Example 16.6.5 of Volume 10, step 7.** Let `Ω` be algebraically closed. The chart `(k[u, w]_{(u, w)}; u; w; )` is a monomial chart of `E_0`, the chart of Example 20.1.10(1) at the point `w`: `w` has value `1 - 1/p > 0`, rational exponents and coefficients in `k`, and it is transcendental over `k(u)` by Example 16.1.2, fact 2. -/
theorem isMonomialChart_kuhlmannChart [IsAlgClosed (HahnSeries ℝ κ)] :
    IsMonomialChart (kuhlmannBase k κ p) (kuhlmannChart k κ p) := by
  have hW : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => single (1 : ℝ) (1 : κ)))
      (mapCoeff (algebraMap k κ) (kuhlmannW k p)) := by
    rw [Set.range_const]
    exact IntermediateField.transcendental_adjoin_iff.1 transcendental_kuhlmannW
  have hpos : (0 : ℝ) < 1 - (p : ℝ)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have hw1 : absVal (mapCoeff (algebraMap k κ) (kuhlmannW k p)) < 1 := by
    rw [absVal_kuhlmannW]
    exact absVal_lt_one_of_order_pos (by rw [order_single one_ne_zero]; exact hpos)
  rw [kuhlmannBase_eq k κ p]
  exact isMonomialChart_pointChart
    (T := {single (1 : ℝ) (1 : κ), mapCoeff (algebraMap k κ) (kuhlmannW k p)})
    (Set.insert_subset_iff.2 ⟨x_mem_ratSeries,
      Set.singleton_subset_iff.2 (kuhlmannH_subset_ratSeries (mapCoeff_kuhlmannW_mem κ))⟩)
    (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
    (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))
    (by rw [order_x]; exact one_pos) hw1 transcendental_x hW

variable (k κ p) in
/-- Example 16.6.5 of Volume 10, step 7: the normalized approximant `ã = u^{p-1} w^{-p}` of Definition 16.6.1 at `(c, b) = (0, w)`, for `a = u^{p-1}` and `u = t`, as an element of `E_0`. -/
noncomputable def defectApprox : kuhlmannBase k κ p :=
  ⟨normalizedApprox p 1 (single (1 : ℝ) (1 : κ) ^ (p - 1)) 0
      (mapCoeff (algebraMap k κ) (kuhlmannW k p)),
    normalizedApprox_mem (pow_mem single_one_mem_kuhlmannBase _) (zero_mem _)
      mapCoeff_kuhlmannW_mem_kuhlmannBase⟩

/-- `|ã| = 1`. -/
theorem absVal_defectApprox :
    absVal ((defectApprox k κ p : kuhlmannBase k κ p) : HahnSeries ℝ κ) = 1 :=
  absVal_normalizedApprox_defectExample rfl

section Chart

variable (hC : IsRegularLocalChart (kuhlmannBase k κ p) (kuhlmannChart k κ p))
include hC

/-- `ã = u^{p-1} / w^p` in `E_0`, in the coordinates of a regular local chart `(R; u; w; )`. -/
theorem defectApprox_eq : defectApprox k κ p =
    coordIn hC kuhlmannChartU ^ (p - 1) / coordIn hC kuhlmannChartW ^ p := by
  apply Subtype.ext
  rw [IntermediateField.coe_div, IntermediateField.coe_pow, IntermediateField.coe_pow,
    coe_coordIn, coe_coordIn]
  show (single (1 : ℝ) (1 : κ) ^ (p - 1) - 0 ^ p ^ 1) /
      mapCoeff (algebraMap k κ) (kuhlmannW k p) ^ p ^ 1 = _
  rw [pow_one, zero_pow hp.out.ne_zero, sub_zero]
  rfl

/-- `d_u = u ∂/∂u` and `d_w = ∂/∂w` both kill `w^p`, in characteristic `p`. -/
theorem logDual_pow_kuhlmannChartW (j : (kuhlmannChart k κ p).Idx) :
    logDual hC j (coordIn hC kuhlmannChartW ^ p) = 0 := by
  have : CharP (kuhlmannBase k κ p) p :=
    charP_of_injective_algebraMap (algebraMap k (kuhlmannBase k κ p)).injective p
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- `d(ã) = d(u^{p-1}) / w^p` for `d = d_u` and `d = d_w`. -/
theorem logDual_defectApprox (j : (kuhlmannChart k κ p).Idx) :
    logDual hC j (defectApprox k κ p) =
      (coordIn hC kuhlmannChartW ^ p)⁻¹ * logDual hC j (coordIn hC kuhlmannChartU ^ (p - 1)) := by
  rw [defectApprox_eq hC, Derivation.leibniz_div_const _ _ _ (logDual_pow_kuhlmannChartW hC j),
    smul_eq_mul]

/-- **Example 16.6.5 of Volume 10, step 7.** The log derivation `d_u = u ∂/∂u` in the monomial coordinate `u` has `d_u(ã) = (p - 1) ã = -ã`. -/
theorem logDual_u_defectApprox :
    logDual hC kuhlmannChartU (defectApprox k κ p) = -defectApprox k κ p := by
  have : CharP (kuhlmannBase k κ p) p :=
    charP_of_injective_algebraMap (algebraMap k (kuhlmannBase k κ p)).injective p
  have h1 : ((p - 1 : ℕ) : kuhlmannBase k κ p) = -1 := by
    rw [Nat.cast_sub hp.out.one_lt.le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  rw [logDual_defectApprox hC, Derivation.leibniz_pow, logDual_coord, ite_eq_left rfl,
    show normalizerIn hC kuhlmannChartU = coordIn hC kuhlmannChartU from rfl, nsmul_eq_mul, h1,
    smul_eq_mul, pow_sub_one_mul hp1, defectApprox_eq hC, div_eq_mul_inv]
  ring

/-- **Example 16.6.5 of Volume 10, step 7.** The derivation `d_w = ∂/∂w` has `d_w(ã) = -p u^{p-1} w^{-p-1} = 0`. -/
theorem logDual_w_defectApprox : logDual hC kuhlmannChartW (defectApprox k κ p) = 0 := by
  rw [logDual_defectApprox hC, Derivation.leibniz_pow, logDual_coord,
    ite_eq_right Sum.inl_ne_inr, smul_zero, smul_zero, mul_zero]

/-- **Example 16.6.5 of Volume 10, step 7.** In a regular local chart `(R; u; w; )` of `E_0`, `u` is the only exchange direction of `ã` (Definition 16.6.2(a)): `|d_u(ã)| = |ã| = 1` and `d_w(ã) = 0`. -/
theorem isExchangeDirection_defectApprox_iff (i : (kuhlmannChart k κ p).Idx) :
    IsExchangeDirection hC (defectApprox k κ p) i ↔ i = kuhlmannChartU := by
  have hu : absVal ((logDual hC kuhlmannChartU (defectApprox k κ p) : kuhlmannBase k κ p) :
      HahnSeries ℝ κ) = 1 := by
    rw [logDual_u_defectApprox hC, IntermediateField.coe_neg, Valuation.map_neg,
      absVal_defectApprox]
  have hw : absVal ((logDual hC kuhlmannChartW (defectApprox k κ p) : kuhlmannBase k κ p) :
      HahnSeries ℝ κ) = 0 := by
    rw [logDual_w_defectApprox hC, IntermediateField.coe_zero, map_zero]
  constructor
  · intro h
    rcases kuhlmannChart_idx i with rfl | rfl
    · rfl
    · exact absurd h.1 (by rw [hw]; exact lt_irrefl 0)
  · rintro rfl
    refine ⟨by rw [hu]; exact one_pos, fun i' => ?_⟩
    rcases kuhlmannChart_idx i' with rfl | rfl
    · exact le_rfl
    · rw [hw, hu]
      exact zero_le_one

end Chart

/-- **Example 16.6.5 of Volume 10, step 7.** Let `Ω` be algebraically closed. In the regular local chart `(k[u, w]_{(u, w)}; u; w; )` of `E_0`, with the log derivation `u ∂/∂u` and `∂/∂w`, the normalized approximant `ã = u^{p-1} w^{-p}` has the exchange direction `u`, and no other. -/
theorem isExchangeDirection_defectExample [IsAlgClosed (HahnSeries ℝ κ)] :
    IsExchangeDirection isMonomialChart_kuhlmannChart.toIsRegularLocalChart
        (defectApprox k κ p) (kuhlmannChartU (k := k) (κ := κ) (p := p)) ∧
      ∀ i, IsExchangeDirection isMonomialChart_kuhlmannChart.toIsRegularLocalChart
        (defectApprox k κ p) i → i = kuhlmannChartU :=
  ⟨(isExchangeDirection_defectApprox_iff _ _).2 rfl,
    fun i => (isExchangeDirection_defectApprox_iff _ i).1⟩

end Singularity.Monomialization
