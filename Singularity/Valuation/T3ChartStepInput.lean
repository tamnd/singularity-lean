/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3ChartGoodRing
import Singularity.Valuation.T3ChartReindex
import Singularity.Valuation.T3GoodRingStep

/-!
# From the adapted chart to the input of Theorem 6.7.4

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It closes gap G2 of the design note D12-assembly-plan.md. Box D7 gives a toric chart `R` for a valuation `v` with `J_R(x^{-δ} D') = R` (links L4 to L8 of the note A11). Theorem 6.7.4 (box D8) takes a good ring for a valuation subring `V`, its parameters as elements of `R`, and a derivation that kills `F`. This file builds the input of Theorem 6.7.4 from the chart, for each `V` equivalent to `v`, and so gives HR(`F`) (link L9).

## Main results

* `logModule_eq_span_one_of_eq`: the condition `J_R(D) = R` does not depend on the form of the ring `R`.
* `stepInput`: the data `R`, `ξ`, `t`, `D` of `T3GoodRingStepForm.GoodRingStepInput` from a toric chart with `J_R(x^{-δ} D') = R`.
* `hasRationalHenselianSubfield_of_chart`: Theorem 6.7.4 for the chart. HR(`F`) holds for the restriction of `V` to `F`.
* `hasRationalHenselianSubfield_of_chart_comp_equiv`: the same when the parameters of the chart are indexed by a type `ι` with `Fin m ≃ ι` (gap G3), as for the chart of box D7.

## The proof

`T3ChartGoodRing.isGoodRing` (gap G1) gives the good ring. The derivation `D = x^{-δ} D'` kills `F` when `D'` kills `F`. Theorem 6.7.4 is `T3GoodRingStep.goodRingStepStatement`.

## The scope

* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.5: Proposition 7.5.27; Definition 3.50.1; Section 6.7: Theorem 6.7.4.
* The research notes on Target T3: A11 (links L5 to L9) and D12-assembly-plan.md (gaps G1, G2 and G3).
-/

open IsLocalRing

universe u

namespace Singularity

namespace T3ChartStepInput

open T3ToricChart T3ToricChartData T1DescentAssembly T3Assembly T3StepDerivationAlgebra
  T3LogDerivationModule T3GoodRingStepForm T3ChartReindex

section Eq

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*}

/-- **`J_R(D) = R` along an equality of rings.** -/
theorem logModule_eq_span_one_of_eq {R R' : Subalgebra k K} (hR : R = R') {D : Derivation k K K}
    {x : ι → K} {t : K} (h : logModule R D x t = Submodule.span R {1}) :
    logModule R' D x t = Submodule.span R' {1} := by
  subst hR
  exact h

end Eq

section Input

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {m : ℕ} {κ : Type*} [Finite κ]
  {v : Valuation K Γ₀} {x : Fin m → K} {z : κ → K} {c : κ → k} {t : K}

/-- **The input of Theorem 6.7.4 from the chart** (links L5 to L8 of the note A11). Let `x`, `z`, `c` and `t` be the data of a toric chart for `v`, let `A' = k[x, z^{±1}]` generate `K`, let `trdeg_k K = m + 1`, and let `V` be a valuation subring equivalent to `v` for which the values of the `x_j` are free. Let `K/F` be a step of degree `p`, let `D'` kill `F`, and let `J_R(x^{-δ} D') = R`. Then the chart ring, its parameters and `x^{-δ} D'` are the input of Theorem 6.7.4. -/
noncomputable def stepInput {p : ℕ} (h : IsToricChartData v x z c t) {V : ValuationSubring K}
    (hV : v.IsEquiv V.valuation)
    (hgen : IntermediateField.adjoin k (toricAlgebra k x z : Set K) = ⊤)
    (htr : Algebra.trdeg k K = m + 1) (hfree : HasFreeValues V x) {F : IntermediateField k K}
    (hF : IsPStep F K p) (D' : Derivation k K K) (hD'F : ∀ a ∈ F, D' a = 0) (δ : Fin m → ℤ)
    (hJ : logModule (chartRing v (toricAlgebra k x z)) ((∏ j, x j ^ δ j)⁻¹ • D') x t =
      Submodule.span (chartRing v (toricAlgebra k x z)) {1}) :
    GoodRingStepInput p m V F where
  R := chartRing v (toricAlgebra k x z)
  ξ i := h.params (some i)
  t := h.params none
  D := (∏ j, x j ^ δ j)⁻¹ • D'
  isGoodRing := T3ChartGoodRing.isGoodRing h hV hgen htr hfree
  isPStep := hF
  apply_eq_zero a ha := by rw [Derivation.smul_apply, hD'F a ha, smul_zero]
  logModule_eq := hJ

end Input

section HR

variable {p m : ℕ} {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [CharP K p] [Field Ω]
  [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {κ : Type*} [Finite κ]
  {v : Valuation K Γ₀} {z : κ → K} {c : κ → k} {t : K}
  {V : ValuationSubring K} {W : ValuationSubring Ω} [Algebra k V] [IsScalarTower k V K]
  {F : IntermediateField k K}

/-- **Theorem 6.7.4 for the chart** (link L9 of the note A11). With the data of `stepInput`, let `V` have rank 1 and residue field `k`, and let `W` extend `V` to an algebraically closed field `Ω`. Then HR(`F`) holds for the restriction of `V` to `F`. -/
theorem hasRationalHenselianSubfield_of_chart (hp : p.Prime) {x : Fin m → K}
    (h : IsToricChartData v x z c t) (hV : v.IsEquiv V.valuation)
    (hgen : IntermediateField.adjoin k (toricAlgebra k x z : Set K) = ⊤)
    (htr : Algebra.trdeg k K = m + 1) (hfree : HasFreeValues V x) (hF : IsPStep F K p)
    (D' : Derivation k K K) (hD'F : ∀ a ∈ F, D' a = 0) (δ : Fin m → ℤ)
    (hJ : logModule (chartRing v (toricAlgebra k x z)) ((∏ j, x j ^ δ j)⁻¹ • D') x t =
      Submodule.span (chartRing v (toricAlgebra k x z)) {1})
    (hW : W.comap (algebraMap K Ω) = V) (hVd : ringKrullDim V = 1)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) :
    HasRationalHenselianSubfield m k F (V.comap (algebraMap F K)) W :=
  (stepInput h hV hgen htr hfree hF D' hD'F δ hJ).hasRationalHenselianSubfield
    (T3GoodRingStep.goodRingStepStatement p m) hp hW hVd hres

/-- **Theorem 6.7.4 for a chart with other indices** (gap G3). The same as `hasRationalHenselianSubfield_of_chart` when the parameters `x` of the chart are indexed by a type `ι` with `e : Fin m ≃ ι`, as for the chart of box D7 (indexed by `Fin (finrank ℤ _)`). -/
theorem hasRationalHenselianSubfield_of_chart_comp_equiv (hp : p.Prime) {ι : Type*} [Fintype ι]
    {x : ι → K} (e : Fin m ≃ ι) (h : IsToricChartData v x z c t) (hV : v.IsEquiv V.valuation)
    (hgen : IntermediateField.adjoin k (toricAlgebra k x z : Set K) = ⊤)
    (htr : Algebra.trdeg k K = m + 1) (hfree : HasFreeValues V (x ∘ e)) (hF : IsPStep F K p)
    (D' : Derivation k K K) (hD'F : ∀ a ∈ F, D' a = 0) (δ : ι → ℤ)
    (hJ : logModule (chartRing v (toricAlgebra k x z)) ((∏ j, x j ^ δ j)⁻¹ • D') x t =
      Submodule.span (chartRing v (toricAlgebra k x z)) {1})
    (hW : W.comap (algebraMap K Ω) = V) (hVd : ringKrullDim V = 1)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) :
    HasRationalHenselianSubfield m k F (V.comap (algebraMap F K)) W := by
  have hprod : ∏ j, (x ∘ e) j ^ (δ ∘ e) j = ∏ j, x j ^ δ j :=
    e.prod_comp fun j => x j ^ δ j
  refine hasRationalHenselianSubfield_of_chart (x := x ∘ e) (δ := δ ∘ e) hp
    (isToricChartData_comp_equiv h e) hV (by rw [toricAlgebra_comp_equiv]; exact hgen) htr hfree
    hF D' hD'F ?_ hW hVd hres
  rw [hprod, logModule_comp_equiv]
  exact logModule_eq_span_one_of_eq (chartRing_comp_equiv v x z e).symm hJ

end HR

end T3ChartStepInput

end Singularity
