/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3ToricChartData
import Singularity.Valuation.T7RamifiedStep
import Singularity.Valuation.ToricStepRegular

/-!
# The toric chart is a good ring

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It closes gap G1 of the design note D12-assembly-plan.md. Box D7 gives the toric chart `R` of Proposition 7.5.27 of Volume 9 as `IsToricChartData v x z c t`. Theorem 6.7.4 (box D8) needs a good ring in the sense of Definition 3.50.1, `IsGoodRing V R ξ t`. This file proves that the toric chart is a good ring, with the parameters `x_1, ..., x_m` and `t` (link L5 of the note A11).

## Main results

* `T3ChartGoodRing.hasFreeValues_chartX`: for a cone basis `B` of Lemma 7.5.26, the values of the parameters `x_j = ev(X^{β_j})` are linearly independent (Proposition 7.5.27, part 3).
* `T3ChartGoodRing.hasFreeValues_chartX_evOf`: the same for the chart of box D7, built from the units `g` and the weight of the data (D1).
* `T3ChartGoodRing.isGoodRing`: Proposition 7.5.27 and Definition 3.50.1. If `A' = k[x, z^{±1}]` generates `E`, `trdeg_k E = m + 1` and the values of the `x_j` are linearly independent, then the chart ring `R` is a good ring for each valuation subring `V` equivalent to `v`, with the parameters `x_1, ..., x_m` and `t`.

## The proof

`T3ToricChart.IsToricChartData.isRegularLocalRing` gives that `R` is a regular local ring of dimension `m + 1`, essentially of finite type over `k`, with the fraction field `E`. `T3ToricChart.IsToricChartData.maximalIdeal_eq` gives that `(t, x_1, ..., x_m)` generates the maximal ideal. These are at most `m + 1` elements, so by the theorem of Krull (`ToricStepRegular.isRegularSystemOfParameters_union_of_card_le`) they are distinct and form a regular system of parameters. The elements of `R` have `v ≤ 1`, and the nonunits have `v < 1`. For the values, `v(x^a) = 1` gives `∑ a_j w(β_j) = 0`, and the `w(β_j)` are linearly independent over `ℚ`.

## The scope

* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.5: Lemma 7.5.26 and Proposition 7.5.27 (Proposition 3.47.5 of Section 3.47); Definition 3.50.1 (a good ring); Section 6.7: Theorem 6.7.4.
* The research notes on Target T3: A11 (links L4 and L5) and D12-assembly-plan.md (gap G1).
-/

open IsLocalRing Module

namespace Singularity

namespace T3ChartGoodRing

open T3ToricChart T3ToricChartData T1DescentAssembly

section FreeValues

variable {E : Type*} [Field E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {M : Type*} [AddCommGroup M] {m : ℕ} {κ : Type*}

/-- **The values of the parameters are free** (Volume 9, Proposition 7.5.27, part 3, with Lemma 7.5.26). Let `B` be a cone basis for the weight `w`, and let `ev` map each `a` with `v(ev(X^a)) = 1` to a weight `w(a) = 0`. Then the values of the parameters `x_j = ev(X^{β_j})` are linearly independent for each valuation subring `V` equivalent to `v`. -/
theorem hasFreeValues_chartX {v : Valuation E Γ₀} {V : ValuationSubring E}
    (hV : v.IsEquiv V.valuation) {w : M →ₗ[ℤ] ℝ} {r : κ → M} {W : Set M}
    {B : Basis (Fin m ⊕ κ) ℤ M} (hB : IsConeBasis w r W B) {ev : Multiplicative M →* Eˣ}
    (hw : ∀ a, v (ev (Multiplicative.ofAdd a) : E) = 1 → w a = 0) :
    HasFreeValues V (chartX B ev) := by
  intro a ha
  have hmon : laurentMonomial (chartX B ev) a =
      (ev (Multiplicative.ofAdd (∑ j, a j • B (Sum.inl j))) : E) := by
    simp [laurentMonomial, chartX, ofAdd_sum, ofAdd_zsmul, map_prod, map_zpow, Units.coe_prod,
      Units.val_zpow_eq_zpow_val]
  have h1 : v (laurentMonomial (chartX B ev) a) = 1 := hV.eq_one_iff_eq_one.2 ha
  have h2 := hw _ (hmon ▸ h1)
  rw [map_sum] at h2
  simp only [map_zsmul, zsmul_eq_mul] at h2
  have hli := Fintype.linearIndependent_iff.1 hB.linearIndependent (fun j => (a j : ℚ))
    (by
      simp only [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Rat.smul_def, Rat.cast_intCast])
  funext j
  exact_mod_cast hli j

/-- **The values of the parameters of the chart of box D7 are free.** The weight `w` of the data (D1) of Volume 9, Section 7.5, has `w(a) = 0` when `v(ev(X^a)) = 1`, so `hasFreeValues_chartX` applies to a cone basis of Lemma 7.5.26 for it. -/
theorem hasFreeValues_chartX_evOf {θ : Γ₀ →*₀ NNReal} (hθ : StrictMono θ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ} {v : Valuation E Γ₀} {V : ValuationSubring E}
    (hV : v.IsEquiv V.valuation) {g : ι ⊕ Fin n → Eˣ} {r : κ → ι ⊕ Fin n → ℤ}
    {W : Set (ι ⊕ Fin n → ℤ)} {B : Basis (Fin m ⊕ κ) ℤ (ι ⊕ Fin n → ℤ)}
    (hB : IsConeBasis (dataWeight θ v g) r W B) : HasFreeValues V (chartX B (evOf g)) :=
  hasFreeValues_chartX hV hB fun a ha => (dataWeight_eq_zero_iff hθ g a).2 ha

end FreeValues

section GoodRing

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {m : ℕ} {κ : Type*} [Finite κ]
  {v : Valuation E Γ₀} {x : Fin m → E} {z : κ → E} {c : κ → k} {t : E}

open scoped Classical in
/-- **The toric chart is a good ring** (Volume 9, Proposition 7.5.27 and Definition 3.50.1, link L5 of the note A11). Let `x`, `z`, `c` and `t` be the data of the toric chart for `v`, let `A' = k[x, z^{±1}]` generate `E` as a field, let `trdeg_k E = m + 1`, and let `V` be a valuation subring of `E` equivalent to `v` for which the values of `x_1, ..., x_m` are linearly independent. Then the chart ring `R` is a good ring for `V` with the parameters `x_1, ..., x_m` and `t`. -/
theorem isGoodRing (h : IsToricChartData v x z c t) {V : ValuationSubring E}
    (hV : v.IsEquiv V.valuation)
    (hgen : IntermediateField.adjoin k (toricAlgebra k x z : Set E) = ⊤)
    (htr : Algebra.trdeg k E = m + 1) (hfree : HasFreeValues V x) :
    IsGoodRing V (chartRing v (toricAlgebra k x z)) (fun i => h.params (some i))
      (h.params none) := by
  set R := chartRing v (toricAlgebra k x z)
  obtain ⟨hreg, hdim, hess, hfr⟩ := h.isRegularLocalRing hgen (by rw [Fintype.card_fin]; exact htr)
  obtain ⟨hmax, -⟩ := h.maximalIdeal_eq
  have hset : (((({h.params none} : Finset R) ∪ Finset.univ.image fun i => h.params (some i)) :
      Finset R) : Set R) = Set.range h.params := by
    ext y
    simp only [Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Option.exists]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (h1 | ⟨i, rfl⟩)
      · exact Or.inl h1.symm
      · exact Or.inr ⟨i, rfl⟩
  obtain ⟨hdisj, hrsp, hcard, -⟩ := isRegularSystemOfParameters_union_of_card_le (S := R)
    (D := m + 1) (t := {h.params none}) (s := Finset.univ.image fun i => h.params (some i)) (by rw [hdim, Fintype.card_fin]; exact_mod_cast le_rfl)
    (by rw [hmax]; exact congrArg Ideal.span (by convert hset))
    (by
      rw [Finset.card_singleton]
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
        (f := fun i => h.params (some i))
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega)
  have hinj : Function.Injective fun i => h.params (some i) := by
    have hc : (Finset.univ.image fun i => h.params (some i)).card = (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_singleton] at hcard
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    intro i j hij
    exact Finset.card_image_iff.1 hc (Finset.mem_coe.2 (Finset.mem_univ i))
      (Finset.mem_coe.2 (Finset.mem_univ j)) hij
  refine ⟨hreg, hess, hfr, fun a => ?_, fun a ha => ?_, hinj, ?_, ?_, fun a ha => hfree a ha⟩
  · exact (V.valuation_le_one_iff _).1 (hV.le_one_iff_le_one.1 (le_one_of_mem_chartRing h.le_one a.2))
  · exact hV.lt_one_iff_lt_one.1
      ((mem_maximalIdeal_chartRing_iff h.le_one a).1 ((mem_maximalIdeal a).2 (mem_nonunits_iff.2 ha)))
  · rintro ⟨i, hi⟩
    exact Finset.disjoint_left.1 hdisj (Finset.mem_singleton_self _)
      (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · rw [Finset.insert_eq]
    convert hrsp

end GoodRing

end T3ChartGoodRing

end Singularity
