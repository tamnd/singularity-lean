/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelCore

/-!
# The level step of a key polynomial chain

Item LC1b of the proof of Statement C. A level step applies Lemma V to the current level coordinate `u = y_{j₀}` of a monomial chart `C` of `L`. Since `y_{j₀}` already lies in `L`, the field and the numbers of coordinates do not change: the old level coordinate becomes the monomial `ϖ^n ζ^γ` with all `γ_j ≥ 1`, and its place among the non-monomial coordinates is taken by `Y = h(ϖ)`, where `ϖ = y_{j₀}^N / z^ν`.

**The chart.** `Chart.levelBase j₀ ϖ Y` is `C.exchangeBase ϖ Y` with `y_{j₀}` replaced by `Y` instead of `Y` appended, and the level step is its refinement by `ζ`. It has the same model, hence the same ring, as the chart of Lemma V for `u = y_{j₀}`, and the same monomial coordinates; so monomials, adapted monomials and monomial denominators carry over from the core lemmas of Lemma V.

**(C1).** An element of `A[ϖ]` of absolute value less than `1` lies in `(z, y, Y)` (`isInCoordIdeal_exchangeBase`). Each `z_i` and the old `y_{j₀}` is `ϖ^n ζ^β` of absolute value less than `1`, so it lies in `(ζ)` (`exists_eq_sum_mul_of_eq_mul_prod`); the other `y_j` and `Y` are coordinates of the level step. Then `isMonomialChart_refine_of_isInCoordIdeal` gives a monomial chart of `L`.

## Main results

* `Charts.Chart.levelBase` and `Charts.levelChartStep`: the level step, with `ring_levelChartStep` and `z_levelChartStep`.
* `Charts.IsLevelStepData` and `Charts.IsMonomialChart.exists_isLevelStepData`: core exchange data for `y_{j₀}` with positive exponents.
* `Charts.IsLevelStepData.isMonomialChart`: a level step is a monomial chart of the same field.
* `Charts.IsLevelStepData.isMonomial_y`, `.isMonomial_of_isMonomial`, `.isAdapted` and `.hasMonomialDenominators`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The base of a level step: the model `A[ϖ]`, the monomial coordinates `z`, the non-monomial coordinates `y` with `y_{j₀}` replaced by `Y`, and the residue coordinates `w`. Only the coordinate list differs from `C.exchangeBase ϖ Y`. -/
noncomputable def Chart.levelBase (C : Chart k κ) (j₀ : Fin C.c) (ϖ Y : HahnSeries ℝ κ) :
    Chart k κ where
  model := Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ {ϖ})
  r := C.r
  c := C.c
  s := C.s
  z := C.z
  y := Function.update C.y j₀ Y
  w := C.w

theorem Chart.levelBase_y (C : Chart k κ) (j₀ : Fin C.c) (ϖ Y : HahnSeries ℝ κ) :
    (C.levelBase j₀ ϖ Y).y = Function.update C.y j₀ Y := rfl

/-- The level step of `C` at the level coordinate `y_{j₀}`: with `ϖ = y_{j₀}^N / z^ν`, the refinement of `C.levelBase j₀ ϖ (h(ϖ))` by `ζ` and `w'`. Its model is `A[ϖ][ζ]` and its non-monomial coordinates are `y` with `y_{j₀}` replaced by `h(ϖ)`. -/
noncomputable def levelChartStep (C : Chart k κ) (j₀ : Fin C.c) (N : ℕ) (ν : Fin C.r → ℤ)
    (h : Polynomial (HahnSeries ℝ κ)) (ζ : Fin C.r → HahnSeries ℝ κ)
    (w' : Fin C.s → HahnSeries ℝ κ) : Chart k κ :=
  (C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν) (h.eval (exchangeUnit C (C.y j₀) N ν))).refine
    ζ w'

variable {C : Chart k κ} {u : HahnSeries ℝ κ} {N : ℕ} {ν : Fin C.r → ℤ}
  {h : Polynomial (HahnSeries ℝ κ)} {ζ : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}

/-- The chart of Lemma V is the refinement of `C.exchangeBase ϖ (h(ϖ))` by `ζ`. -/
theorem exchangeChart_eq_refine : exchangeChart C u N ν h ζ w' =
    (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).refine ζ w' :=
  C.exchange_eq_refine _ _ _ _

variable {j₀ : Fin C.c}

/-- The level step and the chart of Lemma V for `u = y_{j₀}` have the same model. -/
theorem model_levelChartStep :
    (levelChartStep C j₀ N ν h ζ w').model = (exchangeChart C (C.y j₀) N ν h ζ w').model := by
  rw [exchangeChart_eq_refine]
  rfl

/-- The level step and the chart of Lemma V for `u = y_{j₀}` have the same ring. -/
theorem ring_levelChartStep :
    (levelChartStep C j₀ N ν h ζ w').ring = (exchangeChart C (C.y j₀) N ν h ζ w').ring :=
  congrArg localRing model_levelChartStep

/-- The monomial coordinates of the level step are `ζ`. -/
theorem z_levelChartStep : (levelChartStep C j₀ N ν h ζ w').z = ζ := rfl

theorem ζ_mem_levelChartStep_ring (j : Fin C.r) : ζ j ∈ (levelChartStep C j₀ N ν h ζ w').ring :=
  mem_localRing_of_mem (z_mem_refine_model (C := C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν)
    (h.eval (exchangeUnit C (C.y j₀) N ν))) (z' := ζ) (w' := w') j)

theorem isMonomial_levelChartStep_iff {x : HahnSeries ℝ κ} :
    IsMonomial (levelChartStep C j₀ N ν h ζ w') x ↔
      IsMonomial (exchangeChart C (C.y j₀) N ν h ζ w') x := by
  rw [exchangeChart_eq_refine]
  exact Iff.rfl

theorem isAdapted_levelChartStep_iff {x : HahnSeries ℝ κ} :
    IsAdapted (levelChartStep C j₀ N ν h ζ w') x ↔
      IsAdapted (exchangeChart C (C.y j₀) N ν h ζ w') x := by
  rw [exchangeChart_eq_refine]
  exact Iff.rfl

theorem hasMonomialDenominators_levelChartStep_iff {B : Set (HahnSeries ℝ κ)} :
    HasMonomialDenominators (levelChartStep C j₀ N ν h ζ w') B ↔
      HasMonomialDenominators (exchangeChart C (C.y j₀) N ν h ζ w') B := by
  rw [exchangeChart_eq_refine]
  exact Iff.rfl

/-- **Level step data**: core exchange data for `u = y_{j₀}`, with all exponents of `y_{j₀}` in `ζ` at least `1`, so that the old level coordinate lies in `(ζ)`. -/
structure IsLevelStepData (C : Chart k κ) (j₀ : Fin C.c) (N : ℕ) (ν : Fin C.r → ℤ)
    (h : Polynomial (HahnSeries ℝ κ)) (ζ : Fin C.r → HahnSeries ℝ κ)
    (w' : Fin C.s → HahnSeries ℝ κ) : Prop extends IsExchangeCore C (C.y j₀) N ν h ζ w' where
  y_eq_pos : ∃ (γ : Fin C.r → ℕ) (n : ℤ), (∀ j, 1 ≤ γ j) ∧
    C.y j₀ = exchangeUnit C (C.y j₀) N ν ^ n * ∏ j, ζ j ^ γ j

/-- Level step data exist for `N ≥ 1`, `gcd(N, ν) = 1`, `|y_{j₀}^N / z^ν| = 1`, a residue polynomial `h` of `ϖ` and the residue of `ϖ` separable over `k(res w)` (`IsMonomialChart.exists_isExchangeCore` with `|y_{j₀}| < 1`). -/
theorem IsMonomialChart.exists_isLevelStepData {L : IntermediateField k (HahnSeries ℝ κ)}
    (hC : IsMonomialChart L C) (j₀ : Fin C.c) (hN : 0 < N)
    (hgcd : ∀ d : ℤ, d ∣ (N : ℤ) → (∀ i, d ∣ ν i) → IsUnit d)
    (h1 : absVal (exchangeUnit C (C.y j₀) N ν) = 1)
    (hh : IsResidueMinpoly C (exchangeUnit C (C.y j₀) N ν) h)
    (hsep : IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (C.w l)))
      (residue (exchangeUnit C (C.y j₀) N ν))) :
    ∃ ζ : Fin C.r → HahnSeries ℝ κ, IsLevelStepData C j₀ N ν h ζ C.w := by
  obtain ⟨ζ, hX, γ, n, hγ, hy⟩ :=
    hC.exists_isExchangeCore (hC.absVal_y_lt_one j₀) hN hgcd h1 hh hsep
  exact ⟨ζ, { toIsExchangeCore := hX, y_eq_pos := ⟨γ, n, hγ, hy⟩ }⟩

namespace IsLevelStepData

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- `ϖ` is a unit of the ring of the level step. -/
theorem isUnitIn_exchangeUnit (hX : IsLevelStepData C j₀ N ν h ζ w') :
    IsUnitIn (levelChartStep C j₀ N ν h ζ w').ring (exchangeUnit C (C.y j₀) N ν) := by
  rw [ring_levelChartStep]
  exact hX.toIsExchangeCore.isUnitIn_exchangeUnit

/-- An element `ϖ^n ζ^β` of absolute value less than `1` lies in the ideal `(ζ)` of the level step. -/
theorem isInCoordIdeal_of_eq_mul_prod (hX : IsLevelStepData C j₀ N ν h ζ w')
    {x : HahnSeries ℝ κ} (hx1 : absVal x < 1) {β : Fin C.r → ℕ} {n : ℤ}
    (hx : x = exchangeUnit C (C.y j₀) N ν ^ n * ∏ j, ζ j ^ β j) :
    IsInCoordIdeal (levelChartStep C j₀ N ν h ζ w') x := by
  obtain ⟨g, hg, rfl⟩ := exists_eq_sum_mul_of_eq_mul_prod hX.isUnitIn_exchangeUnit
    hX.absVal_exchangeUnit (fun j => ζ_mem_levelChartStep_ring j) hx1 hx
  refine ⟨g, 0, hg, fun _ => zero_mem _, ?_⟩
  show _ = ∑ j, g j * ζ j + _
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

/-- (C1) on the base model: an element of `A[ϖ]` of absolute value less than `1` lies in the ideal `(ζ, y, h(ϖ))` of the level step, where `y_{j₀}` is no longer a coordinate. -/
theorem isInCoordIdeal_of_mem_levelBase (hC : IsMonomialChart L C)
    (hX : IsLevelStepData C j₀ N ν h ζ w') {a : HahnSeries ℝ κ}
    (ha : a ∈ (C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν)
      (h.eval (exchangeUnit C (C.y j₀) N ν))).model) (ha1 : absVal a < 1) :
    IsInCoordIdeal (levelChartStep C j₀ N ν h ζ w') a := by
  refine IsInCoordIdeal.of_subset (C := C.exchangeBase (exchangeUnit C (C.y j₀) N ν)
    (h.eval (exchangeUnit C (C.y j₀) N ν)))
    (fun f hf => Chart.ring_subset_refine (C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν)
      (h.eval (exchangeUnit C (C.y j₀) N ν))) ζ w' hf) (fun i => ?_) (fun j => ?_)
    (isInCoordIdeal_exchangeBase hC hX.minpoly ha ha1)
  · obtain ⟨β, n, hz⟩ := hX.z_eq i
    exact hX.isInCoordIdeal_of_eq_mul_prod (hC.absVal_z_lt_one i) hz
  · induction j using Fin.lastCases with
    | last =>
      rw [Chart.exchangeBase_y_last]
      have := isInCoordIdeal_y (C := levelChartStep C j₀ N ν h ζ w') j₀
      rwa [show (levelChartStep C j₀ N ν h ζ w').y j₀ = h.eval (exchangeUnit C (C.y j₀) N ν) from
        Function.update_self ..] at this
    | cast j =>
      rw [Chart.exchangeBase_y_castSucc]
      by_cases hj : j = j₀
      · rw [hj]
        obtain ⟨γ, n, -, hy⟩ := hX.y_eq_pos
        exact hX.isInCoordIdeal_of_eq_mul_prod (hC.absVal_y_lt_one j₀) hy
      · have := isInCoordIdeal_y (C := levelChartStep C j₀ N ν h ζ w') j
        rwa [show (levelChartStep C j₀ N ν h ζ w').y j = C.y j from
          Function.update_of_ne hj _ _] at this

/-- The model `A[ϖ][ζ]` of a level step is an affine model of the same field `L`: `ϖ` and the `ζ_j = z^p y_{j₀}^q` lie in `L`, and `A` already has fraction field `L`. -/
theorem isAffineModelIn (hC : IsMonomialChart L C) (hX : IsLevelStepData C j₀ N ν h ζ w') :
    IsAffineModelIn L (levelChartStep C j₀ N ν h ζ w').model := by
  have hRL : ∀ f ∈ C.ring, f ∈ L := by
    rintro _ ⟨a, ha, s, hs, -, rfl⟩
    exact div_mem (hC.model.2.1 ha) (hC.model.2.1 hs)
  have hyL : C.y j₀ ∈ L := hRL _ (hC.y_mem j₀)
  have hmL : ∀ p : Fin C.r → ℤ, zMonomial C p ∈ L := fun p =>
    prod_mem fun i _ => zpow_mem (hRL _ (hC.z_mem i)) _
  have hϖL : exchangeUnit C (C.y j₀) N ν ∈ L := div_mem (pow_mem hyL N) (hmL ν)
  have hζL : ∀ j, ζ j ∈ L := fun j => by
    obtain ⟨p, q, hζ⟩ := hX.ζ_eq j
    rw [hζ]
    exact mul_mem (hmL p) (zpow_mem hyL q)
  have hBA : C.model ≤ (levelChartStep C j₀ N ν h ζ w').model := fun _ ha =>
    model_le_refine (C := C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν)
      (h.eval (exchangeUnit C (C.y j₀) N ν))) (z' := ζ) (w' := w')
      (Algebra.subset_adjoin (Or.inl ha))
  have hA0 : ∀ a ∈ (C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν)
      (h.eval (exchangeUnit C (C.y j₀) N ν))).model, absVal a ≤ 1 := fun a ha =>
    absVal_le_one_exchangeBase (C := C) (ϖ := exchangeUnit C (C.y j₀) N ν)
      (Y := h.eval (exchangeUnit C (C.y j₀) N ν)) hC.model.2.2.2 hX.absVal_exchangeUnit.le ha
  refine ⟨?_, ?_, fun f hf => ?_, fun a ha =>
    absVal_le_one_refine hA0 (fun j => (hX.absVal_ζ_lt_one j).le) ha⟩
  · show (Algebra.adjoin k ((Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪
      {exchangeUnit C (C.y j₀) N ν}) : Set (HahnSeries ℝ κ)) ∪ Set.range ζ)).FG
    rw [Algebra.adjoin_union, Algebra.adjoin_eq, Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (hC.model.1.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩)).sup
      (Subalgebra.fg_def.2 ⟨_, Set.finite_range ζ, rfl⟩)
  · have h0 : (C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν)
        (h.eval (exchangeUnit C (C.y j₀) N ν))).model ≤ L.toSubalgebra :=
      Algebra.adjoin_le (Set.union_subset (fun x hx => hC.model.2.1 hx)
        (Set.singleton_subset_iff.2 hϖL))
    have h1 : (levelChartStep C j₀ N ν h ζ w').model ≤ L.toSubalgebra :=
      Algebra.adjoin_le (Set.union_subset h0 (Set.range_subset_iff.2 hζL))
    exact fun x hx => h1 hx
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hC.model.2.2.1 f hf
    exact ⟨a, hBA ha, b, hBA hb, hb0, rfl⟩

/-- **A level step is a monomial chart of the same field** (`isMonomialChart_refine_of_isInCoordIdeal`): `r`, `c` and `s` do not change, `h(ϖ)` takes the place of `y_{j₀}`, and (C1) holds by `isInCoordIdeal_of_mem_levelBase`. -/
theorem isMonomialChart (hC : IsMonomialChart L C) (hX : IsLevelStepData C j₀ N ν h ζ w') :
    IsMonomialChart L (levelChartStep C j₀ N ν h ζ w') := by
  have hR : ∀ f ∈ C.ring, f ∈ (levelChartStep C j₀ N ν h ζ w').ring := fun f hf =>
    Chart.ring_subset_refine (C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν)
      (h.eval (exchangeUnit C (C.y j₀) N ν))) ζ w'
      (Chart.ring_le_exchangeBase (C := C) (ϖ := exchangeUnit C (C.y j₀) N ν)
        (Y := h.eval (exchangeUnit C (C.y j₀) N ν)) hf)
  have hy : ∀ j, (C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν)
      (h.eval (exchangeUnit C (C.y j₀) N ν))).y j ∈ (levelChartStep C j₀ N ν h ζ w').ring := by
    intro (j : Fin C.c)
    rw [Chart.levelBase_y]
    by_cases hj : j = j₀
    · rw [hj, Function.update_self]
      exact Chart.ring_subset_refine (C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν)
        (h.eval (exchangeUnit C (C.y j₀) N ν))) ζ w'
        (eval_mem_exchangeBase_ring (C := C) (ϖ := exchangeUnit C (C.y j₀) N ν)
          (Y := h.eval (exchangeUnit C (C.y j₀) N ν)) hX.minpoly.coeff_mem)
    · rw [Function.update_of_ne hj]
      exact hR _ (hC.y_mem j)
  have hy1 : ∀ j, absVal ((C.levelBase j₀ (exchangeUnit C (C.y j₀) N ν)
      (h.eval (exchangeUnit C (C.y j₀) N ν))).y j) < 1 := by
    intro (j : Fin C.c)
    rw [Chart.levelBase_y]
    by_cases hj : j = j₀
    · rw [hj, Function.update_self]
      exact hX.minpoly.absVal_eval_lt_one
    · rw [Function.update_of_ne hj]
      exact hC.absVal_y_lt_one j
  have hw : ∀ l, w' l ∈ (levelChartStep C j₀ N ν h ζ w').ring := fun l => by
    rcases hX.w'_mem l with ⟨l', hl'⟩ | hl
    · rw [← hl']
      exact hR _ (hC.w_mem l')
    · rw [hl]
      exact hX.isUnitIn_exchangeUnit.1
  exact isMonomialChart_refine_of_isInCoordIdeal (C := C.levelBase j₀
    (exchangeUnit C (C.y j₀) N ν) (h.eval (exchangeUnit C (C.y j₀) N ν))) (z' := ζ) (w' := w')
    (hX.isAffineModelIn hC) hy hy1 (fun a ha ha1 => hX.isInCoordIdeal_of_mem_levelBase hC ha ha1)
    hC.card_eq_trdeg hC.r_eq hC.s_eq hX.absVal_ζ_lt_one hX.ζ_ne_zero hX.order_linearIndependent
    hw hX.residue_algebraicIndependent
    (fun f hf => hX.toIsExchangeCore.residue_isSeparable_refine hC hf)

/-- The old level coordinate is a monomial of the level step: `y_{j₀} = ϖ^n ζ^γ`. -/
theorem isMonomial_y (hX : IsLevelStepData C j₀ N ν h ζ w') :
    IsMonomial (levelChartStep C j₀ N ν h ζ w') (C.y j₀) := by
  obtain ⟨γ, n, -, hy⟩ := hX.y_eq_pos
  exact isMonomial_of_eq_mul_prod (C := levelChartStep C j₀ N ν h ζ w')
    (isUnitIn_zpow hX.isUnitIn_exchangeUnit n) (β := γ) hy

/-- Monomials of `C` are monomials of the level step. -/
theorem isMonomial_of_isMonomial (hX : IsLevelStepData C j₀ N ν h ζ w') {x : HahnSeries ℝ κ}
    (hx : IsMonomial C x) : IsMonomial (levelChartStep C j₀ N ν h ζ w') x :=
  isMonomial_levelChartStep_iff.2 (hX.toIsExchangeCore.isMonomial_of_isMonomial hx)

/-- Adapted monomials of `C` are adapted monomials of the level step. -/
theorem isAdapted (hC : IsMonomialChart L C) (hX : IsLevelStepData C j₀ N ν h ζ w')
    {ψ : HahnSeries ℝ κ} (hψ : IsAdapted C ψ) : IsAdapted (levelChartStep C j₀ N ν h ζ w') ψ :=
  isAdapted_levelChartStep_iff.2 (hX.toIsExchangeCore.isAdapted hC hψ)

/-- Monomial denominators over `A` for `C` give monomial denominators over `A[y_{j₀}]` for the level step. -/
theorem hasMonomialDenominators (hC : IsMonomialChart L C)
    (hX : IsLevelStepData C j₀ N ν h ζ w') {A : Subalgebra k (HahnSeries ℝ κ)}
    (hA : HasMonomialDenominators C A) :
    HasMonomialDenominators (levelChartStep C j₀ N ν h ζ w')
      (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ {C.y j₀})) :=
  hasMonomialDenominators_levelChartStep_iff.2
    (hX.toIsExchangeCore.hasMonomialDenominators hC hA)

end IsLevelStepData

end Singularity.Charts
