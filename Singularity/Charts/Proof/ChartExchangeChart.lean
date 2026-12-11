/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.SeparableClosure
import Singularity.Charts.Proof.ChartExchange
import Singularity.Monomialization.Chart.AdjunctionChart
import Singularity.Monomialization.Chart.GaussInvariants
import Singularity.Monomialization.Chart.MonomialCriterion

/-!
# The exchanged chart is a monomial chart (Lemma V, chart part)

Item SC15 of the plan of Statement C (issue #1435), the value case of the descent step. Let `C = (R; z; y; w)` be a monomial chart of a subfield `L`, and let `u`, `N`, `ν`, `h`, `ζ` and `w′` be exchange data for `C` (`IsExchangeData`), with `ϖ = u^N / z^ν`. This file shows that the exchanged chart `C♭ = (R♭; ζ; y, h̃(ϖ); w′)`, with model `A[ζ, ϖ]`, is a monomial chart of `L(u)`, that `R ⊆ R♭`, that `ϖ` is a unit of `R♭`, that `u` is a monomial of `C♭` (adapted when its exponents are at least `1`), and that every adapted monomial of `C` is an adapted monomial of `C♭`.

The proof factors the exchange through the chart `C.exchangeBase ϖ Y` with model `A[ϖ]`, coordinates `(z; y, Y; w)`, and then refines it by `ζ` (`Chart.exchange_eq_refine`). So the criterion `Monomialization.isMonomialChart_refine_of` of Proposition 13.2.2(b) applies, and the work is in its inputs.

* (C1) for `A[ϖ]` is the constant term argument of step 4 of the proof of Lemma V. An element of `A[ϖ]` is `P(ϖ)` with `P` over `R`. If `|P(ϖ)| < 1`, then `P = h g + q` with the coefficients of `q` in the maximal ideal of `R` (`IsResidueMinpoly`), so `P(ϖ) = h(ϖ) g(ϖ) + q(ϖ)` lies in the ideal `(z, y, h̃(ϖ))`.
* Each `z_i` is `ϖ^n` times a monomial in `ζ` with exponents in `ℕ`, not all zero since `|z_i| < 1`, so `z_i` lies in the ideal `(ζ)`.
* The residues of `A[ϖ]` are separable over `k(res w′)`, since the separable elements form a field.
* `u` is transcendental over `L`, so `trdeg L(u) = trdeg L + 1`, which matches the new coordinate `h̃(ϖ)`. The rational rank and the residue transcendence degree do not change, by the data.

## Main results

* `IsExchangeData.isMonomialChart`: `C♭` is a monomial chart of `L(u)`.
* `ring_le_exchangeChart`: `R ⊆ R♭`.
* `IsExchangeData.isUnitIn_exchangeUnit`: `ϖ` is a unit of `R♭`.
* `IsExchangeData.isMonomial_u` and `IsExchangeData.isAdapted_u`: `u` is a monomial of `C♭`, adapted when its exponents in `ζ` are at least `1`.
* `IsExchangeData.isAdapted`: every adapted monomial of `C` is an adapted monomial of `C♭`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The chart `C` with model `A[ϖ]`, monomial coordinates `z`, non-monomial coordinates `(y, Y)` and residue coordinates `w`: the exchanged chart before the monomial coordinates are replaced. -/
noncomputable def Chart.exchangeBase (C : Chart k κ) (ϖ Y : HahnSeries ℝ κ) : Chart k κ where
  model := Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ {ϖ})
  r := C.r
  c := C.c + 1
  s := C.s
  z := C.z
  y := Fin.snoc (α := fun _ => HahnSeries ℝ κ) C.y Y
  w := C.w

/-- The exchanged chart is the refinement of `C.exchangeBase ϖ Y` by `ζ`: the models `A[ζ, ϖ]` and `A[ϖ][ζ]` agree. -/
theorem Chart.exchange_eq_refine (C : Chart k κ) (ζ : Fin C.r → HahnSeries ℝ κ)
    (ϖ Y : HahnSeries ℝ κ) (w' : Fin C.s → HahnSeries ℝ κ) :
    C.exchange ζ ϖ Y w' = (C.exchangeBase ϖ Y).refine ζ w' := by
  unfold Chart.exchange Chart.refine Chart.exchangeBase
  congr 1
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x ((hx | ⟨j, rfl⟩) | rfl)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
    · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl)))
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨j, rfl⟩)
    · refine Algebra.adjoin_le ?_ hx
      rintro y (hy | rfl)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl hy))
      · exact Algebra.subset_adjoin (Or.inr rfl)
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))

section Base

variable {C : Chart k κ} {ϖ Y : HahnSeries ℝ κ}

theorem Chart.exchangeBase_y_castSucc (j : Fin C.c) :
    (C.exchangeBase ϖ Y).y j.castSucc = C.y j := by
  simp [Chart.exchangeBase]

theorem Chart.exchangeBase_y_last : (C.exchangeBase ϖ Y).y (Fin.last C.c) = Y := by
  simp [Chart.exchangeBase]

theorem Chart.model_le_exchangeBase : C.model ≤ (C.exchangeBase ϖ Y).model :=
  fun _ ha => Algebra.subset_adjoin (Or.inl ha)

theorem Chart.mem_exchangeBase_model : ϖ ∈ (C.exchangeBase ϖ Y).model :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem Chart.ring_le_exchangeBase : C.ring ≤ (C.exchangeBase ϖ Y).ring :=
  localRing_mono Chart.model_le_exchangeBase

/-- If `|b| ≤ 1` on the model `A` of `C` and `|ϖ| ≤ 1`, then `|b| ≤ 1` on `A[ϖ]`. -/
theorem absVal_le_one_exchangeBase (hA : ∀ a ∈ C.model, absVal a ≤ 1) (hϖ : absVal ϖ ≤ 1)
    {a : HahnSeries ℝ κ} (ha : a ∈ (C.exchangeBase ϖ Y).model) : absVal a ≤ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | rfl
    · exact hA x hx
    · exact hϖ
  | algebraMap c => exact hA _ (C.model.algebraMap_mem c)
  | add x y _ _ hx hy => exact absVal.map_add_le hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

/-- Every element of `A[ϖ]` is `P(ϖ)` for a polynomial `P` with coefficients in `R`. -/
theorem exists_eq_eval_of_mem_exchangeBase {a : HahnSeries ℝ κ}
    (ha : a ∈ (C.exchangeBase ϖ Y).model) :
    ∃ P : Polynomial (HahnSeries ℝ κ), (∀ i, P.coeff i ∈ C.ring) ∧ a = P.eval ϖ := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | rfl
    · refine ⟨Polynomial.C x, fun i => ?_, by simp⟩
      rw [Polynomial.coeff_C]
      split_ifs
      · exact mem_localRing_of_mem hx
      · exact zero_mem _
    · refine ⟨Polynomial.X, fun i => ?_, by simp⟩
      rw [Polynomial.coeff_X]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  | algebraMap c =>
    refine ⟨Polynomial.C (algebraMap k _ c), fun i => ?_, by simp⟩
    rw [Polynomial.coeff_C]
    split_ifs
    · exact algebraMap_mem _ c
    · exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun i => by rw [Polynomial.coeff_add]; exact add_mem (hP i) (hQ i), by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P * Q, fun i => by
      rw [Polynomial.coeff_mul]
      exact sum_mem fun x _ => mul_mem (hP _) (hQ _), by simp⟩

/-- `P(ϖ)` lies in the ring of `C.exchangeBase ϖ Y` for `P` over `R`. -/
theorem eval_mem_exchangeBase_ring {P : Polynomial (HahnSeries ℝ κ)} (hP : ∀ i, P.coeff i ∈ C.ring) :
    P.eval ϖ ∈ (C.exchangeBase ϖ Y).ring := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (Chart.ring_le_exchangeBase (hP i))
    (pow_mem (mem_localRing_of_mem Chart.mem_exchangeBase_model) i)

/-- (C1) for `A[ϖ]` with `Y = h(ϖ)`, the constant term argument of step 4 of the proof of Lemma V: an element of `A[ϖ]` of absolute value less than `1` lies in the ideal `(z, y, h(ϖ))`. -/
theorem isInCoordIdeal_exchangeBase {L : IntermediateField k (HahnSeries ℝ κ)}
    (hC : IsMonomialChart L C) {h : Polynomial (HahnSeries ℝ κ)} (hh : IsResidueMinpoly C ϖ h)
    {a : HahnSeries ℝ κ} (ha : a ∈ (C.exchangeBase ϖ (h.eval ϖ)).model) (ha1 : absVal a < 1) :
    IsInCoordIdeal (C.exchangeBase ϖ (h.eval ϖ)) a := by
  obtain ⟨P, hP, rfl⟩ := exists_eq_eval_of_mem_exchangeBase (C := C) (ϖ := ϖ) (Y := h.eval ϖ) ha
  obtain ⟨g, q, hg, hq, hPq⟩ := hh.dvd_of_absVal_lt_one P hP ha1
  have hR : C.ring ≤ (C.exchangeBase ϖ (h.eval ϖ)).ring :=
    Chart.ring_le_exchangeBase (C := C) (ϖ := ϖ) (Y := h.eval ϖ)
  have hϖ : ϖ ∈ (C.exchangeBase ϖ (h.eval ϖ)).ring :=
    mem_localRing_of_mem (Chart.mem_exchangeBase_model (C := C) (ϖ := ϖ) (Y := h.eval ϖ))
  have hz : ∀ i, IsInCoordIdeal (C.exchangeBase ϖ (h.eval ϖ)) (C.z i) := fun i =>
    isInCoordIdeal_z (C := C.exchangeBase ϖ (h.eval ϖ)) i
  have hy : ∀ j, IsInCoordIdeal (C.exchangeBase ϖ (h.eval ϖ)) (C.y j) := fun j => by
    have := isInCoordIdeal_y (C := C.exchangeBase ϖ (h.eval ϖ)) j.castSucc
    rwa [Chart.exchangeBase_y_castSucc] at this
  have hY : IsInCoordIdeal (C.exchangeBase ϖ (h.eval ϖ)) (h.eval ϖ) := by
    have := isInCoordIdeal_y (C := C.exchangeBase ϖ (h.eval ϖ)) (Fin.last C.c)
    rwa [Chart.exchangeBase_y_last] at this
  have hI : ∀ f ∈ C.ring, absVal f < 1 → IsInCoordIdeal (C.exchangeBase ϖ (h.eval ϖ)) f :=
    fun f hf hf1 => IsInCoordIdeal.of_subset (C := C) (C' := C.exchangeBase ϖ (h.eval ϖ)) hR hz hy
      ((hC.maximalIdeal f hf).1 hf1)
  have hgR : g.eval ϖ ∈ (C.exchangeBase ϖ (h.eval ϖ)).ring :=
    eval_mem_exchangeBase_ring (C := C) (ϖ := ϖ) (Y := h.eval ϖ) hg
  have hqI : IsInCoordIdeal (C.exchangeBase ϖ (h.eval ϖ)) (q.eval ϖ) := by
    rw [Polynomial.eval_eq_sum_range (p := q)]
    refine isInCoordIdeal_sum (C := C.exchangeBase ϖ (h.eval ϖ)) _ fun i _ => ?_
    rw [mul_comm]
    exact (hI _ (hq i).1 (hq i).2).mul_left (pow_mem hϖ i)
  rw [hPq, Polynomial.eval_add, Polynomial.eval_mul, mul_comm (h.eval ϖ)]
  exact (hY.mul_left hgR).add hqI

end Base

/-- An element of the model of a chart with absolute value `1` is a unit of its ring. -/
theorem isUnitIn_of_mem_model {C : Chart k κ} {a : HahnSeries ℝ κ} (ha : a ∈ C.model)
    (h1 : absVal a = 1) : IsUnitIn C.ring a :=
  ⟨mem_localRing_of_mem ha, fun h0 => by simp [h0] at h1,
    inv_mem_localRing (mem_localRing_of_mem ha) h1⟩

/-- `e ∏ z_j^{β_j}`, for a unit `e` and `β ∈ ℕ^r`, is a monomial of `C`. -/
theorem isMonomial_of_eq_mul_prod {C : Chart k κ} {e x : HahnSeries ℝ κ} (he : IsUnitIn C.ring e)
    {β : Fin C.r → ℕ} (hx : x = e * ∏ j, C.z j ^ β j) : IsMonomial C x :=
  ⟨e, he, fun j => β j, by simpa only [zpow_natCast] using hx⟩

/-- If `x = e ∏ z_j^{β_j}` with a unit `e` and all `β_j ≥ 1`, then `x / (z_1 ⋯ z_r)` lies in `R`. -/
theorem div_prod_mem_of_eq_mul_prod {C : Chart k κ} (hz : ∀ j, C.z j ∈ C.ring)
    (hz0 : ∀ j, C.z j ≠ 0) {e x : HahnSeries ℝ κ} (he : IsUnitIn C.ring e) {β : Fin C.r → ℕ}
    (hβ : ∀ j, 1 ≤ β j) (hx : x = e * ∏ j, C.z j ^ β j) : x / ∏ j, C.z j ∈ C.ring := by
  have hprod : ∏ j, C.z j ^ β j = (∏ j, C.z j ^ (β j - 1)) * ∏ j, C.z j := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (hβ j)]
  have hQ : ∏ j, C.z j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hz0 j
  rw [hx, hprod, ← mul_assoc, mul_div_cancel_right₀ _ hQ]
  exact mul_mem he.1 (prod_mem fun j _ => pow_mem (hz j) _)

/-- If `x = e ∏ z_j^{β_j}` with a unit `e` and all `β_j ≥ 1`, then `x` is an adapted monomial. -/
theorem isAdapted_of_eq_mul_prod {C : Chart k κ} (hz : ∀ j, C.z j ∈ C.ring)
    (hz0 : ∀ j, C.z j ≠ 0) {e x : HahnSeries ℝ κ} (he : IsUnitIn C.ring e) {β : Fin C.r → ℕ}
    (hβ : ∀ j, 1 ≤ β j) (hx : x = e * ∏ j, C.z j ^ β j) : IsAdapted C x :=
  ⟨isMonomial_of_eq_mul_prod he hx, fun _ => by
    rw [hx]
    exact mul_mem he.1 (prod_mem fun j _ => pow_mem (hz j) _),
    fun _ => div_prod_mem_of_eq_mul_prod hz hz0 he hβ hx⟩

/-- The field `L(u)` of a one-element tuple is `adjoinOne L u`. -/
theorem adjoinTuple_singleton (L : IntermediateField k (HahnSeries ℝ κ)) (u : HahnSeries ℝ κ) :
    adjoinTuple L ![u] = adjoinOne L u := by
  unfold adjoinOne adjoinTuple
  congr 2
  ext x
  simp

/-- If `B ⊆ A` for an affine model `B` of `L` and `u ∈ k(A)`, then `L(u) ⊆ k(A)`. -/
theorem adjoinTuple_le_adjoin {L : IntermediateField k (HahnSeries ℝ κ)}
    {A B : Subalgebra k (HahnSeries ℝ κ)} (hB : IsAffineModelIn L B) (hBA : B ≤ A)
    {u : HahnSeries ℝ κ} (hu : u ∈ IntermediateField.adjoin k (A : Set (HahnSeries ℝ κ))) :
    adjoinTuple L ![u] ≤ IntermediateField.adjoin k (A : Set (HahnSeries ℝ κ)) := by
  refine IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun x hx => ?_) ?_)
  · obtain ⟨a, ha, b, hb, -, rfl⟩ := hB.2.2.1 x hx
    exact div_mem (IntermediateField.subset_adjoin k _ (hBA ha))
      (IntermediateField.subset_adjoin k _ (hBA hb))
  · refine Set.range_subset_iff.2 fun i => ?_
    fin_cases i
    exact hu

variable {C : Chart k κ} {u : HahnSeries ℝ κ} {N : ℕ} {ν : Fin C.r → ℤ}
  {h : Polynomial (HahnSeries ℝ κ)} {ζ : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}

/-- The ring `R` of `C` lies in the ring `R♭` of the exchanged chart. -/
theorem ring_le_exchangeChart : C.ring ≤ (exchangeChart C u N ν h ζ w').ring :=
  localRing_mono fun _ ha => Algebra.subset_adjoin (Or.inl (Or.inl ha))

theorem exchangeUnit_mem_exchangeChart_model :
    exchangeUnit C u N ν ∈ (exchangeChart C u N ν h ζ w').model :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem ζ_mem_exchangeChart_ring (j : Fin C.r) : ζ j ∈ (exchangeChart C u N ν h ζ w').ring :=
  mem_localRing_of_mem (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))

namespace IsExchangeData

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- `ϖ = u^N / z^ν` is a unit of the ring `R♭` of the exchanged chart. -/
theorem isUnitIn_exchangeUnit (hX : IsExchangeData L C u N ν h ζ w') :
    IsUnitIn (exchangeChart C u N ν h ζ w').ring (exchangeUnit C u N ν) :=
  isUnitIn_of_mem_model (exchangeUnit_mem_exchangeChart_model (C := C) (u := u) (N := N)
    (ν := ν) (h := h) (ζ := ζ) (w' := w')) hX.absVal_exchangeUnit

/-- `u` is a monomial of the exchanged chart: `u = ϖ^n ζ^γ`. -/
theorem isMonomial_u (hX : IsExchangeData L C u N ν h ζ w') :
    IsMonomial (exchangeChart C u N ν h ζ w') u := by
  obtain ⟨γ, n, hu⟩ := hX.u_eq
  exact isMonomial_of_eq_mul_prod (C := exchangeChart C u N ν h ζ w')
    (isUnitIn_zpow hX.isUnitIn_exchangeUnit n) (β := γ) hu

/-- `u` is an adapted monomial of the exchanged chart when `u = ϖ^n ζ^γ` with all `γ_j ≥ 1`. -/
theorem isAdapted_u (hX : IsExchangeData L C u N ν h ζ w')
    (hγ : ∃ (γ : Fin C.r → ℕ) (n : ℤ), (∀ j, 1 ≤ γ j) ∧
      u = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ γ j) :
    IsAdapted (exchangeChart C u N ν h ζ w') u := by
  obtain ⟨γ, n, hγ1, hu⟩ := hγ
  have he : IsUnitIn (exchangeChart C u N ν h ζ w').ring (exchangeUnit C u N ν ^ n) :=
    isUnitIn_zpow hX.isUnitIn_exchangeUnit n
  have hz : ∀ j, (exchangeChart C u N ν h ζ w').z j ∈ (exchangeChart C u N ν h ζ w').ring :=
    fun j => ζ_mem_exchangeChart_ring (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ)
      (w' := w') j
  have hz0 : ∀ j, (exchangeChart C u N ν h ζ w').z j ≠ 0 := hX.ζ_ne_zero
  exact isAdapted_of_eq_mul_prod (C := exchangeChart C u N ν h ζ w') hz hz0 he (β := γ) hγ1 hu

/-- Each monomial coordinate `z_i = ϖ^n ζ^β` of `C` is a monomial of the exchanged chart. -/
theorem isMonomial_z (hX : IsExchangeData L C u N ν h ζ w') (i : Fin C.r) :
    IsMonomial (exchangeChart C u N ν h ζ w') (C.z i) := by
  obtain ⟨β, n, hz⟩ := hX.z_eq i
  exact isMonomial_of_eq_mul_prod (C := exchangeChart C u N ν h ζ w')
    (isUnitIn_zpow hX.isUnitIn_exchangeUnit n) (β := β) hz

/-- Every monomial of `C` is a monomial of the exchanged chart. -/
theorem isMonomial_of_isMonomial (hX : IsExchangeData L C u N ν h ζ w') {x : HahnSeries ℝ κ}
    (hx : IsMonomial C x) : IsMonomial (exchangeChart C u N ν h ζ w') x := by
  have hR : C.ring ≤ (exchangeChart C u N ν h ζ w').ring :=
    ring_le_exchangeChart (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w')
  obtain ⟨e, he, m, rfl⟩ := hx
  have hz0 : ∀ j, (exchangeChart C u N ν h ζ w').z j ≠ 0 := hX.ζ_ne_zero
  exact isMonomial_mul (C := exchangeChart C u N ν h ζ w') hz0
    (isMonomial_of_isUnitIn ⟨hR he.1, he.2.1, hR he.2.2⟩)
    (isMonomial_prod hz0 _ fun i _ => isMonomial_zpow hz0 (hX.isMonomial_z i) _)

/-- Every adapted monomial of `C` is an adapted monomial of the exchanged chart (step 9 of the proof of Lemma V). Since `z_1 ⋯ z_r = ϖ^n ζ^δ` with all `δ_j ≥ 1`, the quotient `ψ / (ζ_1 ⋯ ζ_r)` is `ψ / (z_1 ⋯ z_r)` times an element of `R♭`. -/
theorem isAdapted (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w')
    {ψ : HahnSeries ℝ κ} (hψ : IsAdapted C ψ) : IsAdapted (exchangeChart C u N ν h ζ w') ψ := by
  have hR : C.ring ≤ (exchangeChart C u N ν h ζ w').ring :=
    ring_le_exchangeChart (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w')
  refine ⟨hX.isMonomial_of_isMonomial hψ.1, fun h1 => hR (hψ.2.1 h1), fun h1 => ?_⟩
  obtain ⟨δ, n, hδ, hprod⟩ := hX.prod_z_eq
  have hz : ∀ j, (exchangeChart C u N ν h ζ w').z j ∈ (exchangeChart C u N ν h ζ w').ring :=
    fun j => ζ_mem_exchangeChart_ring (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ)
      (w' := w') j
  have hz0 : ∀ j, (exchangeChart C u N ν h ζ w').z j ≠ 0 := hX.ζ_ne_zero
  have hP : ∏ i, C.z i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hC.z_ne_zero i
  have he : IsUnitIn (exchangeChart C u N ν h ζ w').ring (exchangeUnit C u N ν ^ n) :=
    isUnitIn_zpow hX.isUnitIn_exchangeUnit n
  have hq : (∏ i, C.z i) / ∏ j, (exchangeChart C u N ν h ζ w').z j ∈
      (exchangeChart C u N ν h ζ w').ring :=
    div_prod_mem_of_eq_mul_prod (C := exchangeChart C u N ν h ζ w') hz hz0 he (β := δ) hδ hprod
  have heq : (ψ / ∏ i, C.z i) * ((∏ i, C.z i) / ∏ j, (exchangeChart C u N ν h ζ w').z j) =
      ψ / ∏ j, (exchangeChart C u N ν h ζ w').z j := by
    rw [div_mul_div_comm, mul_comm ψ, mul_div_mul_left _ _ hP]
  rw [← heq]
  exact mul_mem (hR (hψ.2.2 h1)) hq

/-- The model `A[ϖ][ζ]` of the exchanged chart, as a refinement, is an affine model of `L(u)`. -/
theorem isAffineModelIn (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w') :
    IsAffineModelIn (adjoinTuple L ![u]) ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').model := by
  have hA0 : ∀ a ∈ (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).model,
      absVal a ≤ 1 := fun a ha =>
    absVal_le_one_exchangeBase (C := C) (ϖ := exchangeUnit C u N ν)
      (Y := h.eval (exchangeUnit C u N ν)) hC.model.2.2.2 hX.absVal_exchangeUnit.le ha
  have hLu : ∀ x ∈ L, x ∈ adjoinTuple L ![u] := fun x hx =>
    IntermediateField.subset_adjoin k _ (Or.inl hx)
  have huL : u ∈ adjoinTuple L ![u] := IntermediateField.subset_adjoin k _ (Or.inr ⟨0, rfl⟩)
  have hRL : ∀ f ∈ C.ring, f ∈ L := by
    rintro _ ⟨a, ha, s, hs, -, rfl⟩
    exact div_mem (hC.model.2.1 ha) (hC.model.2.1 hs)
  have hmL : ∀ p : Fin C.r → ℤ, zMonomial C p ∈ adjoinTuple L ![u] := fun p =>
    prod_mem fun i _ => zpow_mem (hLu _ (hRL _ (hC.z_mem i))) _
  have hϖL : exchangeUnit C u N ν ∈ adjoinTuple L ![u] := div_mem (pow_mem huL N) (hmL ν)
  have hζL : ∀ j, ζ j ∈ adjoinTuple L ![u] := fun j => by
    obtain ⟨p, q, hζ⟩ := hX.ζ_eq j
    rw [hζ]
    exact mul_mem (hmL p) (zpow_mem huL q)
  have hBA : C.model ≤ ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').model := fun _ ha =>
    model_le_refine (C := C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν)))
      (z' := ζ) (w' := w') (Chart.model_le_exchangeBase (C := C) (ϖ := exchangeUnit C u N ν)
        (Y := h.eval (exchangeUnit C u N ν)) ha)
  have hϖA : exchangeUnit C u N ν ∈ ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').model :=
    model_le_refine (C := C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν)))
      (z' := ζ) (w' := w') (Chart.mem_exchangeBase_model (C := C) (ϖ := exchangeUnit C u N ν)
        (Y := h.eval (exchangeUnit C u N ν)))
  have hζA : ∀ j, ζ j ∈ ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').model := fun j =>
    z_mem_refine_model (C := C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν)))
      (z' := ζ) (w' := w') j
  refine ⟨?_, ?_, fun f hf => ?_, fun a ha =>
    absVal_le_one_refine hA0 (fun j => (hX.absVal_ζ_lt_one j).le) ha⟩
  · show (Algebra.adjoin k ((Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪
      {exchangeUnit C u N ν}) : Set (HahnSeries ℝ κ)) ∪ Set.range ζ)).FG
    rw [Algebra.adjoin_union, Algebra.adjoin_eq, Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (hC.model.1.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩)).sup
      (Subalgebra.fg_def.2 ⟨_, Set.finite_range ζ, rfl⟩)
  · have h0 : (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).model ≤
        (adjoinTuple L ![u]).toSubalgebra :=
      Algebra.adjoin_le (Set.union_subset (fun x hx => hLu x (hC.model.2.1 hx))
        (Set.singleton_subset_iff.2 hϖL))
    have h1 : ((C.exchangeBase (exchangeUnit C u N ν)
        (h.eval (exchangeUnit C u N ν))).refine ζ w').model ≤ (adjoinTuple L ![u]).toSubalgebra :=
      Algebra.adjoin_le (Set.union_subset h0 (Set.range_subset_iff.2 hζL))
    exact fun x hx => h1 hx
  · obtain ⟨γ, n, hu⟩ := hX.u_eq
    have key : exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ γ j ∈ IntermediateField.adjoin k
        (((C.exchangeBase (exchangeUnit C u N ν)
          (h.eval (exchangeUnit C u N ν))).refine ζ w').model : Set (HahnSeries ℝ κ)) :=
      mul_mem (zpow_mem (IntermediateField.subset_adjoin k _ hϖA) n)
        (prod_mem fun j _ => pow_mem (IntermediateField.subset_adjoin k _ (hζA j)) _)
    rw [← hu] at key
    exact exists_div_of_le_adjoin (adjoinTuple_le_adjoin hC.model hBA key) hf

/-- Each `z_i = ϖ^n ζ^β` lies in the ideal `(ζ)` of the exchanged chart, since some `β_j ≥ 1` as `|z_i| < 1`. -/
theorem isInCoordIdeal_z (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w')
    (i : Fin C.r) : IsInCoordIdeal ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w') (C.z i) := by
  have hE : exchangeChart C u N ν h ζ w' =
      (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).refine ζ w' :=
    C.exchange_eq_refine _ _ _ _
  have hunit : IsUnitIn ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').ring (exchangeUnit C u N ν) := by
    rw [← hE]
    exact hX.isUnitIn_exchangeUnit
  have hζR : ∀ j, ζ j ∈ ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').ring := fun j =>
    mem_localRing_of_mem (z_mem_refine_model (C := C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))) (z' := ζ) (w' := w') j)
  obtain ⟨β, n, hzi⟩ := hX.z_eq i
  obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
    by_contra hne
    push Not at hne
    have h1 : absVal (C.z i) = 1 := by
      rw [hzi]
      simp [hne, hX.absVal_exchangeUnit]
    exact (hC.absVal_z_lt_one i).ne h1
  have hprod : ∏ l, ζ l ^ β l =
      ζ j * (ζ j ^ (β j - 1) * ∏ l ∈ Finset.univ.erase j, ζ l ^ β l) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun l => ζ l ^ β l) (Finset.mem_univ j),
      ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj)]
  rw [hzi, hprod, show ∀ a b c : HahnSeries ℝ κ, a * (b * c) = (a * c) * b by intros; ring]
  exact (Monomialization.isInCoordIdeal_z (C := (C.exchangeBase (exchangeUnit C u N ν)
    (h.eval (exchangeUnit C u N ν))).refine ζ w') j).mul_left
    (mul_mem (isUnitIn_zpow hunit n).1 (mul_mem (pow_mem (hζR j) _)
      (prod_mem fun l _ => pow_mem (hζR l) _)))

/-- The residues of the ring of the exchanged chart are separable over `k(res w′)`. -/
theorem residue_isSeparable_refine (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w')
    {f : HahnSeries ℝ κ} (hf : f ∈ ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').ring) :
    IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (w' l))) (residue f) := by
  have hA0 : ∀ a ∈ (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).model,
      absVal a ≤ 1 := fun a ha =>
    absVal_le_one_exchangeBase (C := C) (ϖ := exchangeUnit C u N ν)
      (Y := h.eval (exchangeUnit C u N ν)) hC.model.2.2.2 hX.absVal_exchangeUnit.le ha
  have hy1 : ∀ j, absVal
      ((C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).y j) < 1 := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [Chart.exchangeBase_y_last]; exact hX.minpoly.absVal_eval_lt_one
    | cast j => rw [Chart.exchangeBase_y_castSucc]; exact hC.absVal_y_lt_one j
  obtain ⟨f₀, hf₀, he⟩ := exists_residue_eq_refine hA0 hX.absVal_ζ_lt_one hy1 hf
  rw [he]
  obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf₀
  have key : ∀ x ∈ (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).model,
      residue x ∈ separableClosure
        (IntermediateField.adjoin k (Set.range fun l => residue (w' l))) κ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | rfl
      · exact mem_separableClosure_iff.2 (hX.residue_isSeparable x (mem_localRing_of_mem hx))
      · exact mem_separableClosure_iff.2 hX.residue_isSeparable_unit
    | algebraMap c =>
      exact mem_separableClosure_iff.2
        (hX.residue_isSeparable _ (mem_localRing_of_mem (C.model.algebraMap_mem c)))
    | add x y _ _ hx hy =>
      rw [residue_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [residue_mul (hA0 x hx') (hA0 y hy')]
      exact mul_mem hx hy
  rw [residue_div (hA0 a ha) hs1]
  exact mem_separableClosure_iff.1 (div_mem (key a ha) (key s hs))

/-- The exchanged chart is a monomial chart of `L(u)` (Lemma V, steps 3 to 8 of the proof). -/
theorem isMonomialChart (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w') :
    IsMonomialChart (adjoinTuple L ![u]) (exchangeChart C u N ν h ζ w') := by
  have hE : exchangeChart C u N ν h ζ w' =
      (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).refine ζ w' :=
    C.exchange_eq_refine _ _ _ _
  have hy : ∀ j, (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).y j ∈
      (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).ring := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [Chart.exchangeBase_y_last]
      exact eval_mem_exchangeBase_ring (C := C) (ϖ := exchangeUnit C u N ν)
        (Y := h.eval (exchangeUnit C u N ν)) hX.minpoly.coeff_mem
    | cast j =>
      rw [Chart.exchangeBase_y_castSucc]
      exact Chart.ring_le_exchangeBase (C := C) (ϖ := exchangeUnit C u N ν)
        (Y := h.eval (exchangeUnit C u N ν)) (hC.y_mem j)
  have hy1 : ∀ j, absVal
      ((C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).y j) < 1 := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [Chart.exchangeBase_y_last]; exact hX.minpoly.absVal_eval_lt_one
    | cast j => rw [Chart.exchangeBase_y_castSucc]; exact hC.absVal_y_lt_one j
  have hcard : ((C.r + (C.c + 1) + C.s : ℕ) : Cardinal) = Algebra.trdeg k (adjoinTuple L ![u]) := by
    have htr : Algebra.trdeg k (adjoinTuple L ![u]) = Algebra.trdeg k L + 1 := by
      rw [adjoinTuple_singleton]
      exact trdeg_adjoinOne_of_transcendental hX.transcendental
    rw [htr, ← hC.card_eq_trdeg, show C.r + (C.c + 1) + C.s = C.r + C.c + C.s + 1 by omega,
      Nat.cast_add, Nat.cast_one]
  have hw : ∀ l, w' l ∈ ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').ring := fun l => by
    rcases hX.w'_mem l with ⟨l', hl'⟩ | hl
    · rw [← hl']
      exact Chart.ring_subset_refine
        (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))) ζ w'
        (Chart.ring_le_exchangeBase (C := C)
        (ϖ := exchangeUnit C u N ν) (Y := h.eval (exchangeUnit C u N ν)) (hC.w_mem l'))
    · rw [hl]
      exact mem_localRing_of_mem (model_le_refine
        (C := C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν)))
        (z' := ζ) (w' := w') (Chart.mem_exchangeBase_model (C := C) (ϖ := exchangeUnit C u N ν)
          (Y := h.eval (exchangeUnit C u N ν))))
  have hmax : ∀ a ∈ (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).model,
      absVal a < 1 →
        IsInCoordIdeal (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))) a :=
    fun a ha ha1 => isInCoordIdeal_exchangeBase (C := C) (ϖ := exchangeUnit C u N ν) hC
      hX.minpoly ha ha1
  have hcard' : (((C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).r +
      (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).c +
      (C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).s : ℕ) : Cardinal) =
      Algebra.trdeg k (adjoinTuple L ![u]) := hcard
  have hr : ((C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).r :
      Cardinal) = ratRank (adjoinTuple L ![u]) := hC.r_eq.trans hX.ratRank_eq.symm
  have hs : ((C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).s :
      Cardinal) = residueTrdeg (adjoinTuple L ![u]) := hC.s_eq.trans hX.residueTrdeg_eq.symm
  have hzI0 := hX.isInCoordIdeal_z hC
  have hzI : ∀ i, IsInCoordIdeal ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w')
      ((C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))).z i) := hzI0
  have hws : ∀ f ∈ ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').ring,
      IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (w' l))) (residue f) :=
    fun f hf => hX.residue_isSeparable_refine hC hf
  rw [hE]
  exact isMonomialChart_refine_of
    (C := C.exchangeBase (exchangeUnit C u N ν) (h.eval (exchangeUnit C u N ν))) (z' := ζ)
    (w' := w') (L := adjoinTuple L ![u]) (hX.isAffineModelIn hC) hy hy1 hmax hcard' hr hs
    hX.absVal_ζ_lt_one hX.ζ_ne_zero hzI hX.order_linearIndependent hw
    hX.residue_algebraicIndependent hws

end IsExchangeData

end Singularity.Charts
