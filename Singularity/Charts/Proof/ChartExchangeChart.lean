/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.PowerSeries.Inverse
import Singularity.Charts.Proof.ChartExchange
import Singularity.Charts.Translation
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
* `IsExchangeCore` and `IsExchangeData.toCore`: the clauses of the exchange data that do not refer to `L`, with `u ≠ 0`. The lemmas on units, monomials, adapted monomials, the ideal `(ζ)`, residues and `u ∈ R♭` are proved for `IsExchangeCore`, and the `IsExchangeData` versions apply `toCore`.
* `IsExchangeData.isUnitIn_exchangeUnit`: `ϖ` is a unit of `R♭`.
* `IsExchangeData.isMonomial_u` and `IsExchangeData.isAdapted_u`: `u` is a monomial of `C♭`, adapted when its exponents in `ζ` are at least `1`.
* `IsExchangeData.isAdapted`: every adapted monomial of `C` is an adapted monomial of `C♭`.
* `IsExchangeData.hasMonomialDenominators`: if `C` has monomial denominators over `A`, then `C♭` has monomial denominators over `A[u]` (step 9).
* `IsExchangeData.isStableAt_of` and `IsExchangeData.isStableAt`: an isometric automorphism that is stable at `C` and fixes `u` is stable at `C♭` (step 5).
* `IsExchangeData.integral`: the integrality clause, coefficients of a rescaled expansion that lie in `R♭` on `R`, on `z / z` and on `u / u` lie in `R♭` on `R♭` and on `ζ / ζ` (step 6).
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

/-- The part of the Lemma V data that does not refer to a field `L`: the clauses of `IsExchangeData` other than `transcendental`, `ratRank_eq` and `residueTrdeg_eq`, together with `u ≠ 0`. The construction of the exchanged chart (its units, the ideal `(ζ)`, the residues and the adapted monomials) uses only these clauses. -/
structure IsExchangeCore (C : Chart k κ) (u : HahnSeries ℝ κ) (N : ℕ) (ν : Fin C.r → ℤ)
    (h : Polynomial (HahnSeries ℝ κ)) (ζ : Fin C.r → HahnSeries ℝ κ)
    (w' : Fin C.s → HahnSeries ℝ κ) : Prop where
  u_ne_zero : u ≠ 0
  absVal_exchangeUnit : absVal (exchangeUnit C u N ν) = 1
  minpoly : IsResidueMinpoly C (exchangeUnit C u N ν) h
  ζ_ne_zero : ∀ j, ζ j ≠ 0
  absVal_ζ_lt_one : ∀ j, absVal (ζ j) < 1
  order_linearIndependent : LinearIndependent ℤ fun j => (ζ j).order
  ζ_eq : ∀ j, ∃ (p : Fin C.r → ℤ) (q : ℤ), ζ j = zMonomial C p * u ^ q
  z_eq : ∀ i, ∃ (β : Fin C.r → ℕ) (n : ℤ),
    C.z i = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ β j
  prod_z_eq : ∃ (δ : Fin C.r → ℕ) (n : ℤ), (∀ j, 1 ≤ δ j) ∧
    ∏ i, C.z i = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ δ j
  u_eq : ∃ (γ : Fin C.r → ℕ) (n : ℤ), u = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ γ j
  w'_mem : ∀ l, w' l ∈ Set.range C.w ∨ w' l = exchangeUnit C u N ν
  residue_algebraicIndependent : AlgebraicIndependent k fun l => residue (w' l)
  residue_isSeparable : ∀ f ∈ C.ring,
    IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (w' l))) (residue f)
  residue_isSeparable_unit :
    IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (w' l)))
      (residue (exchangeUnit C u N ν))

/-- Lemma V data give core data: `u ≠ 0` because `u` is transcendental over `L` and `0` is not. -/
theorem IsExchangeData.toCore {L : IntermediateField k (HahnSeries ℝ κ)}
    (hX : IsExchangeData L C u N ν h ζ w') : IsExchangeCore C u N ν h ζ w' :=
  { hX with u_ne_zero := fun h0 => hX.transcendental (h0 ▸ isAlgebraic_zero) }

namespace IsExchangeCore

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- `ϖ = u^N / z^ν` is a unit of the ring `R♭` of the exchanged chart. -/
theorem isUnitIn_exchangeUnit (hX : IsExchangeCore C u N ν h ζ w') :
    IsUnitIn (exchangeChart C u N ν h ζ w').ring (exchangeUnit C u N ν) :=
  isUnitIn_of_mem_model (exchangeUnit_mem_exchangeChart_model (C := C) (u := u) (N := N)
    (ν := ν) (h := h) (ζ := ζ) (w' := w')) hX.absVal_exchangeUnit

/-- `u` is a monomial of the exchanged chart: `u = ϖ^n ζ^γ`. -/
theorem isMonomial_u (hX : IsExchangeCore C u N ν h ζ w') :
    IsMonomial (exchangeChart C u N ν h ζ w') u := by
  obtain ⟨γ, n, hu⟩ := hX.u_eq
  exact isMonomial_of_eq_mul_prod (C := exchangeChart C u N ν h ζ w')
    (isUnitIn_zpow hX.isUnitIn_exchangeUnit n) (β := γ) hu

/-- `u` is an adapted monomial of the exchanged chart when `u = ϖ^n ζ^γ` with all `γ_j ≥ 1`. -/
theorem isAdapted_u (hX : IsExchangeCore C u N ν h ζ w')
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
theorem isMonomial_z (hX : IsExchangeCore C u N ν h ζ w') (i : Fin C.r) :
    IsMonomial (exchangeChart C u N ν h ζ w') (C.z i) := by
  obtain ⟨β, n, hz⟩ := hX.z_eq i
  exact isMonomial_of_eq_mul_prod (C := exchangeChart C u N ν h ζ w')
    (isUnitIn_zpow hX.isUnitIn_exchangeUnit n) (β := β) hz

/-- Every monomial of `C` is a monomial of the exchanged chart. -/
theorem isMonomial_of_isMonomial (hX : IsExchangeCore C u N ν h ζ w') {x : HahnSeries ℝ κ}
    (hx : IsMonomial C x) : IsMonomial (exchangeChart C u N ν h ζ w') x := by
  have hR : C.ring ≤ (exchangeChart C u N ν h ζ w').ring :=
    ring_le_exchangeChart (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w')
  obtain ⟨e, he, m, rfl⟩ := hx
  have hz0 : ∀ j, (exchangeChart C u N ν h ζ w').z j ≠ 0 := hX.ζ_ne_zero
  exact isMonomial_mul (C := exchangeChart C u N ν h ζ w') hz0
    (isMonomial_of_isUnitIn ⟨hR he.1, he.2.1, hR he.2.2⟩)
    (isMonomial_prod hz0 _ fun i _ => isMonomial_zpow hz0 (hX.isMonomial_z i) _)

/-- Every adapted monomial of `C` is an adapted monomial of the exchanged chart (step 9 of the proof of Lemma V). Since `z_1 ⋯ z_r = ϖ^n ζ^δ` with all `δ_j ≥ 1`, the quotient `ψ / (ζ_1 ⋯ ζ_r)` is `ψ / (z_1 ⋯ z_r)` times an element of `R♭`. -/
theorem isAdapted (hC : IsMonomialChart L C) (hX : IsExchangeCore C u N ν h ζ w')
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

/-- Each `z_i = ϖ^n ζ^β` lies in the ideal `(ζ)` of the exchanged chart, since some `β_j ≥ 1` as `|z_i| < 1`. -/
theorem isInCoordIdeal_z (hC : IsMonomialChart L C) (hX : IsExchangeCore C u N ν h ζ w')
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
theorem residue_isSeparable_refine (hC : IsMonomialChart L C) (hX : IsExchangeCore C u N ν h ζ w')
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

/-- `u` lies in the ring `R♭` of the exchanged chart: `u = ϖ^n ζ^γ`. -/
theorem u_mem (hX : IsExchangeCore C u N ν h ζ w') : u ∈ (exchangeChart C u N ν h ζ w').ring := by
  obtain ⟨γ, n, hu⟩ := hX.u_eq
  have he : IsUnitIn (exchangeChart C u N ν h ζ w').ring (exchangeUnit C u N ν ^ n) :=
    isUnitIn_zpow hX.isUnitIn_exchangeUnit n
  have hm : exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ γ j ∈ (exchangeChart C u N ν h ζ w').ring :=
    mul_mem he.1 (prod_mem fun j _ => pow_mem (ζ_mem_exchangeChart_ring (C := C)
    (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w') j) (γ j))
  rw [← hu] at hm
  exact hm

end IsExchangeCore

namespace IsExchangeData

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- `ϖ = u^N / z^ν` is a unit of the ring `R♭` of the exchanged chart (`IsExchangeCore.isUnitIn_exchangeUnit`). -/
theorem isUnitIn_exchangeUnit (hX : IsExchangeData L C u N ν h ζ w') :
    IsUnitIn (exchangeChart C u N ν h ζ w').ring (exchangeUnit C u N ν) :=
  hX.toCore.isUnitIn_exchangeUnit

/-- `u` is a monomial of the exchanged chart (`IsExchangeCore.isMonomial_u`). -/
theorem isMonomial_u (hX : IsExchangeData L C u N ν h ζ w') :
    IsMonomial (exchangeChart C u N ν h ζ w') u :=
  hX.toCore.isMonomial_u

/-- `u` is an adapted monomial of the exchanged chart when all `γ_j ≥ 1` (`IsExchangeCore.isAdapted_u`). -/
theorem isAdapted_u (hX : IsExchangeData L C u N ν h ζ w')
    (hγ : ∃ (γ : Fin C.r → ℕ) (n : ℤ), (∀ j, 1 ≤ γ j) ∧
      u = exchangeUnit C u N ν ^ n * ∏ j, ζ j ^ γ j) :
    IsAdapted (exchangeChart C u N ν h ζ w') u :=
  hX.toCore.isAdapted_u hγ

/-- Each monomial coordinate of `C` is a monomial of the exchanged chart (`IsExchangeCore.isMonomial_z`). -/
theorem isMonomial_z (hX : IsExchangeData L C u N ν h ζ w') (i : Fin C.r) :
    IsMonomial (exchangeChart C u N ν h ζ w') (C.z i) :=
  hX.toCore.isMonomial_z i

/-- Every monomial of `C` is a monomial of the exchanged chart (`IsExchangeCore.isMonomial_of_isMonomial`). -/
theorem isMonomial_of_isMonomial (hX : IsExchangeData L C u N ν h ζ w') {x : HahnSeries ℝ κ}
    (hx : IsMonomial C x) : IsMonomial (exchangeChart C u N ν h ζ w') x :=
  hX.toCore.isMonomial_of_isMonomial hx

/-- Every adapted monomial of `C` is an adapted monomial of the exchanged chart (`IsExchangeCore.isAdapted`). -/
theorem isAdapted (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w')
    {ψ : HahnSeries ℝ κ} (hψ : IsAdapted C ψ) : IsAdapted (exchangeChart C u N ν h ζ w') ψ :=
  hX.toCore.isAdapted hC hψ

/-- Each `z_i` lies in the ideal `(ζ)` of the exchanged chart (`IsExchangeCore.isInCoordIdeal_z`). -/
theorem isInCoordIdeal_z (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w')
    (i : Fin C.r) : IsInCoordIdeal ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w') (C.z i) :=
  hX.toCore.isInCoordIdeal_z hC i

/-- The residues of the ring of the exchanged chart are separable over `k(res w′)` (`IsExchangeCore.residue_isSeparable_refine`). -/
theorem residue_isSeparable_refine (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w')
    {f : HahnSeries ℝ κ} (hf : f ∈ ((C.exchangeBase (exchangeUnit C u N ν)
      (h.eval (exchangeUnit C u N ν))).refine ζ w').ring) :
    IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (w' l))) (residue f) :=
  hX.toCore.residue_isSeparable_refine hC hf

/-- `u` lies in the ring `R♭` of the exchanged chart (`IsExchangeCore.u_mem`). -/
theorem u_mem (hX : IsExchangeData L C u N ν h ζ w') : u ∈ (exchangeChart C u N ν h ζ w').ring :=
  hX.toCore.u_mem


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

/-- An element `e` of a Hensel closed ring `H` with `|e| = 1` has all its integer powers in `H`. -/
theorem zpow_mem_of_absVal_eq_one {H : Subring (HahnSeries ℝ κ)} (hH : IsHenselClosed H)
    {e : HahnSeries ℝ κ} (he : e ∈ H) (h1 : absVal e = 1) (n : ℤ) : e ^ n ∈ H := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem he m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (hH.1 _ he h1) m

/-- For an isometric `g` and `x ≠ 0`, `|g(x) / x| = 1`. -/
theorem absVal_map_div_self {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g)
    {x : HahnSeries ℝ κ} (hx : x ≠ 0) : absVal (g x / x) = 1 := by
  rw [map_div₀, hg, div_self ((Valuation.ne_zero_iff _).2 hx)]

/-- For an isometric `g` and a Hensel closed `H`, if `g(x_i) / x_i ∈ H` for nonzero `x_i`, then `g(x^p) / x^p ∈ H` for every integer exponent vector `p`. -/
theorem map_div_mem_of_prod_zpow {H : Subring (HahnSeries ℝ κ)} (hH : IsHenselClosed H)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) {ι : Type*} [Fintype ι]
    {x : ι → HahnSeries ℝ κ} (hx0 : ∀ i, x i ≠ 0) (hx : ∀ i, g (x i) / x i ∈ H) (p : ι → ℤ) :
    g (∏ i, x i ^ p i) / ∏ i, x i ^ p i ∈ H := by
  rw [map_prod, ← Finset.prod_div_distrib]
  refine prod_mem fun i _ => ?_
  rw [map_zpow₀, ← div_zpow]
  exact zpow_mem_of_absVal_eq_one hH (hx i) (absVal_map_div_self hg (hx0 i)) (p i)

/-- If `x ∈ H`, `x ≠ 0` and `g(x) / x ∈ H`, then `g(x) ∈ H`. -/
theorem map_mem_of_div_mem {H : Subring (HahnSeries ℝ κ)} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    {x : HahnSeries ℝ κ} (hx : x ∈ H) (hx0 : x ≠ 0) (hq : g x / x ∈ H) : g x ∈ H := by
  rw [← div_mul_cancel₀ (g x) hx0]
  exact H.mul_mem hq hx

namespace IsExchangeCore

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- One inclusion of the stability of the exchanged chart: if the isometric automorphism `g` maps `R` and the `a_i` into `H♭ = H(C♭, a)`, and `g(z_i) / z_i` and `g(u) / u` lie in `H♭`, then `g(H♭) ⊆ H♭` and `g(ζ_j) / ζ_j ∈ H♭`. The quotients for `ζ_j = z^p u^q` and `ϖ = u^N / z^ν` are products of integer powers of those for `z_i` and `u`, which have absolute value `1`. -/
theorem image_chartHensel_subset (hC : IsMonomialChart L C)
    (hX : IsExchangeCore C u N ν h ζ w') {n : ℕ} {a : Fin n → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g)
    (hR : ∀ x ∈ C.ring, g x ∈ chartHensel (exchangeChart C u N ν h ζ w') a)
    (hz : ∀ i, g (C.z i) / C.z i ∈ chartHensel (exchangeChart C u N ν h ζ w') a)
    (hu : g u / u ∈ chartHensel (exchangeChart C u N ν h ζ w') a)
    (ha : ∀ i, g (a i) ∈ chartHensel (exchangeChart C u N ν h ζ w') a) :
    g '' chartHensel (exchangeChart C u N ν h ζ w') a ⊆
        chartHensel (exchangeChart C u N ν h ζ w') a ∧
      ∀ j, g (ζ j) / ζ j ∈ chartHensel (exchangeChart C u N ν h ζ w') a := by
  obtain ⟨H, hH⟩ : ∃ H, H = hensClosure (Subring.closure
      (((exchangeChart C u N ν h ζ w').ring : Set (HahnSeries ℝ κ)) ∪ Set.range a)) := ⟨_, rfl⟩
  have hcs : chartHensel (exchangeChart C u N ν h ζ w') a = H := by rw [hH]; rfl
  rw [hcs] at hR hz hu ha ⊢
  have hHc : IsHenselClosed H := by rw [hH]; exact isHenselClosed_hensClosure _
  have hD : ∀ f ∈ (exchangeChart C u N ν h ζ w').ring, f ∈ H := fun f hf => by
    rw [hH]
    exact le_hensClosure _ (Subring.subset_closure (Or.inl hf))
  have hu0 : u ≠ 0 := hX.u_ne_zero
  have hq : ∀ p : Fin C.r → ℤ, g (zMonomial C p) / zMonomial C p ∈ H := fun p =>
    map_div_mem_of_prod_zpow hHc hg hC.z_ne_zero hz p
  have hqu : ∀ q : ℤ, g (u ^ q) / u ^ q ∈ H := fun q => by
    rw [map_zpow₀, ← div_zpow]
    exact zpow_mem_of_absVal_eq_one hHc hu (absVal_map_div_self hg hu0) q
  have hζ : ∀ j, g (ζ j) / ζ j ∈ H := fun j => by
    obtain ⟨p, q, hpq⟩ := hX.ζ_eq j
    rw [hpq, map_mul, mul_div_mul_comm]
    exact H.mul_mem (hq p) (hqu q)
  have hϖ0 : exchangeUnit C u N ν ≠ 0 :=
    (Valuation.ne_zero_iff _).1 (by rw [hX.absVal_exchangeUnit]; exact one_ne_zero)
  have hϖ : g (exchangeUnit C u N ν) / exchangeUnit C u N ν ∈ H := by
    have hM := zMonomial_ne_zero hC.z_ne_zero ν
    rw [exchangeUnit, map_div₀, div_div_div_comm, div_eq_mul_inv]
    refine H.mul_mem ?_ (hHc.1 _ (hq ν) (absVal_map_div_self hg hM))
    simpa only [zpow_natCast] using hqu N
  have hmodel : ∀ x ∈ (exchangeChart C u N ν h ζ w').model, g x ∈ H := by
    intro x hx
    change x ∈ Algebra.adjoin k (((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range ζ) ∪
      {exchangeUnit C u N ν}) at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (hx | ⟨j, rfl⟩) | hx
      · exact hR x (mem_localRing_of_mem hx)
      · exact map_mem_of_div_mem (hD _ (ζ_mem_exchangeChart_ring (C := C) (u := u) (N := N)
          (ν := ν) (h := h) (ζ := ζ) (w' := w') j)) (hX.ζ_ne_zero j) (hζ j)
      · rw [Set.mem_singleton_iff.1 hx]
        exact map_mem_of_div_mem (hD _ (mem_localRing_of_mem (exchangeUnit_mem_exchangeChart_model
          (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w')))) hϖ0 hϖ
    | algebraMap c => exact hR _ (Subalgebra.algebraMap_mem C.ring c)
    | add x y _ _ hx hy => rw [map_add]; exact H.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact H.mul_mem hx hy
  have hcl : Subring.closure (((exchangeChart C u N ν h ζ w').ring : Set (HahnSeries ℝ κ)) ∪
      Set.range a) ≤ H.map (g.symm : HahnSeries ℝ κ →+* HahnSeries ℝ κ) := by
    refine Subring.closure_le.2 fun f hf => ?_
    rw [SetLike.mem_coe, Subring.mem_map_equiv, RingEquiv.symm_symm]
    rcases hf with hf | ⟨i, rfl⟩
    · exact map_mem_of_mem_localRing hg hHc hmodel hf
    · exact ha i
  have hle := hensClosure_le hcl (hHc.map hg.symm)
  rw [← hH] at hle
  refine ⟨?_, hζ⟩
  rintro _ ⟨x, hx, rfl⟩
  have := hle hx
  rwa [Subring.mem_map_equiv, RingEquiv.symm_symm] at this

end IsExchangeCore

namespace IsExchangeData

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- One inclusion of the stability of the exchanged chart (`IsExchangeCore.image_chartHensel_subset`). -/
theorem image_chartHensel_subset (hC : IsMonomialChart L C)
    (hX : IsExchangeData L C u N ν h ζ w') {n : ℕ} {a : Fin n → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g)
    (hR : ∀ x ∈ C.ring, g x ∈ chartHensel (exchangeChart C u N ν h ζ w') a)
    (hz : ∀ i, g (C.z i) / C.z i ∈ chartHensel (exchangeChart C u N ν h ζ w') a)
    (hu : g u / u ∈ chartHensel (exchangeChart C u N ν h ζ w') a)
    (ha : ∀ i, g (a i) ∈ chartHensel (exchangeChart C u N ν h ζ w') a) :
    g '' chartHensel (exchangeChart C u N ν h ζ w') a ⊆
        chartHensel (exchangeChart C u N ν h ζ w') a ∧
      ∀ j, g (ζ j) / ζ j ∈ chartHensel (exchangeChart C u N ν h ζ w') a :=
  hX.toCore.image_chartHensel_subset hC hg hR hz hu ha

/-- Step 5 of the proof of Lemma V: let `g` be an isometric automorphism such that, for `g` and `g⁻¹`, the images of `R` and of the `a_i` lie in `H♭ = H(C♭, a)`, and the quotients `g^{±1}(z_i) / z_i` and `g^{±1}(u) / u` lie in `H♭`. Then `g` is stable at `C♭`. The images of the `a_i` are asked to lie in `H♭`, which holds when `g` fixes them. -/
theorem isStableAt_of (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w')
    {n : ℕ} {a : Fin n → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : IsIsometric g)
    (hR : ∀ x ∈ C.ring, g x ∈ chartHensel (exchangeChart C u N ν h ζ w') a ∧
      g.symm x ∈ chartHensel (exchangeChart C u N ν h ζ w') a)
    (hz : ∀ i, g (C.z i) / C.z i ∈ chartHensel (exchangeChart C u N ν h ζ w') a ∧
      g.symm (C.z i) / C.z i ∈ chartHensel (exchangeChart C u N ν h ζ w') a)
    (hu : g u / u ∈ chartHensel (exchangeChart C u N ν h ζ w') a ∧
      g.symm u / u ∈ chartHensel (exchangeChart C u N ν h ζ w') a)
    (ha : ∀ i, g (a i) ∈ chartHensel (exchangeChart C u N ν h ζ w') a ∧
      g.symm (a i) ∈ chartHensel (exchangeChart C u N ν h ζ w') a) :
    IsStableAt (exchangeChart C u N ν h ζ w') a g := by
  obtain ⟨h1, h2⟩ := hX.image_chartHensel_subset hC hg (fun x hx => (hR x hx).1)
    (fun i => (hz i).1) hu.1 (fun i => (ha i).1)
  obtain ⟨h1', -⟩ := hX.image_chartHensel_subset hC hg.symm (fun x hx => (hR x hx).2)
    (fun i => (hz i).2) hu.2 (fun i => (ha i).2)
  exact ⟨subset_antisymm h1 fun x hx => ⟨g.symm x, h1' ⟨x, hx, rfl⟩, g.apply_symm_apply x⟩, h2⟩

/-- Step 5 of the proof of Lemma V: an isometric automorphism `g` that is stable at `C` and fixes `u` is stable at `C♭`. Since `R ⊆ R♭`, `H(C, a) ⊆ H(C♭, a)`, and by Lemma 20.3.3(b) the hypotheses of `isStableAt_of` hold for `g` and `g⁻¹`, with `g^{±1}(u) / u = 1`. -/
theorem isStableAt (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w')
    {n : ℕ} {a : Fin n → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : IsIsometric g) (hst : IsStableAt C a g) (hu : g u = u) :
    IsStableAt (exchangeChart C u N ν h ζ w') a g := by
  have hsub : chartHensel C a ⊆ chartHensel (exchangeChart C u N ν h ζ w') a :=
    hensClosure_mono (Subring.closure_mono (Set.union_subset_union_left _
      (ring_le_exchangeChart (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w'))))
  have hRH : ∀ f ∈ (C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a, f ∈ chartHensel C a :=
    fun f hf => le_hensClosure _ (Subring.subset_closure hf)
  have hs := hst.symm hg
  have hmem : ∀ f ∈ (C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a,
      g f ∈ chartHensel (exchangeChart C u N ν h ζ w') a ∧
        g.symm f ∈ chartHensel (exchangeChart C u N ν h ζ w') a := fun f hf => by
    refine ⟨hsub ?_, hsub ?_⟩
    · rw [← hst.1]
      exact Set.mem_image_of_mem _ (hRH f hf)
    · rw [← hs.1]
      exact Set.mem_image_of_mem _ (hRH f hf)
  have hu' : g.symm u = u := (RingEquiv.symm_apply_eq g).2 hu.symm
  have hu0 : u ≠ 0 := fun h0 => hX.transcendental (h0 ▸ isAlgebraic_zero)
  have h1 : (1 : HahnSeries ℝ κ) ∈ chartHensel (exchangeChart C u N ν h ζ w') a :=
    (hensClosure _).one_mem
  refine hX.isStableAt_of hC hg (fun x hx => hmem x (Or.inl hx))
    (fun i => ⟨hsub (hst.2 i), hsub (hs.2 i)⟩) ?_ (fun i => hmem _ (Or.inr ⟨i, rfl⟩))
  rw [hu, hu', div_self hu0]
  exact ⟨h1, h1⟩

end IsExchangeData

namespace IsExchangeCore

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- Monomial denominators for the exchanged chart (step 9 of the proof of Lemma V): if `C` has monomial denominators over `A`, then `C♭` has monomial denominators over `A[u]`. The elements `t` with `t b ∈ A[u]` for a monomial `b ∈ A[u]` of `C♭` form a subalgebra, which contains the model of `C` and the elements `z_i^{±1}` and `u^{±1}`, hence `ζ_j = z^p u^q` and `ϖ = u^N / z^ν`. For `f = a / s` with `|s| = 1`, the denominator for `a` times `s` times the denominator for `s` works, since `s` is a unit of `R♭`. -/
theorem hasMonomialDenominators (hC : IsMonomialChart L C)
    (hX : IsExchangeCore C u N ν h ζ w') {A : Subalgebra k (HahnSeries ℝ κ)}
    (hA : HasMonomialDenominators C A) :
    HasMonomialDenominators (exchangeChart C u N ν h ζ w')
      (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ {u})) := by
  obtain ⟨S, hS⟩ : ∃ S, S = Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ {u}) := ⟨_, rfl⟩
  rw [← hS]
  have hz0 : ∀ j, (exchangeChart C u N ν h ζ w').z j ≠ 0 := hX.ζ_ne_zero
  have hR : C.ring ≤ (exchangeChart C u N ν h ζ w').ring :=
    ring_le_exchangeChart (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w')
  have hu0 : u ≠ 0 := hX.u_ne_zero
  have huS : u ∈ S := by rw [hS]; exact Algebra.subset_adjoin (Or.inr rfl)
  have hAS : ∀ x ∈ A, x ∈ S := fun x hx => by rw [hS]; exact Algebra.subset_adjoin (Or.inl hx)
  let T : Subalgebra k (HahnSeries ℝ κ) :=
    { carrier := {t | ∃ b ∈ S, IsMonomial (exchangeChart C u N ν h ζ w') b ∧ t * b ∈ S}
      mul_mem' := fun {x y} hx hy => by
        obtain ⟨b, hb, hbm, hxb⟩ := hx
        obtain ⟨c, hc, hcm, hyc⟩ := hy
        refine ⟨b * c, mul_mem hb hc, isMonomial_mul hz0 hbm hcm, ?_⟩
        rw [mul_mul_mul_comm]
        exact mul_mem hxb hyc
      add_mem' := fun {x y} hx hy => by
        obtain ⟨b, hb, hbm, hxb⟩ := hx
        obtain ⟨c, hc, hcm, hyc⟩ := hy
        refine ⟨b * c, mul_mem hb hc, isMonomial_mul hz0 hbm hcm, ?_⟩
        rw [show (x + y) * (b * c) = x * b * c + y * c * b by ring]
        exact add_mem (mul_mem hxb hc) (mul_mem hyc hb)
      algebraMap_mem' := fun c => ⟨1, one_mem _, isMonomial_one, by
        rw [mul_one]
        exact algebraMap_mem _ c⟩ }
  have hT : ∀ t, t ∈ T ↔ ∃ b ∈ S, IsMonomial (exchangeChart C u N ν h ζ w') b ∧ t * b ∈ S :=
    fun _ => Iff.rfl
  have hRT : ∀ x ∈ C.ring, x ∈ T := fun x hx => by
    obtain ⟨b, hb, hbm, hxb⟩ := hA.2 x hx
    exact (hT x).2 ⟨b, hAS b hb, hX.isMonomial_of_isMonomial hbm, hAS _ hxb⟩
  have hPmul : ∀ x y, x ∈ T ∧ x⁻¹ ∈ T → y ∈ T ∧ y⁻¹ ∈ T → x * y ∈ T ∧ (x * y)⁻¹ ∈ T :=
    fun x y hx hy => ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩
  have hPzpow : ∀ x, x ∈ T ∧ x⁻¹ ∈ T → ∀ n : ℤ, x ^ n ∈ T ∧ (x ^ n)⁻¹ ∈ T := by
    intro x hx n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast, ← inv_pow]
      exact ⟨pow_mem hx.1 m, pow_mem hx.2 m⟩
    · rw [zpow_neg, inv_inv, zpow_natCast, ← inv_pow]
      exact ⟨pow_mem hx.2 m, pow_mem hx.1 m⟩
  have hPz : ∀ i, C.z i ∈ T ∧ (C.z i)⁻¹ ∈ T := fun i => by
    obtain ⟨b, hb, hbm, hzb⟩ := hA.2 _ (hC.z_mem i)
    refine ⟨hRT _ (hC.z_mem i), (hT _).2 ⟨C.z i * b, hAS _ hzb,
      isMonomial_mul hz0 (hX.isMonomial_z i) (hX.isMonomial_of_isMonomial hbm), ?_⟩⟩
    rw [← mul_assoc, inv_mul_cancel₀ (hC.z_ne_zero i), one_mul]
    exact hAS b hb
  have hPu : u ∈ T ∧ u⁻¹ ∈ T :=
    ⟨(hT u).2 ⟨1, one_mem _, isMonomial_one, by rw [mul_one]; exact huS⟩,
      (hT _).2 ⟨u, huS, hX.isMonomial_u, by rw [inv_mul_cancel₀ hu0]; exact one_mem _⟩⟩
  have hPM : ∀ p : Fin C.r → ℤ, zMonomial C p ∈ T ∧ (zMonomial C p)⁻¹ ∈ T := fun p => by
    unfold zMonomial
    refine Finset.prod_induction _ (fun x => x ∈ T ∧ x⁻¹ ∈ T) hPmul ?_
      fun i _ => hPzpow _ (hPz i) (p i)
    rw [inv_one]
    exact ⟨one_mem _, one_mem _⟩
  have hmodel : (exchangeChart C u N ν h ζ w').model ≤ T := by
    change Algebra.adjoin k (((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range ζ) ∪
      {exchangeUnit C u N ν}) ≤ T
    refine Algebra.adjoin_le ?_
    rintro x ((hx | ⟨j, rfl⟩) | hx)
    · exact hRT x (mem_localRing_of_mem hx)
    · obtain ⟨p, q, hpq⟩ := hX.ζ_eq j
      rw [hpq]
      exact (hPmul _ _ (hPM p) (hPzpow u hPu q)).1
    · rw [Set.mem_singleton_iff.1 hx, exchangeUnit, div_eq_mul_inv]
      exact mul_mem (pow_mem hPu.1 N) (hPM ν).2
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · rw [hS] at hx
    refine (Algebra.adjoin_le (S := (exchangeChart C u N ν h ζ w').ring) ?_) hx
    rintro y (hy | hy)
    · exact hR (hA.1 hy)
    · rw [Set.mem_singleton_iff.1 hy]
      exact hX.u_mem
  · obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
    obtain ⟨ba, hba, hbam, haS⟩ := (hT a).1 (hmodel ha)
    obtain ⟨bs, hbs, hbsm, hsS⟩ := (hT s).1 (hmodel hs)
    have hs0 : s ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hs1]; exact one_ne_zero)
    refine ⟨s * bs * ba, mul_mem hsS hba, isMonomial_mul hz0 (isMonomial_mul hz0
      (isMonomial_of_isUnitIn (isUnitIn_of_mem_model hs hs1)) hbsm) hbam, ?_⟩
    rw [mul_assoc s, ← mul_assoc (a / s), div_mul_cancel₀ a hs0,
      show a * (bs * ba) = a * ba * bs by ring]
    exact mul_mem haS hbs

end IsExchangeCore

/-- Monomial denominators for the exchanged chart (`IsExchangeCore.hasMonomialDenominators`). -/
theorem IsExchangeData.hasMonomialDenominators {L : IntermediateField k (HahnSeries ℝ κ)}
    (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w')
    {A : Subalgebra k (HahnSeries ℝ κ)} (hA : HasMonomialDenominators C A) :
    HasMonomialDenominators (exchangeChart C u N ν h ζ w')
      (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ {u})) :=
  hX.toCore.hasMonomialDenominators hC hA

/-- The power series over `Ω` whose coefficients all lie in the subalgebra `R`. -/
noncomputable def seriesIn (R : Subalgebra k (HahnSeries ℝ κ)) : Subring (PowerSeries (HahnSeries ℝ κ)) :=
  (PowerSeries.map R.val.toRingHom).range

theorem mem_seriesIn {R : Subalgebra k (HahnSeries ℝ κ)} {p : PowerSeries (HahnSeries ℝ κ)} :
    p ∈ seriesIn R ↔ ∀ e, PowerSeries.coeff e p ∈ R := by
  refine ⟨?_, fun hp => ⟨PowerSeries.mk fun e => ⟨PowerSeries.coeff e p, hp e⟩, ?_⟩⟩
  · rintro ⟨q, rfl⟩ e
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff e q).2
  · ext e
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl

theorem C_mem_seriesIn {R : Subalgebra k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ} (hx : x ∈ R) :
    PowerSeries.C x ∈ seriesIn R := by
  refine mem_seriesIn.2 fun e => ?_
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hx
  · exact zero_mem _

/-- A power series over `R` whose constant coefficient is a unit of `R` has its inverse over `R`. -/
theorem mem_seriesIn_of_mul_eq_one {R : Subalgebra k (HahnSeries ℝ κ)}
    {p p' : PowerSeries (HahnSeries ℝ κ)} (hp : p ∈ seriesIn R)
    (hc : IsUnitIn R (PowerSeries.constantCoeff p)) (hpp : p * p' = 1) : p' ∈ seriesIn R := by
  obtain ⟨q, rfl⟩ := hp
  have hq : ((PowerSeries.constantCoeff q : R) : HahnSeries ℝ κ) =
      PowerSeries.constantCoeff (PowerSeries.map R.val.toRingHom q) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    rfl
  have hu : IsUnit (PowerSeries.constantCoeff q) := by
    rw [← hq] at hc
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hc.2.2⟩, Subtype.ext (mul_inv_cancel₀ hc.2.1)⟩
  obtain ⟨U, hU⟩ := PowerSeries.isUnit_iff_constantCoeff.2 hu
  refine ⟨((U⁻¹ : (PowerSeries R)ˣ) : PowerSeries R), ?_⟩
  refine (left_inv_eq_right_inv (a := PowerSeries.map R.val.toRingHom q) ?_ ?_).symm
  · rw [mul_comm]
    exact hpp
  · rw [← map_mul, ← hU, Units.mul_inv, map_one]

variable {F : IntermediateField k (HahnSeries ℝ κ)} {α : F →ₐ[k] PowerSeries F}
  {v : HahnSeries ℝ κ}

variable (F α v) in
/-- The series `∑_e v^e coeff_e(α(f)) X^e` over `Ω`, a ring map of `f ∈ F`. -/
noncomputable def rescaledSeries : F →+* PowerSeries (HahnSeries ℝ κ) :=
  (PowerSeries.rescale v).comp ((PowerSeries.map F.val.toRingHom).comp α.toRingHom)

theorem coeff_rescaledSeries (f : F) (e : ℕ) :
    PowerSeries.coeff e (rescaledSeries F α v f) = v ^ e * seriesCoeff F α e f := by
  rw [rescaledSeries, RingHom.comp_apply, PowerSeries.coeff_rescale, RingHom.comp_apply,
    PowerSeries.coeff_map, seriesCoeff, ofAmbient_coe]
  rfl

theorem constantCoeff_rescaledSeries (hα : ∀ f : F, PowerSeries.constantCoeff (α f) = f)
    (f : F) : PowerSeries.constantCoeff (rescaledSeries F α v f) = f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rescaledSeries, pow_zero, one_mul,
    seriesCoeff, ofAmbient_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply, hα]

variable (F α v) in
/-- The series `∑_e v^e coeff_e(α(f)) / f X^e`, multiplicative in `f ∈ F`. -/
noncomputable def quotSeries : F →* PowerSeries (HahnSeries ℝ κ) where
  toFun f := rescaledSeries F α v f * PowerSeries.C ((f⁻¹ : F) : HahnSeries ℝ κ)
  map_one' := by simp
  map_mul' f g := by
    simp only [map_mul, mul_inv, IntermediateField.coe_mul]
    ring

theorem quotSeries_apply (f : F) :
    quotSeries F α v f = rescaledSeries F α v f * PowerSeries.C ((f⁻¹ : F) : HahnSeries ℝ κ) :=
  rfl

theorem coeff_quotSeries (f : F) (e : ℕ) :
    PowerSeries.coeff e (quotSeries F α v f) = v ^ e * seriesCoeff F α e f / f := by
  rw [quotSeries_apply, PowerSeries.coeff_mul_C, coeff_rescaledSeries, IntermediateField.coe_inv,
    div_eq_mul_inv]

theorem rescaledSeries_eq_quotSeries_mul {f : F} (hf : f ≠ 0) :
    rescaledSeries F α v f = quotSeries F α v f * PowerSeries.C (f : HahnSeries ℝ κ) := by
  rw [quotSeries_apply, mul_assoc, ← map_mul, ← IntermediateField.coe_mul, inv_mul_cancel₀ hf,
    IntermediateField.coe_one, map_one, mul_one]

theorem constantCoeff_quotSeries (hα : ∀ f : F, PowerSeries.constantCoeff (α f) = f) {f : F}
    (hf : f ≠ 0) : PowerSeries.constantCoeff (quotSeries F α v f) = 1 := by
  rw [quotSeries_apply, map_mul, constantCoeff_rescaledSeries hα, PowerSeries.constantCoeff_C,
    ← IntermediateField.coe_mul, mul_inv_cancel₀ hf, IntermediateField.coe_one]

namespace IsExchangeData

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- Step 6 of the proof of Lemma V, the integrality of a translation on the exchanged chart: let `α : F → F⟦X⟧` be a `k`-algebra map with constant coefficient the identity on a field `F ⊇ L(u)`, and `v ∈ Ω`, such that `v^e coeff_e α(f)` lies in `R♭` for `f ∈ R`, and `v^e coeff_e α(x) / x` lies in `R♭` for `x = z_i` and `x = u`. Then `v^e coeff_e α(f) ∈ R♭` for every `f ∈ R♭`, and `v^e coeff_e α(ζ_j) / ζ_j ∈ R♭`. The map `f ↦ ∑_e v^e coeff_e α(f) X^e` is a ring map, the series `∑_e v^e coeff_e α(x) / x X^e` are multiplicative in `x` and have constant coefficient `1`, so they lie over `R♭` for every Laurent monomial in `z` and `u`, such as `ζ_j` and `ϖ`. -/
theorem integral (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w')
    (hF : adjoinTuple L ![u] ≤ F) (hα : ∀ f : F, PowerSeries.constantCoeff (α f) = f)
    (hR : ∀ f ∈ C.ring, ∀ e, v ^ e * seriesCoeff F α e f ∈ (exchangeChart C u N ν h ζ w').ring)
    (hz : ∀ i e, v ^ e * seriesCoeff F α e (C.z i) / C.z i ∈ (exchangeChart C u N ν h ζ w').ring)
    (hu : ∀ e, v ^ e * seriesCoeff F α e u / u ∈ (exchangeChart C u N ν h ζ w').ring) :
    (∀ f ∈ (exchangeChart C u N ν h ζ w').ring, ∀ e,
        v ^ e * seriesCoeff F α e f ∈ (exchangeChart C u N ν h ζ w').ring) ∧
      ∀ j e, v ^ e * seriesCoeff F α e ((exchangeChart C u N ν h ζ w').z j) /
        (exchangeChart C u N ν h ζ w').z j ∈ (exchangeChart C u N ν h ζ w').ring := by
  have hM := hX.isMonomialChart hC
  have hRF : ∀ x ∈ (exchangeChart C u N ν h ζ w').ring, x ∈ F := by
    rintro _ ⟨a, ha, s, hs, -, rfl⟩
    exact div_mem (hF (hM.model.2.1 ha)) (hF (hM.model.2.1 hs))
  have hCR : C.ring ≤ (exchangeChart C u N ν h ζ w').ring :=
    ring_le_exchangeChart (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w')
  have hζR : ∀ j, ζ j ∈ (exchangeChart C u N ν h ζ w').ring := fun j =>
    ζ_mem_exchangeChart_ring (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w') j
  have hϖR : exchangeUnit C u N ν ∈ (exchangeChart C u N ν h ζ w').ring :=
    hX.isUnitIn_exchangeUnit.1
  obtain ⟨R', hR'⟩ : ∃ R', R' = (exchangeChart C u N ν h ζ w').ring := ⟨_, rfl⟩
  rw [← hR'] at hR hz hu hRF hCR hζR hϖR ⊢
  have hΦ : ∀ f : F, rescaledSeries F α v f ∈ seriesIn R' ↔
      ∀ e, v ^ e * seriesCoeff F α e f ∈ R' := fun f => by
    simp only [mem_seriesIn, coeff_rescaledSeries]
  have hΨ : ∀ f : F, quotSeries F α v f ∈ seriesIn R' ↔
      ∀ e, v ^ e * seriesCoeff F α e f / f ∈ R' := fun f => by
    simp only [mem_seriesIn, coeff_quotSeries]
  let Q : Submonoid (HahnSeries ℝ κ) :=
    { carrier := {x | ∃ hx : x ∈ F, quotSeries F α v ⟨x, hx⟩ ∈ seriesIn R'}
      mul_mem' := fun {x y} hx hy => by
        obtain ⟨hx, hqx⟩ := hx
        obtain ⟨hy, hqy⟩ := hy
        refine ⟨mul_mem hx hy, ?_⟩
        rw [show (⟨x * y, mul_mem hx hy⟩ : F) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
        exact mul_mem hqx hqy
      one_mem' := ⟨one_mem F, by
        rw [show (⟨1, one_mem F⟩ : F) = 1 from rfl, map_one]
        exact one_mem _⟩ }
  have hQ : ∀ x, x ∈ Q ↔ ∃ hx : x ∈ F, quotSeries F α v ⟨x, hx⟩ ∈ seriesIn R' := fun _ => Iff.rfl
  have hQinv : ∀ x ∈ Q, x⁻¹ ∈ Q := by
    intro x hx
    obtain ⟨hxF, hq⟩ := (hQ x).1 hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rwa [inv_zero]
    have hy0 : (⟨x, hxF⟩ : F) ≠ 0 := fun h0 => hx0 (congrArg Subtype.val h0)
    refine (hQ _).2 ⟨inv_mem hxF, mem_seriesIn_of_mul_eq_one hq ?_ ?_⟩
    · rw [constantCoeff_quotSeries hα hy0]
      exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
    · rw [show (⟨x⁻¹, inv_mem hxF⟩ : F) = (⟨x, hxF⟩ : F)⁻¹ from rfl, ← map_mul,
        mul_inv_cancel₀ hy0, map_one]
  have hQzpow : ∀ x ∈ Q, ∀ n : ℤ, x ^ n ∈ Q := by
    intro x hx n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]
      exact pow_mem hx m
    · rw [zpow_neg, zpow_natCast]
      exact hQinv _ (pow_mem hx m)
  have hzQ : ∀ i, C.z i ∈ Q := fun i =>
    (hQ _).2 ⟨hRF _ (hCR (hC.z_mem i)), (hΨ _).2 (hz i)⟩
  have huQ : u ∈ Q := by
    have huF : u ∈ F := hRF _ (hR' ▸ hX.u_mem)
    exact (hQ _).2 ⟨huF, (hΨ ⟨u, huF⟩).2 hu⟩
  have hMQ : ∀ p : Fin C.r → ℤ, zMonomial C p ∈ Q := fun p =>
    prod_mem fun i _ => hQzpow _ (hzQ i) (p i)
  have hζQ : ∀ j, ζ j ∈ Q := fun j => by
    obtain ⟨p, q, hpq⟩ := hX.ζ_eq j
    rw [hpq]
    exact mul_mem (hMQ p) (hQzpow _ huQ q)
  have hϖQ : exchangeUnit C u N ν ∈ Q := by
    rw [exchangeUnit, div_eq_mul_inv]
    exact mul_mem (pow_mem huQ N) (hQinv _ (hMQ ν))
  have hgood : ∀ x ∈ R', x ∈ Q → ∃ hx : x ∈ F, rescaledSeries F α v ⟨x, hx⟩ ∈ seriesIn R' := by
    intro x hxR hx
    obtain ⟨hxF, hq⟩ := (hQ x).1 hx
    refine ⟨hxF, ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [show (⟨0, hxF⟩ : F) = 0 from rfl, map_zero]
      exact zero_mem _
    rw [rescaledSeries_eq_quotSeries_mul fun h0 => hx0 (congrArg Subtype.val h0)]
    exact mul_mem hq (C_mem_seriesIn hxR)
  let G : Subalgebra k (HahnSeries ℝ κ) :=
    { carrier := {x | ∃ hx : x ∈ F, rescaledSeries F α v ⟨x, hx⟩ ∈ seriesIn R'}
      mul_mem' := fun {x y} hx hy => by
        obtain ⟨hx, hqx⟩ := hx
        obtain ⟨hy, hqy⟩ := hy
        refine ⟨mul_mem hx hy, ?_⟩
        rw [show (⟨x * y, mul_mem hx hy⟩ : F) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
        exact mul_mem hqx hqy
      add_mem' := fun {x y} hx hy => by
        obtain ⟨hx, hqx⟩ := hx
        obtain ⟨hy, hqy⟩ := hy
        refine ⟨add_mem hx hy, ?_⟩
        rw [show (⟨x + y, add_mem hx hy⟩ : F) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
        exact add_mem hqx hqy
      algebraMap_mem' := fun c => by
        have hc : algebraMap k (HahnSeries ℝ κ) c ∈ C.ring := algebraMap_mem _ c
        exact ⟨hRF _ (hCR hc), (hΦ _).2 (hR _ hc)⟩ }
  have hG : ∀ x, x ∈ G ↔ ∃ hx : x ∈ F, rescaledSeries F α v ⟨x, hx⟩ ∈ seriesIn R' :=
    fun _ => Iff.rfl
  have hmodel : (exchangeChart C u N ν h ζ w').model ≤ G := by
    change Algebra.adjoin k (((C.model : Set (HahnSeries ℝ κ)) ∪ Set.range ζ) ∪
      {exchangeUnit C u N ν}) ≤ G
    refine Algebra.adjoin_le ?_
    rintro x ((hx | ⟨j, rfl⟩) | hx)
    · have hxR : x ∈ C.ring := mem_localRing_of_mem hx
      exact (hG x).2 ⟨hRF _ (hCR hxR), (hΦ _).2 (hR x hxR)⟩
    · exact (hG _).2 (hgood _ (hζR j) (hζQ j))
    · rw [Set.mem_singleton_iff.1 hx]
      exact (hG _).2 (hgood _ hϖR hϖQ)
  refine ⟨fun f hf e => ?_, fun j e => ?_⟩
  · have hfF := hRF f hf
    rw [hR'] at hf
    obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
    obtain ⟨haF, hΦa⟩ := (hG a).1 (hmodel ha)
    obtain ⟨hsF, hΦs⟩ := (hG s).1 (hmodel hs)
    have hs0 : (⟨s, hsF⟩ : F) ≠ 0 := fun h0 => by
      have : s = 0 := congrArg Subtype.val h0
      rw [this, map_zero] at hs1
      exact zero_ne_one hs1
    have hsu : IsUnitIn R' s := hR' ▸ isUnitIn_of_mem_model hs hs1
    have hinv : rescaledSeries F α v (⟨s, hsF⟩ : F)⁻¹ ∈ seriesIn R' := by
      refine mem_seriesIn_of_mul_eq_one hΦs ?_ ?_
      · rw [constantCoeff_rescaledSeries hα]
        exact hsu
      · rw [← map_mul, mul_inv_cancel₀ hs0, map_one]
    have hdiv : rescaledSeries F α v ⟨a / s, hfF⟩ ∈ seriesIn R' := by
      rw [show (⟨a / s, hfF⟩ : F) = ⟨a, haF⟩ * (⟨s, hsF⟩ : F)⁻¹ from rfl, map_mul]
      exact mul_mem hΦa hinv
    exact (hΦ _).1 hdiv e
  · obtain ⟨hζF, hq⟩ := (hQ _).1 (hζQ j)
    exact (hΨ ⟨ζ j, hζF⟩).1 hq e

end IsExchangeData

end Singularity.Charts
