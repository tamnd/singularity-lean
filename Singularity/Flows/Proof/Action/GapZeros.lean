/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Norm
import Singularity.Flows.Proof.Level.BaseGap
import Singularity.Flows.Proof.Polydisc.NormEval
import Singularity.Flows.Proof.Tate.SmoothCommonZeros

/-!
# The zeros of the rescaled gap series

This file is step 5 of the residue points of item F41 of the plan for Statement F (issue #1434),
for the field `KK` of the tangent polydisc.

The first result restates the theorem on smooth common zeros
(`Singularity.Tate.finite_and_isSeparable_of_le_det`) for a large valued field `(P, w)` and a
subfield `E` of `P` that is closed for `w`, in terms of `w` and of values at points. Let
`f_1, ..., f_j` be series over `E` in `j` variables whose coefficients at `u` are at most
`B r^|u|` for some `r < 1`, and suppose that the Jacobian determinant of `f` has absolute value at
least `d > 0` on the closed unit polydisc of `P`. Then the common zeros of `f` in that polydisc form
a finite set, and their coordinates are separable over `E`.

The second result applies it to `E = KK` and the rescaled gap series `G_m(π X)` of
`Level/BaseGap.lean`, for `π ∈ K'` with `0 < |π| < 1`. Their coefficients at `u` are at most
`|π|^|u| |v_m|`, and their Jacobian determinant has absolute value `|π|^j |d| > 0` on the closed
unit polydisc.

## Main results

* `Singularity.IsLargeValuedField.finite_and_isSeparable_of_le_valuation_det`: smooth common zeros
  over a closed subfield of a large valued field.
* `Singularity.Model.LevelData.finite_and_isSeparable_scaledGap`: the common zeros of the `G_m(π X)`
  in the closed unit polydisc are finitely many, with coordinates separable over `KK`.

## Proof

Take the norm `‖x‖ = w x` of `IsLargeValuedField.normedField`. Then `P` is a complete ultrametric
normed field, `E` is closed in it and so complete, and `P` is a normed `E`-algebra. The value of a
series at a point is `Singularity.Polydisc.eval` (`Singularity.Polydisc.valueAt_valuation`), so
the hypotheses and the conclusion of the theorem on smooth common zeros are the ones above. Only
finitely many `u` have `|u| ≤ N`, so the coefficient bound makes each `f_i` restricted.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace IsLargeValuedField

open Polydisc Tate

variable {k P : Type*} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0}
  (h : IsLargeValuedField k w) {j : ℕ}

include h in
/-- **Smooth common zeros over a closed subfield.** Let `E` be a subfield of a large valued field
`P`, closed for `w`, and `f_1, ..., f_j` series over `E` whose coefficients at `u` are at most
`B r^|u|` with `r < 1`. If the Jacobian determinant of `f` has absolute value at least `d > 0` on
the closed unit polydisc of `P`, the common zeros of `f` in that polydisc are finitely many, and
their coordinates are separable over `E`. -/
theorem finite_and_isSeparable_of_le_valuation_det {E : Subfield P}
    (hE : IsValuedClosed w (E : Set P)) {f : Fin j → MvPowerSeries (Fin j) E} {r : ℝ≥0}
    (hr : r < 1) (hf : ∀ i, ∃ B : ℝ≥0, ∀ u, w ((coeff u (f i) : E) : P) ≤ B * r ^ u.degree)
    {d : ℝ≥0} (hd : 0 < d) (hdet : ∀ x : Fin j → P, (∀ i, w (x i) ≤ 1) →
      d ≤ w (Matrix.of fun a b => valueAt w x (pderiv b (map E.subtype (f a)))).det) :
    {x : Fin j → P | (∀ i, w (x i) ≤ 1) ∧ ∀ i, valueAt w x (map E.subtype (f i)) = 0}.Finite ∧
      ∀ x : Fin j → P, (∀ i, w (x i) ≤ 1) → (∀ i, valueAt w x (map E.subtype (f i)) = 0) →
        ∀ i, IsSeparable E (x i) := by
  let _ := h.normedField
  have : IsUltrametricDist P := h.isUltrametricDist
  have : CompleteSpace P := h.completeSpace
  have hn : ∀ x : P, ‖x‖ = (w x : ℝ) := h.norm_eq
  have hv : NormedField.valuation (K := P) = w := Valuation.ext h.valuation_eq
  have hev : ∀ (x : Fin j → P) g, eval x g = valueAt w x g := fun x g => by
    rw [← valueAt_valuation, hv]
  have : CompleteSpace E := by
    refine IsComplete.completeSpace_coe (IsClosed.isComplete ?_)
    rw [← closure_subset_iff_isClosed, ← h.valuedClosure_eq_closure]
    exact hE
  let _ : NormedAlgebra E P :=
    { (inferInstance : Algebra E P) with
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def, norm_mul]
        exact le_rfl }
  have hball : ∀ x : Fin j → P, (∀ i, ‖x i‖ ≤ 1) ↔ ∀ i, w (x i) ≤ 1 := fun x =>
    forall_congr' fun i => by rw [hn]; exact NNReal.coe_le_one
  have hzero : ∀ x : Fin j → P, valuesAt (fun i => map (algebraMap E P) (f i)) x = 0 ↔
      ∀ i, valueAt w x (map E.subtype (f i)) = 0 := fun x => by
    rw [funext_iff]
    exact forall_congr' fun i => by rw [← hev]; exact Iff.rfl
  have hres : ∀ i, IsRestrictedSeries (f i) := fun i => by
    obtain ⟨B, hB⟩ := hf i
    refine isRestrictedSeries_iff.2 fun ε hε => ?_
    have hB1 : (0 : ℝ) < B + 1 := by positivity
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (div_pos hε hB1) (show (r : ℝ) < 1 by exact_mod_cast hr)
    refine (Finsupp.finite_of_degree_le N).subset fun t ht => ?_
    by_contra hlt
    change ε ≤ ‖((coeff t (f i) : E) : P)‖ at ht
    have h1 : (w ((coeff t (f i) : E) : P) : ℝ) ≤ B * (r : ℝ) ^ N :=
      calc (w ((coeff t (f i) : E) : P) : ℝ) ≤ B * (r : ℝ) ^ t.degree := by exact_mod_cast hB t
        _ ≤ B * (r : ℝ) ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r.2
            (by exact_mod_cast hr.le) (le_of_lt (not_le.1 hlt))) B.2
    have h2 : (B : ℝ) * (r : ℝ) ^ N < ε :=
      calc (B : ℝ) * (r : ℝ) ^ N ≤ (B + 1) * (r : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg r.2 N)
        _ = (r : ℝ) ^ N * (B + 1) := mul_comm _ _
        _ < ε := (lt_div_iff₀ hB1).1 hN
    exact absurd ht (not_le.2 ((hn _).trans_lt (h1.trans_lt h2)))
  have hjac : ∀ x : Fin j → P, jacobianAt (fun i => map (algebraMap E P) (f i)) x =
      Matrix.of fun a b => valueAt w x (pderiv b (map E.subtype (f a))) := fun x => by
    ext a b
    rw [jacobianAt, Matrix.of_apply, Matrix.of_apply, hev]
    rfl
  obtain ⟨hfin, hsep⟩ := finite_and_isSeparable_of_le_det (E := E) (P := P) hres
    (c := (d : ℝ)) (by exact_mod_cast hd) fun x hx => by
      rw [hjac, hn]
      exact_mod_cast hdet x ((hball x).1 hx)
  exact ⟨hfin.subset fun x hx => ⟨(hball x).2 hx.1, (hzero x).2 hx.2⟩,
    fun x hx hz => hsep x ((hball x).2 hx) ((hzero x).2 hz)⟩

end IsLargeValuedField

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ) [hp : Fact p.Prime] [CharP P p] [CharP Y.T.K' p]

/-- **The zeros of the rescaled gap series.** Over a state frame, for `π ∈ K'` with
`0 < |π| < 1`, the common zeros of the `G_m(π X)` in the closed unit polydisc of `P` are finitely
many, and their coordinates are separable over `KK`. -/
theorem finite_and_isSeparable_scaledGap [CharP K p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) {π : Y.T.K'} (hπ0 : (π : P) ≠ 0)
    (hπ : w (π : P) < 1) :
    {x : Fin j → P | (∀ i, w (x i) ≤ 1) ∧
        ∀ m, valueAt w x (map Y.T.K'.subtype (Y.scaledGap π m)) = 0}.Finite ∧
      ∀ x : Fin j → P, (∀ i, w (x i) ≤ 1) →
        (∀ m, valueAt w x (map Y.T.K'.subtype (Y.scaledGap π m)) = 0) →
          ∀ i, IsSeparable Y.T.KK (x i) := by
  have hmap : ∀ m, map Y.T.KK.subtype (map (Subfield.inclusion Y.T.K'_le) (Y.scaledGap π m)) =
      map Y.T.K'.subtype (Y.scaledGap π m) := fun m => by
    ext u
    simp only [coeff_map]
    rfl
  have h := Y.T.isLarge.finite_and_isSeparable_of_le_valuation_det Y.T.isValuedClosed
    (f := fun m => map (Subfield.inclusion Y.T.K'_le) (Y.scaledGap π m)) hπ
    (fun m => ⟨w (η (t (Fin.castLE hj m))), fun u => by
      have h1 := Y.valuation_coeff_map_scaledGap_le π m u
      rw [coeff_map] at h1
      rw [mul_comm]
      exact h1⟩)
    (mul_pos (pow_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hπ0)) j)
      (Y.valuation_constantCoeff_jacobian_β_pos hS))
    fun x hx => by
      simp only [hmap]
      exact (Y.valuation_det_valueAt_pderiv_scaledGap hS hπ hx).ge
  simp only [hmap] at h
  exact h

end LevelData

end Model

end Singularity
