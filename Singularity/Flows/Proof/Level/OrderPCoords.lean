/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.OrderPRising
import Singularity.Flows.Proof.Level.FibreEquiv

/-!
# Artin-Schreier coordinates for an automorphism of order `p`

This file is step Q3 (second part) of Lemma Q of the plan for Statement F (issue #1434). Let `τ` be a unit polydisc automorphism over a spherically complete field `P` of characteristic `p`, with `τ^p = id`, whose displacement is at most `|π|`, where `π` is the constant term of `τ a₀`. Then there are coordinates `V` of the closed unit polydisc, vanishing at the origin, in which `τ` acts by `V a₀ ↦ V a₀ + π` and fixes the other coordinates.

## Main results

* `Singularity.Polydisc.valuation_coeff_risingSlice_le`: the linear part of `R_(i+2)` is small.
* `Singularity.Polydisc.valuation_coeff_piOp_X_sub_le`: the linear part of `Π (X b)` modulo `π`.
* `Singularity.Polydisc.exists_coords_of_orderP`: the coordinates `V`.

## Proof

Take the slice `h` of `Singularity.Polydisc.exists_slice_of_orderP`, put `V a₀ = h` and `V b = Π (X b)` for `b ≠ a₀`, with the operator `Π` of `Level/OrderPRising.lean`. Then `τ* h = h + π` and `τ* (Π f) = Π f`. Since `h(0) = 0`, the linear part of `R_(i+2)` is divisible by `π`, so the linear part of `Π (X b)` is `X b - (D X b)(0) X a₀` modulo the open unit ball. The matrix of linear parts is then congruent to `1 + u e_(a₀)ᵀ` with `u a₀ = 0`, of determinant `1`, and the determinant of a perturbation by entries in the open unit ball keeps absolute value `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- If `h(0) = 0`, the linear coefficients of `R_(i+2)` have absolute value at most `|π|`. -/
theorem valuation_coeff_risingSlice_le (p : ℕ) [Fact p.Prime] [CharP P p] {π : P}
    (hπ : w π ≤ 1) {h : MvPowerSeries (Fin j) P} (hh : HasIntegralCoeffs w h)
    (hh0 : constantCoeff h = 0) (i : ℕ) (m : Fin j) :
    w (coeff (Finsupp.single m 1) (risingSlice π h (i + 1 + 1))) ≤ w π := by
  have hG : HasIntegralCoeffs w (C ((i + 1 + 1).factorial : P)⁻¹ *
      ∏ k ∈ Finset.range i, (h + C π * ((k + 1 + 1 : ℕ) : MvPowerSeries (Fin j) P))) :=
    (hasIntegralCoeffs_C (valuation_inv_natCast_le_one p _)).mul
      (HasIntegralCoeffs.prod _ fun k _ =>
        hh.add ((hasIntegralCoeffs_C hπ).mul (hasIntegralCoeffs_natCast _)))
  rw [risingSlice, Finset.prod_range_succ', Finset.prod_range_succ', Nat.cast_zero, mul_zero,
    add_zero, ← mul_assoc, ← mul_assoc, coeff_single_one_mul, hh0, mul_zero, zero_add, map_mul,
    map_mul, map_mul]
  have h1 : constantCoeff (h + C π * (((0 + 1 : ℕ)) : MvPowerSeries (Fin j) P)) = π := by
    simp [hh0]
  rw [h1]
  calc w (constantCoeff (C ((i + 1 + 1).factorial : P)⁻¹ *
        ∏ k ∈ Finset.range i, (h + C π * ((k + 1 + 1 : ℕ) : MvPowerSeries (Fin j) P)))) *
        w π * w (coeff (Finsupp.single m 1) h) ≤ 1 * w π * 1 := by
        gcongr
        · exact hG 0
        · exact hh _
    _ = w π := by ring

section Coords

variable {p : ℕ} [Fact p.Prime] [CharP P p] {τ : Fin j → MvPowerSeries (Fin j) P} {a₀ : Fin j}
  {π : P}

variable (hsc : IsSphericallyComplete w) (hτ : IsUnitPolydiscAutomorphism w τ) (hπ0 : π ≠ 0)
  (hdisp : displacementNorm w τ ≤ w π)
include hsc hτ hπ0 hdisp

/-- The linear coefficients of `Π (X b)` are those of `X b - (D X b)(0) h` up to `|π|`. -/
theorem valuation_coeff_piOp_X_sub_le (hπ : w π ≤ 1) {h : MvPowerSeries (Fin j) P}
    (hh : HasIntegralCoeffs w h) (hh0 : constantCoeff h = 0) (b m : Fin j) :
    w (coeff (Finsupp.single m 1) (piOp w τ π h p (X b)) -
      (coeff (Finsupp.single m 1) (X b : MvPowerSeries (Fin j) P) -
        coeff (Finsupp.single m 1) h * constantCoeff (diffOp w τ π (X b)))) ≤ w π := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 + 1 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  have hg := fun i => (hasIntegralCoeffs_X w b).diffOp_iterate hsc hτ hπ0 hdisp i
  rw [piOp, hq, Finset.sum_range_succ', Finset.sum_range_succ', map_add, map_add, map_sum]
  have h1 : coeff (Finsupp.single m 1) (C ((-1 : P) ^ (0 + 1)) * risingSlice π h (0 + 1) *
      (diffOp w τ π)^[0 + 1] (X b)) =
      -(coeff (Finsupp.single m 1) h * constantCoeff (diffOp w τ π (X b))) := by
    simp [risingSlice, coeff_single_one_mul, hh0]
  rw [h1]
  simp only [pow_zero, map_one, risingSlice_zero, mul_one, one_mul, Function.iterate_zero, id]
  rw [show ∀ s x y : P, s + -(x * y) + coeff (Finsupp.single m 1) (X b) -
      (coeff (Finsupp.single m 1) (X b) - x * y) = s from fun s x y => by ring]
  refine w.map_sum_le fun i _ => ?_
  rw [coeff_single_one_mul, map_mul constantCoeff, constantCoeff_risingSlice_succ hh0, mul_zero,
    zero_mul, add_zero, coeff_C_mul, map_mul, map_mul]
  calc w ((-1 : P) ^ (i + 1 + 1)) *
        w (coeff (Finsupp.single m 1) (risingSlice π h (i + 1 + 1))) *
        w (constantCoeff ((diffOp w τ π)^[i + 1 + 1] (X b))) ≤ 1 * w π * 1 := by
        gcongr
        · simp
        · exact valuation_coeff_risingSlice_le p hπ hh hh0 i m
        · exact hg _ 0
    _ = w π := by ring

/-- **Artin-Schreier coordinates** (step Q3 of Lemma Q). If `τ^p = id`, `π` is the constant term
of `τ a₀` and the displacement of `τ` is at most `|π|`, there are coordinates `V` of the closed
unit polydisc, vanishing at the origin, with `τ* (V a₀) = V a₀ + π` and `τ* (V b) = V b` for
`b ≠ a₀`. -/
theorem exists_coords_of_orderP (hp : (compFamily w τ)^[p] (fun m => X m) = fun m => X m)
    (hπ : constantCoeff (τ a₀) = π) :
    ∃ V : Fin j → MvPowerSeries (Fin j) P, IsUnitPolydiscAutomorphism w V ∧
      (∀ m, constantCoeff (V m) = 0) ∧ comp w τ (V a₀) = V a₀ + C π ∧
      ∀ b, b ≠ a₀ → comp w τ (V b) = V b := by
  classical
  obtain ⟨h, hh, hh0, hDh, hlin⟩ := exists_slice_of_orderP hsc hτ hπ0 hdisp hp hπ
  have hπ1 : w π < 1 := hπ ▸ hτ.2.1 a₀
  set V : Fin j → MvPowerSeries (Fin j) P :=
    fun a => if a = a₀ then h else piOp w τ π h p (X a) with hV
  have hVi : ∀ a, HasIntegralCoeffs w (V a) := fun a => by
    simp only [hV]
    split_ifs
    · exact hh
    · exact HasIntegralCoeffs.piOp hsc hτ hπ0 hπ1.le hh hdisp (hasIntegralCoeffs_X w a)
  have hV0 : ∀ m, constantCoeff (V m) = 0 := fun m => by
    simp only [hV]
    split_ifs
    · exact hh0
    · rw [constantCoeff_piOp hh0, constantCoeff_X]
  have hc : ∀ a, w (constantCoeff (diffOp w τ π (X a))) ≤ 1 := fun a =>
    (hasIntegralCoeffs_X w a).diffOp hsc hτ hπ0 hdisp 0
  let u : Fin j → P := fun a => if a = a₀ then 0 else -constantCoeff (diffOp w τ π (X a))
  let N : Matrix (Fin j) (Fin j) P :=
    1 + Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) (Pi.single a₀ (1 : P))
  let M : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (V a)
  have hN : ∀ a b, N a b = (if a = b then 1 else 0) + if b = a₀ then u a else 0 := fun a b => by
    simp only [N, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Fin.sum_univ_one, Pi.single_apply, mul_ite, mul_one, mul_zero]
  have hNdet : N.det = 1 := by
    refine (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) u
      (Pi.single a₀ (1 : P))).trans ?_
    rw [single_dotProduct]
    simp [u]
  have hNle : ∀ a b, w (N a b) ≤ 1 := fun a b => by
    rw [hN]
    refine (w.map_add _ _).trans (max_le (by split_ifs <;> simp) ?_)
    by_cases hb : b = a₀
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      simp only [u]
      split_ifs
      · simp
      · rw [Valuation.map_neg]
        exact hc a
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), map_zero]
      exact zero_le_one
  have hΔ : ∀ a b, w ((M - N) a b) < 1 := fun a b => by
    rw [Matrix.sub_apply, hN]
    simp only [M, Matrix.of_apply, hV]
    by_cases ha : a = a₀
    · subst a
      have hu : u a₀ = 0 := by simp [u]
      have hs : ((if a₀ = b then (1 : P) else 0) + if b = a₀ then u a₀ else 0) =
          if b = a₀ then 1 else 0 := by
        rw [hu]
        by_cases hb : b = a₀ <;> simp [hb, Ne.symm]
      rw [ite_eq_left_of_eq_true _ _ (eq_self a₀), hs]
      exact hlin b
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
      have hX : coeff (Finsupp.single b 1) (X a : MvPowerSeries (Fin j) P) =
          if a = b then 1 else 0 := by
        rw [coeff_X]
        simp [Finsupp.single_eq_single_iff, eq_comm]
      have e := valuation_coeff_piOp_X_sub_le hsc hτ hπ0 hdisp hπ1.le hh hh0 a b
      rw [hX] at e
      have e2 : w (constantCoeff (diffOp w τ π (X a)) *
          ((if b = a₀ then 1 else 0) - coeff (Finsupp.single b 1) h)) < 1 := by
        rw [map_mul, Valuation.map_sub_swap]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc a)) (hlin b)
      have := w.map_add_lt (lt_of_le_of_lt e hπ1) e2
      convert this using 2
      simp only [u, ha, ↓reduceIte]
      split_ifs <;> ring
  set κ : ℝ≥0 := Finset.univ.sup fun x : Fin j × Fin j => w ((M - N) x.1 x.2) with hκ
  have hκ1 : κ < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun x _ => hΔ x.1 x.2
  have hdet := Model.valuation_det_add_sub_det_le N (M - N) (fun _ => 1) hκ1.le
    (fun a b => hNle a b) fun a b => by
      rw [mul_one]
      exact Finset.le_sup (f := fun x : Fin j × Fin j => w ((M - N) x.1 x.2))
        (Finset.mem_univ (a, b))
  rw [add_sub_cancel, hNdet, Finset.prod_const_one, mul_one] at hdet
  refine ⟨V, ⟨fun a => hVi a, fun a => by simp [hV0], ?_⟩, hV0, ?_, fun b hb => ?_⟩
  · have := Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt hdet (by rwa [map_one]))
    rwa [map_one] at this
  · simp only [hV, ↓reduceIte]
    rw [comp_eq_add_diffOp hπ0, hDh, mul_one]
  · simp only [hV, hb, ↓reduceIte]
    rw [comp_eq_add_diffOp hπ0,
      diffOp_piOp hsc hτ hπ0 hπ1.le hh hDh hdisp hp (hasIntegralCoeffs_X w b), mul_zero, add_zero]

end Coords

end Polydisc

end Singularity
