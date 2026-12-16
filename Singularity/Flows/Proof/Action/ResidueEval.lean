/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.LevelCurve
import Singularity.Flows.Proof.Frame.Reduced

/-!
# The residue evaluation of an orthonormal flag frame

This file is part of item F41 of the plan for the proof of Statement F (issue #1434), for the lift
of an additive curve to the closure of `K'[η(K)]` in `Singularity/Flows/Proof/Action/FrameAction.lean`.

Let `F` be an orthonormal flag frame of a tangent setting `T`, with vectors `x_a`, and let `κ'` be
the residue field of `K'`. The residue evaluation `κ'[X] → κ_P`, `X_a ↦ res(x_a)`
(`Singularity.Hull.OrthonormalFlagFrame.resEval`), is the residue of the value at `x` of a lift of
a polynomial to the valuation ring of `K'`. Its kernel is the reduction ideal of the frame, and it
maps onto the residues of the unit ball of the closure of `K'[η(K)]`, since an element of the
closure is within less than `1` of a finite partial sum of a restricted series at `x`.

## Main results

* `Singularity.Hull.OrthonormalFlagFrame.resEval_eq_zero_iff`: the kernel is the reduction ideal.
* `Singularity.Hull.OrthonormalFlagFrame.exists_resEval_eq`: the residue evaluation is onto the
  residues of the unit ball.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity

namespace LargeField

variable {L : Type*} [Field L] {v : Valuation L ℝ≥0}

variable (v) in
/-- A lift of a polynomial over the residue field to the valuation ring. -/
noncomputable def liftPoly {σ : Type*} (Gb : MvPolynomial σ (ResidueField v)) :
    MvPolynomial σ v.valuationSubring :=
  (MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Gb).choose

theorem map_liftPoly {σ : Type*} (Gb : MvPolynomial σ (ResidueField v)) :
    MvPolynomial.map (IsLocalRing.residue _) (liftPoly v Gb) = Gb :=
  (MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Gb).choose_spec

end LargeField

namespace Hull

namespace OrthonormalFlagFrame

open LargeField

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : TangentSetting p w η n n' j}

section Residue

variable {F : OrthonormalFlagFrame T}

theorem evalVec_sub (G H : MvPolynomial (Fin F.M) (w.comap T.K'.subtype).valuationSubring) :
    F.evalVec (G - H) = F.evalVec G - F.evalVec H := by
  simp only [evalVec, eval₂_sub]

/-- A polynomial whose reduction vanishes has a value of absolute value less than `1` at the
vectors of the frame. -/
theorem valuation_evalVec_lt_one_of_map_eq_zero
    {G : MvPolynomial (Fin F.M) (w.comap T.K'.subtype).valuationSubring}
    (hG : MvPolynomial.map (IsLocalRing.residue _) G = 0) : w (F.evalVec G) < 1 := by
  have hc : ∀ u, w ((G.coeff u : T.K') : P) < 1 := fun u => by
    have h0 : IsLocalRing.residue _ (G.coeff u) = 0 := by
      rw [← coeff_map, hG]
      rfl
    rw [← res_coe, res_eq_zero_iff ((Valuation.mem_valuationSubring_iff _ _).1 (G.coeff u).2)]
      at h0
    exact h0
  rw [evalVec, eval₂_eq]
  refine Valuation.map_sum_lt _ one_ne_zero fun u _ => ?_
  rw [map_mul, map_prod]
  refine mul_lt_one_of_lt_of_le (hc u) (Finset.prod_le_one fun a _ => ?_)
  rw [map_pow]
  exact pow_le_one' (F.valuation_le_one a) _

/-- Two polynomials with the same reduction have values with the same residue. -/
theorem res_evalVec_eq_of_map_eq
    {G H : MvPolynomial (Fin F.M) (w.comap T.K'.subtype).valuationSubring}
    (h : MvPolynomial.map (IsLocalRing.residue _) G = MvPolynomial.map (IsLocalRing.residue _) H) :
    res w (F.evalVec G) = res w (F.evalVec H) := by
  refine (res_eq_res_iff (F.valuation_evalVec_le_one G) (F.valuation_evalVec_le_one H)).2 ?_
  rw [← evalVec_sub]
  exact valuation_evalVec_lt_one_of_map_eq_zero (by rw [map_sub, h, sub_self])

variable (F) in
/-- **The residue evaluation** `κ'[X] → κ_P`, `X_a ↦ res(x_a)`: the residue of the value at the
vectors of the frame of a lift of the polynomial to the valuation ring of `K'`. -/
noncomputable def resEval :
    MvPolynomial (Fin F.M) (LargeField.ResidueField (w.comap T.K'.subtype)) →+*
      LargeField.ResidueField w where
  toFun Gb := res w (F.evalVec (liftPoly _ Gb))
  map_one' := by
    rw [res_evalVec_eq_of_map_eq (H := 1) (by rw [map_liftPoly, map_one])]
    simp [evalVec]
  map_mul' Gb Hb := by
    rw [res_evalVec_eq_of_map_eq (H := liftPoly _ Gb * liftPoly _ Hb)
      (by rw [map_liftPoly, map_mul, map_liftPoly, map_liftPoly]), evalVec_mul,
      res_mul (F.valuation_evalVec_le_one _) (F.valuation_evalVec_le_one _)]
  map_zero' := by
    rw [res_evalVec_eq_of_map_eq (H := 0) (by rw [map_liftPoly, map_zero])]
    simp [evalVec]
  map_add' Gb Hb := by
    rw [res_evalVec_eq_of_map_eq (H := liftPoly _ Gb + liftPoly _ Hb)
      (by rw [map_liftPoly, map_add, map_liftPoly, map_liftPoly]), evalVec_add,
      res_add (F.valuation_evalVec_le_one _) (F.valuation_evalVec_le_one _)]

theorem resEval_apply (Gb : MvPolynomial (Fin F.M) (LargeField.ResidueField (w.comap T.K'.subtype))) :
    F.resEval Gb = res w (F.evalVec (liftPoly _ Gb)) :=
  rfl

/-- The residue evaluation of a reduction is the residue of the value. -/
theorem resEval_map (G : MvPolynomial (Fin F.M) (w.comap T.K'.subtype).valuationSubring) :
    F.resEval (MvPolynomial.map (IsLocalRing.residue _) G) = res w (F.evalVec G) :=
  res_evalVec_eq_of_map_eq (map_liftPoly _)

theorem resEval_X (a : Fin F.M) : F.resEval (X a) = res w (flagVec F.A η F.h a) := by
  rw [← map_X (IsLocalRing.residue (w.comap T.K'.subtype).valuationSubring), resEval_map]
  simp [evalVec]

theorem resEval_C (c : (w.comap T.K'.subtype).valuationSubring) :
    F.resEval (C (IsLocalRing.residue _ c)) = res w ((c : T.K') : P) := by
  rw [← map_C, resEval_map, evalVec, eval₂_C]
  rfl

/-- **The kernel of the residue evaluation** is the reduction ideal of the frame. -/
theorem resEval_eq_zero_iff
    {Gb : MvPolynomial (Fin F.M) (LargeField.ResidueField (w.comap T.K'.subtype))} :
    F.resEval Gb = 0 ↔ Gb ∈ F.reductionIdeal := by
  rw [mem_reductionIdeal_iff]
  constructor
  · intro h
    rw [resEval_apply, res_eq_zero_iff (F.valuation_evalVec_le_one _)] at h
    exact ⟨_, h, map_liftPoly _⟩
  · rintro ⟨G, hG, rfl⟩
    rw [resEval_map, res_eq_zero_iff (F.valuation_evalVec_le_one _)]
    exact hG

/-- **The residue evaluation is onto the residues of the unit ball.** An element `y` of the closure
of `K'[η(K)]` with `|y| ≤ 1` is within less than `1` of a finite partial sum of a restricted series
at the vectors of the frame. -/
theorem exists_resEval_eq {y : P} (hy : y ∈ T.adjoinClosure) (hy1 : w y ≤ 1) :
    ∃ Gb, F.resEval Gb = res w y := by
  obtain ⟨c, -, hc, hval⟩ := F.exists_series y hy
  obtain ⟨S, hS⟩ := hval 1 one_pos
  set cO : (Fin F.M →₀ ℕ) → (w.comap T.K'.subtype).valuationSubring := fun u =>
    ⟨⟨MvPowerSeries.coeff u c, (hc u).1⟩,
      (Valuation.mem_valuationSubring_iff _ _).2 ((hc u).2.trans hy1)⟩ with hcO
  have hG : F.evalVec (∑ u ∈ S, monomial u (cO u)) =
      ∑ u ∈ S, MvPowerSeries.coeff u c * u.prod fun i e => flagVec F.A η F.h i ^ e := by
    rw [evalVec, eval₂_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [eval₂_monomial]
    rfl
  refine ⟨MvPolynomial.map (IsLocalRing.residue _) (∑ u ∈ S, monomial u (cO u)), ?_⟩
  rw [resEval_map]
  refine (res_eq_res_iff (F.valuation_evalVec_le_one _) hy1).2 ?_
  rw [hG, Valuation.map_sub_swap]
  exact hS S subset_rfl

/-- The values of polynomials at the vectors of the frame lie in the closure of `K'[η(K)]`. -/
theorem evalVec_mem_adjoinClosureSubring
    (G : MvPolynomial (Fin F.M) (w.comap T.K'.subtype).valuationSubring) :
    F.evalVec G ∈ T.adjoinClosureSubring := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [evalVec, eval₂_C]
    exact T.K'_le_adjoinClosureSubring (a : T.K').2
  | add G H hG hH =>
    rw [evalVec_add]
    exact add_mem hG hH
  | mul_X G a hG =>
    rw [evalVec_mul]
    refine mul_mem hG ?_
    rw [evalVec, eval₂_X]
    exact T.flagVec_mem_adjoinClosureSubring F a

/-- A combination of the vectors of the frame with integral coefficients, one of them a unit, has
absolute value `1`. -/
theorem valuation_sum_flagVec_eq_one (c : Fin F.M → (w.comap T.K'.subtype).valuationSubring)
    {l₀ : Fin F.M} (hc : IsLocalRing.residue _ (c l₀) ≠ 0) :
    w (∑ l, ((c l : T.K') : P) * flagVec F.A η F.h l) = 1 := by
  refine le_antisymm (Valuation.map_sum_le _ fun l _ => ?_) ?_
  · rw [map_mul]
    exact mul_le_one' ((Valuation.mem_valuationSubring_iff _ _).1 (c l).2) (F.valuation_le_one l)
  · have hc1 : w ((c l₀ : T.K') : P) = 1 := by
      have h0 : res (w.comap T.K'.subtype) (c l₀ : T.K') ≠ 0 := by
        rw [res_coe]
        exact hc
      exact (res_ne_zero_iff ((Valuation.mem_valuationSubring_iff _ _).1 (c l₀).2)).1 h0
    rw [← hc1]
    exact F.orthonormal (fun l => ((c l : T.K') : P)) (fun l => (c l : T.K').2) l₀

end Residue

end OrthonormalFlagFrame

end Hull

end Singularity
