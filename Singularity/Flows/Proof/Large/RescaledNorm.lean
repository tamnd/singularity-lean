/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Topology.Algebra.Valued.NormedValued
import Singularity.Flows.Proof.Large.RescaledUltra

/-!
# The ultralimit of a family of normed fields

This file is part of item F34 of the plan for the proof of Statement F (issue #1434). Let `H n`
be ultrametric normed fields indexed by a type `ι` and let `U` be an ultrafilter on `ι`. The
families of `∏ n, H n` whose norms are bounded by one constant form a subring, and it maps onto an
ultrametric normed field, the norm of the image of `x` being the limit along `U` of `‖x n‖`.

The field is the rescaled ultralimit `Lim w t U` of `Large/RescaledUltra.lean` for the norms as
valuations and the exponent `t n = 1`, with its valuation read as a norm.

## Main definitions

* `Singularity.LargeField.Rescaled.normVal`: the norm of `H n` as a valuation.
* `Singularity.LargeField.Rescaled.oneExp`: the constant exponent `1`.
* `Singularity.LargeField.Rescaled.bddFamilies`: the families bounded by one constant.

## Main results

* `Singularity.LargeField.Rescaled.bddFamilies_le_growth`: they lie in the growth subring.
* `Singularity.LargeField.Rescaled.surjective_mk_comp_inclusion`: every class of the ultralimit
  has a representative bounded by one constant.
* `Singularity.LargeField.Rescaled.exists_normedField_ultralimit`: the ultralimit as an
  ultrametric normed field.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Filter Topology
open scoped NNReal

namespace Singularity.LargeField.Rescaled

universe u

variable {ι : Type u} {H : ι → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]

/-- The norm of `H n` as a valuation with values in `ℝ≥0`. -/
noncomputable def normVal (n : ι) : Valuation (H n) ℝ≥0 :=
  NormedField.valuation

/-- The constant exponent `1` on `ι`. -/
def oneExp (ι : Type u) : ι → ℝ :=
  fun _ => 1

/-- The constant exponent `1` is positive. -/
instance fact_oneExp_pos : Fact (∀ n, 0 < oneExp ι n) :=
  ⟨fun _ => one_pos⟩

/-- With the exponent `1`, the rescaled value of `x n` is its norm. -/
theorem coe_scaled_normVal (x : ∀ n, H n) (n : ι) :
    (scaled normVal (oneExp ι) x n : ℝ) = ‖x n‖ := by
  simp only [scaled, oneExp, normVal, NormedField.valuation_apply, inv_one, NNReal.rpow_one,
    coe_nnnorm]

/-- The families of `∏ n, H n` whose norms are bounded by one constant. -/
def bddFamilies : Subring (∀ n, H n) where
  carrier := {x | ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C}
  mul_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨max C 0 * max D 0, fun n => ?_⟩
    have hxy : ‖(x * y) n‖ = ‖x n‖ * ‖y n‖ := norm_mul (x n) (y n)
    rw [hxy]
    exact mul_le_mul ((hC n).trans (le_max_left _ _)) ((hD n).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  one_mem' := ⟨1, fun n => by simp⟩
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨max C D, fun n =>
      (IsUltrametricDist.norm_add_le_max (x n) (y n)).trans (max_le_max (hC n) (hD n))⟩
  zero_mem' := ⟨0, fun n => by simp⟩
  neg_mem' := by
    rintro x ⟨C, hC⟩
    exact ⟨C, fun n => (norm_neg (x n)).trans_le (hC n)⟩

variable (U : Ultrafilter ι)

/-- A family bounded by one constant lies in the growth subring for the exponent `1`. -/
theorem bddFamilies_le_growth : bddFamilies (H := H) ≤ growth normVal (oneExp ι) U := by
  rintro x ⟨C, hC⟩
  refine ⟨C.toNNReal, Eventually.of_forall fun n => ?_⟩
  have hn : (scaled normVal (oneExp ι) x n : ℝ) ≤ (C.toNNReal : ℝ) := by
    rw [coe_scaled_normVal]
    exact (hC n).trans (Real.le_coe_toNNReal C)
  exact NNReal.coe_le_coe.1 hn

/-- **Bounded representatives.** Every class of the ultralimit for the exponent `1` is the class
of a family bounded by one constant. -/
theorem surjective_mk_comp_inclusion :
    Function.Surjective ((Ideal.Quotient.mk (infinitesimal normVal (oneExp ι) U)).comp
      (Subring.inclusion (bddFamilies_le_growth (H := H) U))) := by
  classical
  intro q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨C, hC⟩ := y.2
  let x : ∀ n, H n := fun n =>
    if scaled normVal (oneExp ι) (y : ∀ n, H n) n ≤ C then (y : ∀ n, H n) n else 0
  have hx : x ∈ bddFamilies := ⟨(C : ℝ), fun n => by
    by_cases h : scaled normVal (oneExp ι) (y : ∀ n, H n) n ≤ C
    · have hcoe := NNReal.coe_le_coe.2 h
      rw [coe_scaled_normVal] at hcoe
      simpa only [x, h, ↓reduceIte] using hcoe
    · simp only [x, h, ↓reduceIte, norm_zero]
      exact C.2⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  show Ideal.Quotient.mk _ (Subring.inclusion (bddFamilies_le_growth U) ⟨x, hx⟩) =
    Ideal.Quotient.mk _ y
  rw [Ideal.Quotient.eq]
  refine (mem_infinitesimal _ _ U).2 (tendsto_const_nhds.congr' (hC.mono fun n hn => ?_))
  refine (scaled_eq_zero (show (0 : ℝ) < oneExp ι n from one_pos) ?_).symm
  show x n - (y : ∀ n, H n) n = 0
  simp only [x, hn, ↓reduceIte, sub_self]

/-- **The ultralimit of normed fields.** Let `H n` be ultrametric normed fields indexed by `ι` and
let `U` be an ultrafilter on `ι`. There are an ultrametric normed field `K` and a surjective ring
map `π` from the families bounded by one constant onto `K` such that `‖x n‖` tends to `‖π x‖`
along `U`. -/
theorem exists_normedField_ultralimit :
    ∃ (K : Type u) (_ : NormedField K) (_ : IsUltrametricDist K) (R : Subring (∀ n, H n))
      (π : R →+* K), Function.Surjective π ∧ (∀ x, x ∈ R ↔ ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C) ∧
      ∀ x : R, Tendsto (fun n => ‖(x : ∀ n, H n) n‖) U (𝓝 ‖π x‖) := by
  let v := limVal (normVal (H := H)) (oneExp ι) U
  let a : AbsoluteValue (Lim (normVal (H := H)) (oneExp ι) U) ℝ :=
    { toFun := fun q => v q
      map_mul' := fun q r => by simp only [map_mul, NNReal.coe_mul]
      nonneg' := fun q => (v q).2
      eq_zero' := fun q => by simp only [NNReal.coe_eq_zero, Valuation.zero_iff]
      add_le' := fun q r => by
        have hmax : (v (q + r) : ℝ) ≤ max (v q : ℝ) (v r) := by exact_mod_cast v.map_add q r
        exact hmax.trans (max_le_add_of_nonneg (v q).2 (v r).2) }
  let nf : NormedField (Lim (normVal (H := H)) (oneExp ι) U) := a.toNormedField
  have hnorm : ∀ q : Lim (normVal (H := H)) (oneExp ι) U, ‖q‖ = (v q : ℝ) := fun _ => rfl
  have uf : IsUltrametricDist (Lim (normVal (H := H)) (oneExp ι) U) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun q r => by
      rw [hnorm, hnorm, hnorm, ← NNReal.coe_max, NNReal.coe_le_coe]
      exact v.map_add q r
  let incl := Subring.inclusion (bddFamilies_le_growth (H := H) U)
  refine ⟨Lim (normVal (H := H)) (oneExp ι) U, nf, uf, bddFamilies,
    (Ideal.Quotient.mk (infinitesimal (normVal (H := H)) (oneExp ι) U)).comp incl,
    surjective_mk_comp_inclusion U, fun x => Iff.rfl, fun x => ?_⟩
  have hlim := (NNReal.continuous_coe.tendsto _).comp
    (tendsto_limVal (normVal (H := H)) (oneExp ι) U (incl x))
  exact hlim.congr fun n => coe_scaled_normVal (x : ∀ n, H n) n

end Singularity.LargeField.Rescaled
