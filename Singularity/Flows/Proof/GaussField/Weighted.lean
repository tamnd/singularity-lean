/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Singularity.Flows.Proof.GaussField.AlmostBasis

/-!
# The weighted Gauss field of bounded series

Let `Ω` be an algebraically closed ultrametric normed field of characteristic `p`, let `n` be a
natural number and `0 < r ≤ 1`. This file builds a normed field `H` with a ring map `ψ` from the
bounded series in `n` variables over `Ω` such that `‖ψ f‖ = |f|_r = sup_t ‖a_t‖ r^|t|`, and in which
the images of `a_s + X_s` with `‖a_s‖ ≤ 1` form an almost orthonormal `p`-basis with constant
`r^(-n p)`. This is one of the four results of the power-series layer of Statement F (issue #1434).

## Main definitions

* `Singularity.GaussField.weightedValuation`: the weighted sup norm as a valuation on the bounded
  series.

## Main results

* `Singularity.GaussField.exists_weightedGaussField`: the field `H` exists.

## Proof

The field `H` is the fraction field of the bounded series with the extension of the weighted sup
norm, which is a valuation by the Gauss lemma. Every element of `H` is a quotient of images and
`Ω` is perfect, so `isAlmostOrthonormalPBasis_boundedC_add_boundedX` applies.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open MvPowerSeries NNReal

namespace Singularity.GaussField

open Polydisc Wound

section Construction

/-- A valuation with values in `ℝ≥0` read as a real absolute value. -/
noncomputable def absoluteValueOfValuation {F : Type*} [Field F] (w : Valuation F ℝ≥0) :
    AbsoluteValue F ℝ where
  toFun x := w x
  map_mul' x y := by simp
  nonneg' x := (w x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h := w.map_add x y
    calc (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y) := by exact_mod_cast h
      _ ≤ w x + w y := max_le_add_of_nonneg (w x).2 (w y).2

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {n : ℕ} {r : ℝ}

/-- For `0 < r ≤ 1`, the weighted sup norm `|f|_r` as a valuation on the bounded series: it is
multiplicative by the Gauss lemma and satisfies the ultrametric inequality. -/
noncomputable def weightedValuation (hr : 0 < r) (hr1 : r ≤ 1) :
    Valuation (boundedSeries Ω (Fin n)) ℝ≥0 where
  toFun f := .mk (weightedSupNorm r (f : MvPowerSeries (Fin n) Ω)) (weightedSupNorm_nonneg r _)
  map_zero' := NNReal.eq ((weightedSupNorm_eq_zero_iff hr
    ((isBoundedSeries_val (0 : boundedSeries Ω (Fin n))).isGaussBounded_const hr.le hr1)).2 rfl)
  map_one' := NNReal.eq (weightedSupNorm_one hr)
  map_mul' f g := NNReal.eq (weightedSupNorm_mul hr
    ((isBoundedSeries_val f).isGaussBounded_const hr.le hr1)
    ((isBoundedSeries_val g).isGaussBounded_const hr.le hr1))
  map_add_le_max' f g := by
    refine NNReal.coe_le_coe.1 (le_trans ?_ (NNReal.coe_max _ _).ge)
    exact weightedSupNorm_add_le hr ((isBoundedSeries_val f).isGaussBounded_const hr.le hr1)
      ((isBoundedSeries_val g).isGaussBounded_const hr.le hr1)

/-- The value of `weightedValuation` at `f` is the weighted sup norm of `f`. -/
theorem coe_weightedValuation (hr : 0 < r) (hr1 : r ≤ 1) (f : boundedSeries Ω (Fin n)) :
    (weightedValuation hr hr1 f : ℝ) = weightedSupNorm r (f : MvPowerSeries (Fin n) Ω) := rfl

/-- **The weighted Gauss field.** Let `Ω` be an algebraically closed ultrametric normed field of
characteristic `p` and `0 < r ≤ 1`. There is an ultrametric normed field `H` with a ring map `ψ`
from the bounded series in `n` variables such that `‖ψ f‖ = sup_t ‖a_t‖ r^|t|`, and for constants
`a_s` with `‖a_s‖ ≤ 1` the images of `a_s + X_s` form an almost orthonormal `p`-basis of `H` with
constant `r^(-n p)`. -/
theorem exists_weightedGaussField {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (n : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H)
      (ψ : boundedSeries Ω (Fin n) →+* H),
      (∀ f, ‖ψ f‖ = weightedSupNorm r (f : MvPowerSeries (Fin n) Ω)) ∧
      ∀ a : Fin n → Ω, (∀ s, ‖a s‖ ≤ 1) →
        IsAlmostOrthonormalPBasis (NormedField.valuation (K := H)) p
          (fun s => ψ (boundedC (a s) + boundedX s))
          (NNReal.mk (r⁻¹ ^ (n * p)) (pow_pos (inv_pos.2 hr) _).le) := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n) Ω) := NoZeroDivisors.to_isDomain _
  let v : Valuation (boundedSeries Ω (Fin n)) ℝ≥0 := weightedValuation hr hr1
  have hS : nonZeroDivisors (boundedSeries Ω (Fin n)) ≤ v.supp.primeCompl := fun f hf =>
    Ideal.mem_primeCompl_iff.2 fun hsupp => by
      have h0 : weightedSupNorm r (f : MvPowerSeries (Fin n) Ω) = 0 := by
        have h := congrArg NNReal.toReal ((Valuation.mem_supp_iff _ _).1 hsupp)
        rwa [NNReal.coe_zero] at h
      exact nonZeroDivisors.ne_zero hf (Subtype.ext ((weightedSupNorm_eq_zero_iff hr
        ((isBoundedSeries_val f).isGaussBounded_const hr.le hr1)).1 h0))
  let w := v.extendToLocalization hS (FractionRing (boundedSeries Ω (Fin n)))
  letI nf : NormedField (FractionRing (boundedSeries Ω (Fin n))) :=
    (absoluteValueOfValuation w).toNormedField
  have hnorm : ∀ x : FractionRing (boundedSeries Ω (Fin n)), ‖x‖ = (w x : ℝ) := fun _ => rfl
  haveI uf : IsUltrametricDist (FractionRing (boundedSeries Ω (Fin n))) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
      rw [hnorm, hnorm, hnorm, ← NNReal.coe_max, NNReal.coe_le_coe]; exact w.map_add x y
  let ψ : boundedSeries Ω (Fin n) →+* FractionRing (boundedSeries Ω (Fin n)) := algebraMap _ _
  have hψ : ∀ f, ‖ψ f‖ = weightedSupNorm r (f : MvPowerSeries (Fin n) Ω) := fun f => by
    rw [hnorm, ← coe_weightedValuation hr hr1]
    exact congrArg NNReal.toReal (Valuation.extendToLocalization_apply_map_apply v hS _ f)
  let cD : Ω →+* boundedSeries Ω (Fin n) :=
    (C : Ω →+* MvPowerSeries (Fin n) Ω).codRestrict _ fun a => isBoundedSeries_C a
  haveI : CharP (FractionRing (boundedSeries Ω (Fin n))) p :=
    charP_of_injective_ringHom (ψ.comp cD).injective p
  have hden : ∀ x : FractionRing (boundedSeries Ω (Fin n)),
      ∃ d g : boundedSeries Ω (Fin n), ψ d ≠ 0 ∧ ψ d * x = ψ g := fun x => by
    obtain ⟨g, d, hd, rfl⟩ := IsFractionRing.div_surjective (boundedSeries Ω (Fin n)) x
    have hne := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (K := FractionRing (boundedSeries Ω (Fin n))) hd
    exact ⟨d, g, hne, by rw [mul_comm]; exact div_mul_cancel₀ _ hne⟩
  have hroot : ∀ c : Ω, ∃ y, y ^ p = c := fun c => IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  exact ⟨FractionRing (boundedSeries Ω (Fin n)), nf, uf, ψ, hψ, fun a ha =>
    isAlmostOrthonormalPBasis_boundedC_add_boundedX ψ hr hr1 hroot hψ hden a ha⟩

end Construction

end Singularity.GaussField
