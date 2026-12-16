/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussTuple
import Singularity.Charts.Henselization
import Singularity.Charts.Proof.HenselFunIsometry
import Singularity.Charts.Tower.TowerData

/-!
# Small lemmas on action lifts, centred points, Gauss tuples and tower records

Route R1 for Statement C (issue #1435). These are small chart-generic statements on action lifts,
centred points, Gauss tuples and tower records.

## Main results

* `Tower.IsActionLift.apply_comp_isometry`: an action lift commutes with an isometry `ι` of `Ω` at
  every admissible point.
* `Tower.isCentredPt_of_absVal_eq`: a point that keeps every absolute value is centred.
* `IsGaussTuple.coeff_mul_le_absVal_aeval_limitClosure`: for a Gauss tuple over `F`, each term of
  a polynomial over the closure of `F` is bounded by its value.
* `Tower.TowerData.absVal_ν₂_mul_le_one`: `|ν₂ z| ≤ 1` for `|z| ≤ ρ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- An action lift commutes with an isometry `ι` of `Ω` at every admissible point:
`T (ι ∘ π) f = ι (T π f)`. -/
theorem Tower.IsActionLift.apply_comp_isometry {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {ℓ : Letter.HenselianPointAction K e} {C C' : Chart k κ} {ν : chartSub K C'}
    {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    (h : Tower.IsActionLift K ℓ C C' ν T) (ι : HahnSeries ℝ κ →+* HahnSeries ℝ κ)
    (hι : ∀ z, absVal (ι z) = absVal z)
    {π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (HenselFun.ballCIdeal (chartSub K C') e) π) (f : chartSub K C) :
    T (ι.comp π) f = ι (T π f) :=
  (h.hens f).apply_comp_isometry ι hι hπ

/-- A point of a subalgebra `B` of `Ω` that keeps every absolute value is centred, for every
tuple `x` of `B`. -/
theorem Tower.isCentredPt_of_absVal_eq {B : Subalgebra k (HahnSeries ℝ κ)} {ι : Type*}
    (x : ι → B) {π : B →ₐ[k] HahnSeries ℝ κ}
    (hπ : ∀ f : B, absVal (π f) = absVal (f : HahnSeries ℝ κ)) :
    Tower.IsCentredPt x π :=
  ⟨fun f h => (hπ f).trans_le h, fun f h => (hπ f).trans_lt h, fun i => hπ (x i)⟩

/-- If `a` is a Gauss tuple of radii `c` over `F`, each term of a polynomial `P` over the closure
of `F` is bounded by the value of `P` at `a`: `|P_d| c^d ≤ |P(a)|`. -/
theorem IsGaussTuple.coeff_mul_le_absVal_aeval_limitClosure
    {F : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {a : ι → HahnSeries ℝ κ}
    {c : ι → ℝ≥0} (h : IsGaussTuple F a c) (P : MvPolynomial ι (limitClosure F))
    (d : ι →₀ ℕ) :
    absVal (P.coeff d : HahnSeries ℝ κ) * (d.prod fun i e => c i ^ e) ≤
      absVal (MvPolynomial.aeval a P) :=
  (coeff_mul_le_gaussNorm P c d).trans_eq
    ((h.of_limit fun _ hf => mem_limitClosure.1 hf) P).symm

/-- The monomial `ν₂` of a tower record keeps the disc of radius `ρ` in the closed unit disc:
`|ν₂ z| ≤ 1` when `|z| ≤ ρ`. -/
theorem Tower.TowerData.absVal_ν₂_mul_le_one {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)}
    {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a}
    {nA : ℕ} {ℓA : Fin nA → Letter.HenselianPointAction K 1}
    (X : Tower.TowerData p K a FF ℓA) {z : HahnSeries ℝ κ} (hz : absVal z ≤ X.ρ) :
    absVal (((X.ν₂ : K) : HahnSeries ℝ κ) * z) ≤ 1 := by
  rw [map_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_right hz zero_le).trans X.ν_le.1

end Singularity.Charts
