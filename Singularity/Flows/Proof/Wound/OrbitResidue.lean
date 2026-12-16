/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FiniteOrbits
import Singularity.Flows.Proof.Wound.GenericTransporter
import Singularity.Monomialization.Wild.EtaleNormal

/-!
# Residues and integral roots for finite orbits over a field with a finite `p`-basis

This file is the third part of item D3-a of the split of item F33 of the plan for the proof of
Statement F (issue #1434). It has the steps on residues used to bound an orbit once a generic
transporter is found (`Proof/Wound/GenericTransporter.lean`).

* `Singularity.Wound.absVal_aeval_le_one` and `Singularity.Wound.residue_aeval`: a polynomial over
  `k₁` evaluated at elements of absolute value at most `1` of `L((t^ℝ))` has absolute value at most
  `1`, and its residue is the value of the polynomial at the residues.
* `Singularity.Wound.absVal_le_one_of_eval_eq_zero_of_absVal_leadingCoeff`: a root of a polynomial
  with coefficients of absolute value at most `1` and a leading coefficient of absolute value `1`
  has absolute value at most `1`.
* `Singularity.Wound.absVal_hahnMap`: the map of Hahn series induced by a map of fields keeps the
  absolute value.
* `Singularity.Wound.aeval_mulVec_ne_zero`: a lower unitriangular matrix over `k₁` stabilizing the
  relations of degree at most `D` of `x` keeps every polynomial of degree at most `D` that does not
  vanish at `x` nonzero at the transformed point.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

namespace Wound

section Residue

variable {k₁ L : Type*} [Field k₁] [Field L] [Algebra k₁ L] {σ : Type*}

/-- A polynomial over `k₁` evaluated at elements of absolute value at most `1` of `L((t^ℝ))` has
absolute value at most `1`. -/
theorem absVal_aeval_le_one {w : σ → HahnSeries ℝ L} (hw : ∀ a, Charts.absVal (w a) ≤ 1)
    (R : MvPolynomial σ k₁) : Charts.absVal (aeval w R) ≤ 1 := by
  induction R using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_hahnSeries_eq_C]
    exact Charts.absVal_C_le_one _
  | add P Q hP hQ =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hP hQ)
  | mul_X P a hP =>
    rw [map_mul, aeval_X, map_mul]
    exact mul_le_one' hP (hw a)

/-- The residue of a polynomial over `k₁` evaluated at elements of absolute value at most `1` of
`L((t^ℝ))` is the value of the polynomial at their residues. -/
theorem residue_aeval {w : σ → HahnSeries ℝ L} (hw : ∀ a, Charts.absVal (w a) ≤ 1)
    (R : MvPolynomial σ k₁) :
    Charts.residue (aeval w R) = aeval (fun a => Charts.residue (w a)) R := by
  induction R using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, algebraMap_hahnSeries_eq_C, Monomialization.residue_C]
  | add P Q hP hQ => rw [map_add, map_add, Monomialization.residue_add, hP, hQ]
  | mul_X P a hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X,
      Monomialization.residue_mul (absVal_aeval_le_one hw P) (hw a), hP]

end Residue

section Root

variable {L : Type*} [Field L]

/-- A root of a polynomial over `L((t^ℝ))` with coefficients of absolute value at most `1` and a
leading coefficient of absolute value `1` has absolute value at most `1`: divide by the leading
coefficient to get a monic polynomial with the same bound on its coefficients. -/
theorem absVal_le_one_of_eval_eq_zero_of_absVal_leadingCoeff
    {G : Polynomial (HahnSeries ℝ L)} (hG : ∀ n, Charts.absVal (G.coeff n) ≤ 1)
    (hlc : Charts.absVal G.leadingCoeff = 1) {θ : HahnSeries ℝ L} (hθ : G.eval θ = 0) :
    Charts.absVal θ ≤ 1 := by
  have hl : G.leadingCoeff ≠ 0 := fun h => by
    rw [h, map_zero] at hlc
    exact zero_ne_one hlc
  refine Monomialization.absVal_le_one_of_eval_eq_zero (G := Polynomial.C G.leadingCoeff⁻¹ * G)
    (Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hl)) (fun n => ?_) ?_
  · rw [Polynomial.coeff_C_mul, map_mul, map_inv₀, hlc, inv_one, one_mul]
    exact hG n
  · rw [Polynomial.eval_mul, Polynomial.eval_C, hθ, mul_zero]

/-- The map of Hahn series induced by a map of fields keeps the absolute value, since it keeps
the support. -/
theorem absVal_hahnMap {R : Type*} [Field R] (f : R →+* L) (x : HahnSeries ℝ R) :
    Charts.absVal (hahnMap f x) = Charts.absVal x := by
  by_cases hx : x = 0
  · simp only [hx, map_zero]
  have hx' : x.coeff x.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hx
  have hy : hahnMap f x ≠ 0 := fun h => (map_ne_zero f).2 hx' (by
    rw [← coeff_hahnMap, h, HahnSeries.coeff_zero])
  have hy' : (hahnMap f x).coeff (hahnMap f x).order ≠ 0 :=
    mt HahnSeries.coeff_order_eq_zero.1 hy
  have hord : (hahnMap f x).order = x.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_)
      (HahnSeries.order_le_of_coeff_ne_zero fun h => hy' ?_)
    · rw [coeff_hahnMap]
      exact (map_ne_zero f).2 hx'
    · rw [coeff_hahnMap, h, map_zero]
  rw [Charts.absVal_of_ne_zero hx, Charts.absVal_of_ne_zero hy, hord]

end Root

section Injective

variable {k₁ L : Type*} [Field k₁] [Field L] [Algebra k₁ L] {m : ℕ}

/-- A lower unitriangular matrix `Ā` over `k₁` stabilizing the relations of degree at most `D` of
`x` keeps every polynomial `q` of degree at most `D` with `q(x) ≠ 0` nonzero at `Ā x`: otherwise
`q ∘ Ā` is a relation, and the inverse of `Ā`, which stabilizes the relations too, gives that
`q` is a combination of relations. -/
theorem aeval_mulVec_ne_zero {x : Fin m → L} {D : ℕ} {A : Matrix (Fin m) (Fin m) k₁}
    (hA : IsLowerUnitriangular A)
    (hs : Stabilizes (RingHom.id k₁) (relationsLE (κ := k₁) x D) A)
    {q : MvPolynomial (Fin m) k₁} (hqD : q.totalDegree ≤ D) (hq : aeval x q ≠ 0) :
    aeval (fun a => ∑ l, algebraMap k₁ L (A a l) * x l) q ≠ 0 := by
  intro h
  set J := relationsLE (κ := k₁) x D
  have hJ : BoundedTotalDegree J := ⟨D, fun F hF => hF.1⟩
  obtain ⟨J₀, hJ₀fin, hJ₀⟩ := Submodule.fg_def.1 hJ.span_fg
  have hinv : Stabilizes (RingHom.id k₁) J A⁻¹ :=
    (stabilizes_congr_span hJ₀).1
      (((stabilizes_congr_span hJ₀).2 hs).inv_of_finite hJ₀fin hA)
  have hrel : linearSubst A q ∈ J :=
    ⟨(totalDegree_linearSubst_le _ _).trans hqD, by rw [aeval_linearSubst]; exact h⟩
  have hmem := hinv _ (Submodule.subset_span ⟨_, hrel, map_id _⟩)
  rw [hA.linearSubst_inv_apply] at hmem
  have hker : spanMap (RingHom.id k₁) J ≤ LinearMap.ker (aeval x).toLinearMap := by
    rw [spanMap, Submodule.span_le]
    rintro _ ⟨F, hF, rfl⟩
    rw [map_id]
    exact hF.2
  exact hq (hker hmem)

end Injective

end Wound

end Singularity
