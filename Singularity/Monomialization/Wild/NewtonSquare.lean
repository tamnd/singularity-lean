/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.NewtonHenselization
import Singularity.Monomialization.OneVariable.Henselian

/-!
# Newton's method for a square system over a henselian field

The form of Proposition 14.1.4 (H6) of Volume 10 of the handbook that the inside case (Section 16.6) uses, with two equations in two unknowns. Let `F` be a henselian subfield of the big field `Ω = κ((t^ℝ))`, in practice a henselization `henselizationIn l`, let `G = (G_1, …, G_m)` be polynomials over `𝒪 = {|a| ≤ 1}` with coefficients in `F`, let `J` be their Jacobian determinant, and let `a ∈ F^m` with `|a| ≤ 1` and `|G(a)| < |J(a)|^2`. Then there is exactly one common zero `θ` of the `G_i` with `|θ - a| < |J(a)|`, it satisfies `|θ - a| ≤ |G(a)| / |J(a)|`, it lies in `F^m`, and `|J(θ)| = |J(a)|`.

## Main results

* `absVal_det_jacAt_eq_of_lt`: the Jacobian keeps its absolute value on the box `|θ - a| < |J(a)|`.
* `newton_mem_of_isHenselianIn`: the Newton zero lies in `F^m` when `F` is henselian.
* `existsUnique_newton_of_isHenselianIn`: the whole statement, with uniqueness.

## The proof

Existence, the bound and uniqueness are `exists_newton` and `newton_unique` in `Singularity/Monomialization/Induction/Newton.lean`, and `newton_mem_henselizationIn` puts the zero in the henselization `F^h`. When `F` is henselian, `F^h ⊆ F` by the minimality of the henselization, Proposition 13.3.2 (H2) (`henselizationIn_le_of_isHenselianIn`). The Jacobian is a polynomial over `𝒪` in the point, so `|J(θ) - J(a)| ≤ |θ - a| < |J(a)|` and the two values agree.

## Choices

The statement is for any number `m` of equations, since nothing in the proof uses `m = 2`; the inside case takes `m = 2`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open NNReal MvPolynomial Matrix

namespace Singularity.Monomialization

open Charts

section Jacobian

variable {κ : Type*} [Field κ] {m : ℕ}
  {G : Fin m → MvPolynomial (Fin m) (absVal (κ := κ)).integer}

/-- The Jacobian keeps its absolute value on the Newton box: if `|a| ≤ 1` and `|θ - a| < |J(a)|`, then `|J(θ)| = |J(a)|`. -/
theorem absVal_det_jacAt_eq_of_lt {a θ : Fin m → HahnSeries ℝ κ} (ha : vecAbs a ≤ 1)
    (hθa : vecAbs (θ - a) < absVal (jacAt G a).det) :
    absVal (jacAt G θ).det = absVal (jacAt G a).det := by
  have hδ1 : absVal (jacAt G a).det ≤ 1 := absVal_det_le_one (absVal_jacAt_le_one (G := G) ha)
  have h := absVal_det_jacAt_sub_le (G := G) ha (hθa.le.trans hδ1)
  rw [add_sub_cancel] at h
  exact absVal.map_eq_of_sub_lt (h.trans_lt hθa)

end Jacobian

section Henselian

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  [IsAlgClosed (HahnSeries ℝ κ)]
  {m : ℕ} {G : Fin m → MvPolynomial (Fin m) (absVal (κ := κ)).integer}
  {F : IntermediateField k (HahnSeries ℝ κ)}

/-- **Proposition 14.1.4 (H6)** over a henselian field. Let `Ω` be algebraically closed and `F` henselian in `Ω`. If the coefficients of the `G_i` and the `a_j` lie in `F`, `|a| ≤ 1`, `|G(a)| < |J(a)|^2`, and `θ` is a common zero of the `G_i` with `|θ - a| < |J(a)|`, then every `θ_j` lies in `F`. -/
theorem newton_mem_of_isHenselianIn (hF : IsHenselianIn absVal F) {a θ : Fin m → HahnSeries ℝ κ}
    (ha : vecAbs a ≤ 1) (hε : vecAbs (evalVec G a) < absVal (jacAt G a).det ^ 2)
    (hGF : ∀ i s, ((G i).coeff s : HahnSeries ℝ κ) ∈ F) (haF : ∀ j, a j ∈ F)
    (hθ : evalVec G θ = 0) (hθa : vecAbs (θ - a) < absVal (jacAt G a).det) (j : Fin m) :
    θ j ∈ F :=
  henselizationIn_le_of_isHenselianIn hF le_rfl
    (newton_mem_henselizationIn ha hε hGF haF hθ hθa j)

/-- **Proposition 14.1.4 (H6)**, the square system over a henselian field. Let `Ω` be algebraically closed and `F` henselian in `Ω`, let the coefficients of the `G_i` and the `a_j` lie in `F`, and let `|a| ≤ 1` and `|G(a)| < |J(a)|^2`. Then there is a common zero `θ` of the `G_i` with `|J(a)| |θ - a| ≤ |G(a)|`, all `θ_j ∈ F` and `|J(θ)| = |J(a)|`, and it is the only common zero with `|θ - a| < |J(a)|`. -/
theorem existsUnique_newton_of_isHenselianIn (hF : IsHenselianIn absVal F)
    {a : Fin m → HahnSeries ℝ κ} (ha : vecAbs a ≤ 1)
    (hε : vecAbs (evalVec G a) < absVal (jacAt G a).det ^ 2)
    (hGF : ∀ i s, ((G i).coeff s : HahnSeries ℝ κ) ∈ F) (haF : ∀ j, a j ∈ F) :
    ∃ θ, (evalVec G θ = 0 ∧ absVal (jacAt G a).det * vecAbs (θ - a) ≤ vecAbs (evalVec G a) ∧
      (∀ j, θ j ∈ F) ∧ absVal (jacAt G θ).det = absVal (jacAt G a).det) ∧
      ∀ θ', evalVec G θ' = 0 → vecAbs (θ' - a) < absVal (jacAt G a).det → θ' = θ := by
  obtain ⟨θ, hθ, hb⟩ := exists_newton ha hε
  have hθa := lt_of_mul_lt_mul_left (hb.trans_lt (hε.trans_eq (sq _))) zero_le
  exact ⟨θ, ⟨hθ, hb, newton_mem_of_isHenselianIn hF ha hε hGF haF hθ hθa,
    absVal_det_jacAt_eq_of_lt ha hθa⟩, fun θ' hθ' hθ'a => newton_unique ha hθ' hθ hθ'a hθa⟩

end Henselian

end Singularity.Monomialization
