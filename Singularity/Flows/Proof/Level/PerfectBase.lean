/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.LevelData
import Singularity.Flows.Proof.Level.Isometric.TowerBase

/-!
# The perfect field of a level is spherically complete

This file is the step K'' of item F33 of the plan for Statement F (issue #1434). The separable
subextension step of the frame over an étale extension needs a subfield `K''` of the base field
`K'` of a level that is spherically complete, takes every value with all its `p ^ m`-th roots, and
has an orthonormal `p`-basis that extends to one of `K'`. At level data `Y` the perfect field
`Y.T.P₀` of the hull setting is such a field, with the empty orthonormal `p`-basis.

## Main results

* `Singularity.Model.isSphericallyComplete_of_coe_eq_range`: a subfield that is the image of an
  isometric ring map from a spherically complete field is spherically complete.
* `Singularity.Model.LevelData.isSphericallyComplete_P₀`: the perfect field `P₀` of level data is
  spherically complete.
* `Singularity.Model.LevelData.isSphericallyComplete_P₀_K'`: the same for `P₀` seen as a subfield
  of the base field `K'`.
* `Singularity.Model.LevelData.exists_mem_P₀_K'_pow_eq`: `P₀` in `K'` takes every value `r` at an
  element with all its `p ^ m`-th roots.
* `Singularity.Model.LevelData.isOrthonormalPBasis_P₀_K'`: the empty family is an orthonormal
  `p`-basis of `P₀` in `K'`.

## Proof

The field `P₀` of level data is the image of the isometric embedding `i₀` of the second large field
`(P₀, w₀)`, which is spherically complete (`Singularity.IsLargeValuedField`). A family of balls of
the image that meet pairwise is pulled back by `i₀` to such a family of `(P₀, w₀)`, and the image of
a common point of the pulled back balls lies in all the balls. Inside `K'` the field `P₀` is the
image of `i₀` restricted to `K'`. The values and the `p`-th roots come with the tangent setting,
and a field where every element is a `p`-th power has the empty orthonormal `p`-basis
(`Singularity.isOrthonormalPBasis_of_forall_exp_eq_zero`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

/-- **Images of spherically complete fields.** A subfield `F` of `(P, w)` that is the image of an
isometric ring map `f` from a spherically complete field `(Q, v)` is spherically complete. -/
theorem isSphericallyComplete_of_coe_eq_range {P Q : Type*} [Field P] [Field Q]
    {w : Valuation P ℝ≥0} {v : Valuation Q ℝ≥0} (hv : IsSphericallyComplete v) (f : Q →+* P)
    (hf : ∀ x, w (f x) = v x) {F : Subfield P} (hF : (F : Set P) = Set.range f) :
    IsSphericallyComplete (w.comap F.subtype) := by
  intro B hB
  have hpre : ∀ b : F, ∃ a, f a = b := fun b => by
    have hb : (b : P) ∈ (F : Set P) := b.2
    rw [hF] at hb
    exact hb
  choose g hg using hpre
  obtain ⟨z, hz⟩ := hv ((fun b : F × ℝ≥0 => (g b.1, b.2)) '' B) (by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
    have h := hB b hb b' hb'
    rw [Valuation.comap_apply, Subfield.coe_subtype, Subfield.coe_sub] at h
    rw [← hf, map_sub, hg, hg]
    exact h)
  have hzF : f z ∈ F := by
    rw [← SetLike.mem_coe, hF]
    exact ⟨z, rfl⟩
  refine ⟨⟨f z, hzF⟩, fun b hb => ?_⟩
  have h := hz (g b.1, b.2) ⟨b, hb, rfl⟩
  rw [← hf, map_sub, hg] at h
  rw [Valuation.comap_apply, Subfield.coe_subtype, Subfield.coe_sub]
  exact h

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ)

/-- The perfect field `P₀` of level data is spherically complete: it is the image of the isometric
embedding `i₀` of the second large field. -/
theorem isSphericallyComplete_P₀ : IsSphericallyComplete (w.comap Y.T.P₀.subtype) :=
  isSphericallyComplete_of_coe_eq_range Y.isLarge₀.isSphericallyComplete Y.i₀.toRingHom
    Y.valuation_i₀ Y.coe_P₀

/-- The embedding `i₀` of the second large field, with values in the base field `K'`. -/
private def i₀K' : Y.P₀ →+* Y.T.K' :=
  Y.i₀.toRingHom.codRestrict Y.T.K' fun a =>
    Y.T.P₀_le (show Y.i₀ a ∈ (Y.T.P₀ : Set P) by rw [Y.coe_P₀]; exact ⟨a, rfl⟩)

/-- The perfect field `P₀`, seen as a subfield of the base field `K'`, is spherically complete. -/
theorem isSphericallyComplete_P₀_K' :
    IsSphericallyComplete ((w.comap Y.T.K'.subtype).comap
      (Y.T.P₀.comap Y.T.K'.subtype).subtype) := by
  refine isSphericallyComplete_of_coe_eq_range Y.isLarge₀.isSphericallyComplete Y.i₀K'
    Y.valuation_i₀ ?_
  ext x
  change (x : P) ∈ Y.T.P₀ ↔ _
  rw [← SetLike.mem_coe, Y.coe_P₀]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩, fun ⟨a, ha⟩ => ⟨a, congrArg Subtype.val ha⟩⟩

/-- Every element of `P₀` has a `p ^ m`-th root in `P₀`. -/
theorem exists_mem_P₀_pow_eq (m : ℕ) {x : P} (hx : x ∈ Y.T.P₀) :
    ∃ y ∈ Y.T.P₀, y ^ p ^ m = x := by
  induction m generalizing x with
  | zero => exact ⟨x, hx, by rw [pow_zero, pow_one]⟩
  | succ m ih =>
    obtain ⟨z, hz, rfl⟩ := Y.T.exists_pow_eq x hx
    obtain ⟨y, hy, rfl⟩ := ih hz
    exact ⟨y, hy, by rw [pow_succ, pow_mul]⟩

/-- **Values of `P₀` in `K'`.** The field `P₀`, seen in the base field `K'`, takes every value `r`
at an element with a `p ^ m`-th root in `P₀` for every `m`. -/
theorem exists_mem_P₀_K'_pow_eq (r : ℝ≥0) :
    ∃ x ∈ Y.T.P₀.comap Y.T.K'.subtype, w.comap Y.T.K'.subtype x = r ∧
      ∀ m : ℕ, ∃ y ∈ Y.T.P₀.comap Y.T.K'.subtype, y ^ p ^ m = x := by
  obtain ⟨x, hx, hxr⟩ := Y.T.exists_valuation_eq r
  refine ⟨⟨x, Y.T.P₀_le hx⟩, hx, hxr, fun m => ?_⟩
  obtain ⟨y, hy, hyx⟩ := Y.exists_mem_P₀_pow_eq m hx
  exact ⟨⟨y, Y.T.P₀_le hy⟩, hy, Subtype.ext (by simpa using hyx)⟩

/-- **The empty orthonormal `p`-basis.** Every element of `P₀` is a `p`-th power in `P₀`, so the
empty family is an orthonormal `p`-basis of `P₀`, seen as a subfield of the base field `K'`. -/
theorem isOrthonormalPBasis_P₀_K' {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (u : ι → Y.T.P₀.comap Y.T.K'.subtype) :
    IsOrthonormalPBasis p ((w.comap Y.T.K'.subtype).comap
      (Y.T.P₀.comap Y.T.K'.subtype).subtype) u :=
  isOrthonormalPBasis_of_forall_exp_eq_zero isEmptyElim (fun _ => isEmptyElim) fun x => by
    obtain ⟨y, hy, hyx⟩ := Y.T.exists_pow_eq ((x : Y.T.K') : P) x.2
    exact ⟨⟨⟨y, Y.T.P₀_le hy⟩, hy⟩, Subtype.ext (Subtype.ext (by simpa using hyx))⟩

end LevelData

end Model

end Singularity
