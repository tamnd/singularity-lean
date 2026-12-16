/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.IsometricEmbedding
import Singularity.Charts.Proof.MoveGraded

/-!
# The coefficient action

An automorphism `σ` of `κ` acts on `Ω = κ((t^ℝ))` coefficientwise (`Charts.coeffEquiv`). This
keeps the support of every series, so it is an isometry. Restricted to the automorphisms of `κ`
over a subfield `κ₀`, it gives a homomorphism into the isometries of `Ω`, and when every
coefficient of every value of a point `P` lies in `κ₀`, these automorphisms fix `P`, so they map
the graded classes of `P` onto themselves. Through the stabilizer of these classes they act on
the equivariant permutations by conjugation.

## Main results

* `Charts.absVal_coeffEquiv`, `Charts.isIsometric_coeffEquiv`: the coefficient action is
  isometric.
* `Charts.coeffAction`: the homomorphism `Aut(κ / κ₀) → isometryGroup`.
* `Charts.mem_gradedStabilizer_of_comp_eq`: an isometry fixing a point stabilizes its graded
  classes.
* `Charts.coeffActionRestrict`, `Charts.coeffMulDistribMulAction`: when `P` has its coefficients
  in `κ₀`, `Aut(κ / κ₀)` acts on the equivariant permutations of the graded classes of `P`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Pointwise

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

/-- The coefficient action keeps the absolute value. -/
theorem absVal_coeffEquiv (σ : κ ≃+* κ) (x : HahnSeries ℝ κ) :
    absVal (coeffEquiv σ x) = absVal x :=
  absVal_mapCoeff (σ : κ →+* κ) x

/-- The coefficient action is isometric. -/
theorem isIsometric_coeffEquiv (σ : κ ≃+* κ) : IsIsometric (coeffEquiv σ) :=
  absVal_coeffEquiv σ

variable (κ₀ : IntermediateField k κ)

/-- **The coefficient action.** The automorphisms of `κ` over `κ₀` act on `Ω` coefficientwise,
by isometries. -/
def coeffAction : (κ ≃ₐ[κ₀] κ) →* isometryGroup (κ := κ) where
  toFun τ := ⟨coeffEquiv τ.toRingEquiv, isIsometric_coeffEquiv _⟩
  map_one' := Subtype.ext <| RingEquiv.ext fun x => by ext r; rfl
  map_mul' _ _ := Subtype.ext <| RingEquiv.ext fun x => by ext r; rfl

theorem coeffAction_apply (τ : κ ≃ₐ[κ₀] κ) (x : HahnSeries ℝ κ) :
    (coeffAction κ₀ τ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) x = coeffEquiv τ.toRingEquiv x :=
  rfl

variable {κ₀}

/-- An automorphism of `κ` over `κ₀` fixes the series with coefficients in `κ₀`. -/
theorem coeffEquiv_eq_self_of_coeff_mem (τ : κ ≃ₐ[κ₀] κ) {x : HahnSeries ℝ κ}
    (hx : ∀ r, x.coeff r ∈ κ₀) : coeffEquiv τ.toRingEquiv x = x := by
  ext r
  rw [coeffEquiv_coeff]
  exact τ.commutes ⟨_, hx r⟩

/-- An isometry fixing a point maps its graded classes onto themselves. -/
theorem mem_gradedStabilizer_of_comp_eq {P : IsoPoint L} {g : isometryGroup (κ := κ)}
    (hg : (g : Ω ≃+* Ω).toRingHom.comp P.1 = P.1) : g ∈ gradedStabilizer L P := by
  have key : ∀ h : isometryGroup (κ := κ), (h : Ω ≃+* Ω).toRingHom.comp P.1 = P.1 →
      ∀ x ∈ gradedClasses L P, h • x ∈ gradedClasses L P := by
    rintro h hh _ ⟨Q, hQ, rfl⟩
    rw [isometryGroup_smul_cls, mem_gradedClasses]
    have h' := hQ.comp h.2
    rw [hh] at h'
    exact h'
  have hg' : ((g⁻¹ : isometryGroup (κ := κ)) : Ω ≃+* Ω).toRingHom.comp P.1 = P.1 := by
    refine RingHom.ext fun f => ?_
    change (g : Ω ≃+* Ω).symm (P.1 f) = P.1 f
    rw [RingEquiv.symm_apply_eq]
    exact (DFunLike.congr_fun hg f).symm
  rw [gradedStabilizer, MulAction.mem_stabilizer_iff]
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  refine ⟨fun hy => ?_, key _ hg' y⟩
  simpa using key g hg _ hy

variable (L κ₀)

/-- When every coefficient of every value of `P` lies in `κ₀`, the coefficient action fixes `P`,
so it lands in the stabilizer of the graded classes of `P`. -/
def coeffActionRestrict {P : IsoPoint L} (hP : ∀ f : L, ∀ r, (P.1 f).coeff r ∈ κ₀) :
    (κ ≃ₐ[κ₀] κ) →* gradedStabilizer L P :=
  (coeffAction κ₀).codRestrict _ fun τ => mem_gradedStabilizer_of_comp_eq <|
    RingHom.ext fun f => coeffEquiv_eq_self_of_coeff_mem τ (hP f)

/-- **The coefficient action on the equivariant permutations.** When every coefficient of every
value of `P` lies in `κ₀`, the automorphisms of `κ` over `κ₀` act on the equivariant permutations
of the graded classes of `P`, by conjugation through the stabilizer. -/
abbrev coeffMulDistribMulAction {P : IsoPoint L} (hP : ∀ f : L, ∀ r, (P.1 f).coeff r ∈ κ₀) :
    MulDistribMulAction (κ ≃ₐ[κ₀] κ) (equivariantPerms L P) :=
  MulDistribMulAction.compHom _ (coeffActionRestrict L κ₀ hP)

end

end Singularity.Charts
