/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Singularity.Flows.Proof.Spectrum.Basic

/-!
# The tensor spectrum over a field equal to the base

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. It treats the case where `algebraMap C N` is bijective, the start of the passage to
finitely generated subfields.

If `algebraMap C N` is onto, every element of `N ⊗[C] N'` is a pure tensor `1 ⊗ b`, so a point of
the spectrum is fixed by its values `w' b` and the spectrum has at most one point. If the map is
bijective and `w`, `w'` agree on `C`, the map `N ⊗[C] N' → N'` sending `a ⊗ b` to `a b` gives a
point, so the spectrum is a single point and is connected. Over an algebraically closed `C`, the
map is bijective when `N` is algebraic over `C (a)` for some `a` in the image of `C`.

## Main results

* `Singularity.Spectrum.pairSpectrum_subsingleton`: at most one point.
* `Singularity.Spectrum.isConnected_pairSpectrum_of_bijective`: the bijective case.
* `Singularity.Spectrum.bijective_algebraMap_of_mem_range`: the algebraically closed criterion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct IntermediateField

namespace Singularity.Spectrum

variable {C N N' : Type*} [Field C] [Field N] [Field N'] [Algebra C N] [Algebra C N']
  {w : Valuation N ℝ≥0} {w' : Valuation N' ℝ≥0}

/-- If `algebraMap C N` is onto, every element of `N ⊗[C] N'` is `1 ⊗ b` for some `b`. -/
theorem exists_eq_one_tmul (hs : Function.Surjective (algebraMap C N)) (z : N ⊗[C] N') :
    ∃ b : N', z = 1 ⊗ₜ b := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [TensorProduct.tmul_zero]⟩
  | tmul a b =>
    obtain ⟨c, rfl⟩ := hs a
    refine ⟨c • b, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add s t hs' ht' =>
    obtain ⟨b, rfl⟩ := hs'
    obtain ⟨b', rfl⟩ := ht'
    exact ⟨b + b', by rw [TensorProduct.tmul_add]⟩

/-- If `algebraMap C N` is onto, the spectrum has at most one point. -/
theorem pairSpectrum_subsingleton (hs : Function.Surjective (algebraMap C N)) :
    (pairSpectrum C N N' w w').Subsingleton := by
  intro x hx y hy
  funext z
  obtain ⟨b, rfl⟩ := exists_eq_one_tmul hs z
  rw [hx.2.2, hy.2.2]

/-- **The bijective case.** If `algebraMap C N` is bijective and `w`, `w'` agree on `C`, the
spectrum is connected: it is the single point `a ⊗ b ↦ w' (a b)`. -/
theorem isConnected_pairSpectrum_of_bijective (hb : Function.Bijective (algebraMap C N))
    (hw : ∀ c : C, w' (algebraMap C N' c) = w (algebraMap C N c)) :
    IsConnected (pairSpectrum C N N' w w') := by
  let f : N →ₐ[C] N' :=
    (Algebra.ofId C N').comp (AlgEquiv.ofBijective (Algebra.ofId C N) hb).symm.toAlgHom
  let φ : N ⊗[C] N' →ₐ[C] N' :=
    Algebra.TensorProduct.lift f (AlgHom.id C N') fun _ _ => Commute.all _ _
  have hpt : (fun t => w' (φ.toRingHom t)) ∈ pairSpectrum C N N' w w' := by
    refine comp_mem_pairSpectrum w' φ.toRingHom fun a b => ?_
    obtain ⟨c, rfl⟩ := hb.2 a
    have hφ : φ (algebraMap C N c ⊗ₜ b) = algebraMap C N' c * b := by
      rw [Algebra.TensorProduct.lift_tmul, f.commutes, AlgHom.id_apply]
    show w' (φ (algebraMap C N c ⊗ₜ b)) = _
    rw [hφ, map_mul, hw]
  exact ⟨⟨_, hpt⟩, (pairSpectrum_subsingleton hb.2).isPreconnected⟩

/-- **An algebraically closed base.** If `C` is algebraically closed, `a` lies in the image of
`C` and every element of `N` is algebraic over `C (a)`, then `algebraMap C N` is bijective. -/
theorem bijective_algebraMap_of_mem_range [IsAlgClosed C] {a : N}
    (ha : a ∈ Set.range (algebraMap C N)) (halg : ∀ x : N, IsAlgebraic C⟮a⟯ x) :
    Function.Bijective (algebraMap C N) := by
  obtain ⟨c, rfl⟩ := ha
  have hN : Algebra.IsAlgebraic C⟮algebraMap C N c⟯ N := ⟨halg⟩
  have hsimple : Algebra.IsAlgebraic C C⟮algebraMap C N c⟯ :=
    isAlgebraic_adjoin_simple isIntegral_algebraMap
  have hCN : Algebra.IsAlgebraic C N := Algebra.IsAlgebraic.trans C C⟮algebraMap C N c⟯ N
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

end Singularity.Spectrum
