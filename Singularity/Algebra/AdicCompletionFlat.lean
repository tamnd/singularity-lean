/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.TensorProduct.Quotient
import Singularity.Algebra.FlatnessModPowers
import Singularity.Algebra.PolynomialCompletionComparison

/-!
# Completions along a flat local map

Let `B → C` be a flat map of Noetherian local rings with `m_B C = m_C`. This file proves that the map `B̂ → Ĉ` of the completions is faithfully flat.

The proof uses the criterion of Volume 1, Lemma 6.4.3 of the handbook (`flat_of_flat_quotient_pow`) with the maximal ideal `m̂` of `B̂`. For each `n`, the rings `B ⧸ m_B ^ n` and `B̂ ⧸ m̂ ^ n` are isomorphic, and so are `C ⧸ m_B ^ n C` and `Ĉ ⧸ m̂ ^ n Ĉ`, by `quotientMap_pow_bijective`. The map `B ⧸ m_B ^ n → C ⧸ m_B ^ n C` is the base change of `B → C`, so it is flat. Hence so is `B̂ ⧸ m̂ ^ n → Ĉ ⧸ m̂ ^ n Ĉ`, which is the base change of `B̂ → Ĉ`. The map `B̂ → Ĉ` is local, so it is faithfully flat.

This is a step towards Appendix A.3.2 of Volume 10 of the handbook in characteristic `p` without F-finiteness. There it is used for the map of completions of a monoid algebra along an extension of the base field.

## Main results

* `exists_sub_algebraMap_mem_maximalIdeal_adicCompletion`: each element of `B̂` is congruent modulo `m̂` to an element of `B`.
* `map_maximalIdeal_adicCompletionRingHom`: `m̂ Ĉ` is the maximal ideal of `Ĉ`.
* `isLocalHom_adicCompletionRingHom`: the map `B̂ → Ĉ` is local.
* `flat_adicCompletionRingHom`: the map `B̂ → Ĉ` is flat.
* `faithfullyFlat_adicCompletionRingHom`: the map `B̂ → Ĉ` is faithfully flat.
-/

open IsLocalRing

namespace Singularity.Algebra

/-- Each element of the completion `B̂` of a Noetherian local ring `B` is congruent modulo the maximal ideal of `B̂` to an element of `B`, since `B` and `B̂` have the same residue field. -/
theorem exists_sub_algebraMap_mem_maximalIdeal_adicCompletion (B : Type*) [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] (c : AdicCompletion (maximalIdeal B) B) :
    ∃ b : B, c - algebraMap B _ b ∈ maximalIdeal (AdicCompletion (maximalIdeal B) B) := by
  obtain ⟨y, hy⟩ := (AdicCompletion.residueField_map_bijective B).2 (residue _ c)
  obtain ⟨b, rfl⟩ := residue_surjective y
  refine ⟨b, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, ← hy, ResidueField.map_residue, sub_self]

section Flat

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C] [IsLocalRing B] [IsLocalRing C]
  [IsNoetherianRing B] [IsNoetherianRing C]
  (h : (maximalIdeal B).map (algebraMap B C) = maximalIdeal C)

/-- Let `B → C` be a map of Noetherian local rings with `m_B C = m_C`. Then `m̂ Ĉ` is the maximal ideal of `Ĉ`, for the maximal ideal `m̂` of `B̂`. -/
theorem map_maximalIdeal_adicCompletionRingHom :
    (maximalIdeal (AdicCompletion (maximalIdeal B) B)).map
      (adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le) =
        maximalIdeal (AdicCompletion (maximalIdeal C) C) := by
  have hc : (adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le).comp
      (algebraMap B (AdicCompletion (maximalIdeal B) B)) =
        (algebraMap C (AdicCompletion (maximalIdeal C) C)).comp (algebraMap B C) :=
    RingHom.ext fun b => adicCompletionRingHom_algebraMap _ _ _ h.le b
  rw [AdicCompletion.maximalIdeal_eq_map (R := B), Ideal.map_map, hc, ← Ideal.map_map, h,
    AdicCompletion.maximalIdeal_eq_map (R := C)]

/-- Let `B → C` be a map of Noetherian local rings with `m_B C = m_C`. Then the map `B̂ → Ĉ` of the completions is local. -/
theorem isLocalHom_adicCompletionRingHom :
    IsLocalHom (adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le) := by
  refine ⟨fun a ha => by_contra fun hna => ?_⟩
  have hm : adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le a ∈
      maximalIdeal (AdicCompletion (maximalIdeal C) C) := by
    rw [← map_maximalIdeal_adicCompletionRingHom h]
    exact Ideal.mem_map_of_mem _ (show a ∈ maximalIdeal _ from hna)
  exact hm ha

/-- Let `B → C` be a flat map of Noetherian local rings with `m_B C = m_C`, and let `m̂` be the maximal ideal of `B̂`. Then `B̂ ⧸ m̂ ^ n → Ĉ ⧸ m̂ ^ n Ĉ` is flat for each `n`. It is isomorphic to the base change `B ⧸ m_B ^ n → C ⧸ m_B ^ n C` of `B → C`. -/
theorem flat_quotientMap_pow_adicCompletionRingHom [Module.Flat B C] (n : ℕ) :
    (Ideal.quotientMap (I := maximalIdeal (AdicCompletion (maximalIdeal B) B) ^ n)
      ((maximalIdeal (AdicCompletion (maximalIdeal B) B) ^ n).map
        (adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le))
      (adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le)
      Ideal.le_comap_map).Flat := by
  set φ := adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le
  have := (faithfullyFlat_adicCompletion.{_, 0} B).1
  have := (faithfullyFlat_adicCompletion.{_, 0} C).1
  have hB := quotientMap_pow_bijective (AdicCompletion.maximalIdeal_eq_map (R := B)).symm
    (exists_sub_algebraMap_mem_maximalIdeal_adicCompletion B) n
  have hC := quotientMap_pow_bijective (AdicCompletion.maximalIdeal_eq_map (R := C)).symm
    (exists_sub_algebraMap_mem_maximalIdeal_adicCompletion C) n
  have h₁ : (maximalIdeal B ^ n).map (algebraMap B C) = maximalIdeal C ^ n := by
    rw [Ideal.map_pow, h]
  have h₂ : maximalIdeal (AdicCompletion (maximalIdeal C) C) ^ n =
      (maximalIdeal (AdicCompletion (maximalIdeal B) B) ^ n).map φ := by
    rw [Ideal.map_pow, map_maximalIdeal_adicCompletionRingHom h]
  let e₁ := RingEquiv.ofBijective _ hB
  let e₂ := ((Ideal.quotEquivOfEq h₁).trans (RingEquiv.ofBijective _ hC)).trans
    (Ideal.quotEquivOfEq h₂)
  have hf : (algebraMap (B ⧸ maximalIdeal B ^ n)
      (C ⧸ (maximalIdeal B ^ n).map (algebraMap B C))).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    exact Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C (maximalIdeal B ^ n)).toLinearEquiv
  have hsq : (Ideal.quotientMap _ φ Ideal.le_comap_map).comp e₁.toRingHom =
      e₂.toRingHom.comp (algebraMap (B ⧸ maximalIdeal B ^ n)
        (C ⧸ (maximalIdeal B ^ n).map (algebraMap B C))) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun b => ?_)
    simp only [e₁, e₂, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.ofBijective_apply, RingEquiv.trans_apply, Ideal.quotientMap_mk,
      Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.quotEquivOfEq_mk]
    rw [adicCompletionRingHom_algebraMap]
  have hg : Ideal.quotientMap _ φ Ideal.le_comap_map =
      (e₂.toRingHom.comp (algebraMap (B ⧸ maximalIdeal B ^ n)
        (C ⧸ (maximalIdeal B ^ n).map (algebraMap B C)))).comp e₁.symm.toRingHom := by
    rw [← hsq, RingHom.comp_assoc]
    ext x
    simp
  rw [hg]
  exact (RingHom.Flat.of_bijective e₁.symm.bijective).comp
    (hf.comp (RingHom.Flat.of_bijective e₂.bijective))

/-- **Completions along a flat local map are flat.** Let `B → C` be a flat map of Noetherian local rings with `m_B C = m_C`. Then the map `B̂ → Ĉ` of the completions is flat. This uses the criterion `flat_of_flat_quotient_pow` with the maximal ideal of `B̂`. -/
theorem flat_adicCompletionRingHom [Module.Flat B C] :
    (adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le).Flat := by
  set φ := adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le
  let _ := φ.toAlgebra
  have := isNoetherianRing_adicCompletion (maximalIdeal B)
  have := isNoetherianRing_adicCompletion (maximalIdeal C)
  show Module.Flat _ _
  refine flat_of_flat_quotient_pow (maximalIdeal (AdicCompletion (maximalIdeal B) B)) ?_
    fun n => ?_
  · rw [RingHom.algebraMap_toAlgebra, map_maximalIdeal_adicCompletionRingHom h,
      jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  · have : Module.Flat (AdicCompletion (maximalIdeal B) B ⧸
        maximalIdeal (AdicCompletion (maximalIdeal B) B) ^ n)
        (AdicCompletion (maximalIdeal C) C ⧸
          (maximalIdeal (AdicCompletion (maximalIdeal B) B) ^ n).map
            (algebraMap (AdicCompletion (maximalIdeal B) B) _)) :=
      RingHom.flat_algebraMap_iff.1 (flat_quotientMap_pow_adicCompletionRingHom h n)
    exact Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor _
      (maximalIdeal (AdicCompletion (maximalIdeal B) B) ^ n)).symm.toLinearEquiv

/-- **Completions along a flat local map are faithfully flat.** Let `B → C` be a flat map of Noetherian local rings with `m_B C = m_C`. Then the map `B̂ → Ĉ` of the completions is faithfully flat, since it is flat and local. -/
theorem faithfullyFlat_adicCompletionRingHom [Module.Flat B C] :
    RingHom.FaithfullyFlat
      (adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le) := by
  set φ := adicCompletionRingHom (maximalIdeal B) (maximalIdeal C) (algebraMap B C) h.le
  let _ := φ.toAlgebra
  have : Module.Flat _ _ := flat_adicCompletionRingHom h
  have : IsLocalHom (algebraMap (AdicCompletion (maximalIdeal B) B)
      (AdicCompletion (maximalIdeal C) C)) := isLocalHom_adicCompletionRingHom h
  show Module.FaithfullyFlat _ _
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end Flat

end Singularity.Algebra
