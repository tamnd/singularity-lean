/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompletionCores
import Singularity.Monomialization.PBasis.CoefficientField

/-!
# Coefficient fields through lifts of a `p`-basis

This file proves Theorem 3.5.3(a) and (b) of Volume 10 of the handbook. Let `(A, 𝔪, κ)` be a local ring of characteristic `p` that is complete and separated for the `𝔪`-adic topology, and let `x` be a finite `p`-basis of `κ`. For each family `β` of lifts of `x` there is a unique coefficient field `C(β)` of `A` that contains all `β i`, and `β ↦ C(β)` is a bijection from the families of lifts of `x` to the coefficient fields of `A`.

A coefficient field is `Singularity.Algebra.IsCoefficientField` (Volume 1, Definition 4.4.1, the same as Definition 3.5.1 of Volume 10). The section `κ → A` through the lifts is `Singularity.IsRingPBasis.existsUnique_section` of `Singularity/Monomialization/PBasis/CoefficientField.lean`. This file is outside the main line, because `Singularity/Algebra/CompletionCores.lean` is.

## Main results

* `Singularity.Algebra.IsCoefficientField.residueSection`: the inverse of the isomorphism `K → κ` of a coefficient field `K`, as a ring map `κ → A` with image `K`.
* `Singularity.Algebra.isCoefficientField_range`: the image of a ring section `κ → A` of the residue map is a coefficient field.
* `Singularity.IsRingPBasis.existsUnique_isCoefficientField`: Theorem 3.5.3(a).
* `Singularity.IsRingPBasis.coefficientFieldEquiv`: Theorem 3.5.3(b), the bijection `β ↦ C(β)`.

## What is not here

The book allows an infinite `p`-basis; here it is finite. The book also assumes `A` Noetherian, which the proof does not use. Part (c), the perfect case, is `Singularity.Algebra.IsCoefficientField.eq` together with `Singularity.Algebra.exists_ringHom_residue_section_of_perfectRing`. Part (d), the automorphism of a complete regular local ring that moves one coefficient field to another, is `Singularity.Algebra.exists_ringEquiv_coefficientField_change` in `Singularity/Algebra/CoefficientFieldChange.lean`.
-/

namespace Singularity.Algebra

open IsLocalRing

section Section

variable {A : Type*} [CommRing A] [IsLocalRing A] {K : Subring A}

/-- The map from a coefficient field `K` to the residue field is a ring isomorphism. -/
noncomputable def IsCoefficientField.equivResidueField (hK : IsCoefficientField K) :
    K ≃+* ResidueField A :=
  RingEquiv.ofBijective ((residue A).comp K.subtype) ⟨hK.injective, hK.2⟩

/-- The section `κ → A` of the residue map with image a coefficient field `K`: the inverse of the isomorphism `K → κ`, followed by the inclusion `K → A`. -/
noncomputable def IsCoefficientField.residueSection (hK : IsCoefficientField K) :
    ResidueField A →+* A :=
  K.subtype.comp hK.equivResidueField.symm.toRingHom

theorem IsCoefficientField.residueSection_mem (hK : IsCoefficientField K) (a : ResidueField A) :
    hK.residueSection a ∈ K :=
  (hK.equivResidueField.symm a).2

/-- The section of a coefficient field is a section of the residue map. -/
theorem IsCoefficientField.residue_residueSection (hK : IsCoefficientField K)
    (a : ResidueField A) : residue A (hK.residueSection a) = a :=
  hK.equivResidueField.apply_symm_apply a

/-- The section of a coefficient field `K` sends the residue of `y ∈ K` back to `y`. -/
theorem IsCoefficientField.residueSection_residue (hK : IsCoefficientField K) {y : A}
    (hy : y ∈ K) : hK.residueSection (residue A y) = y :=
  congrArg Subtype.val (hK.equivResidueField.symm_apply_apply ⟨y, hy⟩)

/-- The image of the section of a coefficient field `K` is `K`. -/
theorem IsCoefficientField.range_residueSection (hK : IsCoefficientField K) :
    hK.residueSection.range = K :=
  le_antisymm (fun _ ⟨a, ha⟩ => ha ▸ hK.residueSection_mem a)
    fun y hy => ⟨residue A y, hK.residueSection_residue hy⟩

/-- The image of a ring section `s : κ → A` of the residue map is a coefficient field. -/
theorem isCoefficientField_range (s : ResidueField A →+* A) (hs : ∀ a, residue A (s a) = a) :
    IsCoefficientField s.range :=
  ⟨MulEquiv.isField (Field.toIsField (ResidueField A))
      (RingEquiv.ofBijective s.rangeRestrict
        ⟨fun _ _ h => s.injective congr(Subtype.val $h), s.rangeRestrict_surjective⟩).symm.toMulEquiv,
    fun a => ⟨⟨s a, s.mem_range_self a⟩, hs a⟩⟩

end Section

end Singularity.Algebra

namespace Singularity

open IsLocalRing Singularity.Algebra

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A]
  [IsLocalRing A] [CharP A p] [CharP (ResidueField A) p] [IsAdicComplete (maximalIdeal A) A]
  {x : ι → ResidueField A}

/-- **Theorem 3.5.3(a).** Let `(A, 𝔪, κ)` be a local ring of characteristic `p` that is complete and separated for the `𝔪`-adic topology. Let `x` be a finite `p`-basis of `κ` and let `β i ∈ A` lift `x i`. Then there is a unique coefficient field `C(β)` of `A` that contains all `β i`. It is the image of the section of `Singularity.IsRingPBasis.existsUnique_section`. -/
theorem IsRingPBasis.existsUnique_isCoefficientField (hx : IsRingPBasis p x) (β : ι → A)
    (hβ : ∀ i, residue A (β i) = x i) :
    ∃! K : Subring A, IsCoefficientField K ∧ ∀ i, β i ∈ K := by
  obtain ⟨s, ⟨hs, hsx⟩, huniq⟩ := hx.existsUnique_section β hβ
  refine ⟨s.range, ⟨isCoefficientField_range s hs, fun i => hsx i ▸ s.mem_range_self _⟩,
    fun K ⟨hK, hβK⟩ => ?_⟩
  rw [← hK.range_residueSection, huniq _ ⟨hK.residue_residueSection, fun i => ?_⟩]
  rw [← hβ i, hK.residueSection_residue (hβK i)]

/-- **Theorem 3.5.3(b).** Under the hypotheses of Theorem 3.5.3(a), the map `β ↦ C(β)` is a bijection from the families of lifts of the `p`-basis `x` to the coefficient fields of `A`. The inverse sends a coefficient field `K` to the family of the unique elements of `K` that lift the `x i`. -/
noncomputable def IsRingPBasis.coefficientFieldEquiv (hx : IsRingPBasis p x) :
    {β : ι → A // ∀ i, residue A (β i) = x i} ≃ {K : Subring A // IsCoefficientField K} where
  toFun β := ⟨(hx.existsUnique_isCoefficientField β.1 β.2).exists.choose,
    (hx.existsUnique_isCoefficientField β.1 β.2).exists.choose_spec.1⟩
  invFun K := ⟨fun i => K.2.residueSection (x i), fun i => K.2.residue_residueSection _⟩
  left_inv β := by
    obtain ⟨hK, hβK⟩ := (hx.existsUnique_isCoefficientField β.1 β.2).exists.choose_spec
    refine Subtype.ext (funext fun i => ?_)
    simp only
    rw [← β.2 i, hK.residueSection_residue (hβK i)]
  right_inv K := by
    have h := hx.existsUnique_isCoefficientField (fun i => K.2.residueSection (x i))
      fun i => K.2.residue_residueSection _
    exact Subtype.ext (h.unique h.exists.choose_spec ⟨K.2, fun i => K.2.residueSection_mem _⟩)

/-- The coefficient field `C(β)` of Theorem 3.5.3(b) contains the lifts `β i`. -/
theorem IsRingPBasis.mem_coefficientFieldEquiv (hx : IsRingPBasis p x)
    (β : {β : ι → A // ∀ i, residue A (β i) = x i}) (i : ι) :
    β.1 i ∈ (hx.coefficientFieldEquiv β).1 := by
  simp only [coefficientFieldEquiv, Equiv.coe_fn_mk]
  exact (hx.existsUnique_isCoefficientField β.1 β.2).exists.choose_spec.2 i

end Singularity
