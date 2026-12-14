/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompletionCores
import Singularity.Monomialization.PBasis.CoefficientField
import Singularity.Monomialization.PBasis.RelativeFrobenius

/-!
# Coefficient fields through lifts of a `p`-basis

This file proves Theorem 3.5.3(a) and (b) of Volume 10 of the handbook. Let `(A, 𝔪, κ)` be a local ring of characteristic `p` that is complete and separated for the `𝔪`-adic topology, and let `x` be a `p`-basis of `κ`, finite or not. For each family `β` of lifts of `x` there is a unique coefficient field `C(β)` of `A` that contains all `β i`, and `β ↦ C(β)` is a bijection from the families of lifts of `x` to the coefficient fields of `A`.

A coefficient field is `Singularity.Algebra.IsCoefficientField` (Volume 1, Definition 4.4.1, the same as Definition 3.5.1 of Volume 10). The section `κ → A` through the lifts is `Singularity.IsRingPBasis.existsUnique_section` of `Singularity/Monomialization/PBasis/CoefficientField.lean` for a finite `p`-basis, and `Singularity.IsPBasisSet.existsUnique_section` of `Singularity/Monomialization/PBasis/RelativeFrobenius.lean` for a `p`-basis of any cardinality. Parts (a) and (b) follow from the uniqueness of this section alone. This file is outside the main line, because `Singularity/Algebra/CompletionCores.lean` is.

## Main results

* `Singularity.Algebra.IsCoefficientField.residueSection`: the inverse of the isomorphism `K → κ` of a coefficient field `K`, as a ring map `κ → A` with image `K`.
* `Singularity.Algebra.isCoefficientField_range`: the image of a ring section `κ → A` of the residue map is a coefficient field.
* `Singularity.existsUnique_isCoefficientField_of_existsUnique_section`, `Singularity.coefficientFieldEquivOfExistsUniqueSection`: parts (a) and (b) for any family `x` in `κ` with a unique section of the residue map through each family of lifts.
* `Singularity.IsRingPBasis.existsUnique_isCoefficientField`: Theorem 3.5.3(a).
* `Singularity.IsRingPBasis.coefficientFieldEquiv`: Theorem 3.5.3(b), the bijection `β ↦ C(β)`.
* `Singularity.IsPBasisSet.existsUnique_isCoefficientField`, `Singularity.IsPBasisSet.coefficientFieldEquiv`: Theorem 3.5.3(a) and (b) for a `p`-basis of any cardinality.

## What is not here

The book assumes `A` Noetherian, which the proof does not use. Part (c), the perfect case, is `Singularity.Algebra.IsCoefficientField.eq` together with `Singularity.Algebra.exists_ringHom_residue_section_of_perfectRing`. Part (d), the automorphism of a complete regular local ring that moves one coefficient field to another, is `Singularity.Algebra.exists_ringEquiv_coefficientField_change` in `Singularity/Algebra/CoefficientFieldChange.lean`.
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

section Lifts

variable {ι A : Type*} [CommRing A] [IsLocalRing A] {x : ι → ResidueField A}

/-- Let `x` be a family in the residue field `κ` of a local ring `A`, such that for each family `β` of lifts of the `x i` there is a unique ring section `s : κ → A` of the residue map with `s (x i) = β i`. Then for each such `β` there is a unique coefficient field `C(β)` of `A` that contains all `β i`, the image of `s`. Used for Volume 10, Theorem 3.5.3(a) of the handbook. -/
theorem existsUnique_isCoefficientField_of_existsUnique_section
    (hsec : ∀ β : ι → A, (∀ i, residue A (β i) = x i) →
      ∃! s : ResidueField A →+* A, (∀ a, residue A (s a) = a) ∧ ∀ i, s (x i) = β i)
    (β : ι → A) (hβ : ∀ i, residue A (β i) = x i) :
    ∃! K : Subring A, IsCoefficientField K ∧ ∀ i, β i ∈ K := by
  obtain ⟨s, ⟨hs, hsx⟩, huniq⟩ := hsec β hβ
  refine ⟨s.range, ⟨isCoefficientField_range s hs, fun i => hsx i ▸ s.mem_range_self _⟩,
    fun K ⟨hK, hβK⟩ => ?_⟩
  rw [← hK.range_residueSection, huniq _ ⟨hK.residue_residueSection, fun i => ?_⟩]
  rw [← hβ i, hK.residueSection_residue (hβK i)]

/-- Under the hypothesis of `Singularity.existsUnique_isCoefficientField_of_existsUnique_section`, the map `β ↦ C(β)` is a bijection from the families of lifts of `x` to the coefficient fields of `A`. The inverse sends a coefficient field `K` to the family of the unique elements of `K` that lift the `x i`. Used for Volume 10, Theorem 3.5.3(b) of the handbook. -/
noncomputable def coefficientFieldEquivOfExistsUniqueSection
    (hsec : ∀ β : ι → A, (∀ i, residue A (β i) = x i) →
      ∃! s : ResidueField A →+* A, (∀ a, residue A (s a) = a) ∧ ∀ i, s (x i) = β i) :
    {β : ι → A // ∀ i, residue A (β i) = x i} ≃ {K : Subring A // IsCoefficientField K} where
  toFun β := ⟨(existsUnique_isCoefficientField_of_existsUnique_section hsec β.1 β.2).exists.choose,
    (existsUnique_isCoefficientField_of_existsUnique_section hsec β.1 β.2).exists.choose_spec.1⟩
  invFun K := ⟨fun i => K.2.residueSection (x i), fun i => K.2.residue_residueSection _⟩
  left_inv β := by
    obtain ⟨hK, hβK⟩ :=
      (existsUnique_isCoefficientField_of_existsUnique_section hsec β.1 β.2).exists.choose_spec
    refine Subtype.ext (funext fun i => ?_)
    simp only
    rw [← β.2 i, hK.residueSection_residue (hβK i)]
  right_inv K := by
    have h := existsUnique_isCoefficientField_of_existsUnique_section hsec
      (fun i => K.2.residueSection (x i)) fun i => K.2.residue_residueSection _
    exact Subtype.ext (h.unique h.exists.choose_spec ⟨K.2, fun i => K.2.residueSection_mem _⟩)

/-- The coefficient field `C(β)` of `Singularity.coefficientFieldEquivOfExistsUniqueSection` contains the lifts `β i`. Used for Volume 10, Theorem 3.5.3(b) of the handbook. -/
theorem mem_coefficientFieldEquivOfExistsUniqueSection
    (hsec : ∀ β : ι → A, (∀ i, residue A (β i) = x i) →
      ∃! s : ResidueField A →+* A, (∀ a, residue A (s a) = a) ∧ ∀ i, s (x i) = β i)
    (β : {β : ι → A // ∀ i, residue A (β i) = x i}) (i : ι) :
    β.1 i ∈ (coefficientFieldEquivOfExistsUniqueSection hsec β).1 := by
  simp only [coefficientFieldEquivOfExistsUniqueSection, Equiv.coe_fn_mk]
  exact (existsUnique_isCoefficientField_of_existsUnique_section hsec β.1 β.2).exists.choose_spec.2 i

end Lifts

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsLocalRing A] [CharP A p]
  [CharP (ResidueField A) p] [IsAdicComplete (maximalIdeal A) A]

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ResidueField A}

/-- **Theorem 3.5.3(a).** Let `(A, 𝔪, κ)` be a local ring of characteristic `p` that is complete and separated for the `𝔪`-adic topology. Let `x` be a finite `p`-basis of `κ` and let `β i ∈ A` lift `x i`. Then there is a unique coefficient field `C(β)` of `A` that contains all `β i`. It is the image of the section of `Singularity.IsRingPBasis.existsUnique_section`. -/
theorem IsRingPBasis.existsUnique_isCoefficientField (hx : IsRingPBasis p x) (β : ι → A)
    (hβ : ∀ i, residue A (β i) = x i) :
    ∃! K : Subring A, IsCoefficientField K ∧ ∀ i, β i ∈ K :=
  existsUnique_isCoefficientField_of_existsUnique_section hx.existsUnique_section β hβ

/-- **Theorem 3.5.3(b).** Under the hypotheses of Theorem 3.5.3(a), the map `β ↦ C(β)` is a bijection from the families of lifts of the `p`-basis `x` to the coefficient fields of `A`. The inverse sends a coefficient field `K` to the family of the unique elements of `K` that lift the `x i`. -/
noncomputable def IsRingPBasis.coefficientFieldEquiv (hx : IsRingPBasis p x) :
    {β : ι → A // ∀ i, residue A (β i) = x i} ≃ {K : Subring A // IsCoefficientField K} :=
  coefficientFieldEquivOfExistsUniqueSection hx.existsUnique_section

/-- The coefficient field `C(β)` of Theorem 3.5.3(b) contains the lifts `β i`. -/
theorem IsRingPBasis.mem_coefficientFieldEquiv (hx : IsRingPBasis p x)
    (β : {β : ι → A // ∀ i, residue A (β i) = x i}) (i : ι) :
    β.1 i ∈ (hx.coefficientFieldEquiv β).1 :=
  mem_coefficientFieldEquivOfExistsUniqueSection hx.existsUnique_section β i

end Finite

section Infinite

variable {B : Set (ResidueField A)}

/-- **Theorem 3.5.3(a) for a `p`-basis of any cardinality.** Let `(A, 𝔪, κ)` be a local ring of characteristic `p` that is complete and separated for the `𝔪`-adic topology. Let `B` be a `p`-basis of `κ` and let `β b ∈ A` lift `b` for each `b ∈ B`. Then there is a unique coefficient field `C(β)` of `A` that contains all `β b`. It is the image of the section of `Singularity.IsPBasisSet.existsUnique_section`. -/
theorem IsPBasisSet.existsUnique_isCoefficientField
    (hB : IsPBasisSet (⊥ : Subfield (ResidueField A)) p B) (β : B → A)
    (hβ : ∀ b : B, residue A (β b) = b) :
    ∃! K : Subring A, IsCoefficientField K ∧ ∀ b : B, β b ∈ K :=
  existsUnique_isCoefficientField_of_existsUnique_section hB.existsUnique_section β hβ

/-- **Theorem 3.5.3(b) for a `p`-basis of any cardinality.** Under the hypotheses of `Singularity.IsPBasisSet.existsUnique_isCoefficientField`, the map `β ↦ C(β)` is a bijection from the families of lifts of the members of the `p`-basis `B` to the coefficient fields of `A`. The inverse sends a coefficient field `K` to the family of the unique elements of `K` that lift the members of `B`. -/
noncomputable def IsPBasisSet.coefficientFieldEquiv
    (hB : IsPBasisSet (⊥ : Subfield (ResidueField A)) p B) :
    {β : B → A // ∀ b : B, residue A (β b) = b} ≃ {K : Subring A // IsCoefficientField K} :=
  coefficientFieldEquivOfExistsUniqueSection hB.existsUnique_section

/-- The coefficient field `C(β)` of `Singularity.IsPBasisSet.coefficientFieldEquiv` contains the lifts `β b`. -/
theorem IsPBasisSet.mem_coefficientFieldEquiv
    (hB : IsPBasisSet (⊥ : Subfield (ResidueField A)) p B)
    (β : {β : B → A // ∀ b : B, residue A (β b) = b}) (b : B) :
    β.1 b ∈ (hB.coefficientFieldEquiv β).1 :=
  mem_coefficientFieldEquivOfExistsUniqueSection hB.existsUnique_section β b

end Infinite

end Singularity
