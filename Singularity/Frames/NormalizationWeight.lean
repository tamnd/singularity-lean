/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableClosedSubset
import Singularity.Frames.StableDescent
import Singularity.Scheme.NormalizedBlowupGeneric

/-!
# The weights of a torus stable closed subset on its normalization

For Statement P (node SG0V10110G), leaf L6 of the closure frames, on issue #1432. Let `Z = V(I)` be an integral closed subscheme of the variety `X` of a link frame `A`, with weight subgroups `k(Z)_ℓ` of its function field (`LinkFrame.closedWeight`), and let `ν : Ỹ ⟶ Z` be a normalization with `Ỹ` integral. The closure frame lives on `Ỹ`, so its weights are the `k(Z)_ℓ` carried to `K(Ỹ)`. A normalization is an isomorphism over a dense open set `U` whose preimage is dense, so it maps the generic point of `Ỹ` to that of `Z` and is an isomorphism on the stalks there. This gives an isomorphism `K(Z) ≅ K(Ỹ)` that extends the maps of local rings. The images of the `k(Z)_ℓ` form a weight family; they are independent when `I` is invariant, and every element of `K(Ỹ)` times a nonzero element of their sum lies in their sum, as for `k(Z)`.

## Main results

* `Singularity.IsNormalization.functionFieldEquiv`: the isomorphism `K(Z) ≅ K(Ỹ)` along a normalization.
* `Singularity.LinkFrame.normalizationWeight`: the weights `k(Z)_ℓ` carried to `K(Ỹ)`.
* `Singularity.LinkFrame.iSupIndep_normalizationWeight` and `Singularity.LinkFrame.exists_mul_mem_iSup_normalizationWeight`: independence and the fraction field property.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section FunctionField

variable {Z Y : Scheme.{u}} [IsIntegral Z] [IsIntegral Y] {ν : Y ⟶ Z}

omit [IsIntegral Z] in
/-- The generic point of `Y` lies over the dense open set over which a normalization `ν` is an isomorphism. -/
theorem IsNormalization.genericPoint_mem_preimage (hν : IsNormalization ν) :
    ∃ U : Z.Opens, IsIso (ν ∣_ U) ∧ ν (genericPoint Y) ∈ U := by
  obtain ⟨U, -, hU, hiso⟩ := hν.birational
  exact ⟨U, hiso, ((genericPoint_spec Y).mem_open_set_iff (ν ⁻¹ᵁ U).isOpen).2
    (by simpa using hU.nonempty)⟩

/-- A normalization maps the generic point to the generic point. -/
theorem IsNormalization.apply_genericPoint (hν : IsNormalization ν) :
    ν (genericPoint Y) = genericPoint Z := by
  obtain ⟨U, _, hη⟩ := hν.genericPoint_mem_preimage
  have h := closure_mem_irreducibleComponents_of_isIso_restrict ν U hη (by
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
    exact (genericPoint_spec Y).def)
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at h
  exact (isGenericPoint_def.2 h).eq (genericPoint_spec Z)

omit [IsIntegral Z] in
/-- A normalization is an isomorphism on the stalks at the generic point. -/
theorem IsNormalization.isIso_stalkMap_genericPoint (hν : IsNormalization ν) :
    IsIso (ν.stalkMap (genericPoint Y)) := by
  obtain ⟨U, _, hη⟩ := hν.genericPoint_mem_preimage
  exact isIso_stalkMap_of_isIso_morphismRestrict ν U hη

/-- The isomorphism `K(Z) ≅ K(Y)` of function fields along a normalization `ν : Y ⟶ Z`. -/
noncomputable def IsNormalization.functionFieldEquiv (hν : IsNormalization ν) :
    Z.functionField ≃+* Y.functionField :=
  have := hν.isIso_stalkMap_genericPoint
  RingEquiv.ofBijective (functionFieldMap hν.apply_genericPoint)
    (bijective_functionFieldMap hν.apply_genericPoint)

/-- The isomorphism of function fields along a normalization extends the maps of local rings. -/
theorem IsNormalization.functionFieldEquiv_algebraMap (hν : IsNormalization ν) (y : Y)
    (f : Z.presheaf.stalk (ν y)) :
    hν.functionFieldEquiv (algebraMap _ Z.functionField f) =
      algebraMap _ Y.functionField ((ν.stalkMap y).hom f) :=
  functionFieldMap_algebraMap hν.apply_genericPoint y f

end FunctionField

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) (I : A.X.IdealSheafData)
  [IsIntegral I.subscheme] {Y : Scheme.{u}} [IsIntegral Y] {ν : Y ⟶ I.subscheme}
  (hν : IsNormalization ν)

/-- The weights `k(Z)_ℓ` carried to `K(Ỹ)` along a normalization `ν : Ỹ ⟶ Z`. -/
noncomputable def normalizationWeight (ℓ : Fin A.rank → ℤ) : AddSubgroup Y.functionField :=
  (A.closedWeight I ℓ).map hν.functionFieldEquiv.toAddEquiv.toAddMonoidHom

/-- An element of `K(Ỹ)` is in a carried weight when its image in `K(Z)` is in `k(Z)_ℓ`. -/
theorem mem_normalizationWeight {ℓ : Fin A.rank → ℤ} {y : Y.functionField} :
    y ∈ A.normalizationWeight I hν ℓ ↔ hν.functionFieldEquiv.symm y ∈ A.closedWeight I ℓ :=
  AddSubgroup.mem_map_equiv

/-- The carried weights form a weight family. -/
theorem isWeightFamily_normalizationWeight : IsWeightFamily (A.normalizationWeight I hν) where
  mul_mem := by
    rintro ℓ m _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, (A.isWeightFamily_closedWeight I).mul_mem ha hb,
      hν.functionFieldEquiv.map_mul a b⟩
  inv_mem := by
    rintro ℓ _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, (A.isWeightFamily_closedWeight I).inv_mem ha, map_inv₀ hν.functionFieldEquiv a⟩
  one_mem := ⟨1, (A.isWeightFamily_closedWeight I).one_mem, hν.functionFieldEquiv.map_one⟩

/-- If `Z` is torus stable, the carried weights are independent. -/
theorem iSupIndep_normalizationWeight (hI : A.IsInvariant I) :
    iSupIndep (A.normalizationWeight I hν) :=
  (A.iSupIndep_closedWeight I hI).map_orderIso
    (AddEquiv.mapAddSubgroup hν.functionFieldEquiv.toAddEquiv)

/-- Every `y ∈ K(Ỹ)` has `y s` in the sum of the carried weights for a nonzero `s` in that sum. -/
theorem exists_mul_mem_iSup_normalizationWeight (y : Y.functionField) :
    ∃ s ∈ ⨆ ℓ, A.normalizationWeight I hν ℓ, s ≠ 0 ∧ y * s ∈ ⨆ ℓ, A.normalizationWeight I hν ℓ := by
  have key : ∀ x ∈ ⨆ ℓ, A.closedWeight I ℓ,
      hν.functionFieldEquiv x ∈ ⨆ ℓ, A.normalizationWeight I hν ℓ := fun x hx =>
    (AddSubgroup.map_iSup hν.functionFieldEquiv.toAddEquiv.toAddMonoidHom _).le ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hs0, hys⟩ := A.exists_mul_mem_iSup_closedWeight I (hν.functionFieldEquiv.symm y)
  have h := key _ hys
  rw [map_mul, RingEquiv.apply_symm_apply] at h
  exact ⟨_, key s hs, (map_ne_zero _).2 hs0, h⟩

end LinkFrame

end Singularity
