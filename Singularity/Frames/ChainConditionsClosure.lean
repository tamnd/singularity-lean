/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditions
import Singularity.Frames.ClosureFrame
import Singularity.Frames.TorusExpansion

/-!
# The chain conditions on closure frames

Item PC.3c of the plan for the restated Statement P on issue #1432. A closure frame `Z` of a link frame `A` (`LinkFrame.ClosureFrame`, Definition 11.4.8 of Volume 10 of the handbook), on the normalization `Ỹ` of an invariant closed subset `Y` of `X`, has the chain conditions (`LinkFrame.ChainConditions`, PC.1) when `A` has them. Item PC.10b builds the closure frames on the normalizations of the closures of strata as instances of this structure.

## The proof

The conditions are proved one field of `ChainConditions` at a time. The torus expansion exists for every link frame (PC.2, `LinkFrame.exists_isTorusExpansion`). For the group law field, let `η` be the generic point of `Ỹ` and `ξ` its image in `X`. A flow of `Z` is induced by a flow `θ` of `A`, a coaction of `X + Y + c X Y` with `c` regular at every point of `X`.

* The map `𝒪_{X,ξ} → K(Ỹ)` is onto (`LinkFrame.ClosureFrame.stalkMap_genericPoint_surjective`), and the flow of `Z` at the image of a germ `g ∈ 𝒪_{X,ξ}` has as coefficients the images of the coefficients of `θ(g)`, which lie in `𝒪_{X,ξ}` (a field of the closure frame).
* Let `a ∈ 𝒪_{X,ξ}` be the germ of `c`. The coaction identity for `θ` at `g` holds in `K(X)` between images of elements of `𝒪_{X,ξ}`, and `𝒪_{X,ξ}` injects into `K(X)`, so it holds in `𝒪_{X,ξ}`. Its image in `K(Ỹ)` is the coaction identity for the flow of `Z` with the constant `c_Z`, the image of `a`.
* The constant `c_Z` is regular at every point `z` of `Ỹ`: the germ `a'` of `c` at the image of `z` specializes to `a`, and the maps of stalks commute with specialization, so `c_Z` is the image of the germ of `a'` at `z`.

## Main results

* `LinkFrame.algebraMap_stalkSpecializes`: the map of a stalk to the function field factors through specialization.
* `LinkFrame.ClosureFrame.exists_germMap_eq`: every rational function of `Ỹ` is the image of a germ at `ξ` (`LinkFrame.ClosureFrame.germMap`).
* `LinkFrame.ClosureFrame.isRegularRatAt_germMap`: the image of the germ at `ξ` of a function regular on `X` is regular on `Ỹ`.
* `LinkFrame.ClosureFrame.isGroupLawCoaction_flow`: the flows of `Z` are coactions of the laws carried from `A`.
* `LinkFrame.ClosureFrame.chainConditions`: a closure frame of a frame with the chain conditions has the chain conditions.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

/-- The coefficients of the powers of `X + Y + c X Y` are carried along a ring map. -/
theorem coeff_groupLaw_map {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (a : R) (m : ℕ)
    (d : Fin 2 →₀ ℕ) :
    ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C (ψ a) * MvPolynomial.X 0 *
        MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ^ m).coeff d =
      ψ (((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 *
        MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ m).coeff d) := by
  rw [← MvPolynomial.coeff_map]
  congr 1
  simp

/-- On an irreducible scheme, the map of the stalk at `y` to the function field is the map of the stalk at `x` after specialization from `y` to `x`. -/
theorem algebraMap_stalkSpecializes {X : Scheme.{u}} [IrreducibleSpace X] {x y : X} (h : x ⤳ y)
    (t : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk x) X.functionField ((X.presheaf.stalkSpecializes h).hom t) =
      algebraMap (X.presheaf.stalk y) X.functionField t := by
  change (X.presheaf.stalkSpecializes _).hom ((X.presheaf.stalkSpecializes h).hom t) =
    (X.presheaf.stalkSpecializes _).hom t
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, TopCat.Presheaf.stalkSpecializes_comp]

/-- Specialization from a point to itself is the identity on the stalk. -/
theorem stalkSpecializes_refl_apply {X : Scheme.{u}} (x : X) (t : X.presheaf.stalk x) :
    (X.presheaf.stalkSpecializes (specializes_refl x)).hom t = t := by
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

namespace ClosureFrame

variable (C : A.ClosureFrame)

/-- The map `𝒪_{X,y} → K(Ỹ)` for a point `z` of `Ỹ` over `y ∈ X`: the map of stalks followed by the map to the function field. -/
noncomputable def germMap (z : C.frame.X) :
    A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z) →+* C.frame.X.functionField :=
  (algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField).comp
    ((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom

theorem germMap_apply (z : C.frame.X) (g : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)) :
    C.germMap z g = algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField
      (((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom g) :=
  rfl

/-- Every rational function of `Ỹ` is the image of a germ of `X` at the image `ξ` of the generic point of `Ỹ`. -/
theorem exists_germMap_eq (F : C.frame.X.functionField) :
    ∃ g, C.germMap (genericPoint C.frame.X) g = F := by
  obtain ⟨g, hg⟩ := C.stalkMap_genericPoint_surjective F
  exact ⟨g, (stalkSpecializes_refl_apply _ _).trans hg⟩

/-- Let `c` be a rational function of `X` regular at every point, with germ `a` at the image `ξ` of the generic point of `Ỹ`. The image of `a` in `K(Ỹ)` is regular at every point `z` of `Ỹ`: it is the image of the germ of `c` at the image of `z`. -/
theorem isRegularRatAt_germMap {c : A.X.functionField} (hc : ∀ x, A.IsRegularRatAt x c)
    (a : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X)))
    (ha : algebraMap _ A.X.functionField a = c) (z : C.frame.X) :
    C.frame.IsRegularRatAt z (C.germMap (genericPoint C.frame.X) a) := by
  obtain ⟨a', ha'⟩ := hc ((C.ν ≫ C.ideal.subschemeι) z)
  have hz : genericPoint C.frame.X ⤳ z := (genericPoint_spec C.frame.X).specializes trivial
  have key := Scheme.Hom.stalkSpecializes_stalkMap_apply (C.ν ≫ C.ideal.subschemeι)
    (genericPoint C.frame.X) z hz a'
  rw [IsFractionRing.injective (A.X.presheaf.stalk _) A.X.functionField
    ((algebraMap_stalkSpecializes _ a').trans (ha'.trans ha.symm))] at key
  exact ⟨((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom a',
    key.symm.trans (stalkSpecializes_refl_apply _ _).symm⟩

/-- **The flows of a closure frame are coactions.** Let the flow `θ_{i'}` of `A` that induces the flow `i` of `Z` be a coaction of `X + Y + c X Y`, and let `a` be a germ of `c` at the image `ξ` of the generic point of `Ỹ`. Then the flow `i` of `Z` is a coaction of `X + Y + c_Z X Y`, with `c_Z` the image of `a` in `K(Ỹ)`. -/
theorem isGroupLawCoaction_flow (i : Fin C.frame.chainLength) {c : A.X.functionField}
    (hθ : IsGroupLawCoaction (A.flow (C.flowIndex i)) c)
    (a : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X)))
    (ha : algebraMap _ A.X.functionField a = c) :
    IsGroupLawCoaction (C.frame.flow i) (C.germMap (genericPoint C.frame.X) a) := by
  subst ha
  intro F p q
  obtain ⟨g, rfl⟩ := C.exists_germMap_eq F
  simp only [germMap_apply]
  obtain ⟨hq, hq1, hq2⟩ := C.flow_stalkMap i _ g q
  obtain ⟨h', h'1, h'2⟩ := C.flow_stalkMap i _ hq p
  choose hm hm1 hm2 using C.flow_stalkMap i _ g
  have hR : algebraMap _ A.X.functionField h' = algebraMap _ A.X.functionField
      (∑ m ∈ Finset.range (p + q + 1), hm m *
        ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 *
          MvPolynomial.X 1 : MvPolynomial (Fin 2) _) ^ m).coeff
          (Finsupp.single 0 p + Finsupp.single 1 q)) := by
    rw [← h'1, ← hq1, hθ, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hm1, coeff_groupLaw_map]
  rw [hq2, h'2, IsFractionRing.injective _ A.X.functionField hR, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_mul, hm2, coeff_groupLaw_map, coeff_groupLaw_map]

/-- **The chain conditions on closure frames.** A closure frame `Z` of a frame `A` with the chain conditions has the chain conditions. The torus expansion exists for every link frame (PC.2). The flow `i` of `Z` is a coaction of the law `X + Y + c_Z X Y`, where `c_Z` is the image in `K(Ỹ)` of the germ of the constant `c` of the flow `θ_{i'}` of `A` at the image of the generic point of `Ỹ`. -/
theorem chainConditions (hA : A.ChainConditions) : C.frame.ChainConditions := by
  refine ⟨C.frame.exists_isTorusExpansion, fun i => ?_⟩
  obtain ⟨c, hc, hθ⟩ := hA.groupLaw (C.flowIndex i)
  obtain ⟨a, ha⟩ := hc ((C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X))
  exact ⟨_, C.isRegularRatAt_germMap hc a ha, C.isGroupLawCoaction_flow i hθ a ha⟩

end ClosureFrame

end LinkFrame

end Singularity
