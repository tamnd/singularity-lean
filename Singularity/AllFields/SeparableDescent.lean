/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Singularity.AllFields.ResolutionOver
import Singularity.AllFields.SeparablyPlaced

/-!
# Fields of definition and separable descent of resolutions

Proposition 23.1.3 and Theorem 23.1.4 of Volume 10 of the handbook. A scheme of finite type over a field `K` is defined over every subfield that contains finitely many coefficients, and a strong resolution over a subfield `K₀` over which `K` is separable gives a strong resolution over `K` by base change.

## Main definitions

* `specOfSubfield E`: the morphism `Spec K ⟶ Spec E` of the inclusion of a subfield `E` of `K`. The base change of a scheme `X₀` over `E` to `K` is the pullback `X₀ ×_E K` along it.
* `ExistsModelOverSubfield`: Proposition 23.1.3, fields of definition.
* `StrongResolutionBaseChangeOfSeparable p`: Theorem 23.1.4, separable descent of resolutions.

## Why these are named hypotheses

The book proves Proposition 23.1.3 from the limit theorem for schemes of finite presentation [Stacks, Tag 01ZM], fpqc descent of separatedness [Stacks, Tag 02KU] and the invariance of dimension under field extension [Stacks, Tag 00P3]. It proves Theorem 23.1.4 from the regularity of separable field extensions [Stacks, Tags 07EQ, 0381 and 0382], the ascent and descent of regularity along flat local maps [Mat, Theorem 23.7], the dimension formula [Mat, Theorem 15.1], the reducedness of separable base change [Stacks, Tag 030U] and flat base change of blowups [Stacks, Tag 0805]. The library and Mathlib have none of these for schemes, so both results are named hypotheses with the statements of the book.

## The choices

A scheme of finite type over a field is a morphism that is locally of finite type and quasi-compact. A base change `X = X₀ ×_{K₀} K` is a pullback square (`IsPullback`), so the statements do not depend on the choice of the fibre product, and an isomorphism `X_E ×_E K ≅ X` over `K` is the same as a pullback square with corner `X`. The ideal `J₀ 𝒪_X` of Theorem 23.1.4 is the inverse image `J₀.comap q` of Mathlib, the ideal of the closed subscheme `q⁻¹(V(J₀))`, and the blowup `W₀ ×_{K₀} K ⟶ X` is the base change `W₀ ×_{X₀} X ⟶ X` of `π₀` along `q`.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

/-- The morphism `Spec K ⟶ Spec E` of the inclusion of a subfield `E` of `K`. -/
noncomputable def specOfSubfield {K : Type u} [Field K] (E : Subfield K) :
    Spec (.of K) ⟶ Spec (.of E) :=
  Spec.map (CommRingCat.ofHom (algebraMap E K))

/-- **Fields of definition** (Proposition 23.1.3), a named hypothesis. Let `X` be a reduced separated scheme of finite type over a field `K`. There is a finite set `S ⊆ K` such that for every subfield `E ⊇ S` there is a scheme `X_E` of finite type over `E` with `X_E ×_E K ≅ X` over `K`. Every scheme `X_E` of finite type over a subfield `E` with `X_E ×_E K ≅ X` over `K` is reduced and separated, and `dim X_E = dim X`. -/
def ExistsModelOverSubfield : Prop :=
  ∀ (K : Type u) [Field K] (X : Scheme.{u}) (f : X ⟶ Spec (.of K)) [IsVariety X f],
    (∃ S : Finset K, ∀ E : Subfield K, (S : Set K) ⊆ E →
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of E)) (q : X ⟶ X₀),
        LocallyOfFiniteType f₀ ∧ QuasiCompact f₀ ∧ IsPullback q f f₀ (specOfSubfield E)) ∧
    ∀ (E : Subfield K) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of E)) (q : X ⟶ X₀),
      LocallyOfFiniteType f₀ → QuasiCompact f₀ → IsPullback q f f₀ (specOfSubfield E) →
        IsVariety X₀ f₀ ∧ topologicalKrullDim X₀ = topologicalKrullDim X

/-- **Separable descent of resolutions** (Theorem 23.1.4), a named hypothesis. Let `K₀ ⊆ K` be fields of characteristic `p` with `K / K₀` separable, let `X₀` be a reduced separated scheme of finite type over `K₀`, let `X = X₀ ×_{K₀} K` and let `q : X ⟶ X₀` be the projection.

1. `X` is reduced, separated and of finite type over `K`, `dim X = dim X₀`, and `Sing X = q⁻¹(Sing X₀)`.
2. If `J₀` is a strong resolution of `X₀` with blowup `π₀ : W₀ ⟶ X₀`, then `J = J₀ 𝒪_X` is a strong resolution of `X`, with blowup the base change `W₀ ×_{X₀} X ⟶ X` of `π₀`.

The field `K₀` need not be finitely generated, and `K / K₀` need not be algebraic. -/
def StrongResolutionBaseChangeOfSeparable (p : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] (K₀ : Subfield K), IsSeparablyPlaced p K₀ →
    ∀ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of K₀)) [IsVariety X₀ f₀] (X : Scheme.{u})
      (f : X ⟶ Spec (.of K)) (q : X ⟶ X₀), IsPullback q f f₀ (specOfSubfield K₀) →
        IsVariety X f ∧ topologicalKrullDim X = topologicalKrullDim X₀ ∧
        (regularLocus X)ᶜ = q.base ⁻¹' (regularLocus X₀)ᶜ ∧
        ∀ (W₀ : Scheme.{u}) (π₀ : W₀ ⟶ X₀) (J₀ : X₀.IdealSheafData), IsStrongResolution π₀ J₀ →
          ∀ (W : Scheme.{u}) (π : W ⟶ X) (q' : W ⟶ W₀), IsPullback q' π π₀ q →
            IsStrongResolution π (J₀.comap q)

end Singularity
