/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrameCharts
import Singularity.Frames.CodimWitnessMap
import Singularity.Frames.RestrictOpen

/-!
# Witness maps of restrictions and of frames on normalized blowups

This file is part of item PC.9 of Statement P on issue #1432. A frame carried along an isomorphism of function fields has a witness map from the original frame at every point: the restriction `A|W` to a torus stable open set `W`, and the frame `A_Y` on a normalized blowup `f : Y ⟶ X` along a stable ideal.

## The proof

Both frames have the same rank, chain and radii as `A`, with the grading and the chain carried along the isomorphism `e` of function fields. The map of stalks is the stalk map of the inclusion or of `f`, `e` extends it, the torus and the chain embed by the identity, and the boundary is the inverse image of the boundary of `A`.

## Main results

* `LinkFrame.StableOpen.witnessMap`: the witness map from `A` at `W.U.ι z` to `A|W` at `z`.
* `LinkFrame.blowupFrame_witnessMap`: the witness map from `A` at `f y` to `A_Y` at `y`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- `extend id ℓ 0 = ℓ`. -/
private theorem extend_refl {r : ℕ} (ℓ : Fin r → ℤ) :
    Function.extend (Function.Embedding.refl (Fin r)) ℓ 0 = ℓ :=
  funext fun j => (Function.Embedding.refl _).injective.extend_apply ℓ 0 j

/-- **The witness map of a restriction.** For a torus stable open set `W` and a point `z` of `U`, the stalk map of the inclusion and the isomorphism `e : K(X) ≅ K(U)` give a witness map from `A` at `W.U.ι z` to `A|W` at `z`. -/
noncomputable def StableOpen.witnessMap (W : A.StableOpen) (z : W.U.toScheme) :
    A.WitnessMap (A.restrictOpen W) (W.U.ι z) z where
  φ := (W.U.ι.stalkMap z).hom
  isLocalHom := (inferInstance : IsLocalHom (W.U.ι.stalkMap z).hom)
  ι := (W.fieldEquiv : A.X.functionField →+* W.U.toScheme.functionField)
  ι_algebraMap g := W.fieldEquiv_algebraMap z g
  eT := Function.Embedding.refl _
  weight_map ℓ g hg :=
    (congrArg (fun m => W.fieldEquiv g ∈ (A.restrictOpen W).weight m) (extend_refl ℓ)).mpr
      ⟨g, hg, rfl⟩
  eC := RelEmbedding.refl _
  flow_map i g := liftSeries_apply W.fieldEquiv (A.flow i) g
  flow_fix j hj := absurd ⟨j, rfl⟩ hj
  dom_map _ := inDom_preimage rfl
  radius_eq _ := rfl
  boundary_map := stalkIdeal_comap A.boundary W.U.ι z

variable {J : A.X.IdealSheafData} {Y : Scheme.{u}} {f : Y ⟶ A.X} [IsIntegral Y]

/-- **The witness map of the frame on a normalized blowup.** Let every flow of `A` be integral, `J` a stable ideal and `f : Y ⟶ X` the normalized blowup along `J`. For a point `y` of `Y`, the stalk map of `f` and the isomorphism `e : K(X) ≅ K(Y)` give a witness map from `A` at `f y` to `A_Y` at `y`. -/
noncomputable def blowupFrame_witnessMap (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (y : Y) :
    A.WitnessMap (A.blowupFrame hint hJ hf) (f y) y where
  φ := (f.stalkMap y).hom
  isLocalHom := (inferInstance : IsLocalHom (f.stalkMap y).hom)
  ι := (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)
  ι_algebraMap g := blowupFieldEquiv_algebraMap hJ hf y g
  eT := Function.Embedding.refl _
  weight_map ℓ g hg :=
    (congrArg (fun m => blowupFieldEquiv hJ hf g ∈ (A.blowupFrame hint hJ hf).weight m)
      (extend_refl ℓ)).mpr ⟨g, hg, rfl⟩
  eC := RelEmbedding.refl _
  flow_map i g := liftSeries_apply (blowupFieldEquiv hJ hf) (A.flow i) g
  flow_fix j hj := absurd ⟨j, rfl⟩ hj
  dom_map _ := inDom_preimage rfl
  radius_eq _ := rfl
  boundary_map := stalkIdeal_comap A.boundary f y

end LinkFrame

end Singularity
