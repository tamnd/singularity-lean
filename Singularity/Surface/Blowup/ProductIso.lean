/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupCompositeBlowup
import Singularity.Surface.Blowup.UniversalGlue

/-!
# The blowup along a product of ideals, as an isomorphism

Let `I` and `J` be ideal sheaves on a scheme `X`, let `p : X₁ ⟶ X` be the blowup along `J` and let
`q : Z ⟶ X₁` be the blowup along `I 𝒪_{X₁}`. Then `Bl_{IJ} X ≅ Z` over `X` [Stacks, Tag 080A].
This is Proposition 6.1.6 of Volume 10 of the handbook, which is `Singularity.IsBlowup.comp` in the
form "`q ≫ p` is the blowup along `J I`". This file only restates it with the uniqueness of the
blowup (`Singularity.IsBlowup.exists_iso`), so that it reads as an isomorphism with a given blowup
`w : W ⟶ X` along `I J`, and it adds the existence of `q` from Volume 4, Theorem 1.1.2
(`Singularity.exists_isBlowup`).

The second form is the one used in Example 2.5.1 of Volume 10. If `K 𝒪_{X₁} = (J 𝒪_{X₁})^d J'`,
then the blowup of `X` along `J K` is the blowup of `X₁` along `J'`
(`Singularity.IsBlowup.isBlowup_comp_of_comap_eq`, Step 4 of Proposition 6.1.7). In the example
`J = 𝔪`, `K` is the ideal `J` of the example, `d = 3` and `J' = I_Q`, so
`Bl_{𝔪 J} X ≅ Bl_{I_Q} X_1`.

## Main results

* `Singularity.IsBlowup.exists_iso_comp`: `Bl_{IJ} X ≅ Bl_{I 𝒪} (Bl_J X)` over `X`.
* `Singularity.exists_isBlowup_comp_comap`: for locally Noetherian `X` the blowup of `Bl_J X` along
  `I 𝒪` exists, and its composite with `Bl_J X ⟶ X` is the blowup along `I J`.
* `Singularity.IsBlowup.exists_iso_comp_of_comap_eq`: if `K 𝒪_{X₁} = (J 𝒪_{X₁})^d J'`, then
  `Bl_{JK} X ≅ Bl_{J'} X₁` over `X`.

## References

* [Sta] The Stacks project authors, *The Stacks project*, Tag 080A.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X X₁ Z W : Scheme.{u}}

/-- **The blowup along a product** [Stacks, Tag 080A], Proposition 6.1.6 of Volume 10 as an
isomorphism. Let `w : W ⟶ X` be the blowup along `I J`, `p : X₁ ⟶ X` the blowup along `J` and
`q : Z ⟶ X₁` the blowup along `I 𝒪_{X₁}`. Then there is an isomorphism `e : W ≅ Z` with
`e.hom ≫ q ≫ p = w`. -/
theorem IsBlowup.exists_iso_comp {I J : X.IdealSheafData} {w : W ⟶ X} {p : X₁ ⟶ X} {q : Z ⟶ X₁}
    (hw : IsBlowup w (I * J)) (hp : IsBlowup p J) (hq : IsBlowup q (I.comap p)) :
    ∃ e : W ≅ Z, e.hom ≫ q ≫ p = w :=
  hw.exists_iso (mul_comm J I ▸ hp.comp hq)

/-- **The iterated blowup exists.** Let `X` be locally Noetherian and `p : X₁ ⟶ X` the blowup along
`J`. Then the blowup `q : Z ⟶ X₁` along `I 𝒪_{X₁}` exists, and `q ≫ p` is the blowup of `X` along
`I J`. -/
theorem exists_isBlowup_comp_comap {I J : X.IdealSheafData} {p : X₁ ⟶ X} (hp : IsBlowup p J) :
    ∃ (Z : Scheme.{u}) (q : Z ⟶ X₁), IsBlowup q (I.comap p) ∧ IsBlowup (q ≫ p) (I * J) := by
  have := hp.locallyNoetherian
  obtain ⟨Z, q, hq⟩ := exists_isBlowup (I.comap p)
  exact ⟨Z, q, hq, mul_comm J I ▸ hp.comp hq⟩

/-- **The blowup along `J K` is a blowup of `X₁`.** Let `p : X₁ ⟶ X` be the blowup along `J`, let
`K` be an ideal sheaf on `X` with `K 𝒪_{X₁} = (J 𝒪_{X₁})^d J'`, let `q : Z ⟶ X₁` be the blowup along
`J'` and `w : W ⟶ X` the blowup along `J K`. Then there is an isomorphism `e : W ≅ Z` with
`e.hom ≫ q ≫ p = w`. In Example 2.5.1 of Volume 10 this is `Bl_{𝔪 J} X ≅ Bl_{I_Q} X_1`. -/
theorem IsBlowup.exists_iso_comp_of_comap_eq {J K : X.IdealSheafData} {J' : X₁.IdealSheafData}
    {d : ℕ} {w : W ⟶ X} {p : X₁ ⟶ X} {q : Z ⟶ X₁} (hw : IsBlowup w (J * K)) (hp : IsBlowup p J)
    (hK : K.comap p = J.comap p ^ d * J') (hq : IsBlowup q J') :
    ∃ e : W ≅ Z, e.hom ≫ q ≫ p = w :=
  hw.exists_iso (hp.isBlowup_comp_of_comap_eq hK hq)

end Singularity
