/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupProduct
import Singularity.Scheme.UniversalBlowup

/-!
# Blowing up a product of ideal sheaves on an arbitrary scheme

Handbook: Volume 10, Section 6.1 (Blowups), Proposition 6.1.6 (node SG0V100605). Milestone M1,
issue #1431.

`Singularity.IsBlowup.comp` proves Proposition 6.1.6 for `Singularity.IsBlowup`, which is
Noetherian by definition. This file proves it for `Singularity.IsUniversalBlowup`, the blowup of an
arbitrary scheme with the universal property tested on all schemes. Let `p : X₁ ⟶ X` be the blowup
of `X` along `I`, and let `q : X₂ ⟶ X₁` be the blowup of `X₁` along `J 𝒪_{X₁}`. Then `q ≫ p` is the
blowup of `X` along `I J`. The proof is the proof of the book, with two facts.

* Fact (a): the inverse image of an invertible ideal under a blowup is invertible
  (`Singularity.IsUniversalBlowup.isInvertibleInverseImage_comp`). The blowup is an isomorphism off
  its centre, and the inverse image of the centre is invertible, so every point of the blowup is a
  specialization of a point off the centre. No Noetherian hypothesis is needed: this is
  `Singularity.isInvertibleInverseImage_comp_of_isIso_restrict`.
* Fact (b): if a product of ideals is invertible, so is each factor
  (`Singularity.OneBlowup.isInvertibleInverseImage_mul_iff`).

## Main results

* `Singularity.IsUniversalBlowup.comp`: Proposition 6.1.6, `Bl_{IJ} X = Bl_{J 𝒪_{X₁}} X₁`.
* `Singularity.IsUniversalBlowup.exists_iso_comp`: the same as an isomorphism over `X`.
* `Singularity.isUniversalBlowup_id`: the identity of `X` is the blowup along an invertible ideal
  sheaf `L`.
* `Singularity.IsUniversalBlowup.mul_left`: `Bl_{LK} X = Bl_K X` for an invertible `L`.
* `Singularity.IsUniversalBlowup.pow`: `Bl_{J^n} X = Bl_J X` for `n ≥ 1`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X Y Z : Scheme.{u}}

/-- **Fact (a) in the proof of Proposition 6.1.6 of Volume 10.** Let `q : Z ⟶ Y` be the blowup of
any scheme `Y` along `K`, and let `f : Y ⟶ X` be a morphism with an invertible inverse image of `I`.
Then the inverse image of `I` along `q ≫ f` is invertible. -/
theorem IsUniversalBlowup.isInvertibleInverseImage_comp {K : Y.IdealSheafData}
    {q : Z ⟶ Y} (hq : IsUniversalBlowup q K) {f : Y ⟶ X} {I : X.IdealSheafData}
    (hf : IsInvertibleInverseImage f I) : IsInvertibleInverseImage (q ≫ f) I := by
  have := hq.isIso_restrict_supportCompl
  exact isInvertibleInverseImage_comp_of_isIso_restrict hq.invertible hf

/-- **Lemma 12.2.5 of Volume 10 for any scheme.** If `f` is the blowup of `X` along `𝔡` and the
inverse image of `𝔠` under `f` is invertible, then `f` is also the blowup along the product
`𝔠 𝔡`, given as an ideal sheaf `P` whose stalks are the products of the stalks of `𝔠` and `𝔡`. -/
theorem IsUniversalBlowup.of_mul {f : Y ⟶ X} {𝔠 𝔡 P : X.IdealSheafData}
    (hf : IsUniversalBlowup f 𝔡) (hc : IsInvertibleInverseImage f 𝔠)
    (hP : ∀ x, stalkIdeal P x = stalkIdeal 𝔠 x * stalkIdeal 𝔡 x) : IsUniversalBlowup f P where
  invertible := (OneBlowup.isInvertibleInverseImage_mul_iff f hP).2 ⟨hc, hf.invertible⟩
  universal T g hg :=
    hf.universal T g ((OneBlowup.isInvertibleInverseImage_mul_iff g hP).1 hg).2

/-- **Volume 10, Proposition 6.1.6 of the handbook, for any scheme.** Let `p : Y ⟶ X` be the
blowup of `X` along `I`, and let `q : Z ⟶ Y` be the blowup of `Y` along `J 𝒪_Y`. Then `q ≫ p` is
the blowup of `X` along `I J`. -/
theorem IsUniversalBlowup.comp {p : Y ⟶ X} {q : Z ⟶ Y} {I J : X.IdealSheafData}
    (hp : IsUniversalBlowup p I) (hq : IsUniversalBlowup q (J.comap p)) :
    IsUniversalBlowup (q ≫ p) (I * J) := by
  have hP : ∀ x, stalkIdeal (I * J) x = stalkIdeal I x * stalkIdeal J x := stalkIdeal_mul I J
  refine ⟨(OneBlowup.isInvertibleInverseImage_mul_iff (q ≫ p) hP).2
    ⟨hq.isInvertibleInverseImage_comp hp.invertible,
      isInvertibleInverseImage_comap_iff.1 hq.invertible⟩, fun T g hg => ?_⟩
  obtain ⟨hgI, hgJ⟩ := (OneBlowup.isInvertibleInverseImage_mul_iff g hP).1 hg
  obtain ⟨h, hh, huniq⟩ := hp.universal T g hgI
  obtain ⟨k, hk, hkuniq⟩ := hq.universal T h
    (isInvertibleInverseImage_comap_iff.2 (by rw [hh]; exact hgJ))
  refine ⟨k, show k ≫ q ≫ p = g by rw [← Category.assoc, hk, hh],
    fun k' hk' => hkuniq k' (huniq (k' ≫ q) ?_)⟩
  show (k' ≫ q) ≫ p = g
  rw [Category.assoc]
  exact hk'

/-- **Volume 10, Proposition 6.1.6 of the handbook, as an isomorphism.** Let `f : W ⟶ X` be the
blowup of any scheme `X` along `I J`, let `p : Y ⟶ X` be the blowup along `I` and let
`q : Z ⟶ Y` be the blowup of `Y` along `J 𝒪_Y`. Then `W ≅ Z` over `X`. -/
theorem IsUniversalBlowup.exists_iso_comp {W : Scheme.{u}} {f : W ⟶ X} {p : Y ⟶ X} {q : Z ⟶ Y}
    {I J : X.IdealSheafData} (hf : IsUniversalBlowup f (I * J)) (hp : IsUniversalBlowup p I)
    (hq : IsUniversalBlowup q (J.comap p)) : ∃ e : W ≅ Z, e.hom ≫ q ≫ p = f :=
  hf.exists_iso (hp.comp hq)

/-- **The blowup along an invertible ideal sheaf is the identity** (Volume 10, Definition 6.1.1 of
the handbook, non-example). If the ideal sheaf `L` is invertible on `X`, then `𝟙 X` is the blowup
of `X` along `L`. -/
theorem isUniversalBlowup_id {L : X.IdealSheafData} (hL : IsInvertibleInverseImage (𝟙 X) L) :
    IsUniversalBlowup (𝟙 X) L :=
  ⟨hL, fun _ g _ => ⟨g, Category.comp_id g, fun h hh => by simpa using hh⟩⟩

/-- **Volume 10, Proposition 6.1.6 of the handbook, invertible factors.** Let `L` be an invertible
ideal sheaf on any scheme `X` and let `f` be the blowup of `X` along `K`. Then `f` is also the
blowup along `L K`: `Bl_{LK} X = Bl_K X`. The inverse image of `L` under `f` is invertible by fact
(a). -/
theorem IsUniversalBlowup.mul_left {f : Y ⟶ X} {L K : X.IdealSheafData}
    (hL : IsInvertibleInverseImage (𝟙 X) L) (hf : IsUniversalBlowup f K) :
    IsUniversalBlowup f (L * K) :=
  hf.of_mul (by simpa using hf.isInvertibleInverseImage_comp hL) (stalkIdeal_mul L K)

/-- **Volume 10, Proposition 6.1.6 of the handbook, powers.** The blowup of any scheme `X` along
`J` is also the blowup along `J^(n+1)`: `Bl_{J^n} X = Bl_J X` for `n ≥ 1`. -/
theorem IsUniversalBlowup.pow {p : Y ⟶ X} {J : X.IdealSheafData} (hp : IsUniversalBlowup p J)
    (n : ℕ) : IsUniversalBlowup p (J ^ (n + 1)) :=
  hp.of_mul (isInvertibleInverseImage_pow p hp.invertible n)
    fun x => by rw [pow_succ, stalkIdeal_mul]

end Singularity
