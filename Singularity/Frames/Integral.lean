/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Regular
import Singularity.Frames.Descent

/-!
# Descent from the normalization

This file proves Proposition 8.1.10 of Volume 10 in the form of its proof in Section 12.2: a strong resolution of the normalized blowup `X₁` of the normalization `X̃` along `π` descends to a strong resolution of `(X, B)` by one blowup.

Let `ν : X̃ ⟶ X` be the normalization, `π` the pullback of the ideal of `B`, `p : X₁ ⟶ X̃` the normalized blowup along `π`, so that the inverse image of `π` on `X₁` is invertible, and `h : W ⟶ X₁` a strong resolution of `X₁` with boundary the preimage of the support of `π`. The proof in the book has four steps.

1. The connected components of `X₁` are normal integral pairs.
2. The hypothesis resolves each of them by one blowup, and the blowup is a normalized blowup because `W` is regular.
3. The composition lemma for normalized blowups (Proposition 6.2.10) and Lemma 12.2.2 make `h ≫ p` the blowup of `X̃` along an ideal `J` whose support lies in the support of `π`.
4. Proposition 12.2.6 descends `h ≫ p` to `X`.

Lean has no normalization of a scheme, no Proj and no connected components of `X₁` as pairs, so Steps 1 to 3 enter as hypotheses: `h ≫ p` is the blowup along `J`. Step 4 is `strongResolution_of_resolution_X1`. Its hypothesis that the inverse image of `π` on `W` is invertible is proved here from the same property on `X₁`: the local rings of `W` are regular, hence domains, and `h` is injective on stalks, as a blowup of an integral scheme along a nowhere dense centre is dominant.

## Main results

* `Singularity.OneBlowup.isInvertibleInverseImage_comp`: an invertible inverse image stays invertible along a morphism that is injective on stalks into a scheme whose local rings are domains.
* `Singularity.OneBlowup.oneBlowup_of_integral`: Proposition 8.1.10.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.OneBlowup

/-- Let the inverse image of `π` under `p` be invertible, let the local rings of `W` be domains and let `h : W ⟶ X₁` be injective on stalks. Then the inverse image of `π` under `h ≫ p` is invertible. -/
theorem isInvertibleInverseImage_comp {W X₁ X' : Scheme.{u}} {h : W ⟶ X₁} {p : X₁ ⟶ X'}
    {π : X'.IdealSheafData} (hp : IsInvertibleInverseImage p π)
    (hW : ∀ w, IsDomain (W.presheaf.stalk w)) (hinj : ∀ w, Function.Injective (h.stalkMap w).hom) :
    IsInvertibleInverseImage (h ≫ p) π := fun w => by
  obtain ⟨a, ha, heq⟩ := hp (h w)
  have hne : (h.stalkMap w).hom a ≠ 0 := fun h0 =>
    zero_notMem_nonZeroDivisors ((hinj w (h0.trans (map_zero _).symm)) ▸ ha)
  refine ⟨(h.stalkMap w).hom a, mem_nonZeroDivisors_of_ne_zero hne, ?_⟩
  have e : ((h ≫ p).stalkMap w).hom = (h.stalkMap w).hom.comp (p.stalkMap (h w)).hom :=
    RingHom.ext fun x => congrArg (fun φ => φ.hom x) (Scheme.Hom.stalkMap_comp h p w)
  calc Ideal.map ((h ≫ p).stalkMap w).hom (stalkIdeal π ((h ≫ p) w))
      = Ideal.map (h.stalkMap w).hom
          (Ideal.map (p.stalkMap (h w)).hom (stalkIdeal π (p (h w)))) := by
        rw [Ideal.map_map]
        exact congrArg (fun φ => Ideal.map φ (stalkIdeal π ((h ≫ p) w))) e
    _ = _ := by rw [heq, Ideal.map_span, Set.image_singleton]

/-- Proposition 8.1.10, descent from the normalization. Let `ν : X̃ ⟶ X` be proper and surjective and `π` an ideal sheaf on `X̃` with support `ν⁻¹(B)`, and let `p : X₁ ⟶ X̃` be proper with the inverse image of `π` invertible on `X₁`. Let `h : W ⟶ X₁` be a strong resolution of `X₁` with boundary the preimage of the support of `π`: `h` is proper and injective on stalks, `W` is regular, and `E` is an snc divisor on `W` whose support is the preimage of the support of `π`. Assume that `h ≫ p` is the blowup of `X̃` along an ideal `J` whose support lies in that of `π` (Steps 1 to 3 of the proof), and let `Q`, `𝔟` and `hdesc` be as in Proposition 12.2.6. Then `h ≫ p ≫ ν` is a strong resolution of `(X, B)` by one blowup: the blowup of `X` along an ideal sheaf with the support of `B`, proper with a regular source, with the preimage of the support of `B` the support of an snc divisor. -/
theorem oneBlowup_of_integral {X X' X₁ W : Scheme.{u}} {ν : X' ⟶ X} {p : X₁ ⟶ X'}
    {h : W ⟶ X₁} [IsProper ν] [IsProper p] [IsProper h] (hν : Function.Surjective ν.base)
    {B : X.IdealSheafData} {π Q J 𝔟 : X'.IdealSheafData}
    (hπ : (π.support : Set X') = ν.base ⁻¹' B.support) {s : ℕ} (hs : 1 ≤ s)
    (hQ : ∀ x, stalkIdeal Q x = stalkIdeal π x ^ s)
    (h𝔟 : ∀ x, stalkIdeal 𝔟 x = stalkIdeal Q x * stalkIdeal J x)
    (hdesc : ∀ 𝔟' : X'.IdealSheafData, (∀ x, stalkIdeal 𝔟' x ≤ stalkIdeal Q x) →
      ∃ 𝔞 : X.IdealSheafData, (𝔞.support : Set X) = ν.base '' 𝔟'.support ∧
        ∀ {Y : Scheme.{u}} (g : Y ⟶ X'), IsBlowup g 𝔟' → IsBlowup (g ≫ ν) 𝔞)
    (hpπ : IsInvertibleInverseImage p π) (hW : IsRegularScheme W)
    (hinj : ∀ w, Function.Injective (h.stalkMap w).hom) {E : W.IdealSheafData}
    (hE : (E.support : Set W) = h.base ⁻¹' (p.base ⁻¹' π.support)) (hsnc : IsSncDivisor E)
    (hJ : (J.support : Set X') ⊆ π.support) (hg : IsBlowup (h ≫ p) J) :
    ∃ 𝔞 : X.IdealSheafData, (𝔞.support : Set X) = B.support ∧ IsBlowup ((h ≫ p) ≫ ν) 𝔞 ∧
      IsRegularScheme W ∧ IsProper ((h ≫ p) ≫ ν) ∧
        ∃ E : W.IdealSheafData, (E.support : Set W) = ((h ≫ p) ≫ ν).base ⁻¹' B.support ∧
          IsSncDivisor E := by
  have hdom : ∀ w, IsDomain (W.presheaf.stalk w) := fun w => by
    have := hW w
    exact Algebra.isDomain_of_isRegularLocalRing _
  obtain ⟨𝔞, h𝔞, hbl, hpre⟩ := strongResolution_of_resolution_X1 hν hπ hs hQ h𝔟 hdesc hJ hg
    (isInvertibleInverseImage_comp hpπ hdom hinj)
  exact ⟨𝔞, h𝔞, hbl, hW, inferInstance, E, by rw [hpre, hE]; rfl, hsnc⟩

end Singularity.OneBlowup
