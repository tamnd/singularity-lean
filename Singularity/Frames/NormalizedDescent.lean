/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.StepRefinement
import Singularity.Frames.ComponentGlue
import Singularity.Frames.Descent
import Singularity.Frames.NormalModel
import Singularity.Reduction.StrongResolution
import Singularity.Scheme.ConductorResolution
import Singularity.Scheme.FiniteBirationalBlowup
import Singularity.Scheme.NormalizedBlowupIntegralClosureNormal
import Singularity.Scheme.Reduction

/-!
# Descent of a normalized blowup of the normalization

This file proves Proposition 12.2.6 of Volume 10 in the form of the book: the normalized blowup `W` of the normalization `X̃` of a variety `X` along an ideal `J` over the preimage of the boundary `B`, which factors through `X₁ = Bl^ν_π X̃` and is regular with an snc preimage of `B`, is the blowup of `X` along an ideal `𝔞` with support `B`, and so a strong resolution of the pair `(X, B)`.

`Singularity.OneBlowup.strongResolution_of_resolution_X1` proves the descent once `W ⟶ X̃` is an honest blowup along an ideal over the support of `π` with an invertible inverse image of `π`. Two inputs remain, and this file proves them.

1. Step 1 of the proof applies Lemma 12.2.2 on the normal scheme `X̃`, which need not be integral. This is Proposition 6.2.9(3) on a Noetherian scheme whose local rings are integrally closed domains (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isDomain`).
2. Step 2: the inverse image of `π` on `W` is invertible, since `W` factors through `X₁`, on which `π` is invertible, and `W ⟶ X̃` preserves generic points.

## Main results

* `Singularity.OneBlowup.exists_isStrongResolutionOfPair_of_isNormalizedBlowup`: Proposition 12.2.6.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- **Proposition 12.2.6 of Volume 10** (descent of a resolution of the model). Let `(X, B)` be a pair over a field `k`: `X` is a variety, the support of `B` contains the singular locus and has empty interior. Let `ν : X̃ ⟶ X` be the normalization, `π = B 𝒪_X̃` and `q : X₁ ⟶ X̃` the normalized blowup along `π`. Let `J` be an ideal sheaf on `X̃` whose support lies in that of `π`, and `g : W ⟶ X̃` the normalized blowup along `J`. Suppose `g` factors through `X₁`, `W` is regular and the preimage of the support of `π` in `W` is the support of an snc divisor. Then there is an ideal sheaf `𝔞` on `X` with support that of `B` such that `g ≫ ν` is a strong resolution of `(X, B)` with center `𝔞`.

The proof follows the book.

1. The support of `π` is the preimage of that of `B`, which is nowhere dense since `ν` preserves generic points, and so is the support of `J`. Lemma 12.2.2 on the normal Noetherian scheme `X̃` (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isDomain`) makes `g` the blowup along the integral closure `L` of a power of `J`, with the support of `J`.
2. The inverse image of `π` on `X₁` is invertible, and so is its inverse image on `W`, which has domains as local rings and maps generic points to generic points.
3. A power `π ^ s` with `s ≥ 1` lies in the conductor (`OneBlowup.exists_pow_comap_le_comap_conductorSheaf`), and `OneBlowup.strongResolution_of_resolution_X1` (Lemmas 12.2.4 and 12.2.5) gives `𝔞` with `g ≫ ν` the blowup along `𝔞`. -/
theorem OneBlowup.exists_isStrongResolutionOfPair_of_isNormalizedBlowup {k : Type u} [Field k]
    {X X' X₁ W : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety X f] {ν : X' ⟶ X}
    (hν : IsNormalization ν) {B : X.IdealSheafData} (hB : (regularLocus X)ᶜ ⊆ B.support)
    (hint : interior (B.support : Set X) = ∅) {J : X'.IdealSheafData}
    (hJ : (J.support : Set X') ⊆ (B.comap ν).support) {g : W ⟶ X'}
    (hg : IsNormalizedBlowup g J) {q : X₁ ⟶ X'} (hq : IsNormalizedBlowup q (B.comap ν))
    (h : W ⟶ X₁) (hh : h ≫ q = g) (hW : IsRegularScheme W)
    (hE : ∃ E : W.IdealSheafData,
      (E.support : Set W) = g.base ⁻¹' (B.comap ν).support ∧ IsSncDivisor E) :
    ∃ 𝔞 : X.IdealSheafData, (𝔞.support : Set X) = B.support ∧
      IsStrongResolutionOfPair (g ≫ ν) 𝔞 B := by
  have : IsNoetherian X := Reduction.isNoetherian_of_isVariety f
  have := IsVariety.reduced (f := f)
  have := IsVariety.finiteType (f := f)
  have := hν.isFinite
  have := hν.isLocallyNoetherian
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace ν
  have : IsNoetherian X' := ⟨⟩
  have hπ : ((B.comap ν).support : Set X') = ν.base ⁻¹' B.support :=
    Set.ext fun x => mem_support_comap ν B x
  have hπn : IsNowhereDense ((B.comap ν).support : Set X') := by
    rw [hπ]
    exact hν.preservesGenericPoints.isNowhereDense_preimage_of_isClosed B.support.isClosed
      (B.support.isClosed.isNowhereDense_iff.2 hint)
  -- Step 1: `g` is the blowup along the integral closure of a power of `J`.
  obtain ⟨e, -, he⟩ := hg.exists_isBlowup_integralClosurePowSheaf_of_isDomain (.of_field (ν ≫ f))
    hν.isDomain hν.isIntegrallyClosed (hπn.mono hJ)
  -- Step 2: the inverse image of `π` on `W` is invertible.
  have hgπ : IsInvertibleInverseImage g (B.comap ν) :=
    hg.preservesGenericPoints.isInvertibleInverseImage_of_comp
      (fun w => (hg.isDomain_isIntegrallyClosed w).1) hπn (hq.isInvertibleInverseImage hπn) h hh
  -- Steps 3 and 4: twist into the conductor and descend.
  obtain ⟨s, hs, hQe⟩ := exists_pow_comap_le_comap_conductorSheaf hν hB
  obtain ⟨𝔞, h𝔞, hbl, hpre⟩ := strongResolution_of_resolution_X1 hν.surjective hπ hs
    (fun x => stalkIdeal_pow _ _ x) (fun x => stalkIdeal_mul _ _ x) hQe
    (by rw [support_integralClosurePowSheaf J (Nat.succ_ne_zero e)]; exact hJ)
    (he (e + 1) (Nat.le_succ e)).1 hgπ
  obtain ⟨E, hEs, hsnc⟩ := hE
  have := hbl.isProper
  exact ⟨𝔞, h𝔞, hbl, h𝔞.le, hW, inferInstance, E, by rw [hpre, hEs], hsnc⟩

end Singularity
