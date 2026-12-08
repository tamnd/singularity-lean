/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Birational.Birational
import Singularity.Scheme.OneBlowup

/-!
# Strong resolutions of a pair

This file states Definition 8.1.3 of Volume 10, a strong resolution of a pair `(X, B)`, and proves Proposition 8.1.4, its first properties, and Corollary 8.1.6 in the form that a strong resolution of the pair `(X, Sing X)` is a resolution.

A pair is a scheme `X` with an ideal sheaf `B` whose support contains the singular locus and has empty interior. A strong resolution of the pair with center `J` is the blowup `π : W ⟶ X` along an ideal sheaf `J` with support inside the support of `B`, such that `W` is regular, `π` is proper and the preimage of the support of `B` is the support of a divisor with simple normal crossings.

## Main definitions

* `Singularity.IsStrongResolutionOfPair`: Definition 8.1.3, a strong resolution of a pair.
* `Singularity.OneBlowupInDim`: the assertion `OB_n(k)` of Definition 8.1.3.
* `Singularity.NormalOneBlowupInDim`: the hypothesis of Proposition 8.1.10, `OB_n(k)` for normal integral pairs.

## Main results

* `Singularity.IsStrongResolutionOfPair.compl_regularLocus_subset`: Proposition 8.1.4(3), the singular locus lies in the support of the center.
* `Singularity.IsStrongResolutionOfPair.dense_preimage_compl`: Proposition 8.1.4(2), the preimage of the complement of the boundary is dense.
* `Singularity.IsStrongResolutionOfPair.isIntegral`: Proposition 8.1.4(4), the blowup of an integral scheme is integral.
* `Singularity.IsStrongResolutionOfPair.birationalOver`: Proposition 8.1.4(4), `π` is birational.
* `Singularity.IsStrongResolutionOfPair.consequences`: Proposition 8.1.4.
* `Singularity.IsStrongResolutionOfPair.isStrongResolution`: a strong resolution of the pair `(X, Sing X)` is a strong resolution of `X`.
* `Singularity.IsStrongResolutionOfPair.isResolution`: Corollary 8.1.6, a strong resolution of the pair `(X, Sing X)` is a resolution.

## What is not proved

Part 1 of Proposition 8.1.4 says that `π` is projective over every affine open subset of `X`, hence proper, and an isomorphism over the complement of the support of `J`. The projectivity is Proposition 6.1.4(1), `IsBlowup.isLocallyProjective` in `Singularity/Scheme/Projective.lean`, and the isomorphism is `IsBlowup.isIso_restrict_supportCompl`. Properness is part of the definition, as in `IsStrongResolution`, since the library does not deduce it from local projectivity. Part 4 says that `π` is birational when `X` is integral. This is `birationalOver`, in the sense of Mathlib's `Scheme.BirationalOver`: a partial isomorphism between dense open subschemes of `W` and `X` that commutes with `π`. It holds as soon as the support of `B` has empty interior, with no integrality.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Singularity

variable {X W : Scheme.{u}}

/-- Definition 8.1.3, a strong resolution of a pair. Let `B` be an ideal sheaf on `X`, whose support is the boundary of the pair. The morphism `π : W ⟶ X` is a strong resolution of `(X, B)` with center `J` if:

* `π` is the blowup of `X` along `J`;
* the support of `J` lies in the support of `B`;
* `W` is regular;
* `π` is proper;
* the preimage of the support of `B` is the support of a divisor with simple normal crossings on `W`.

The book asks that `(X, B)` is a pair: the support of `B` contains the singular locus of `X` and has empty interior. The results of this file take these two conditions as hypotheses where they use them. -/
structure IsStrongResolutionOfPair (π : W ⟶ X) (J B : X.IdealSheafData) : Prop where
  isBlowup : IsBlowup π J
  support_subset : (J.support : Set X) ⊆ B.support
  regular : IsRegularScheme W
  proper : IsProper π
  snc : ∃ E : W.IdealSheafData, (E.support : Set W) = π.base ⁻¹' B.support ∧ IsSncDivisor E

namespace IsStrongResolutionOfPair

variable {π : W ⟶ X} {J B : X.IdealSheafData} [IsLocallyNoetherian X]

/-- Proposition 8.1.4(3). The singular locus of `X` lies in the support of the center `J` of a strong resolution: off the support of `J` the blowup is an isomorphism onto its image, and `W` is regular. -/
theorem compl_regularLocus_subset (h : IsStrongResolutionOfPair π J B) :
    (regularLocus X)ᶜ ⊆ J.support :=
  fun _ hx => Classical.not_not.1 fun hxJ =>
    hx (h.isBlowup.supportCompl_subset_regularLocus h.regular hxJ)

omit [IsLocallyNoetherian X] in
/-- If the support of `B` has empty interior, then the complement of the support of the center `J` is nonempty in a nonempty scheme. -/
theorem nonempty_supportCompl [Nonempty X] (h : IsStrongResolutionOfPair π J B)
    (hint : interior (B.support : Set X) = ∅) : (supportCompl J : Set X).Nonempty := by
  obtain ⟨x, hx⟩ := (interior_eq_empty_iff_dense_compl.1 hint).nonempty
  exact ⟨x, fun hxJ => hx (h.support_subset hxJ)⟩

/-- Proposition 8.1.4(2). If the support of `B` has empty interior, then the preimage of its complement is dense in `W`. The preimage `W'` of the complement `U` of the support of `J` is dense, and `π` maps `W'` homeomorphically onto the open set `U`. A nonempty open subset of `W` meets `W'` in a nonempty open set, its image in `U` is open, so it meets the dense complement of the support of `B`. -/
theorem dense_preimage_compl (h : IsStrongResolutionOfPair π J B)
    (hint : interior (B.support : Set X) = ∅) : Dense (π.base ⁻¹' (B.support : Set X)ᶜ) := by
  have := h.isBlowup.isIso_restrict_supportCompl
  set U := supportCompl J
  have hopen : IsOpenMap ((π ⁻¹ᵁ U).ι ≫ π).base := by
    rw [← morphismRestrict_ι]
    exact ((π ∣_ U) ≫ U.ι).isOpenEmbedding.isOpenMap
  refine dense_iff_inter_open.2 fun o ho hne => ?_
  obtain ⟨w, hwo, hwU⟩ :=
    dense_iff_inter_open.1 (h.isBlowup.dense_preimage_supportCompl h.regular) o ho hne
  obtain ⟨_, ⟨w', hw'o, rfl⟩, hB⟩ := dense_iff_inter_open.1
    (interior_eq_empty_iff_dense_compl.1 hint) _ (hopen _ (ho.preimage (π ⁻¹ᵁ U).ι.continuous))
    ⟨_, ⟨⟨w, hwU⟩, hwo, rfl⟩⟩
  exact ⟨_, hw'o, hB⟩

/-- Proposition 8.1.4(4). If `X` is integral and the support of `B` has empty interior, then `W` is integral. The map `π` is an isomorphism over the complement of the support of `J`, which is nonempty, and its preimage is dense. -/
theorem isIntegral [IsIntegral X] (h : IsStrongResolutionOfPair π J B)
    (hint : interior (B.support : Set X) = ∅) : IsIntegral W := by
  have := h.isBlowup.isIso_restrict_supportCompl
  exact isIntegral_of_isIso_over π _ (h.nonempty_supportCompl hint)
    (h.isBlowup.dense_preimage_supportCompl h.regular) h.regular

/-- Proposition 8.1.4(4). If the support of `B` has empty interior, then `π` is birational over `X`: it restricts to an isomorphism from the preimage of the complement `U` of the support of `J` onto `U`, the preimage is dense in `W` because `W` is regular, and `U` is dense in `X` because it contains the complement of the support of `B`. -/
theorem birationalOver (h : IsStrongResolutionOfPair π J B)
    (hint : interior (B.support : Set X) = ∅) : Scheme.BirationalOver π (𝟙 X) := by
  have := h.isBlowup.isIso_restrict_supportCompl
  have hU : Dense (supportCompl J : Set X) :=
    (interior_eq_empty_iff_dense_compl.1 hint).mono (Set.compl_subset_compl.2 h.support_subset)
  refine ⟨⟨π ⁻¹ᵁ supportCompl J, h.isBlowup.dense_preimage_supportCompl h.regular,
    supportCompl J, hU, asIso (π ∣_ supportCompl J)⟩, ?_⟩
  simp only [Scheme.PartialIso.IsOver, asIso_hom, Category.comp_id]
  exact morphismRestrict_ι π _

/-- Proposition 8.1.4, the first properties of a strong resolution of a pair `(X, B)` whose boundary has empty interior:

1. `π` is an isomorphism over the complement of the support of `J`;
2. the preimage of the complement of the support of `B` is dense in `W`;
3. the singular locus of `X` lies in the support of `J`;
4. if `X` is integral, then `W` is integral. -/
theorem consequences (h : IsStrongResolutionOfPair π J B)
    (hint : interior (B.support : Set X) = ∅) :
    IsIso (π ∣_ supportCompl J) ∧ Dense (π.base ⁻¹' (B.support : Set X)ᶜ) ∧
      (regularLocus X)ᶜ ⊆ J.support ∧ (IsIntegral X → IsIntegral W) :=
  ⟨h.isBlowup.isIso_restrict_supportCompl, h.dense_preimage_compl hint, h.compl_regularLocus_subset,
    fun _ => h.isIntegral hint⟩

/-- A strong resolution of the pair `(X, Sing X)` is a strong resolution of `X`: the support of the center is the singular locus by part 3 of Proposition 8.1.4. -/
theorem isStrongResolution (h : IsStrongResolutionOfPair π J B)
    (hB : (B.support : Set X) = (regularLocus X)ᶜ) : IsStrongResolution π J := by
  have hJ : (J.support : Set X) = (regularLocus X)ᶜ :=
    (h.support_subset.trans hB.le).antisymm h.compl_regularLocus_subset
  obtain ⟨E, hE, hsnc⟩ := h.snc
  exact ⟨h.isBlowup, hJ.le, h.regular, h.proper, E, by rw [hE, hB, hJ], hsnc⟩

/-- Corollary 8.1.6, resolution by one blowup. A strong resolution of the pair `(X, Sing X)` is a resolution of `X`. -/
theorem isResolution (h : IsStrongResolutionOfPair π J B)
    (hB : (B.support : Set X) = (regularLocus X)ᶜ) : IsResolution π :=
  (h.isStrongResolution hB).isResolution

end IsStrongResolutionOfPair

/-- The assertion `OB_n(k)` of Definition 8.1.3: every pair `(X, B)` over `k` with `dim X ≤ n` has a strong resolution. Here `X` is a variety over `k` and the pair condition says that the support of `B` contains the singular locus and has empty interior. -/
def OneBlowupInDim (n : ℕ) (k : Type u) [Field k] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f], topologicalKrullDim X ≤ n →
    ∀ B : X.IdealSheafData, (regularLocus X)ᶜ ⊆ (B.support : Set X) →
      interior (B.support : Set X) = ∅ →
        ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData), IsStrongResolutionOfPair π J B

/-- The hypothesis of Proposition 8.1.10: every pair `(Y, C)` over `k` with `Y` normal and integral and `dim Y ≤ n` has a strong resolution. Here `Y` is an integral variety over `k` whose local rings are integrally closed. -/
def NormalOneBlowupInDim (n : ℕ) (k : Type u) [Field k] : Prop :=
  ∀ (Y : Scheme.{u}) (f : Y ⟶ Spec (.of k)) [IsVariety Y f] [IsIntegral Y],
    (∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) → topologicalKrullDim Y ≤ n →
      ∀ C : Y.IdealSheafData, (regularLocus Y)ᶜ ⊆ (C.support : Set Y) →
        interior (C.support : Set Y) = ∅ →
          ∃ (W : Scheme.{u}) (π : W ⟶ Y) (J : Y.IdealSheafData), IsStrongResolutionOfPair π J C

end Singularity
