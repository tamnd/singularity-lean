/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.NormalizationWeight
import Singularity.Frames.FrameSliceStable
import Singularity.Frames.InvariantGraded

/-!
# Homogeneous germs on the normalization of a closed subset

For Statement P (node SG0V10110G), leaf L6 of the closure frames, on issue #1432. Let `Z = V(I)` be an integral closed subscheme of the variety `X` of a link frame `A`, with image `ξ` of its generic point, and let `ν : Ỹ ⟶ Z` be a normalization. The graded charts of the closure frame on `Ỹ` are built from the charts `U_x` of `A` at the points `x` of `Z`. For that we need: if a section `a` of `U_x` has image in `K_ℓ`, then its germ, read in `K(Ỹ)` through `Ỹ ⟶ Z ⟶ X`, lies in the carried weight `k(Z)_ℓ` (`LinkFrame.normalizationWeight`).

The weight `k(Z)_ℓ` is defined with the sections of the chart `U_ξ`, not of `U_x`. The point `ξ` specializes to `x`, so it lies in `U_x`, and the germ of `a` at `ξ` is a fraction `c / d` of sections of `U_ξ` with `d` outside the prime `P` of `Z ∩ U_ξ`. The sections `b` of `U_ξ` with `σ(a) σ(b)` in the image of `U_ξ` form a graded subgroup (`isGradedBy_inf_comap`) that contains `d`. As `d ∉ P`, not all of its homogeneous elements lie in `P`: there is one, `b ∉ P`, of weight `μ` say, and then `σ(a) σ(b) = σ(c')` with `σ(c')` of weight `ℓ + μ`. So the image of `a` in `k(Z)` is `ρ(c') / ρ(b)`, which lies in `k(Z)_ℓ`. The rest is moving germs along `Ỹ ⟶ Z ⟶ X` and the isomorphism `K(Z) ≅ K(Ỹ)`.

## Main results

* `Singularity.LinkFrame.germ_mem_closedWeight`: the image in `k(Z)` of a section of `U_x` of weight `ℓ`, for `x` in `Z`, lies in `k(Z)_ℓ`.
* `Singularity.LinkFrame.hcompat_normalizationWeight`: the same for the germ at a point of `Ỹ`, read in `K(Ỹ)`, and the carried weight.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) (I : A.X.IdealSheafData)
  [IsIntegral I.subscheme]

/-- Let `ξ ∈ U_x`. If a section `a` of `U_x` has image in `K_ℓ`, then its germ at `ξ` has image in `k(Z)_ℓ`. -/
theorem germ_closedPoint_mem_closedWeight {x : A.X}
    (hξ : A.closedPoint I ∈ (A.stableOpen x : A.X.Opens)) {ℓ : Fin A.rank → ℤ}
    {a : Γ(A.X, A.stableOpen x)}
    (ha : sectionsToFunctionField _ x (A.mem_stableOpen x) a ∈ A.weight ℓ) :
    (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom
      (A.X.presheaf.germ _ _ hξ a) ∈ A.closedWeight I ℓ := by
  have hξξ := A.mem_stableOpen (A.closedPoint I)
  let _ : Algebra Γ(A.X, A.stableOpen (A.closedPoint I)) (A.X.presheaf.stalk (A.closedPoint I)) :=
    TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨_, hξξ⟩
  have : IsLocalization.AtPrime (A.X.presheaf.stalk (A.closedPoint I))
      ((A.stableOpen (A.closedPoint I)).2.primeIdealOf ⟨_, hξξ⟩).asIdeal :=
    (A.stableOpen (A.closedPoint I)).2.isLocalization_stalk ⟨_, hξξ⟩
  rw [sectionsToFunctionField_eq_of_mem _ (A.mem_stableOpen x) hξ] at ha
  set s := sectionsToFunctionField _ (A.closedPoint I) hξ a
  -- the germ of `a` at `ξ` is a fraction `c / d` of sections of `U_ξ` with `d ∉ P`
  obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective
    ((A.stableOpen (A.closedPoint I)).2.primeIdealOf ⟨_, hξξ⟩).asIdeal.primeCompl
    (A.X.presheaf.germ _ _ hξ a)
  have hsd : A.closedSections I c = s * A.closedSections I d := by
    have h0 : A.X.presheaf.germ _ _ hξ a * algebraMap _ _ d.1 = algebraMap _ _ c := by
      rw [← hcd]
      exact IsLocalization.mk'_spec _ c d
    have h := congrArg (algebraMap (A.X.presheaf.stalk (A.closedPoint I)) A.X.functionField) h0
    rw [map_mul] at h
    exact h.symm
  have hd0 : A.closedRestrict I d ≠ 0 :=
    ((IsLocalization.map_units (A.X.presheaf.stalk (A.closedPoint I)) d).map
      (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom).ne_zero
  -- the sections `b` with `σ(a) σ(b)` in the image of `U_ξ` form a graded subgroup
  let R := (A.closedSections I).range.toAddSubgroup
  let G := R ⊓ R.comap (AddMonoidHom.mulLeft s)
  let Q := (I.ideal (A.stableOpen (A.closedPoint I))).toAddSubgroup.map
    (A.closedSections I).toAddMonoidHom
  have hG : G = ⨆ μ, G ⊓ A.weight μ :=
    isGradedBy_inf_comap A.independent (A.graded (A.closedPoint I)) (A.graded (A.closedPoint I))
      (AddMonoidHom.mulLeft s)
      (ℓ + ·) (add_right_injective ℓ) fun _ _ hy => A.isWeightFamily.mul_mem ha hy
  have hdG : A.closedSections I d ∈ G := ⟨⟨d, rfl⟩, c, hsd⟩
  have hQ {b} (hb : A.closedSections I b ∈ Q) : A.closedRestrict I b = 0 := by
    obtain ⟨w, hw, hwb⟩ := AddSubgroup.mem_map.1 hb
    obtain rfl := A.closedSections_injective I (show A.closedSections I w = _ from hwb)
    exact (A.closedRestrict_eq_zero_iff I).2 hw
  -- so it has a homogeneous element outside `P`
  obtain ⟨μ, t, ⟨⟨htR, htS⟩, htμ⟩, htQ⟩ : ∃ μ, ∃ t ∈ G ⊓ A.weight μ, t ∉ Q := by
    by_contra h
    push Not at h
    have hle : (⨆ μ, G ⊓ A.weight μ) ≤ Q := iSup_le fun μ t ht => h μ t ht
    rw [← hG] at hle
    exact hd0 (hQ (hle hdG))
  obtain ⟨b, rfl⟩ : ∃ b, A.closedSections I b = t := htR
  obtain ⟨c', hc'⟩ : ∃ c', A.closedSections I c' = s * A.closedSections I b := htS
  have hgb : A.X.presheaf.germ _ _ hξ a * A.X.presheaf.germ _ _ hξξ b =
      A.X.presheaf.germ _ _ hξξ c' :=
    IsFractionRing.injective (A.X.presheaf.stalk (A.closedPoint I)) A.X.functionField
      (by rw [map_mul]; exact hc'.symm)
  refine ⟨μ, c', b, ?_, htμ, fun h => htQ ?_, ?_⟩
  · rw [hc']
    exact A.isWeightFamily.mul_mem ha htμ
  · exact ⟨b, (A.closedRestrict_eq_zero_iff I).1 h, rfl⟩
  · show _ * (I.subschemeι.stalkMap _).hom (A.X.presheaf.germ _ _ hξξ b) =
      (I.subschemeι.stalkMap _).hom (A.X.presheaf.germ _ _ hξξ c')
    rw [← map_mul, hgb]

/-- Let `w` be a point of `Z` with image `x` in `X`. If a section `a` of `U_x` has image in `K_ℓ`, then its germ at `w`, read in `k(Z)`, lies in `k(Z)_ℓ`. -/
theorem germ_mem_closedWeight (w : I.subscheme) {ℓ : Fin A.rank → ℤ}
    {a : Γ(A.X, A.stableOpen (I.subschemeι w))}
    (ha : sectionsToFunctionField _ _ (A.mem_stableOpen _) a ∈ A.weight ℓ) :
    algebraMap _ I.subscheme.functionField ((I.subschemeι.stalkMap w).hom
      (A.X.presheaf.germ _ _ (A.mem_stableOpen _) a)) ∈ A.closedWeight I ℓ := by
  have hw := genericPoint_specializes w
  have hw' := hw.map I.subschemeι.continuous
  have hξ : A.closedPoint I ∈ (A.stableOpen (I.subschemeι w) : A.X.Opens) :=
    hw'.mem_open (A.stableOpen _ : A.X.Opens).isOpen (A.mem_stableOpen _)
  have h := A.germ_closedPoint_mem_closedWeight I hξ ha
  have h1 := TopCat.Presheaf.germ_stalkSpecializes_apply A.X.presheaf
    (A.mem_stableOpen (I.subschemeι w)) hw' a
  have h2 := I.subschemeι.stalkSpecializes_stalkMap_apply _ _ hw
    (A.X.presheaf.germ _ _ (A.mem_stableOpen (I.subschemeι w)) a)
  have e : (I.subschemeι.stalkMap (genericPoint I.subscheme)).hom (A.X.presheaf.germ _ _ hξ a) =
      algebraMap _ I.subscheme.functionField ((I.subschemeι.stalkMap w).hom
        (A.X.presheaf.germ _ _ (A.mem_stableOpen _) a)) := by
    rw [← h1]
    exact h2
  rw [e] at h
  exact h

variable {Y : Scheme.{u}} [IsIntegral Y] {ν : Y ⟶ I.subscheme} (hν : IsNormalization ν)

/-- Let `ν : Ỹ ⟶ Z` be a normalization and `z` a point of `Ỹ` with image `x` in `X`. If a section `a` of `U_x` has image in `K_ℓ`, then its germ at `z`, read in `K(Ỹ)`, lies in the carried weight `k(Z)_ℓ`. -/
theorem hcompat_normalizationWeight (z : Y) (ℓ : Fin A.rank → ℤ)
    (a : Γ(A.X, A.stableOpen ((ν ≫ I.subschemeι) z)))
    (ha : sectionsToFunctionField _ ((ν ≫ I.subschemeι) z) (A.mem_stableOpen _) a ∈
      A.weight ℓ) :
    algebraMap (Y.presheaf.stalk z) Y.functionField (((ν ≫ I.subschemeι).stalkMap z).hom
      (A.X.presheaf.germ _ ((ν ≫ I.subschemeι) z) (A.mem_stableOpen _) a)) ∈
        A.normalizationWeight I hν ℓ := by
  have e (t) : ((ν ≫ I.subschemeι).stalkMap z).hom t =
      (ν.stalkMap z).hom ((I.subschemeι.stalkMap (ν z)).hom t) := by
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  rw [A.mem_normalizationWeight, e, ← hν.functionFieldEquiv_algebraMap,
    RingEquiv.symm_apply_apply]
  exact A.germ_mem_closedWeight I (ν z) ha

end LinkFrame

end Singularity
