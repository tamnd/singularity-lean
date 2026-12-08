/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Noetherian
import Singularity.Algebra.Regular
import Singularity.Frames.RegularParameters
import Singularity.Scheme.StalkIdeal

/-!
# The components of an snc divisor

This file proves the part of Lemma 8.1.2(1) of Volume 10 that Corollary 22.2.3 uses: the irreducible components of a divisor with simple normal crossings, with their reduced structure, are regular. It also proves that the snc condition at a stalk moves along ring isomorphisms, which glues snc divisors from open pieces.

The proof is the one in the paragraph after Definition 8.1.1. Let `Z` be an irreducible component of the support of `D`, with generic point `η`, and let `z` be a point of `Z`. At `z` the stalk of `D` is `(x_1 ⋯ x_r)` for members `x_i` of a regular system of parameters of `R = 𝒪_{W,z}`. The prime of `R` at `η` contains the product, so it contains some `x_i`. The ideal `(x_i)` is prime, since `R / (x_i)` is regular. Its point is a generization of `η` in the support of `D`, so its closure is `Z`, as `Z` is a component. Hence the stalk at `z` of the ideal of `Z`, a radical ideal, is `(x_i)`, and the local ring of `Z` at `z` is the regular local ring `R / (x_i)`.

## Main results

* `Singularity.ker_stalkMap_subschemeι`: the local ring of the closed subscheme of an ideal sheaf `I` at a point `z` is `𝒪_{X,z}` modulo the stalk of `I`.
* `Singularity.fromSpecStalk_mem_support_iff`: the point of `X` given by a prime `q` of `𝒪_{X,z}` is in the support of `I` if and only if `q` contains the stalk of `I` at `z`.
* `Singularity.isRegularScheme_subscheme_of_isSncDivisor`: Lemma 8.1.2(1), the irreducible components of an snc divisor on a locally Noetherian scheme are regular.
* `Singularity.IsSncAt.map_ringEquiv`: the snc condition at a stalk is invariant under ring isomorphisms.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- The kernel of the map of stalks of the closed subscheme of an ideal sheaf `I` at `y` is the stalk of `I` at the image of `y`. A germ in the kernel vanishes on the preimage of an open set of `X`, so it is the germ of a section of `I` on an affine open inside that set. -/
theorem ker_stalkMap_subschemeι (I : X.IdealSheafData) (y : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap y).hom = stalkIdeal I (I.subschemeι y) := by
  refine le_antisymm (fun f hf => ?_)
    (iSup₂_le fun U hzU => Ideal.map_le_iff_le_comap.mpr fun s hs => ?_)
  · obtain ⟨U, hzU, s, rfl⟩ := X.presheaf.exists_germ_eq f
    rw [RingHom.mem_ker, Scheme.Hom.germ_stalkMap_apply] at hf
    obtain ⟨V, hyV, iU, iV, hV⟩ := I.subscheme.presheaf.germ_eq (U := I.subschemeι ⁻¹ᵁ U)
      (V := I.subschemeι ⁻¹ᵁ U) y hzU hzU _ 0 (hf.trans (map_zero _).symm)
    rw [map_zero] at hV
    obtain ⟨T, hT, hTV⟩ := I.subschemeι.isEmbedding.isInducing.isOpen_iff.mp V.2
    obtain ⟨_, ⟨U', hU', rfl⟩, hzU', hU'UT⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show I.subschemeι y ∈ (U : Set X) ∩ T from ⟨hzU, (hTV.symm ▸ hyV : y ∈ I.subschemeι ⁻¹' T)⟩)
      (U.2.inter hT)
    have hle : U' ≤ U := fun x hx => (hU'UT hx).1
    have hVle : I.subschemeι ⁻¹ᵁ U' ≤ V := fun x hx => show x ∈ V.carrier by
      rw [← hTV]
      exact (hU'UT hx).2
    rw [← X.presheaf.germ_res_apply (homOfLE hle) _ hzU']
    refine map_ideal_le_stalkIdeal I ⟨U', hU'⟩ hzU' (Ideal.mem_map_of_mem _ ?_)
    have hnat := ConcreteCategory.congr_hom (I.subschemeι.naturality (homOfLE hle).op) s
    have h0 := congrArg (I.subscheme.presheaf.map (homOfLE hVle).op) hV
    rw [map_zero, ← CommRingCat.comp_apply, ← Functor.map_comp] at h0
    rw [← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker, ← CommRingCat.comp_apply]
    refine hnat.trans ?_
    rw [CommRingCat.comp_apply]
    exact h0
  · rw [Ideal.mem_comap, RingHom.mem_ker, Scheme.Hom.germ_stalkMap_apply]
    have : I.subschemeι.app U s = 0 := by
      rw [← RingHom.mem_ker, Scheme.IdealSheafData.ker_subschemeι_app]
      exact hs
    rw [this, map_zero]

/-- The local ring of the closed subscheme of an ideal sheaf `I` at `y` is the quotient of the local ring of `X` at the image of `y` by the stalk of `I`. -/
noncomputable def stalkSubschemeEquiv (I : X.IdealSheafData) (y : I.subscheme) :
    X.presheaf.stalk (I.subschemeι y) ⧸ stalkIdeal I (I.subschemeι y) ≃+*
      I.subscheme.presheaf.stalk y :=
  (Ideal.quotEquivOfEq (ker_stalkMap_subschemeι I y).symm).trans
    (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective y))

/-- Let `q` be a prime of the local ring of `X` at `z`. The point of `X` that `q` defines is in the support of an ideal sheaf `I` if and only if `q` contains the stalk of `I` at `z`. -/
theorem fromSpecStalk_mem_support_iff (I : X.IdealSheafData) {z : X}
    (q : Spec (X.presheaf.stalk z)) :
    X.fromSpecStalk z q ∈ I.support ↔ stalkIdeal I z ≤ q.asIdeal := by
  obtain ⟨U, hzU⟩ := exists_affineOpens_mem z
  have hmem : U.2.fromSpec (Spec.map (X.presheaf.germ U.1 z hzU) q) ∈ U.1 :=
    U.2.range_fromSpec.subset ⟨_, rfl⟩
  have heq : X.fromSpecStalk z q = U.2.fromSpec (Spec.map (X.presheaf.germ U.1 z hzU) q) := by
    rw [← U.2.fromSpecStalk_eq_fromSpecStalk hzU]
    rfl
  rw [heq, Scheme.IdealSheafData.mem_support_iff_of_mem hmem, Scheme.mem_zeroLocus_iff,
    stalkIdeal_eq_map_germ I U hzU, Ideal.map_le_iff_le_comap]
  refine forall₂_congr fun s _ => ?_
  rw [← Scheme.Hom.mem_preimage, U.2.fromSpec_preimage_basicOpen, Spec.map_apply]
  exact not_not

/-- **Lemma 8.1.2(1).** Let `W` be a locally Noetherian scheme and `D` a divisor with simple normal crossings on `W`. Then every irreducible component `Z` of the support of `D`, with its reduced structure (the closed subscheme of the vanishing ideal of `Z`), is a regular scheme.

An snc divisor in the sense of `IsSncDivisor` forces `W` to be regular, so the book's hypothesis that `W` is regular is implied. The book states the lemma for `W` of finite type over a field and proves the regularity of the components in the paragraph after Definition 8.1.1 for any regular Noetherian `W`, the generality of this statement. -/
theorem isRegularScheme_subscheme_of_isSncDivisor (W : Scheme.{u}) [IsLocallyNoetherian W]
    {D : W.IdealSheafData} (hD : IsSncDivisor D) (Z : Closeds W)
    (hZ : Maximal (fun Z : Set W => IsIrreducible Z ∧ Z ⊆ D.support) (Z : Set W)) :
    IsRegularScheme (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  set I := Scheme.IdealSheafData.vanishingIdeal Z
  have hI : (I.support : Set W) = Z := Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  intro y
  set z := I.subschemeι y
  set F := W.fromSpecStalk z
  have hzZ : z ∈ (Z : Set W) := by
    rw [← hI, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨y, rfl⟩
  obtain ⟨s, hs, t, hts, hDz⟩ := hD z
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  obtain ⟨η, hη⟩ : ∃ η, closure {η} = (Z : Set W) :=
    ⟨_, (hZ.prop.1.isGenericPoint_genericPoint Z.isClosed).def⟩
  obtain ⟨qη, hqη⟩ : η ∈ Set.range F := by
    rw [Scheme.range_fromSpecStalk]
    exact specializes_iff_mem_closure.mpr (hη ▸ hzZ)
  have hηD : F qη ∈ D.support := hZ.prop.2 (by
    rw [hqη, ← hη]
    exact subset_closure (Set.mem_singleton _))
  rw [fromSpecStalk_mem_support_iff, hDz, Ideal.span_singleton_le_iff_mem] at hηD
  obtain ⟨x, hxt, hxη⟩ := (Ideal.IsPrime.prod_mem_iff_exists_mem qη.isPrime t).mp hηD
  have hxs := hts hxt
  obtain ⟨hreg, -⟩ := Algebra.quotient_span_singleton (hs.mem_maximalIdeal hxs) (hs.notMem_sq hxs)
  have := Algebra.isDomain_of_isRegularLocalRing (W.presheaf.stalk z ⧸ Ideal.span {x})
  let q : Spec (W.presheaf.stalk z) := ⟨Ideal.span {x}, (Ideal.Quotient.isDomain_iff_prime _).mp this⟩
  have hqD : F q ∈ D.support := by
    rw [fromSpecStalk_mem_support_iff, hDz, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem _ hxt)
  have hqη' : F q ⤳ F qη :=
    F.base.hom.map_specializes ((PrimeSpectrum.le_iff_specializes q qη).mp
      ((Ideal.span_singleton_le_iff_mem _).mpr hxη))
  have hZq : (Z : Set W) = closure {F q} := hZ.eq_of_subset
    ⟨isIrreducible_singleton.closure, closure_minimal (Set.singleton_subset_iff.mpr hqD)
      D.support.isClosed⟩ (by
        rw [← hη, ← hqη]
        exact specializes_iff_closure_subset.mp hqη')
  have hJ : stalkIdeal I z = Ideal.span {x} := by
    refine le_antisymm ((fromSpecStalk_mem_support_iff I q).mp ?_) ?_
    · rw [← SetLike.mem_coe, hI, hZq]
      exact subset_closure (Set.mem_singleton _)
    · rw [← (isRadical_stalkIdeal_vanishingIdeal Z z).radical, Ideal.radical_eq_sInf]
      refine le_sInf fun P ⟨hP, hPp⟩ => ?_
      have hPZ : F ⟨P, hPp⟩ ∈ (Z : Set W) := by
        rw [← hI]
        exact (fromSpecStalk_mem_support_iff I _).mpr hP
      rw [hZq, ← specializes_iff_mem_closure] at hPZ
      exact (PrimeSpectrum.le_iff_specializes q ⟨P, hPp⟩).mpr
        (F.isEmbedding.isInducing.specializes_iff.mp hPZ)
  exact IsRegularLocalRing.of_ringEquiv
    ((Ideal.quotEquivOfEq hJ.symm).trans (stalkSubschemeEquiv I y))

/-- The condition of node SG0000000V is invariant under ring isomorphisms: if `J` is generated by the product of some members of a regular system of parameters of `R`, then the same holds for the image of `J` in `T`. -/
theorem IsSncAt.map_ringEquiv {R T : Type*} [CommRing R] [CommRing T]
    [IsLocalRing R] [IsLocalRing T] (e : R ≃+* T) {J : Ideal R} (h : IsSncAt J) :
    IsSncAt (J.map e) := by
  classical
  obtain ⟨s, ⟨hs1, hs2⟩, t, hts, rfl⟩ := h
  refine ⟨s.image e, ⟨?_, ?_⟩, t.image e, Finset.image_subset_image hts, ?_⟩
  · rw [Finset.coe_image, ← Ideal.map_span, hs1, IsLocalRing.map_ringEquiv_maximalIdeal]
  · rw [Finset.card_image_of_injective _ e.injective, hs2, ringKrullDim_eq_of_ringEquiv e]
  · rw [Ideal.map_span, Set.image_singleton,
      Finset.prod_image (fun a _ b _ hab => e.injective hab), map_prod]

end Singularity
