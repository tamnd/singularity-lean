/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.TaylorSheaf
import Singularity.Control.ValueTransfer
import Singularity.Reduction.Snc
import Singularity.Scheme.BlowupProduct
import Singularity.Surface.Blowup.UniversalGlue

/-!
# Blowups over the pieces of a disjoint union

The normalization `X̃` of a variety `X` is the disjoint union of the normalizations of the irreducible components of `X`. The proofs of Theorem 12.3.1 and of Proposition 8.1.10 of Volume 10 resolve each piece by one blowup and glue. This file proves the gluing: ideal sheaves on finitely many disjoint open and closed pieces glue, and so do blowups along them, together with the regularity of the source, the invertibility of an inverse image and snc divisors.

## Main results

* `Singularity.exists_comap_eq_of_isOpenImmersion`: ideal sheaves on finitely many disjoint open and closed pieces glue.
* `Singularity.isInvertibleInverseImage_of_cover`: invertibility of an inverse image is local on the source.
* `Singularity.IsBlowup.isBlowupOver_comp`: the blowup of an open subscheme is the blowup over that open set.
* `Singularity.exists_isBlowup_sigma`: blowups of the pieces of a finite disjoint union glue to a blowup of the union.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open Scheme.IdealSheafData
open Singularity.Reduction

universe u

namespace Singularity

variable {T : Scheme.{u}} {σ : Type*} {U : σ → Scheme.{u}}

/-- The inverse image along an open immersion of a finite infimum of ideal sheaves is the infimum of the inverse images. -/
theorem comap_iInf_of_isOpenImmersion [Finite σ] {V : Scheme.{u}} (φ : V ⟶ T)
    [IsOpenImmersion φ] (K : σ → T.IdealSheafData) :
    (⨅ i, K i).comap φ = ⨅ i, (K i).comap φ := by
  ext W : 2
  simp only [ideal_comap_of_isOpenImmersion, ideal_iInf, iInf_apply, Ideal.comap_iInf]

/-- Ideal sheaves on finitely many disjoint open and closed pieces glue. Let `φ i : U i ⟶ T` be open immersions with closed and pairwise disjoint images, and `L i` an ideal sheaf on `U i` for every `i`. Then there is an ideal sheaf `J` on `T` whose inverse image on `U i` is `L i` for every `i`: the infimum of the push-forwards of the `L i`. -/
theorem exists_comap_eq_of_isOpenImmersion [Finite σ] (φ : ∀ i, U i ⟶ T)
    [∀ i, IsOpenImmersion (φ i)] (hc : ∀ i, IsClosed (Set.range (φ i)))
    (hd : ∀ i j (x : U i) (y : U j), φ i x = φ j y → i = j) (L : ∀ i, (U i).IdealSheafData) :
    ∃ J : T.IdealSheafData, ∀ i, J.comap (φ i) = L i := by
  have : ∀ i, QuasiCompact (φ i) := fun i =>
    ⟨fun _ _ hK => (φ i).isOpenEmbedding.isInducing.isCompact_preimage (hc i) hK⟩
  refine ⟨⨅ j, (L j).map (φ j), fun i => ?_⟩
  rw [comap_iInf_of_isOpenImmersion]
  refine le_antisymm ((iInf_le _ i).trans (comap_map_of_isOpenImmersion (φ i) (L i)).le)
    (le_iInf fun j => ?_)
  by_cases hij : j = i
  · subst hij
    exact (comap_map_of_isOpenImmersion (φ j) (L j)).ge
  · have htop : ((L j).map (φ j)).comap (φ i) = ⊤ := by
      rw [← support_eq_bot_iff, eq_bot_iff]
      intro x hx
      rw [mem_support_comap, support_map, ← SetLike.mem_coe, Closeds.coe_closure] at hx
      obtain ⟨y, hy⟩ := closure_minimal (Set.image_subset_range _ _) (hc j) hx
      exact (hij (hd i j x y hy.symm).symm).elim
    rw [htop]
    exact le_top

/-- Invertibility of an inverse image is local on the source. Let `φ i : U i ⟶ T` be open immersions that cover `T`. If the inverse image of `D` along every `φ i ≫ g` is invertible, then so is the inverse image along `g`. -/
theorem isInvertibleInverseImage_of_cover {X : Scheme.{u}} (φ : ∀ i, U i ⟶ T)
    [∀ i, IsOpenImmersion (φ i)] (hcover : ∀ t, ∃ i v, φ i v = t) {g : T ⟶ X}
    {D : X.IdealSheafData} (h : ∀ i, IsInvertibleInverseImage (φ i ≫ g) D) :
    IsInvertibleInverseImage g D := fun t => by
  obtain ⟨i, v, rfl⟩ := hcover t
  exact (isInvertibleInverseImageAt_comp_iff (φ i) g D v).1 (h i v)

/-- Let `ι : V ⟶ T` be an open immersion and `h` the blowup of `V` along the inverse image of `D`. Then `h ≫ ι` is the blowup of the open set `ι(V)` of `T` along `D`: a morphism to `T` with image in `ι(V)` factors through `ι`. -/
theorem IsBlowup.isBlowupOver_comp {V W : Scheme.{u}} {D : T.IdealSheafData} (ι : V ⟶ T)
    [IsOpenImmersion ι] {h : W ⟶ V} (hh : IsBlowup h (D.comap ι)) :
    IsBlowupOver (h ≫ ι) D ι.opensRange where
  locallyNoetherian := hh.locallyNoetherian
  range_subset := by
    rw [Scheme.Hom.coe_opensRange]
    exact range_comp_subset_range _ _
  invertible := isInvertibleInverseImage_comap_iff.1 hh.invertible
  universal T' _ g hr hg := by
    have hr' : Set.range g ⊆ Set.range ι := by rwa [Scheme.Hom.coe_opensRange] at hr
    have hgi : IsInvertibleInverseImage (IsOpenImmersion.lift ι g hr') (D.comap ι) := by
      rw [isInvertibleInverseImage_comap_iff, IsOpenImmersion.lift_fac]
      exact hg
    obtain ⟨k, hk, hu⟩ := hh.universal T' _ hgi
    beta_reduce at hk hu
    refine ⟨k, ?_, fun k' hk' => hu k' ?_⟩
    · beta_reduce
      rw [← Category.assoc, hk, IsOpenImmersion.lift_fac]
    · beta_reduce at hk'
      rw [← cancel_mono ι, Category.assoc, hk', IsOpenImmersion.lift_fac]

/-- Blowups of the finitely many pieces of a disjoint union glue. Let `Y` be a finite family of schemes with locally Noetherian disjoint union `∐ Y`, and `π` an ideal sheaf on `∐ Y`. For every `i`, let `h i : W i ⟶ Y i` be the blowup along an ideal sheaf `L i` with support in that of the inverse image `π_i` of `π` on `Y i`, with `W i` regular, the inverse image of `π_i` invertible, and the preimage of the support of `π_i` the support of an snc divisor `E i`. Then the `L i` glue to an ideal sheaf `J` on `∐ Y` with support in that of `π`, and the blowup `b : W ⟶ ∐ Y` along `J` is the disjoint union of the `W i`: there are open immersions `φ i : W i ⟶ W` that cover `W`, with `φ i ≫ b = h i ≫ ι i` and image the preimage of `Y i`. So `W` is regular, the inverse image of `π` on `W` is invertible, and the `E i` glue to an snc divisor on `W` with support the preimage of the support of `π`.

The ideal `J` comes from `exists_comap_eq_of_isOpenImmersion`. Over `Y i`, the blowup `b` and `h i ≫ ι i` are both blowups of the open set `Y i` along `π` (`IsBlowup.restrict` and `IsBlowup.isBlowupOver_comp`), so they are isomorphic over `∐ Y`. -/
theorem exists_isBlowup_sigma {σ : Type u} [Finite σ] {Y : σ → Scheme.{u}}
    [IsLocallyNoetherian (∐ Y)] {π : (∐ Y).IdealSheafData} {W : σ → Scheme.{u}}
    {h : ∀ i, W i ⟶ Y i} {L : ∀ i, (Y i).IdealSheafData} (hbl : ∀ i, IsBlowup (h i) (L i))
    (hLπ : ∀ i, ((L i).support : Set (Y i)) ⊆ (π.comap (Sigma.ι Y i)).support)
    (hW : ∀ i, IsRegularScheme (W i)) {E : ∀ i, (W i).IdealSheafData}
    (hEs : ∀ i, ((E i).support : Set (W i)) = (h i).base ⁻¹' (π.comap (Sigma.ι Y i)).support)
    (hsnc : ∀ i, IsSncDivisor (E i))
    (hπ : ∀ i, IsInvertibleInverseImage (h i) (π.comap (Sigma.ι Y i))) :
    ∃ (W' : Scheme.{u}) (b : W' ⟶ ∐ Y) (J : (∐ Y).IdealSheafData) (φ : ∀ i, W i ⟶ W'),
      IsBlowup b J ∧ (J.support : Set ↥(∐ Y)) ⊆ π.support ∧ IsRegularScheme W' ∧
      (∃ E' : W'.IdealSheafData, (E'.support : Set W') = b.base ⁻¹' π.support ∧
        IsSncDivisor E') ∧
      IsInvertibleInverseImage b π ∧ (∀ w : W', ∃ i v, φ i v = w) ∧
      ∀ i, IsOpenImmersion (φ i) ∧ φ i ≫ b = h i ≫ Sigma.ι Y i ∧
        Set.range (φ i) = b.base ⁻¹' Set.range (Sigma.ι Y i) := by
  obtain ⟨J, hJL⟩ := exists_comap_eq_of_isOpenImmersion (fun i => Sigma.ι Y i)
    isClosed_range_sigmaι (fun _ _ x y hxy => eq_of_sigmaι_eq x y hxy) L
  obtain ⟨W', b, hb⟩ := exists_isBlowup J
  have hφ : ∀ i, ∃ φ : W i ⟶ W', IsOpenImmersion φ ∧ φ ≫ b = h i ≫ Sigma.ι Y i ∧
      Set.range φ = b.base ⁻¹' Set.range (Sigma.ι Y i) := fun i => by
    obtain ⟨e, he⟩ := (IsBlowup.isBlowupOver_comp (Sigma.ι Y i)
      (by rw [hJL i]; exact hbl i)).exists_iso (hb.restrict (Sigma.ι Y i).opensRange)
    refine ⟨e.hom ≫ (b ⁻¹ᵁ (Sigma.ι Y i).opensRange).ι, inferInstance,
      by rw [Category.assoc, he], ?_⟩
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, e.hom.surjective.range_eq,
      Set.image_univ, Scheme.Opens.range_ι]
    rfl
  choose φ hφo hφb hφr using hφ
  have : ∀ i, IsOpenImmersion (φ i) := hφo
  have hφpt : ∀ i v, b (φ i v) = Sigma.ι Y i (h i v) := fun i v => by
    rw [← Scheme.Hom.comp_apply, hφb i, Scheme.Hom.comp_apply]
  have hcover : ∀ w : W', ∃ i v, φ i v = w := fun w => by
    obtain ⟨i, x, hx⟩ := exists_sigmaι_eq (b w)
    obtain ⟨v, hv⟩ : w ∈ Set.range (φ i) := by
      rw [hφr i]
      exact ⟨x, hx⟩
    exact ⟨i, v, hv⟩
  obtain ⟨E', hE'⟩ := exists_comap_eq_of_isOpenImmersion φ
    (fun i => by
      rw [hφr i]
      exact (isClosed_range_sigmaι i).preimage b.continuous)
    (fun i j v v' hv => eq_of_sigmaι_eq (h i v) (h j v') (by rw [← hφpt, ← hφpt, hv])) E
  have hJπ : (J.support : Set ↥(∐ Y)) ⊆ π.support := fun x hx => by
    obtain ⟨i, y, rfl⟩ := exists_sigmaι_eq x
    have hy : y ∈ (L i).support := by
      rw [← hJL i]
      exact (mem_support_comap _ _ y).2 hx
    exact (mem_support_comap _ _ y).1 (hLπ i hy)
  have hEs' : (E'.support : Set W') = b.base ⁻¹' π.support := by
    ext w
    obtain ⟨i, v, rfl⟩ := hcover w
    rw [SetLike.mem_coe, Set.mem_preimage, SetLike.mem_coe, ← mem_support_comap (φ i) E' v,
      hE' i, ← SetLike.mem_coe, hEs i, Set.mem_preimage, SetLike.mem_coe, mem_support_comap,
      hφpt]
  have hsnc' : IsSncDivisor E' := fun w => by
    obtain ⟨i, v, rfl⟩ := hcover w
    have hv := hsnc i v
    rw [← hE' i, stalkIdeal_comap, pullbackIdealAt] at hv
    let e := (asIso ((φ i).stalkMap v)).commRingCatIsoToRingEquiv
    have hv' : IsSncAt ((stalkIdeal E' (φ i v)).map e) := hv
    have he : ((stalkIdeal E' (φ i v)).map e).map e.symm = stalkIdeal E' (φ i v) :=
      Ideal.map_of_equiv e
    rw [← he]
    exact hv'.map_ringEquiv e.symm
  refine ⟨W', b, J, φ, hb, hJπ, fun w => ?_, ⟨E', hEs', hsnc'⟩,
    isInvertibleInverseImage_of_cover φ hcover fun i => ?_, hcover,
    fun i => ⟨hφo i, hφb i, hφr i⟩⟩
  · obtain ⟨i, v, rfl⟩ := hcover w
    exact mem_regularLocus_of_isIso_stalkMap' (φ i) v (hW i v)
  · rw [hφb i]
    exact isInvertibleInverseImage_comap_iff.1 (hπ i)

end Singularity
