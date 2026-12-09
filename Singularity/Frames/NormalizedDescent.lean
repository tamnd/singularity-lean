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
import Singularity.Scheme.NormalizedBlowupIntegralClosure
import Singularity.Scheme.Reduction

/-!
# Descent of a normalized blowup of the normalization

This file proves Proposition 12.2.6 of Volume 10 in the form of the book: the normalized blowup `W` of the normalization `X̃` of a variety `X` along an ideal `J` over the preimage of the boundary `B`, which factors through `X₁ = Bl^ν_π X̃` and is regular with an snc preimage of `B`, is the blowup of `X` along an ideal `𝔞` with support `B`, and so a strong resolution of the pair `(X, B)`.

`Singularity.OneBlowup.strongResolution_of_resolution_X1` proves the descent once `W ⟶ X̃` is an honest blowup along an ideal over the support of `π` with an invertible inverse image of `π`. Two inputs remain, and this file proves them.

1. Step 1 of the proof applies Lemma 12.2.2 on each component of `X̃`. Lemma 12.2.2 (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`) is proved for an integral scheme, and `X̃` is a finite disjoint union of normal integral schemes. Blowups are local on the target (`isBlowup_of_iSup_eq_top`) and the integral closure of a power commutes with restriction to an open set (`comap_integralClosurePowSheaf`), so Lemma 12.2.2 holds on a Noetherian scheme whose local rings are integrally closed domains, with one exponent for a finite cover by integral open sets.
2. Step 2: the inverse image of `π` on `W` is invertible, since `W` factors through `X₁`, on which `π` is invertible, and `W ⟶ X̃` preserves generic points.

## Main results

* `Singularity.IsBlowupOver.isIso_of_comp_eq`: a morphism of blowups over an open set is an isomorphism.
* `Singularity.isBlowup_of_iSup_eq_top`: being the blowup along `D` is local on the target.
* `Singularity.comap_integralClosurePowSheaf`: the integral closure of a power commutes with restriction to an open set.
* `Singularity.IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isDomain`: Lemma 12.2.2 on a normal Noetherian scheme.
* `Singularity.OneBlowup.exists_isStrongResolutionOfPair_of_isNormalizedBlowup`: Proposition 12.2.6.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- A morphism `k` between two blowups `f` and `f'` of the open set `U` of `X` along `D`, with `k ≫ f' = f`, is an isomorphism: it is the isomorphism of `IsBlowupOver.exists_iso` by the uniqueness of lifts. -/
theorem IsBlowupOver.isIso_of_comp_eq {Y Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X}
    {D : X.IdealSheafData} {U : X.Opens} (hf : IsBlowupOver f D U) (hf' : IsBlowupOver f' D U)
    (k : Y ⟶ Y') (hk : k ≫ f' = f) : IsIso k := by
  have := hf.locallyNoetherian
  obtain ⟨e, he⟩ := hf.exists_iso hf'
  obtain rfl : k = e.hom := hf'.hom_ext (by rw [hk]; exact hf.invertible) (hk.trans he.symm)
  infer_instance

/-- **Blowups are local on the target.** Let `X` be locally Noetherian and let the open sets `U i` cover `X`. If for every `i` the restriction `ρ⁻¹(U i) ⟶ U i` of `ρ : W ⟶ X` is the blowup of `U i` along the inverse image of `D`, then `ρ` is the blowup of `X` along `D`.

The scheme `W` is locally Noetherian and the inverse image of `D` on it is invertible, since both hold on the open sets `ρ⁻¹(U i)`. So `ρ` factors as `α ≫ b` through the blowup `b`. Over `U i`, both `ρ⁻¹(U i)` and `b⁻¹(U i)` are blowups of the open set `U i`, so `α` is an isomorphism over each `U i`. -/
theorem isBlowup_of_iSup_eq_top [IsLocallyNoetherian X] {W : Scheme.{u}} {ρ : W ⟶ X}
    {D : X.IdealSheafData} {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (h : ∀ i, IsBlowup (ρ ∣_ U i) (D.comap (U i).ι)) : IsBlowup ρ D := by
  have hover : ∀ i, IsBlowupOver ((ρ ⁻¹ᵁ U i).ι ≫ ρ) D (U i) := fun i => by
    have := IsBlowup.isBlowupOver_comp (U i).ι (h i)
    rwa [morphismRestrict_ι, Scheme.Opens.opensRange_ι] at this
  have : IsLocallyNoetherian W :=
    (isLocallyNoetherian_iff_openCover
      (W.openCoverOfIsOpenCover _ (ρ.iSup_preimage_eq_top hU))).2
      fun i => (hover i).locallyNoetherian
  have hcover : ∀ w : W, ∃ i, ∃ v : ρ ⁻¹ᵁ U i, (ρ ⁻¹ᵁ U i).ι v = w := fun w => by
    have hw : ρ w ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hw
    exact ⟨i, ⟨w, hi⟩, rfl⟩
  obtain ⟨B, b, hb⟩ := exists_isBlowup D
  obtain ⟨α, hα, -⟩ := hb.universal W ρ
    (isInvertibleInverseImage_of_cover _ hcover fun i => (hover i).invertible)
  have : IsIso α := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (fun i => b ⁻¹ᵁ U i) (b.iSup_preimage_eq_top hU) fun i => ?_
    have key : ∀ V : W.Opens, V = ρ ⁻¹ᵁ U i → IsBlowupOver (V.ι ≫ ρ) D (U i) := by
      rintro V rfl
      exact hover i
    refine (key (α ⁻¹ᵁ b ⁻¹ᵁ U i) (by rw [← hα, Scheme.Hom.comp_preimage])).isIso_of_comp_eq
      (hb.restrict (U i)) (α ∣_ b ⁻¹ᵁ U i) ?_
    rw [morphismRestrict_ι_assoc, hα]
  rw [← hα]
  exact hb.iso_hom_comp (asIso α)

/-- The integral closure of `I ^ n` commutes with the inverse image along a ring isomorphism `φ` with inverse `ψ`. -/
theorem Algebra.integralClosurePow_comap {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (ψ : B →+* A) (hφψ : ∀ b, φ (ψ b) = b) (hψφ : ∀ a, ψ (φ a) = a) (I : Ideal B) (n : ℕ) :
    Algebra.integralClosurePow (I.comap φ) n = (Algebra.integralClosurePow I n).comap φ := by
  ext a
  refine ⟨fun ha => Algebra.integralClosurePow_mono Ideal.map_comap_le n
    (Algebra.map_mem_integralClosurePow φ ha), fun ha => ?_⟩
  have hI : I.map ψ ≤ I.comap φ := Ideal.map_le_iff_le_comap.2 fun b hb => by
    change φ (ψ b) ∈ I
    rwa [hφψ]
  have := Algebra.map_mem_integralClosurePow ψ (Ideal.mem_comap.1 ha)
  rw [hψφ] at this
  exact Algebra.integralClosurePow_mono hI n this

/-- The integral closure of `J ^ d` commutes with restriction to an open set `V`: on an affine open of `V` both are the integral closure of the `d`-th power of the sections of `J`, transported along the isomorphism of rings of sections. -/
theorem comap_integralClosurePowSheaf (J : X.IdealSheafData) (d : ℕ) (V : X.Opens) :
    (integralClosurePowSheaf J d).comap V.ι = integralClosurePowSheaf (J.comap V.ι) d := by
  ext U : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, integralClosurePowSheaf_ideal,
    integralClosurePowSheaf_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact (Algebra.integralClosurePow_comap _ (V.ι.appIso U).hom.hom
    (Iso.hom_inv_id_apply (V.ι.appIso U)) (Iso.inv_hom_id_apply (V.ι.appIso U)) _ d).symm

/-- **Lemma 12.2.2 of Volume 10 on a normal Noetherian scheme.** Let `X` be a Noetherian scheme with universally finite normalizations locally, for example locally of finite type over a field or quasi-excellent given Theorem 6.2.4, whose local rings are integrally closed domains, and let `J` be an ideal sheaf whose support is nowhere dense. Let `ρ : Y ⟶ X` be the normalized blowup along `J`. There is `e` such that for every `d ≥ e` the morphism `ρ` is the blowup along the integral closure of `J ^ d`.

Each point of `X` has an integral open neighbourhood `V`. Over `V` the restriction of `ρ` is the normalized blowup of `V` along `J|_V`, and Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`) gives a bound `e_V`. Finitely many `V` cover `X`, the largest of their bounds works on each of them, and blowups are local on the target. -/
theorem IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isDomain [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X)
    (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {Y : Scheme.{u}} {ρ : Y ⟶ X}
    (hρ : IsNormalizedBlowup ρ J) :
    ∃ e, ∀ d ≥ e, IsBlowup ρ (integralClosurePowSheaf J d) := by
  have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∃ e, ∀ d ≥ e,
      IsBlowup (ρ ∣_ V) ((integralClosurePowSheaf J d).comap V.ι) := fun x => by
    obtain ⟨V, hxV, hV⟩ := exists_isIntegral_open_of_isDomain hD x
    have : CompactSpace V := isCompact_iff_compactSpace.1 (NoetherianSpace.isCompact (V : Set X))
    have : IsNoetherian V := ⟨⟩
    have hVX (v : V.toScheme) : IsIntegrallyClosed (V.toScheme.presheaf.stalk v) := by
      have := hX (V.ι v)
      have : IsIso (V.ι.stalkMap v) := inferInstance
      exact IsIntegrallyClosed.of_equiv (asIso (V.ι.stalkMap v)).commRingCatIsoToRingEquiv
    have hJV : IsNowhereDense ((J.comap V.ι).support : Set V) := by
      rw [show ((J.comap V.ι).support : Set V) = V.ι ⁻¹' J.support from
        Set.ext fun v => mem_support_comap V.ι J v]
      exact isNowhereDense_preimage_ι J.support.isClosed hJ V
    obtain ⟨e, -, he⟩ :=
      (hρ.morphismRestrict V).exists_isBlowup_integralClosurePowSheaf
        (.of_locallyOfFiniteType V.ι hN) hVX hJV
    refine ⟨V, hxV, e, fun d hd => ?_⟩
    rw [comap_integralClosurePowSheaf]
    exact (he d hd).1
  choose V hxV e he using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩
  have hY := hρ.isLocallyNoetherian
  refine ⟨t.sup e, fun d hd => isBlowup_of_iSup_eq_top (fun x : t => V x.1) ?_
    fun x => he x.1 d ((Finset.le_sup x.2).trans hd)⟩
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxy⟩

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
  obtain ⟨e, he⟩ := hg.exists_isBlowup_integralClosurePowSheaf_of_isDomain (.of_field (ν ≫ f))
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
    (he (e + 1) (Nat.le_succ e)) hgπ
  obtain ⟨E, hEs, hsnc⟩ := hE
  have := hbl.isProper
  exact ⟨𝔞, h𝔞, hbl, h𝔞.le, hW, inferInstance, E, by rw [hpre, hEs], hsnc⟩

end Singularity
