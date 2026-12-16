/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeMaps
import Singularity.Frames.CubeVariety
import Singularity.Scheme.BlowupFlatBaseChange
import Singularity.Scheme.NormalIsoCriterion

/-!
# Normalized blowups of cube frames under base change

Let `A` be a link frame and `S ⊆ T` finite sets of variables, with cube frames `A_S` on `X_S = X × 𝔸^S` and `A_T` on `X_T = X × 𝔸^T`, and `q : X_T ⟶ X_S` the map of cube frames. Part (a) of Statement P of Volume 10 of the handbook, the base change of control between cube frames (`LinkFrame.CubeControlBaseChange`), compares a normalized blowup of `X_S` with one of `X_T`. This file proves the first step: if `f : Y ⟶ X_S` is the normalized blowup of `X_S` along `I`, then the projection `Y ×_{X_S} X_T ⟶ X_T` is the normalized blowup of `X_T` along `I 𝒪_{X_T}`. So the normalized blowup of `s|_T` is the base change of the normalized blowup of `s`, and the points of the blowup on `X_T` lie over points of the blowup on `X_S`.

## The proof

The blowup commutes with flat base change (Theorem 6.1.3(3), `IsBlowup.pullback_snd`), so it remains to see that normalization commutes with this base change. The map `q` is a base change of the projection `𝔸^{T \ S} × X ⟶ X` (`LinkFrame.CubeFrame.isPullback_restrictMap`), since a map to `X_T` is a map to `X_S` together with the coordinates `t_v` for `v ∈ T \ S`. A base change of the projection `𝔸(n; Z) ⟶ Z` along `V ⟶ Z` is the projection `𝔸(n; V) ⟶ V`, up to isomorphism over `V`. So it suffices to see that the base change of a normalization `ν : Y ⟶ B` to `𝔸(n; B)` is a normalization.

* The local rings of `𝔸(n; Y)` are integrally closed domains. A normal locally Noetherian scheme is locally integral (`exists_isIntegral_open_of_isDomain`), and over an integral open set `V` of `Y` the scheme `𝔸(n; V)` is integral with integrally closed local rings (`isIntegrallyClosed_stalk_affineSpace`, from the polynomial ring over an integrally closed domain).
* Finiteness is stable under base change.
* If `ν` is an isomorphism over a dense open set `U` with dense preimage, then the base change is an isomorphism over the preimage of `U` (`isIso_morphismRestrict_of_isPullback`), and the projections to `B` and `Y` are open maps, so the preimages of dense open sets are dense.

## Main results

* `Singularity.isIso_morphismRestrict_of_isPullback`: a base change of a morphism that is an isomorphism over `U` is an isomorphism over the preimage of `U`.
* `Singularity.IsNormalization.of_isPullback`: a base change of a normalization along an open map with open base change and normal source is a normalization.
* `Singularity.isDomain_stalk_affineSpace`, `Singularity.isIntegrallyClosed_stalk_affineSpace_of_isDomain`: the local rings of `𝔸(n; Y)` are integrally closed domains if those of the locally Noetherian scheme `Y` are.
* `Singularity.IsNormalization.of_isPullback_affineSpace`: normalization commutes with base change along a base change of `𝔸(n; Z) ⟶ Z`.
* `Singularity.IsNormalizedBlowup.pullback_snd`: so does the normalized blowup.
* `Singularity.LinkFrame.CubeFrame.isPullback_restrictMap`: `q_{ST} : X_T ⟶ X_S` is a base change of `𝔸^{T \ S} × X ⟶ X`.
* `Singularity.LinkFrame.CubeFrame.isNormalizedBlowup_pullback_snd`: the normalized blowup of `X_T` along `I 𝒪_{X_T}` is the base change of the normalized blowup of `X_S` along `I`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity

variable {n : Type u}

/-- Let `ν'` be the base change of `ν : Y ⟶ B` along `u : B' ⟶ B`. If `ν` is an isomorphism over the open set `U` of `B`, then `ν'` is an isomorphism over `u⁻¹(U)`. -/
theorem isIso_morphismRestrict_of_isPullback {Y' B' Y B : Scheme.{u}} {ν' : Y' ⟶ B'}
    {t : Y' ⟶ Y} {u : B' ⟶ B} {ν : Y ⟶ B} (h : IsPullback ν' t u ν) {U : B.Opens}
    [IsIso (ν ∣_ U)] : IsIso (ν' ∣_ u ⁻¹ᵁ U) := by
  have e : ν' ⁻¹ᵁ u ⁻¹ᵁ U ≤ t ⁻¹ᵁ ν ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, h.w, Scheme.Hom.comp_preimage]
  have s := (isPullback_morphismRestrict ν' (u ⁻¹ᵁ U)).paste_vert h
  rw [← morphismRestrict_ι, ← Scheme.Hom.resLE_comp_ι t e] at s
  have p : ν' ∣_ u ⁻¹ᵁ U ≫ u ∣_ U = t.resLE (ν ⁻¹ᵁ U) _ e ≫ ν ∣_ U := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      morphismRestrict_ι, morphismRestrict_ι_assoc, Scheme.Hom.resLE_comp_ι_assoc, h.w]
  have d := IsPullback.of_bot s p (isPullback_morphismRestrict ν U)
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) d.flip
    (show IsIso (ν ∣_ U) from inferInstance)

/-- Let `ν'` be the base change of the normalization `ν : Y ⟶ B` along `u : B' ⟶ B`. If `u` and its base change `t : Y' ⟶ Y` are open maps and the local rings of `Y'` are integrally closed domains, then `ν'` is a normalization. -/
theorem IsNormalization.of_isPullback {Y' B' Y B : Scheme.{u}} {ν' : Y' ⟶ B'} {t : Y' ⟶ Y}
    {u : B' ⟶ B} {ν : Y ⟶ B} (h : IsPullback ν' t u ν) (hν : IsNormalization ν)
    (hu : IsOpenMap u) (ht : IsOpenMap t) (hD : ∀ y : Y', IsDomain (Y'.presheaf.stalk y))
    (hI : ∀ y : Y', IsIntegrallyClosed (Y'.presheaf.stalk y)) : IsNormalization ν' where
  isDomain := hD
  isIntegrallyClosed := hI
  isFinite := by
    have := hν.isFinite
    exact MorphismProperty.of_isPullback (P := @IsFinite) h.flip ‹_›
  birational := by
    obtain ⟨U, hU, hd, hiso⟩ := hν.birational
    refine ⟨u ⁻¹ᵁ U, hU.preimage hu, ?_, isIso_morphismRestrict_of_isPullback h⟩
    rw [← Scheme.Hom.comp_preimage, h.w, Scheme.Hom.comp_preimage]
    exact hd.preimage ht

/-- The local rings of `𝔸(n; Y)` are domains if those of the locally Noetherian scheme `Y` are. -/
theorem isDomain_stalk_affineSpace {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (hD : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) (z : 𝔸(n; Y)) :
    IsDomain (𝔸(n; Y).presheaf.stalk z) := by
  obtain ⟨V, hzV, hV⟩ := exists_isIntegral_open_of_isDomain hD ((𝔸(n; Y) ↘ Y) z)
  obtain ⟨y, rfl⟩ := exists_affineSpace_map_eq V hzV
  exact (asIso ((AffineSpace.map n V.ι).stalkMap y)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _

/-- The local rings of `𝔸(n; Y)` are integrally closed if those of the locally Noetherian scheme `Y` are integrally closed domains. -/
theorem isIntegrallyClosed_stalk_affineSpace_of_isDomain [Finite n] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (hD : ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (hI : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) (z : 𝔸(n; Y)) :
    IsIntegrallyClosed (𝔸(n; Y).presheaf.stalk z) := by
  obtain ⟨V, hzV, hV⟩ := exists_isIntegral_open_of_isDomain hD ((𝔸(n; Y) ↘ Y) z)
  obtain ⟨y, rfl⟩ := exists_affineSpace_map_eq V hzV
  have := isIntegrallyClosed_stalk_affineSpace (fun x : V.toScheme => by
    have := hI (V.ι x)
    exact IsIntegrallyClosed.of_equiv (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv) y
  exact IsIntegrallyClosed.of_equiv
    (asIso ((AffineSpace.map n V.ι).stalkMap y)).commRingCatIsoToRingEquiv.symm

/-- A base change `p : W ⟶ V` of the projection `𝔸(n; Z) ⟶ Z` is the projection `𝔸(n; V) ⟶ V` up to an isomorphism over `V`. -/
theorem exists_iso_affineSpace_of_isPullback {W V Z : Scheme.{u}} {a : W ⟶ 𝔸(n; Z)} {p : W ⟶ V}
    {g : V ⟶ Z} (h : IsPullback a p (𝔸(n; Z) ↘ Z) g) :
    ∃ e : W ≅ 𝔸(n; V), e.hom ≫ 𝔸(n; V) ↘ V = p :=
  ⟨h.isoIsPullback _ _ (AffineSpace.isPullback_map g), h.isoIsPullback_hom_snd _ _ _⟩

/-- A base change of the projection `𝔸(n; Z) ⟶ Z` is an open map, and its source has integrally closed local domains if its target is locally Noetherian with integrally closed local domains. -/
theorem isOpenMap_and_stalk_of_isPullback [Finite n] {W V Z : Scheme.{u}} {a : W ⟶ 𝔸(n; Z)}
    {p : W ⟶ V} {g : V ⟶ Z} (h : IsPullback a p (𝔸(n; Z) ↘ Z) g) [IsLocallyNoetherian V]
    (hD : ∀ y : V, IsDomain (V.presheaf.stalk y))
    (hI : ∀ y : V, IsIntegrallyClosed (V.presheaf.stalk y)) :
    IsOpenMap p ∧ (∀ w : W, IsDomain (W.presheaf.stalk w)) ∧
      ∀ w : W, IsIntegrallyClosed (W.presheaf.stalk w) := by
  obtain ⟨e, rfl⟩ := exists_iso_affineSpace_of_isPullback h
  refine ⟨(AffineSpace.isOpenMap_over (n := n) (S := V)).comp e.hom.isOpenEmbedding.isOpenMap,
    fun w => ?_, fun w => ?_⟩
  · have := isDomain_stalk_affineSpace hD (e.hom w)
    exact (asIso (e.hom.stalkMap w)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  · have := isIntegrallyClosed_stalk_affineSpace_of_isDomain hD hI (e.hom w)
    exact IsIntegrallyClosed.of_equiv (asIso (e.hom.stalkMap w)).commRingCatIsoToRingEquiv

/-- **Normalization commutes with base change along a base change of `𝔸(n; Z) ⟶ Z`.** Let `ν : Y ⟶ B` be a normalization with `B` locally Noetherian, and `ν'` its base change along `u : B' ⟶ B`, where `u` is itself a base change of the projection `𝔸(n; Z) ⟶ Z`. Then `ν'` is a normalization. -/
theorem IsNormalization.of_isPullback_affineSpace [Finite n] {Y' B' Y B Z : Scheme.{u}}
    {ν' : Y' ⟶ B'} {t : Y' ⟶ Y} {u : B' ⟶ B} {ν : Y ⟶ B} (h : IsPullback ν' t u ν)
    (hν : IsNormalization ν) [IsLocallyNoetherian B] {a : B' ⟶ 𝔸(n; Z)} {g : B ⟶ Z}
    (hu : IsPullback a u (𝔸(n; Z) ↘ Z) g) : IsNormalization ν' := by
  have := hν.isLocallyNoetherian
  obtain ⟨hY, hD, hI⟩ := isOpenMap_and_stalk_of_isPullback (h.paste_horiz hu) hν.isDomain
    hν.isIntegrallyClosed
  have hB : IsOpenMap u := by
    obtain ⟨e, rfl⟩ := exists_iso_affineSpace_of_isPullback hu
    exact (AffineSpace.isOpenMap_over (n := n) (S := B)).comp e.hom.isOpenEmbedding.isOpenMap
  exact hν.of_isPullback h hB hY hD hI

/-- **The normalized blowup commutes with base change along a base change of `𝔸(n; Z) ⟶ Z`.** Let `f : Y ⟶ X` be the normalized blowup of `X` along `I`, and `u : X' ⟶ X` a base change of the projection `𝔸(n; Z) ⟶ Z`, with `X'` locally Noetherian. Then the projection `Y ×_X X' ⟶ X'` is the normalized blowup of `X'` along `I 𝒪_{X'}`. -/
theorem IsNormalizedBlowup.pullback_snd [Finite n] {X X' Y Z : Scheme.{u}} {f : Y ⟶ X}
    {I : X.IdealSheafData} (hf : IsNormalizedBlowup f I) {u : X' ⟶ X} {a : X' ⟶ 𝔸(n; Z)}
    {g : X ⟶ Z} (hu : IsPullback a u (𝔸(n; Z) ↘ Z) g) [IsLocallyNoetherian X'] :
    IsNormalizedBlowup (pullback.snd f u) (I.comap u) := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hf
  have : Flat u := MorphismProperty.of_isPullback (P := @Flat) hu inferInstance
  have := hb.locallyNoetherian
  let ν' : pullback (ν ≫ b) u ⟶ pullback b u :=
    pullback.lift (pullback.fst _ _ ≫ ν) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition])
  have hsq : IsPullback ν' (pullback.fst (ν ≫ b) u) (pullback.fst b u) ν :=
    IsPullback.of_right (by simpa [ν'] using (IsPullback.of_hasPullback (ν ≫ b) u).flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback b u).flip
  exact ⟨pullback b u, pullback.snd b u, ν', hb.pullback_snd u,
    hν.of_isPullback_affineSpace hsq ((IsPullback.of_hasPullback b u).flip.paste_horiz hu),
    pullback.lift_snd _ _ _⟩

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}

/-- The map `X_T ⟶ 𝔸^{T \ S} × X` given by the projection to `X` and the coordinates `t_v` for `v ∈ T \ S`. -/
noncomputable def sdiffCoords (C' : A.CubeFrame T) (S : Finset Patching.Var) :
    C'.frame.X ⟶ 𝔸(ULift.{u} ↥(T \ S); A.X) :=
  AffineSpace.homOfVector C'.proj fun v => C'.coord ⟨v.down, (Finset.mem_sdiff.1 v.down.2).1⟩

/-- `q_{ST} : X_T ⟶ X_S` is a base change of the projection `𝔸^{T \ S} × X ⟶ X` along the projection `X_S ⟶ X`: a map to `X_T` is a map to `X_S` together with the coordinates `t_v` for `v ∈ T \ S`. -/
theorem isPullback_restrictMap (C' : A.CubeFrame T) (C : A.CubeFrame S) (h : S ⊆ T) :
    IsPullback (C'.sdiffCoords S) (restrictMap C' C h)
      (𝔸(ULift.{u} ↥(T \ S); A.X) ↘ A.X) C.proj := by
  classical
  have w : C'.sdiffCoords S ≫ 𝔸(ULift.{u} ↥(T \ S); A.X) ↘ A.X = restrictMap C' C h ≫ C.proj := by
    simp [sdiffCoords, restrictMap, AffineSpace.homOfVector_over]
  let lift (s : PullbackCone (𝔸(ULift.{u} ↥(T \ S); A.X) ↘ A.X) C.proj) : s.pt ⟶ C'.frame.X :=
    C'.lift (s.snd ≫ C.proj) fun v => if hv : (v : Patching.Var) ∈ S then
      s.snd.appTop (C.coord ⟨v, hv⟩) else
      s.fst.appTop (AffineSpace.coord A.X ⟨⟨v, Finset.mem_sdiff.2 ⟨v.2, hv⟩⟩⟩)
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w lift (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · refine AffineSpace.hom_ext ?_ fun v => ?_
    · simp [lift, sdiffCoords, AffineSpace.homOfVector_over, s.condition]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sdiffCoords,
        AffineSpace.homOfVector_appTop_coord]
      simp [lift, (Finset.mem_sdiff.1 v.down.2).2]
  · refine C.hom_ext (by simp [lift, restrictMap]) fun v => ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp [lift, restrictMap, v.2]
  · refine C'.hom_ext (by simp [lift, ← h₂, restrictMap]) fun v => ?_
    simp only [lift, lift_appTop_coord]
    split_ifs with hv
    · rw [← h₂, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      simp [restrictMap]
    · rw [← h₁, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sdiffCoords,
        AffineSpace.homOfVector_appTop_coord]

/-- **The normalized blowup of a cube frame commutes with base change** (part (a) of Statement P, first step). Let `q : X_T ⟶ X_S` be a map of cube frames and `f : Y ⟶ X_S` the normalized blowup of `X_S` along `I`. Then the projection `Y ×_{X_S} X_T ⟶ X_T` is the normalized blowup of `X_T` along `I 𝒪_{X_T}`. -/
theorem isNormalizedBlowup_pullback_snd {C' : A.CubeFrame T} {C : A.CubeFrame S}
    {q : C'.frame.X ⟶ C.frame.X} (hq : C'.Restricts C q) {Y : Scheme.{u}}
    {f : Y ⟶ C.frame.X} {I : C.frame.X.IdealSheafData} (hf : IsNormalizedBlowup f I) :
    IsNormalizedBlowup (pullback.snd f q) (I.comap q) := by
  obtain ⟨h, hproj, hcoord, -⟩ := hq
  obtain rfl : q = restrictMap C' C h :=
    C.hom_ext (by simp [restrictMap, hproj]) fun v => by simp [restrictMap, hcoord]
  have : LocallyOfFiniteType C'.frame.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian C'.frame.X := LocallyOfFiniteType.isLocallyNoetherian C'.frame.toBase
  exact hf.pullback_snd (isPullback_restrictMap C' C h)

end CubeFrame

end LinkFrame

end Singularity
