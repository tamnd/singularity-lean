/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricStarBlowup
import Singularity.Scheme.IdealComap
import Singularity.Scheme.NormalizedBlowupIntegralClosureNormal
import Singularity.Scheme.ProjectiveBirationalAffine

/-!
# Proposition 6.1.9 from local denominators

This file proves the local-to-global step of Proposition 6.1.9 of Volume 10 over a base that is
not affine.

Let `X` be an integral locally Noetherian scheme and `f : Y ⟶ X` a closed immersion
`c : Y ⟶ ℙⁿ_X` followed by the projection, with `Y` integral and `f` an isomorphism over a
nonempty open set. Let `w_j` be the value at the generic point of `Y` of `T_j / T_k`, pulled back
along `Y ⟶ ℙⁿ_ℤ`. Suppose each point of `X` has an affine open neighbourhood `W` with sections
`a ≠ 0` and `b_j` of `𝒪_X` on `W` such that `a w_j = b_j` and the ideal sheaf `J` is generated on
`W` by the `b_j`. Then `f` is the blowup of `X` along `J`, and `J ≠ 0`.

Over each such `W ≅ Spec Γ(X, W)` the affine case in the coordinates of `ℙⁿ_ℤ`
(`ProjectiveBirational.isBlowup_of_isPullback`) shows that `f⁻¹(W) ⟶ W` is the blowup along the
ideal sheaf of `(b_j)`, which is the restriction of `J`. Blowups are local on the target
(`isBlowup_of_iSup_eq_top`).

## Main results

* `Singularity.ProjectiveBirational.isIso_morphismRestrict_of_le`: an isomorphism over `U` is one
  over each smaller open set.
* `Singularity.ProjectiveBirational.genericPoint_mem_preimage`: a morphism of integral schemes
  that is an isomorphism over a nonempty open set maps the generic point into each nonempty open
  set.
* `Singularity.ProjectiveBirational.isBlowup_restrict_of_mul_eq`: the case of one affine open set.
* `Singularity.ProjectiveBirational.isBlowup_of_forall_mul_eq`: the global statement.
-/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Singularity.ProjectiveBirational

variable {X Y : Scheme.{u}}

/-- If `f` is an isomorphism over `U`, then it is an isomorphism over each open set `V ≤ U`. -/
theorem isIso_morphismRestrict_of_le (f : Y ⟶ X) {U V : X.Opens} (h : V ≤ U)
    [IsIso (f ∣_ U)] : IsIso (f ∣_ V) := by
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 h]
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq f e)).1
      (show IsIso _ from inferInstance)

/-- A morphism `f` of integral schemes that is an isomorphism over a nonempty open set `U` maps
the generic point into each nonempty open set `W`. -/
theorem genericPoint_mem_preimage [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) {U : X.Opens}
    (hU : (U : Set X).Nonempty) [IsIso (f ∣_ U)] {W : X.Opens} (hW : (W : Set X).Nonempty) :
    genericPoint Y ∈ f ⁻¹ᵁ W := by
  obtain ⟨x, hxU, hxW⟩ := nonempty_preirreducible_inter U.isOpen W.isOpen hU hW
  obtain ⟨y, hy⟩ := (f ∣_ U).surjective ⟨x, hxU⟩
  refine genericPoint_mem_of_nonempty (U := f ⁻¹ᵁ W) ⟨y.1, ?_⟩
  have h := congrArg Subtype.val hy
  rw [morphismRestrict_base_coe] at h
  show f y.1 ∈ W
  rw [h]
  exact hxW

/-- Let `W` be an affine open set of `X`, `F : Y' ⟶ Spec Γ(X, W)` and `ι : Y' ⟶ Y`, `f : Y ⟶ X`
with `F` followed by `Spec Γ(X, W) ≅ W ⊆ X` equal to `ι ≫ f`. The image of `a ∈ Γ(X, W)` in the
function field of `Y'` is the image of the germ of `f^* a` under the stalk map of `ι`. -/
theorem toFunctionField_eq_stalkMap {Y' : Scheme.{u}} [IsIntegral Y'] {W : X.Opens}
    (hW : IsAffineOpen W) (F : Y' ⟶ Spec Γ(X, W)) (ι : Y' ⟶ Y) (f : Y ⟶ X)
    (h : F ≫ hW.fromSpec = ι ≫ f) (hy : ι (genericPoint Y') ∈ f ⁻¹ᵁ W) (a : Γ(X, W)) :
    toFunctionField F a = ι.stalkMap _ (Y.presheaf.germ _ _ hy (f.app W a)) := by
  have h1 : genericPoint Y' ∈ (ι ≫ f) ⁻¹ᵁ W := hy
  have h2 : genericPoint Y' ∈ (F ≫ hW.fromSpec) ⁻¹ᵁ W := by
    rw [h]
    exact h1
  rw [Scheme.Hom.germ_stalkMap_apply]
  change _ = Y'.presheaf.germ ((ι ≫ f) ⁻¹ᵁ W) _ h1 ((ι ≫ f).app W a)
  rw [← germ_app_congr h W _ h2 a]
  change _ = Y'.presheaf.germ (F ⁻¹ᵁ (hW.fromSpec ⁻¹ᵁ W)) _ h2
    (F.app _ (hW.fromSpec.app W a))
  rw [IsAffineOpen.fromSpec_app_self_apply]
  erw [← Scheme.Hom.germ_stalkMap_apply F _ _ h2, TopCat.Presheaf.germ_res_apply]
  rfl

/-- The ideal sheaf of `I ⊆ Γ(X, W)` on `Spec Γ(X, W)`, moved to `W`, is the restriction of `J`
when `J(W) = I`. -/
theorem comap_ι_eq_comap_isoSpec (J : X.IdealSheafData) (W : X.affineOpens)
    {I : Ideal Γ(X, W)} (h : J.ideal W = I) :
    J.comap W.1.ι = (Algebra.specIdealSheaf I).comap W.2.isoSpec.hom := by
  have : IsAffine W.1.toScheme := W.2
  rw [eq_ofIdealTop_of_isAffine (J.comap W.1.ι), ideal_comap_ι_top, Algebra.specIdealSheaf,
    comap_ofIdealTop_eq_of_isAffine, Ideal.map_map, h]
  congr 2
  rw [← CommRingCat.hom_comp]
  erw [IsAffineOpen.isoSpec_hom_appTop, Iso.inv_hom_id_assoc]

section Main

variable {n : ℕ} (c : Y ⟶ projectiveSpace n X)

/-- **Proposition 6.1.9 of Volume 10 over one affine open set.** Let `X` be integral and locally
Noetherian, `c : Y ⟶ ℙⁿ_X` a closed immersion from an integral scheme such that
`f = c ≫ pr₁` is an isomorphism over a nonempty open set `U`. Let `W` be an affine open set, let
the generic point of `Y` lie over the chart `D₊(T_k)` and let `a ≠ 0` and `b_j` in `Γ(X, W)`
satisfy `a w_j = b_j` at the generic point of `Y`, where `w_j` is the pull back of `T_j / T_k`.
Then `(b_j) ≠ 0` and `f⁻¹(W) ⟶ W` is the blowup along the ideal sheaf of `(b_j)`. -/
theorem isBlowup_restrict_of_mul_eq [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
    [IsClosedImmersion c] {U : X.Opens} (hU : (U : Set X).Nonempty)
    [IsIso ((c ≫ pullback.fst (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))) ∣_ U)]
    (W : X.affineOpens)
    (hW : genericPoint Y ∈
      (c ≫ pullback.fst (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))) ⁻¹ᵁ W.1)
    {k : Fin (n + 1)} (hk : genericPoint Y ∈
      (c ≫ pullback.snd (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))) ⁻¹ᵁ chartZ n k)
    {a : Γ(X, W)} (ha : a ≠ 0) (b : Fin (n + 1) → Γ(X, W))
    (hb : ∀ j, Y.presheaf.germ _ _ hW
      ((c ≫ pullback.fst (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))).app W a) *
        Y.presheaf.germ _ _ hk ((c ≫ pullback.snd (terminal.from X)
          (terminal.from (projectiveSpaceZ.{u} n))).app _ (ratioSection n k j)) =
        Y.presheaf.germ _ _ hW ((c ≫ pullback.fst (terminal.from X)
          (terminal.from (projectiveSpaceZ.{u} n))).app W (b j))) :
    Ideal.span (Set.range b) ≠ ⊥ ∧
      IsBlowup ((c ≫ pullback.fst (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))) ∣_ W.1)
        ((Algebra.specIdealSheaf (Ideal.span (Set.range b))).comap W.2.isoSpec.hom) := by
  classical
  have hWa : IsAffineOpen W.1 := W.2
  let π := pullback.fst (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))
  let σ := pullback.snd (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))
  let f := c ≫ π
  have : Nonempty W.1 := ⟨⟨f (genericPoint Y), hW⟩⟩
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian W
  -- The chart `ℙⁿ_W` of `ℙⁿ_X` over `W ≅ Spec Γ(X, W)`.
  let Z' : (projectiveSpace n X).Opens := π ⁻¹ᵁ W.1
  let g' : Z'.toScheme ⟶ Spec Γ(X, W) := π ∣_ W.1 ≫ hWa.isoSpec.hom
  let q' := Z'.ι ≫ σ
  have H : IsPullback g' q' (terminal.from _) (terminal.from _) := by
    have h1 := (isPullback_restrict_isoSpec π W).paste_horiz
      (IsPullback.of_hasPullback (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))).flip
    have h2 : W.2.fromSpec ≫ terminal.from X = terminal.from _ := terminalIsTerminal.hom_ext _ _
    rw [h2] at h1
    exact h1.flip
  -- The closed immersion `f⁻¹(W) ⟶ ℙⁿ_W`.
  let i' : (f ⁻¹ᵁ W.1).toScheme ⟶ Z'.toScheme := c ∣_ Z'
  have : IsClosedImmersion i' := inferInstanceAs (IsClosedImmersion (c ∣_ Z'))
  have : Nonempty (f ⁻¹ᵁ W.1) := ⟨⟨genericPoint Y, hW⟩⟩
  have hcomp : i' ≫ g' = f ∣_ W.1 ≫ hWa.isoSpec.hom := by
    have h : (c ≫ π) ∣_ W.1 = c ∣_ Z' ≫ π ∣_ W.1 := morphismRestrict_comp c π W.1
    change c ∣_ Z' ≫ π ∣_ W.1 ≫ hWa.isoSpec.hom = (c ≫ π) ∣_ W.1 ≫ hWa.isoSpec.hom
    rw [h]
    exact (Category.assoc _ _ _).symm
  -- `i' ≫ g'` is an isomorphism over the image of `U ∩ W`.
  obtain ⟨x, hxU, hxW⟩ := nonempty_preirreducible_inter U.isOpen W.1.isOpen hU ⟨_, hW⟩
  let O : W.1.toScheme.Opens := W.1.ι ⁻¹ᵁ U
  let V' : (Spec Γ(X, W)).Opens := hWa.isoSpec.hom ''ᵁ O
  have hV' : (V' : Set (Spec Γ(X, W))).Nonempty :=
    ⟨hWa.isoSpec.hom ⟨x, hxW⟩, Set.mem_image_of_mem _ (show (⟨x, hxW⟩ : W.1.toScheme) ∈ O from hxU)⟩
  have : IsIso ((f ∣_ W.1) ∣_ O) := by
    have e : W.1.ι ''ᵁ O ≤ U := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
      exact inf_le_right
    have := isIso_morphismRestrict_of_le f e
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (morphismRestrictRestrict f W.1 O)).2 this
  have : IsIso ((i' ≫ g') ∣_ V') := by
    have : IsIso ((f ∣_ W.1) ∣_ (hWa.isoSpec.hom ⁻¹ᵁ V')) :=
      ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
        (morphismRestrictEq _ (Scheme.Hom.preimage_image_eq hWa.isoSpec.hom O).symm)).1 this
    rw [hcomp, morphismRestrict_comp]
    exact IsIso.comp_isIso' this inferInstance
  -- The generic point of `f⁻¹(W)` and the relations there.
  let ιY := (f ⁻¹ᵁ W.1).ι
  have hι : ιY (genericPoint (f ⁻¹ᵁ W.1)) = genericPoint Y :=
    genericPoint_eq_of_isOpenImmersion ιY
  have hiq : i' ≫ q' = ιY ≫ c ≫ σ := morphismRestrict_ι_assoc c Z' σ
  have hyW : ιY (genericPoint (f ⁻¹ᵁ W.1)) ∈ f ⁻¹ᵁ W.1 := by
    rw [hι]
    exact hW
  have hyk : ιY (genericPoint (f ⁻¹ᵁ W.1)) ∈ (c ≫ σ) ⁻¹ᵁ chartZ n k := by
    rw [hι]
    exact hk
  have hk' : genericPoint (f ⁻¹ᵁ W.1) ∈ (i' ≫ q') ⁻¹ᵁ chartZ n k := by
    rw [hiq]
    exact hyk
  have hF : (i' ≫ g') ≫ hWa.fromSpec = ιY ≫ f := by
    rw [hcomp, Category.assoc, hWa.isoSpec_hom_fromSpec]
    exact morphismRestrict_ι f W.1
  have key : ∀ (y : Y) (hy₁ : y ∈ f ⁻¹ᵁ W.1) (hy₂ : y ∈ (c ≫ σ) ⁻¹ᵁ chartZ n k),
      y = genericPoint Y → ∀ j, Y.presheaf.germ _ _ hy₁ (f.app W a) *
        Y.presheaf.germ _ _ hy₂ ((c ≫ σ).app _ (ratioSection n k j)) =
          Y.presheaf.germ _ _ hy₁ (f.app W (b j)) := by
    rintro y _ _ rfl
    exact hb
  have hb' : ∀ j, toFunctionField (i' ≫ g') a *
      (f ⁻¹ᵁ W.1).toScheme.presheaf.germ _ _ hk' ((i' ≫ q').app _ (ratioSection n k j)) =
        toFunctionField (i' ≫ g') (b j) := by
    intro j
    have hq : (f ⁻¹ᵁ W.1).toScheme.presheaf.germ _ _ hk' ((i' ≫ q').app _ (ratioSection n k j)) =
        ιY.stalkMap _ (Y.presheaf.germ _ _ hyk ((c ≫ σ).app _ (ratioSection n k j))) := by
      rw [germ_app_congr hiq]
      exact (Scheme.Hom.germ_stalkMap_apply ιY _ _ hyk _).symm
    rw [toFunctionField_eq_stalkMap hWa _ ιY f hF hyW, toFunctionField_eq_stalkMap hWa _ ιY f hF hyW,
      hq, ← map_mul, key _ hyW hyk hι j]
  obtain ⟨hne, hbl⟩ := isBlowup_of_isPullback (C := Γ(X, W)) H i' V' hV' hk' ha b hb'
  refine ⟨hne, ?_⟩
  rw [hcomp] at hbl
  have := hbl.comp_iso_hom hWa.isoSpec.symm
  rwa [Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id] at this

/-- **Proposition 6.1.9 of Volume 10 from local denominators.** Let `X` be an integral locally
Noetherian scheme, `c : Y ⟶ ℙⁿ_X` a closed immersion from an integral scheme such that
`f = c ≫ pr₁` is an isomorphism over a nonempty open set, and `J` an ideal sheaf on `X`. Suppose
each point of `X` has an affine open neighbourhood `W` on which `J` is generated by sections `b_j`
with `a w_j = b_j` at the generic point of `Y` for a section `a ≠ 0`, where `w_j` is the pull back
of `T_j / T_k` for a chart `D₊(T_k)` that contains the image of the generic point. Then `J ≠ 0`
and `f` is the blowup of `X` along `J`. -/
theorem isBlowup_of_forall_mul_eq [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
    [IsClosedImmersion c] {U : X.Opens} (hU : (U : Set X).Nonempty)
    [IsIso ((c ≫ pullback.fst (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))) ∣_ U)]
    (J : X.IdealSheafData)
    (hJ : ∀ x : X, ∃ W : X.affineOpens, x ∈ W.1 ∧ ∃ (hW : genericPoint Y ∈
      (c ≫ pullback.fst (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))) ⁻¹ᵁ W.1)
      (k : Fin (n + 1)) (hk : genericPoint Y ∈
        (c ≫ pullback.snd (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))) ⁻¹ᵁ
          chartZ n k) (a : Γ(X, W)) (b : Fin (n + 1) → Γ(X, W)),
      a ≠ 0 ∧ J.ideal W = Ideal.span (Set.range b) ∧ ∀ j, Y.presheaf.germ _ _ hW
        ((c ≫ pullback.fst (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))).app W a) *
          Y.presheaf.germ _ _ hk ((c ≫ pullback.snd (terminal.from X)
            (terminal.from (projectiveSpaceZ.{u} n))).app _ (ratioSection n k j)) =
          Y.presheaf.germ _ _ hW ((c ≫ pullback.fst (terminal.from X)
            (terminal.from (projectiveSpaceZ.{u} n))).app W (b j))) :
    J ≠ ⊥ ∧
      IsBlowup (c ≫ pullback.fst (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))) J := by
  choose W hxW hW k hk a b ha hJW hb using hJ
  have key : ∀ x, Ideal.span (Set.range (b x)) ≠ ⊥ ∧
      IsBlowup ((c ≫ pullback.fst (terminal.from X) (terminal.from (projectiveSpaceZ.{u} n))) ∣_
        (W x).1) (J.comap (W x).1.ι) := fun x => by
    rw [comap_ι_eq_comap_isoSpec J (W x) (hJW x)]
    exact isBlowup_restrict_of_mul_eq c hU (W x) (hW x) (hk x) (ha x) (b x) (hb x)
  refine ⟨fun hJ => ?_, isBlowup_of_iSup_eq_top (fun x => (W x).1) ?_ fun x => (key x).2⟩
  · obtain x : X := Nonempty.some inferInstance
    apply (key x).1
    rw [← hJW x, hJ]
    rfl
  · exact eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxW x⟩

end Main

end Singularity.ProjectiveBirational
