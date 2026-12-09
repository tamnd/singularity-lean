/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Gluing ideal sheaves along open immersions

Let `X` be a scheme, `f i : U i ⟶ X` finitely many quasi-compact open immersions and `J i` an ideal sheaf on `U i` for every `i`. Suppose the `J i` agree on the overlaps: the pullbacks of `J i` and `J j` to `U i ×_X U j` are equal. Then there is an ideal sheaf on `X` whose restriction to every `U i` is `J i`. If the `U i` cover `X`, it is the only one. The toric variety `X_Σ` of Section 6.4 of Volume 10 is glued from its charts `U_σ`, and the ideal sheaves `I_τ` of Proposition 6.4.4(5) and `I'` of Corollary 6.5.4(2) are glued from ideals of the rings `k[S_σ]` in this way.

## Main results

* `Singularity.comap_subschemeι`: the pullback of an ideal sheaf to its closed subscheme is zero.
* `Singularity.comap_ker_of_isOpenImmersion`: the restriction of a kernel to an open subscheme is the kernel of the base change.
* `Singularity.le_comap_map`: for `f : U ⟶ X` quasi-compact and `g : V ⟶ X` an open immersion, an ideal sheaf `K` on `V` lies in the restriction to `V` of the push-forward of `I` along `f` if the pullback of `K` to `U ×_X V` lies in the pullback of `I`.
* `Singularity.comap_ι_map`: the push forward along a quasi-compact morphism `f` commutes with restriction to an open set `U` of the target: restricting to `U` and then pushing forward along `f ∣_ U` gives the restriction of the push forward.
* `Singularity.glueIdealSheaf`: the intersection of the push-forwards of the `J i`.
* `Singularity.comap_glueIdealSheaf`: its restriction to `U j` is `J j`.
* `Singularity.ext_of_comap_eq`: two ideal sheaves with the same restrictions to the members of an open cover are equal.

## The proof

The push-forward `S_i` of `J i` along `f i` is the kernel of the closed subscheme `Z_i ⟶ U i ⟶ X` of `J i`. Its restriction to `U j` is the kernel of the base change `q : Z_i ×_X U j ⟶ U j`, so `J j` lies in it exactly when the pullback of `J j` along `q` is zero. The map `q` factors through `U i ×_X U j`, where the pullback of `J j` is that of `J i`, and the pullback of `J i` to `Z_i` is zero. So `J j` lies in the restriction of every `S_i`, hence of their intersection, and the restriction of `S_j` lies in `J j`. Uniqueness is checked on the affine opens `f i (W)` for `W` affine in `U i`, where both ideals are the images of the ideals on `W` under the isomorphism `Γ(U i, W) ≅ Γ(X, f i (W))`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- The pullback of an ideal sheaf to its own closed subscheme is zero. -/
theorem comap_subschemeι (T : X.IdealSheafData) : T.comap T.subschemeι = ⊥ :=
  le_bot_iff.mp (le_map_iff_comap_le.mp (by rw [map_bot, ker_subschemeι]))

/-- Let `f : Y ⟶ X` be quasi-compact and `ι : V ⟶ X` an open immersion. The restriction to `V` of the kernel of `f` is the kernel of the base change of `f` to `V`. -/
theorem comap_ker_of_isOpenImmersion {Y V : Scheme.{u}} (f : Y ⟶ X) [QuasiCompact f]
    (ι : V ⟶ X) [IsOpenImmersion ι] : f.ker.comap ι = (pullback.snd f ι).ker := by
  ext U : 2
  rw [ideal_comap_of_isOpenImmersion, Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f
    (pullback.snd f ι) (pullback.fst f ι) ι (IsPullback.of_hasPullback f ι).flip U]

/-- Let `f : U ⟶ X` be quasi-compact, `g : V ⟶ X` an open immersion, `I` an ideal sheaf on `U` and `K` one on `V`. If the pullback of `K` to `U ×_X V` lies in the pullback of `I`, then `K` lies in the restriction to `V` of the push-forward of `I`. -/
theorem le_comap_map {U V : Scheme.{u}} (f : U ⟶ X) [QuasiCompact f] (g : V ⟶ X)
    [IsOpenImmersion g] {I : U.IdealSheafData} {K : V.IdealSheafData}
    (h : K.comap (pullback.snd f g) ≤ I.comap (pullback.fst f g)) : K ≤ (I.map f).comap g := by
  change K ≤ (I.subschemeι ≫ f).ker.comap g
  rw [comap_ker_of_isOpenImmersion, ← map_bot, le_map_iff_comap_le]
  let φ : pullback (I.subschemeι ≫ f) g ⟶ pullback f g :=
    pullback.lift (pullback.fst _ _ ≫ I.subschemeι) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  have hsnd : pullback.snd (I.subschemeι ≫ f) g = φ ≫ pullback.snd f g :=
    (pullback.lift_snd _ _ _).symm
  have hfst : φ ≫ pullback.fst f g = pullback.fst _ _ ≫ I.subschemeι := pullback.lift_fst _ _ _
  rw [hsnd, comap_comp]
  refine (comap_mono φ h).trans (le_of_eq ?_)
  change (I.comap (pullback.fst f g)).comap φ = ⊥
  rw [← comap_comp, hfst, comap_comp, comap_subschemeι, comap_bot]


/-- Let `f : Y ⟶ X` be quasi-compact, `I` an ideal sheaf on `Y` and `U` an open set of `X`. The restriction to `U` of the push forward of `I` along `f` is the push forward along `f ∣_ U` of the restriction of `I` to `f⁻¹ U`. One inclusion is the Galois connection between pull back and push forward, since `f ∣_ U` followed by the inclusion of `U` is the inclusion of `f⁻¹ U` followed by `f`. For the other, `le_comap_map` reduces it to `Y ×_X U`, which is `f⁻¹ U`. -/
theorem comap_ι_map {Y : Scheme.{u}} (f : Y ⟶ X) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : X.Opens) : (I.map f).comap U.ι = (I.comap (f ⁻¹ᵁ U).ι).map (f ∣_ U) := by
  refine le_antisymm ?_ (le_comap_map f U.ι ?_)
  · rw [le_map_iff_comap_le, ← comap_comp, morphismRestrict_ι, comap_comp]
    exact comap_mono _ (le_map_iff_comap_le.1 le_rfl)
  · rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict f U,
      ← pullbackRestrictIsoRestrict_hom_ι f U, comap_comp, comap_comp]
    exact comap_mono _ (le_map_iff_comap_le.1 le_rfl)
/-- The ideal sheaf on `X` glued from ideal sheaves `J i` on `U i` along maps `f i : U i ⟶ X`: the intersection of the push-forwards of the `J i`. When the `f i` are finitely many quasi-compact open immersions and the `J i` agree on the overlaps, its restriction to every `U i` is `J i` (`Singularity.comap_glueIdealSheaf`). -/
noncomputable def glueIdealSheaf {ι : Type*} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X)
    (J : ∀ i, (U i).IdealSheafData) : X.IdealSheafData :=
  ⨅ i, (J i).map (f i)

/-- Gluing ideal sheaves. Let `f i : U i ⟶ X` be finitely many quasi-compact open immersions and `J i` ideal sheaves on `U i` whose pullbacks to `U i ×_X U j` agree for all `i` and `j`. Then the restriction of `glueIdealSheaf f J` to every `U j` is `J j`. -/
theorem comap_glueIdealSheaf {ι : Type*} [Finite ι] {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (f i)] [∀ i, QuasiCompact (f i)] (J : ∀ i, (U i).IdealSheafData)
    (hJ : ∀ i j, (J i).comap (pullback.fst (f i) (f j)) = (J j).comap (pullback.snd (f i) (f j)))
    (j : ι) : (glueIdealSheaf f J).comap (f j) = J j := by
  refine le_antisymm ((comap_mono (f j) (iInf_le _ j)).trans (comap_map_le (J j) (f j))) ?_
  refine le_def.mpr fun W => ?_
  rw [ideal_comap_of_isOpenImmersion, glueIdealSheaf, ideal_iInf, iInf_apply, Ideal.comap_iInf]
  refine le_iInf fun i => ?_
  have := le_def.mp (le_comap_map (f i) (f j) (hJ i j).ge) W
  rwa [ideal_comap_of_isOpenImmersion] at this

/-- Two ideal sheaves on `X` with the same restrictions to the members `U i` of an open cover of `X` are equal. -/
theorem ext_of_comap_eq {ι : Type*} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) {I I' : X.IdealSheafData}
    (h : ∀ i, I.comap (f i) = I'.comap (f i)) : I = I' := by
  refine ext_of_iSup_eq_top (ι := Σ i, (U i).affineOpens)
    (fun p => ⟨f p.1 ''ᵁ p.2.1, p.2.2.image_of_isOpenImmersion (f p.1)⟩) ?_ fun p => ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hf.ge (Set.mem_univ x))
    obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.mp hi
    obtain ⟨W, hW⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_affineOpens_eq_top (U i)).ge (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, W⟩, ⟨y, hW, rfl⟩⟩
  · have e := congrArg (fun K => K.ideal p.2) (h p.1)
    simp only [ideal_comap_of_isOpenImmersion] at e
    refine Ideal.comap_injective_of_surjective _ (fun y => ⟨((f p.1).appIso p.2.1).hom y, ?_⟩) e
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]

end Singularity
