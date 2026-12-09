/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricVarietyNormal
import Singularity.Scheme.IdealSheafGlue
import Singularity.Scheme.ToricOrbitIdeal
import Singularity.Scheme.ToricSupportIdeal
import Singularity.Surface.Blowup.Exceptional

/-!
# Ideal sheaves on a toric variety

Let `Σ` be a fan and `X_Σ` its toric variety over a commutative ring `k`, glued from the charts `U_σ = Spec k[S_σ]`. A family of ideals `I_σ ⊆ k[S_σ]`, `σ ∈ Σ`, is compatible if `I_σ k[S_τ] = I_τ` whenever `τ ⊆ σ`. This file glues a compatible family to an ideal sheaf on `X_Σ` and applies this to the ideals `I_{τ,σ}` of Proposition 6.4.4(5) and `I'_σ` of Corollary 6.5.4(2) of Volume 10.

## Main results

* `Singularity.Fan.idealSheaf`: the ideal sheaf on `X_Σ` glued from a compatible family `I_σ`.
* `Singularity.Fan.comap_ι_idealSheaf`: its restriction to every chart `U_σ` is the ideal sheaf of `I_σ`.
* `Singularity.Fan.eq_idealSheaf`: it is the only ideal sheaf on `X_Σ` with these restrictions.
* `Singularity.Fan.orbitIdealSheaf`: **Proposition 6.4.4(5)**, first sentence: for `τ ∈ Σ` the ideals `I_{τ,σ}`, `σ ∈ Σ`, glue to an ideal sheaf `I_τ` on `X_Σ` (`Singularity.Fan.comap_ι_orbitIdealSheaf`). We write `V(τ)` for its support.
* `Singularity.Fan.exists_orbitCone`: **Proposition 6.4.4(5)**, last sentence: every point `x ∈ X_Σ` has a smallest cone `τ_x ∈ Σ` with `x ∈ U_{τ_x}`, and `x ∈ V(τ_x)`.
* `Singularity.Fan.exists_supportIdealSheaf`: **Corollary 6.5.4(2)**, the ideal sheaf `I'`: for a fan `Σ'` subdividing `Σ` with a support function `φ`, there is `d ≥ 1` such that the ideals `I'_σ = ⊕ {k χ^m : m ∈ M, m ≥ dφ on σ}` glue to an ideal sheaf `I'` on `X_Σ`, which is the unit ideal on `U_σ` when `φ = 0` on `σ`.

The second sentence of Proposition 6.4.4(5), `k[S_σ]/I_{τ,σ} ≅ k[S_σ ∩ τ^⊥]` for `τ ⊆ σ`, is `Singularity.Toric.orbitQuotientEquiv`.

## The proof

The glued ideal sheaf is `Singularity.glueIdealSheaf` for the charts, which are finitely many quasi-compact open immersions: the pullback of a chart `U_σ` to a chart `U_{σ'}` is the image of the affine scheme `U_{σ ∩ σ'}` (`Singularity.Fan.exists_overlap`). Its hypothesis is that the ideals agree on the overlaps `U_σ ×_{X_Σ} U_{σ'}`. Let `ρ = σ ∩ σ'`. The maps `U_ρ → U_σ` and `U_ρ → U_{σ'}` give a map `p : U_ρ → U_σ ×_{X_Σ} U_{σ'}`. It is an open immersion, since its composite with the projection to `U_σ` is one, and it is onto, since `U_σ ∩ U_{σ'} = U_ρ` in `X_Σ` (`Singularity.Fan.opensRange_ι_inf`). Pulled back along `p`, both ideal sheaves on the overlap become the ideal sheaf of `I_ρ`, by compatibility, so they are equal. For `τ_x`, let `x` be the image of `y ∈ U_σ`. The cone `τ_y` of `y` among the faces of `σ` (`Singularity.Toric.exists_orbitCone`) is a cone of `Σ`, and if `x ∈ U_{σ''}` then `y` lies in the image of `U_{σ ∩ σ''}`, so `τ_y ⊆ σ ∩ σ''`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData Singularity.Toric
  Singularity.Algebra

universe u

namespace Singularity

variable {r : ℕ}

namespace Fan

variable (F : Fan r) (k : Type u) [CommRing k]

/-- A family of ideals `I_σ ⊆ k[S_σ]`, `σ ∈ Σ`, is compatible if `I_σ k[S_τ] = I_τ` whenever `τ ⊆ σ`. -/
def IsCompatibleFamily (I : ∀ σ : F.cones, Ideal (toricRing k (σ : PointedCone ℝ (Fin r → ℝ)))) :
    Prop :=
  ∀ (τ σ : F.cones) (h : τ ≤ σ),
    (I σ).map (faceHom k (σ := (σ : PointedCone ℝ (Fin r → ℝ))) (τ := τ) h) = I τ

/-- The ideal sheaf on `X_Σ` glued from ideals `I_σ ⊆ k[S_σ]`, `σ ∈ Σ`. For a compatible family its restriction to `U_σ` is the ideal sheaf of `I_σ` (`Singularity.Fan.comap_ι_idealSheaf`). -/
noncomputable def idealSheaf (I : ∀ σ : F.cones, Ideal (toricRing k (σ : PointedCone ℝ (Fin r → ℝ)))) :
    (F.toricVariety k).IdealSheafData :=
  glueIdealSheaf (F.ι k) fun σ => specIdealSheaf (I σ)

variable {F k}

/-- The overlap `U_σ ×_{X_Σ} U_{σ'}` of two charts is `U_{σ ∩ σ'}`: the maps `U_{σ ∩ σ'} → U_σ` and `U_{σ ∩ σ'} → U_{σ'}` give a surjective open immersion into it. -/
theorem exists_overlap (σ σ' : F.cones) :
    ∃ p : toricScheme k ((σ : PointedCone ℝ (Fin r → ℝ)) ⊓ σ') ⟶ pullback (F.ι k σ) (F.ι k σ'),
      IsOpenImmersion p ∧ Set.range p = Set.univ ∧
      p ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (faceHom k
        (inf_le_left : (σ : PointedCone ℝ (Fin r → ℝ)) ⊓ σ' ≤ σ)).toRingHom) ∧
      p ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (faceHom k
        (inf_le_right : (σ : PointedCone ℝ (Fin r → ℝ)) ⊓ σ' ≤ σ')).toRingHom) := by
  let ρ : F.cones := ⟨_, F.inf_mem σ.2 σ'.2⟩
  have h₁ : ρ ≤ σ := (inf_le_left : σ.1 ⊓ σ'.1 ≤ σ.1)
  have h₂ : ρ ≤ σ' := (inf_le_right : σ.1 ⊓ σ'.1 ≤ σ'.1)
  let a := Spec.map (CommRingCat.ofHom
    (faceHom k (σ := (σ : PointedCone ℝ (Fin r → ℝ))) (τ := ρ) h₁).toRingHom)
  let b := Spec.map (CommRingCat.ofHom
    (faceHom k (σ := (σ' : PointedCone ℝ (Fin r → ℝ))) (τ := ρ) h₂).toRingHom)
  have ha : a ≫ F.ι k σ = F.ι k ρ := F.faceHom_comp_ι k h₁
  have hb : b ≫ F.ι k σ' = F.ι k ρ := F.faceHom_comp_ι k h₂
  let p : toricScheme k (ρ : PointedCone ℝ (Fin r → ℝ)) ⟶ pullback (F.ι k σ) (F.ι k σ') :=
    pullback.lift a b (ha.trans hb.symm)
  have hp₁ : p ≫ pullback.fst _ _ = a := pullback.lift_fst _ _ _
  have hp₂ : p ≫ pullback.snd _ _ = b := pullback.lift_snd _ _ _
  have : IsOpenImmersion a :=
    isOpenImmersion_faceHom (k := k) (F.isRationalPolyhedral σ) (F.isLatticeFace h₁)
  have : IsOpenImmersion (p ≫ pullback.fst (F.ι k σ) (F.ι k σ')) := by
    rw [hp₁]
    infer_instance
  have : IsOpenImmersion p := IsOpenImmersion.of_comp p (pullback.fst (F.ι k σ) (F.ι k σ'))
  refine ⟨p, this, Set.eq_univ_of_forall fun z => ?_, hp₁, hp₂⟩
  have hx : (pullback.fst (F.ι k σ) (F.ι k σ') ≫ F.ι k σ) z ∈
      (F.ι k σ).opensRange ⊓ (F.ι k σ').opensRange := by
    refine TopologicalSpace.Opens.mem_inf.mpr
      ⟨⟨pullback.fst (F.ι k σ) (F.ι k σ') z, ?_⟩, ⟨pullback.snd (F.ι k σ) (F.ι k σ') z, ?_⟩⟩
    · rw [Scheme.Hom.comp_apply]
    · rw [pullback.condition, Scheme.Hom.comp_apply]
  rw [F.opensRange_ι_inf k (ρ := ρ) rfl] at hx
  obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp hx
  refine ⟨y, ?_⟩
  refine (pullback.fst (F.ι k σ) (F.ι k σ') ≫ F.ι k σ).isOpenEmbedding.injective ?_
  rw [← hy, ← Scheme.Hom.comp_apply, ← Category.assoc, hp₁, ha]

/-- The chart `U_σ → X_Σ` is quasi-compact: its pullback to every chart `U_{σ'}` is the image of the affine scheme `U_{σ ∩ σ'}`. -/
instance quasiCompact_ι (σ : F.cones) : QuasiCompact (F.ι k σ) := by
  have hP : HasAffineProperty @QuasiCompact (fun X _ _ _ ↦ CompactSpace X) :=
    instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  have : ∀ σ', IsAffine ((F.openCover k).X σ') := fun σ' => inferInstanceAs (IsAffine (Spec _))
  refine @HasAffineProperty.of_openCover @QuasiCompact _ hP _ _ _ (F.openCover k) this
    fun σ' => ?_
  change CompactSpace (pullback (F.ι k σ) (F.ι k σ') : Scheme)
  obtain ⟨p, -, hs, -, -⟩ := exists_overlap (k := k) σ σ'
  exact ⟨hs ▸ isCompact_range p.continuous⟩

/-- A compatible family of ideals agrees on the overlap `U_σ ×_{X_Σ} U_{σ'}` of two charts. -/
theorem comap_pullback_eq {I : ∀ σ : F.cones, Ideal (toricRing k (σ : PointedCone ℝ (Fin r → ℝ)))}
    (hI : F.IsCompatibleFamily k I) (σ σ' : F.cones) :
    (specIdealSheaf (I σ)).comap (pullback.fst (F.ι k σ) (F.ι k σ')) =
      (specIdealSheaf (I σ')).comap (pullback.snd (F.ι k σ) (F.ι k σ')) := by
  let ρ : F.cones := ⟨_, F.inf_mem σ.2 σ'.2⟩
  have h₁ : ρ ≤ σ := (inf_le_left : σ.1 ⊓ σ'.1 ≤ σ.1)
  have h₂ : ρ ≤ σ' := (inf_le_right : σ.1 ⊓ σ'.1 ≤ σ'.1)
  obtain ⟨p, _, hs, hp₁, hp₂⟩ := exists_overlap (k := k) σ σ'
  have hsurj : p.opensRange = ⊤ := eq_top_iff.mpr fun z _ =>
    Scheme.Hom.mem_opensRange.mpr (show z ∈ Set.range p by rw [hs]; trivial)
  refine ext_of_comap_eq (ι := PUnit.{1}) (fun _ => p) (by rw [iSup_const]; exact hsurj) fun _ => ?_
  rw [← comap_comp, ← comap_comp, hp₁, hp₂, comap_specIdealSheaf, comap_specIdealSheaf]
  exact congrArg specIdealSheaf ((hI ρ σ h₁).trans (hI ρ σ' h₂).symm)

/-- The restriction of the ideal sheaf glued from a compatible family `I_σ` to the chart `U_σ` is the ideal sheaf of `I_σ`. -/
theorem comap_ι_idealSheaf {I : ∀ σ : F.cones, Ideal (toricRing k (σ : PointedCone ℝ (Fin r → ℝ)))}
    (hI : F.IsCompatibleFamily k I) (σ : F.cones) :
    (F.idealSheaf k I).comap (F.ι k σ) = specIdealSheaf (I σ) := by
  have : Finite F.cones := F.isFan.1.to_subtype
  exact comap_glueIdealSheaf (F.ι k) _ (comap_pullback_eq hI) σ

/-- The ideal sheaf glued from a compatible family `I_σ` is the only ideal sheaf on `X_Σ` whose restriction to every chart `U_σ` is the ideal sheaf of `I_σ`. -/
theorem eq_idealSheaf {I : ∀ σ : F.cones, Ideal (toricRing k (σ : PointedCone ℝ (Fin r → ℝ)))}
    (hI : F.IsCompatibleFamily k I) {J : (F.toricVariety k).IdealSheafData}
    (hJ : ∀ σ, J.comap (F.ι k σ) = specIdealSheaf (I σ)) : J = F.idealSheaf k I :=
  ext_of_comap_eq (F.ι k) (F.iSup_opensRange_ι k) fun σ =>
    (hJ σ).trans (comap_ι_idealSheaf hI σ).symm

/-- The support of the ideal sheaf of an ideal `J` of `R` on `Spec R` is the zero locus of `J`. -/
theorem support_specIdealSheaf {R : Type u} [CommRing R] (J : Ideal R) :
    ((specIdealSheaf J).support : Set (Spec (CommRingCat.of R))) = PrimeSpectrum.zeroLocus J := by
  rw [specIdealSheaf, coe_support_ofIdealTop]
  simp only [Ideal.map, Scheme.zeroLocus_span]
  exact Spec_zeroLocus_eq_zeroLocus (R := CommRingCat.of R) (J : Set R)

variable (F k)

/-- For `τ ∈ Σ`, the ideals `I_{τ,σ} ⊆ k[S_σ]`, `σ ∈ Σ`, form a compatible family. -/
theorem isCompatibleFamily_orbitIdeal (τ : PointedCone ℝ (Fin r → ℝ)) :
    F.IsCompatibleFamily k fun σ => orbitIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) τ :=
  fun ρ σ h => by
  obtain ⟨m, hm, hρ⟩ := F.isLatticeFace h
  exact map_faceHom_orbitIdeal (F.isRationalPolyhedral σ) hm hρ h

/-- The ideal sheaf `I_τ` on `X_Σ` of a cone `τ ∈ Σ` (Proposition 6.4.4(5)), glued from the ideals `I_{τ,σ} = (χ^s : s ∈ S_σ \ τ^⊥)` for `τ ⊆ σ` and `I_{τ,σ} = k[S_σ]` otherwise. Its support is `V(τ)`. -/
noncomputable def orbitIdealSheaf (τ : F.cones) : (F.toricVariety k).IdealSheafData :=
  F.idealSheaf k fun σ =>
    orbitIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) (τ : PointedCone ℝ (Fin r → ℝ))

/-- **Proposition 6.4.4(5)**, first sentence: the restriction of `I_τ` to the chart `U_σ` is the ideal sheaf of `I_{τ,σ}`. -/
theorem comap_ι_orbitIdealSheaf (τ σ : F.cones) :
    (F.orbitIdealSheaf k τ).comap (F.ι k σ) = specIdealSheaf
      (orbitIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) (τ : PointedCone ℝ (Fin r → ℝ))) :=
  comap_ι_idealSheaf (F.isCompatibleFamily_orbitIdeal k τ) σ

/-- **Proposition 6.4.4(5)**, last sentence: every point `x ∈ X_Σ` has a smallest cone `τ_x ∈ Σ` with `x ∈ U_{τ_x}`, and `x ∈ V(τ_x)`, the support of `I_{τ_x}`. -/
theorem exists_orbitCone (x : F.toricVariety k) :
    ∃ τ : F.cones, x ∈ (F.ι k τ).opensRange ∧
      (∀ σ : F.cones, x ∈ (F.ι k σ).opensRange → τ ≤ σ) ∧ x ∈ (F.orbitIdealSheaf k τ).support := by
  obtain ⟨σ, hσ⟩ := TopologicalSpace.Opens.mem_iSup.mp ((F.iSup_opensRange_ι k).ge (Set.mem_univ x))
  obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.mp hσ
  obtain ⟨τ, hτ, ⟨z, hz⟩, -, hz', hmin⟩ := Toric.exists_orbitCone (k := k) (F.isRationalPolyhedral σ) y
  obtain ⟨m, hm, hτm⟩ := id hτ
  let τ' : F.cones := ⟨τ, F.isFan.2.2.1 σ σ.2 τ ⟨toReal m, hm, hτm⟩⟩
  have hτσ : τ' ≤ σ := hτ.le
  have hzy : F.ι k τ' z = F.ι k σ y := by
    rw [← F.faceHom_comp_ι k hτσ]
    exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg (F.ι k σ) hz)
  refine ⟨τ', Scheme.Hom.mem_opensRange.mpr ⟨z, hzy⟩, fun σ'' hσ'' => ?_, ?_⟩
  · let ρ : F.cones := ⟨_, F.inf_mem σ.2 σ''.2⟩
    have hρσ : ρ ≤ σ := (inf_le_left : σ.1 ⊓ σ''.1 ≤ σ.1)
    have hx : F.ι k σ y ∈ (F.ι k σ).opensRange ⊓ (F.ι k σ'').opensRange :=
      TopologicalSpace.Opens.mem_inf.mpr ⟨⟨y, rfl⟩, hσ''⟩
    rw [F.opensRange_ι_inf k (ρ := ρ) rfl] at hx
    obtain ⟨w, hw⟩ := Scheme.Hom.mem_opensRange.mp hx
    have hwy : Spec.map (CommRingCat.ofHom
        (faceHom k (σ := (σ : PointedCone ℝ (Fin r → ℝ))) (τ := ρ) hρσ).toRingHom) w = y := by
      refine (F.ι k σ).isOpenEmbedding.injective ?_
      rw [← Scheme.Hom.comp_apply, F.faceHom_comp_ι k hρσ, hw]
    exact (hmin ρ (F.isLatticeFace hρσ) ⟨w, hwy⟩).trans
      (inf_le_right : σ.1 ⊓ σ''.1 ≤ σ''.1)
  · rw [← hzy]
    have hmem : z ∈ ((F.orbitIdealSheaf k τ').comap (F.ι k τ')).support := by
      rw [comap_ι_orbitIdealSheaf]
      change z ∈ ((specIdealSheaf (orbitIdeal k τ τ)).support :
        Set (Spec (CommRingCat.of (toricRing k τ))))
      rw [support_specIdealSheaf]
      exact hz' z hz
    rwa [support_comap] at hmem

/-- The ideal sheaf of the unit ideal of `R` on `Spec R` is the unit ideal sheaf. -/
theorem specIdealSheaf_top {R : Type u} [CommRing R] : specIdealSheaf (⊤ : Ideal R) = ⊤ :=
  top_unique (le_of_isAffine (by rw [specIdealSheaf, ofIdealTop_ideal, Ideal.map_top, Ideal.map_top]; exact le_top))

/-- **Corollary 6.5.4(2)**, the ideal `I'` on `X_Σ`. Let `Σ'` be a fan subdividing the fan `Σ`, with a support function `φ`. There is `d ≥ 1` such that the ideals `I'_σ = ⊕ {k χ^m : m ∈ M, m ≥ dφ on σ}`, `σ ∈ Σ`, form a compatible family, so they glue to an ideal sheaf `I'` on `X_Σ` whose restriction to every chart `U_σ` is the ideal sheaf of `I'_σ`, and this restriction is the unit ideal sheaf if `φ = 0` on `σ`. -/
theorem exists_supportIdealSheaf {F' : Fan r} {φ : (Fin r → ℝ) → ℝ} (hsub : Subdivides F'.cones F.cones)
    (hφ : IsSupportFunction F'.cones F.cones φ) :
    ∃ d : ℕ, 0 < d ∧
      F.IsCompatibleFamily k (fun σ => supportIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) fun u => d * φ u) ∧
      (∀ σ : F.cones,
        (F.idealSheaf k fun σ => supportIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) fun u => d * φ u).comap (F.ι k σ) =
          specIdealSheaf (supportIdeal k σ fun u => d * φ u)) ∧
      ∀ σ : F.cones, (∀ u ∈ (σ : PointedCone ℝ (Fin r → ℝ)), φ u = 0) →
        (F.idealSheaf k fun σ => supportIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) fun u => d * φ u).comap (F.ι k σ) =
          ⊤ := by
  obtain ⟨d, hd, H⟩ := exists_supportIdeal k F.isFan F'.isFan hsub hφ
  have hc : F.IsCompatibleFamily k
      (fun σ => supportIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) fun u => d * φ u) :=
    fun ρ σ h => (H σ σ.2).2.2.1 ρ (F.isLatticeFace h)
  refine ⟨d, hd, hc, comap_ι_idealSheaf hc, fun σ h0 => ?_⟩
  rw [comap_ι_idealSheaf hc σ, (H σ σ.2).2.2.2 h0, specIdealSheaf_top]

end Fan

end Singularity
