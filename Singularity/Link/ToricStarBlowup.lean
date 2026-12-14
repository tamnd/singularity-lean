/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricResolutionProjective
import Singularity.Link.ToricResolutionSnc
import Singularity.Link.ToricSupportNormalFan
import Singularity.Scheme.NormalizedBlowupLocal
import Singularity.Scheme.NormalizedBlowupProduct
import Singularity.Scheme.ToricNormalizedBlowup

/-!
# Corollary 6.5.4(2) and Theorem 24.3.1: a projective subdivision is a normalized blowup

Let `Σ'` be a fan that subdivides a fan `Σ`, with a support function `φ` (Definition 6.5.1(2)), and let `k` be a field. Corollary 6.5.4(2) of Volume 10 says that the toric morphism `f : X_{Σ'} → X_Σ` is the normalized blowup of `X_Σ` along the ideal sheaf `I'` glued from the ideals `I'_σ = ⊕ {k χ^m : m ≥ dφ on σ}` of the charts `U_σ` (`Singularity.Fan.exists_supportIdealSheaf_normalFan`). This file reduces it to Proposition 6.4.6(2) on one chart, the statement `Singularity.Toric.NormalFanIsNormalizedBlowup`: for a toric cone `σ` and characters `χ^{a_1}, ..., χ^{a_q}` of `k[S_σ]`, the toric morphism `X_{Σ_I} → U_σ` of the normal fan `Σ_I` of the `a_i` is the normalized blowup of `U_σ` along `I = (χ^{a_1}, ..., χ^{a_q})`. That statement is `Singularity.Toric.isNormalizedBlowup_toricMorphism_monomialIdeal` (`Singularity.Toric.normalFanIsNormalizedBlowup`), so Corollary 6.5.4(2) and Theorem 24.3.1 hold with no hypothesis.

## Main results

* `Singularity.IsBlowup.comp_iso_hom`, `Singularity.IsNormalizedBlowup.comp_iso_hom`: a (normalized) blowup followed by an isomorphism of the target is the (normalized) blowup along the transported ideal sheaf.
* `Singularity.Fan.restrictLe`: the fan of the cones of `Σ'` inside a cone `σ`.
* `Singularity.Fan.preimage_opensRange_ι_eq_iSup_restrictLe`: `f^{-1}(U_σ)` is the union of the charts `U_τ` of the cones `τ ⊆ σ` of `Σ'`.
* `Singularity.Fan.exists_iso_restrictLe`: `f^{-1}(U_σ)` is the toric variety of `Σ'` restricted to `σ`, and `f` on it is the toric morphism to `U_σ`.
* `Singularity.Fan.isNormalizedBlowup_of_forall_toricMorphism`: `f` is the normalized blowup along `I` if it is so on every chart, read through the toric varieties of `Σ'` restricted to the cones of `Σ`.
* `Singularity.Fan.isNormalizedBlowup_supportIdealSheaf`: **Corollary 6.5.4(2)**, assuming Proposition 6.4.6(2) on the charts.
* `Singularity.Fan.starSubdivisionIsNormalizedBlowup_of`: the hypothesis `Singularity.Fan.StarSubdivisionIsNormalizedBlowup` of Theorem 24.3.1, from Proposition 6.4.6(2) on the charts, with the support function `starHeight` of Theorem 6.5.3(1).
* `Singularity.Toric.normalFanIsNormalizedBlowup`: Proposition 6.4.6(2) on one chart, from `Singularity.Toric.isNormalizedBlowup_toricMorphism_monomialIdeal`.
* `Singularity.Fan.exists_isNormalizedBlowup_supportIdealSheaf`: **Corollary 6.5.4(2)**.
* `Singularity.Fan.starSubdivisionIsNormalizedBlowup`: Corollary 6.5.4(2) for one star subdivision.
* `Singularity.toric_resolution_isLocallyProjective_isSncDivisor`: **Theorem 24.3.1** (toric resolution), with every claim for one fan `Σ'`.

## The proof

Being the normalized blowup along `I` is local on the target (`Singularity.isNormalizedBlowup_of_iSup_eq_top`), so it is enough to look over each chart `U_σ`, `σ ∈ Σ`. Let `Σ'_σ` be the set of cones of `Σ'` inside `σ`. A point of `X_{Σ'}` over `U_σ` lies in a chart `U_τ` with `τ ⊆ σ` (`Singularity.Fan.exists_mem_range_ι_of_subdivisionMorphism`), so `f^{-1}(U_σ)` is the union of these charts. The toric morphism `X_{Σ'_σ} → X_{Σ'}` maps each chart `U_τ` onto the chart `U_τ` of `X_{Σ'}` and is an isomorphism over it (`Singularity.Fan.isIso_morphismRestrict_iSup`), so `X_{Σ'_σ} ≅ f^{-1}(U_σ)`, and under this isomorphism `f` becomes the toric morphism `X_{Σ'_σ} → U_σ`. The normal fan of `I'_σ` is `Σ'_σ` (`Singularity.Toric.exists_normalFan_supportIdeal`), so Proposition 6.4.6(2) gives the normalized blowup over `U_σ`. For a star subdivision the support function vanishes on the cones not containing `v`, where `I'` is the unit ideal.
-/

open AlgebraicGeometry CategoryTheory Limits Scheme.IdealSheafData Singularity.Algebra

universe u

namespace Singularity

section Iso

variable {X X' Y : Scheme.{u}}

/-- A blowup followed by an isomorphism `e : X ≅ X'` of the target is the blowup of `X'` along the ideal sheaf transported by `e`. -/
theorem IsBlowup.comp_iso_hom {b : Y ⟶ X} {J : X.IdealSheafData} (hb : IsBlowup b J)
    (e : X ≅ X') : IsBlowup (b ≫ e.hom) (J.comap e.inv) where
  locallyNoetherian := hb.locallyNoetherian
  invertible := by
    rw [isInvertibleInverseImage_comap_iff, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact hb.invertible
  universal T _ g hg := by
    obtain ⟨h, hh, hu⟩ := hb.universal T (g ≫ e.inv) (isInvertibleInverseImage_comap_iff.1 hg)
    have hh' : h ≫ b = g ≫ e.inv := hh
    refine ⟨h, ?_, fun h' hh'' => hu h' ?_⟩
    · show h ≫ b ≫ e.hom = g
      rw [← Category.assoc, hh', Category.assoc, e.inv_hom_id, Category.comp_id]
    · have h2 : h' ≫ b ≫ e.hom = g := hh''
      show h' ≫ b = g ≫ e.inv
      rw [← h2, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
  isProper := by
    have := hb.isProper
    infer_instance

/-- A normalized blowup followed by an isomorphism `e : X ≅ X'` of the target is the normalized blowup of `X'` along the ideal sheaf transported by `e`. -/
theorem IsNormalizedBlowup.comp_iso_hom {f : Y ⟶ X} {J : X.IdealSheafData}
    (h : IsNormalizedBlowup f J) (e : X ≅ X') : IsNormalizedBlowup (f ≫ e.hom) (J.comap e.inv) := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := h
  exact ⟨B, b ≫ e.hom, ν, hb.comp_iso_hom e, hν, (Category.assoc _ _ _).symm⟩

/-- If the ideal sheaf `I` pulls back to the unit ideal along `f`, the support of `I` misses the image of `f`. -/
theorem disjoint_support_range_of_comap_eq_top {I : X.IdealSheafData} (f : Y ⟶ X)
    (h : I.comap f = ⊤) : Disjoint (I.support : Set X) (Set.range f) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨y, rfl⟩
  have hy : y ∈ ((I.comap f).support : Set Y) := by
    rw [support_comap, TopologicalSpace.Closeds.coe_preimage]
    exact hx
  rw [h, support_top, TopologicalSpace.Closeds.coe_bot] at hy
  exact hy

end Iso

namespace Toric

/-- **Proposition 6.4.6(2)** of Volume 10, normalized form, as a hypothesis. Let `σ` be a toric cone, `k` a field and `χ^{a_1}, ..., χ^{a_q}` characters of `k[S_σ]`, and let `Σ_I` be a fan whose cones are those of the normal fan of the `a_i` (`Singularity.Toric.normalFan`). Then the toric morphism `X_{Σ_I} → U_σ` is the normalized blowup of `U_σ = Spec k[S_σ]` along the ideal `I = (χ^{a_1}, ..., χ^{a_q})`. -/
def NormalFanIsNormalizedBlowup (k : Type u) [Field k] : Prop :=
  ∀ (r : ℕ) (σ : PointedCone ℝ (Fin r → ℝ)), IsToricCone σ → ∀ (q : ℕ) (a : Fin q → monoid σ)
    (G : Fan r), G.cones = normalFan σ (fun i => (a i : Fin r → ℤ)) →
    ∀ hGσ : ∀ τ ∈ G.cones, τ ≤ σ, IsNormalizedBlowup (G.toricMorphism k σ hGσ)
      (specIdealSheaf (Ideal.span (Set.range fun i => AddMonoidAlgebra.single (a i) (1 : k))))

end Toric

namespace Fan

open Toric

variable {r : ℕ}

/-- The cones of a fan `Σ'` inside a cone `σ` form a fan. -/
theorem isFan_restrictLe (F' : Fan r) (σ : PointedCone ℝ (Fin r → ℝ)) :
    IsFan {τ | τ ∈ F'.cones ∧ τ ≤ σ} :=
  ⟨F'.isFan.1.subset fun _ hτ => hτ.1, fun τ hτ => F'.isFan.2.1 τ hτ.1,
    fun τ hτ ρ hρ => ⟨F'.isFan.2.2.1 τ hτ.1 ρ hρ, hρ.le.trans hτ.2⟩,
    fun τ hτ τ' hτ' => F'.isFan.2.2.2 τ hτ.1 τ' hτ'.1⟩

/-- The fan `Σ'_σ` of the cones of a fan `Σ'` inside a cone `σ`. -/
def restrictLe (F' : Fan r) (σ : PointedCone ℝ (Fin r → ℝ)) : Fan r :=
  ⟨{τ | τ ∈ F'.cones ∧ τ ≤ σ}, isFan_restrictLe F' σ⟩

/-- Every cone of `Σ'_σ` lies in `σ`. -/
theorem restrictLe_le (F' : Fan r) (σ : PointedCone ℝ (Fin r → ℝ)) :
    ∀ τ ∈ (F'.restrictLe σ).cones, τ ≤ σ :=
  fun _ hτ => hτ.2

/-- Every cone of `Σ'_σ` is a cone of `Σ'`. -/
theorem restrictLe_sub (F' : Fan r) (σ : PointedCone ℝ (Fin r → ℝ)) :
    ∀ τ ∈ (F'.restrictLe σ).cones, ∃ ρ ∈ F'.cones, τ ≤ ρ :=
  fun τ hτ => ⟨τ, hτ.1, le_rfl⟩

section Ring

variable (k : Type u) [CommRing k] {F F' : Fan r} (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)

/-- The preimage of the chart `U_σ`, `σ ∈ Σ`, under the toric morphism `f : X_{Σ'} → X_Σ` is the union of the charts `U_τ` of `X_{Σ'}` of the cones `τ ⊆ σ` of `Σ'`. -/
theorem preimage_opensRange_ι_eq_iSup_restrictLe (σ : F.cones) :
    subdivisionMorphism k h ⁻¹ᵁ (F.ι k σ).opensRange =
      ⨆ τ : (F'.restrictLe σ).cones, (F'.ι k ⟨τ, τ.2.1⟩).opensRange := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun τ x hx => ?_)
  · obtain ⟨κ, hκσ, hx'⟩ :=
      exists_mem_range_ι_of_subdivisionMorphism k h σ.2 x (Scheme.Hom.mem_opensRange.1 hx)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨κ, κ.2, hκσ⟩, Scheme.Hom.mem_opensRange.2 hx'⟩
  · obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.1 hx
    show subdivisionMorphism k h (F'.ι k ⟨τ, τ.2.1⟩ y) ∈ (F.ι k σ).opensRange
    rw [← Scheme.Hom.comp_apply, ι_subdivisionMorphism k h ⟨τ, τ.2.1⟩ σ.2 τ.2.2,
      Scheme.Hom.comp_apply]
    exact Scheme.Hom.mem_opensRange.2 ⟨_, rfl⟩

/-- The toric morphism `X_{Σ'_σ} → X_{Σ'}` maps `X_{Σ'_σ}` into the union of the charts `U_τ`, `τ ∈ Σ'_σ`. -/
theorem preimage_iSup_opensRange_ι_restrictLe (σ : PointedCone ℝ (Fin r → ℝ)) :
    subdivisionMorphism k (restrictLe_sub F' σ) ⁻¹ᵁ
      (⨆ τ : (F'.restrictLe σ).cones, (F'.ι k ⟨τ, τ.2.1⟩).opensRange) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨⟨τ, hτ⟩, y₀, hy₀⟩ :=
    Scheme.IsLocallyDirected.ι_jointly_surjective ((F'.restrictLe σ).diagram k) x
  obtain ⟨y, rfl⟩ : ∃ y : toricScheme k τ, (F'.restrictLe σ).ι k ⟨τ, hτ⟩ y = x := ⟨y₀, hy₀⟩
  show subdivisionMorphism k (restrictLe_sub F' σ) ((F'.restrictLe σ).ι k ⟨τ, hτ⟩ y) ∈
    (⨆ τ : (F'.restrictLe σ).cones, (F'.ι k ⟨τ, τ.2.1⟩).opensRange)
  rw [← Scheme.Hom.comp_apply, ι_subdivisionMorphism_self k (restrictLe_sub F' σ) hτ.1 hτ]
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨τ, hτ⟩, Scheme.Hom.mem_opensRange.2 ⟨y, rfl⟩⟩

/-- On the chart `U_τ`, `τ ∈ Σ'_σ`, the composite `X_{Σ'_σ} → X_{Σ'} → X_Σ` is the toric morphism `X_{Σ'_σ} → U_σ` followed by the chart `U_σ → X_Σ`. -/
theorem subdivisionMorphism_restrictLe_comp (σ : F.cones) :
    subdivisionMorphism k (restrictLe_sub F' σ) ≫ subdivisionMorphism k h =
      (F'.restrictLe σ).toricMorphism k σ (restrictLe_le F' σ) ≫ F.ι k σ := by
  refine colimit.hom_ext fun τ => ?_
  change (F'.restrictLe σ).ι k τ ≫ _ ≫ _ = (F'.restrictLe σ).ι k τ ≫ _ ≫ _
  obtain ⟨τ, hτ⟩ := τ
  rw [← Category.assoc, ι_subdivisionMorphism_self k (restrictLe_sub F' σ) hτ.1 hτ,
    ι_subdivisionMorphism k h ⟨τ, hτ.1⟩ σ.2 hτ.2, ← Category.assoc, ι_toricMorphism]

/-- **Corollary 6.5.4(2)**, the chart `U_σ`: the preimage `f^{-1}(U_σ)` of the chart `U_σ`, `σ ∈ Σ`, under the toric morphism `f : X_{Σ'} → X_Σ` is isomorphic to the toric variety `X_{Σ'_σ}` of the cones of `Σ'` inside `σ`, and through this isomorphism and `U_σ ≅ Spec k[S_σ]`, `f` restricted to `f^{-1}(U_σ)` is the toric morphism `X_{Σ'_σ} → U_σ`. -/
theorem exists_iso_restrictLe (σ : F.cones) :
    ∃ Φ : (F'.restrictLe σ).toricVariety k ≅ subdivisionMorphism k h ⁻¹ᵁ (F.ι k σ).opensRange,
      Φ.hom ≫ subdivisionMorphism k h ∣_ (F.ι k σ).opensRange =
        (F'.restrictLe σ).toricMorphism k σ (restrictLe_le F' σ) ≫ (F.ι k σ).isoOpensRange.hom := by
  have hiso := isIso_morphismRestrict_iSup k (restrictLe_sub F' (σ : PointedCone ℝ (Fin r → ℝ)))
    (fun τ : (F'.restrictLe σ).cones => (τ : PointedCone ℝ (Fin r → ℝ))) (fun τ => τ.2.1)
    (fun τ => τ.2)
  let Φ := (Scheme.topIso _).symm ≪≫
    Scheme.isoOfEq _ (preimage_iSup_opensRange_ι_restrictLe k (F' := F') σ).symm ≪≫
    asIso (subdivisionMorphism k (restrictLe_sub F' (σ : PointedCone ℝ (Fin r → ℝ))) ∣_
      ⨆ τ : (F'.restrictLe σ).cones, (F'.ι k ⟨τ, τ.2.1⟩).opensRange) ≪≫
    Scheme.isoOfEq _ (preimage_opensRange_ι_eq_iSup_restrictLe k h σ).symm
  have hΦ : Φ.hom ≫ (subdivisionMorphism k h ⁻¹ᵁ (F.ι k σ).opensRange).ι =
      subdivisionMorphism k (restrictLe_sub F' (σ : PointedCone ℝ (Fin r → ℝ))) := by
    simp only [Φ, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Scheme.isoOfEq_hom_ι,
      morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc, Scheme.toIso_inv_ι_assoc]
  refine ⟨Φ, ?_⟩
  rw [← cancel_mono (F.ι k σ).opensRange.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    hΦ, subdivisionMorphism_restrictLe_comp k h σ, Category.assoc,
    Scheme.Hom.isoOpensRange_hom_ι]

end Ring

variable (k : Type u) [Field k] {F F' : Fan r} (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)

/-- **Corollary 6.5.4(2)**, the chart `U_σ`: if the toric morphism `X_{Σ'_σ} → U_σ` is the normalized blowup of `U_σ` along the restriction of `I` to `U_σ`, then the toric morphism `f : X_{Σ'} → X_Σ` restricted to `f^{-1}(U_σ)` is the normalized blowup of `U_σ` along `I|_{U_σ}`. -/
theorem isNormalizedBlowup_morphismRestrict_of_toricMorphism (I : (F.toricVariety k).IdealSheafData)
    (σ : F.cones)
    (H : IsNormalizedBlowup ((F'.restrictLe σ).toricMorphism k σ (restrictLe_le F' σ))
      (I.comap (F.ι k σ))) :
    IsNormalizedBlowup (subdivisionMorphism k h ∣_ (F.ι k σ).opensRange)
      (I.comap (F.ι k σ).opensRange.ι) := by
  obtain ⟨Φ, hΦ⟩ := exists_iso_restrictLe k h σ
  have hf := (Iso.eq_inv_comp Φ).2 hΦ
  have hI : (I.comap (F.ι k σ)).comap (F.ι k σ).isoOpensRange.inv =
      I.comap (F.ι k σ).opensRange.ι := by
    rw [← comap_comp, Scheme.Hom.isoOpensRange_inv_comp]
  rw [hf, ← hI]
  exact (H.comp_iso_hom (F.ι k σ).isoOpensRange).iso_hom_comp Φ.symm

/-- **Corollary 6.5.4(2)**, local on the charts: the toric morphism `f : X_{Σ'} → X_Σ` is the normalized blowup of `X_Σ` along `I` if, for every `σ ∈ Σ`, the toric morphism `X_{Σ'_σ} → U_σ` of the cones of `Σ'` inside `σ` is the normalized blowup of `U_σ` along the restriction of `I` to the chart `U_σ`. -/
theorem isNormalizedBlowup_of_forall_toricMorphism (I : (F.toricVariety k).IdealSheafData)
    (H : ∀ σ : F.cones, IsNormalizedBlowup
      ((F'.restrictLe σ).toricMorphism k σ (restrictLe_le F' σ)) (I.comap (F.ι k σ))) :
    IsNormalizedBlowup (subdivisionMorphism k h) I :=
  isNormalizedBlowup_of_iSup_eq_top (fun σ : F.cones => (F.ι k σ).opensRange)
    (F.iSup_opensRange_ι k) fun σ =>
      isNormalizedBlowup_morphismRestrict_of_toricMorphism k h I σ (H σ)

/-- **Corollary 6.5.4(2)** of Volume 10, assuming Proposition 6.4.6(2) on the charts (`Singularity.Toric.NormalFanIsNormalizedBlowup`). Let `Σ'` be a fan subdividing the fan `Σ`, with a support function `φ`. There is `d ≥ 1` such that the toric morphism `f : X_{Σ'} → X_Σ` is the normalized blowup of `X_Σ` along the ideal sheaf `I'` glued from the ideals `I'_σ = ⊕ {k χ^m : m ≥ dφ on σ}`, and `I'` is the unit ideal on the chart `U_σ` when `φ = 0` on `σ`. -/
theorem isNormalizedBlowup_supportIdealSheaf (HN : NormalFanIsNormalizedBlowup k)
    {φ : (Fin r → ℝ) → ℝ} (hsub : Subdivides F'.cones F.cones)
    (hφ : IsSupportFunction F'.cones F.cones φ) :
    ∃ d : ℕ, 0 < d ∧ F.IsCompatibleFamily k (fun σ => supportIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) fun u => d * φ u) ∧
      IsNormalizedBlowup (subdivisionMorphism k h)
        (F.idealSheaf k fun σ => supportIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) fun u => d * φ u) ∧
      ∀ σ : F.cones, (∀ u ∈ (σ : PointedCone ℝ (Fin r → ℝ)), φ u = 0) →
        (F.idealSheaf k fun σ => supportIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) fun u => d * φ u).comap (F.ι k σ) = ⊤ := by
  obtain ⟨d, hd, hc, hcomap, htop, hnf⟩ := F.exists_supportIdealSheaf_normalFan k hsub hφ
  refine ⟨d, hd, hc, isNormalizedBlowup_of_forall_toricMorphism k h _ fun σ => ?_, htop⟩
  obtain ⟨q, a, -, hspan, hfan⟩ := hnf σ
  rw [hcomap σ, ← hspan]
  exact HN r σ (F.isFan.2.1 σ σ.2) q a (F'.restrictLe σ) hfan.symm (restrictLe_le F' σ)

/-- Corollary 6.5.4(2) for one star subdivision, the hypothesis `Singularity.Fan.StarSubdivisionIsNormalizedBlowup` of Theorem 24.3.1, from Proposition 6.4.6(2) on the charts (`Singularity.Toric.NormalFanIsNormalizedBlowup`). The star subdivision `Σ^*(v)` subdivides `Σ` (`Singularity.starSubdivisionIsFan`) with the support function `starHeight Σ v` (`Singularity.Toric.isSupportFunction_starHeight`), which vanishes on the cones not containing `v` (`Singularity.Toric.starHeight_eq_zero`), so the ideal sheaf `I'` is the unit ideal on their charts. -/
theorem starSubdivisionIsNormalizedBlowup_of (HN : NormalFanIsNormalizedBlowup k) :
    StarSubdivisionIsNormalizedBlowup k := by
  intro r F F' v h hv hvF hF'
  have hsub : Subdivides F'.cones F.cones := by
    rw [hF']
    exact (starSubdivisionIsFan r F.cones v F.isFan hv hvF).2
  have hφ : IsSupportFunction F'.cones F.cones (starHeight F.cones (toReal v)) := by
    rw [hF']
    exact isSupportFunction_starHeight F.isFan hv
  obtain ⟨d, -, -, hI, htop⟩ := isNormalizedBlowup_supportIdealSheaf k h HN hsub hφ
  exact ⟨_, hI, fun σ hvσ => disjoint_support_range_of_comap_eq_top _
    (htop σ fun u hu => starHeight_eq_zero F.isFan σ.2 hvσ hu)⟩

end Fan

namespace Toric

/-- **Proposition 6.4.6(2)** of Volume 10, normalized form, on one chart: the statement `Singularity.Toric.NormalFanIsNormalizedBlowup` holds over every field, by `Singularity.Toric.isNormalizedBlowup_toricMorphism_monomialIdeal`. -/
theorem normalFanIsNormalizedBlowup (k : Type u) [Field k] : NormalFanIsNormalizedBlowup k :=
  fun _ _ hσ _ a G hG hGσ => isNormalizedBlowup_toricMorphism_monomialIdeal k hσ a G hG hGσ

end Toric

namespace Fan

open Toric

variable {r : ℕ} (k : Type u) [Field k] {F F' : Fan r} (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)

/-- **Corollary 6.5.4(2)** of Volume 10. Let `k` be a field and `Σ'` a fan subdividing the fan `Σ`, with a support function `φ`. There is `d ≥ 1` such that the toric morphism `f : X_{Σ'} → X_Σ` is the normalized blowup of `X_Σ` along the ideal sheaf `I'` glued from the ideals `I'_σ = ⊕ {k χ^m : m ≥ dφ on σ}`, and `I'` is the unit ideal on the chart `U_σ` when `φ = 0` on `σ`. -/
theorem exists_isNormalizedBlowup_supportIdealSheaf {φ : (Fin r → ℝ) → ℝ}
    (hsub : Subdivides F'.cones F.cones) (hφ : IsSupportFunction F'.cones F.cones φ) :
    ∃ d : ℕ, 0 < d ∧ F.IsCompatibleFamily k (fun σ => supportIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) fun u => d * φ u) ∧
      IsNormalizedBlowup (subdivisionMorphism k h)
        (F.idealSheaf k fun σ => supportIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) fun u => d * φ u) ∧
      ∀ σ : F.cones, (∀ u ∈ (σ : PointedCone ℝ (Fin r → ℝ)), φ u = 0) →
        (F.idealSheaf k fun σ => supportIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) fun u => d * φ u).comap (F.ι k σ) = ⊤ :=
  isNormalizedBlowup_supportIdealSheaf k h (normalFanIsNormalizedBlowup k) hsub hφ

/-- Corollary 6.5.4(2) for one star subdivision: the hypothesis `Singularity.Fan.StarSubdivisionIsNormalizedBlowup` of Theorem 24.3.1 holds over every field. -/
theorem starSubdivisionIsNormalizedBlowup : StarSubdivisionIsNormalizedBlowup k :=
  starSubdivisionIsNormalizedBlowup_of k (normalFanIsNormalizedBlowup k)

end Fan

open Toric

variable {r : ℕ}

/-- **Theorem 24.3.1** (toric resolution) of Volume 10.

Let `Σ` be a fan and `k` a field. There is a fan `Σ'` that subdivides `Σ`, consists of regular cones, is projective over `Σ` and contains every regular cone of `Σ`, such that the toric morphism `f : X_{Σ'} → X_Σ` is projective. Moreover `X_{Σ'}` is regular, `f` is an isomorphism over the regular locus of `X_Σ`, `f` is the blowup of `X_Σ` along an ideal sheaf `K` whose support contains no regular point (Corollary 6.5.4(3)), and the complement of the torus in `X_{Σ'}` is an snc divisor. This is `Singularity.toric_resolution_isLocallyProjective` with its hypothesis discharged by `Singularity.Fan.starSubdivisionIsNormalizedBlowup`, together with `Singularity.Fan.isSncDivisor_boundary`. -/
theorem toric_resolution_isLocallyProjective_isSncDivisor (k : Type u) [Field k] (F : Fan r) :
    ∃ (F' : Fan r) (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ), IsRegularFan F'.cones ∧
      Subdivides F'.cones F.cones ∧ IsProjectiveOver F'.cones F.cones ∧
      (∀ σ ∈ F.cones, Toric.IsRegular σ → σ ∈ F'.cones) ∧ IsRegularScheme (F'.toricVariety k) ∧
      IsIso (Fan.subdivisionMorphism k h ∣_ Fan.regularLocusOpens k F) ∧
      (∃ K : (F.toricVariety k).IdealSheafData,
        Disjoint (K.support : Set (F.toricVariety k)) (regularLocus (F.toricVariety k)) ∧
          IsBlowup (Fan.subdivisionMorphism k h) K) ∧
      IsLocallyProjective (Fan.subdivisionMorphism k h) ∧ IsSncDivisor (F'.boundary k) := by
  obtain ⟨F', h, hreg, hsub, hproj, hkeep, hX, hiso, hK, hP⟩ :=
    toric_resolution_isLocallyProjective (Fan.starSubdivisionIsNormalizedBlowup k) F
  exact ⟨F', h, hreg, hsub, hproj, hkeep, hX, hiso, hK, hP, F'.isSncDivisor_boundary hreg⟩

end Singularity
