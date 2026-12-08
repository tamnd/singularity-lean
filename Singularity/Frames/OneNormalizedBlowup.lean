/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.NormalizedBlowupComposition
import Singularity.Frames.RegularModel
import Singularity.Scheme.NormalizedBlowupComposite

/-!
# One normalized blowup of the normalization

This file proves Step 2 of the proof of Proposition 12.1.4 of Volume 10 and Step 5 of the proof of Theorem 12.3.1 on one component. Let `Y` be an integral Noetherian scheme with integrally closed local rings, locally of finite type over a field, and `F` a closed nowhere dense set. A normalized blowup along an ideal sheaf with support in `F`, followed by a normalized blowup along an ideal sheaf with support in the preimage of `F`, is again a normalized blowup of `Y` along an ideal sheaf with support in `F`. The ideal is `J J''_d`, for the ideal `J''_d` of Proposition 6.2.10(1) (`normalizedBlowupComposition`), and Proposition 6.2.10(3) (`IsNormalizedBlowup.comp_of_comap_eq`) identifies the composite. The support statement is (12.1.1).

Step 5 applies this three times to the chain `W ⟶ Y₂ ⟶ Y₁ ⟶ X₁ ⟶ X̃` of Step 4 (`GlobalRTrivialInDim.exists_regular_model`), where `X₁ ⟶ X̃` is the normalized blowup along `π`. The book has one blowup fewer, since it applies Theorem 12.1.3 to `Y₁` directly.

## Main results

* `Singularity.IsNormalizedBlowup.exists_comp_of_support_subset`: two normalized blowups over `F` compose to one (Step 2 of Proposition 12.1.4).
* `Singularity.GlobalRTrivialInDim.exists_oneNormalizedBlowup`: Steps 4 and 5 of the proof of Theorem 12.3.1 on one component.
-/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

namespace Singularity

variable {X X₁ X₂ : Scheme.{u}}

/-- Step 2 of the proof of **Proposition 12.1.4** of Volume 10, one application of Proposition 6.2.10. Let `X` be an integral Noetherian scheme with integrally closed local rings, locally of finite type over a field, and `F` a closed nowhere dense set in `X`. Let `p : X₁ ⟶ X` be a normalized blowup along an ideal sheaf `J` with support in `F`, and `q : X₂ ⟶ X₁` a normalized blowup along an ideal sheaf `J'` with support in the preimage of `F`. Then `q ≫ p` is the normalized blowup of `X` along an ideal sheaf with support in `F`. -/
theorem IsNormalizedBlowup.exists_comp_of_support_subset {k : Type u} [Field k] [IsIntegral X]
    [IsNoetherian X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {F : Set X} (hF : IsClosed F) (hFn : IsNowhereDense F) {J : X.IdealSheafData}
    (hJF : (J.support : Set X) ⊆ F) {p : X₁ ⟶ X} (hp : IsNormalizedBlowup p J)
    {J' : X₁.IdealSheafData} (hJ'F : (J'.support : Set X₁) ⊆ p.base ⁻¹' F) {q : X₂ ⟶ X₁}
    (hq : IsNormalizedBlowup q J') :
    ∃ K : X.IdealSheafData, IsNormalizedBlowup (q ≫ p) K ∧ (K.support : Set X) ⊆ F := by
  have hJ := hFn.mono hJF
  have hJ' : IsNowhereDense (J'.support : Set X₁) :=
    (hp.preservesGenericPoints.isNowhereDense_preimage_of_isClosed hF hFn).mono hJ'F
  obtain ⟨d, hd⟩ := normalizedBlowupComposition s hX J hJ X₁ p hp J' hJ'
  obtain ⟨J'', heq, hs⟩ := hd d le_rfl
  have hy : ∀ y, stalkIdeal (J''.comap p) y = stalkIdeal (J.comap p ^ d * J') y := fun y => by
    rw [stalkIdeal_comap, heq, stalkIdeal_mul, stalkIdeal_pow, stalkIdeal_comap]
  have h : J''.comap p = J.comap p ^ d * J' :=
    le_antisymm (le_of_stalkIdeal_le fun y => (hy y).le) (le_of_stalkIdeal_le fun y => (hy y).ge)
  refine ⟨J * J'', hp.comp_of_comap_eq s hX hJ hJ' h hs hq, ?_⟩
  rw [support_mul, TopologicalSpace.Closeds.coe_sup]
  refine Set.union_subset hJF (hs.trans (Set.union_subset hJF ?_))
  rintro _ ⟨y, hy, rfl⟩
  exact hJ'F hy

/-- Steps 4 and 5 of the proof of **Theorem 12.3.1** of Volume 10 on one component. Let `Y` be a normal integral variety over `k` (the normalization `X̃`), `D` an ideal sheaf on `Y` with nowhere dense support (the ideal `π`), and `p₁ : X₁ ⟶ Y` the normalized blowup along `D`, where `X₁` is a normal integral variety of dimension at most `n`, regular off the support of `D 𝒪_{X₁}` (`exists_normalizedBlowup_model`). Assume that the trivial frames in dimension `n` have global property (R). Let `I₁` and `J` be admissible ideal sheaves on `X₁` such that the inverse image of `J` on every normalized blowup along `I₁` is invertible (Step 3, `OneBlowup.exists_step_isInvertibleInverseImage`). Then there are `g : W ⟶ X₁` and an ideal sheaf `K` on `Y` with support in that of `D` such that `g ≫ p₁` is the normalized blowup along `K`, `W` is regular, the preimage of the support of `D` in `W` is the support of an snc divisor, and the inverse images of `D` and `J` on `W` are invertible. -/
theorem GlobalRTrivialInDim.exists_oneNormalizedBlowup {p n : ℕ} {k : Type u} [Field k]
    (hR : GlobalRTrivialInDim p n k) (hD : DominatingDVR.{u})
    (hT : ToricResolutionOfLogRegular.{u}) (Y : Scheme.{u}) (f : Y ⟶ Spec (.of k))
    [IsVariety Y f] [IsIntegral Y] (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {D : Y.IdealSheafData}
    (hDn : IsNowhereDense (D.support : Set Y)) {p₁ : X₁ ⟶ Y} (hp₁ : IsNormalizedBlowup p₁ D)
    [IsVariety X₁ (p₁ ≫ f)] [IsIntegral X₁] (hX₁ : ∀ y : X₁, IsIntegrallyClosed (X₁.presheaf.stalk y))
    (hdim : topologicalKrullDim X₁ ≤ n) (hreg : ((D.comap p₁).support : Set X₁)ᶜ ⊆ regularLocus X₁)
    {I₁ J : X₁.IdealSheafData} (hI₁ : IsAdmissible (D.comap p₁) I₁)
    (hJD : IsAdmissible (D.comap p₁) J)
    (hJ : ∀ (Y₁ : Scheme.{u}) (g : Y₁ ⟶ X₁), IsNormalizedBlowup g I₁ →
      IsInvertibleInverseImage g J) :
    ∃ (W : Scheme.{u}) (g : W ⟶ X₁) (K : Y.IdealSheafData),
      IsNormalizedBlowup (g ≫ p₁) K ∧ (K.support : Set Y) ⊆ D.support ∧ IsRegularScheme W ∧
      (∃ E : W.IdealSheafData, (E.support : Set W) = (g ≫ p₁).base ⁻¹' D.support ∧
        IsSncDivisor E) ∧
      IsInvertibleInverseImage (g ≫ p₁) D ∧ IsInvertibleInverseImage g J := by
  have : IsNoetherian Y := Reduction.isNoetherian_of_isVariety f
  have := IsVariety.finiteType (f := f)
  have hinv := hp₁.isInvertibleInverseImage hDn
  have hπ₁ : ∀ y : X₁, ∃ a ∈ nonZeroDivisors (X₁.presheaf.stalk y),
      stalkIdeal (D.comap p₁) y = Ideal.span {a} := fun y => by
    rw [stalkIdeal_comap]
    exact hinv y
  obtain ⟨Y₁, Y₂, W, g₁, g₂, g', I₂, I', hg₁, hI₂, hg₂, hI', hg', hW, ⟨E, hE, hsnc⟩, hJW⟩ :=
    hR.exists_regular_model hD hT X₁ (p₁ ≫ f) hX₁ hdim (D.comap p₁) hπ₁ hreg hI₁ hJD hJ
  have hF := D.support.isClosed
  obtain ⟨K₁, hK₁, hK₁D⟩ := hp₁.exists_comp_of_support_subset f hY hF hDn subset_rfl
    (fun y hy => (mem_support_comap p₁ D y).1 (hI₁ hy)) hg₁
  obtain ⟨K₂, hK₂, hK₂D⟩ := hK₁.exists_comp_of_support_subset f hY hF hDn hK₁D
    (fun y hy => (mem_support_comap p₁ D (g₁ y)).1 (hI₂ hy)) hg₂
  obtain ⟨K, hK, hKD⟩ := hK₂.exists_comp_of_support_subset f hY hF hDn hK₂D
    (fun y hy => (mem_support_comap p₁ D (g₁ (g₂ y))).1 (hI' hy)) hg'
  have := hp₁.isLocallyNoetherian
  have := hg₁.isLocallyNoetherian
  have := hg₂.isLocallyNoetherian
  have hgen : PreservesGenericPoints ((g' ≫ g₂ ≫ g₁) ≫ p₁) :=
    ((hg'.preservesGenericPoints.comp (hg₂.preservesGenericPoints.comp
      hg₁.preservesGenericPoints))).comp hp₁.preservesGenericPoints
  refine ⟨W, g' ≫ g₂ ≫ g₁, K, by simpa only [Category.assoc] using hK, hKD, hW, ⟨E, ?_, hsnc⟩,
    hgen.isInvertibleInverseImage_of_comp (fun w => (hg'.isNormal w).1) hDn hinv _ rfl, hJW⟩
  rw [hE]
  ext w
  exact mem_support_comap p₁ D (g₁ (g₂ (g' w)))

end Singularity
