/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ComponentNormalization
import Singularity.Frames.NormalModel
import Singularity.Frames.OneBlowupMain
import Singularity.Frames.OneNormalizedBlowup
import Singularity.Frames.Principalization
import Singularity.Frames.TrivialFrames
import Singularity.Reduction.Snc
import Singularity.Scheme.BlowupProduct
import Singularity.Surface.Blowup.UniversalGlue

/-!
# Steps 1 to 5 of the proof of Theorem 12.3.1 over the components

This file proves Theorem 12.3.1 of Volume 10 for a pair `(X, B)` over a field `k` from global property (R) of the trivial frames of `(X, B)` (`HasGlobalRTrivialFrames`), and so `OneBlowupMonomialInDim` from that of all trivial frames of bounded dimension, Kato's results `KatoChartNear`, `KatoBoundarySections` and `KatoLogRefinement`, Step 2 of the proof of Theorem 9.1.4 (`LogPBasisAt p`), Lemma 9.1.6(3) (`TaylorCoeffBoundaryGenerated p`) and the two cited results `DominatingDVR` (Appendix A) and `ToricResolutionOfLogRegular` (A.3.4).

The normalization `ν : X̃ ⟶ X` is the disjoint union of the normalizations `Y_Z` of the irreducible components `Z` of `X` (`exists_isNormalization_sigmaDesc`). Each `Y_Z` is a normal integral variety, regular off the support of `π 𝒪_{Y_Z}`, which is nowhere dense, where `π = B 𝒪_X̃`. On `Y_Z`, Steps 1 to 5 give a normalized blowup `W_Z ⟶ Y_Z` along an ideal over the support of `π` (`exists_regular_model` and `IsNormalizedBlowup.exists_oneNormalizedBlowup`), which factors as in Theorem 12.3.1(3), and the scheme form of Lemma 12.2.2, which is Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`), makes it a blowup along an ideal `L_Z` with the same support. The ideals `L_Z` glue to an ideal `J` on `X̃`, since the `Y_Z` are open and closed in `X̃`. Over `Y_Z` the blowup of `X̃` along `J` is the blowup of `Y_Z` along `L_Z`, so it is isomorphic to `W_Z`. So the blowup `W ⟶ X̃` along `J` is regular, the inverse images of `π` and `𝒥` on it are invertible, and the snc divisors on the `W_Z` glue to an snc divisor on `W` with support the preimage of the support of `π`. Proposition 12.2.6 and Lemma 12.3.3 (`OneBlowup.strongResolution_of_hasGlobalR`) finish the proof. The blowup `W` is the disjoint union of the open pieces `W_Z`, so the factorizations on the `W_Z` give part (3) for `W`.

## Main definitions

* `Singularity.IsStableFactorization`: the factorization of Theorem 12.3.1(3) on one component.
* `Singularity.HasGlobalRTrivialFrames`: global property (R) of the trivial frames of a pair `(X, B)` (Definition 12.1.1), the hypothesis of Theorem 12.3.1.
* `Singularity.OneBlowup.OneBlowupInputs`: the inputs of the proof of Theorem 12.3.1 in characteristic `p` that the library does not prove: `KatoChartNear`, `LogPBasisAt` and `KatoBoundarySections` for Proposition 9.3.5(1), `KatoLogRefinement` and `TaylorCoeffBoundaryGenerated` for Step 3, `DominatingDVR` and `ToricResolutionOfLogRegular`.

## Main results

* `Singularity.exists_comap_eq_of_isOpenImmersion`: ideal sheaves on finitely many disjoint open and closed pieces glue.
* `Singularity.isInvertibleInverseImage_of_cover`: invertibility of an inverse image is local on the source.
* `Singularity.IsBlowup.isBlowupOver_comp`: the blowup of an open subscheme is the blowup over that open set.
* `Singularity.TrivialFramesHaveGlobalR.exists_isBlowup_of_isIntegral`: Steps 1 to 5 of the proof of Theorem 12.3.1 on one component, with the scheme form of Lemma 12.2.2 and the factorization of Theorem 12.3.1(3).
* `Singularity.HasGlobalRTrivialFrames.exists_isBlowup_component`: the same on a component of the normalization of a variety.
* `Singularity.GlobalRTrivialInDim.hasGlobalRTrivialFrames`: global property (R) of the trivial frames in dimension at most `n` gives the hypothesis of Theorem 12.3.1 for every pair of dimension at most `n`.
* `Singularity.HasGlobalRTrivialFrames.oneBlowupMonomial`: Theorem 12.3.1 for one pair, with the hypothesis of the book and part (3) on every component.
* `Singularity.GlobalRTrivialInDim.oneBlowupMonomialInDim`: Theorem 12.3.1 over `k` in dimension at most `n`.
* `Singularity.OneBlowup.OneBlowupInputs.oneBlowupMonomialInDim`: Theorem 12.3.1 over an F-finite field `k` from `OneBlowupInputs`.
* `Singularity.OneBlowup.strongResolutionOfGlobalR_of_inputs`: `StrongResolutionOfGlobalRFFiniteInDim` from `OneBlowupInputs`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open Scheme.IdealSheafData
open Singularity.Components Singularity.Reduction

universe u

namespace Singularity

section Glue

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

end Glue

/-- Part (3) of **Theorem 12.3.1** of Volume 10 on one component. Let `Y` be a scheme (a component of the normalization `X̃`), `D` an ideal sheaf on `Y` (the ideal `π`), `𝒥` an ideal sheaf on `Y` and `h : W ⟶ Y` a morphism. Then `h` factors as `g' ≫ ρ ≫ g₀ ≫ p₁`, the chain `W ⟶ X_{1,I_1} ⟶ X_{1,I} ⟶ X₁ ⟶ Y` of Step 8 of the proof, where `p₁ : X₁ ⟶ Y` is the normalized blowup along `D`, `g₀` the normalized blowup along a stable ideal `I` of the trivial frame on `X₁` with `I ▷_w 𝒥 𝒪_{X₁}` at every point `w` of the link (for the trivial frame, stable means admissible), and `ρ` and `g'` are normalized blowups along ideals generated near every point by boundary sections for `D`. -/
def IsStableFactorization (p : ℕ) {Y W : Scheme.{u}} (D 𝒥 : Y.IdealSheafData) (h : W ⟶ Y) :
    Prop :=
  ∃ (X₁ Z₀ Y₁ : Scheme.{u}) (p₁ : X₁ ⟶ Y) (g₀ : Z₀ ⟶ X₁) (ρ : Y₁ ⟶ Z₀) (g' : W ⟶ Y₁)
    (I : X₁.IdealSheafData) (T : Z₀.IdealSheafData) (I' : Y₁.IdealSheafData),
    h = g' ≫ ρ ≫ g₀ ≫ p₁ ∧ IsNormalizedBlowup p₁ D ∧ IsNormalizedBlowup g₀ I ∧
    IsAdmissible (D.comap p₁) I ∧
    (∀ w : LinkPoint X₁ (D.comap p₁), ControlsAt p (D.comap p₁) I (𝒥.comap p₁) w.toBethPoint) ∧
    IsNormalizedBlowup ρ T ∧ IsGeneratedByBoundarySections ((D.comap p₁).comap g₀) T ∧
    IsNormalizedBlowup g' I' ∧ IsGeneratedByBoundarySections ((D.comap p₁).comap (ρ ≫ g₀)) I'

/-- Steps 1 to 5 of the proof of **Theorem 12.3.1** of Volume 10 on one component, with the scheme form of Lemma 12.2.2 and the factorization of Theorem 12.3.1(3). Let `Y` be a normal integral variety over `k` (a component of the normalization), `D` an ideal sheaf on `Y` with nowhere dense support off which `Y` is regular (the ideal `π`), and `𝒥` an ideal sheaf with support in that of `D`. Let `k` be F-finite of characteristic `p`, and assume that the trivial frames over `(Y, D)` have global property (R) (`TrivialFramesHaveGlobalR`), and the inputs of `exists_regular_model`. Then there is a blowup `h : W ⟶ Y` along an ideal sheaf `L` with support in that of `D`, such that `W` is regular, the preimage of the support of `D` is the support of an snc divisor, and the inverse images of `D` and `𝒥` on `W` are invertible. Moreover `h` factors as in Theorem 12.3.1(3) (`IsStableFactorization`).

The normalized blowup `p₁` is Step 1 (`exists_normalizedBlowup_model`). Global property (R) gives `I` (Step 2), Steps 2 to 4 (`exists_regular_model`) give `g₀`, `ρ` and `g'`, and Step 5 (`IsNormalizedBlowup.exists_oneNormalizedBlowup`) makes `h` the normalized blowup along an ideal `K` over the support of `D`. By Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`), this is the blowup along the integral closure of a power of `K`, which has the support of `K`. -/
theorem TrivialFramesHaveGlobalR.exists_isBlowup_of_isIntegral {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] {Y : Scheme.{u}} {f : Y ⟶ Spec (.of k)} [IsVariety Y f]
    [IsIntegral Y] {D : Y.IdealSheafData} (hR : TrivialFramesHaveGlobalR p f D)
    (hk : IsFFiniteField k p) (hCN : KatoChartNear.{u} p) (hP : LogPBasisAt.{u} p)
    (hKS : KatoBoundarySections.{u}) (hKR : KatoLogRefinement.{u})
    (hTc : TaylorCoeffBoundaryGenerated.{u} p) (hD : DominatingDVR.{u})
    (hT : ToricResolutionOfLogRegular.{u}) (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hDn : IsNowhereDense (D.support : Set Y))
    (hreg : (D.support : Set Y)ᶜ ⊆ regularLocus Y) {𝒥 : Y.IdealSheafData}
    (h𝒥 : (𝒥.support : Set Y) ⊆ D.support) :
    ∃ (W : Scheme.{u}) (h : W ⟶ Y) (L : Y.IdealSheafData), IsBlowup h L ∧
      (L.support : Set Y) ⊆ D.support ∧ IsRegularScheme W ∧
      (∃ E : W.IdealSheafData, (E.support : Set W) = h.base ⁻¹' D.support ∧ IsSncDivisor E) ∧
      IsInvertibleInverseImage h D ∧ IsInvertibleInverseImage h 𝒥 ∧
      IsStableFactorization p D 𝒥 h := by
  have : IsNoetherian Y := isNoetherian_of_isVariety f
  have := IsVariety.finiteType (f := f)
  obtain ⟨X₁, p₁, hp₁, hπ₁, _, _, hX₁, -, hreg₁⟩ :=
    exists_normalizedBlowup_model f hY hDn hreg
  have : IsNoetherian X₁ := isNoetherian_of_isVariety (p₁ ≫ f)
  have hJ : IsAdmissible (D.comap p₁) (𝒥.comap p₁) := fun y hy =>
    (mem_support_comap p₁ D y).2 (h𝒥 ((mem_support_comap p₁ 𝒥 y).1 hy))
  obtain ⟨I, hI, hcontrol⟩ :=
    LinkFrame.exists_controls_of_trivialFrame (hR X₁ p₁ hp₁ hX₁ hπ₁ hreg₁) hJ
  obtain ⟨Z₀, Y₁, W, g₀, ρ, g', T, I', hg₀, hρ, hTgen, hTD, hg', hI'gen, hI'D, hW, ⟨E, hE, hsnc⟩,
    hg𝒥⟩ := exists_regular_model hk hCN hP hKS hKR hTc hD hT X₁ (p₁ ≫ f) hX₁ hπ₁ hreg₁ hI hJ
      hcontrol
  obtain ⟨K, hK, hKD⟩ := hp₁.exists_oneNormalizedBlowup f hY hDn
    (fun y hy => (mem_support_comap p₁ D y).1 (hI hy)) hg₀
    (fun y hy => (mem_support_comap p₁ D (g₀ y)).1 (hTD hy)) hρ
    (fun y hy => (mem_support_comap p₁ D (g₀ (ρ y))).1 (hI'D hy)) hg'
  obtain ⟨e, he, hbl⟩ := hK.exists_isBlowup_integralClosurePowSheaf f hY (hDn.mono hKD)
  have := hp₁.isLocallyNoetherian
  refine ⟨W, g' ≫ ρ ≫ g₀ ≫ p₁, integralClosurePowSheaf K e, (hbl e le_rfl).1, ?_, hW,
    ⟨E, ?_, hsnc⟩, hK.preservesGenericPoints.isInvertibleInverseImage_of_comp
      (fun w => (hg'.isNormal w).1) hDn (hp₁.isInvertibleInverseImage hDn) (g' ≫ ρ ≫ g₀) rfl,
    by simpa only [Category.assoc] using isInvertibleInverseImage_comap_iff.1 hg𝒥,
    X₁, Z₀, Y₁, p₁, g₀, ρ, g', I, T, I', rfl, hp₁, hg₀, hI, hcontrol, hρ, hTgen, hg', hI'gen⟩
  · rw [support_integralClosurePowSheaf K he.ne']
    exact hKD
  · rw [hE]
    ext w
    exact mem_support_comap p₁ D (g₀ (ρ (g' w)))

/-- Global property (R) of the trivial frames of the pair `(X, B)` (Definition 12.1.1 of Volume 10), the hypothesis of Theorem 12.3.1. Let `ν_Z : Y_Z ⟶ X_Z` be normalizations of the irreducible components `X_Z` of `X`, so that their disjoint union is the normalization `X̃` of `X` (`exists_isNormalization_sigmaDesc`). For every `Z`, the trivial frames over `Y_Z` with the inverse image of `B` have global property (R) (`TrivialFramesHaveGlobalR`). These are the trivial frames on the connected components of the model `X₁`, the normalized blowup of `X̃` along `B 𝒪_X̃`. -/
def HasGlobalRTrivialFrames (p : ℕ) {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) (B : X.IdealSheafData) : Prop :=
  ∀ (Y : irreducibleComponents X → Scheme.{u})
    (ν : ∀ Z : irreducibleComponents X, Y Z ⟶ X.irreducibleComponent Z.1 Z.2),
    (∀ Z, IsNormalization (ν Z)) → ∀ Z, TrivialFramesHaveGlobalR p
      ((ν Z ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f)
      (B.comap (ν Z ≫ X.irreducibleComponentι Z.1 Z.2))

/-- Global property (R) of the trivial frames over `k` in dimension at most `n` gives the hypothesis of Theorem 12.3.1 for every pair `(X, B)` with `X` of dimension at most `n`. A normalized blowup `X₁` of a component `Y_Z` of the normalization has dimension at most that of `Y_Z`, since it is an isomorphism over the complement of the support of `B 𝒪_{Y_Z}`, which is dense (`IsNormalization.componentVariety`). So `n(A) ≤ dim X₁ ≤ n` for the trivial frame `A` on `X₁` (`LinkFrame.n_le_of_topologicalKrullDim_le`). -/
theorem GlobalRTrivialInDim.hasGlobalRTrivialFrames {p n : ℕ} {k : Type u} [Field k]
    (hR : GlobalRTrivialInDim p n k) {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety X f]
    [IsNoetherian X] (hX : topologicalKrullDim X ≤ n) {B : X.IdealSheafData}
    (hint : interior (B.support : Set X) = ∅) : HasGlobalRTrivialFrames p f B := by
  intro Y ν hν Z X₁ p₁ hp₁ _ _ hX₁ hπ hreg
  set g := (ν Z ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f
  obtain ⟨_, hdim, hDn⟩ := (hν Z).componentVariety f hint
  have := IsVariety.reduced (f := f)
  have := (hν Z).isIntegral
  have : IsNoetherian (Y Z) := isNoetherian_of_isVariety g
  have := hp₁.isIso_restrict_supportCompl (hν Z).isIntegrallyClosed
  have := IsVariety.finiteType (f := p₁ ≫ g)
  have hne : (supportCompl (B.comap (ν Z ≫ X.irreducibleComponentι Z.1 Z.2)) :
      Set (Y Z)).Nonempty :=
    (interior_eq_empty_iff_dense_compl.1 ((support _).isClosed.isNowhereDense_iff.1 hDn)).nonempty
  exact hR _ (LinkFrame.isTrivial_trivialFrame _ _ hX₁ _ hπ hreg)
    (LinkFrame.n_le_of_topologicalKrullDim_le _
      (((topologicalKrullDim_le_of_isIso_restrict (p₁ ≫ g) p₁ _ hne).trans hdim).trans hX))

/-- Steps 1 to 5 of the proof of **Theorem 12.3.1** of Volume 10 on one component of the normalization. Let `X` be a variety over `k` whose trivial frames for the boundary `B` have global property (R), where `B` contains the singular locus and has empty interior, and `𝒥` an ideal sheaf with `V(𝒥) ⊆ B`. Let `ν : ∐ Y ⟶ X` restrict on `Y Z` to the normalization of the component `Z` of `X`, and be an isomorphism off `B`. Then over `Y Z` there is a blowup `W ⟶ Y Z` as in `TrivialFramesHaveGlobalR.exists_isBlowup_of_isIntegral` for the inverse images of `B` and `𝒥`, with the factorization of Theorem 12.3.1(3). The support of the inverse image of `B` on `Y Z` is nowhere dense (`IsNormalization.componentVariety`). -/
theorem HasGlobalRTrivialFrames.exists_isBlowup_component {p : ℕ} [Fact p.Prime] {k : Type u}
    [Field k] [CharP k p] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsVariety X f] [IsNoetherian X]
    {B : X.IdealSheafData} (hR : HasGlobalRTrivialFrames p f B) (hk : IsFFiniteField k p)
    (hCN : KatoChartNear.{u} p) (hP : LogPBasisAt.{u} p) (hKS : KatoBoundarySections.{u})
    (hKR : KatoLogRefinement.{u}) (hTc : TaylorCoeffBoundaryGenerated.{u} p)
    (hD : DominatingDVR.{u}) (hT : ToricResolutionOfLogRegular.{u})
    (hB : (regularLocus X)ᶜ ⊆ B.support) (hint : interior (B.support : Set X) = ∅)
    {𝒥 : X.IdealSheafData} (h𝒥B : (𝒥.support : Set X) ⊆ B.support)
    {Y : irreducibleComponents X → Scheme.{u}}
    (νc : ∀ Z : irreducibleComponents X, Y Z ⟶ X.irreducibleComponent Z.1 Z.2)
    (hνc : ∀ Z, IsNormalization (νc Z)) {ν : ∐ Y ⟶ X} [IsIso (ν ∣_ supportCompl B)]
    (hι : ∀ Z, Sigma.ι Y Z ≫ ν = νc Z ≫ X.irreducibleComponentι Z.1 Z.2)
    (Z : irreducibleComponents X) :
    ∃ (W : Scheme.{u}) (h : W ⟶ Y Z) (L : (Y Z).IdealSheafData), IsBlowup h L ∧
      (L.support : Set (Y Z)) ⊆ ((B.comap ν).comap (Sigma.ι Y Z)).support ∧ IsRegularScheme W ∧
      (∃ E : W.IdealSheafData,
        (E.support : Set W) = h.base ⁻¹' ((B.comap ν).comap (Sigma.ι Y Z)).support ∧
        IsSncDivisor E) ∧
      IsInvertibleInverseImage h ((B.comap ν).comap (Sigma.ι Y Z)) ∧
      IsInvertibleInverseImage h ((𝒥.comap ν).comap (Sigma.ι Y Z)) ∧
      IsStableFactorization p ((B.comap ν).comap (Sigma.ι Y Z)) ((𝒥.comap ν).comap (Sigma.ι Y Z))
        h := by
  have hregX := compl_support_comap_subset_regularLocus_of_isIso (f := ν) (I := B) subset_rfl
    (Set.compl_subset_comm.1 hB)
  have := IsVariety.reduced (f := f)
  have := (hνc Z).isIntegral
  obtain ⟨_, -, hDn⟩ := (hνc Z).componentVariety f hint
  simp only [← Scheme.IdealSheafData.comap_comp, hι Z]
  have hregZ : ((B.comap (νc Z ≫ X.irreducibleComponentι Z.1 Z.2)).support : Set (Y Z))ᶜ ⊆
      regularLocus (Y Z) := fun y hy =>
    mem_regularLocus_of_isIso_stalkMap (Sigma.ι Y Z) y (hregX fun h => hy (by
      rw [← hι Z, Scheme.IdealSheafData.comap_comp]
      exact (mem_support_comap _ _ y).2 h))
  exact (hR Y νc hνc Z).exists_isBlowup_of_isIntegral hk hCN hP hKS hKR hTc hD hT
    (hνc Z).isIntegrallyClosed hDn hregZ fun y hy =>
      (mem_support_comap _ B y).2 (h𝒥B ((mem_support_comap _ 𝒥 y).1 hy))

/-- **Theorem 12.3.1** of Volume 10 for one pair. Let `X` be a variety over `k` and `B` a boundary that contains the singular locus and has empty interior, such that every trivial frame of `(X, B)` has global property (R) (`HasGlobalRTrivialFrames`). Assume Kato's results `KatoChartNear`, `KatoBoundarySections` and `KatoLogRefinement`, Step 2 of the proof of Theorem 9.1.4 (`LogPBasisAt p`) and Lemma 9.1.6(3) (`TaylorCoeffBoundaryGenerated p`), with `k` F-finite of characteristic `p`, and the cited results `DominatingDVR` and `ToricResolutionOfLogRegular`. Then for an ideal sheaf `𝒥` with `V(𝒥) ⊆ B`, one blowup `σ : W ⟶ X` along an ideal sheaf with the support of `B` makes `X` regular, the preimage of `B` an snc divisor and `𝒥` monomial along it. Moreover (part (3)) `σ = b ≫ ν` for the normalization `ν : ∐ Y ⟶ X`, the disjoint union of the normalizations `Y Z` of the components of `X`, and `W` is the disjoint union of the open pieces `W Z = b⁻¹(Y Z)`, on each of which `b` factors as in `IsStableFactorization` for the inverse images of `B` and `𝒥`. These factorizations make up the factorization `W ⟶ X_{1,I} ⟶ X₁ ⟶ X̃ ⟶ X` of the book, whose `X₁` is the disjoint union of the normalized blowups of the `Y Z`.

The normalization `ν : X̃ ⟶ X` is the disjoint union of the normalizations `Y_Z` of the components of `X`. On each `Y_Z`, `HasGlobalRTrivialFrames.exists_isBlowup_component` gives a blowup `W_Z ⟶ Y_Z` along an ideal `L_Z`. The `L_Z` glue to an ideal `J` on `X̃` (`exists_comap_eq_of_isOpenImmersion`), and over `Y_Z` the blowup `W ⟶ X̃` along `J` is isomorphic to `W_Z` (`IsBlowup.isBlowupOver_comp`). The properties of the `W_Z` and the snc divisors on them pass to `W`, and Proposition 12.2.6 with Lemma 12.3.3 (`OneBlowup.strongResolution_of_hasGlobalR`) finishes the proof. -/
theorem HasGlobalRTrivialFrames.oneBlowupMonomial {p : ℕ} [Fact p.Prime] {k : Type u} [Field k]
    [CharP k p] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsVariety X f] [IsNoetherian X]
    {B : X.IdealSheafData} (hR : HasGlobalRTrivialFrames p f B) (hk : IsFFiniteField k p)
    (hCN : KatoChartNear.{u} p) (hP : LogPBasisAt.{u} p) (hKS : KatoBoundarySections.{u})
    (hKR : KatoLogRefinement.{u}) (hTc : TaylorCoeffBoundaryGenerated.{u} p)
    (hD : DominatingDVR.{u}) (hT : ToricResolutionOfLogRegular.{u})
    (hB : (regularLocus X)ᶜ ⊆ B.support) (hint : interior (B.support : Set X) = ∅)
    {𝒥 : X.IdealSheafData}
    (h𝒥B : (𝒥.support : Set X) ⊆ B.support) :
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (𝔞 : X.IdealSheafData),
      (𝔞.support : Set X) = B.support ∧ IsBlowup π 𝔞 ∧ IsRegularScheme W ∧ IsProper π ∧
        (∃ E : W.IdealSheafData, (E.support : Set W) = π.base ⁻¹' (B.support : Set X) ∧
          IsSncDivisor E ∧ ∀ y : W, IsMonomialIn (stalkIdeal E y) (pullbackIdealAt π 𝒥 y)) ∧
        ∃ (Y : irreducibleComponents X → Scheme.{u}) (ν : ∐ Y ⟶ X) (b : W ⟶ ∐ Y),
          IsNormalization ν ∧ π = b ≫ ν ∧ ∀ Z, ∃ (V : Scheme.{u}) (φ : V ⟶ W) (h : V ⟶ Y Z),
            IsOpenImmersion φ ∧ Set.range φ = b.base ⁻¹' Set.range (Sigma.ι Y Z) ∧
            φ ≫ b = h ≫ Sigma.ι Y Z ∧
            IsStableFactorization p ((B.comap ν).comap (Sigma.ι Y Z))
              ((𝒥.comap ν).comap (Sigma.ι Y Z)) h := by
  have := IsVariety.reduced (f := f)
  have : Finite (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  obtain ⟨Y, νc, hνc, hν⟩ := exists_isNormalization_sigmaDesc f
  have hι : ∀ Z, Sigma.ι Y Z ≫ (Sigma.desc fun Z => νc Z ≫ X.irreducibleComponentι Z.1 Z.2) =
      νc Z ≫ X.irreducibleComponentι Z.1 Z.2 := fun Z => Sigma.ι_comp_desc _ Z
  generalize (Sigma.desc fun Z => νc Z ≫ X.irreducibleComponentι Z.1 Z.2) = ν at hν hι
  have := hν.isFinite
  have := hν.isLocallyNoetherian
  have := OneBlowup.isIso_restrict_supportCompl_of_isNormalization hν hB
  obtain ⟨s, hs, hQe⟩ := OneBlowup.exists_pow_comap_le_comap_conductorSheaf hν hB
  -- Steps 1 to 5 on each component `Y Z` of the normalization.
  have hcomp := hR.exists_isBlowup_component hk hCN hP hKS hKR hTc hD hT hB hint h𝒥B νc hνc hι
  choose W h L hbl hLD hW hE hhπ hh𝒥 hfac using hcomp
  choose E hEs hsnc using hE
  -- The ideals `L Z` glue to `J`, and the blowup `b` along `J` restricts to `h Z` over `Y Z`.
  obtain ⟨J, hJL⟩ := exists_comap_eq_of_isOpenImmersion (fun Z => Sigma.ι Y Z)
    isClosed_range_sigmaι (fun _ _ x y hxy => eq_of_sigmaι_eq x y hxy) L
  obtain ⟨W', b, hb⟩ := exists_isBlowup J
  have := hb.isProper
  have hφ : ∀ Z, ∃ φ : W Z ⟶ W', IsOpenImmersion φ ∧ φ ≫ b = h Z ≫ Sigma.ι Y Z ∧
      Set.range φ = b.base ⁻¹' Set.range (Sigma.ι Y Z) := fun Z => by
    obtain ⟨e, he⟩ := (IsBlowup.isBlowupOver_comp (Sigma.ι Y Z)
      (by rw [hJL Z]; exact hbl Z)).exists_iso (hb.restrict (Sigma.ι Y Z).opensRange)
    refine ⟨e.hom ≫ (b ⁻¹ᵁ (Sigma.ι Y Z).opensRange).ι, inferInstance,
      by rw [Category.assoc, he], ?_⟩
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, e.hom.surjective.range_eq,
      Set.image_univ, Scheme.Opens.range_ι]
    rfl
  choose φ hφo hφb hφr using hφ
  have : ∀ Z, IsOpenImmersion (φ Z) := hφo
  have hφpt : ∀ Z v, b (φ Z v) = Sigma.ι Y Z (h Z v) := fun Z v => by
    rw [← Scheme.Hom.comp_apply, hφb Z, Scheme.Hom.comp_apply]
  have hcover : ∀ w : W', ∃ Z v, φ Z v = w := fun w => by
    obtain ⟨Z, x, hx⟩ := exists_sigmaι_eq (b w)
    obtain ⟨v, hv⟩ : w ∈ Set.range (φ Z) := by
      rw [hφr Z]
      exact ⟨x, hx⟩
    exact ⟨Z, v, hv⟩
  obtain ⟨E', hE'⟩ := exists_comap_eq_of_isOpenImmersion φ
    (fun Z => by
      rw [hφr Z]
      exact (isClosed_range_sigmaι Z).preimage b.continuous)
    (fun Z Z' v v' hv => eq_of_sigmaι_eq (h Z v) (h Z' v') (by rw [← hφpt, ← hφpt, hv])) E
  have hJπ : (J.support : Set ↥(∐ Y)) ⊆ (B.comap ν).support := fun x hx => by
    obtain ⟨Z, y, rfl⟩ := exists_sigmaι_eq x
    have hy : y ∈ (L Z).support := by
      rw [← hJL Z]
      exact (mem_support_comap _ _ y).2 hx
    exact (mem_support_comap _ _ y).1 (hLD Z hy)
  have hEs' : (E'.support : Set W') = b.base ⁻¹' (B.comap ν).support := by
    ext w
    obtain ⟨Z, v, rfl⟩ := hcover w
    rw [SetLike.mem_coe, Set.mem_preimage, SetLike.mem_coe, ← mem_support_comap (φ Z) E' v,
      hE' Z, ← SetLike.mem_coe, hEs Z, Set.mem_preimage, SetLike.mem_coe, mem_support_comap,
      hφpt]
  have hsnc' : IsSncDivisor E' := fun w => by
    obtain ⟨Z, v, rfl⟩ := hcover w
    have hv := hsnc Z v
    rw [← hE' Z, stalkIdeal_comap, pullbackIdealAt] at hv
    let e := (asIso ((φ Z).stalkMap v)).commRingCatIsoToRingEquiv
    have hv' : IsSncAt ((stalkIdeal E' (φ Z v)).map e) := hv
    have he : ((stalkIdeal E' (φ Z v)).map e).map e.symm = stalkIdeal E' (φ Z v) :=
      Ideal.map_of_equiv e
    rw [← he]
    exact hv'.map_ringEquiv e.symm
  have hEB : ∀ y, stalkIdeal E' y ≤ (pullbackIdealAt (b ≫ ν) B y).radical := fun y => by
    rw [← stalkIdeal_comap]
    refine OneBlowup.stalkIdeal_le_radical_of_support_subset (fun w hw => ?_) y
    rw [SetLike.mem_coe, mem_support_comap, Scheme.Hom.comp_apply] at hw
    rw [hEs', Set.mem_preimage, SetLike.mem_coe, mem_support_comap]
    exact hw
  have hbπ : IsInvertibleInverseImage b (B.comap ν) :=
    isInvertibleInverseImage_of_cover φ hcover fun Z => by
      rw [hφb Z]
      exact isInvertibleInverseImage_comap_iff.1 (hhπ Z)
  have hW' : IsRegularScheme W' := fun w => by
    obtain ⟨Z, v, rfl⟩ := hcover w
    exact mem_regularLocus_of_isIso_stalkMap' (φ Z) v (hW Z v)
  have hb𝒥 : IsInvertibleInverseImage (b ≫ ν) 𝒥 :=
    isInvertibleInverseImage_of_cover φ hcover fun Z => by
      rw [← Category.assoc, hφb Z]
      exact isInvertibleInverseImage_comap_iff.1 (isInvertibleInverseImage_comap_iff.1 (hh𝒥 Z))
  obtain ⟨𝔞, h𝔞, hbl𝔞, -, hp𝔞, hmono⟩ := OneBlowup.strongResolution_of_hasGlobalR
    hν.surjective (Set.ext fun x => mem_support_comap ν B x) hs (fun x => stalkIdeal_pow _ _ x)
    (fun x => stalkIdeal_mul _ _ x) hQe hJπ hb hbπ hW' hEs' hsnc' hEB h𝒥B hb𝒥
  exact ⟨W', b ≫ ν, 𝔞, h𝔞, hbl𝔞, hW', hp𝔞, hmono, Y, ν, b, hν, rfl,
    fun Z => ⟨W Z, φ Z, h Z, hφo Z, hφr Z, hφb Z, hfac Z⟩⟩

/-- **Theorem 12.3.1** of Volume 10 over the field `k`, in dimension at most `n`. Let every trivial link frame over `k` of dimension at most `n` have global property (R), and assume the inputs of `HasGlobalRTrivialFrames.oneBlowupMonomial`. Then `OneBlowupMonomialInDim n k` holds, since for a variety `X` of dimension at most `n` every trivial frame of `(X, B)` has global property (R) (`GlobalRTrivialInDim.hasGlobalRTrivialFrames`). -/
theorem GlobalRTrivialInDim.oneBlowupMonomialInDim {p n : ℕ} [Fact p.Prime] {k : Type u} [Field k]
    [CharP k p] (hk : IsFFiniteField k p) (hR : GlobalRTrivialInDim p n k)
    (hCN : KatoChartNear.{u} p) (hP : LogPBasisAt.{u} p) (hKS : KatoBoundarySections.{u})
    (hKR : KatoLogRefinement.{u}) (hTc : TaylorCoeffBoundaryGenerated.{u} p)
    (hD : DominatingDVR.{u}) (hT : ToricResolutionOfLogRegular.{u}) :
    OneBlowupMonomialInDim.{u} n k := by
  intro X f _ hX B hB hint 𝒥 h𝒥B
  have : IsNoetherian X := isNoetherian_of_isVariety f
  obtain ⟨W, π, 𝔞, h𝔞, hbl, hW, hπ, hE, -⟩ :=
    (hR.hasGlobalRTrivialFrames f hX hint).oneBlowupMonomial hk hCN hP hKS hKR hTc hD hT hB hint
      h𝒥B
  exact ⟨W, π, 𝔞, h𝔞, hbl, hW, hπ, hE⟩

namespace OneBlowup

/-- The inputs of the proof of **Theorem 12.3.1** of Volume 10 in characteristic `p` that the library does not prove. The first three are the inputs of the proof of Proposition 9.3.5(1) (`exists_taylorIdeal_logRegularLocus`), and the next two those of Step 3 (`exists_regular_model`); the book proves Step 2 of Theorem 9.1.4 and Lemma 9.1.6(3) and cites the other results. -/
structure OneBlowupInputs (p : ℕ) [Fact p.Prime] : Prop where
  /-- Charts spread out, A.3.2 of Appendix A of Volume 10 (Kato, Nizioł), with the openness of A.3.1(b). The book cites it. -/
  katoChartNear : KatoChartNear.{u} p
  /-- Theorem 9.1.4, Step 2, of Volume 10: the log `p`-basis of a local ring of a normal scheme of finite type over an F-finite field. The book proves it from the structure of the completion and Kunz's formula, which the library lacks. -/
  logPBasisAt : LogPBasisAt.{u} p
  /-- Kato's theorem on the boundary sections of a log regular local ring ([Kat94, (11.6)], Lemma 9.1.8 of Volume 10). The book cites it. -/
  katoBoundarySections : KatoBoundarySections.{u}
  /-- Proposition 9.1.2(c) of Volume 10 (Kato, [Kat94, (10.3)]; A.3.3 of Appendix A): a normalized blowup of a log regular scheme along an ideal generated by boundary sections is log regular, by a log refinement map. The book cites it. -/
  katoLogRefinement : KatoLogRefinement.{u}
  /-- Lemma 9.1.6(3) of Volume 10: the Taylor coefficient ideal is generated by the monomials it contains. The book proves it on the completion from Step 1 of the proof of Theorem 9.1.4, which the library lacks. -/
  taylorCoeffBoundaryGenerated : TaylorCoeffBoundaryGenerated.{u} p
  /-- A.1.16 of Appendix A of Volume 10 (EGA II, 7.1.7): a Noetherian local domain that is not a field is dominated by a discrete valuation ring of its fraction field. The book cites it. -/
  dominatingDVR : DominatingDVR.{u}
  /-- Theorem 12.1.3 of Volume 10 (A.3.4 of Appendix A, Kato and Nizioł): the toric resolution of a log regular scheme. The book cites it. -/
  toricResolution : ToricResolutionOfLogRegular.{u}

/-- **Theorem 12.3.1** of Volume 10 over an F-finite field `k` of characteristic `p` from its inputs (`OneBlowupInputs`): global property (R) of the trivial link frames over `k` in dimension at most `n` gives `OneBlowupMonomialInDim n k`. -/
theorem OneBlowupInputs.oneBlowupMonomialInDim {p n : ℕ} [Fact p.Prime] (h : OneBlowupInputs.{u} p)
    {k : Type u} [Field k] [CharP k p] (hk : IsFFiniteField k p) (hR : GlobalRTrivialInDim p n k) :
    OneBlowupMonomialInDim.{u} n k :=
  hR.oneBlowupMonomialInDim hk h.katoChartNear h.logPBasisAt h.katoBoundarySections
    h.katoLogRefinement h.taylorCoeffBoundaryGenerated h.dominatingDVR h.toricResolution

/-- Theorem 12.3.1 over F-finite fields of characteristic `p`, from its inputs (`OneBlowupInputs`). -/
theorem strongResolutionOfGlobalR_of_inputs {p n : ℕ} [Fact p.Prime] (h : OneBlowupInputs.{u} p) :
    StrongResolutionOfGlobalRFFiniteInDim.{u} p n :=
  fun _ _ _ hk hR => h.oneBlowupMonomialInDim hk hR

end OneBlowup

end Singularity
