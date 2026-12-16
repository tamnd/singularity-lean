/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogFanResolution
import Singularity.Frames.ComponentGlue
import Singularity.Frames.ComponentNormalization
import Singularity.Frames.NormalModel
import Singularity.Frames.OneBlowupMain
import Singularity.Frames.OneNormalizedBlowup
import Singularity.Frames.Principalization
import Singularity.Frames.TrivialFrames

/-!
# Steps 1 to 5 of the proof of Theorem 12.3.1 over the components

This file proves Theorem 12.3.1 of Volume 10 for a pair `(X, B)` over a field `k` from global property (R) of the trivial frames of `(X, B)` (`HasGlobalRTrivialFrames`), and so `OneBlowupMonomialInDim` from that of all trivial frames of bounded dimension, Appendix A.3.2 (`katoChartNear`) and Theorem 12.1.3 in characteristic `p` (`toricResolutionOfLogRegularCharP`, A.3.4), both proved in characteristic `p`, so Theorem 12.3.1 over an F-finite field of characteristic `p` has no further hypothesis. Proposition 9.1.2(c) is proved in characteristic `p` (`katoLogRefinement_of_field`). Appendix A.1.16 is proved (`exists_dominating_isDiscreteValuationRing`).

The normalization `ν : X̃ ⟶ X` is the disjoint union of the normalizations `Y_Z` of the irreducible components `Z` of `X` (`exists_isNormalization_sigmaDesc`). Each `Y_Z` is a normal integral variety, regular off the support of `π 𝒪_{Y_Z}`, which is nowhere dense, where `π = B 𝒪_X̃`. On `Y_Z`, Steps 1 to 5 give a normalized blowup `W_Z ⟶ Y_Z` along an ideal over the support of `π` (`exists_regular_model` and `IsNormalizedBlowup.exists_oneNormalizedBlowup`), which factors as in Theorem 12.3.1(3), and the scheme form of Lemma 12.2.2, which is Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`), makes it a blowup along an ideal `L_Z` with the same support. The ideals `L_Z` glue to an ideal `J` on `X̃`, since the `Y_Z` are open and closed in `X̃`. Over `Y_Z` the blowup of `X̃` along `J` is the blowup of `Y_Z` along `L_Z`, so it is isomorphic to `W_Z`. So the blowup `W ⟶ X̃` along `J` is regular, the inverse images of `π` and `𝒥` on it are invertible, and the snc divisors on the `W_Z` glue to an snc divisor on `W` with support the preimage of the support of `π`. Proposition 12.2.6 and Lemma 12.3.3 (`OneBlowup.strongResolution_of_hasGlobalR`) finish the proof. The blowup `W` is the disjoint union of the open pieces `W_Z`, so the factorizations on the `W_Z` give part (3) for `W`.

## Main definitions

* `Singularity.IsStableFactorization`: the factorization of Theorem 12.3.1(3) on one component.
* `Singularity.HasGlobalRTrivialFrames`: global property (R) of the trivial frames of a pair `(X, B)` (Definition 12.1.1), the hypothesis of Theorem 12.3.1.

## Main results

* `Singularity.TrivialFramesHaveGlobalR.exists_isBlowup_of_isIntegral`: Steps 1 to 5 of the proof of Theorem 12.3.1 on one component, with the scheme form of Lemma 12.2.2 and the factorization of Theorem 12.3.1(3).
* `Singularity.HasGlobalRTrivialFrames.exists_isBlowup_component`: the same on a component of the normalization of a variety.
* `Singularity.GlobalRTrivialInDim.hasGlobalRTrivialFrames`: global property (R) of the trivial frames in dimension at most `n` gives the hypothesis of Theorem 12.3.1 for every pair of dimension at most `n`.
* `Singularity.HasGlobalRTrivialFrames.oneBlowupMonomial`: Theorem 12.3.1 for one pair, with the hypothesis of the book and part (3) on every component.
* `Singularity.GlobalRTrivialInDim.oneBlowupMonomialInDim_of_charP`: Theorem 12.3.1 over an F-finite field `k` of characteristic `p` in dimension at most `n`, with no hypotheses beyond global property (R).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open Scheme.IdealSheafData
open Singularity.Components Singularity.Reduction

universe u

namespace Singularity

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

/-- Steps 1 to 5 of the proof of **Theorem 12.3.1** of Volume 10 on one component, from the absolute form of global property (R) of the trivial frames over `(Y, D)` (`TrivialFramesHaveAbsoluteGlobalR`). The conclusion is that of `TrivialFramesHaveGlobalR.exists_isBlowup_of_isIntegral`: Step 2 reads global property (R) only in its absolute form. -/
theorem TrivialFramesHaveAbsoluteGlobalR.exists_isBlowup_of_isIntegral {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] {Y : Scheme.{u}} {f : Y ⟶ Spec (.of k)} [IsVariety Y f]
    [IsIntegral Y] {D : Y.IdealSheafData} (hR : TrivialFramesHaveAbsoluteGlobalR p f D)
    (hk : IsFFiniteField k p) (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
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
    LinkFrame.HasAbsoluteGlobalR.exists_controls_of_trivialFrame (hR X₁ p₁ hp₁ hX₁ hπ₁ hreg₁) hJ
  obtain ⟨Z₀, Y₁, W, g₀, ρ, g', T, I', hg₀, hρ, hTgen, hTD, hg', hI'gen, hI'D, hW, ⟨E, hE, hsnc⟩,
    hg𝒥⟩ := exists_regular_model hk X₁ (p₁ ≫ f) hX₁ hπ₁ hreg₁ hI hJ
      hcontrol
  obtain ⟨K, hK, hKD⟩ := hp₁.exists_oneNormalizedBlowup f hY hDn
    (fun y hy => (mem_support_comap p₁ D y).1 (hI hy)) hg₀
    (fun y hy => (mem_support_comap p₁ D (g₀ y)).1 (hTD hy)) hρ
    (fun y hy => (mem_support_comap p₁ D (g₀ (ρ y))).1 (hI'D hy)) hg'
  obtain ⟨e, he, hbl⟩ := hK.exists_isBlowup_integralClosurePowSheaf (.of_field f) hY (hDn.mono hKD)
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

/-- Steps 1 to 5 of the proof of **Theorem 12.3.1** of Volume 10 on one component, with the scheme form of Lemma 12.2.2 and the factorization of Theorem 12.3.1(3). Let `Y` be a normal integral variety over `k` (a component of the normalization), `D` an ideal sheaf on `Y` with nowhere dense support off which `Y` is regular (the ideal `π`), and `𝒥` an ideal sheaf with support in that of `D`. Let `k` be F-finite of characteristic `p`, and assume that the trivial frames over `(Y, D)` have global property (R) (`TrivialFramesHaveGlobalR`). Then there is a blowup `h : W ⟶ Y` along an ideal sheaf `L` with support in that of `D`, such that `W` is regular, the preimage of the support of `D` is the support of an snc divisor, and the inverse images of `D` and `𝒥` on `W` are invertible. Moreover `h` factors as in Theorem 12.3.1(3) (`IsStableFactorization`).

The normalized blowup `p₁` is Step 1 (`exists_normalizedBlowup_model`). Global property (R) gives `I` (Step 2), Steps 2 to 4 (`exists_regular_model`) give `g₀`, `ρ` and `g'`, and Step 5 (`IsNormalizedBlowup.exists_oneNormalizedBlowup`) makes `h` the normalized blowup along an ideal `K` over the support of `D`. By Proposition 6.2.9(3) (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`), this is the blowup along the integral closure of a power of `K`, which has the support of `K`. -/
theorem TrivialFramesHaveGlobalR.exists_isBlowup_of_isIntegral {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] {Y : Scheme.{u}} {f : Y ⟶ Spec (.of k)} [IsVariety Y f]
    [IsIntegral Y] {D : Y.IdealSheafData} (hR : TrivialFramesHaveGlobalR p f D)
    (hk : IsFFiniteField k p) (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hDn : IsNowhereDense (D.support : Set Y))
    (hreg : (D.support : Set Y)ᶜ ⊆ regularLocus Y) {𝒥 : Y.IdealSheafData}
    (h𝒥 : (𝒥.support : Set Y) ⊆ D.support) :
    ∃ (W : Scheme.{u}) (h : W ⟶ Y) (L : Y.IdealSheafData), IsBlowup h L ∧
      (L.support : Set Y) ⊆ D.support ∧ IsRegularScheme W ∧
      (∃ E : W.IdealSheafData, (E.support : Set W) = h.base ⁻¹' D.support ∧ IsSncDivisor E) ∧
      IsInvertibleInverseImage h D ∧ IsInvertibleInverseImage h 𝒥 ∧
      IsStableFactorization p D 𝒥 h :=
  hR.absolute.exists_isBlowup_of_isIntegral hk hY hDn hreg h𝒥

/-- Global property (R) of the trivial frames of the pair `(X, B)` (Definition 12.1.1 of Volume 10), the hypothesis of Theorem 12.3.1. Let `ν_Z : Y_Z ⟶ X_Z` be normalizations of the irreducible components `X_Z` of `X`, so that their disjoint union is the normalization `X̃` of `X` (`exists_isNormalization_sigmaDesc`). For every `Z`, the trivial frames over `Y_Z` with the inverse image of `B` have global property (R) (`TrivialFramesHaveGlobalR`). These are the trivial frames on the connected components of the model `X₁`, the normalized blowup of `X̃` along `B 𝒪_X̃`. -/
def HasGlobalRTrivialFrames (p : ℕ) {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) (B : X.IdealSheafData) : Prop :=
  ∀ (Y : irreducibleComponents X → Scheme.{u})
    (ν : ∀ Z : irreducibleComponents X, Y Z ⟶ X.irreducibleComponent Z.1 Z.2),
    (∀ Z, IsNormalization (ν Z)) → ∀ Z, TrivialFramesHaveGlobalR p
      ((ν Z ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f)
      (B.comap (ν Z ≫ X.irreducibleComponentι Z.1 Z.2))

/-- The absolute form of global property (R) of the trivial frames of the pair `(X, B)`: for the normalizations `ν_Z : Y_Z ⟶ X_Z` of the irreducible components of `X`, the trivial frames over `Y_Z` with the inverse image of `B` have the absolute form of global property (R) (`TrivialFramesHaveAbsoluteGlobalR`). -/
def HasAbsoluteGlobalRTrivialFrames (p : ℕ) {k : Type u} [Field k] {X : Scheme.{u}}
    [IsNoetherian X] (f : X ⟶ Spec (.of k)) (B : X.IdealSheafData) : Prop :=
  ∀ (Y : irreducibleComponents X → Scheme.{u})
    (ν : ∀ Z : irreducibleComponents X, Y Z ⟶ X.irreducibleComponent Z.1 Z.2),
    (∀ Z, IsNormalization (ν Z)) → ∀ Z, TrivialFramesHaveAbsoluteGlobalR p
      ((ν Z ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f)
      (B.comap (ν Z ≫ X.irreducibleComponentι Z.1 Z.2))

/-- Global property (R) of the trivial frames of a pair implies its absolute form. -/
theorem HasGlobalRTrivialFrames.absolute {p : ℕ} {k : Type u} [Field k] {X : Scheme.{u}}
    [IsNoetherian X] {f : X ⟶ Spec (.of k)} {B : X.IdealSheafData}
    (hR : HasGlobalRTrivialFrames p f B) : HasAbsoluteGlobalRTrivialFrames p f B :=
  fun Y ν hν Z => (hR Y ν hν Z).absolute

/-- A property `P` of link frames that holds for every trivial frame of dimension at most `n` holds for the trivial frame on each normalized blowup `X₁` of a component `Y_Z` of the normalization of a variety `X` of dimension at most `n`, along the inverse image of a boundary `B` with empty interior. This is the dimension count of `GlobalRTrivialInDim.hasGlobalRTrivialFrames`. -/
theorem forall_trivialFrame_of_dim_le {n : ℕ} {k : Type u} [Field k]
    {P : LinkFrame.{u} k → Prop} (hP : ∀ A : LinkFrame.{u} k, A.IsTrivial → A.n ≤ n → P A)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety X f] [IsNoetherian X]
    (hX : topologicalKrullDim X ≤ n) {B : X.IdealSheafData}
    (hint : interior (B.support : Set X) = ∅) (Y : irreducibleComponents X → Scheme.{u})
    (ν : ∀ Z : irreducibleComponents X, Y Z ⟶ X.irreducibleComponent Z.1 Z.2)
    (hν : ∀ Z, IsNormalization (ν Z)) (Z : irreducibleComponents X) (X₁ : Scheme.{u})
    (p₁ : X₁ ⟶ Y Z) (hp₁ : IsNormalizedBlowup p₁ (B.comap (ν Z ≫ X.irreducibleComponentι Z.1 Z.2)))
    [IsVariety X₁ (p₁ ≫ (ν Z ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f)] [IsIntegral X₁]
    (hX₁ : ∀ y : X₁, IsIntegrallyClosed (X₁.presheaf.stalk y))
    (hπ : ∀ y : X₁, ∃ a ∈ nonZeroDivisors (X₁.presheaf.stalk y),
      stalkIdeal ((B.comap (ν Z ≫ X.irreducibleComponentι Z.1 Z.2)).comap p₁) y = Ideal.span {a})
    (hreg : (((B.comap (ν Z ≫ X.irreducibleComponentι Z.1 Z.2)).comap p₁).support : Set X₁)ᶜ ⊆
      regularLocus X₁) :
    P (LinkFrame.trivialFrame X₁ (p₁ ≫ (ν Z ≫ X.irreducibleComponentι Z.1 Z.2) ≫ f) hX₁
      ((B.comap (ν Z ≫ X.irreducibleComponentι Z.1 Z.2)).comap p₁) hπ hreg) := by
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
  exact hP _ (LinkFrame.isTrivial_trivialFrame _ _ hX₁ _ hπ hreg)
    (LinkFrame.n_le_of_topologicalKrullDim_le _
      (((topologicalKrullDim_le_of_isIso_restrict (p₁ ≫ g) p₁ _ hne).trans hdim).trans hX))

/-- Global property (R) of the trivial frames over `k` in dimension at most `n` gives the hypothesis of Theorem 12.3.1 for every pair `(X, B)` with `X` of dimension at most `n`. A normalized blowup `X₁` of a component `Y_Z` of the normalization has dimension at most that of `Y_Z`, since it is an isomorphism over the complement of the support of `B 𝒪_{Y_Z}`, which is dense (`IsNormalization.componentVariety`). So `n(A) ≤ dim X₁ ≤ n` for the trivial frame `A` on `X₁` (`LinkFrame.n_le_of_topologicalKrullDim_le`). -/
theorem GlobalRTrivialInDim.hasGlobalRTrivialFrames {p n : ℕ} {k : Type u} [Field k]
    (hR : GlobalRTrivialInDim p n k) {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety X f]
    [IsNoetherian X] (hX : topologicalKrullDim X ≤ n) {B : X.IdealSheafData}
    (hint : interior (B.support : Set X) = ∅) : HasGlobalRTrivialFrames p f B := by
  intro Y ν hν Z X₁ p₁ hp₁ _ _ hX₁ hπ hreg
  exact forall_trivialFrame_of_dim_le (P := (·.HasGlobalR p)) hR f hX hint Y ν hν Z X₁ p₁ hp₁
    hX₁ hπ hreg

/-- Every trivial link frame over `k` of dimension `n(A) ≤ n` has the absolute form of global property (R) for the characteristic `p` (`LinkFrame.HasAbsoluteGlobalR`). It is open only when `p` is the exponential characteristic of `k`: for any other `p` it fails as soon as a trivial frame of dimension at most `n` has a nonempty link, because `Controls` asks for `ExpChar` of the residue field at the centre. -/
def AbsoluteGlobalRTrivialInDim (p n : ℕ) (k : Type u) [Field k] : Prop :=
  ∀ A : LinkFrame.{u} k, A.IsTrivial → A.n ≤ n → A.HasAbsoluteGlobalR p

/-- `AbsoluteGlobalRTrivialInDim` unfolded: it uses only the definitions of `Singularity/Statements`. -/
theorem absoluteGlobalRTrivialInDim_iff {p n : ℕ} {k : Type u} [Field k] :
    AbsoluteGlobalRTrivialInDim p n k ↔
      ∀ A : LinkFrame.{u} k, A.IsTrivial → A.n ≤ n → ∀ J : A.X.IdealSheafData, A.IsStable J →
        ∃ I : A.X.IdealSheafData, A.IsStable I ∧
          ∀ w : A.Link, ControlsAt p A.boundary I J w.toBethPoint :=
  Iff.rfl

/-- Global property (R) of the trivial frames in dimension at most `n` implies its absolute form. -/
theorem GlobalRTrivialInDim.absolute {p n : ℕ} {k : Type u} [Field k]
    (hR : GlobalRTrivialInDim p n k) : AbsoluteGlobalRTrivialInDim p n k :=
  fun A hA hn => (hR A hA hn).hasAbsoluteGlobalR

/-- The absolute form of global property (R) of the trivial frames over `k` in dimension at most `n` gives that of the trivial frames of every pair `(X, B)` with `X` of dimension at most `n` (`forall_trivialFrame_of_dim_le`). -/
theorem AbsoluteGlobalRTrivialInDim.hasAbsoluteGlobalRTrivialFrames {p n : ℕ} {k : Type u}
    [Field k] (hR : AbsoluteGlobalRTrivialInDim p n k) {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsVariety X f] [IsNoetherian X] (hX : topologicalKrullDim X ≤ n) {B : X.IdealSheafData}
    (hint : interior (B.support : Set X) = ∅) : HasAbsoluteGlobalRTrivialFrames p f B := by
  intro Y ν hν Z X₁ p₁ hp₁ _ _ hX₁ hπ hreg
  exact forall_trivialFrame_of_dim_le (P := (·.HasAbsoluteGlobalR p)) hR f hX hint Y ν hν Z X₁ p₁
    hp₁ hX₁ hπ hreg

/-- Steps 1 to 5 of the proof of **Theorem 12.3.1** of Volume 10 on one component of the normalization, from the absolute form of global property (R) of the trivial frames of `(X, B)` (`HasAbsoluteGlobalRTrivialFrames`). The conclusion is that of `HasGlobalRTrivialFrames.exists_isBlowup_component`. -/
theorem HasAbsoluteGlobalRTrivialFrames.exists_isBlowup_component {p : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsVariety X f]
    [IsNoetherian X] {B : X.IdealSheafData} (hR : HasAbsoluteGlobalRTrivialFrames p f B)
    (hk : IsFFiniteField k p) (hB : (regularLocus X)ᶜ ⊆ B.support)
    (hint : interior (B.support : Set X) = ∅) {𝒥 : X.IdealSheafData}
    (h𝒥B : (𝒥.support : Set X) ⊆ B.support) {Y : irreducibleComponents X → Scheme.{u}}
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
  exact (hR Y νc hνc Z).exists_isBlowup_of_isIntegral hk
    (hνc Z).isIntegrallyClosed hDn hregZ fun y hy =>
      (mem_support_comap _ B y).2 (h𝒥B ((mem_support_comap _ 𝒥 y).1 hy))

/-- Steps 1 to 5 of the proof of **Theorem 12.3.1** of Volume 10 on one component of the normalization. Let `X` be a variety over `k` whose trivial frames for the boundary `B` have global property (R), where `B` contains the singular locus and has empty interior, and `𝒥` an ideal sheaf with `V(𝒥) ⊆ B`. Let `ν : ∐ Y ⟶ X` restrict on `Y Z` to the normalization of the component `Z` of `X`, and be an isomorphism off `B`. Then over `Y Z` there is a blowup `W ⟶ Y Z` as in `TrivialFramesHaveGlobalR.exists_isBlowup_of_isIntegral` for the inverse images of `B` and `𝒥`, with the factorization of Theorem 12.3.1(3). The support of the inverse image of `B` on `Y Z` is nowhere dense (`IsNormalization.componentVariety`). -/
theorem HasGlobalRTrivialFrames.exists_isBlowup_component {p : ℕ} [Fact p.Prime] {k : Type u}
    [Field k] [CharP k p] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsVariety X f] [IsNoetherian X]
    {B : X.IdealSheafData} (hR : HasGlobalRTrivialFrames p f B) (hk : IsFFiniteField k p)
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
        h :=
  hR.absolute.exists_isBlowup_component hk hB hint h𝒥B νc hνc hι Z

/-- **Theorem 12.3.1** of Volume 10 for one pair, from the absolute form of global property (R) of the trivial frames of `(X, B)` (`HasAbsoluteGlobalRTrivialFrames`). The conclusion is that of `HasGlobalRTrivialFrames.oneBlowupMonomial`, with part (3). -/
theorem HasAbsoluteGlobalRTrivialFrames.oneBlowupMonomial {p : ℕ} [Fact p.Prime] {k : Type u}
    [Field k] [CharP k p] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsVariety X f] [IsNoetherian X]
    {B : X.IdealSheafData} (hR : HasAbsoluteGlobalRTrivialFrames p f B) (hk : IsFFiniteField k p)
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
  have hcomp := hR.exists_isBlowup_component hk hB hint h𝒥B νc hνc hι
  choose W h L hbl hLD hW hE hhπ hh𝒥 hfac using hcomp
  choose E hEs hsnc using hE
  -- The blowups `h Z` glue to the blowup `b` of `∐ Y` along an ideal `J`.
  obtain ⟨W', b, J, φ, hb, hJπ, hW', ⟨E', hEs', hsnc'⟩, hbπ, hcover, hφ⟩ :=
    exists_isBlowup_sigma hbl hLD hW hEs hsnc hhπ
  choose hφo hφb hφr using hφ
  have : ∀ Z, IsOpenImmersion (φ Z) := hφo
  have := hb.isProper
  have hEB : ∀ y, stalkIdeal E' y ≤ (pullbackIdealAt (b ≫ ν) B y).radical := fun y => by
    rw [← stalkIdeal_comap]
    refine OneBlowup.stalkIdeal_le_radical_of_support_subset (fun w hw => ?_) y
    rw [SetLike.mem_coe, mem_support_comap, Scheme.Hom.comp_apply] at hw
    rw [hEs', Set.mem_preimage, SetLike.mem_coe, mem_support_comap]
    exact hw
  have hb𝒥 : IsInvertibleInverseImage (b ≫ ν) 𝒥 :=
    isInvertibleInverseImage_of_cover φ hcover fun Z => by
      rw [← Category.assoc, hφb Z]
      exact isInvertibleInverseImage_comap_iff.1 (isInvertibleInverseImage_comap_iff.1 (hh𝒥 Z))
  obtain ⟨𝔞, h𝔞, hbl𝔞, -, hp𝔞, hmono⟩ := OneBlowup.strongResolution_of_hasGlobalR
    hν.surjective (Set.ext fun x => mem_support_comap ν B x) hs (fun x => stalkIdeal_pow _ _ x)
    (fun x => stalkIdeal_mul _ _ x) hQe hJπ hb hbπ hW' hEs' hsnc' hEB h𝒥B hb𝒥
  exact ⟨W', b ≫ ν, 𝔞, h𝔞, hbl𝔞, hW', hp𝔞, hmono, Y, ν, b, hν, rfl,
    fun Z => ⟨W Z, φ Z, h Z, hφo Z, hφr Z, hφb Z, hfac Z⟩⟩

/-- **Theorem 12.3.1** of Volume 10 for one pair. Let `X` be a variety over `k` and `B` a boundary that contains the singular locus and has empty interior, such that every trivial frame of `(X, B)` has global property (R) (`HasGlobalRTrivialFrames`). Let `k` be F-finite of characteristic `p`. Then for an ideal sheaf `𝒥` with `V(𝒥) ⊆ B`, one blowup `σ : W ⟶ X` along an ideal sheaf with the support of `B` makes `X` regular, the preimage of `B` an snc divisor and `𝒥` monomial along it. Moreover (part (3)) `σ = b ≫ ν` for the normalization `ν : ∐ Y ⟶ X`, the disjoint union of the normalizations `Y Z` of the components of `X`, and `W` is the disjoint union of the open pieces `W Z = b⁻¹(Y Z)`, on each of which `b` factors as in `IsStableFactorization` for the inverse images of `B` and `𝒥`. These factorizations make up the factorization `W ⟶ X_{1,I} ⟶ X₁ ⟶ X̃ ⟶ X` of the book, whose `X₁` is the disjoint union of the normalized blowups of the `Y Z`.

The normalization `ν : X̃ ⟶ X` is the disjoint union of the normalizations `Y_Z` of the components of `X`. On each `Y_Z`, `HasGlobalRTrivialFrames.exists_isBlowup_component` gives a blowup `W_Z ⟶ Y_Z` along an ideal `L_Z`. The `L_Z` glue to an ideal `J` on `X̃` (`exists_comap_eq_of_isOpenImmersion`), and over `Y_Z` the blowup `W ⟶ X̃` along `J` is isomorphic to `W_Z` (`IsBlowup.isBlowupOver_comp`). The properties of the `W_Z` and the snc divisors on them pass to `W`, and Proposition 12.2.6 with Lemma 12.3.3 (`OneBlowup.strongResolution_of_hasGlobalR`) finishes the proof. -/
theorem HasGlobalRTrivialFrames.oneBlowupMonomial {p : ℕ} [Fact p.Prime] {k : Type u} [Field k]
    [CharP k p] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsVariety X f] [IsNoetherian X]
    {B : X.IdealSheafData} (hR : HasGlobalRTrivialFrames p f B) (hk : IsFFiniteField k p)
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
              ((𝒥.comap ν).comap (Sigma.ι Y Z)) h :=
  hR.absolute.oneBlowupMonomial hk hB hint h𝒥B

/-- **Theorem 12.3.1** of Volume 10 over an F-finite field `k` of characteristic `p`, in dimension at most `n`, from the absolute form of global property (R) of the trivial link frames over `k` of dimension at most `n` (`AbsoluteGlobalRTrivialInDim`, unfolded in `absoluteGlobalRTrivialInDim_iff`). -/
theorem AbsoluteGlobalRTrivialInDim.oneBlowupMonomialInDim_of_charP {p n : ℕ} [Fact p.Prime]
    {k : Type u} [Field k] [CharP k p] (hk : IsFFiniteField k p)
    (hR : AbsoluteGlobalRTrivialInDim p n k) : OneBlowupMonomialInDim.{u} n k := by
  intro X f _ hX B hB hint 𝒥 h𝒥B
  have : IsNoetherian X := isNoetherian_of_isVariety f
  obtain ⟨W, π, 𝔞, h𝔞, hbl, hW, hπ, hE, -⟩ :=
    (hR.hasAbsoluteGlobalRTrivialFrames f hX hint).oneBlowupMonomial hk hB hint h𝒥B
  exact ⟨W, π, 𝔞, h𝔞, hbl, hW, hπ, hE⟩

/-- **Theorem 12.3.1** of Volume 10 over an F-finite field `k` of characteristic `p`, in dimension at most `n`, with no hypotheses: global property (R) of the trivial link frames over `k` of dimension at most `n` gives `OneBlowupMonomialInDim n k`, since for a variety `X` of dimension at most `n` every trivial frame of `(X, B)` has global property (R) (`GlobalRTrivialInDim.hasGlobalRTrivialFrames`). The results of Kato that the proof uses, A.3.2, Proposition 9.1.2(c) and Theorem 12.1.3, are proved in characteristic `p` (`katoChartNear`, `katoLogRefinement_of_field`, `toricResolutionOfLogRegularCharP`). -/
theorem GlobalRTrivialInDim.oneBlowupMonomialInDim_of_charP {p n : ℕ} [Fact p.Prime] {k : Type u}
    [Field k] [CharP k p] (hk : IsFFiniteField k p) (hR : GlobalRTrivialInDim p n k) :
    OneBlowupMonomialInDim.{u} n k :=
  hR.absolute.oneBlowupMonomialInDim_of_charP hk

end Singularity
