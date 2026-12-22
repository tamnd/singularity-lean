/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrame
import Singularity.Frames.GlobalR
import Singularity.Frames.PrincipalizationStep
import Singularity.Frames.SelfCube
import Singularity.Frames.StableSncRefinement
import Singularity.Frames.WallTranslationDischarge

/-!
# A stable snc model from global property (R)

For Statement P (node SG0V10110G), clause (d), item L11'a, on issue #1432. This is Theorem 11.19 of Volume 10 at the trivial stratum. Let `B` be a link frame over an F-finite field `k` of characteristic `p` that satisfies the chain conditions and has global property (R), and let `J` be a stable ideal. Then there is a stable ideal `a` with a normalized blowup `g : Y ⟶ X` along it on which every point is an snc point of the inverse image of the boundary and the inverse image of `J` is invertible.

The proof is the one of `IsBoundaryPair.exists_step_principalization` (Lemma 12.3.2), with the stable step in place of the plain step, followed by a stable snc refinement.

1. Global property (R) gives a stable ideal `I` that controls `J` at every point of the link (`HasGlobalR.exists_controls_univ`).
2. The stable step on the cube frame of `B` for the empty set of variables (`selfCube`), which is `B` itself, gives a stable log refinement `s` of `I` whose normalized blowups have the property `IsStepAt` of the step of `I` along `J`.
3. Since `I` is good everywhere, the normalized blowup along `I` is log regular over the boundary (`IsNormalizedBlowup.isLogRegular_of_isGoodAt`). The log refinement carries this to the normalized blowup `f` along `s` (`IsLogRefinement.isLogRegular`). Off the boundary `f` is regular, so it is log regular at every point.
4. Control everywhere and the step make `J` invertible on `f` (`OneBlowup.principal_of_controls_everywhere`).
5. The stable snc refinement of `s` (`exists_stableSncRefinement`) gives `a = s t` and a morphism `q` such that `q ≫ f` is a normalized blowup along `a` that is snc over the log regular locus of `f`, which is everything. The inverse image of `J` stays invertible on `q ≫ f`.

## Main results

* `Singularity.LinkFrame.exists_stableSncModel_of_hasGlobalR`: the stable snc model.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {p : ℕ} {k : Type u} [Field k]

/-- **A stable snc model from global property (R)** (Theorem 11.19 of Volume 10 at the trivial stratum). Let `B` be a link frame over an F-finite field `k` of characteristic `p` that satisfies the chain conditions and has global property (R), and let `J` be a stable ideal of `B`. There is a stable ideal `a` and a normalized blowup `g : Y ⟶ X` along `a` such that every point of `Y` is an snc point of the inverse image of the boundary and the inverse image of `J` on `Y` is invertible.

The ideal is `s t`, where `s` is the stable step of a stable ideal `I` controlling `J` everywhere and `t` is the stable snc refinement of `s`; see the module docstring. -/
theorem exists_stableSncModel_of_hasGlobalR [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    {B : LinkFrame.{u} k} (hB : B.ChainConditions) (hR : B.HasGlobalR p)
    {J : B.X.IdealSheafData} (hJ : B.IsStable J) :
    ∃ a : B.X.IdealSheafData, B.IsStable a ∧
      ∃ (Y : Scheme.{u}) (g : Y ⟶ B.X), IsNormalizedBlowup g a ∧
        (∀ y, IsSncPointOf (B.boundary.comap g) y) ∧ IsInvertibleInverseImage g J := by
  have : LocallyOfFiniteType B.toBase := IsVariety.finiteType
  have : QuasiCompact B.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.toBase
  have : IsNoetherian B.X := Reduction.isNoetherian_of_isVariety B.toBase
  have hπN : IsNowhereDense (B.boundary.support : Set B.X) :=
    isNowhereDense_support_of_invertible B.boundary_invertible
  -- A stable ideal `I` controlling `J` everywhere, and the stable step `s` of `I` along `J`.
  obtain ⟨I, hI, hcontrol⟩ := hR.exists_controls_univ hJ
  obtain ⟨s, hs, hl, hstep, -⟩ := stableStep_of_chainConditions hk hB ∅ B.selfCube I 1
    (fun _ => J) hI fun _ => hJ
  have hs' : B.IsStable s := hs
  have hl' : IsLogRefinement B.boundary I s := by
    rw [cubeBoundary_selfCube] at hl
    exact hl
  have hstep' : ∀ (Y₁ : Scheme.{u}) (f : Y₁ ⟶ B.X), IsNormalizedBlowup f s →
      ∀ w : LinkPoint B.X B.boundary, IsStepAt p f B.boundary I J w.toBethPoint := by
    have h := hstep 0
    rw [cubeBoundary_selfCube] at h
    exact h
  have hsN := isNowhereDense_support_of_isStable hs'
  -- The normalized blowup along `I` is log regular over the boundary.
  obtain ⟨Z, g₀, hg₀⟩ := exists_isNormalizedBlowup B.X B.toBase I
    (isNowhereDense_support_of_isStable hI)
  obtain ⟨hlogZ, -⟩ := hg₀.isLogRegular_of_isGoodAt B.isIntegrallyClosed B.boundary_invertible
    B.regular_off_boundary hI.2.1 fun w => isGoodAt_of_controlsAt (hcontrol w)
  -- The normalized blowup `f` along `s` is log regular at every point.
  obtain ⟨Y₁, f, hf⟩ := exists_isNormalizedBlowup B.X B.toBase s hsN
  have := hf.isLocallyNoetherian
  have hreg₁ := (normalVariety_of_isNormalizedBlowup hs' hf).2.2.2
  have hlog₁ : ∀ y : Y₁, IsLogRegularAt (B.boundary.comap f) y := fun y => by
    by_cases hy : f y ∈ B.boundary.support
    · rw [IsLogRegularAt, stalkIdeal_comap]
      exact hl'.isLogRegular k hk B.toBase hsN hg₀ hlogZ hf y hy
    · have hy' : y ∉ ((B.boundary.comap f).support : Set Y₁) := fun h =>
        hy ((mem_support_comap f B.boundary y).1 h)
      exact isLogRegularAt_of_notMem_support hy' (hreg₁ hy')
  -- The inverse image of `J` on `f` is invertible.
  have hdom : ∀ y : Y₁, IsDomain (Y₁.presheaf.stalk y) := fun y => (hf.isNormal y).1
  have hinv : IsInvertibleInverseImage f B.boundary :=
    hf.preservesGenericPoints.isInvertibleInverseImage_of_comp hdom hπN
      (isInvertibleInverseImage_id B.boundary_invertible) f (Category.comp_id _)
  have hJf : IsInvertibleInverseImage f J :=
    OneBlowup.principal_of_controls_everywhere
      (IsAdmissible.stalkIdeal_le_radical (π := B.boundary) hJ.2.1) hcontrol
      (hstep' Y₁ f hf) hdom hinv
  -- The stable snc refinement of `s`.
  obtain ⟨t, -, hst, -, hsnc⟩ := exists_stableSncRefinement hk hB.integral hs'
  obtain ⟨Y, q, hqf, hq⟩ := hsnc Y₁ f hf
  refine ⟨_, hst, Y, q ≫ f, hqf, fun y => hq y (hlog₁ (q y)), ?_⟩
  exact hqf.preservesGenericPoints.isInvertibleInverseImage_of_comp
    (fun y => (hqf.isNormal y).1) (isNowhereDense_support_of_isStable hJ) hJf q rfl

end LinkFrame

end Singularity
