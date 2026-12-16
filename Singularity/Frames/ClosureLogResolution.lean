/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableLogResolutionExists
import Singularity.Frames.PartialPrincipalization
import Singularity.Frames.BlowupFrameChain
import Singularity.Frames.FixedBoundaryPowFrames
import Singularity.Frames.BadLocus
import Singularity.Frames.BlowupTwist
import Singularity.Frames.StableDescent
import Singularity.Scheme.NormalizedBlowupGeneric

/-!
# The log resolution of the closure step

For Statement P (node SG0V10110G), leaf L10 of the closure frames, on issue #1432. In step 3 of the closure argument we have a link frame `A`, a stable ideal `J`, an invariant ideal `b` whose support misses a point, and a number `M` such that `b + π^M` is stable. The ideal `b` itself need not be stable, since its support may meet the complement of the boundary. Lemma 11.3 gives a stable log resolution `g : Y ⟶ X` of `J (b + π^M)`, with no induction hypothesis.

The normalized blowup `Y` carries the frame `A₂` of `LinkFrame.blowupFrame`, whose boundary is `π 𝒪_Y`. Put `φ = π^M 𝒪_Y` and `σ = b 𝒪_Y`. The locus `V` where `φ ≤ σ` is the wall of `φ + σ` and `σ` in the whole of `Y`, a torus stable open set. It holds the points over the complement of the support of `b`, so it holds the generic point of `Y` and is not empty. The frame `A_V` is the restriction of `A₂` to `V`. It has the same class, effective dimension and torus rank as `A`, and it fixes the powers of its boundary when `A` does.

## Main definitions

* `LinkFrame.IsStableLogResolution.modelFrame`: the frame `A₂` on the normalized blowup.
* `LinkFrame.IsStableLogResolution.localOpen`: the torus stable open set `V` of `A₂` where `π^M 𝒪_Y ≤ b 𝒪_Y`.
* `LinkFrame.IsStableLogResolution.localFrame`: the frame `A_V`.

## Main results

* `LinkFrame.exists_closureLogResolution`: the ideal `J (b + π^M)` has a stable log resolution.
* `LinkFrame.IsStableLogResolution.isIso_restrict_boundary`: the resolution is an isomorphism over the complement of the boundary.
* `LinkFrame.IsStableLogResolution.invertible_left` and `invertible_right`: the inverse images of `J` and of `b + π^M` are invertible.
* `LinkFrame.IsStableLogResolution.mem_localOpen_iff`: a point lies in `V` if and only if `π^M 𝒪_Y ≤ b 𝒪_Y` at it.
* `LinkFrame.IsStableLogResolution.mem_localOpen_of_notMem`: the points over the complement of the support of `b` lie in `V`.
* `LinkFrame.IsStableLogResolution.chainConditions_localFrame`, `fixesBoundaryPow_localFrame`, `n_localFrame` and `j_localFrame`: the frame `A_V` keeps the class, the fixed powers of the boundary, `n` and `j`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

namespace LinkFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k}
  {J b I : A.X.IdealSheafData} {M : ℕ} {Y : Scheme.{u}} {g : Y ⟶ A.X}

/-- **Step 3 of the closure argument.** Let `J` be stable and `b + π^M` stable. Then the ideal `J (b + π^M)` has a stable log resolution, by Lemma 11.3. -/
theorem exists_closureLogResolution [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (hA : A.ChainConditions) (hJ : A.IsStable J) (hbM : A.IsStable (b ⊔ A.boundary ^ M)) :
    ∃ (I : A.X.IdealSheafData) (Y : Scheme.{u}) (g : Y ⟶ A.X),
      A.IsStableLogResolution (J * (b ⊔ A.boundary ^ M)) I g :=
  exists_isStableLogResolution hk hA.integral (hJ.mul hbM)

/-- Over the complement of the support of `b`, the inverse image of `b` is the unit ideal, so it contains the inverse image of `π^M`. -/
theorem stalkIdeal_comap_le_of_notMem {y : Y} (hy : g y ∉ b.support) :
    stalkIdeal ((A.boundary ^ M).comap g) y ≤ stalkIdeal (b.comap g) y := by
  rw [stalkIdeal_comap b g, pullbackIdealAt_eq_top_of_notMem g hy]
  exact le_top

variable (hLR : A.IsStableLogResolution (J * (b ⊔ A.boundary ^ M)) I g)
include hLR

/-- The source of the resolution is integral. -/
theorem IsStableLogResolution.isIntegral : IsIntegral Y :=
  isIntegral_of_isNormalizedBlowup hLR.isStable hLR.isNormalizedBlowup

/-- **The resolution is an isomorphism over the complement of the boundary.** Off the boundary the stable ideal `J (b + π^M)` is the unit ideal and the boundary is snc. -/
theorem IsStableLogResolution.isIso_restrict_boundary (hJ : A.IsStable J)
    (hbM : A.IsStable (b ⊔ A.boundary ^ M)) : IsIso (g ∣_ supportCompl A.boundary) :=
  hLR.isIso_of_snc _ fun x hx => ⟨fun h => hx ((hJ.mul hbM).2.1 h), by
    by_contra hn
    exact hx (A.badLocus_subset_boundary hn)⟩

/-- The inverse image of `J` is invertible. -/
theorem IsStableLogResolution.invertible_left : IsInvertibleInverseImage g J :=
  ((OneBlowup.isInvertibleInverseImage_mul_iff g fun x => stalkIdeal_mul J _ x).1
    hLR.invertible).1

/-- The inverse image of `b + π^M` is invertible. -/
theorem IsStableLogResolution.invertible_right :
    IsInvertibleInverseImage g (b ⊔ A.boundary ^ M) :=
  ((OneBlowup.isInvertibleInverseImage_mul_iff g fun x => stalkIdeal_mul J _ x).1
    hLR.invertible).2

/-- **The frame `A₂` on the normalized blowup**, the frame of `LinkFrame.blowupFrame` on `Y`. -/
noncomputable def IsStableLogResolution.modelFrame (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) :
    LinkFrame.{u} k :=
  haveI := hLR.isIntegral
  blowupFrame hint hLR.isStable hLR.isNormalizedBlowup

/-- The boundary of `A₂` is `π 𝒪_Y`. -/
theorem IsStableLogResolution.boundary_modelFrame (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) :
    (hLR.modelFrame hint).boundary = A.boundary.comap g :=
  rfl

/-- The inverse image of an invariant ideal of `A` is an invariant ideal of `A₂`. -/
theorem IsStableLogResolution.isInvariant_comap_modelFrame
    (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) {𝔞 : A.X.IdealSheafData} (h𝔞 : A.IsInvariant 𝔞) :
    (hLR.modelFrame hint).IsInvariant (𝔞.comap g) :=
  haveI := hLR.isIntegral
  isInvariant_comap_blowupFrameOf hint hLR.isStable hLR.isNormalizedBlowup _ h𝔞

/-- Some point of `Y` lies over the complement of the support of `b`: the generic point of `Y` lies over the generic point of `X`, which lies in every nonempty open set. -/
theorem IsStableLogResolution.exists_notMem_support (hb0 : ∃ x, x ∉ b.support) :
    ∃ y : Y, g y ∉ b.support := by
  have := hLR.isIntegral
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  obtain ⟨x, hx⟩ := hb0
  refine ⟨genericPoint Y, fun h => hx ?_⟩
  rw [apply_genericPoint_of_preservesGenericPoints
    hLR.isNormalizedBlowup.preservesGenericPoints] at h
  exact (genericPoint_specializes x).mem_closed b.support.isClosed h

/-- The locus of `Y` where `π^M 𝒪_Y ≤ b 𝒪_Y` is not empty. -/
theorem IsStableLogResolution.nonempty_wallLocus (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hb0 : ∃ x, x ∉ b.support) :
    (wallLocus (StableOpen.top (hLR.modelFrame hint)) ((A.boundary ^ M).comap g ⊔ b.comap g)
      (b.comap g)).Nonempty := by
  obtain ⟨y, hy⟩ := hLR.exists_notMem_support hb0
  exact ⟨y, (mem_wallLocus_sup_iff _).2 ⟨trivial, stalkIdeal_comap_le_of_notMem hy⟩⟩

/-- **The localization open `V`** of step 3. The wall of `π^M 𝒪_Y + b 𝒪_Y` and `b 𝒪_Y` in the whole of `Y`, as a torus stable open set of `A₂`. -/
noncomputable def IsStableLogResolution.localOpen (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) : (hLR.modelFrame hint).StableOpen :=
  (StableOpen.top (hLR.modelFrame hint)).wall
    ((hLR.isInvariant_comap_modelFrame hint (A.isStable_boundary.pow M).1).sup
      (hLR.isInvariant_comap_modelFrame hint hbinv))
    (hLR.isInvariant_comap_modelFrame hint hbinv) (hLR.nonempty_wallLocus hint hb0)

/-- A point lies in `V` if and only if `π^M 𝒪_Y ≤ b 𝒪_Y` at it. -/
theorem IsStableLogResolution.mem_localOpen_iff (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) {y : Y} :
    y ∈ (hLR.localOpen hint hbinv hb0).U ↔
      stalkIdeal ((A.boundary ^ M).comap g) y ≤ stalkIdeal (b.comap g) y :=
  (mem_wallLocus_sup_iff (StableOpen.top (hLR.modelFrame hint))).trans (and_iff_right trivial)

/-- The points over the complement of the support of `b` lie in `V`. -/
theorem IsStableLogResolution.mem_localOpen_of_notMem (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) {y : Y} (hy : g y ∉ b.support) :
    y ∈ (hLR.localOpen hint hbinv hb0).U :=
  (hLR.mem_localOpen_iff hint hbinv hb0).2 (stalkIdeal_comap_le_of_notMem hy)

/-- **The frame `A_V`**: the restriction of `A₂` to `V`. -/
noncomputable def IsStableLogResolution.localFrame (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) : LinkFrame.{u} k :=
  (hLR.modelFrame hint).restrictOpen (hLR.localOpen hint hbinv hb0)

/-- If `A` satisfies the chain conditions, so does `A_V`. -/
theorem IsStableLogResolution.chainConditions_localFrame (hA : A.ChainConditions)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) :
    (hLR.localFrame hA.integral hbinv hb0).ChainConditions :=
  haveI := hLR.isIntegral
  chainConditions_restrictOpen
    (chainConditions_blowupFrame hA hLR.isStable hLR.isNormalizedBlowup) _

/-- If `A` fixes the powers of its boundary, so does `A_V`. -/
theorem IsStableLogResolution.fixesBoundaryPow_localFrame (hA' : A.FixesBoundaryPow)
    (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hbinv : A.IsInvariant b)
    (hb0 : ∃ x, x ∉ b.support) : (hLR.localFrame hint hbinv hb0).FixesBoundaryPow :=
  haveI := hLR.isIntegral
  fixesBoundaryPow_restrictOpen
    (fixesBoundaryPow_blowupFrame hA' hint hLR.isStable hLR.isNormalizedBlowup) _

/-- The effective dimension of `A_V` is that of `A`. -/
theorem IsStableLogResolution.n_localFrame (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) :
    (hLR.localFrame hint hbinv hb0).n = A.n :=
  haveI := hLR.isIntegral
  (n_restrictOpen _).trans (n_blowupFrame hint hLR.isStable hLR.isNormalizedBlowup)

/-- The torus rank of `A_V` is that of `A`. -/
theorem IsStableLogResolution.j_localFrame (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support) :
    (hLR.localFrame hint hbinv hb0).j = A.j :=
  haveI := hLR.isIntegral
  (j_restrictOpen _).trans (j_blowupFrame hint hLR.isStable hLR.isNormalizedBlowup)

end LinkFrame

end Singularity
