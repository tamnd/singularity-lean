/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Models
import Singularity.Link.Separation

/-!
# Model independence away from the boundary

This file proves Theorem 7.3.5(1) of Volume 10. Let `p : Y ⟶ X` be separated, universally closed
and an isomorphism over an open set `U` that contains the complement of `V(π)`. The restriction map
`v ↦ v.comap p` is a homeomorphism from the points `v` of `Y^beth` with `|π 𝒪_Y|_v ≠ 0` onto the
points `w` of `X^beth` with `|π|_w ≠ 0`, when `Y` is quasi-compact and `X` and `Y` are locally
Noetherian. By Proposition 7.1.6(4), `|π|_w ≠ 0` says that the point of `X^an` under `w` is not in
`V(π)`, so these are the sets `Y^beth \ V(π 𝒪_Y)^an` and `X^beth \ V(π)^an` of the book. The
topology is the one of `Singularity.BethPoint`, induced by the norms of ideal sheaves.

The bijection is the valuative criterion, as for the normalized link in
`Singularity.LinkPoint.comap_bijective`. The book proves that the inverse is continuous on `X^an`.
Here it follows from compactness. For `ε > 0` the set `{v | ε ≤ |π 𝒪_Y|_v}` is closed in the
compact space `Y^beth`, so its closed subsets have compact, hence closed, images in the Hausdorff
space `X^beth`. Near a point `w` with `|π|_w > ε` this shows that the restriction map is open.

## Main results

* `Singularity.BethPoint.continuous_comap`: the restriction map `Y^beth → X^beth` is continuous.
* `Singularity.BethPoint.exists_comap_eq`, `Singularity.BethPoint.comap_injOn`: the restriction map
  is a bijection between the points with `|π 𝒪_Y|_v ≠ 0` and the points with `|π|_w ≠ 0`.
* `Singularity.BethPoint.comapHomeomorph`: Theorem 7.3.5(1), it is a homeomorphism.
* `Singularity.IsModel.bethHomeomorph`: Theorem 7.3.5(1) for a model of a pair.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

namespace BethPoint

variable {X Y : Scheme.{u}}

/-- The restriction map `Y^beth → X^beth` along `f : Y ⟶ X` is continuous: the value of `J` at the
restriction of `w` is the value of `J 𝒪_Y` at `w`. -/
theorem continuous_comap (f : Y ⟶ X) : Continuous (comap f) := by
  refine isInducing_idealNorm.continuous_iff.mpr (continuous_pi fun J => ?_)
  simp only [Function.comp_apply, idealNorm_comap]
  exact continuous_idealNorm (J.comap f)

variable (p : Y ⟶ X) {U : X.Opens} [IsIso (p ∣_ U)] {π : X.IdealSheafData}

/-- Theorem 7.3.5(1), surjectivity: if `p : Y ⟶ X` is universally closed and an isomorphism over an
open set `U` that contains the complement of `V(π)`, every point `w` of `X^beth` with `|π|_w ≠ 0`
is the restriction of a point of `Y^beth`. -/
theorem exists_comap_eq [UniversallyClosed p] (hU : (π.support : Set X)ᶜ ⊆ U) (w : BethPoint X)
    (hw : w.idealNorm π ≠ 0) : ∃ v : BethPoint Y, v.comap p = w := by
  obtain ⟨l, hl⟩ := w.exists_toSpec_lift p hU hw
  exact ⟨_, (liesOver_ofSpec w l hl).eq_comap.symm⟩

/-- Theorem 7.3.5(1), injectivity: if moreover `p` is separated, two points `v` of `Y^beth` with
`|π 𝒪_Y|_v ≠ 0` and the same restriction are equal. -/
theorem comap_injOn [IsSeparated p] [UniversallyClosed p] (hU : (π.support : Set X)ᶜ ⊆ U) :
    Set.InjOn (comap p) {v : BethPoint Y | v.idealNorm (π.comap p) ≠ 0} := by
  intro v₁ hv₁ v₂ _ h
  have hw : (v₁.comap p).idealNorm π ≠ 0 := (idealNorm_comap p v₁ π).trans_ne hv₁
  obtain ⟨l, hl⟩ := (v₁.comap p).exists_toSpec_lift p hU hw
  have key : ∀ v : BethPoint Y, v.comap p = v₁.comap p →
      v = ofSpec (v₁.comap p).valuation l := by
    intro v hv
    have hw' : (v.comap p).idealNorm π ≠ 0 := by
      rw [hv]
      exact hw
    revert l
    rw [← hv]
    intro l hl
    exact eq_ofSpec_of_lift p v hU hw' l hl
  exact (key v₁ rfl).trans (key v₂ h.symm).symm

/-- The key step of Theorem 7.3.5(1): the restriction map is open at the points `v` with
`|π 𝒪_Y|_v ≠ 0`. For an open set `A` of `Y^beth` containing `v`, some open neighbourhood of the
restriction of `v` consists of restrictions of points of `A` with `|π 𝒪_Y| ≠ 0`. -/
theorem exists_isOpen_subset_image [IsSeparated p] [UniversallyClosed p]
    (hU : (π.support : Set X)ᶜ ⊆ U) [CompactSpace Y] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X] {A : Set (BethPoint Y)} (hA : IsOpen A) {v : BethPoint Y}
    (hvA : v ∈ A) (hv : v.idealNorm (π.comap p) ≠ 0) :
    ∃ W : Set (BethPoint X), IsOpen W ∧ v.comap p ∈ W ∧
      W ⊆ comap p '' (A ∩ {u | u.idealNorm (π.comap p) ≠ 0}) := by
  have hpos : 0 < v.idealNorm (π.comap p) := lt_of_le_of_ne (idealNorm_nonneg v _) hv.symm
  obtain ⟨ε, hε0, hεv⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < v.idealNorm (π.comap p) :=
    ⟨_, half_pos hpos, half_lt_self hpos⟩
  have hO : IsOpen {u : BethPoint Y | ε < u.idealNorm (π.comap p)} :=
    isOpen_lt continuous_const (continuous_idealNorm _)
  have hC : IsCompact ({u : BethPoint Y | ε ≤ u.idealNorm (π.comap p)} ∩
      (A ∩ {u | ε < u.idealNorm (π.comap p)})ᶜ) :=
    ((isClosed_le continuous_const (continuous_idealNorm _)).inter
      (hA.inter hO).isClosed_compl).isCompact
  have hFC := (hC.image (continuous_comap p)).isClosed
  refine ⟨{w | ε < w.idealNorm π} ∩ (comap p '' ({u : BethPoint Y | ε ≤ u.idealNorm (π.comap p)} ∩
      (A ∩ {u | ε < u.idealNorm (π.comap p)})ᶜ))ᶜ,
    (isOpen_lt continuous_const (continuous_idealNorm _)).inter hFC.isOpen_compl, ⟨?_, ?_⟩, ?_⟩
  · show ε < (v.comap p).idealNorm π
    rw [idealNorm_comap]
    exact hεv
  · rw [Set.mem_compl_iff]
    rintro ⟨u, ⟨hu, huAO⟩, hpu⟩
    have hu' : ε ≤ u.idealNorm (π.comap p) := hu
    have hu0 : u.idealNorm (π.comap p) ≠ 0 := (hε0.trans_le hu').ne'
    have huv : u = v := comap_injOn p hU hu0 hv hpu
    subst huv
    exact huAO ⟨hvA, hεv⟩
  · rintro w ⟨hw, hwC⟩
    have hw' : ε < w.idealNorm π := hw
    obtain ⟨u, rfl⟩ := exists_comap_eq p hU w (hε0.trans hw').ne'
    have hu : ε < u.idealNorm (π.comap p) := by
      rw [idealNorm_comap] at hw'
      exact hw'
    refine ⟨u, ⟨?_, (hε0.trans hu).ne'⟩, rfl⟩
    by_contra huA
    exact hwC ⟨u, ⟨hu.le, fun h => huA h.1⟩, rfl⟩

/-- The restriction map from the points `v` of `Y^beth` with `|π 𝒪_Y|_v ≠ 0` to the points `w` of
`X^beth` with `|π|_w ≠ 0`. -/
noncomputable def comapRestrict (π : X.IdealSheafData) :
    {v : BethPoint Y // v.idealNorm (π.comap p) ≠ 0} → {w : BethPoint X // w.idealNorm π ≠ 0} :=
  fun v => ⟨v.1.comap p, (idealNorm_comap p v.1 π).trans_ne v.2⟩

@[simp]
theorem coe_comapRestrict (v : {v : BethPoint Y // v.idealNorm (π.comap p) ≠ 0}) :
    (comapRestrict p π v : BethPoint X) = v.1.comap p :=
  rfl

theorem continuous_comapRestrict : Continuous (comapRestrict p π) :=
  ((continuous_comap p).comp continuous_subtype_val).subtype_mk _

/-- Theorem 7.3.5(1), bijectivity of the restriction map away from the boundary. -/
theorem comapRestrict_bijective [IsSeparated p] [UniversallyClosed p]
    (hU : (π.support : Set X)ᶜ ⊆ U) : Function.Bijective (comapRestrict p π) := by
  refine ⟨fun v₁ v₂ h => Subtype.ext (comap_injOn p hU v₁.2 v₂.2 (congrArg Subtype.val h)),
    fun w => ?_⟩
  obtain ⟨v, hv⟩ := exists_comap_eq p hU w.1 w.2
  refine ⟨⟨v, ?_⟩, Subtype.ext hv⟩
  rw [← idealNorm_comap, hv]
  exact w.2

theorem isOpenMap_comapRestrict [IsSeparated p] [UniversallyClosed p]
    (hU : (π.support : Set X)ᶜ ⊆ U) [CompactSpace Y] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X] : IsOpenMap (comapRestrict p π) := by
  intro A hA
  obtain ⟨A', hA', rfl⟩ := isOpen_induced_iff.1 hA
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨⟨v, hv⟩, hvA, rfl⟩
  obtain ⟨W, hW, hvW, hWA⟩ := exists_isOpen_subset_image p hU hA' hvA hv
  refine ⟨Subtype.val ⁻¹' W, ?_, hW.preimage continuous_subtype_val, hvW⟩
  rintro ⟨w, hw⟩ hwW
  obtain ⟨u, ⟨huA, hu⟩, rfl⟩ := hWA hwW
  exact ⟨⟨u, hu⟩, huA, rfl⟩

/-- **Theorem 7.3.5(1)** of Volume 10: if `p : Y ⟶ X` is separated, universally closed and an
isomorphism over an open set that contains the complement of `V(π)`, with `Y` quasi-compact and `X`
and `Y` locally Noetherian, the restriction map is a homeomorphism from the points `v` of `Y^beth`
with `|π 𝒪_Y|_v ≠ 0` onto the points `w` of `X^beth` with `|π|_w ≠ 0`. -/
noncomputable def comapHomeomorph [IsSeparated p] [UniversallyClosed p]
    (hU : (π.support : Set X)ᶜ ⊆ U) [CompactSpace Y] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X] :
    {v : BethPoint Y // v.idealNorm (π.comap p) ≠ 0} ≃ₜ {w : BethPoint X // w.idealNorm π ≠ 0} :=
  (Equiv.ofBijective _ (comapRestrict_bijective p hU)).toHomeomorphOfContinuousOpen
    (continuous_comapRestrict p) (isOpenMap_comapRestrict p hU)

/-- The homeomorphism of Theorem 7.3.5(1) is the restriction map. -/
@[simp]
theorem coe_comapHomeomorph_apply [IsSeparated p] [UniversallyClosed p]
    (hU : (π.support : Set X)ᶜ ⊆ U) [CompactSpace Y] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X] (v : {v : BethPoint Y // v.idealNorm (π.comap p) ≠ 0}) :
    (comapHomeomorph p hU v : BethPoint X) = v.1.comap p :=
  rfl

end BethPoint

namespace IsModel

variable {X Y : Scheme.{u}} {p : Y ⟶ X} {π : X.IdealSheafData}

/-- Theorem 7.3.5(1) for a model `p` of `(X, π)` with `X` quasi-compact and locally Noetherian: the
restriction map is a homeomorphism from the points `v` of `Y^beth` with `|π 𝒪_Y|_v ≠ 0` onto the
points `w` of `X^beth` with `|π|_w ≠ 0`. -/
noncomputable def bethHomeomorph (hp : IsModel p π) [CompactSpace X] [IsLocallyNoetherian X] :
    {v : BethPoint Y // v.idealNorm (π.comap p) ≠ 0} ≃ₜ {w : BethPoint X // w.idealNorm π ≠ 0} :=
  haveI := hp.isProper
  haveI := hp.isIso_restrict
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  BethPoint.comapHomeomorph p (U := supportCompl π) fun _ hx => hx

end IsModel

end Singularity
