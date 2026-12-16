/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.TowerExists
import Singularity.Flows.Proof.Level.InvTerminal
import Singularity.Flows.Proof.Level.ArtinSchreierQuotient
import Singularity.Flows.Proof.Level.Isometric.BaseChange
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange

/-!
# Quotient coordinates of the kind `inv`

This file completes item F24 of the plan for Statement F (issue #1434). Over a large field of
characteristic `p`, a model with the deck properties and finitely many deck transformations has
quotient coordinates of the kind `inv`, so the input `Singularity.Model.InvLevelOfDeckFiniteLt`
holds, and with it `Singularity.Model.InvLevelOfDeckFinite`.

## Main results

* `Singularity.Model.PowerSeriesModel.DeckProperties.quotientRel_inv_iff`: two points are related
  for the kind `inv` exactly when a deck transformation maps the first to the second.
* `Singularity.Model.PowerSeriesModel.DeckProperties.hasQuotientCoordinates_inv`: quotient
  coordinates of the kind `inv` for a model with finitely many deck transformations.
* `Singularity.Model.invLevelOfDeckFiniteLt` and `Singularity.Model.invLevelOfDeckFinite`.

## Proof

The deck group acts freely and homogeneously, so it has a stage `(Γ, W)` of the quotient by the
set of all deck transformations. The tower `W` is a quotient polydisc over every spherically
complete field, also after mapping to a big extension. The base map is fixed by the deck
transformations, so it is a bounded series in `W`. Over a big extension the fibres of `W` are the
orbits of the deck transformations, which are the images of those of the model, and since deck
transformations keep fibre norms these orbits are the classes of the relation of the kind `inv`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n}

/-- Two points are related for the kind `inv` exactly when a deck transformation maps the first to
the second, for a model with the deck properties. -/
theorem DeckProperties.quotientRel_inv_iff (hD : S.DeckProperties hj) {a a' : Fin j → P}
    (ha : InOpenUnitPolydisc w a) :
    S.QuotientRel hj .inv a a' ↔
      ∃ δ ∈ {δ | S.IsDeckTransformation hj δ}, a' = fun m => valueAt w a (δ m) :=
  ⟨fun h => h.2, fun ⟨δ, hδ, he⟩ => ⟨he ▸ hD.hasSameFibreNorms δ hδ a ha, δ, hδ, he⟩⟩

/-- **Quotient coordinates of the kind `inv`.** Over a large field of characteristic `p`, a model
with the deck properties and finitely many deck transformations has quotient coordinates of the
kind `inv`. -/
theorem DeckProperties.hasQuotientCoordinates_inv [Fact p.Prime] [CharP P p]
    (hL : IsLargeValuedField k w) (hD : S.DeckProperties hj)
    (hF : S.DeckTransformationsFinite hj) :
    S.HasQuotientCoordinates hj .inv := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hsc := hL.isSphericallyComplete
  let := hD.group hsc
  have : Finite (S.DeckTransformations hj) := hF.to_subtype
  obtain ⟨r, W, hW⟩ := (hD.isFreeHomogeneousAction hsc).exists_quotientStage hL
  have hG : Set.range (fun a : S.DeckTransformations hj => a.1) =
      {δ | S.IsDeckTransformation hj δ} :=
    Set.ext fun δ => ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨δ, h⟩, rfl⟩⟩
  rw [hG] at hW
  have hβ : ∀ m, ∃ g, IsUnitBounded w g ∧ S.baseMap hj m = subst W g ∧
      unitNorm w g = unitNorm w (S.baseMap hj m) := fun m =>
    (hW.invariant _ (S.isUnitBounded_baseMap hj m)).1 fun δ hδ => hδ.2.1 m
  choose β hβ using hβ
  have hsame : ∀ (E : BigIsometricExtension k w) (S' : PowerSeriesModel p E.val (E.i.comp η) t j),
      S.IsBaseChange E S' → ∀ a a' : Fin j → E.Q, InOpenUnitPolydisc E.val a →
        InOpenUnitPolydisc E.val a' →
        ((∀ m, valueAt E.val a (MvPowerSeries.map (E.i : P →+* E.Q) (W m)) =
            valueAt E.val a' (MvPowerSeries.map (E.i : P →+* E.Q) (W m))) ↔
          S'.QuotientRel hj .inv a a') := by
    intro E S' hS' a a' ha ha'
    refine (hW.fibre E a a' ha ha').trans
      (Iff.trans ?_ ((hD.of_isBaseChange hL hS').quotientRel_inv_iff ha).symm)
    constructor
    · rintro ⟨δ, hδ, he⟩
      exact ⟨_, (hD.isDeckTransformation_iff hS').2 ⟨δ, hδ, rfl⟩, he⟩
    · rintro ⟨δ', hδ', he⟩
      obtain ⟨δ, hδ, rfl⟩ := (hD.isDeckTransformation_iff hS').1 hδ'
      exact ⟨δ, hδ, he⟩
  refine ⟨W, β, ?_⟩
  exact
    { isQuotientPolydisc := hW.tower.isQuotientPolydisc hsc
      isQuotientPolydisc_baseChange := fun E =>
        haveI : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
        (hW.tower.map (E.i : P →+* E.Q) E.val_i hp).isQuotientPolydisc
          E.isLarge.isSphericallyComplete
      exists_isArtinSchreierTower := ⟨r, hW.tower⟩
      baseMap_eq := fun m => ⟨(hβ m).1, (hβ m).2.1⟩
      separates := fun a a' ha ha' => by
        have h : (∀ m, valueAt w a (MvPowerSeries.map (RingHom.id P) (W m)) =
            valueAt w a' (MvPowerSeries.map (RingHom.id P) (W m))) ↔
            ∃ δ ∈ {δ | S.IsDeckTransformation hj δ},
              a' = fun m => valueAt w a (MvPowerSeries.map (RingHom.id P) (δ m)) :=
          hW.fibre (BigIsometricExtension.self hL) a a' ha ha'
        simp only [MvPowerSeries.map_id, RingHom.id_apply] at h
        exact h.trans (hD.quotientRel_inv_iff ha).symm
      separates_baseChange := hsame }

end PowerSeriesModel

variable {k : Type u} [Field k] {p : ℕ}

/-- **Levels of the kind `inv` below the last level** (item F24). -/
theorem invLevelOfDeckFiniteLt [Fact p.Prime] : InvLevelOfDeckFiniteLt k p := by
  intro _ K _ _ _ v n t s j hj _ _ _ _ P _ _ w η hL _ S _ hD hF
  have : CharP P p := charP_of_injective_ringHom (η : K →+* P).injective p
  exact Or.inr (hD.hasQuotientCoordinates_inv hL hF)

/-- **Levels of the kind `inv`** (item F24). -/
theorem invLevelOfDeckFinite [Fact p.Prime] : InvLevelOfDeckFinite k p :=
  invLevelOfDeckFinite_of_lt invLevelOfDeckFiniteLt

end Model

end Singularity
