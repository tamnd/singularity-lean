/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Descent
import Singularity.Flows.Proof.Level.LevelData

/-!
# Transitivity of the deck transformations from the origin

This file is part of item F23 of the plan for the proof of Statement F (issue #1434). The deck
properties of a power series model at level `j`
(`Singularity.Model.PowerSeriesModel.DeckProperties`) say that deck transformations keep fibre
norms and are determined by their value at one point. This file adds the converse at the origin:
every point with the same fibre norms as the origin is the value at the origin of a deck
transformation.

## Main definitions

* `Singularity.Model.PowerSeriesModel.DecksAreTransitive`: every point with the same fibre norms as
  the origin is the value at the origin of a deck transformation.
* `Singularity.Model.PowerSeriesModel.TransitiveDeckProperties`: the deck properties together with
  transitivity from the origin.
* `Singularity.Model.DeckTransitiveAtLevels`: over a perfect field and for `s < n`, if the model `S`
  of level data of the kind `top` has the deck properties, there is a separating flow or its deck
  transformations are transitive from the origin. This is an open hypothesis: it is not proved in
  this library.

## Main results

* `Singularity.Model.PowerSeriesModel.TransitiveDeckProperties.existsUnique`: for a point with the
  same fibre norms as the origin, the deck transformation taking the origin to it is unique.
* `Singularity.Model.transitiveDeckProperties_of_atLevels`: from `DeckTransitiveAtLevels` and the
  deck properties, a separating flow or the transitive deck properties.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  (S : PowerSeriesModel p w η t j) (hj : j ≤ n)

/-- The deck transformations of `S` are transitive from the origin: every point `a'` with the same
fibre norms as the origin is the value at the origin of a deck transformation. -/
def DecksAreTransitive : Prop :=
  ∀ a' : Fin j → P, S.HasSameFibreNorms hj 0 a' →
    ∃ δ, S.IsDeckTransformation hj δ ∧ a' = fun m => valueAt w 0 (δ m)

/-- The deck properties of `S` together with transitivity of the deck transformations from the
origin. -/
structure TransitiveDeckProperties : Prop extends S.DeckProperties hj where
  transitive : S.DecksAreTransitive hj

variable {S hj}

/-- With the transitive deck properties, the deck transformation taking the origin to a point with
the same fibre norms is unique. -/
theorem TransitiveDeckProperties.existsUnique (h : S.TransitiveDeckProperties hj)
    {a' : Fin j → P} (ha : S.HasSameFibreNorms hj 0 a') :
    ∃! δ, S.IsDeckTransformation hj δ ∧ a' = fun m => valueAt w 0 (δ m) := by
  obtain ⟨δ, hδ, rfl⟩ := h.transitive a' ha
  exact ⟨δ, ⟨hδ, rfl⟩, fun δ' ⟨hδ', he⟩ => h.free 0 ha.1.1 δ' δ hδ' hδ he.symm⟩

end PowerSeriesModel

variable (k : Type u) [Field k] (p : ℕ)

/-- **Transitive deck transformations at the levels** (part of item F23). Over a perfect field `k`,
for a state frame with `s < n`, if the model `S` of level data of the kind `top` has the deck
properties, there is a separating flow or the deck transformations of `S` are transitive from the
origin. -/
def DeckTransitiveAtLevels : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t j hj .top,
        Y.S.DeckProperties hj → HasSeparatingFlow k v ∨ Y.S.DecksAreTransitive hj

variable {k p}

/-- From `DeckTransitiveAtLevels` and the deck properties of the model `S` of level data of the
kind `top`, there is a separating flow or `S` has the transitive deck properties. -/
theorem transitiveDeckProperties_of_atLevels [PerfectField k] (h : DeckTransitiveAtLevels k p)
    {K : Type u} [Field K] [CharP K p] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}
    {t : Fin n → K} {s j : ℕ} {hj : j ≤ n} (hF : StateFrame k p v t s) (hsj : s ≤ j)
    (hs : s < n) {P : Type u} [Field P] [Algebra k P] [ExpChar P p] {w : Valuation P ℝ≥0}
    {η : K →ₐ[k] P} (hη : ∀ g, w (η g) = v g) (Y : LevelData p w η t j hj .top)
    (hD : Y.S.DeckProperties hj) :
    HasSeparatingFlow k v ∨ Y.S.TransitiveDeckProperties hj :=
  (h K v t s j hj hF hsj hs P w η hη Y hD).imp id fun hT => { hD with transitive := hT }

end Model

end Singularity
