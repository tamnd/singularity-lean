/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Descent
import Singularity.Flows.Proof.Frame.Reduced
import Singularity.Flows.Proof.Level.LevelData

/-!
# The inputs of the descent

This file closes item F42 of the plan for the proof of Statement F (issue #1434). It states the inputs of the descent at one level, and assembles from them the step and the end of the descent (`Singularity.Model.ModelStep`, `Singularity.Model.NoModelAtEnd`), hence Statement F over perfect fields.

Throughout, `t : Fin n → K`, `s` is a state frame of `(K, v)` (`Singularity.Model.StateFrame`), `s ≤ j ≤ n`, and `η : K → P` is an isometric `k`-embedding into a valued field `(P, w)`.

## The inputs

* `ExistsTopCoordinates`: over a large field, a model at level `j` with fibre coordinates has quotient coordinates of the kind `top`.
* `ExistsIsometricLevel`: over a large field, a model with fibre coordinates and quotient coordinates of the kind `κ` (with the deck properties when `κ = inv`) gives level data of the kind `κ` (`Singularity.Model.LevelData`) whose tangent setting preserves orthonormality. The deck properties pass from the model to the model `S₀` of the level data, and finiteness of the deck transformations comes back.
* `ExistsOrthonormalFrame`: such level data have an orthonormal flag frame (`Singularity.Hull.OrthonormalFlagFrame`).
* `WoundFrameOfFrame`: there is a separating flow or level data with a frame have a wound frame (`Singularity.Hull.OrthonormalFlagFrame.IsWound`). It follows from `FlowOfNotWound`, which says that a frame that is not wound gives a separating flow (`woundFrameOfFrame_of_flowOfNotWound`).
* `DeckPropertiesAtLevels`: over a perfect field and for `s < n`, there is a separating flow or the model `S` of level data of the kind `top` has the deck properties.
* `FlowOfInfiniteDecks`: infinitely many deck transformations at a level of the kind `top` give a separating flow.
* `InvLevelOfDeckFinite`: over a perfect field and for `s < n`, there is a separating flow or a model with the deck properties and finitely many deck transformations has quotient coordinates of the kind `inv`.
* `FiniteZeroPairsOfWound`: over a perfect field and for `s < n`, at a level of the kind `inv` with a wound frame, there is a separating flow or finitely many points have the base value of the origin.
* `FlatLevelOfFinitePairs`: over a perfect field and for `s < n`, at level data of the kind `inv`, if finitely many points have the base value of the origin, there is a separating flow or the model `S` has quotient coordinates of the kind `flat`.
* `WoundDichotomy`: a wound frame at a level `j + 1` of the kind `flat` gives a separating flow or a model at level `j`.
* `NotWoundAtEnd`: over a perfect field, at the level `s < n` of the state frame, there is a separating flow or frames of level data of the kind `top` are not wound.

## Main results

* `Singularity.Model.modelStep_of_inputs`: the step of the descent from the inputs.
* `Singularity.Model.noModelAtEnd_of_inputs`: the end of the descent from the inputs.
* `Singularity.Model.approximateAdditiveFlowPerfectInDim_of_inputs`: Statement F over perfect fields from the inputs over every perfect field.
-/

open NNReal

universe u

namespace Singularity

namespace Model

open Hull PowerSeriesModel

variable (k : Type u) [Field k] (p : ℕ)

/-- **Top coordinates** (item F22). Over a large field, a model at level `j` with fibre coordinates
has quotient coordinates of the kind `top`. -/
def ExistsTopCoordinates : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      IsLargeValuedField k w → (∀ g, w (η g) = v g) →
      ∀ S : PowerSeriesModel p w η t j, S.HasFibreCoordinates → S.HasQuotientCoordinates hj .top

/-- **Isometric level data** (item F26). Over a large field, a model at level `j` with fibre
coordinates and quotient coordinates of the kind `κ`, with the deck properties and genericity
(`Singularity.Model.PowerSeriesModel.IsGeneric`) when `κ = inv`, gives level data of the kind `κ` over an isometric embedding whose tangent setting preserves
orthonormality. The deck properties of the model pass to the model `S₀` of the level data, and
finitely many deck transformations of `S₀` give finitely many deck transformations of the model. -/
def ExistsIsometricLevel : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      IsLargeValuedField k w → (∀ g, w (η g) = v g) →
      ∀ (S : PowerSeriesModel p w η t j) (κ : QuotientKind), S.HasFibreCoordinates →
        S.HasQuotientCoordinates hj κ → (κ = .inv → S.DeckProperties hj ∧ S.IsGeneric) →
        ∃ (Q : Type u) (_ : Field Q) (_ : Algebra k Q) (_ : ExpChar Q p)
          (w' : Valuation Q ℝ≥0) (η' : K →ₐ[k] Q) (Y : LevelData p w' η' t j hj κ),
          (∀ g, w' (η' g) = v g) ∧ Y.T.toTangentSetting.OrthonormalPreserved ∧
            (S.DeckProperties hj → Y.S₀.DeckProperties hj) ∧
            (Y.S₀.DeckTransformationsFinite hj → S.DeckProperties hj →
              S.DeckTransformationsFinite hj)

/-- **Orthonormal frames** (item F28). Over a perfect field `k`, for a state frame with `s < n`,
level data whose tangent setting preserves orthonormality have an orthonormal flag frame, unless
`(K, v)` has a separating flow. -/
def ExistsOrthonormalFrame : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (κ : QuotientKind) (Y : LevelData p w η t j hj κ),
        Y.T.toTangentSetting.OrthonormalPreserved →
          HasSeparatingFlow k v ∨ Nonempty (OrthonormalFlagFrame Y.T.toTangentSetting)

/-- **Flows from frames that are not wound** (item F41). Over a perfect field `k`, for a state
frame with `s < n`, an orthonormal flag frame of level data that is not wound gives a separating
flow. -/
def FlowOfNotWound : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (κ : QuotientKind) (Y : LevelData p w η t j hj κ)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → ¬ F.IsWound → HasSeparatingFlow k v

/-- **Wound frames from frames** (item F41, the form the descent uses). Over a perfect field `k`,
for a state frame with `s < n`, if level data have an orthonormal flag frame, there is a separating
flow or the level data have a wound orthonormal flag frame. -/
def WoundFrameOfFrame : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (κ : QuotientKind) (Y : LevelData p w η t j hj κ)
        (_ : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved →
          HasSeparatingFlow k v ∨ ∃ F' : OrthonormalFlagFrame Y.T.toTangentSetting, F'.IsWound

/-- **Deck properties at the levels** (item F23). Over a perfect field `k`, for a state frame with
`s < n`, there is a separating flow or the model `S` of level data of the kind `top` has the deck
properties. -/
def DeckPropertiesAtLevels : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t j hj .top,
        HasSeparatingFlow k v ∨ Y.S.DeckProperties hj

/-- **Flows from infinitely many deck transformations** (item F31). Over a perfect field `k`,
for a state frame with `s < n`, at level data of the kind `top` with an orthonormal flag frame, if
the models `S₀` and `S` have the deck properties and `S₀` has infinitely many deck
transformations, there is a separating flow. -/
def FlowOfInfiniteDecks : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t j hj .top,
        Y.S₀.DeckProperties hj → Y.S.DeckProperties hj → ¬ Y.S₀.DeckTransformationsFinite hj →
        Y.T.toTangentSetting.OrthonormalPreserved →
        Nonempty (OrthonormalFlagFrame Y.T.toTangentSetting) → HasSeparatingFlow k v

/-- **Levels of the kind `inv`** (item F24). Over a perfect field `k`, for a state frame with
`s < n`, over a large field, there is a separating flow or a model with fibre coordinates, the deck
properties and finitely many deck transformations has quotient coordinates of the kind `inv`. -/
def InvLevelOfDeckFinite : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      IsLargeValuedField k w → (∀ g, w (η g) = v g) →
      ∀ S : PowerSeriesModel p w η t j, S.HasFibreCoordinates → S.DeckProperties hj →
        S.DeckTransformationsFinite hj → HasSeparatingFlow k v ∨ S.HasQuotientCoordinates hj .inv

/-- **Finitely many points over the origin** (item F34). Over a perfect field `k`, for a state
frame with `s < n`, at level data of the kind `inv` whose model `S₀` has the deck properties, a
wound orthonormal flag frame gives a separating flow or finitely many points with the base value of
the origin. -/
def FiniteZeroPairsOfWound : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t j hj .inv,
        Y.S₀.DeckProperties hj → Y.T.toTangentSetting.OrthonormalPreserved →
        ∀ F : OrthonormalFlagFrame Y.T.toTangentSetting, F.IsWound →
          HasSeparatingFlow k v ∨ {a | Y.S.SameBaseValue hj 0 a}.Finite

/-- **Levels of the kind `flat`** (item F25). Over a perfect field `k`, for a state frame with
`s < n`, at level data of the kind `inv` whose model `S₀` has the deck properties and whose tangent
setting preserves orthonormality, if finitely many points have the base value of the origin for the
model `S`, then there is a separating flow or `S` has quotient coordinates of the kind `flat`.

The statement is for level data, not for an arbitrary model: for an arbitrary model nothing ties
the base map near the origin to the base map elsewhere, and a base map such as
`(x, y) ↦ (x, y (x - c))` with `0 < |c| < 1` has a finite fibre over the origin and an infinite
fibre over `(c, 0)`, while the fibres of quotient coordinates are finite. -/
def FlatLevelOfFinitePairs : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t j hj .inv,
        Y.S₀.DeckProperties hj → Y.T.toTangentSetting.OrthonormalPreserved →
        {a | Y.S.SameBaseValue hj 0 a}.Finite →
          HasSeparatingFlow k v ∨ Y.S.HasQuotientCoordinates hj .flat

/-- **The wound dichotomy** (item F36). Over a perfect field `k`, a wound orthonormal flag frame
of level data of the kind `flat` at level `j + 1` gives a separating flow or a model at level
`j`. -/
def WoundDichotomy : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (Y : LevelData p w η t (j + 1) hj .flat)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → F.IsWound →
          HasSeparatingFlow k v ∨ ExistsPowerSeriesModel k p v t j

/-- **No wound frame at the end** (item F33). Over a perfect field `k`, at the level `s < n` of the
state frame, there is a separating flow or the orthonormal flag frames of level data of the kind
`top` whose model `S₀` has the deck properties are not wound. -/
def NotWoundAtEnd : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s : ℕ) (hs : s ≤ n), StateFrame k p v t s → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t s hs .top,
        Y.S₀.DeckProperties hs → Y.T.toTangentSetting.OrthonormalPreserved →
        ∀ F : OrthonormalFlagFrame Y.T.toTangentSetting, HasSeparatingFlow k v ∨ ¬ F.IsWound

/-- **The inputs of the descent** over `k`: the initial model and the eleven inputs at one level. -/
structure DescentInputs : Prop where
  initialModel : InitialModel k p
  existsTopCoordinates : ExistsTopCoordinates k p
  existsIsometricLevel : ExistsIsometricLevel k p
  existsOrthonormalFrame : ExistsOrthonormalFrame k p
  woundFrameOfFrame : WoundFrameOfFrame k p
  deckPropertiesAtLevels : DeckPropertiesAtLevels k p
  flowOfInfiniteDecks : FlowOfInfiniteDecks k p
  invLevelOfDeckFinite : InvLevelOfDeckFinite k p
  finiteZeroPairsOfWound : FiniteZeroPairsOfWound k p
  flatLevelOfFinitePairs : FlatLevelOfFinitePairs k p
  woundDichotomy : WoundDichotomy k p
  notWoundAtEnd : NotWoundAtEnd k p

variable {k p}

/-- **Wound frames from frames that are not wound.** `FlowOfNotWound` gives `WoundFrameOfFrame`: a
wound frame is its own wound frame, and a frame that is not wound gives a separating flow. -/
theorem woundFrameOfFrame_of_flowOfNotWound (h : FlowOfNotWound k p) : WoundFrameOfFrame k p := by
  intro _ K _ _ _ v n t s j hj hfr hsj hsn P _ _ _ w η hη κ Y F hY
  by_cases hF : F.IsWound
  · exact .inr ⟨F, hF⟩
  · exact .inl (h K v t s j hj hfr hsj hsn P w η hη κ Y F hY hF)

namespace DescentInputs

variable (h : DescentInputs k p)
include h

/-- Without a separating flow, level data whose tangent setting preserves orthonormality have a
wound orthonormal flag frame. -/
theorem exists_isWound [PerfectField k] {K : Type u} [Field K] [CharP K p] [Algebra k K]
    {v : Valuation K ℝ≥0} {n : ℕ} {t : Fin n → K} {s j : ℕ} {hj : j ≤ n}
    (hfr : StateFrame k p v t s) (hsj : s ≤ j) (hsn : s < n) (hb : ¬ HasSeparatingFlow k v) {P : Type u} [Field P] [Algebra k P] [ExpChar P p]
    {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} (hη : ∀ g, w (η g) = v g) {κ : QuotientKind}
    (Y : LevelData p w η t j hj κ) (hY : Y.T.toTangentSetting.OrthonormalPreserved) :
    ∃ F : OrthonormalFlagFrame Y.T.toTangentSetting, F.IsWound := by
  obtain ⟨F⟩ :=
    (h.existsOrthonormalFrame K v t s j hj hfr hsj hsn P w η hη κ Y hY).resolve_left hb
  exact (h.woundFrameOfFrame K v t s j hj hfr hsj hsn P w η hη κ Y F hY).resolve_left hb

/-- Without a separating flow, a model at level `j` gives a generic model at level `j` with the
deck properties. -/
theorem exists_model_deckProperties [PerfectField k] {K : Type u} [Field K] [CharP K p]
    [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ} {t : Fin n → K} {s j : ℕ} (hj : j ≤ n)
    (hfr : StateFrame k p v t s) (hsj : s ≤ j) (hsn : s < n) (hb : ¬ HasSeparatingFlow k v)
    (hmod : ExistsPowerSeriesModel k p v t j) :
    ∃ (Q : Type u) (_ : Field Q) (_ : Algebra k Q) (w : Valuation Q ℝ≥0) (η : K →ₐ[k] Q),
      IsLargeValuedField k w ∧ (∀ g, w (η g) = v g) ∧
        ∃ S : PowerSeriesModel p w η t j, S.HasFibreCoordinates ∧ S.DeckProperties hj ∧
          S.IsGeneric := by
  obtain ⟨P, _, _, w, η, hw, hη, S, hS⟩ := hmod
  obtain ⟨Q, _, _, _, w', η', Y, hη', -, -, -⟩ :=
    h.existsIsometricLevel K v t s j hj hfr hsj P w η hw hη S .top hS
      (h.existsTopCoordinates K v t s j hj hfr hsj P w η hw hη S hS) (fun e => by cases e)
  exact ⟨Q, _, _, w', η', Y.T.isLarge, hη', Y.S, Y.hasFibreCoordinates,
    (h.deckPropertiesAtLevels K v t s j hj hfr hsj hsn Q w' η' hη' Y).resolve_left hb, Y.isGeneric⟩

/-- **The step of the descent from the inputs.** -/
theorem modelStep [PerfectField k] : ModelStep k p := by
  intro K _ _ _ v n t s j hfr hsj hjn hb hmod
  have hj : j + 1 ≤ n := hjn
  have hsn : s < n := by omega
  have hsj' : s ≤ j + 1 := hsj.trans (Nat.le_succ j)
  -- A model at level `j + 1` with the deck properties.
  obtain ⟨P₁, _, _, w₁, η₁, hw₁, hη₁, S₁, hS₁, hD₁, hG₁⟩ :=
    h.exists_model_deckProperties hj hfr hsj' hsn hb hmod
  -- Level data of the kind `top`; the deck transformations are finite.
  obtain ⟨Q₁, _, _, _, w₁', η₁', Y₁, hη₁', hO₁, hd₁, hfin₁⟩ :=
    h.existsIsometricLevel K v t s (j + 1) hj hfr hsj' P₁ w₁ η₁ hw₁ hη₁ S₁ .top hS₁
      (h.existsTopCoordinates K v t s (j + 1) hj hfr hsj' P₁ w₁ η₁ hw₁ hη₁ S₁ hS₁)
      (fun e => by cases e)
  have hfin : S₁.DeckTransformationsFinite hj := by
    refine hfin₁ (by_contra fun hinf => hb ?_) hD₁
    exact h.flowOfInfiniteDecks K v t s (j + 1) hj hfr hsj' hsn Q₁ w₁' η₁' hη₁' Y₁ (hd₁ hD₁)
      ((h.deckPropertiesAtLevels K v t s (j + 1) hj hfr hsj' hsn Q₁ w₁' η₁' hη₁' Y₁).resolve_left
        hb) hinf hO₁
      ((h.existsOrthonormalFrame K v t s (j + 1) hj hfr hsj' hsn Q₁ w₁' η₁' hη₁' .top Y₁
        hO₁).resolve_left hb)
  -- Level data of the kind `inv`; finitely many points over the origin.
  obtain ⟨Q₂, _, _, _, w₂, η₂, Y₂, hη₂, hO₂, hd₂, -⟩ :=
    h.existsIsometricLevel K v t s (j + 1) hj hfr hsj' P₁ w₁ η₁ hw₁ hη₁ S₁ .inv hS₁
      ((h.invLevelOfDeckFinite K v t s (j + 1) hj hfr hsj' hsn P₁ w₁ η₁ hw₁ hη₁ S₁ hS₁ hD₁
        hfin).resolve_left hb)
      (fun _ => ⟨hD₁, hG₁⟩)
  obtain ⟨F₂, hF₂⟩ := h.exists_isWound hfr hsj' hsn hb hη₂ Y₂ hO₂
  have hpairs := (h.finiteZeroPairsOfWound K v t s (j + 1) hj hfr hsj' hsn Q₂ w₂ η₂ hη₂ Y₂
    (hd₂ hD₁) hO₂ F₂ hF₂).resolve_left hb
  -- Level data of the kind `flat`, and the wound dichotomy.
  obtain ⟨Q₃, _, _, _, w₃, η₃, Y₃, hη₃, hO₃, -, -⟩ :=
    h.existsIsometricLevel K v t s (j + 1) hj hfr hsj' Q₂ w₂ η₂ Y₂.T.isLarge hη₂ Y₂.S .flat
      Y₂.hasFibreCoordinates
      ((h.flatLevelOfFinitePairs K v t s (j + 1) hj hfr hsj' hsn Q₂ w₂ η₂ hη₂ Y₂ (hd₂ hD₁) hO₂
        hpairs).resolve_left hb)
      (fun e => by cases e)
  obtain ⟨F₃, hF₃⟩ := h.exists_isWound hfr hsj' hsn hb hη₃ Y₃ hO₃
  exact (h.woundDichotomy K v t s j hj hfr hsj Q₃ w₃ η₃ hη₃ Y₃ F₃ hO₃ hF₃).resolve_left hb

/-- **The end of the descent from the inputs.** -/
theorem noModelAtEnd [PerfectField k] : NoModelAtEnd k p := by
  intro K _ _ _ v n t s hfr hsn hb hmod
  have hs : s ≤ n := hsn.le
  obtain ⟨P, _, _, w, η, hw, hη, S, hS, hD, -⟩ :=
    h.exists_model_deckProperties hs hfr le_rfl hsn hb hmod
  obtain ⟨Q, _, _, _, w', η', Y, hη', hO, hd, -⟩ :=
    h.existsIsometricLevel K v t s s hs hfr le_rfl P w η hw hη S .top hS
      (h.existsTopCoordinates K v t s s hs hfr le_rfl P w η hw hη S hS) (fun e => by cases e)
  obtain ⟨F, hF⟩ := h.exists_isWound hfr le_rfl hsn hb hη' Y hO
  exact (h.notWoundAtEnd K v t s hs hfr hsn Q w' η' hη' Y (hd hD) hO F).resolve_left hb hF

end DescentInputs

/-- **Statement F over perfect fields from the inputs.** If the inputs of the descent hold over
every perfect field of characteristic `p`, then Statement F holds over perfect fields in every
dimension `n`. -/
theorem approximateAdditiveFlowPerfectInDim_of_inputs [Fact p.Prime] (n : ℕ)
    (h : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], DescentInputs k p) :
    ApproximateAdditiveFlowPerfectInDim.{u} p n :=
  approximateAdditiveFlowPerfectInDim_of_descent n fun k _ _ _ =>
    have : PerfectField k := PerfectRing.toPerfectField k p
    ⟨(h k).initialModel, (h k).modelStep, (h k).noModelAtEnd⟩

end Model

end Singularity
