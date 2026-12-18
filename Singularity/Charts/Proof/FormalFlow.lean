/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ChartPBasis
import Singularity.Statements.FFinite

/-!
# Formal flows

The proof of Statement C runs by induction on the corank, and the induction needs a class of maps `α : L → L⟦X⟧` that is larger than the coordinate translations of Definition 20.1.7. After a translation `α` is pushed along a new variable `u` that it fixes, it becomes the rescaled map `f ↦ α(f)(u X)`. This map is no longer the translation along a coordinate of a chart, but it keeps the three properties that the proof uses: it is a `k`-algebra map with constant term the identity, it has a cap in `(0, 1)`, and it has a group law. This file defines that class and its radius.

**Group laws.** A coordinate translation along a non-monomial or residue coordinate is iterative, `α^{(t)} ∘ α^{(s)} = α^{(s + t)}`, and along a monomial coordinate it has the multiplicative law `α^{(t)} ∘ α^{(s)} = α^{(s + t + st)}` (Lemma 20.1.8(c)). Rescaling by `u` turns the law `s + t + c s t` into the law `s + t + c u s t`. So the class has the laws `s + t + c s t` for a constant `c` that the map fixes and with `|c| ≤ 1`.

**The radius.** The radius of a formal flow is the radius of Definition 18.3.2, cut off at the cap. A formal flow is norm-nonincreasing at `ρ ≤ cap` exactly when `ρ ≤ r`, so the conclusions of Statement C about the radius of a translation can be read off `r`.

## Main definitions and results

* `HasseSchmidtMap.HasLaw θ c`: the law `θ^{(t)} ∘ θ^{(s)} = θ^{(s + t + c s t)}`.
* `HasseSchmidtMap.hasLaw_zero_iff`: the law with `c = 0` is iterativity (Definition 18.2.2).
* `Charts.FormalFlow L`: a formal flow of the subfield `L`.
* `Charts.FormalFlow.radius`: its radius, in `[0, cap]`.
* `Charts.FormalFlow.isNormNonincreasingAt_iff`: for `ρ ≤ cap`, the flow is norm-nonincreasing at `ρ` if and only if `ρ ≤ r`.
* `Charts.FormalFlow.radius_lt_of_not_isNormNonincreasingAt`: `r < s` whenever the flow is not norm-nonincreasing at `s`.
* `Charts.FormalFlow.radius_eq_of_isTightAt`: tightness at `ρ ≤ cap` forces `r = ρ`.
* `Charts.FormalFlow.ExtendsTo`, `Charts.FormalFlow.ExtendsTo.radius_le`: an extension to a larger field has the same cap and at most the same radius.
* `Charts.IsCoordinateTranslation.toFormalFlow`, `Charts.IsCoordinateTranslation.coe_radius_toFormalFlow`: over an F-finite field, a coordinate translation with a cap is a formal flow, of radius `min(cap, r(α))`.

## The choices

The law constant `c` is part of the data, as an element of `L`, together with the facts that the flow fixes it and that `|c| ≤ 1`. For a coordinate translation it is `1` along a monomial coordinate and `0` otherwise. The radius is a real number in `[0, cap]` rather than a value in `[0, ∞]`, since the radius of Definition 18.3.2 is `∞` for the identity; the cap makes it finite. A formal flow is not asked to come from a chart, so the bounds of Lemma 20.1.9(a) in terms of the coordinates are not available; only the cap bounds the radius.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal ENNReal MvPowerSeries

universe u

namespace Singularity

namespace HasseSchmidtMap

variable {K : Type*} [CommRing K] (θ : HasseSchmidtMap K)

/-- The law `θ^{(t)} ∘ θ^{(s)} = θ^{(s + t + c s t)}` with constant `c`: applying `θ` coefficientwise in `t` to `θ(g)` in `s` gives `θ(g)` with `s + t + c s t` substituted for `s`. The variables are `s = X (inl ())` and `t = X (inr ())`. For `c = 0` this is iterativity, and for `c = 1` it is the multiplicative law of Lemma 20.1.8(c). -/
def HasLaw (c : K) : Prop :=
  ∀ g, extendCoeffwise θ.toRingHom (θ.toRingHom g) =
    subst (fun _ => (X (Sum.inl ()) + X (Sum.inr ()) + C c * X (Sum.inl ()) * X (Sum.inr ()) :
      MvPowerSeries (Unit ⊕ Unit) K)) (θ.toRingHom g)

/-- The law with constant `0` is iterativity (Definition 18.2.2). -/
theorem hasLaw_zero_iff : θ.HasLaw 0 ↔ θ.IsIterative := by
  rw [isIterative_iff, HasLaw]
  simp only [map_zero, zero_mul, add_zero]

/-- The coefficient `θ_0` makes every Hasse-Schmidt map isometric at `0`: the condition of Definition 18.3.2 at `Λ = 0` holds. -/
theorem isIsometricAt_zero {K : Type*} [Field K] (v : Valuation K ℝ≥0) (θ : HasseSchmidtMap K) :
    θ.IsIsometricAt v 0 := fun g m => by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [θ.coeff_zero_apply, pow_zero, mul_one]
  · rw [zero_pow hm.ne', mul_zero]
    exact zero_le

end HasseSchmidtMap

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A formal flow of the subfield `L`: a `k`-algebra map `α : L → L⟦X⟧` with constant term the identity, a cap in `(0, 1)`, and the law `α^{(t)} ∘ α^{(s)} = α^{(s + t + c s t)}` for a constant `c ∈ L` with `|c| ≤ 1` that `α` fixes. The coordinate translations with a cap are formal flows (`Charts.IsCoordinateTranslation.toFormalFlow`). -/
structure FormalFlow (L : IntermediateField k (HahnSeries ℝ κ)) where
  /-- The map `α : L → L⟦X⟧`. -/
  toAlgHom : L →ₐ[k] PowerSeries L
  constantCoeff_eq : ∀ f : L, PowerSeries.constantCoeff (toAlgHom f) = f
  /-- The cap. -/
  cap : ℝ≥0
  cap_pos : 0 < cap
  cap_lt_one : cap < 1
  /-- The constant `c` of the law `s + t + c s t`. -/
  lawConst : L
  absVal_lawConst_le_one : absVal (lawConst : HahnSeries ℝ κ) ≤ 1
  map_lawConst : toAlgHom lawConst = PowerSeries.C lawConst
  hasLaw : HasseSchmidtMap.HasLaw ⟨toAlgHom.toRingHom, constantCoeff_eq⟩ lawConst

namespace FormalFlow

variable {L : IntermediateField k (HahnSeries ℝ κ)} (F : FormalFlow L)

/-- A formal flow is a Hasse-Schmidt map of `L` (Definition 18.2.1). -/
def toHasseSchmidtMap : HasseSchmidtMap L where
  toRingHom := F.toAlgHom.toRingHom
  constantCoeff_apply' := F.constantCoeff_eq

/-- The law of a formal flow, as a law of its Hasse-Schmidt map. -/
theorem hasLaw' : F.toHasseSchmidtMap.HasLaw F.lawConst :=
  F.hasLaw

/-- Norm-nonincreasing at `ρ` is the condition of Definition 18.3.2 for the Hasse-Schmidt map of the flow, with the absolute value of `Ω` restricted to `L`. -/
theorem isIsometricAt_iff (ρ : ℝ≥0) :
    F.toHasseSchmidtMap.IsIsometricAt (absVal.comap (algebraMap L (HahnSeries ℝ κ))) ρ ↔
      IsNormNonincreasingAt L F.toAlgHom ρ := by
  simp only [HasseSchmidtMap.IsIsometricAt, IsNormNonincreasingAt, seriesCoeff, ofAmbient_coe,
    Valuation.comap_apply, HasseSchmidtMap.coeff_apply]
  rfl

/-- The radius of Definition 18.3.2 of the flow, in `[0, ∞]`, before the cut at the cap. -/
noncomputable def hsRadius : ℝ≥0∞ :=
  F.toHasseSchmidtMap.radius (absVal.comap (algebraMap L (HahnSeries ℝ κ)))

/-- The cut radius `min(cap, r)` is finite. -/
theorem min_cap_hsRadius_ne_top : min (F.cap : ℝ≥0∞) F.hsRadius ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)

/-- The radius of a formal flow: the radius of Definition 18.3.2 cut off at the cap, `min(cap, r)`. -/
noncomputable def radius : ℝ≥0 :=
  (min (F.cap : ℝ≥0∞) F.hsRadius).toNNReal

/-- The radius, as an element of `[0, ∞]`, is `min(cap, r)`. -/
theorem coe_radius : (F.radius : ℝ≥0∞) = min (F.cap : ℝ≥0∞) F.hsRadius :=
  ENNReal.coe_toNNReal F.min_cap_hsRadius_ne_top

/-- The radius is at most the cap. -/
theorem radius_le_cap : F.radius ≤ F.cap := by
  rw [← ENNReal.coe_le_coe, coe_radius]
  exact min_le_left _ _

/-- The radius is less than `1`. -/
theorem radius_lt_one : F.radius < 1 :=
  F.radius_le_cap.trans_lt F.cap_lt_one

/-- The flow is norm-nonincreasing at `0`. -/
theorem isNormNonincreasingAt_zero : IsNormNonincreasingAt L F.toAlgHom 0 :=
  (F.isIsometricAt_iff 0).1 (HasseSchmidtMap.isIsometricAt_zero _ _)

/-- For `ρ ≤ cap`, the flow is norm-nonincreasing at `ρ` if and only if `ρ` is at most its radius. So the `ρ ≤ cap` at which the flow is norm-nonincreasing form the interval `[0, r]`. -/
theorem isNormNonincreasingAt_iff {ρ : ℝ≥0} (hρ : ρ ≤ F.cap) :
    IsNormNonincreasingAt L F.toAlgHom ρ ↔ ρ ≤ F.radius := by
  rw [← ENNReal.coe_le_coe, coe_radius, le_min_iff, ENNReal.coe_le_coe, ← F.isIsometricAt_iff]
  refine ⟨fun h => ⟨hρ, HasseSchmidtMap.le_radius h⟩, fun h => ?_⟩
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · exact HasseSchmidtMap.isIsometricAt_zero _ _
  · exact HasseSchmidtMap.isIsometricAt_of_le_radius (pos_iff_ne_zero.2 hρ0) h.2

/-- The flow is norm-nonincreasing at its radius. -/
theorem isNormNonincreasingAt_radius : IsNormNonincreasingAt L F.toAlgHom F.radius :=
  (F.isNormNonincreasingAt_iff F.radius_le_cap).2 le_rfl

/-- The flow is norm-nonincreasing at every `ρ ≤ r`. -/
theorem isNormNonincreasingAt_of_le_radius {ρ : ℝ≥0} (hρ : ρ ≤ F.radius) :
    IsNormNonincreasingAt L F.toAlgHom ρ :=
  F.isNormNonincreasingAt_radius.mono hρ

/-- If the flow is norm-nonincreasing at `ρ`, then `min(cap, ρ) ≤ r`. -/
theorem min_cap_le_radius {ρ : ℝ≥0} (hρ : IsNormNonincreasingAt L F.toAlgHom ρ) :
    min F.cap ρ ≤ F.radius :=
  (F.isNormNonincreasingAt_iff (min_le_left _ _)).1 (hρ.mono (min_le_right _ _))

/-- If the flow is not norm-nonincreasing at `s`, then its radius is less than `s`. This is the form in which conclusion (3)(a) of Statement C uses the radius. -/
theorem radius_lt_of_not_isNormNonincreasingAt {s : ℝ≥0}
    (hs : ¬ IsNormNonincreasingAt L F.toAlgHom s) : F.radius < s :=
  lt_of_not_ge fun h => hs (F.isNormNonincreasingAt_of_le_radius h)

/-- If the flow is tight at some `ρ ≤ cap` (Definition 20.1.7(d)), then `ρ` is its radius. -/
theorem radius_eq_of_isTightAt {ρ : ℝ≥0} (hρ : ρ ≤ F.cap) (ht : IsTightAt L F.toAlgHom ρ) :
    F.radius = ρ :=
  le_antisymm (ht.le_of_isNormNonincreasingAt F.isNormNonincreasingAt_radius)
    ((F.isNormNonincreasingAt_iff hρ).1 ht.1)

/-- A radius below the cap is the radius of Definition 18.3.2. -/
theorem coe_radius_eq_hsRadius (h : F.radius < F.cap) : (F.radius : ℝ≥0∞) = F.hsRadius := by
  have h' : (F.radius : ℝ≥0∞) < F.cap := ENNReal.coe_lt_coe.2 h
  rw [coe_radius] at h' ⊢
  exact min_eq_right ((min_lt_iff.1 h').resolve_left (lt_irrefl _)).le

section Extension

variable {L' : IntermediateField k (HahnSeries ℝ κ)}

/-- The formal flow `F'` of `L'` extends the formal flow `F` of `L`: `L ⊆ L'`, the caps agree, and the coefficients `coeff_e α'(f)` and `coeff_e α(f)` agree for `f ∈ L`. -/
structure ExtendsTo (F : FormalFlow L) (F' : FormalFlow L') : Prop where
  le : L ≤ L'
  cap_eq : F'.cap = F.cap
  seriesCoeff_eq : ∀ f ∈ L, ∀ e,
    seriesCoeff L' F'.toAlgHom e f = seriesCoeff L F.toAlgHom e f

variable {F} {F' : FormalFlow L'}

/-- If an extension of the flow is norm-nonincreasing at `ρ`, so is the flow. -/
theorem ExtendsTo.isNormNonincreasingAt (h : F.ExtendsTo F') {ρ : ℝ≥0}
    (hρ : IsNormNonincreasingAt L' F'.toAlgHom ρ) : IsNormNonincreasingAt L F.toAlgHom ρ :=
  fun f e => by
    have := hρ ⟨f, h.le f.2⟩ e
    change absVal (seriesCoeff L' F'.toAlgHom e (f : HahnSeries ℝ κ)) * ρ ^ e ≤
      absVal (f : HahnSeries ℝ κ) at this
    rwa [h.seriesCoeff_eq f f.2] at this

/-- An extension of a formal flow to a larger field has at most the same radius. -/
theorem ExtendsTo.radius_le (h : F.ExtendsTo F') : F'.radius ≤ F.radius :=
  (F.isNormNonincreasingAt_iff (F'.radius_le_cap.trans h.cap_eq.le)).1
    (h.isNormNonincreasingAt F'.isNormNonincreasingAt_radius)

/-- Every formal flow extends itself. -/
theorem extendsTo_refl : F.ExtendsTo F :=
  ⟨le_rfl, rfl, fun _ _ _ => rfl⟩

/-- Extensions compose. -/
theorem ExtendsTo.trans {L'' : IntermediateField k (HahnSeries ℝ κ)} {F'' : FormalFlow L''}
    (h : F.ExtendsTo F') (h' : F'.ExtendsTo F'') : F.ExtendsTo F'' :=
  ⟨h.le.trans h'.le, h'.cap_eq.trans h.cap_eq, fun f hf e =>
    (h'.seriesCoeff_eq f (h.le hf) e).trans (h.seriesCoeff_eq f hf e)⟩

end Extension

end FormalFlow

/-! ### Coordinate translations are formal flows -/

section Translation

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- The law constant of the translation along the coordinate `ξ_l`: `1` along a monomial coordinate, for the multiplicative law `s + t + st`, and `0` otherwise, for the additive law `s + t` (Lemma 20.1.8(c)). -/
noncomputable def Chart.lawConst (L : IntermediateField k (HahnSeries ℝ κ)) : C.Idx → L
  | Sum.inl _ => 1
  | Sum.inr _ => 0

/-- The law constant of a translation is fixed by every `k`-algebra map. -/
theorem Chart.map_lawConst {α : L →ₐ[k] PowerSeries L} (l : C.Idx) :
    α (Chart.lawConst L l) = PowerSeries.C (Chart.lawConst L l) := by
  rcases l with i | m
  · exact (map_one α).trans (map_one _).symm
  · exact (map_zero α).trans (map_zero _).symm

/-- The law constant of a translation has absolute value at most `1`. -/
theorem Chart.absVal_lawConst_le_one (l : C.Idx) :
    absVal ((Chart.lawConst L l : L) : HahnSeries ℝ κ) ≤ 1 := by
  rcases l with i | m <;> simp [Chart.lawConst]

/-- The law constant of a translation lies in `k`. -/
theorem Chart.exists_lawConst_eq_algebraMap (l : C.Idx) :
    ∃ x : k, Chart.lawConst L l = algebraMap k L x := by
  rcases l with i | m
  · exact ⟨1, (map_one (algebraMap k L)).symm⟩
  · exact ⟨0, (map_zero (algebraMap k L)).symm⟩

variable {l : C.Idx} {α : L →ₐ[k] PowerSeries L}

/-- Lemma 20.1.8(c) as a law with a constant: over an F-finite field `k`, the coordinate translation along `ξ_l` has the law `s + t + c s t` with `c` the law constant of `ξ_l`. -/
theorem IsCoordinateTranslation.hasLaw {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hC : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C l α) :
    h.toHasseSchmidtMap.HasLaw (Chart.lawConst L l) := by
  rcases l with i | m
  · intro g
    have := h.extendCoeffwise_eq_subst hk hC g
    simp only [Chart.lawConst, map_one, one_mul]
    exact this
  · exact (HasseSchmidtMap.hasLaw_zero_iff _).2 (h.isIterative hk hC)

/-- Over an F-finite field `k`, a coordinate translation `α` along a coordinate of a regular local chart, with a cap in `(0, 1)`, is a formal flow. -/
noncomputable def IsCoordinateTranslation.toFormalFlow {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hC : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C l α) (cap : ℝ≥0) (cap_pos : 0 < cap) (cap_lt_one : cap < 1) :
    FormalFlow L where
  toAlgHom := α
  constantCoeff_eq := h.constantCoeff_eq
  cap := cap
  cap_pos := cap_pos
  cap_lt_one := cap_lt_one
  lawConst := Chart.lawConst L l
  absVal_lawConst_le_one := Chart.absVal_lawConst_le_one l
  map_lawConst := Chart.map_lawConst l
  hasLaw := h.hasLaw hk hC

/-- The radius of a coordinate translation with a cap, as a formal flow, is `min(cap, r(α))`. -/
theorem IsCoordinateTranslation.coe_radius_toFormalFlow {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hC : IsRegularLocalChart L C)
    (h : IsCoordinateTranslation L C l α) (cap : ℝ≥0) (cap_pos : 0 < cap) (cap_lt_one : cap < 1) :
    ((h.toFormalFlow hk hC cap cap_pos cap_lt_one).radius : ℝ≥0∞) = min (cap : ℝ≥0∞) h.radius :=
  FormalFlow.coe_radius _

end Translation

end Charts

end Singularity
