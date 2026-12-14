/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Algebra.Valued.NormedValued
import Singularity.Flows.Translation

/-!
# The translation on the closure of `C(y)`

This file proves Steps 1 and 2 of the proof of Theorem 19.2.6 of Volume 10, in the abstract form of `Singularity.Flows.Translation`. Let `L` be a complete nonarchimedean normed field that is algebraically closed, with `|·|` its norm, let `φ : F → L` be a ring map and `y ∈ L` transcendental over `F`, and let `ρ > 0` be such that every root `α` of every nonzero `P^φ` has `|y - α| > ρ`. In the book `L = Ω̂`, `F = C` is the closure of `M̄` and this is hypothesis (b).

The image of `F(Y)` in `L` is the field `F(y)`, and the translation `g(y) ↦ g(y + t)` of Example 18.3.9 satisfies `|θ_m g| ρ^m ≤ |g|`. So each `θ_m` is uniformly continuous, and the translation extends to a Hasse-Schmidt map `Θ` of the closure `E` of `F(y)` in `L`. Then `Θ` is iterative, and it satisfies (F1) and (F4) at `ρ`. Step 3, in `Known/TameRestrict.lean`, restricts `Θ` to a field `K ⊆ E` through a `p`-basis.

## Main definitions

* `Singularity.RatFuncTranslation.closureField`: the closure `E` of `F(y)` in `L`.
* `Singularity.RatFuncTranslation.closureTranslation`: the Hasse-Schmidt map `Θ` of `E`, the continuous extension of the translation.

## Main results

* `Singularity.RatFuncTranslation.closureTranslation_evClosure`: `Θ` extends the translation of `F(y)`.
* `Singularity.RatFuncTranslation.valuation_coeff_closureTranslation_le`: `|Θ_m g| ρ^m ≤ |g|` on `E`.
* `Singularity.RatFuncTranslation.valuation_coeff_closureTranslation_lt`: (F1), `|Θ_m g| ρ^m < |g|` for `g ≠ 0` and `m > 0`, which is (19.2.2) of the book.
* `Singularity.RatFuncTranslation.closureTranslation_tendsto`: (F4), `|Θ_m g| ρ^m → 0`.
* `Singularity.RatFuncTranslation.closureTranslation_isIterative`: `Θ` is iterative.
-/

open Polynomial Filter Topology NNReal
open scoped PowerSeries.WithPiTopology

noncomputable section

namespace Singularity

namespace RatFuncTranslation

variable {F : Type*} [Field F] {L : Type*} [NormedField L]
  {φ : F →+* L} {y : L} (hy : ∀ P : F[X], P ≠ 0 → eval₂ φ y P ≠ 0)

/-- The closure `E` of `F(y)` in `L`. -/
def closureField : Subfield L :=
  (ev φ y hy).fieldRange.topologicalClosure

theorem ev_mem_closureField (f : RatFunc F) : ev φ y hy f ∈ closureField hy :=
  Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.2 ⟨f, rfl⟩)

/-- The embedding `g ↦ g(y)` of `F(Y)` in `E`. -/
def evClosure : RatFunc F →+* closureField hy :=
  (ev φ y hy).codRestrict (closureField hy) (ev_mem_closureField hy)

@[simp]
theorem coe_evClosure (f : RatFunc F) : (evClosure hy f : L) = ev φ y hy f := rfl

instance [CompleteSpace L] : CompleteSpace (closureField hy) :=
  (Subfield.isClosed_topologicalClosure _).completeSpace_coe

theorem isUniformInducing_inclusion :
    IsUniformInducing (Subfield.inclusion (Subfield.le_topologicalClosure (ev φ y hy).fieldRange)) :=
  (isUniformInducing_val _).of_comp_iff.1 (isUniformInducing_val _)

theorem denseRange_inclusion :
    DenseRange (Subfield.inclusion (Subfield.le_topologicalClosure (ev φ y hy).fieldRange)) :=
  (denseRange_inclusion_iff (Subfield.le_topologicalClosure _)).2 subset_rfl

theorem denseRange_evClosure : DenseRange (evClosure hy) :=
  (denseRange_inclusion hy).comp (RingHom.rangeRestrictField_bijective _).2.denseRange
    (isUniformInducing_inclusion hy).uniformContinuous.continuous

/-- The translation of `F(y)`, with values in `E[[t]]`. -/
def translateRange : (ev φ y hy).fieldRange →+* PowerSeries (closureField hy) :=
  ((PowerSeries.map (evClosure hy)).comp translate).comp
    (ev φ y hy).rangeRestrictFieldEquiv.symm.toRingHom

theorem coeff_translateRange (s : (ev φ y hy).fieldRange) (m : ℕ) :
    PowerSeries.coeff m (translateRange hy s) =
      evClosure hy (translation.coeff m ((ev φ y hy).rangeRestrictFieldEquiv.symm s)) := by
  simp [translateRange, HasseSchmidtMap.coeff_apply, translation_toRingHom]

theorem ev_rangeRestrictFieldEquiv_symm (s : (ev φ y hy).fieldRange) :
    ev φ y hy ((ev φ y hy).rangeRestrictFieldEquiv.symm s) = s :=
  congrArg Subtype.val ((ev φ y hy).rangeRestrictFieldEquiv.apply_symm_apply s)

variable [IsUltrametricDist L]

theorem valuation_lt_iff (x : L) (ε : ℝ≥0) :
    NormedField.valuation x < ε ↔ ‖x‖ < ε := by
  rw [NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm]

variable [IsAlgClosed L] {ρ : ℝ≥0} (hρ : 0 < ρ)
  (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < NormedField.valuation (y - α))

include hdist in
/-- Step 1 of the proof of Theorem 19.2.6: `|θ_m g| ρ^m ≤ |g|` on `F(y)`. -/
theorem valuation_translation_le (f : RatFunc F) (m : ℕ) :
    NormedField.valuation (ev φ y hy (translation.coeff m f)) * ρ ^ m ≤
      NormedField.valuation (ev φ y hy f) := by
  obtain ⟨c, hc, h⟩ := exists_isDominated (v := NormedField.valuation) hy hdist f
  exact (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hc.le m)).trans (h m)

include hρ hdist in
theorem uniformContinuous_translateRange : UniformContinuous (translateRange hy) := by
  have h : ∀ m, UniformContinuous fun s => PowerSeries.coeff m (translateRange hy s) := by
    intro m
    refine AddMonoidHomClass.uniformContinuous_of_bound
      ((PowerSeries.coeff m).toAddMonoidHom.comp (translateRange hy).toAddMonoidHom)
      ((ρ ^ m)⁻¹ : ℝ≥0) fun s => ?_
    have hle := valuation_translation_le hy hdist ((ev φ y hy).rangeRestrictFieldEquiv.symm s) m
    rw [ev_rangeRestrictFieldEquiv_symm, NormedField.valuation_apply,
      NormedField.valuation_apply] at hle
    have hle' : ‖(ev φ y hy (translation.coeff m
        ((ev φ y hy).rangeRestrictFieldEquiv.symm s)))‖₊ ≤ (ρ ^ m)⁻¹ * ‖(s : L)‖₊ := by
      rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hρ m)]
      exact hle
    change ‖PowerSeries.coeff m (translateRange hy s)‖ ≤ _
    rw [coeff_translateRange]
    exact_mod_cast hle'
  refine uniformContinuous_pi.2 fun d => ?_
  rw [Finsupp.unique_single d]
  exact h (d default)

include hρ hdist in
/-- The translation `Θ` of the closure `E` of `F(y)`, the continuous extension of the translation of `F(y)`. The topological semiring structure of `E` is given by hand, since instance search does not see that the topology of the subspace uniformity is the topology of the norm. -/
def closureTranslate [CompleteSpace L] : closureField hy →+* PowerSeries (closureField hy) :=
  @IsDenseInducing.extendRingHom _ _ _ _ _ _
    (by exact inferInstanceAs (IsTopologicalSemiring (closureField hy))) _ _ _ _ _ _ _ _
    (isUniformInducing_inclusion hy) (denseRange_inclusion hy)
    (uniformContinuous_translateRange hy hρ hdist)

variable [CompleteSpace L]

theorem continuous_closureTranslate : Continuous (closureTranslate hy hρ hdist) :=
  (uniformContinuous_uniformly_extend (isUniformInducing_inclusion hy) (denseRange_inclusion hy)
    (uniformContinuous_translateRange hy hρ hdist)).continuous

/-- `Θ` extends the translation: `Θ(g(y)) = g(y + t)`. -/
theorem closureTranslate_evClosure (f : RatFunc F) :
    closureTranslate hy hρ hdist (evClosure hy f) = (translate f).map (evClosure hy) := by
  have h : evClosure hy f = Subfield.inclusion (Subfield.le_topologicalClosure _)
      ((ev φ y hy).rangeRestrictFieldEquiv f) := rfl
  rw [h]
  refine (((isUniformInducing_inclusion hy).isDenseInducing (denseRange_inclusion hy)).extend_eq
    (uniformContinuous_translateRange hy hρ hdist).continuous _).trans ?_
  simp [translateRange]

/-- **Theorem 19.2.6, Step 2.** The translation of the closure `E` of `F(y)` as a Hasse-Schmidt map. -/
def closureTranslation : HasseSchmidtMap (closureField hy) where
  toRingHom := closureTranslate hy hρ hdist
  constantCoeff_apply' g := by
    refine DenseRange.induction_on (denseRange_evClosure hy) g
      (isClosed_eq ((PowerSeries.WithPiTopology.continuous_constantCoeff _).comp
        (continuous_closureTranslate hy hρ hdist)) continuous_id) fun f => ?_
    rw [closureTranslate_evClosure, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_translate]

theorem closureTranslation_toRingHom :
    (closureTranslation hy hρ hdist).toRingHom = closureTranslate hy hρ hdist := rfl

/-- `Θ_m(g(y)) = (θ_m g)(y)`. -/
theorem closureTranslation_evClosure (m : ℕ) (f : RatFunc F) :
    (closureTranslation hy hρ hdist).coeff m (evClosure hy f) =
      evClosure hy (translation.coeff m f) := by
  rw [HasseSchmidtMap.coeff_apply, closureTranslation_toRingHom, closureTranslate_evClosure,
    PowerSeries.coeff_map, HasseSchmidtMap.coeff_apply, translation_toRingHom]

theorem continuous_coeff_closureTranslation (m : ℕ) :
    Continuous ((closureTranslation hy hρ hdist).coeff m) :=
  (PowerSeries.WithPiTopology.continuous_coeff _ m).comp (continuous_closureTranslate hy hρ hdist)

/-- An element `g` of `E` and its coefficient `Θ_m g` are approximated by `f(y)` and `(θ_m f)(y)` for one `f ∈ F(Y)`. -/
theorem exists_near (g : closureField hy) (m : ℕ) {ε₁ ε₂ : ℝ≥0} (h₁ : 0 < ε₁) (h₂ : 0 < ε₂) :
    ∃ f : RatFunc F, NormedField.valuation ((g : L) - ev φ y hy f) < ε₁ ∧
      NormedField.valuation (((closureTranslation hy hρ hdist).coeff m g : L) -
        ev φ y hy (translation.coeff m f)) < ε₂ := by
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.1
    (continuous_coeff_closureTranslation hy hρ hdist m) g ε₂ (by exact_mod_cast h₂)
  obtain ⟨b, hb, hgb⟩ := Metric.mem_closure_iff.1 g.2 (min δ ε₁)
    (lt_min hδ (by exact_mod_cast h₁))
  obtain ⟨f, rfl⟩ := RingHom.mem_fieldRange.1 hb
  refine ⟨f, (valuation_lt_iff _ _).2 ?_, (valuation_lt_iff _ _).2 ?_⟩
  · rw [← dist_eq_norm]
    exact hgb.trans_le (min_le_right _ _)
  · have h := hδc (evClosure hy f) (by
      rw [dist_comm, Subtype.dist_eq, coe_evClosure]
      exact hgb.trans_le (min_le_left _ _))
    rw [closureTranslation_evClosure, dist_comm, Subtype.dist_eq, coe_evClosure] at h
    rwa [← dist_eq_norm]

/-- **Theorem 19.2.6, Step 2.** `|Θ_m g| ρ^m ≤ |g|` on `E`. -/
theorem valuation_coeff_closureTranslation_le (g : closureField hy) (m : ℕ) :
    NormedField.valuation ((closureTranslation hy hρ hdist).coeff m g : L) * ρ ^ m ≤
      NormedField.valuation (g : L) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hg0 : 0 < NormedField.valuation (g : L) :=
    NormedField.valuation.pos_iff.2 fun h => hg (Subtype.ext h)
  have hρm := pow_pos hρ m
  obtain ⟨f, h₁, h₂⟩ := exists_near hy hρ hdist g m hg0 (div_pos hg0 hρm)
  have hfg : NormedField.valuation (ev φ y hy f) = NormedField.valuation (g : L) :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hsplit : ((closureTranslation hy hρ hdist).coeff m g : L) =
      (((closureTranslation hy hρ hdist).coeff m g : L) - ev φ y hy (translation.coeff m f)) +
        ev φ y hy (translation.coeff m f) := by ring
  rw [hsplit]
  rcases le_max_iff.1 ((NormedField.valuation : Valuation L ℝ≥0).map_add _ _) with h | h
  · exact (mul_le_mul' h le_rfl).trans ((lt_div_iff₀ hρm).1 h₂).le
  · exact (mul_le_mul' h le_rfl).trans ((valuation_translation_le hy hdist f m).trans hfg.le)

/-- **Theorem 19.2.6, Step 2**, (F1) on `E`: `|Θ_m g| ρ^m < |g|` for `g ≠ 0` and `m > 0`. -/
theorem valuation_coeff_closureTranslation_lt {g : closureField hy} (hg : g ≠ 0) {m : ℕ}
    (hm : 0 < m) :
    NormedField.valuation ((closureTranslation hy hρ hdist).coeff m g : L) * ρ ^ m <
      NormedField.valuation (g : L) := by
  have hg0 : 0 < NormedField.valuation (g : L) :=
    NormedField.valuation.pos_iff.2 fun h => hg (Subtype.ext h)
  have hρm := pow_pos hρ m
  obtain ⟨f, h₁, h₂⟩ := exists_near hy hρ hdist g m hg0 (div_pos hg0 hρm)
  have hfg : NormedField.valuation (ev φ y hy f) = NormedField.valuation (g : L) :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hf : f ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hfg
    exact hg0.ne hfg
  have hsplit : ((closureTranslation hy hρ hdist).coeff m g : L) =
      (((closureTranslation hy hρ hdist).coeff m g : L) - ev φ y hy (translation.coeff m f)) +
        ev φ y hy (translation.coeff m f) := by ring
  rw [hsplit]
  rcases le_max_iff.1 ((NormedField.valuation : Valuation L ℝ≥0).map_add _ _) with h | h
  · exact (mul_le_mul' h le_rfl).trans_lt ((lt_div_iff₀ hρm).1 h₂)
  · exact (mul_le_mul' h le_rfl).trans_lt
      ((translation_lt (v := NormedField.valuation) hy hdist hf hm).trans_le hfg.le)

/-- **Theorem 19.2.6, Step 2**, (F4) on `E`: `|Θ_m g| ρ^m → 0`. -/
theorem closureTranslation_tendsto (g : closureField hy) :
    Tendsto (fun m => NormedField.valuation ((closureTranslation hy hρ hdist).coeff m g : L) *
      ρ ^ m) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => absurd ha (not_lt.2 zero_le), fun a ha => ?_⟩
  obtain ⟨f, h₁, -⟩ := exists_near hy hρ hdist g 0 ha one_pos
  filter_upwards [(tendsto_order.1
    (translation_tendsto (v := NormedField.valuation) hy hdist f)).2 a ha] with m hm
  have hsplit : ((closureTranslation hy hρ hdist).coeff m g : L) =
      ((closureTranslation hy hρ hdist).coeff m (g - evClosure hy f) : L) +
        ev φ y hy (translation.coeff m f) := by
    rw [map_sub, closureTranslation_evClosure, Subfield.coe_sub, coe_evClosure, sub_add_cancel]
  rw [hsplit]
  rcases le_max_iff.1 ((NormedField.valuation : Valuation L ℝ≥0).map_add _ _) with h | h
  · refine (mul_le_mul' h le_rfl).trans_lt
      ((valuation_coeff_closureTranslation_le hy hρ hdist _ m).trans_lt ?_)
    rwa [Subfield.coe_sub, coe_evClosure]
  · exact (mul_le_mul' h le_rfl).trans_lt hm

/-- **Theorem 19.2.6, Step 2.** `Θ` is iterative, since it is continuous and the translation of `F(y)` is iterative. -/
theorem closureTranslation_isIterative : (closureTranslation hy hρ hdist).IsIterative := by
  intro m l g
  refine DenseRange.induction_on (denseRange_evClosure hy) g (isClosed_eq
    ((continuous_coeff_closureTranslation hy hρ hdist m).comp
      (continuous_coeff_closureTranslation hy hρ hdist l))
    (continuous_const.mul (continuous_coeff_closureTranslation hy hρ hdist (m + l))))
    fun f => ?_
  simp only [closureTranslation_evClosure]
  rw [translation_isIterative, map_mul, map_natCast]

end RatFuncTranslation

end Singularity
