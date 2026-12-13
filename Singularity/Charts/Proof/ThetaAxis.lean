/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaStart
import Singularity.Charts.Proof.FormalFlowExtension

/-!
# The start family on the new variables

The start family `φ` of a formal flow `F` of `L` realizes `F` on the ring of a chart `C` of `L`, and fixes the new variables `u`. When `u` is a Gauss tuple over `L` with positive radii, `F` extends to the formal flow `F' = F.extendTuple` of `L(u)` that fixes `u`, with the radius of `F`. This file shows that `φ s` is the realization of `F'` at `s` on all of `L(u)`, for `|s| < r(F)` (item A1 of the axis clause of Statement C). The chart tower of Θ3 compares its axis values with these realizations.

## Main statements

* `Charts.FormalFlow.ExtendsTo.realize_eq_realize`: an extension of a formal flow has the same realizations on the smaller field.
* `Charts.IsStartFamily.apply_eq_realize`: on `L`, `φ s` is the realization of `F` at `s`, for `|s| < r(F)`.
* `Charts.IsStartFamily.apply_eq_realize_extendTuple`: on `L(u)`, `φ s` is the realization of `F.extendTuple` at `s`, for `|s| < r(F)`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace FormalFlow

/-- An extension `F'` of a formal flow `F` has the realizations of `F` on the smaller field: `Q'_b(f) = Q_b(f)` for `f ∈ L`. -/
theorem ExtendsTo.realize_eq_realize {L L' : IntermediateField k Ω} {F : FormalFlow L}
    {F' : FormalFlow L'} (h : F.ExtendsTo F') (b : Ω) (f : L) :
    F'.realize b ⟨f, h.le f.2⟩ = F.realize b f := by
  have hterm : F'.realizeTerm b ⟨f, h.le f.2⟩ = F.realizeTerm b f := by
    funext e
    have he := h.seriesCoeff_eq f f.2 e
    rw [seriesCoeff, seriesCoeff, ofAmbient_of_mem (h.le f.2), ofAmbient_coe] at he
    rw [realizeTerm, realizeTerm, he]
  rw [realize, realize, hterm]

end FormalFlow

/-- On `L`, the start family is the realization of `F`: `φ s (f) = Q_s(f)` for `f ∈ L` and `|s| < r(F)`. Every `f ∈ L` is a quotient of two elements of the affine model of the chart, which lie in the ring of the chart, where `φ s` realizes `F`. -/
theorem IsStartFamily.apply_eq_realize
    {G : (Ω ≃+* Ω) → Prop} {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {d : ℕ}
    {u : Fin d → Ω} {j : ℕ} {T : Fin j → Ω} {C : Chart k κ} {F : FormalFlow L}
    {φ : Ω → (Ω ≃+* Ω)} {s₀ : Ω}
    (hφ : IsStartFamily G L a u T C F φ s₀)
    (hC : IsRegularLocalChart L C) {s : Ω} (hs : absVal s < F.radius) (f : L) :
    φ s f = F.realize s f := by
  obtain ⟨x, hx, y, hy, -, hxy⟩ := hC.model.2.2.1 f f.2
  have hxR : x ∈ C.ring := Monomialization.mem_localRing_of_mem hx
  have hyR : y ∈ C.ring := Monomialization.mem_localRing_of_mem hy
  set Q := F.realizeAlgHom le_rfl (FormalFlow.isBallRadius_of_lt_radius hs)
  have hfxy : f = ofAmbient L x / ofAmbient L y := by
    refine Subtype.ext ?_
    rw [IntermediateField.coe_div, ofAmbient_of_mem (hC.model.2.1 hx),
      ofAmbient_of_mem (hC.model.2.1 hy)]
    exact hxy
  have hQ : F.realize s f = Q (ofAmbient L x) / Q (ofAmbient L y) := by
    rw [← map_div₀, ← hfxy]
    rfl
  rw [hQ, hxy, map_div₀, hφ.act s hs.le x hxR, hφ.act s hs.le y hyR]
  rfl

/-- **The start family on the new variables** (item A1 of the axis clause of Statement C). Let `u` be a Gauss tuple over `L` (so algebraically independent when its radii are positive, `IsGaussTuple.algebraicIndependent`) and `F' = F.extendTuple` the extension of `F` to `L(u)` that fixes `u`. On `L(u)`, `φ s` is the realization of `F'` at `s`, for `|s| < r(F)`: both are ring maps of `L(u)`, they agree on `L` by `IsStartFamily.apply_eq_realize`, and both fix `u`. -/
theorem IsStartFamily.apply_eq_realize_extendTuple
    {G : (Ω ≃+* Ω) → Prop} {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {d : ℕ}
    {u : Fin d → Ω} {j : ℕ} {T : Fin j → Ω} {C : Chart k κ} {F : FormalFlow L}
    {φ : Ω → (Ω ≃+* Ω)} {s₀ : Ω}
    (hφ : IsStartFamily G L a u T C F φ s₀)
    (hC : IsRegularLocalChart L C) {c : Fin d → ℝ≥0} (hu : IsGaussTuple L u c)
    (hind : AlgebraicIndependent L u) {s : Ω} (hs : absVal s < F.radius) (f : adjoinTuple L u) :
    φ s f = (F.extendTuple hind).realize s f := by
  have hs' : absVal s < (F.extendTuple hind).radius := by
    rwa [FormalFlow.radius_eq_of_extendsTo_adjoinTuple hu (F.extendsTo_extendTuple hind)
      (F.extendTuple_fix hind)]
  have hγ : (φ s).toRingHom.comp (adjoinTuple L u).val.toRingHom =
      ((F.extendTuple hind).realizeAlgHom le_rfl
        (FormalFlow.isBallRadius_of_lt_radius hs')).toRingHom := by
    refine ringHom_ext_adjoinTuple hind (fun g => ?_) (fun i => ?_)
    · have hg : inclAdjoinTuple L u g = ⟨g, le_adjoinTuple L u g.2⟩ := Subtype.ext rfl
      have h' : (F.extendTuple hind).realize s (inclAdjoinTuple L u g) = F.realize s g := by
        rw [hg]
        exact (F.extendsTo_extendTuple _).realize_eq_realize s g
      exact (hφ.apply_eq_realize hC hs g).trans h'.symm
    · have h := F.extendTuple_fix hind i
      rw [ofAmbient_of_mem (mem_adjoinTuple L u i)] at h
      exact (hφ.fix_u s i).trans (FormalFlow.realize_of_map_eq_C _ s h).symm
  exact RingHom.congr_fun hγ f

end Singularity.Charts
