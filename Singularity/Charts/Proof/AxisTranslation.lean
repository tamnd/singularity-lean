/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisTransport

/-!
# Transport of a translation axis along an isomorphism of subfields

Let `Q : L → L'` be an isomorphism of subfields of `Ω` over `k`, let `C` be a regular local chart of `L`, and let `α` be a coordinate translation of `L` along a coordinate of `C`. This file shows that the transported chart `Q(C)` of `Singularity.Charts.Proof.AxisTransport` is a regular local chart of `L'` when `Q` moves each element of the affine model of `C` by less than `1`, and that `Q α Q⁻¹`, with `Q` applied to the coefficients, is a coordinate translation of `L'` along the same coordinate of `Q(C)`. This is the second half of item E1-A1 of Statement C. `Q` need not be isometric.

## Main results

* `Charts.IsRegularLocalChart.mapEquiv`: `Q(C)` is a regular local chart of `L'`.
* `Charts.seriesTransport`: the map `Q α Q⁻¹ : L' → L'⟦X⟧`.
* `Charts.IsCoordinateTranslation.transport`: `Q α Q⁻¹` is a coordinate translation of `L'` along the same coordinate of `Q(C)`.
* `Charts.FormalFlow.transportOf`: the flow `Q α Q⁻¹` with the cap of `α`, when `|Q(c)| ≤ 1` for the law constant `c`. It is a pushforward of the flow along `Q` (`Charts.FormalFlow.isPushforward_transportOf`), so `Charts.FormalFlow.exists_finset_radius_lt_mul` bounds its radius once `Q` keeps the absolute values on a finite set.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {L L' : IntermediateField k (HahnSeries ℝ κ)}

/-- **Transport of a regular local chart.** If `C` is a regular local chart of `L` and `Q : L → L'` moves each element of the model of `C` by less than `1`, then `Q(C)` is a regular local chart of `L'`. -/
theorem IsRegularLocalChart.mapEquiv {C : Chart k κ} (hC : IsRegularLocalChart L C)
    (Q : L ≃ₐ[k] L') (hQ : ∀ f ∈ C.model, absVal (ambientMap Q f - f) < 1) :
    IsRegularLocalChart L' (C.mapEquiv Q) := by
  obtain ⟨hfg, hL, hfrac, hA⟩ := hC.model
  have hring := fun x => Chart.mem_ring_mapEquiv (x := x) hL hA hQ
  have hmem : ∀ {f : Ω}, f ∈ C.ring → ambientMap Q f ∈ (C.mapEquiv Q).ring := fun hf =>
    Chart.ambientMap_mem_ring_mapEquiv hL hA hQ hf
  have hsub : ∀ {f : Ω}, f ∈ C.ring → f ∈ L := fun hf => Chart.ring_subset_of_model_subset hL hf
  have hw : (fun l => residue ((C.mapEquiv Q).w l)) = fun l => residue (C.w l) :=
    funext fun l => residue_ambientMap hL hA hQ (hC.w_mem l)
  refine
    { model := ⟨?_, ?_, ?_, ?_⟩
      z_mem := fun i => hmem (hC.z_mem i)
      y_mem := fun j => hmem (hC.y_mem j)
      w_mem := fun l => hmem (hC.w_mem l)
      z_ne_zero := fun i h => hC.z_ne_zero i
        ((ambientMap_eq_zero_iff Q (hsub (hC.z_mem i))).1 h)
      absVal_z_lt_one := fun i =>
        (absVal_ambientMap_lt_one_iff hL hA hQ (hC.z_mem i)).2 (hC.absVal_z_lt_one i)
      absVal_y_lt_one := fun j =>
        (absVal_ambientMap_lt_one_iff hL hA hQ (hC.y_mem j)).2 (hC.absVal_y_lt_one j)
      maximalIdeal := ?_
      residue_algebraicIndependent := by rw [hw]; exact hC.residue_algebraicIndependent
      residue_isSeparable := ?_
      card_eq_trdeg := hC.card_eq_trdeg.trans Q.trdeg_eq }
  · refine Subalgebra.FG.map _ (Subalgebra.fg_of_fg_map _ L.val (fun _ _ h => Subtype.ext h) ?_)
    rwa [Subalgebra.map_comap_eq_self fun x hx => (AlgHom.mem_range L.val).2 ⟨⟨x, hL hx⟩, rfl⟩]
  · rintro _ ⟨f, -, rfl⟩
    exact (Q f).2
  · intro f hf
    obtain ⟨g, hg⟩ := Q.surjective ⟨f, hf⟩
    obtain ⟨a, ha, b, hb, hb0, hgab⟩ := hfrac g g.2
    refine ⟨ambientMap Q a, (Chart.mem_model_mapEquiv Q hL).2 ⟨a, ha, rfl⟩, ambientMap Q b,
      (Chart.mem_model_mapEquiv Q hL).2 ⟨b, hb, rfl⟩,
      fun h => hb0 ((ambientMap_eq_zero_iff Q (hL hb)).1 h), ?_⟩
    rw [← ambientMap_div Q (hL ha) (hL hb), ← hgab, ambientMap_coe, hg]
  · intro a ha
    obtain ⟨f, hf, rfl⟩ := (Chart.mem_model_mapEquiv Q hL).1 ha
    exact absVal_ambientMap_le_one hL hA hQ
      (mem_localRing.2 ⟨f, hf, 1, C.model.one_mem, map_one _, (div_one f).symm⟩)
  · intro f hf
    obtain ⟨f, hf', rfl⟩ := (hring _).1 hf
    rw [absVal_ambientMap_lt_one_iff hL hA hQ hf']
    constructor
    · intro h1
      obtain ⟨g, h, hg, hh, rfl⟩ := (hC.maximalIdeal _ hf').1 h1
      refine ⟨ambientMap Q ∘ g, ambientMap Q ∘ h, fun i => hmem (hg i), fun j => hmem (hh j),
        ?_⟩
      have hlift : (∑ i, g i * C.z i + ∑ j, h j * C.y j : Ω) =
          L.val (∑ i, (⟨g i, hsub (hg i)⟩ : L) * ⟨C.z i, hsub (hC.z_mem i)⟩ +
            ∑ j, (⟨h j, hsub (hh j)⟩ : L) * ⟨C.y j, hsub (hC.y_mem j)⟩) := by
        simp only [map_add, map_sum, map_mul] <;> rfl
      rw [hlift, ambientMap_val_eq, map_add, map_sum, map_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
        rw [map_mul, ← ambientMap_val_eq, ← ambientMap_val_eq] <;> rfl
    · rintro ⟨g, h, hg, hh, he⟩
      have hle : ∀ x ∈ (C.mapEquiv Q).ring, absVal x ≤ 1 := fun x hx => by
        obtain ⟨x, hx', rfl⟩ := (hring _).1 hx
        exact absVal_ambientMap_le_one hL hA hQ hx'
      have hz := fun i => (absVal_ambientMap_lt_one_iff hL hA hQ (hC.z_mem i)).2
        (hC.absVal_z_lt_one i)
      have hy := fun j => (absVal_ambientMap_lt_one_iff hL hA hQ (hC.y_mem j)).2
        (hC.absVal_y_lt_one j)
      rw [← absVal_ambientMap_lt_one_iff hL hA hQ hf', he]
      refine Valuation.map_add_lt _ (Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_)
        (Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (hle _ (hg i))).trans_lt (hz i)
      · rw [map_mul]
        exact (mul_le_of_le_one_left zero_le (hle _ (hh j))).trans_lt (hy j)
  · intro f hf
    obtain ⟨f, hf', rfl⟩ := (hring _).1 hf
    rw [hw, residue_ambientMap hL hA hQ hf']
    exact hC.residue_isSeparable f hf'

section Translation

variable (α : L →ₐ[k] PowerSeries L) (Q : L ≃ₐ[k] L')

/-- The map `Q α Q⁻¹ : L' → L'⟦X⟧`, with `Q` applied to the coefficients. -/
noncomputable def seriesTransport (α : L →ₐ[k] PowerSeries L) (Q : L ≃ₐ[k] L') :
    L' →ₐ[k] PowerSeries L' :=
  (PowerSeries.mapAlgHom (Q : L →ₐ[k] L')).comp (α.comp (Q.symm : L' →ₐ[k] L))

theorem seriesTransport_apply (f : L) :
    seriesTransport α Q (Q f) = PowerSeries.map (Q : L →+* L') (α f) := by
  show PowerSeries.mapAlgHom (Q : L →ₐ[k] L') (α (Q.symm (Q f))) = _
  rw [Q.symm_apply_apply, PowerSeries.mapAlgHom_apply]
  rfl

theorem FormalFlow.transportAlgHom_eq_seriesTransport (F : FormalFlow L) :
    F.transportAlgHom Q = seriesTransport F.toAlgHom Q :=
  AlgHom.ext fun f => by
    obtain ⟨f, rfl⟩ := Q.surjective f
    rw [FormalFlow.transportAlgHom_apply, seriesTransport_apply]

/-- **Transport of a coordinate translation.** If `α` is a coordinate translation of `L` along `ξ_l` of `C`, then `Q α Q⁻¹` is a coordinate translation of `L'` along `ξ_l` of `Q(C)`. No hypothesis on `Q` is needed. -/
theorem IsCoordinateTranslation.transport {C : Chart k κ} {l : C.Idx}
    (h : IsCoordinateTranslation L C l α) :
    IsCoordinateTranslation L' (C.mapEquiv Q) l (seriesTransport α Q) where
  constantCoeff_eq f := by
    obtain ⟨f, rfl⟩ := Q.surjective f
    rw [seriesTransport_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, h.constantCoeff_eq]
    rfl
  map_self := by
    rw [Chart.coord_mapEquiv, Chart.normalizer_mapEquiv, ofAmbient_ambientMap,
      ofAmbient_ambientMap, seriesTransport_apply, h.map_self]
    simp
  map_other m hm := by
    rw [show (C.mapEquiv Q).coord m = ambientMap Q (C.coord m) from C.coord_mapEquiv Q m,
      ofAmbient_ambientMap, seriesTransport_apply, h.map_other m hm]
    simp

/-- **Transport of a formal flow** along an isomorphism `Q : L → L'` over `k` that need not be isometric: the flow `Q α Q⁻¹` of `L'` with the cap of `F` and law constant `Q(c)`, given `|Q(c)| ≤ 1`. -/
noncomputable def FormalFlow.transportOf (F : FormalFlow L)
    (hc : absVal ((Q F.lawConst : L') : Ω) ≤ 1) : FormalFlow L' where
  toAlgHom := F.transportAlgHom Q
  constantCoeff_eq := F.constantCoeff_transportAlgHom Q
  cap := F.cap
  cap_pos := F.cap_pos
  cap_lt_one := F.cap_lt_one
  lawConst := Q F.lawConst
  absVal_lawConst_le_one := hc
  map_lawConst := by
    rw [FormalFlow.transportAlgHom_apply, F.map_lawConst, PowerSeries.map_C]
    rfl
  hasLaw g := by
    obtain ⟨f, rfl⟩ := Q.surjective g
    exact F.hasLaw.map_apply (θ' := ⟨(F.transportAlgHom Q).toRingHom,
      F.constantCoeff_transportAlgHom Q⟩) (φ := (Q : L →+* L'))
      (fun r => F.transportAlgHom_apply Q r) f

theorem FormalFlow.toAlgHom_transportOf (F : FormalFlow L)
    (hc : absVal ((Q F.lawConst : L') : Ω) ≤ 1) :
    (F.transportOf Q hc).toAlgHom = seriesTransport F.toAlgHom Q :=
  F.transportAlgHom_eq_seriesTransport Q

/-- The transported flow is a pushforward of `F` along `Q`. With `FormalFlow.exists_finset_radius_lt_mul`, its radius is below `r(F) g` once `Q` keeps the absolute values on a finite set that depends only on `F` and `g > 1`. -/
theorem FormalFlow.isPushforward_transportOf (F : FormalFlow L)
    (hc : absVal ((Q F.lawConst : L') : Ω) ≤ 1) :
    F.IsPushforward (Q : L →ₐ[k] L') (F.transportOf Q hc) where
  cap_eq := rfl
  coeff_map f e := by
    change PowerSeries.coeff e (F.transportAlgHom Q (Q f)) = _
    rw [FormalFlow.transportAlgHom_apply, PowerSeries.coeff_map]
    rfl

end Translation

end Charts

end Singularity
