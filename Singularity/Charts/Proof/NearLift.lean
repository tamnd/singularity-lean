/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.CorankZeroJacobian
import Singularity.Charts.Proof.LogJacBound
import Singularity.Charts.Proof.NearLiftNewton

/-!
# Lifting a near point through a full chart

This file is part (c) of plan item SC-lift of Statement C. Let `σ` be a regular local chart of
`L` with ring `R`, and let `Q : R →ₐ[k] Ω` be a point near the inclusion: `|Q f - f| < 1` on `R`
and `|Q ξ_l - ξ_l| ≤ δ |n_l|` on the coordinates. Let `ε` bound from below the log Jacobians of
`σ` over enough monomial charts that dominate `σ`. If `δ < ε^2`, then `Q` extends to `L` with
`|Q' f - f| ε ≤ δ |f|` for every `f ∈ L`.

* `Charts.IsMonomialChart.exists_dominates_of_hasLM`: if `L` has LM, a monomial chart `C` of `L`
  is dominated by a monomial chart of `L` in which given elements are adapted monomials.
* `Charts.IsRegularLocalChart.absVal_map_sub_mul_le`: the bound `|Q g - g| ε ≤ δ |g|` on `R`.
* `Charts.exists_lift_of_near`: **SC-lift**, the extension of `Q` to `L` with the bound on `L`.
* `Charts.exists_lift_of_near_of_c_eq_zero`: the case of a monomial chart with `c = 0` of a
  field with LM, where `ε = 1`.

## The proofs

The proof follows Section 21.3, Part 2 of Volume 10. For `g ∈ R` nonzero, choose a monomial
chart `C'` that dominates `σ` with `g` a monomial of `C'`, and with log Jacobian `J` of `σ` with
respect to `C'` satisfying `ε ≤ |J|`. Such a matrix exists, as the matrix of the log-dual
derivations of `C'` (Lemma 13.3.6), once the coordinates of `σ` and `C'` are matched; both
charts have `trdeg_k L` coordinates
(`Charts.IsRegularLocalChart.nonempty_idx_equiv`). Then `δ < |J|^2`, and part (b)
(`Charts.IsRegularLocalChart.exists_lift_of_dominates`) gives `Q'` on the ring of `C'` that
extends `Q`, with `η |J| ≤ δ`, `η < 1` and `|Q' ξ'_m - ξ'_m| ≤ η |n'_m|`. Part (a2)
(`Charts.IsRegularLocalChart.absVal_map_sub_le_mul_of_isMonomial`) on `C'` gives
`|Q g - g| ≤ η |g|`, hence `|Q g - g| ε ≤ η |J| |g| ≤ δ |g|`.

Since `δ < ε^2 ≤ ε`, this bound makes `Q` injective, and `L` is the fraction field of `R` by
Definition 20.1.1, so `Q` extends to `Q' : L →ₐ[k] Ω`. For `f = a / b` with `a, b ∈ R`,
`Q' f - f = (b (Q a - a) - a (Q b - b)) / (b Q b)` and `|Q b| = |b|`, which gives
`|Q' f - f| ε ≤ δ |f|`.

At corank `0`, a monomial chart `C` of a field with LM is dominated by monomial charts adapted to
any finite set: apply LM to the model of `C`, adding the `z_i` to the set. Its log Jacobians with
respect to them have absolute value `1` by Step 2 of the proof of Proposition 20.4.7(b)
(`Charts.Chart.Dominates.absVal_det_eq_one`), so `ε = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- **Dominating adapted charts from LM.** If `L` has LM (Definition 20.1.5), a monomial chart
`C` of `L` is dominated by a monomial chart of `L` in which every element of a given finite set of
nonzero elements of `L` is an adapted monomial. Apply LM to the model of `C` with the `z_i` added
to the set: the ring of `C` is then contained in the ring of the new chart, because elements of
absolute value `1` of a local ring are units. -/
theorem IsMonomialChart.exists_dominates_of_hasLM {C : Chart k κ} (hLM : HasLM L)
    (hC : IsMonomialChart L C) (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, φ ∈ L ∧ φ ≠ 0) :
    ∃ C' : Chart k κ, IsMonomialChart L C' ∧ C'.Dominates C ∧ ∀ φ ∈ Φ, IsAdapted C' φ := by
  classical
  obtain ⟨C', hC', ⟨hAR, hden⟩, had⟩ := hLM C.model hC.model (Φ ∪ Finset.univ.image C.z) (by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hΦ ψ h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hC.model.localRing_subset (hC.z_mem i), hC.z_ne_zero i⟩)
  have hRR : C.ring ≤ C'.ring := localRing_le_localRing fun x hx => hAR hx
  refine ⟨C', hC', ⟨⟨fun x hx => hRR hx, fun f hf => ?_⟩, fun i => (had _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).1⟩, fun φ hφ => had φ (Finset.mem_union_left _ hφ)⟩
  obtain ⟨b, hb, hbm, hfb⟩ := hden f hf
  exact ⟨b, mem_localRing_of_mem hb, hbm, mem_localRing_of_mem hfb⟩

namespace IsRegularLocalChart

variable {σ : Chart k κ}

/-- **SC-lift (c), the bound on the ring.** Let `σ` be a regular local chart of `L` with ring
`R`, and `ε` a lower bound for the log Jacobians of `σ` over monomial charts that dominate `σ` and
are adapted to any given finite set. If `Q : R →ₐ[k] Ω` is near the inclusion, with
`|Q ξ_l - ξ_l| ≤ δ |n_l|` and `δ < ε^2`, then `|Q g - g| ε ≤ δ |g|` for every `g ∈ R`. -/
theorem absVal_map_sub_mul_le (hσ : IsRegularLocalChart L σ) {ε δ : ℝ≥0}
    (hε : ∀ Φ : Finset (HahnSeries ℝ κ), (∀ φ ∈ Φ, φ ∈ L ∧ φ ≠ 0) → ∃ C' : Chart k κ,
      IsMonomialChart L C' ∧ C'.Dominates σ ∧ (∀ φ ∈ Φ, IsAdapted C' φ) ∧
      ∀ (e : σ.Idx ≃ C'.Idx) (M : Matrix σ.Idx σ.Idx L),
        IsLogJacobianMatrix L σ C' e M → ε ≤ absVal ((M.det : L) : HahnSeries ℝ κ))
    (hδ : δ < ε ^ 2) (Q : σ.ring →ₐ[k] HahnSeries ℝ κ)
    (hQ : ∀ f : σ.ring, absVal (Q f - (f : HahnSeries ℝ κ)) < 1)
    (hQξ : ∀ l (h : σ.coord l ∈ σ.ring),
      absVal (Q ⟨σ.coord l, h⟩ - σ.coord l) ≤ δ * absVal (σ.normalizer l))
    (g : σ.ring) : absVal (Q g - (g : HahnSeries ℝ κ)) * ε ≤ δ * absVal (g : HahnSeries ℝ κ) := by
  by_cases hg0 : (g : HahnSeries ℝ κ) = 0
  · have : g = 0 := Subtype.ext hg0
    rw [this, map_zero, ZeroMemClass.coe_zero, sub_zero, map_zero, zero_mul, mul_zero]
  obtain ⟨C', hC', hd, had, hJ⟩ := hε {(g : HahnSeries ℝ κ)} (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨hσ.model.localRing_subset g.2, hg0⟩)
  obtain ⟨e⟩ := hσ.nonempty_idx_equiv hC'.toIsRegularLocalChart
  obtain ⟨M, hM⟩ : ∃ M : Matrix σ.Idx σ.Idx L, IsLogJacobianMatrix L σ C' e M :=
    ⟨_, isLogJacobianMatrix_logDual hC'.toIsRegularLocalChart e⟩
  have hJε := hJ e M hM
  obtain ⟨Q', hQ'Q, η, hηJ, hη1, hQ'b, hQ'ξ⟩ := exists_lift_of_dominates hσ
    hC'.toIsRegularLocalChart hd hM (hδ.trans_le (pow_le_pow_left₀ zero_le hJε 2)) Q hQ hQξ
  have hgm : IsMonomial C' g := (had _ (Finset.mem_singleton_self _)).1
  have h := absVal_map_sub_le_mul_of_isMonomial hC'.toIsRegularLocalChart Q'
    (fun f => (hQ'b f).trans_lt hη1) hη1 hQ'ξ (hd.1.1 g.2) hgm
  have hQg : Q g = Q' ⟨g, hd.1.1 g.2⟩ := (hQ'Q g g.2).symm
  rw [← hQg] at h
  calc absVal (Q g - (g : HahnSeries ℝ κ)) * ε ≤
        absVal (Q g - (g : HahnSeries ℝ κ)) * absVal ((M.det : L) : HahnSeries ℝ κ) :=
        mul_le_mul_right hJε _
    _ ≤ η * absVal (g : HahnSeries ℝ κ) * absVal ((M.det : L) : HahnSeries ℝ κ) :=
        mul_le_mul_left h _
    _ = η * absVal ((M.det : L) : HahnSeries ℝ κ) * absVal (g : HahnSeries ℝ κ) := by ring
    _ ≤ δ * absVal (g : HahnSeries ℝ κ) := mul_le_mul_left hηJ _

end IsRegularLocalChart

/-- **SC-lift** (Section 21.3, Part 2 of Volume 10). Let `σ` be a regular local chart of `L` with
ring `R`, and `0 < ε ≤ 1` a lower bound for the log Jacobians of `σ` over monomial charts of `L`
that dominate `σ` and are adapted to any given finite set. Let `Q : R →ₐ[k] Ω` be near the
inclusion: `|Q f - f| < 1` on `R` and `|Q ξ_l - ξ_l| ≤ δ |n_l|` on the coordinates. If
`δ < ε^2`, then `Q` extends to `Q' : L →ₐ[k] Ω` with `|Q' f - f| ε ≤ δ |f|` for every `f ∈ L`. -/
theorem exists_lift_of_near {σ : Chart k κ} (hσ : IsRegularLocalChart L σ) {ε δ : ℝ≥0}
    (_hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hε : ∀ Φ : Finset (HahnSeries ℝ κ), (∀ φ ∈ Φ, φ ∈ L ∧ φ ≠ 0) → ∃ C' : Chart k κ,
      IsMonomialChart L C' ∧ C'.Dominates σ ∧ (∀ φ ∈ Φ, IsAdapted C' φ) ∧
      ∀ (e : σ.Idx ≃ C'.Idx) (M : Matrix σ.Idx σ.Idx L),
        IsLogJacobianMatrix L σ C' e M → ε ≤ absVal ((M.det : L) : HahnSeries ℝ κ))
    (hδ : δ < ε ^ 2) (Q : σ.ring →ₐ[k] HahnSeries ℝ κ)
    (hQ : ∀ f : σ.ring, absVal (Q f - (f : HahnSeries ℝ κ)) < 1)
    (hQξ : ∀ l (h : σ.coord l ∈ σ.ring),
      absVal (Q ⟨σ.coord l, h⟩ - σ.coord l) ≤ δ * absVal (σ.normalizer l)) :
    ∃ Q' : L →ₐ[k] HahnSeries ℝ κ, (∀ f (hR : f ∈ σ.ring) (hL : f ∈ L), Q' ⟨f, hL⟩ = Q ⟨f, hR⟩) ∧
      ∀ f : L, absVal (Q' f - (f : HahnSeries ℝ κ)) * ε ≤ δ * absVal (f : HahnSeries ℝ κ) := by
  have hring := hσ.absVal_map_sub_mul_le hε hδ Q hQ hQξ
  have hδε : δ < ε := hδ.trans_le (by rw [sq]; exact mul_le_of_le_one_right' hε1)
  -- `|Q g| = |g|` on `R`
  have habs : ∀ g : σ.ring, (g : HahnSeries ℝ κ) ≠ 0 → absVal (Q g) = absVal (g : HahnSeries ℝ κ) := by
    intro g hg
    refine Valuation.map_eq_of_sub_lt _ ?_
    have hg' : 0 < absVal (g : HahnSeries ℝ κ) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hg)
    by_contra hlt
    have := (mul_le_mul_left (not_lt.1 hlt) ε).trans (hring g)
    rw [mul_comm] at this
    exact absurd (le_of_mul_le_mul_right this hg') (not_le.2 hδε)
  have hinj : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra h
    have h' : (g : HahnSeries ℝ κ) ≠ 0 := fun h0 => h (Subtype.ext h0)
    have := habs g h'
    rw [hg, map_zero] at this
    exact h' ((Valuation.zero_iff _).1 this.symm)
  -- `L` is the fraction field of `R`
  have hRL : ∀ f ∈ σ.ring, f ∈ L := fun f hf => hσ.model.localRing_subset hf
  let ι : σ.ring →ₐ[k] L :=
    { toFun := fun f => ⟨f, hRL f f.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let _ : Algebra σ.ring L := ι.toRingHom.toAlgebra
  have : IsScalarTower k σ.ring L := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have : FaithfulSMul σ.ring L := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
    Subtype.ext (congrArg (fun x : L => (x : HahnSeries ℝ κ)) h)
  have hfrac : ∀ z : L, ∃ a b : σ.ring, (b : HahnSeries ℝ κ) ≠ 0 ∧
      z = algebraMap σ.ring L a / algebraMap σ.ring L b := by
    intro z
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := hσ.model.2.2.1 z z.2
    refine ⟨⟨a, mem_localRing_of_mem ha⟩, ⟨b, mem_localRing_of_mem hb⟩, hb0, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    exact hz
  have : IsFractionRing σ.ring L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, b, -, h⟩ := hfrac z
    exact ⟨a, b, h⟩
  let Q' : L →ₐ[k] HahnSeries ℝ κ := IsFractionRing.liftAlgHom (K := L) hinj
  have hQ' : ∀ g : σ.ring, Q' (algebraMap σ.ring L g) = Q g := fun g => by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  refine ⟨Q', fun f hR hL => hQ' ⟨f, hR⟩, fun f => ?_⟩
  obtain ⟨a, b, hb0, rfl⟩ := hfrac f
  have hQb0 : Q b ≠ 0 := fun h => by
    have h' := habs b hb0
    rw [h, map_zero] at h'
    exact hb0 ((Valuation.zero_iff _).1 h'.symm)
  rw [map_div₀, hQ', hQ', IntermediateField.coe_div]
  change absVal (Q a / Q b - (a : HahnSeries ℝ κ) / (b : HahnSeries ℝ κ)) * ε ≤
    δ * absVal ((a : HahnSeries ℝ κ) / (b : HahnSeries ℝ κ))
  have hnum : absVal (Q a * (b : HahnSeries ℝ κ) - Q b * (a : HahnSeries ℝ κ)) * ε ≤
      δ * absVal (a : HahnSeries ℝ κ) * absVal (b : HahnSeries ℝ κ) := by
    rw [show Q a * (b : HahnSeries ℝ κ) - Q b * (a : HahnSeries ℝ κ) =
      (b : HahnSeries ℝ κ) * (Q a - (a : HahnSeries ℝ κ)) -
        (a : HahnSeries ℝ κ) * (Q b - (b : HahnSeries ℝ κ)) by ring]
    refine (mul_le_mul_left (Valuation.map_sub _ _ _) ε).trans ?_
    rw [max_mul_of_nonneg _ _ (show (0 : ℝ≥0) ≤ ε from zero_le)]
    refine max_le ?_ ?_
    · calc absVal ((b : HahnSeries ℝ κ) * (Q a - (a : HahnSeries ℝ κ))) * ε =
            absVal (b : HahnSeries ℝ κ) * (absVal (Q a - (a : HahnSeries ℝ κ)) * ε) := by
              rw [map_mul, mul_assoc]
        _ ≤ absVal (b : HahnSeries ℝ κ) * (δ * absVal (a : HahnSeries ℝ κ)) :=
            mul_le_mul_right (hring a) _
        _ = δ * absVal (a : HahnSeries ℝ κ) * absVal (b : HahnSeries ℝ κ) := by ring
    · calc absVal ((a : HahnSeries ℝ κ) * (Q b - (b : HahnSeries ℝ κ))) * ε =
            absVal (a : HahnSeries ℝ κ) * (absVal (Q b - (b : HahnSeries ℝ κ)) * ε) := by
              rw [map_mul, mul_assoc]
        _ ≤ absVal (a : HahnSeries ℝ κ) * (δ * absVal (b : HahnSeries ℝ κ)) :=
            mul_le_mul_right (hring b) _
        _ = δ * absVal (a : HahnSeries ℝ κ) * absVal (b : HahnSeries ℝ κ) := by ring
  have hb' : 0 < absVal (b : HahnSeries ℝ κ) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hb0)
  rw [div_sub_div _ _ hQb0 hb0, map_div₀, map_mul, habs b hb0, map_div₀, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos hb' hb')]
  calc absVal (Q a * (b : HahnSeries ℝ κ) - Q b * (a : HahnSeries ℝ κ)) * ε ≤
        δ * absVal (a : HahnSeries ℝ κ) * absVal (b : HahnSeries ℝ κ) := hnum
    _ = δ * (absVal (a : HahnSeries ℝ κ) / absVal (b : HahnSeries ℝ κ)) *
        (absVal (b : HahnSeries ℝ κ) * absVal (b : HahnSeries ℝ κ)) := by
      have := hb'.ne'
      field_simp

/-- **SC-lift at corank zero.** Let `C` be a monomial chart with `c = 0` of a field `L` with LM.
Every log Jacobian of `C` with respect to a dominating monomial chart has absolute value `1`
(Step 2 of the proof of Proposition 20.4.7(b), `Charts.Chart.Dominates.absVal_det_eq_one`), so
`exists_lift_of_near` applies with `ε = 1`: a point `Q` of the ring of `C` near the inclusion,
with `|Q ξ_l - ξ_l| ≤ δ |n_l|` and `δ < 1`, extends to `L` with `|Q' f - f| ≤ δ |f|`. -/
theorem exists_lift_of_near_of_c_eq_zero (hLM : HasLM L) {C : Chart k κ} (hC : IsMonomialChart L C)
    (hc : C.c = 0) {δ : ℝ≥0} (hδ : δ < 1) (Q : C.ring →ₐ[k] HahnSeries ℝ κ)
    (hQ : ∀ f : C.ring, absVal (Q f - (f : HahnSeries ℝ κ)) < 1)
    (hQξ : ∀ l (h : C.coord l ∈ C.ring),
      absVal (Q ⟨C.coord l, h⟩ - C.coord l) ≤ δ * absVal (C.normalizer l)) :
    ∃ Q' : L →ₐ[k] HahnSeries ℝ κ, (∀ f (hR : f ∈ C.ring) (hL : f ∈ L), Q' ⟨f, hL⟩ = Q ⟨f, hR⟩) ∧
      ∀ f : L, absVal (Q' f - (f : HahnSeries ℝ κ)) ≤ δ * absVal (f : HahnSeries ℝ κ) := by
  obtain ⟨Q', h1, h2⟩ := exists_lift_of_near hC.toIsRegularLocalChart one_pos le_rfl
    (fun Φ hΦ => by
      obtain ⟨C', hC', hd, had⟩ := hC.exists_dominates_of_hasLM hLM Φ hΦ
      refine ⟨C', hC', hd, had, fun e M hM => ?_⟩
      rw [Chart.Dominates.absVal_det_eq_one hC hC' hc
        (by rw [hC'.card_y_eq_cork, ← hC.card_y_eq_cork, hc]) hd hM])
    (by rwa [one_pow]) Q hQ hQξ
  exact ⟨Q', h1, fun f => by simpa using h2 f⟩

end Singularity.Charts
