/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Translation
import Singularity.Monomialization.Chart.Transfer

/-!
# Domination and logarithmic Jacobians under an isometric isomorphism

Let `σ : L → L'` be an isomorphism of subfields of `Ω = HahnSeries ℝ κ` over `k`, and let
`σ(C) = transferChart σ C` be the image of a chart `C` of `L`. This file shows that `σ` keeps
domination of regular local charts, carries a logarithmic Jacobian matrix `M` of `C` with respect
to `C'` to the matrix `σ(M)` of `σ(C)` with respect to `σ(C')`, and, when `σ` is isometric, keeps
the chart constant: `logJacInf L' σ(C) = logJacInf L C`. It is the transport part of item BL of
block B1 of route R1 of Statement C.

## Main results

* `Charts.ofAmbient_transferFun`: `σ` read on `Ω` and then in `L'` is `σ` on `L`.
* `Charts.coe_transferSubalgebra_ring`: the ring of `σ(C)` is the image of the ring of `C`.
* `Charts.dominates_transferChart`: if `C'` dominates `C`, then `σ(C')` dominates `σ(C)`.
* `Charts.isLogJacobianMatrix_transferChart`: if `M` is a logarithmic Jacobian matrix of `C` with
  respect to `C'`, then `σ(M)` is one of `σ(C)` with respect to `σ(C')`.
* `Charts.transferChart_symm_transferChart`: `σ⁻¹(σ(C)) = C`.
* `Charts.logJacInf_transferChart`: the chart constant of `σ(C)` in `L'` is that of `C` in `L`.

## The proof

The Kähler differentials of `L` map to those of `L'` along `σ`, with `D(x) ↦ D(σ x)`, and the map
is linear over `L` acting on `Ω_{L'/k}` through `σ`; applied to each row of the defining identity
of `M`, this gives the identity for `σ(M)`. Since `σ` is isometric,
`|det σ(M)| = |σ(det M)| = |det M|`, so the image of a triple `(C', e, M)` in the set whose infimum
is `logJacInf L C` lies in the set for `σ(C)`. Applying this to `σ⁻¹` and `σ(C)`, and using
`σ⁻¹(σ(C)) = C`, gives the other inclusion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {L L' : IntermediateField k (HahnSeries ℝ κ)} (σ : L ≃ₐ[k] L') {C C' : Chart k κ}

/-- An element `x` of `L`, moved by `σ` in `Ω` and read in `L'`, is `σ x`. -/
theorem ofAmbient_transferFun {x : Ω} (hx : x ∈ L) :
    ofAmbient L' (transferFun σ x) = σ (ofAmbient L x) := by
  have h : transferFun σ x = L'.val (σ ⟨x, hx⟩) := transferFun_val σ ⟨x, hx⟩
  rw [h, ofAmbient_of_mem hx]
  exact ofAmbient_coe _

/-- The ring of `σ(C)` is the image under `σ` of the ring of `C`. -/
theorem coe_transferSubalgebra_ring (hσ : IsIsometricEquiv σ) (hC : IsRegularLocalChart L C) :
    (transferSubalgebra σ C.ring : Set Ω) = (transferChart σ C).ring := by
  have hR : (C.ring : Set Ω) ⊆ L := hC.model.localRing_subset
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxL, rfl⟩ := exists_of_mem_transferSubalgebra σ hy
    exact (transferFun_mem_ring_iff hσ hC hxL).2 hx
  · intro hy
    obtain ⟨f, hf, rfl⟩ := exists_of_mem_transferChart_ring hσ hC hy
    exact transferFun_mem_transferSubalgebra σ hf (hR hf)

/-- An isometric `σ` keeps domination of regular local charts: if `C'` dominates `C`, then `σ(C')`
dominates `σ(C)`. -/
theorem dominates_transferChart (hσ : IsIsometricEquiv σ) (hC : IsRegularLocalChart L C)
    (hC' : IsRegularLocalChart L C') (hd : C'.Dominates C) :
    (transferChart σ C').Dominates (transferChart σ C) := by
  refine ⟨?_, fun i => isMonomial_transferChart hσ hC' (hd.2 i)⟩
  have h := hasMonomialDenominators_transferChart hσ hC' hd.1
  rwa [coe_transferSubalgebra_ring σ hσ hC] at h

/-- `σ` carries a logarithmic Jacobian matrix `M` of `C` with respect to `C'` to the matrix `σ(M)`
of `σ(C)` with respect to `σ(C')`, after the same bijection of the coordinates. -/
theorem isLogJacobianMatrix_transferChart (hC : IsRegularLocalChart L C)
    (hC' : IsRegularLocalChart L C') {e : C.Idx ≃ C'.Idx} {M : Matrix C.Idx C.Idx L}
    (hM : IsLogJacobianMatrix L C C' e M) :
    IsLogJacobianMatrix L' (transferChart σ C) (transferChart σ C') e (M.map σ) := by
  let _ : Algebra L L' := σ.toRingHom.toAlgebra
  have : IsScalarTower k L L' := IsScalarTower.of_algebraMap_eq fun c => (σ.commutes c).symm
  have hcoord : ∀ {D : Chart k κ}, IsRegularLocalChart L D → ∀ l,
      ofAmbient L' ((transferChart σ D).coord l) = σ (ofAmbient L (D.coord l)) := by
    intro D hD l
    have hR : (D.ring : Set Ω) ⊆ L := hD.model.localRing_subset
    rcases l with i | j | l
    exacts [ofAmbient_transferFun σ (hR (hD.z_mem i)), ofAmbient_transferFun σ (hR (hD.y_mem j)),
      ofAmbient_transferFun σ (hR (hD.w_mem l))]
  have hnorm : ∀ {D : Chart k κ}, IsRegularLocalChart L D → ∀ l,
      ofAmbient L' ((transferChart σ D).normalizer l) = σ (ofAmbient L (D.normalizer l)) := by
    intro D hD l
    rcases l with i | l
    · exact ofAmbient_transferFun σ (hD.model.localRing_subset (hD.z_mem i))
    · show ofAmbient L' 1 = σ (ofAmbient L 1)
      rw [ofAmbient_of_mem (one_mem L'), ofAmbient_of_mem (one_mem L)]
      exact (map_one σ).symm
  have hs : ∀ (a : L) (ω : KaehlerDifferential k L'), a • ω = σ a • ω := fun a ω =>
    (algebraMap_smul L' a ω).symm
  have ha : ∀ a : L, algebraMap L L' a = σ a := fun _ => rfl
  intro l
  have h := congrArg (KaehlerDifferential.map k k L L') (hM l)
  simp only [map_sum, map_smul, KaehlerDifferential.map_D, ha, hs, map_inv₀] at h
  simp only [hcoord hC, hcoord hC', hnorm hC, hnorm hC']
  exact h

/-- Moving a regular local chart `C` of `L` by `σ` and back by `σ⁻¹` gives `C`. -/
theorem transferChart_symm_transferChart (hC : IsRegularLocalChart L C) :
    transferChart σ.symm (transferChart σ C) = C := by
  have hR : (C.ring : Set Ω) ⊆ L := hC.model.localRing_subset
  obtain ⟨A, r, c, s, z, y, w⟩ := C
  show Chart.mk _ r c s _ _ _ = Chart.mk A r c s z y w
  congr 1
  · exact transferSubalgebra_transferSubalgebra_symm σ.symm hC.model.2.1
  · funext i
    exact transferFun_symm_transferFun σ (hR (hC.z_mem i))
  · funext j
    exact transferFun_symm_transferFun σ (hR (hC.y_mem j))
  · funext l
    exact transferFun_symm_transferFun σ (hR (hC.w_mem l))

/-- An isometric `σ` keeps the chart constant: `logJacInf L' σ(C) = logJacInf L C` for a regular
local chart `C` of `L`. -/
theorem logJacInf_transferChart (hσ : IsIsometricEquiv σ) (hC : IsRegularLocalChart L C) :
    Bridge.logJacInf L' (transferChart σ C) = Bridge.logJacInf L C := by
  have key : ∀ {L₁ L₂ : IntermediateField k Ω} (τ : L₁ ≃ₐ[k] L₂), IsIsometricEquiv τ →
      ∀ {C₁ : Chart k κ}, IsRegularLocalChart L₁ C₁ → ∀ x : ℝ≥0,
      (∃ (D : Chart k κ) (e : C₁.Idx ≃ D.Idx) (M : Matrix C₁.Idx C₁.Idx L₁),
        IsMonomialChart L₁ D ∧ D.Dominates C₁ ∧ IsLogJacobianMatrix L₁ C₁ D e M ∧
          x = absVal ((M.det : L₁) : Ω)) →
      ∃ (D : Chart k κ) (e : (transferChart τ C₁).Idx ≃ D.Idx)
        (M : Matrix (transferChart τ C₁).Idx (transferChart τ C₁).Idx L₂),
        IsMonomialChart L₂ D ∧ D.Dominates (transferChart τ C₁) ∧
          IsLogJacobianMatrix L₂ (transferChart τ C₁) D e M ∧ x = absVal ((M.det : L₂) : Ω) := by
    rintro L₁ L₂ τ hτ C₁ hC₁ x ⟨D, e, M, hD, hdom, hM, rfl⟩
    refine ⟨transferChart τ D, e, M.map τ, isMonomialChart_transferChart hτ hD,
      dominates_transferChart τ hτ hC₁ hD.toIsRegularLocalChart hdom,
      isLogJacobianMatrix_transferChart τ hC₁ hD.toIsRegularLocalChart hM, ?_⟩
    have hdet : (M.map τ).det = τ M.det := (RingHom.map_det τ.toRingHom M).symm
    exact ((congrArg (fun y : L₂ => absVal (y : Ω)) hdet).trans (hτ M.det)).symm
  unfold Bridge.logJacInf
  congr 1
  ext x
  constructor
  · intro hx
    have h := key σ.symm hσ.symm (isRegularLocalChart_transferChart hσ hC) x hx
    rw [transferChart_symm_transferChart σ hC] at h
    exact h
  · exact key σ hσ hC x

end Singularity.Charts
