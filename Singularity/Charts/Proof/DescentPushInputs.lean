/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentPush
import Singularity.Charts.Proof.PushConjugate
import Singularity.Charts.Proof.PushIsometry
import Singularity.Charts.Proof.PushLetterIsometry
import Singularity.Charts.Proof.PushLetterFlow

/-!
# The backward clauses of a push

A descent push (`Charts.Descent.PushView.IsDescentPush`) reads the inverses of the pushed
families and of the pushed letter flow on the ring of `C₁`, and a centred push point. This file
derives these from the forward clauses of a push, through the inverse clause `m_inv` of the tower
record.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.isCentredPt_of_isPushPt`: a push point is centred.
* `Charts.Descent.PushView.symm_g₁_eq_extendToHensel`: the inverse of a pushed family on the ring
  of `C₁` is the push point after the backward flow.
* `Charts.Descent.PushView.IsPushCoreView.symm_gΘ_eq`: the inverse of the pushed letter flow on the
  ring of `C₁` is the backward lift `T₂ false` at `c / u` over `Q` on `C₂`.

## The proofs

A push point agrees with the centred point of
`Charts.Descent.PushView.IsPushCoreView.exists_centredPt` on the ring of `C₂` and on `a`, so the
two are equal. For the inverses, let `π₁` be the restriction to `C₁` of a centred push point and
`j` the forward map. The forward move of `π₁` is the restriction of `j` after the push point, by
`mφ_pull` or `mΘ_eq` on the ring of `C₁` and `coord_eq` on `a`. The backward move undoes the
forward one (`m_inv`), and computing the backward move at the restriction of `j` after the push
point (`mφ_pull`, or `mΘ_eq` with the letter move commuting with `j`) gives `j` after the backward
map, so the backward map is the inverse of `j` on `Q` of the ring of `C₁`.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView

/-- **A push point is centred.** On a push with `a` Gauss of radius `1` over `K`, every push point
on the product chart of `C₂` is centred for the coordinates of `C₂` followed by `a`. -/
theorem IsPushCoreView.isCentredPt_of_isPushPt {P : PushView R} (hP : P.IsPushCoreView)
    (ha : IsGaussTuple K a fun _ => 1) {Q₂ : ChartPt R.C₂ a} (hpt : P.IsPushPt Q₂) :
    IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) Q₂ := by
  obtain ⟨π, hcen, hK, haπ⟩ := hP.exists_centredPt ha
  have h : Q₂ = π := chartPt_ext R.mono.2.1.toIsRegularLocalChart
    (fun f => (hpt.1 f).trans (hK f).symm)
    fun j => (hpt.2.1 j _ (coe_aPt R.C₂ a j)).trans (haπ j _ (coe_aPt R.C₂ a j)).symm
  rw [h]
  exact hcen

/-- **The inverse of a pushed family.** Let `Q₂` be a centred push point of a view whose families
`g₁ t` are isometric, fix `k` and fix `a`, with `a` Gauss of radius `1` over `K`. On the ring of
`C₁`, the inverse of `g₁ t` after `Q` is `Q₂`, extended to `H(C₂, a)`, after the backward flow of
`t`. -/
theorem symm_g₁_eq_extendToHensel {P : PushView R} (ha : IsGaussTuple K a fun _ => 1)
    (hg₁ : ∀ t, IsIsometric (P.g₁ t) ∧ FixesGround k (P.g₁ t))
    (hg₁a : ∀ t i, P.g₁ t (a i) = a i) {Q₂ : ChartPt R.C₂ a}
    (hQ₂ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) Q₂) (hpt : P.IsPushPt Q₂)
    (t : Fin n) (f : chartSub K R.C₁) (f' : chartHenselSubring R.C₂ a)
    (hf' : (f' : Ω) = (FF t).flow false ((f : K) : Ω)) :
    (P.g₁ t).symm (P.QK (f : K)) = extendToHensel Q₂ f' := by
  let j : Ω →ₐ[k] Ω := (AlgEquiv.ofRingEquiv (f := P.g₁ t) (hg₁ t).2 : Ω ≃ₐ[k] Ω)
  have hj : ∀ z, absVal (j z) = absVal z := (hg₁ t).1
  have hK₁ := restrictChartPt_chartPtIncl_eq hpt.1
  have ha₁ : ∀ i, restrictChartPt Q₂ (R.h₂ true).dom.ring_le (aPt R.C₁ a i) = a i := fun i =>
    (restrictChartPt_apply Q₂ _ _).trans (hpt.2.1 i _ (coe_aPt R.C₁ a i))
  have h6 := R.lev_six Q₂ hQ₂
  -- The forward move of the restriction of `Q₂` is the restriction of `j ∘ Q₂`.
  have hfw : R.mφ t true (restrictChartPt Q₂ (R.h₂ true).dom.ring_le) =
      restrictChartPt (j.comp Q₂) (R.h₂ true).dom.ring_le := by
    refine chartPt_ext R.mono.1.toIsRegularLocalChart (fun g => ?_) fun i => ?_
    · let gh : chartHenselSubring R.C₂ a := ⟨_, R.g_mem t true _ (mem_chartSub.1 g.2)⟩
      refine (R.mφ_pull Q₂ hQ₂ t true (chartPtIncl K R.C₁ a g) gh rfl).trans ?_
      rw [restrictChartPt_comp, AlgHom.comp_apply, hK₁ g]
      exact (hpt.2.2 t g gh rfl).symm
    · rw [(R.coord_eq _ (R.lev_anti (by norm_num : 1 ≤ 6) h6) i).2.2 t true, restrictChartPt_comp,
        AlgHom.comp_apply, ha₁ i]
      exact (hg₁a t i).symm
  -- The backward move undoes it, and at `j ∘ Q₂` it is `j` after the extension of `Q₂`.
  have hbw := ((R.m_inv _ (R.lev_anti (by norm_num : 2 ≤ 6) h6) true).2 t).symm.trans
    (congrArg (R.mφ t false) hfw)
  have hπ' := (hQ₂.existsUnique_extend_chartHensel R.mono.2.1.toIsRegularLocalChart ha
    fun i => (ha.absVal_eq i).le).exists
  have e : P.QK (f : K) = P.g₁ t (extendToHensel Q₂ f') :=
    (hK₁ f).symm.trans <| (DFunLike.congr_fun hbw (chartPtIncl K R.C₁ a f)).trans <|
      (R.mφ_pull _ (hQ₂.comp_isometry j hj) t false _ f' hf').trans <|
        (RingHom.congr_fun (extendToHensel_comp hπ' j hj) f').trans (RingHom.comp_apply _ _ _)
  exact (P.g₁ t).symm_apply_eq.2 e

/-- **The inverse of the pushed letter flow.** On a push with `a` Gauss of radius `1` over `K`, let
`gΘ` be isometric, fix `k`, `u` and `(a, c)`, and on the ring of `C₁` send `Q` to the lift `T₂ true`
at `c / u` over `Q` on `C₂`. Then on the ring of `C₁` its inverse sends `Q` to the backward lift
`T₂ false` at `c / u` over `Q` on `C₂`. -/
theorem IsPushCoreView.symm_gΘ_eq {P : PushView R} (hP : P.IsPushCoreView)
    (ha : IsGaussTuple K a fun _ => 1) (hgΘ : IsIsometric P.gΘ ∧ FixesGround k P.gΘ)
    (hgu : P.gΘ P.u = P.u) (hgfix : ∀ i, P.gΘ (Fin.append a P.c i) = Fin.append a P.c i)
    (hgeq : ∀ f : chartSub K R.C₁, P.gΘ (P.QK (f : K)) = R.T₂ true (extendPt
      (restrictPt P.QK R.C₂) fun i => restrictPt P.QK R.C₂ R.ν₂ * (P.c i / P.u)) f)
    (f : chartSub K R.C₁) :
    P.gΘ.symm (P.QK (f : K)) = R.T₂ false (extendPt (restrictPt P.QK R.C₂)
      fun i => restrictPt P.QK R.C₂ R.ν₂ * (P.c i / P.u)) f := by
  obtain ⟨πQ, hcen, hKQ, haQ⟩ := hP.exists_centredPt ha
  let j : Ω →ₐ[k] Ω := (AlgEquiv.ofRingEquiv (f := P.gΘ) hgΘ.2 : Ω ≃ₐ[k] Ω)
  have hj : ∀ z, absVal (j z) = absVal z := hgΘ.1
  have hs : ∀ i, absVal (P.c i / P.u) ≤ R.ρ := hP.absVal_c_div_u_le
  have hK₁ := restrictChartPt_chartPtIncl_eq hKQ
  have ha₁ : ∀ i, restrictChartPt πQ (R.h₂ true).dom.ring_le (aPt R.C₁ a i) = a i := fun i =>
    (restrictChartPt_apply πQ _ _).trans (haQ i _ (coe_aPt R.C₁ a i))
  have hring : (πQ : _ →+* Ω).comp (chartPtIncl K R.C₂ a) = restrictPt P.QK R.C₂ :=
    RingHom.ext hKQ
  have h6 := R.lev_six πQ hcen
  -- The forward move of the restriction of `πQ` is the restriction of `j ∘ πQ`.
  have hfw : R.mΘ true (fun i => P.c i / P.u) (restrictChartPt πQ (R.h₂ true).dom.ring_le) =
      restrictChartPt (j.comp πQ) (R.h₂ true).dom.ring_le := by
    refine chartPt_ext R.mono.1.toIsRegularLocalChart (fun g => ?_) fun i => ?_
    · rw [R.mΘ_eq πQ hcen true _ hs g, restrictChartPt_comp, AlgHom.comp_apply, hK₁ g]
      refine Eq.trans ?_ (hgeq g).symm
      rw [hring, hKQ R.ν₂, restrictPt_apply]
    · have hz := hgfix (Fin.castAdd R.e i)
      rw [Fin.append_left] at hz
      rw [(R.coord_eq _ (R.lev_anti (by norm_num : 1 ≤ 6) h6) i).1 true _ hs, ha₁ i,
        restrictChartPt_comp, AlgHom.comp_apply, ha₁ i]
      exact hz.symm
  -- The backward move undoes it; at `j ∘ πQ` it is `j` after the backward move at `πQ`.
  have hbw := ((R.m_inv _ (R.lev_anti (by norm_num : 2 ≤ 6) h6) true).1 _ hs).symm.trans
    (congrArg (R.mΘ false (fun i => P.c i / P.u)) hfw)
  have hjs : (fun i => j (P.c i / P.u)) = fun i => P.c i / P.u := funext fun i => by
    have hz := hgfix (Fin.natAdd N i)
    rw [Fin.append_right] at hz
    show P.gΘ (P.c i / P.u) = P.c i / P.u
    rw [map_div₀, hz, hgu]
  have hb := R.mΘ_comp_isometry_of_centred_bool hcen j hj hs false
  rw [hjs] at hb
  have e : P.QK (f : K) = P.gΘ (R.T₂ false (extendPt (restrictPt P.QK R.C₂)
      fun i => restrictPt P.QK R.C₂ R.ν₂ * (P.c i / P.u)) f) := by
    have h1 := (hK₁ f).symm.trans (DFunLike.congr_fun (hbw.trans hb) (chartPtIncl K R.C₁ a f))
    rw [AlgHom.comp_apply, R.mΘ_eq πQ hcen false _ hs f, hring, hKQ R.ν₂] at h1
    rw [restrictPt_apply]
    exact h1
  exact P.gΘ.symm_apply_eq.2 e

end PushView

end Descent

end Singularity.Charts
