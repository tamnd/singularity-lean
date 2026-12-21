/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LevelData
import Singularity.Charts.Tower.LiftMoveEq
import Singularity.Charts.Tower.ChartTowerEq
import Singularity.Charts.Letter.TwistWordHensel
import Singularity.Monomialization.Chart.ProductChartExt

/-!
# The level moves at any level, and on the top chart

Any level `m + 1 ≤ 7` holding a point of the product chart of `C₁` gives its move, so later files
never see the working level. On the top chart `D 7` the working level of a restricted point is `6`,
its lift is the point itself, and the moves are the lifts `T₂`, `TA₂` of the last step at it.

## Main results

* `Tower.LevelData.mΘ_eq_restrict`, `.mA_eq_restrict`, `.mφ_eq_restrict`: any level gives the move.
* `Tower.LevelData.mΘ_top`, `.mA_top`, `.mφ_pull`: the moves at a point of the top chart.
-/
open Cardinal

universe u

namespace Singularity.Charts.Tower

open Monomialization Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

local notation "Ω" => HahnSeries ℝ κ

variable {C C' : Chart k κ}

theorem restrictChartPt_chartPtIncl (π' : ChartPt C' a) (h : C.ring ≤ C'.ring)
    (f : chartSub K C) :
    restrictChartPt π' h (chartPtIncl K C a f) = π' (chartPtIncl K C' a (chartSubIncl K h f)) :=
  rfl

theorem restrictChartPt_aPt (π' : ChartPt C' a) (h : C.ring ≤ C'.ring) (j : Fin N) :
    restrictChartPt π' h (aPt C a j) = π' (aPt C' a j) :=
  rfl

/-- The base of the move is `π'` on `chartSub K C'`, as in `Tower.liftMove`. -/
theorem movedBase_eq {e : ℕ} {π' : ChartPt C' a} {ν : chartSub K C'} {s : Fin e → Ω}
    (hC' : IsRegularLocalChart K C') (ha : IsGaussTuple K a fun _ => 1)
    (hπ' : IsCentredPt (ptTuple hC' a) π') :
    movedBase π' ν s = extendPt ((π' : _ →+* Ω).comp (chartPtIncl K C' a))
      fun i => π' (chartPtIncl K C' a ν) * s i := by
  have hβ := extendToHensel_spec
    (IsCentredPt.existsUnique_extend_chartHensel hC' ha (fun i => (ha.absVal_eq i).le) hπ').exists
  have hφ : (extendToHensel π').comp (chartSubToHensel K C' a) =
      (π' : _ →+* Ω).comp (chartPtIncl K C' a) := RingHom.ext fun g => hβ.2 (chartPtIncl K C' a g)
  rw [movedBase, hφ]

namespace LevelData

variable {p : ℕ} {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {P : PushAxioms p K a FF}
  {C₁ : Chart k κ} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  (L : LevelData p K a FF P C₁ ℓA)

include L in
/-- Two points of the product chart of `C₁` that agree on the ring of `C₁` in `K` and at each
`a_j` are equal. -/
theorem pt_ext {π₁ π₂ : ChartPt C₁ a}
    (hf : ∀ f : chartSub K C₁, π₁ (chartPtIncl K C₁ a f) = π₂ (chartPtIncl K C₁ a f))
    (hj : ∀ j, π₁ (aPt C₁ a j) = π₂ (aPt C₁ a j)) : π₁ = π₂ := by
  refine productChart_algHom_ext (fun x hx => ?_) fun j x hx => ?_
  · have hxR : (x : Ω) ∈ C₁.ring := mem_localRing_of_mem hx
    exact hf ⟨⟨x, (L.mono 0).toIsRegularLocalChart.model.localRing_subset
      ((L.dom 0).ring_le hxR)⟩, hxR⟩
  · rw [show x = aPt C₁ a j from Subtype.ext hx]
    exact hj j

/-! ### The moves at any level -/

section Indep

variable {ha : IsGaussTuple K a fun _ => 1} {e : ℕ} {ℓ : HenselianPointAction K e}
  {T : ∀ m, (MvPolynomial (Fin e) (chartSub K (L.D (m + 1))) →+* HahnSeries ℝ κ) →
    chartSub K (L.D m) →+* HahnSeries ℝ κ}
  {ν : ∀ m, chartSub K (L.D (m + 1))} {s : Fin e → HahnSeries ℝ κ} {m : ℕ} {π : ChartPt C₁ a}

theorem moveAt_of_wl (hw : L.wl π = m) (h : π ∈ L.Lev a (m + 1)) :
    L.moveAt ha T ν s π = restrictChartPt
      (movedPt (L.mono m).toIsRegularLocalChart ha (T m) (ν m) (L.lift a h) s)
        (L.dom m).ring_le := by
  subst hw
  rw [moveAt, dite_eq_left h]

theorem mφ_of_wl (hw : L.wl π = m) (h : π ∈ L.Lev a (m + 1)) (t : Fin n) (b : Bool) :
    L.mφ t b π =
      restrictChartPt (flowPt (FF t) b (L.g_step m t b) (L.lift a h)) (L.dom m).ring_le := by
  subst hw
  rw [mφ, dite_eq_left h]

/-- The moved point at a level `w + 1` holding the point, read on `C₁`, does not depend on `w`. -/
theorem restrict_movedPt_eq (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : IsFunctionFieldIn K) (hT : ∀ m, IsActionLift K ℓ (L.D m) (L.D (m + 1)) (ν m) (T m))
    (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((ν m : K) : Ω) ≤ 1) {w : ℕ} (hmw : m ≤ w)
    (hw : w < 7) (h' : π ∈ L.Lev a (w + 1)) (h : π ∈ L.Lev a (m + 1)) :
    restrictChartPt (movedPt (L.mono w).toIsRegularLocalChart ha (T w) (ν w) (L.lift a h') s)
        (L.dom w).ring_le =
      restrictChartPt (movedPt (L.mono m).toIsRegularLocalChart ha (T m) (ν m) (L.lift a h) s)
        (L.dom m).ring_le := by
  obtain rfl | hlt := hmw.eq_or_lt
  · rfl
  have hlt' : m + 1 < w + 1 := by omega
  have hsm := hs m (by omega)
  have hr := L.restrict_lift_of_lt a hlt' h' h
  have hπ' := L.isCentredPt_lift a h'
  have hπ := L.isCentredPt_lift a h
  refine L.pt_ext (fun f => ?_) fun j => ?_
  · have e1 := liftMove_eq h0 h1 hK (L.mono (w + 1)).toIsRegularLocalChart (hT w) hπ' (hs w hw)
      (chartSubIncl K (L.dom w).ring_le f)
    have e2 := liftMove_eq (s := s) h0 h1 hK (L.mono (w + 1)).toIsRegularLocalChart
      ((hT m).liftUp (L.mono (m + 1)) (L.mono (w + 1)) (L.dom_lt hlt')) hπ'
      (fun i => by rw [coe_chartSubIncl]; exact hsm i) (chartSubIncl K (L.dom m).ring_le f)
    have hν : L.lift a h' (chartPtIncl K (L.D (w + 1)) a
        (chartSubIncl K (L.dom_lt hlt').ring_le (ν m))) =
        L.lift a h (chartPtIncl K (L.D (m + 1)) a (ν m)) := by
      rw [← hr, restrictChartPt_chartPtIncl]
    rw [coe_chartSubIncl] at e1 e2
    rw [liftUp_extendPt, hr, hν] at e2
    rw [restrictChartPt_chartPtIncl, restrictChartPt_chartPtIncl,
      movedPt_chartPtIncl (L.mono w).toIsRegularLocalChart (L.mono (w + 1)).toIsRegularLocalChart
        ha (hT w) hπ' (hs w hw),
      movedPt_chartPtIncl (L.mono m).toIsRegularLocalChart (L.mono (m + 1)).toIsRegularLocalChart
        ha (hT m) hπ hsm,
      movedBase_eq (L.mono (w + 1)).toIsRegularLocalChart ha hπ',
      movedBase_eq (L.mono (m + 1)).toIsRegularLocalChart ha hπ]
    exact e1.symm.trans e2
  · rw [restrictChartPt_aPt, restrictChartPt_aPt,
      movedPt_aPt (L.mono w).toIsRegularLocalChart (L.mono (w + 1)).toIsRegularLocalChart ha
        (hT w) hπ' (hs w hw),
      movedPt_aPt (L.mono m).toIsRegularLocalChart (L.mono (m + 1)).toIsRegularLocalChart ha
        (hT m) hπ hsm, ← hr, restrictChartPt_aPt]

/-- **Any level gives the move.** If `m + 1 ≤ 7` and `π` lies on level `m + 1`, the move is the
moved point of `D m` at the lift of `π` to `D (m + 1)`, read on `C₁`. -/
theorem moveAt_eq (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : IsFunctionFieldIn K) (hT : ∀ m, IsActionLift K ℓ (L.D m) (L.D (m + 1)) (ν m) (T m))
    (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((ν m : K) : Ω) ≤ 1) (hm : m + 1 ≤ 7)
    (h : π ∈ L.Lev a (m + 1)) :
    L.moveAt ha T ν s π = restrictChartPt
      (movedPt (L.mono m).toIsRegularLocalChart ha (T m) (ν m) (L.lift a h) s)
        (L.dom m).ring_le := by
  obtain ⟨h', hmw, hw⟩ := L.mem_lev_wl hm h
  rw [moveAt, dite_eq_left h']
  exact L.restrict_movedPt_eq h0 h1 hK hT hs hmw hw h' h

/-- The flow point at a level `w + 1` holding the point, read on `C₁`, does not depend on `w`. -/
theorem restrict_flowPt_eq (ha : IsGaussTuple K a fun _ => 1) {w : ℕ} (hmw : m ≤ w)
    (h' : π ∈ L.Lev a (w + 1)) (h : π ∈ L.Lev a (m + 1)) (t : Fin n) (b : Bool) :
    restrictChartPt (flowPt (FF t) b (L.g_step w t b) (L.lift a h')) (L.dom w).ring_le =
      restrictChartPt (flowPt (FF t) b (L.g_step m t b) (L.lift a h)) (L.dom m).ring_le := by
  obtain rfl | hlt := hmw.eq_or_lt
  · rfl
  have hlt' : m + 1 < w + 1 := by omega
  have hr := L.restrict_lift_of_lt a hlt' h' h
  have hβ := (IsCentredPt.existsUnique_extend_chartHensel (L.mono (w + 1)).toIsRegularLocalChart
    ha (fun i => (ha.absVal_eq i).le) (L.isCentredPt_lift a h')).exists
  refine AlgHom.ext fun f => ?_
  rw [restrictChartPt_apply, restrictChartPt_apply,
    flowPt_apply (L.mono (w + 1)).toIsRegularLocalChart ha (L.isCentredPt_lift a h'),
    flowPt_apply (L.mono (m + 1)).toIsRegularLocalChart ha (L.isCentredPt_lift a h), ← hr]
  exact (extendToHensel_restrictChartPt (L.dom_lt hlt').ring_le hβ ⟨_, flow_mem_chartHenselSubring
    (FF t) b (L.g_step m t b) (productChart_ring_le (L.dom m).ring_le a f.2)⟩).symm

end Indep

variable {ha : IsGaussTuple K a fun _ => 1} {s : Fin P.e → HahnSeries ℝ κ} {m : ℕ}
  {π : ChartPt C₁ a}

theorem mΘ_eq_restrict (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : IsFunctionFieldIn K) (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((L.ν m : K) : Ω) ≤ 1)
    (hm : m + 1 ≤ 7) (h : π ∈ L.Lev a (m + 1)) (b : Bool) :
    L.mΘ ha b s π = restrictChartPt
      (movedPt (L.mono m).toIsRegularLocalChart ha (L.T m b) (L.ν m) (L.lift a h) s)
        (L.dom m).ring_le :=
  L.moveAt_eq h0 h1 hK (fun m => L.hT m b) hs hm h

theorem mA_eq_restrict (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : IsFunctionFieldIn K) {c : Ω} (hc : ∀ m < 7, absVal c * absVal ((L.νA m : K) : Ω) ≤ 1)
    (hm : m + 1 ≤ 7) (h : π ∈ L.Lev a (m + 1)) (i : Fin nA) :
    L.mA ha i c π = restrictChartPt
      (movedPt (L.mono m).toIsRegularLocalChart ha (L.TA m i) (L.νA m) (L.lift a h) fun _ => c)
        (L.dom m).ring_le :=
  L.moveAt_eq h0 h1 hK (fun m => L.hTA m i) (fun m hm _ => hc m hm) hm h

/-- The flow move at any level holding the point. -/
theorem mφ_eq_restrict (ha : IsGaussTuple K a fun _ => 1) (hm : m + 1 ≤ 7)
    (h : π ∈ L.Lev a (m + 1)) (t : Fin n) (b : Bool) :
    L.mφ t b π =
      restrictChartPt (flowPt (FF t) b (L.g_step m t b) (L.lift a h)) (L.dom m).ring_le := by
  obtain ⟨h', hmw, -⟩ := L.mem_lev_wl hm h
  rw [mφ, dite_eq_left h']
  exact L.restrict_flowPt_eq ha hmw h' h t b

/-! ### The top chart -/

section Top

variable {π : ChartPt (L.D 7) a}

theorem restrict_mem_lev_seven (hle : C₁.ring ≤ (L.D 7).ring)
    (hπ : IsCentredPt (ptTuple (L.mono 7).toIsRegularLocalChart a) π) :
    restrictChartPt π hle ∈ L.Lev a 7 :=
  ⟨π, hπ, rfl⟩

theorem lev_six (hle : C₁.ring ≤ (L.D 7).ring)
    (hπ : IsCentredPt (ptTuple (L.mono 7).toIsRegularLocalChart a) π) :
    restrictChartPt π hle ∈ L.Lev a 6 :=
  L.lev_anti a (show 6 ≤ 7 by omega) (L.restrict_mem_lev_seven hle hπ)

theorem wl_restrict (hle : C₁.ring ≤ (L.D 7).ring)
    (hπ : IsCentredPt (ptTuple (L.mono 7).toIsRegularLocalChart a) π) :
    L.wl (restrictChartPt π hle) = 6 := by
  have h1 := L.le_topLev a (le_refl 7) (L.restrict_mem_lev_seven hle hπ)
  have h2 := L.topLev_le a 7 (restrictChartPt π hle)
  show L.topLev a 7 (restrictChartPt π hle) - 1 = 6
  omega

theorem g_mem (t : Fin n) (b : Bool) : ∀ f ∈ C₁.ring, (FF t).flow b f ∈ chartHensel (L.D 7) a :=
  fun f hf => L.g_step 6 t b f ((L.dom 6).ring_le hf)

/-- The lifts `T 6 b` of the last step, read on `C₁`. -/
noncomputable def T₂ (b : Bool) :
    (MvPolynomial (Fin P.e) (chartSub K (L.D 7)) →+* Ω) → chartSub K C₁ →+* Ω :=
  fun q => (L.T 6 b q).comp (chartSubIncl K (L.dom 6).ring_le)

theorem isActionLift_T₂ (hC₁ : IsMonomialChart K C₁) (b : Bool) :
    IsActionLift K (if b then P.Θ else P.Θi) C₁ (L.D 7) (L.ν 6) (L.T₂ b) :=
  (L.hT 6 b).restrictSource hC₁.toIsRegularLocalChart (L.mono 6).toIsRegularLocalChart
    (L.mono (6 + 1)).toIsRegularLocalChart (L.dom 6)

/-- The lifts `TA 6 i` of the last step, read on `C₁`. -/
noncomputable def TA₂ (i : Fin nA) :
    (MvPolynomial (Fin 1) (chartSub K (L.D 7)) →+* Ω) → chartSub K C₁ →+* Ω :=
  fun q => (L.TA 6 i q).comp (chartSubIncl K (L.dom 6).ring_le)

theorem isActionLift_TA₂ (hC₁ : IsMonomialChart K C₁) (i : Fin nA) :
    IsActionLift K (ℓA i) C₁ (L.D 7) (L.νA 6) (L.TA₂ i) :=
  (L.hTA 6 i).restrictSource hC₁.toIsRegularLocalChart (L.mono 6).toIsRegularLocalChart
    (L.mono (6 + 1)).toIsRegularLocalChart (L.dom 6)

/-- **The move of the pushed action on the top chart.** At the restriction of a centred point `π`
of the product chart of `D 7`, the move is `T₂` at the base `π` and `X_i ↦ π ν · s_i`. -/
theorem mΘ_top (hle : C₁.ring ≤ (L.D 7).ring)
    (hπ : IsCentredPt (ptTuple (L.mono 7).toIsRegularLocalChart a) π) (b : Bool)
    (hs6 : ∀ i, absVal (s i) * absVal ((L.ν 6 : K) : Ω) ≤ 1) (f : chartSub K C₁) :
    L.mΘ ha b s (restrictChartPt π hle) (chartPtIncl K C₁ a f) =
      L.T₂ b (extendPt ((π : _ →+* Ω).comp (chartPtIncl K (L.D 7) a))
        fun i => π (chartPtIncl K (L.D 7) a (L.ν 6)) * s i) f := by
  have h7 : restrictChartPt π hle ∈ L.Lev a (6 + 1) := L.restrict_mem_lev_seven hle hπ
  have hπ7 := L.isCentredPt_lift a h7
  rw [mΘ, L.moveAt_of_wl (L.wl_restrict hle hπ) h7, restrictChartPt_chartPtIncl,
    movedPt_chartPtIncl (L.mono 6).toIsRegularLocalChart (L.mono (6 + 1)).toIsRegularLocalChart
      ha (L.hT 6 b) hπ7 hs6,
    movedBase_eq (L.mono (6 + 1)).toIsRegularLocalChart ha hπ7, L.lift_restrict a h7]
  rfl

/-- **The move of an extra letter on the top chart.** -/
theorem mA_top (hle : C₁.ring ≤ (L.D 7).ring)
    (hπ : IsCentredPt (ptTuple (L.mono 7).toIsRegularLocalChart a) π) (i : Fin nA) (c : Ω)
    (hc6 : absVal c * absVal ((L.νA 6 : K) : Ω) ≤ 1) (f : chartSub K C₁) :
    L.mA ha i c (restrictChartPt π hle) (chartPtIncl K C₁ a f) =
      L.TA₂ i (extendPt ((π : _ →+* Ω).comp (chartPtIncl K (L.D 7) a))
        fun _ => π (chartPtIncl K (L.D 7) a (L.νA 6)) * c) f := by
  have h7 : restrictChartPt π hle ∈ L.Lev a (6 + 1) := L.restrict_mem_lev_seven hle hπ
  have hπ7 := L.isCentredPt_lift a h7
  rw [mA, L.moveAt_of_wl (L.wl_restrict hle hπ) h7, restrictChartPt_chartPtIncl,
    movedPt_chartPtIncl (L.mono 6).toIsRegularLocalChart (L.mono (6 + 1)).toIsRegularLocalChart
      ha (L.hTA 6 i) hπ7 (fun _ => hc6),
    movedBase_eq (L.mono (6 + 1)).toIsRegularLocalChart ha hπ7, L.lift_restrict a h7]
  rfl

/-- **The flow move on the top chart** is the extension of `π` to the henselization at the flow. -/
theorem mφ_pull (ha : IsGaussTuple K a fun _ => 1) (hle : C₁.ring ≤ (L.D 7).ring)
    (hπ : IsCentredPt (ptTuple (L.mono 7).toIsRegularLocalChart a) π) (t : Fin n) (b : Bool)
    (f : (productChart C₁ a).ring) (f' : chartHenselSubring (L.D 7) a)
    (hf : (f' : Ω) = (FF t).flow b f) :
    L.mφ t b (restrictChartPt π hle) f = extendToHensel π f' := by
  have h7 : restrictChartPt π hle ∈ L.Lev a (6 + 1) := L.restrict_mem_lev_seven hle hπ
  rw [L.mφ_of_wl (L.wl_restrict hle hπ) h7, restrictChartPt_apply,
    flowPt_apply (L.mono (6 + 1)).toIsRegularLocalChart ha (L.isCentredPt_lift a h7),
    L.lift_restrict a h7]
  exact congrArg (extendToHensel π) (Subtype.ext hf.symm)

end Top

end LevelData

end Singularity.Charts.Tower
