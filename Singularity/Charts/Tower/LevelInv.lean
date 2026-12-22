/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LevelTop
import Singularity.Charts.Tower.HenselMapInverse

/-!
# The level moves in the two directions are inverse

On a point of level `2`, the move of `P.Θ` followed by the move of `P.Θi` at the same parameter is
the identity, and so is the other order; the same holds for the two flows of each family. Both
moves are read at the fixed level `2`, so the working level never enters.

## Main results

* `Tower.flow_mem_chartHenselSubring_of_mem`: a flow that maps the ring of `C` into `H(C', a)` maps
  `H(C, a)` into `H(C', a)`.
* `Tower.extendToHensel_flowPt`: the extension of a flow point is the extension at the flow.
* `Tower.LevelData.mΘ_inv`, `.mφ_inv`: the moves in the two directions are inverse on level `2`.
-/
open Cardinal

universe u

namespace Singularity.Charts.Tower

open Monomialization Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

local notation "Ω" => HahnSeries ℝ κ

variable {C C' : Chart k κ}

/-- The flows of an isometric family in the two directions are inverse. -/
theorem flow_flow_not (Φ : Bridge.IsometricFamily K a) (b : Bool) (x : Ω) :
    Φ.flow b (Φ.flow (!b) x) = x := by
  cases b <;> simp [Bridge.IsometricFamily.flow]

/-- **Flows of the Hensel closure.** If a flow of `Φ` maps the ring of `C` into `H(C', a)`, it maps
`H(C, a)` into `H(C', a)`: as an isometric automorphism it maps `H(C, a)` onto the Hensel closure
of the image of the ring it closes, and that image lies in the Hensel closed `H(C', a)`, since the
flow fixes each `a_i`. -/
theorem flow_mem_chartHenselSubring_of_mem (Φ : Bridge.IsometricFamily K a) (b : Bool)
    (hg : ∀ f ∈ C.ring, Φ.flow b f ∈ chartHensel C' a) {f : Ω} (hf : f ∈ chartHenselSubring C a) :
    Φ.flow b f ∈ chartHenselSubring C' a := by
  have hle : (chartHenselSubring C a).map (Φ.flow b : Ω →+* Ω) ≤ chartHenselSubring C' a := by
    refine (map_hensClosure (Φ.isIsometric_flow b) _).le.trans
      (hensClosure_le ?_ (isHenselClosed_hensClosure _))
    rw [Subring.map_le_iff_le_comap, Subring.closure_le]
    rintro x (hx | ⟨i, rfl⟩)
    · exact hg x hx
    · show Φ.flow b (a i) ∈ chartHenselSubring C' a
      rw [Φ.flow_param]
      exact mem_chartHenselSubring_apply i
  exact hle (Subring.mem_map.2 ⟨f, hf, rfl⟩)

variable {Φ : Bridge.IsometricFamily K a} {b : Bool}
  {hg : ∀ f ∈ C.ring, Φ.flow b f ∈ chartHensel C' a} {π' : ChartPt C' a}

/-- **The extension of a flow point** at `y` is the extension of `π'` at the flow of `y`: the map
`y ↦ ext π' (flow y)` is a local contraction of `H(C, a)`, as the flow is an isometry, and it
extends the flow point. -/
theorem extendToHensel_flowPt (hC' : IsRegularLocalChart K C') (ha : IsGaussTuple K a fun _ => 1)
    (hπ' : IsCentredPt (ptTuple hC' a) π') (y : chartHenselSubring C a)
    (z : chartHenselSubring C' a) (hz : (z : Ω) = Φ.flow b y) :
    extendToHensel (flowPt Φ b hg π') y = extendToHensel π' z := by
  obtain ⟨hβ, -⟩ := extendToHensel_spec
    (IsCentredPt.existsUnique_extend_chartHensel hC' ha (fun i => (ha.absVal_eq i).le) hπ').exists
  let σ : chartHenselSubring C a →+* Ω := (extendToHensel π').comp
    ((((Φ.flow b : Ω ≃+* Ω) : Ω →+* Ω).comp (chartHenselSubring C a).subtype).codRestrict
      (chartHenselSubring C' a) fun x => flow_mem_chartHenselSubring_of_mem Φ b hg x.2)
  have hσ : IsLocalContraction σ := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · exact hβ.1 ⟨Φ.flow b x, flow_mem_chartHenselSubring_of_mem Φ b hg x.2⟩
    · exact hβ.2 ⟨Φ.flow b x, flow_mem_chartHenselSubring_of_mem Φ b hg x.2⟩
        ((Φ.isIsometric_flow b x).trans_lt hx)
  have e := extendToHensel_eq (flowPt Φ b hg π') σ hσ fun f =>
    (flowPt_apply (Φ := Φ) (b := b) (hg := hg) hC' ha hπ' f).symm
  have e1 : extendToHensel (flowPt Φ b hg π') y =
      extendToHensel π' ⟨Φ.flow b y, flow_mem_chartHenselSubring_of_mem Φ b hg y.2⟩ :=
    RingHom.congr_fun e y
  rw [e1]
  exact congrArg (extendToHensel π') (Subtype.ext hz.symm)

/-- The lifts of `P.Θ` (`b`) and of `P.Θi` (`!b`) lift inverse actions. -/
theorem PushAxioms.isInverseAction_ite {p n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a}
    (P : PushAxioms p K a FF) (b : Bool) :
    IsInverseAction (if b then P.Θ else P.Θi) (if !b then P.Θ else P.Θi) := by
  cases b
  · show IsInverseAction P.Θi P.Θ
    exact fun Q s hQ hs => ⟨(P.inv Q s hQ hs).2, (P.inv Q s hQ hs).1⟩
  · exact P.inv

namespace LevelData

variable {p : ℕ} {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {P : PushAxioms p K a FF}
  {C₁ : Chart k κ} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  (L : LevelData p K a FF P C₁ ℓA)

variable {ha : IsGaussTuple K a fun _ => 1} {s : Fin P.e → HahnSeries ℝ κ} {π : ChartPt C₁ a}

/-- **The moves of `P.Θ` and `P.Θi` are inverse on level `2`.** Read at level `2`, the second
move is the lift `T 0 (!b)` at the point that the first move gives on `D 1`, and that point is
`T 1 b` at the base `Q` of the first move. Given `ν 0 = r ν 1` with `r` in the ring of `D 2`, the
inverse lifts compose to `Q` on the ring of `D 0`, and `Q` is the point itself there. -/
theorem mΘ_inv (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : IsFunctionFieldIn K)
    (hr : ∃ r : chartSub K (L.D 2), (L.ν 0 : K) = (r : K) * (L.ν 1 : K))
    (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((L.ν m : K) : Ω) ≤ 1) (h : π ∈ L.Lev a 2)
    (b : Bool) : L.mΘ ha (!b) s (L.mΘ ha b s π) = π := by
  have h' : π ∈ L.Lev a (1 + 1) := h
  obtain ⟨r, hr⟩ := hr
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin P.e → Ω, IsGaussTuple K s₀ 1 := by
    obtain ⟨ω, hω⟩ := exists_isGaussTuple h0 h1 (trdeg_lt_aleph0_of_fg hK.1).le
      (fun _ : Fin P.e => 1) fun _ => one_pos
    exact ⟨_, hω⟩
  have hπ := L.isCentredPt_lift a h'
  have hs1 := hs 1 (by omega)
  have hs0 := hs 0 (by omega)
  have hM := isCentredPt_movedPt (L.mono 1).toIsRegularLocalChart
    (L.mono (1 + 1)).toIsRegularLocalChart ha (L.hT 1 b) hπ hs1
  have hMf := movedPt_chartPtIncl (L.mono 1).toIsRegularLocalChart
    (L.mono (1 + 1)).toIsRegularLocalChart ha (L.hT 1 b) hπ hs1
  obtain ⟨-, -, hQ, hQC, -⟩ := movedHom_spec (L.mono 1).toIsRegularLocalChart
    (L.mono (1 + 1)).toIsRegularLocalChart ha (L.hT 1 b) hπ hs1
  have hlev : restrictChartPt (movedPt (L.mono 1).toIsRegularLocalChart ha (L.T 1 b) (L.ν 1)
      (L.lift a h') s) (L.dom 1).ring_le ∈ L.Lev a (0 + 1) := ⟨_, hM, rfl⟩
  rw [L.mΘ_eq_restrict h0 h1 hK hs (m := 1) (by omega) h' b,
    L.mΘ_eq_restrict h0 h1 hK hs (m := 0) (by omega) hlev (!b), L.lift_restrict a hlev]
  refine L.pt_ext (fun f => ?_) fun j => ?_
  · have hTT := IsActionLift.apply_inverse (L.mono (1 + 1)).toIsRegularLocalChart hs₀ (L.hT 1 b)
      (L.hT 0 (!b)) (P.isInverseAction_ite b) hr (chartSubIncl K (L.dom 0).ring_le f) hQ
      (s := s) fun i => by
        rw [hQC]
        exact MvPolynomial.eval₂Hom_X' _ _ i
    refine (movedPt_chartPtIncl (L.mono 0).toIsRegularLocalChart
      (L.mono (0 + 1)).toIsRegularLocalChart ha (L.hT 0 (!b)) hM hs0
      (chartSubIncl K (L.dom 0).ring_le f)).trans ?_
    rw [movedBase_eq (L.mono (0 + 1)).toIsRegularLocalChart ha hM]
    refine Eq.trans ?_ (hTT.trans ?_)
    · refine congrArg (fun q => L.T 0 (!b) q (chartSubIncl K (L.dom 0).ring_le f))
        (MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_)
      · simp only [extendPt, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        exact hMf c
      · simp only [extendPt, MvPolynomial.eval₂Hom_X']
        exact congrArg (· * s i) (hMf (L.ν 0))
    · rw [hQC]
      exact congrArg (fun q : ChartPt C₁ a => q (chartPtIncl K C₁ a f)) (L.restrict_lift a h')
  · exact ((movedPt_aPt (L.mono 0).toIsRegularLocalChart (L.mono (0 + 1)).toIsRegularLocalChart
      ha (L.hT 0 (!b)) hM hs0 j).trans (movedPt_aPt (L.mono 1).toIsRegularLocalChart
        (L.mono (1 + 1)).toIsRegularLocalChart ha (L.hT 1 b) hπ hs1 j)).trans
      (congrArg (fun q : ChartPt C₁ a => q (aPt C₁ a j)) (L.restrict_lift a h'))

/-- **The two flows of a family are inverse on level `2`.** Read at level `2`, the second flow
point at `f` is the extension of the first flow point at the flow `!b` of `f`, which is the
extension of the lift at the flow `b` of that, that is at `f`. -/
theorem mφ_inv (ha : IsGaussTuple K a fun _ => 1) (h : π ∈ L.Lev a 2) (t : Fin n) (b : Bool) :
    L.mφ t (!b) (L.mφ t b π) = π := by
  have h' : π ∈ L.Lev a (1 + 1) := h
  have hπ := L.isCentredPt_lift a h'
  have hΦ := isCentredPt_flowPt (hg := L.g_step 1 t b) (L.mono 1).toIsRegularLocalChart
    (L.mono (1 + 1)).toIsRegularLocalChart (L.dom_succ 1) ha hπ (L.u_step 1 t b)
  have hlev : restrictChartPt (flowPt (FF t) b (L.g_step 1 t b) (L.lift a h'))
      (L.dom 1).ring_le ∈ L.Lev a (0 + 1) := ⟨_, hΦ, rfl⟩
  rw [L.mφ_eq_restrict ha (m := 1) (by omega) h' t b,
    L.mφ_eq_restrict ha (m := 0) (by omega) hlev t (!b), L.lift_restrict a hlev]
  have hβ := extendToHensel_spec (IsCentredPt.existsUnique_extend_chartHensel
    (L.mono (1 + 1)).toIsRegularLocalChart ha (fun i => (ha.absVal_eq i).le) hπ).exists
  refine AlgHom.ext fun f => ?_
  rw [restrictChartPt_apply, flowPt_apply (L.mono (0 + 1)).toIsRegularLocalChart ha hΦ]
  refine (extendToHensel_flowPt (L.mono (1 + 1)).toIsRegularLocalChart ha hπ _
    (inclHens (L.D (1 + 1)) a ⟨f, productChart_ring_le (L.dom (1 + 1)).ring_le a f.2⟩) ?_).trans ?_
  · exact (flow_flow_not (FF t) b f).symm
  · exact (hβ.2 _).trans (congrArg (fun q : ChartPt C₁ a => q f) (L.restrict_lift a h'))

end LevelData

end Singularity.Charts.Tower
