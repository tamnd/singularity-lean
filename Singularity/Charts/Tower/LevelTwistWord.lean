/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LevelInv
import Singularity.Charts.Letter.TwistWordHensel

/-!
# The twist word of the level moves

Over level data on a chart `C₁`, the flow points and the moved points of the steps
`D m → D (m + 1)` have chosen extensions to the Hensel rings `H(D m, a)`. These extensions are the
flow stages and the Θ stages of the twist words. This file proves three things. The pushed twist
relation, read at the level lifts, gives the `psi_def` field of the chart tower at `C₂ := D 7`.
Four consecutive steps, read from a centred point of `D (m + 4)`, extend to a twist word.

## Main definitions

* `Tower.LevelData.levelPsi`: the pushed twist relation at a point of level `6`.

## Main results

* `Tower.extendToHensel_flowPt_eq_flowStage`, `Tower.extendToHensel_movedPt`: the chosen
  extensions of the flow point and of the moved point are the flow stage and the Θ stage.
* `Tower.LevelData.psi_def_of_levels`: the `psi_def` field at `D 7`.
* `Tower.LevelData.levelWord_eq_twistWord`: four steps extend to a twist word.

The proofs use `Tower.isCentredPt_flowPt`, `Tower.flowPt_apply`, `Tower.extendToHensel_flowPt`,
`Tower.flow_mem_chartHenselSubring_of_mem`, `Tower.movedHom_spec`, `Tower.movedPt_apply`,
`Tower.movedPt_chartPtIncl`, `Tower.isCentredPt_movedPt`, `Tower.extendToHensel_eq`,
`Tower.extendToHensel_spec`, `Charts.IsBallPoint.existsUnique_extend_chartHensel` and the level
lemmas of `Tower.LevelChain`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Monomialization Letter HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

local notation "Ω" => HahnSeries ℝ κ

/-- The chosen extension of the flow point is the flow stage at the chosen extension of `π'`: the
flow stage of a local contraction along an isometry is one. -/
theorem extendToHensel_flowPt_eq_flowStage {C C' : Chart k κ} (hC' : IsRegularLocalChart K C')
    (ha : IsGaussTuple K a fun _ => 1) {Φ : Bridge.IsometricFamily K a} {b : Bool}
    {hg : ∀ f ∈ C.ring, Φ.flow b f ∈ chartHensel C' a} {π' : ChartPt C' a}
    (hπ' : IsCentredPt (ptTuple hC' a) π') :
    extendToHensel (flowPt Φ b hg π') = flowStage (Φ.flow b)
      (fun _ hx => flow_mem_chartHenselSubring_of_mem Φ b hg hx) (extendToHensel π') :=
  RingHom.ext fun y => extendToHensel_flowPt hC' ha hπ' y
    ⟨Φ.flow b y, flow_mem_chartHenselSubring_of_mem Φ b hg y.2⟩ rfl

/-- The chosen extension of the moved point is the Θ stage at the chosen extension of `π'` and the
input `π'(ν) · s`. -/
theorem extendToHensel_movedPt {C C' : Chart k κ} {e : ℕ} {ℓ : HenselianPointAction K e}
    {ν : chartSub K C'} {π' : ChartPt C' a}
    {T : (MvPolynomial (Fin e) (chartSub K C') →+* Ω) → chartSub K C →+* Ω} {s : Fin e → Ω}
    (hC : IsRegularLocalChart K C) (hC' : IsRegularLocalChart K C')
    (ha : IsGaussTuple K a fun _ => 1) (h : IsActionLift K ℓ C C' ν T)
    (hπ' : IsCentredPt (ptTuple hC' a) π')
    (hs : ∀ i, absVal (s i) * absVal ((ν : K) : Ω) ≤ 1) :
    extendToHensel (movedPt hC ha T ν π' s) =
      thetaStage (fun _ hf => hC.model.localRing_subset hf) ha T (extendToHensel π')
        fun i => π' (chartPtIncl K C' a ν) * s i :=
  extendToHensel_eq _ _ (movedHom_spec hC hC' ha h hπ' hs).2.1 fun f =>
    (movedPt_apply hC hC' ha h hπ' hs f).symm

namespace LevelData

variable {p n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {P : PushAxioms p K a FF}
  {C₁ : Chart k κ} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  (L : LevelData p K a FF P C₁ ℓA) {D : ℕ}

/-- **The pushed twist relation** of the family `t` at a point `π` of the product chart of `C₁`:
`π` lies on level `6`, and `(s, s')` is a zero of the twist system of `t` read at the lift of `π`
to `D 6`. -/
def levelPsi (c : Fin n → Fin P.e → Fin P.e ⊕ Fin P.e → Fin (D + 1) → Ω)
    (hc6 : ∀ t i j d, c t i j d ∈ (productChart (L.D 6) a).ring) (t : Fin n)
    (π : ChartPt C₁ a) (s s' : Fin P.e → Ω) : Prop :=
  ∃ h : π ∈ L.Lev a 6, ∀ i, MvPolynomial.eval (Sum.elim s s')
    (twistPoly p (fun i j d => L.lift a h ⟨c t i j d, hc6 t i j d⟩) i) = 0

/-- **The `psi_def` field at `C₂ := D 7`.** The restriction of a centred point `π` of `D 7` lies
on level `6` with lift the restriction of `π`. Its flow move in the direction `false` lies on
level `6` with lift the flow point of `π`, at the working level `6`. Both read the coefficients as
`φ` does. -/
theorem psi_def_of_levels (ha : IsGaussTuple K a fun _ => 1)
    (c : Fin n → Fin P.e → Fin P.e ⊕ Fin P.e → Fin (D + 1) → Ω)
    (hc6 : ∀ t i j d, c t i j d ∈ (productChart (L.D 6) a).ring)
    (hle : C₁.ring ≤ (L.D 7).ring) :
    ∀ π : ChartPt (L.D 7) a, IsCentredPt (ptTuple (L.mono 7).toIsRegularLocalChart a) π →
    ∀ φ : Ω → Ω, (∀ f : chartHenselSubring (L.D 7) a, φ f = extendToHensel π f) → ∀ t s s',
      ((∀ i, MvPolynomial.eval (Sum.elim s s') (twistPoly p (fun i j d => φ (c t i j d)) i) = 0) →
        L.levelPsi c hc6 t (restrictChartPt π hle) s s') ∧
      ((∀ i, MvPolynomial.eval (Sum.elim s s')
          (twistPoly p (fun i j d => φ ((FF t).flow false (c t i j d))) i) = 0) →
        L.levelPsi c hc6 t (L.mφ t false (restrictChartPt π hle)) s s') := by
  intro π hπ φ hφ t s s'
  have hπ7 := extendToHensel_spec (IsCentredPt.existsUnique_extend_chartHensel
    (L.mono 7).toIsRegularLocalChart ha (fun i => (ha.absVal_eq i).le) hπ).exists
  have h7 : restrictChartPt π hle ∈ L.Lev a 7 := ⟨π, hπ, rfl⟩
  constructor
  · intro hz
    have h6 : restrictChartPt π hle ∈ L.Lev a 6 := L.lev_succ_subset a 6 h7
    have hl : L.lift a h6 = restrictChartPt π (L.dom_succ 6).ring_le :=
      L.lift_unique a (L.isCentredPt_lift a h6) ((L.restrict_lift a h6).trans
        (restrictChartPt_restrictChartPt π _ _ hle).symm)
    have hc : (fun i j d => L.lift a h6 ⟨c t i j d, hc6 t i j d⟩) =
        fun i j d => φ (c t i j d) := by
      funext i j d
      rw [hl, restrictChartPt_apply, ← hπ7.2]
      exact (hφ _).symm
    exact ⟨h6, fun i => by rw [hc]; exact hz i⟩
  · intro hz
    have hw : L.wl (restrictChartPt π hle) = 6 := by
      have h1 := L.le_topLev a (M := 7) le_rfl h7
      have h2 := L.topLev_le a 7 (restrictChartPt π hle)
      show L.topLev a 7 _ - 1 = 6
      omega
    have key : ∀ m, L.wl (restrictChartPt π hle) = m →
        ∀ h : restrictChartPt π hle ∈ L.Lev a (m + 1), L.mφ t false (restrictChartPt π hle) =
          restrictChartPt (flowPt (FF t) false (L.g_step m t false) (L.lift a h))
            (L.dom m).ring_le := by
      rintro m rfl h
      rw [mφ, dite_eq_left h]
    have e : L.mφ t false (restrictChartPt π hle) =
        restrictChartPt (flowPt (FF t) false (L.g_step 6 t false) π) (L.dom 6).ring_le := by
      rw [key 6 hw h7, L.lift_restrict a h7]
    have h6 : L.mφ t false (restrictChartPt π hle) ∈ L.Lev a 6 :=
      ⟨_, isCentredPt_flowPt (L.mono 6).toIsRegularLocalChart (L.mono 7).toIsRegularLocalChart
        (L.dom_succ 6) ha hπ (L.u_step 6 t false), e.symm⟩
    have hl : L.lift a h6 = flowPt (FF t) false (L.g_step 6 t false) π :=
      L.lift_unique a (L.isCentredPt_lift a h6) ((L.restrict_lift a h6).trans e)
    have hc : (fun i j d => L.lift a h6 ⟨c t i j d, hc6 t i j d⟩) =
        fun i j d => φ ((FF t).flow false (c t i j d)) := by
      funext i j d
      rw [hl, flowPt_apply (L.mono 7).toIsRegularLocalChart ha hπ]
      exact (hφ _).symm
    exact ⟨h6, fun i => by rw [hc]; exact hz i⟩

/-- **The level word is a twist word.** Over five consecutive charts `D m, …, D (m + 4)`, start at
a centred point `π₄` of `D (m + 4)` and take the flow point of `t` (`true`), the moved point of
`T (m + 2) true` at `s`, the flow point (`false`) and the moved point of `T m false` at `s'`. The
chosen extension of the last point is the twist word at `β := extendToHensel π₄` with
`G_t = flow true`, `T₁ = T (m + 2) true`, `G_f = flow false`, `T₃ = T m false`, the inputs
`x₁ = π₄(ν (m + 2)) · s`, `x₃ = π₄(ν m) · s'`, and the unit factors `u_t1`, `u_t3`, `u_f`, `y`
of the flows on `ν (m + 2)`, `ν m` and of `T (m + 2) true` on `ν m`. -/
theorem levelWord_eq_twistWord (ha : IsGaussTuple K a fun _ => 1) (m : ℕ) (t : Fin n)
    (hD₀ : ∀ x ∈ (L.D m).ring.toSubring, x ∈ K) (hD₂ : ∀ x ∈ (L.D (m + 2)).ring.toSubring, x ∈ K)
    (y : (MvPolynomial (Fin P.e) (chartSub K (L.D (m + 3))) →+* Ω) → Ω)
    (hy : ∀ Q, IsAdmissiblePoint (ballCIdeal (chartSub K (L.D (m + 3))) P.e) Q →
      L.T (m + 2) true Q (chartSubIncl K (L.dom_succ (m + 1)).ring_le (L.ν m)) =
        Q (MvPolynomial.C (chartSubIncl K (L.dom_lt (show m + 1 < m + 3 by omega)).ring_le
          (L.ν m))) * y Q)
    (ut₁ ut₃ : chartHenselSubring (L.D (m + 4)) a) (uf : chartHenselSubring (L.D (m + 2)) a)
    (hut₁ : (ut₁ : Ω) * ((L.ν (m + 2) : K) : Ω) = (FF t).flow true ((L.ν (m + 2) : K) : Ω))
    (hut₃ : (ut₃ : Ω) * ((L.ν m : K) : Ω) = (FF t).flow true ((L.ν m : K) : Ω))
    (huf : (uf : Ω) * ((L.ν m : K) : Ω) = (FF t).flow false ((L.ν m : K) : Ω))
    (π₄ : ChartPt (L.D (m + 4)) a)
    (hπ₄ : IsCentredPt (ptTuple (L.mono (m + 4)).toIsRegularLocalChart a) π₄)
    (s s' : Fin P.e → Ω)
    (hs : ∀ i, absVal (s i) * absVal ((L.ν (m + 2) : K) : Ω) ≤ 1)
    (hs' : ∀ i, absVal (s' i) * absVal ((L.ν m : K) : Ω) ≤ 1) :
    extendToHensel (movedPt (L.mono m).toIsRegularLocalChart ha (L.T m false) (L.ν m)
      (flowPt (FF t) false (L.g_step (m + 1) t false)
        (movedPt (L.mono (m + 2)).toIsRegularLocalChart ha (L.T (m + 2) true) (L.ν (m + 2))
          (flowPt (FF t) true (L.g_step (m + 3) t true) π₄) s)) s') =
      twistWord hD₀ hD₂ ha ((FF t).flow true)
        (fun _ hx => flow_mem_chartHenselSubring_of_mem (FF t) true (L.g_step (m + 3) t true) hx)
        (L.T (m + 2) true) ((FF t).flow false)
        (fun _ hx => flow_mem_chartHenselSubring_of_mem (FF t) false (L.g_step (m + 1) t false) hx)
        (L.T m false) y ut₁ ut₃ uf (extendToHensel π₄)
        (fun l => π₄ (chartPtIncl K (L.D (m + 4)) a
          (chartSubIncl K (L.dom_succ (m + 3)).ring_le (L.ν (m + 2)))) * s l)
        (fun l => π₄ (chartPtIncl K (L.D (m + 4)) a
          (chartSubIncl K (L.dom_lt (show m + 1 < m + 4 by omega)).ring_le (L.ν m))) * s' l) := by
  -- the value of a flow point on an element whose flow is a unit multiple of it
  have hv : ∀ (j : ℕ) (b : Bool) (π' : ChartPt (L.D (j + 1)) a),
      IsCentredPt (ptTuple (L.mono (j + 1)).toIsRegularLocalChart a) π' →
      ∀ (g : chartSub K (L.D j)) (u : chartHenselSubring (L.D (j + 1)) a),
      (u : Ω) * ((g : K) : Ω) = (FF t).flow b ((g : K) : Ω) →
      flowPt (FF t) b (L.g_step j t b) π' (chartPtIncl K (L.D j) a g) = extendToHensel π' u *
        π' (chartPtIncl K (L.D (j + 1)) a (chartSubIncl K (L.dom_succ j).ring_le g)) := by
    intro j b π' hπ' g u hu
    rw [flowPt_apply (L.mono (j + 1)).toIsRegularLocalChart ha hπ', ← (extendToHensel_spec
      (IsCentredPt.existsUnique_extend_chartHensel (L.mono (j + 1)).toIsRegularLocalChart ha
        (fun i => (ha.absVal_eq i).le) hπ').exists).2, ← map_mul]
    exact congrArg _ (Subtype.ext hu.symm)
  have hπ₃ := isCentredPt_flowPt (L.mono (m + 3)).toIsRegularLocalChart
    (L.mono (m + 4)).toIsRegularLocalChart (L.dom_succ (m + 3)) ha hπ₄ (L.u_step (m + 3) t true)
    (hg := L.g_step (m + 3) t true)
  have hπ₂ := isCentredPt_movedPt (L.mono (m + 2)).toIsRegularLocalChart
    (L.mono (m + 3)).toIsRegularLocalChart ha (L.hT (m + 2) true) hπ₃ hs
  have hπ₁ := isCentredPt_flowPt (L.mono (m + 1)).toIsRegularLocalChart
    (L.mono (m + 2)).toIsRegularLocalChart (L.dom_succ (m + 1)) ha hπ₂ (L.u_step (m + 1) t false)
    (hg := L.g_step (m + 1) t false)
  obtain ⟨-, -, hQ, hQC, -⟩ := movedHom_spec (L.mono (m + 2)).toIsRegularLocalChart
    (L.mono (m + 3)).toIsRegularLocalChart ha (L.hT (m + 2) true) hπ₃ hs
  have hm₂ := movedPt_chartPtIncl (L.mono (m + 2)).toIsRegularLocalChart
    (L.mono (m + 3)).toIsRegularLocalChart ha (L.hT (m + 2) true) hπ₃ hs
  have e₃ := extendToHensel_flowPt_eq_flowStage (L.mono (m + 4)).toIsRegularLocalChart ha hπ₄
    (hg := L.g_step (m + 3) t true)
  have e₂ := extendToHensel_movedPt (L.mono (m + 2)).toIsRegularLocalChart
    (L.mono (m + 3)).toIsRegularLocalChart ha (L.hT (m + 2) true) hπ₃ hs
  have e₁ := extendToHensel_flowPt_eq_flowStage (L.mono (m + 2)).toIsRegularLocalChart ha hπ₂
    (hg := L.g_step (m + 1) t false)
  have e₀ := extendToHensel_movedPt (L.mono m).toIsRegularLocalChart
    (L.mono (m + 1)).toIsRegularLocalChart ha (L.hT m false) hπ₁ hs'
  -- the inputs: `x₁` at `ν (m + 2)`, and the unit factor of `x₃` at `ν m`
  have hx₁ : flowPt (FF t) true (L.g_step (m + 3) t true) π₄
      (chartPtIncl K (L.D (m + 3)) a (L.ν (m + 2))) = extendToHensel π₄ ut₁ *
        π₄ (chartPtIncl K (L.D (m + 4)) a
          (chartSubIncl K (L.dom_succ (m + 3)).ring_le (L.ν (m + 2)))) :=
    hv (m + 3) true π₄ hπ₄ _ ut₁ hut₁
  have hx₃' : flowPt (FF t) true (L.g_step (m + 3) t true) π₄ (chartPtIncl K (L.D (m + 3)) a
      (chartSubIncl K (L.dom_lt (show m + 1 < m + 3 by omega)).ring_le (L.ν m))) =
        extendToHensel π₄ ut₃ * π₄ (chartPtIncl K (L.D (m + 4)) a
          (chartSubIncl K (L.dom_lt (show m + 1 < m + 4 by omega)).ring_le (L.ν m))) :=
    hv (m + 3) true π₄ hπ₄ _ ut₃ hut₃
  have hx₃ := hv (m + 1) false _ hπ₂ (L.ν m) uf huf
  rw [hm₂, hy _ hQ, hQC, hx₃', e₂] at hx₃
  simp only [movedBase, e₃, hx₁, mul_assoc] at hx₃
  rw [e₀, e₁, e₂, e₃]
  simp only [hx₁, mul_assoc]
  refine congrArg (thetaStage hD₀ ha (L.T m false) _) (funext fun l => ?_)
  dsimp only
  rw [hx₃]
  ring

end LevelData

end Singularity.Charts.Tower
