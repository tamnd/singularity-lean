/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.CloseWords
import Singularity.Charts.Tower.LevelTop
import Singularity.Charts.Tower.LiftAction

/-!
# The words of the closeness clauses at a point and on the levels

The words `Tower.addWord` and `Tower.comWord` are read in two places. At a point of `K` they are
the additivity and commutation defects of the actions. On the product chart of `C₁` they are the
differences of the moved points of a level datum, read at the level `2` lift.

* `Tower.addWord_restrictPt`, `Tower.comWord_restrictPt`: the words at a point of `K`.
* `Tower.LevelData.mΘ_mΘ_sub_eq_addWord`, `Tower.LevelData.mΘ_mA_sub_eq_comWord`: the words on
  the levels.

This is part of the R1 route for Statement C (issue #1435).
-/

open Cardinal

universe u

namespace Singularity.Charts.Tower

open Monomialization Letter HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {D₀ D₁ D₂ : Chart k κ} {e e₀ e₁ : ℕ}

local notation "Ω" => HahnSeries ℝ κ

namespace IsActionLift

variable {ℓ : HenselianPointAction K e} {C C' : Chart k κ} {ν : chartSub K C'}
  {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) → chartSub K C →+* HahnSeries ℝ κ}

/-- The unit of the lift at a monomial `m` of `C`, chosen from the unit clause. -/
noncomputable def unitFn (h : IsActionLift K ℓ C C' ν T) (m : chartSub K C)
    (hm : IsMonomial C ((m : K) : Ω)) : (MvPolynomial (Fin e) (chartSub K C') →+* Ω) → Ω :=
  (h.unit m hm).choose

theorem unitFn_spec (h : IsActionLift K ℓ C C' ν T) (m : chartSub K C)
    (hm : IsMonomial C ((m : K) : Ω)) :
    IsHenselFun (ballCIdeal (chartSub K C') e) (h.unitFn m hm) 1 ∧
      ∀ π, IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π →
        T π m = π (MvPolynomial.C (chartSubIncl K h.ring_le m)) * h.unitFn m hm π :=
  (h.unit m hm).choose_spec

end IsActionLift

private theorem extendPt_C {R : Type*} [CommRing R] (β : R →+* Ω) {m : ℕ} (x : Fin m → Ω)
    (r : R) : extendPt β x (MvPolynomial.C r) = β r :=
  MvPolynomial.eval₂Hom_C β x r

section KSide

variable {ℓ₀ ℓ₁ : HenselianPointAction K e} {ℓA₀ ℓA₁ : HenselianPointAction K 1}
  {μ₀ μA₀ : chartSub K D₁} {μ₁ μA₁ : chartSub K D₂}
  {T₀ : (MvPolynomial (Fin e) (chartSub K D₁) →+* HahnSeries ℝ κ) →
    chartSub K D₀ →+* HahnSeries ℝ κ}
  {T₁ : (MvPolynomial (Fin e) (chartSub K D₂) →+* HahnSeries ℝ κ) →
    chartSub K D₁ →+* HahnSeries ℝ κ}
  {TA₀ : (MvPolynomial (Fin 1) (chartSub K D₁) →+* HahnSeries ℝ κ) →
    chartSub K D₀ →+* HahnSeries ℝ κ}
  {TA₁ : (MvPolynomial (Fin 1) (chartSub K D₂) →+* HahnSeries ℝ κ) →
    chartSub K D₁ →+* HahnSeries ℝ κ}

/-- **Two moves at a point of `K`** are the two actions: the act clause of `T₁` at `P`, then the
unit clause at `μ₀`, then the act clause of `T₀` at `ℓ₁.act P x₁`. -/
theorem twoMove_restrictPt {ℓ₀ : HenselianPointAction K e₀} {ℓ₁ : HenselianPointAction K e₁}
    {T₀ : (MvPolynomial (Fin e₀) (chartSub K D₁) →+* Ω) → chartSub K D₀ →+* Ω}
    {T₁ : (MvPolynomial (Fin e₁) (chartSub K D₂) →+* Ω) → chartSub K D₁ →+* Ω}
    (h₀ : IsActionLift K ℓ₀ D₀ D₁ μ₀ T₀) (h₁ : IsActionLift K ℓ₁ D₁ D₂ μ₁ T₁)
    (hD₂ : IsRegularLocalChart K D₂) (P : K →ₐ[k] Ω) (hP : IsPt P) {x₁ : Fin e₁ → Ω}
    {x₂ : Fin e₀ → Ω} (hx₁ : ∀ l, absVal (x₁ l) ≤ 1) (hx₂ : ∀ l, absVal (x₂ l) ≤ 1)
    (f : chartSub K D₀) :
    twoMove T₀ T₁ (h₁.unitFn μ₀ h₀.mono) (restrictPt P D₂) (fun l => P (μ₁ : K) * x₁ l)
      (fun l => P (μ₀ : K) * x₂ l) f = ℓ₀.act (ℓ₁.act P x₁) x₂ (f : K) := by
  have hT : T₁ (extendPt (restrictPt P D₂) fun l => P (μ₁ : K) * x₁ l) =
      restrictPt (ℓ₁.act P x₁) D₁ := RingHom.ext (h₁.act P x₁ hP hx₁)
  have hY := (h₁.unitFn_spec μ₀ h₀.mono).2 _ (isAdmissiblePoint_extendPt (ν := μ₁) hD₂ hP hx₁)
  rw [hT, extendPt_C] at hY
  rw [twoMove, hT, ← h₀.act _ x₂ (ℓ₁.isPt_act hP hx₁) hx₂ f]
  rw [restrictPt_apply, restrictPt_apply, coe_chartSubIncl] at hY
  refine congrArg (fun x => T₀ (extendPt _ x) f) (funext fun l => ?_)
  rw [hY]
  ring

/-- **The `close_add` word at a point of `K`** is the additivity defect of `ℓ₀` after `ℓ₁`. -/
theorem addWord_restrictPt (h₀ : IsActionLift K ℓ₀ D₀ D₁ μ₀ T₀)
    (h₁ : IsActionLift K ℓ₁ D₁ D₂ μ₁ T₁) (hD₂ : IsRegularLocalChart K D₂) (P : K →ₐ[k] Ω)
    (hP : IsPt P) {s s' : Fin e → Ω} (hs : ∀ l, absVal (s l) ≤ 1) (hs' : ∀ l, absVal (s' l) ≤ 1)
    (f : chartSub K D₀) :
    addWord T₀ T₁ (h₁.unitFn μ₀ h₀.mono) h₁.ring_le f (restrictPt P D₂) (P (μ₁ : K))
      (P (μ₀ : K)) (Fin.append s s') =
      ℓ₀.act (ℓ₁.act P s) s' (f : K) - ℓ₀.act P (s + s') (f : K) := by
  simp only [addWord, Fin.append_left, Fin.append_right]
  rw [twoMove_restrictPt h₀ h₁ hD₂ P hP hs hs' f]
  exact congrArg (_ - ·) (h₀.act P (s + s') hP
    (fun l => (Valuation.map_add _ _ _).trans (max_le (hs l) (hs' l))) f)

/-- **The `close_A` word at a point of `K`** is the commutation defect of `ℓ₀` and `ℓA`. -/
theorem comWord_restrictPt (h₀ : IsActionLift K ℓ₀ D₀ D₁ μ₀ T₀)
    (h₁ : IsActionLift K ℓ₁ D₁ D₂ μ₁ T₁) (hA₀ : IsActionLift K ℓA₀ D₀ D₁ μA₀ TA₀)
    (hA₁ : IsActionLift K ℓA₁ D₁ D₂ μA₁ TA₁) (hD₂ : IsRegularLocalChart K D₂) (P : K →ₐ[k] Ω)
    (hP : IsPt P) {s : Fin e → Ω} {c : Ω} (hs : ∀ l, absVal (s l) ≤ 1) (hc : absVal c ≤ 1)
    (f : chartSub K D₀) :
    comWord T₀ T₁ TA₀ TA₁ (h₁.unitFn μA₀ hA₀.mono) (hA₁.unitFn μ₀ h₀.mono) f (restrictPt P D₂)
      (P (μA₁ : K)) (P (μ₀ : K)) (P (μ₁ : K)) (P (μA₀ : K)) (Fin.snoc (α := fun _ => Ω) s c) =
      ℓ₀.act (ℓA₁.act P ![c]) s (f : K) - ℓA₀.act (ℓ₁.act P s) ![c] (f : K) := by
  have hc' : ∀ l : Fin 1, absVal (![c] l) ≤ 1 := fun l => by simpa using hc
  have e₁ := twoMove_restrictPt h₀ hA₁ hD₂ P hP hc' hs f
  have e₂ := twoMove_restrictPt hA₀ h₁ hD₂ P hP hs hc' f
  simp only [Matrix.cons_val_fin_one] at e₁ e₂
  simp only [comWord, Fin.snoc_last, Fin.snoc_castSucc]
  rw [e₁, e₂]

end KSide

namespace LevelData

variable {p : ℕ} {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {P : PushAxioms p K a FF}
  {C₁ : Chart k κ} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  (L : LevelData p K a FF P C₁ ℓA) {ha : IsGaussTuple K a fun _ => 1} {π : ChartPt C₁ a}

/-- The base point of the words: the level `2` lift of `π`, read on the ring of `D 2`. -/
noncomputable abbrev wordBase (h : π ∈ L.Lev a 2) : chartSub K (L.D 2) →+* Ω :=
  (L.lift a h : _ →+* Ω).comp (chartPtIncl K (L.D 2) a)

/-- **Two moves read at levels `1` and `0`** are `twoMove` at the level `2` lift. -/
theorem moveAt_moveAt_eq_twoMove (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : IsFunctionFieldIn K) {ℓ₀ : HenselianPointAction K e₀}
    {ℓ₁ : HenselianPointAction K e₁}
    {T₀ : ∀ m, (MvPolynomial (Fin e₀) (chartSub K (L.D (m + 1))) →+* Ω) → chartSub K (L.D m) →+* Ω}
    {T₁ : ∀ m, (MvPolynomial (Fin e₁) (chartSub K (L.D (m + 1))) →+* Ω) → chartSub K (L.D m) →+* Ω}
    {ν₀ ν₁ : ∀ m, chartSub K (L.D (m + 1))}
    (hT₀ : ∀ m, IsActionLift K ℓ₀ (L.D m) (L.D (m + 1)) (ν₀ m) (T₀ m))
    (hT₁ : ∀ m, IsActionLift K ℓ₁ (L.D m) (L.D (m + 1)) (ν₁ m) (T₁ m))
    {x₁ : Fin e₁ → Ω} {x₂ : Fin e₀ → Ω}
    (hx₁ : ∀ m < 7, ∀ i, absVal (x₁ i) * absVal ((ν₁ m : K) : Ω) ≤ 1)
    (hx₂ : ∀ m < 7, ∀ i, absVal (x₂ i) * absVal ((ν₀ m : K) : Ω) ≤ 1) (h : π ∈ L.Lev a 2)
    (f : chartSub K C₁) :
    L.moveAt ha T₀ ν₀ x₂ (L.moveAt ha T₁ ν₁ x₁ π) (chartPtIncl K C₁ a f) =
      twoMove (T₀ 0) (T₁ 1) ((hT₁ 1).unitFn (ν₀ 0) (hT₀ 0).mono) (L.wordBase h)
        (fun l => L.wordBase h (ν₁ 1) * x₁ l)
        (fun l => L.wordBase h (chartSubIncl K (hT₁ 1).ring_le (ν₀ 0)) * x₂ l)
        (chartSubIncl K (L.dom 0).ring_le f) := by
  have hc := L.isCentredPt_lift a h
  have hm := (L.mono 1).toIsRegularLocalChart
  have hm' := (L.mono 2).toIsRegularLocalChart
  set M := movedPt hm ha (T₁ 1) (ν₁ 1) (L.lift a h) x₁ with hM
  have hM1 : restrictChartPt M (L.dom 1).ring_le ∈ L.Lev a 1 :=
    ⟨M, isCentredPt_movedPt hm hm' ha (hT₁ 1) hc (hx₁ 1 (by norm_num)), rfl⟩
  have hπ₁ := (movedHom_spec hm hm' ha (hT₁ 1) hc (hx₁ 1 (by norm_num))).2.2.1
  rw [movedBase_eq hm' ha hc] at hπ₁
  have hMc : (M : _ →+* Ω).comp (chartPtIncl K (L.D 1) a) =
      T₁ 1 (extendPt (L.wordBase h) fun l => L.wordBase h (ν₁ 1) * x₁ l) :=
    RingHom.ext fun g => (movedPt_chartPtIncl hm hm' ha (hT₁ 1) hc (hx₁ 1 (by norm_num)) g).trans
      (by rw [movedBase_eq hm' ha hc]; rfl)
  have hY : M (chartPtIncl K (L.D 1) a (ν₀ 0)) = _ :=
    (RingHom.congr_fun hMc (ν₀ 0)).trans (((hT₁ 1).unitFn_spec (ν₀ 0) (hT₀ 0).mono).2 _ hπ₁)
  rw [L.moveAt_eq h0 h1 hK hT₁ hx₁ (m := 1) (by norm_num) h, ← hM,
    L.moveAt_eq h0 h1 hK hT₀ hx₂ (m := 0) (by norm_num) hM1, restrictChartPt_chartPtIncl,
    movedPt_chartPtIncl (L.mono 0).toIsRegularLocalChart hm ha (hT₀ 0) (L.isCentredPt_lift a hM1)
      (hx₂ 0 (by norm_num)), movedBase_eq hm ha (L.isCentredPt_lift a hM1), L.lift_restrict a hM1,
    hMc, hY, extendPt_C, twoMove]
  exact congrArg (fun x => T₀ 0 (extendPt _ x) _) (funext fun l => by ring)

variable {s s' : Fin P.e → HahnSeries ℝ κ}

/-- **The `close_add` difference is the word** at the level `2` lift. -/
theorem mΘ_mΘ_sub_eq_addWord (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : IsFunctionFieldIn K) (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((L.ν m : K) : Ω) ≤ 1)
    (hs' : ∀ m < 7, ∀ i, absVal (s' i) * absVal ((L.ν m : K) : Ω) ≤ 1) (h : π ∈ L.Lev a 2)
    (f : chartSub K C₁) :
    L.mΘ ha true s' (L.mΘ ha true s π) (chartPtIncl K C₁ a f) -
        L.mΘ ha true (s + s') π (chartPtIncl K C₁ a f) =
      addWord (L.T 0 true) (L.T 1 true) ((L.hT 1 true).unitFn (L.ν 0) (L.hT 0 true).mono)
        (L.hT 1 true).ring_le (chartSubIncl K (L.dom 0).ring_le f) (L.wordBase h)
        (L.wordBase h (L.ν 1)) (L.wordBase h (chartSubIncl K (L.hT 1 true).ring_le (L.ν 0)))
        (Fin.append s s') := by
  have h₁ : π ∈ L.Lev a 1 := L.lev_anti a (by norm_num) h
  have hss : ∀ m < 7, ∀ i, absVal ((s + s') i) * absVal ((L.ν m : K) : Ω) ≤ 1 := fun m hm i =>
    (mul_le_mul_of_nonneg_right (Valuation.map_add _ _ _) zero_le).trans <|
      (max_mul_of_nonneg _ _ zero_le).le.trans (max_le (hs m hm i) (hs' m hm i))
  have hc := L.isCentredPt_lift a h₁
  simp only [mΘ, addWord, Fin.append_left, Fin.append_right]
  rw [L.moveAt_moveAt_eq_twoMove h0 h1 hK (fun m => L.hT m true) (fun m => L.hT m true) hs hs' h,
    L.moveAt_eq h0 h1 hK (fun m => L.hT m true) hss (m := 0) (by norm_num) h₁,
    restrictChartPt_chartPtIncl, movedPt_chartPtIncl (L.mono 0).toIsRegularLocalChart
      (L.mono 1).toIsRegularLocalChart ha (L.hT 0 true) hc (hss 0 (by norm_num)),
    movedBase_eq (L.mono 1).toIsRegularLocalChart ha hc,
    ← L.restrict_lift_of_lt a (by norm_num : 1 < 2) h h₁]
  rfl

/-- **The `close_A` difference is the word** at the level `2` lift. -/
theorem mΘ_mA_sub_eq_comWord (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    (hK : IsFunctionFieldIn K) (hs : ∀ m < 7, ∀ i, absVal (s i) * absVal ((L.ν m : K) : Ω) ≤ 1)
    {c : Ω} (hc : ∀ m < 7, absVal c * absVal ((L.νA m : K) : Ω) ≤ 1) (i : Fin nA)
    (h : π ∈ L.Lev a 2) (f : chartSub K C₁) :
    L.mΘ ha true s (L.mA ha i c π) (chartPtIncl K C₁ a f) -
        L.mA ha i c (L.mΘ ha true s π) (chartPtIncl K C₁ a f) =
      comWord (L.T 0 true) (L.T 1 true) (L.TA 0 i) (L.TA 1 i)
        ((L.hT 1 true).unitFn (L.νA 0) (L.hTA 0 i).mono)
        ((L.hTA 1 i).unitFn (L.ν 0) (L.hT 0 true).mono) (chartSubIncl K (L.dom 0).ring_le f)
        (L.wordBase h) (L.wordBase h (L.νA 1))
        (L.wordBase h (chartSubIncl K (L.hTA 1 i).ring_le (L.ν 0))) (L.wordBase h (L.ν 1))
        (L.wordBase h (chartSubIncl K (L.hT 1 true).ring_le (L.νA 0)))
        (Fin.snoc (α := fun _ => Ω) s c) := by
  have hc' : ∀ m < 7, ∀ _ : Fin 1, absVal c * absVal ((L.νA m : K) : Ω) ≤ 1 :=
    fun m hm _ => hc m hm
  simp only [mΘ, mA, comWord, Fin.snoc_last, Fin.snoc_castSucc]
  rw [L.moveAt_moveAt_eq_twoMove h0 h1 hK (fun m => L.hT m true) (fun m => L.hTA m i) hc' hs h,
    L.moveAt_moveAt_eq_twoMove h0 h1 hK (fun m => L.hTA m i) (fun m => L.hT m true) hs hc' h]

end LevelData

end Singularity.Charts.Tower
