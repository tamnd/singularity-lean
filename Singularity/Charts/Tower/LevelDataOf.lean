/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LevelData

/-!
# The level data from steps

A step from `C` to `C'` bundles one `ν ∈ C'` with `|ν| < 1`, the lifts along `ν` of all the
letters and the flow clauses. Steps along a chain give level data with `νA = ν`. The first seven
charts are chosen one by one and the rest is a chain of steps over the seventh.

## Main definitions

* `Tower.StepData`: one step of the level data from `C` to `C'`.
* `Tower.spliceChart`, `Tower.spliceSteps`: seven charts followed by a chain, and its steps.
* `Tower.LevelData.ofSteps`: the level data of a sequence of steps.

## Main results

* `Tower.exists_stepTail`: a chain of steps over a monomial chart.
-/

universe u

namespace Singularity.Charts.Tower

open Monomialization Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

local notation "Ω" => HahnSeries ℝ κ

/-- A step from `C` to a monomial chart `C'` over it: `ν ∈ C'` with `|ν| < 1`, lifts along `ν`
of `P.Θ` (`true`), `P.Θi` (`false`) and the extra letters, and the flow clauses. -/
structure StepData (p : ℕ) (K : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) {n : ℕ} (FF : Fin n → Bridge.IsometricFamily K a)
    (P : PushAxioms p K a FF) {nA : ℕ} (ℓA : Fin nA → HenselianPointAction K 1)
    (C C' : Chart k κ) where
  mono : IsMonomialChart K C'
  dom : C'.Dominates C
  ν : chartSub K C'
  absVal_ν_lt_one : absVal ((ν : K) : Ω) < 1
  T : Bool → (MvPolynomial (Fin P.e) (chartSub K C') →+* Ω) → chartSub K C →+* Ω
  hT : ∀ b, IsActionLift K (if b then P.Θ else P.Θi) C C' ν (T b)
  TA : Fin nA → (MvPolynomial (Fin 1) (chartSub K C') →+* Ω) → chartSub K C →+* Ω
  hTA : ∀ i, IsActionLift K (ℓA i) C C' ν (TA i)
  g_step : ∀ t b, ∀ f ∈ C.ring, (FF t).flow b f ∈ chartHensel C' a
  u_step : ∀ t b i, ∃ u ∈ chartHensel C' a, u⁻¹ ∈ chartHensel C' a ∧
    (FF t).flow b (C.z i) = C.z i * u

variable {p n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {P : PushAxioms p K a FF}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}

/-- The charts `D 0, …, D 6` followed by the charts `Y 0, Y 1, …`. -/
def spliceChart (D Y : ℕ → Chart k κ) : ℕ → Chart k κ
  | m + 7 => Y m
  | m => D m

/-- The steps of `spliceChart D Y`: `E m` for `m < 6`, then `E₆` from `D 6` to `Y 0`, then the
steps `F m` of `Y`. -/
def spliceSteps {D Y : ℕ → Chart k κ} (E : ∀ m < 6, StepData p K a FF P ℓA (D m) (D (m + 1)))
    (E₆ : StepData p K a FF P ℓA (D 6) (Y 0)) (F : ∀ m, StepData p K a FF P ℓA (Y m) (Y (m + 1))) :
    ∀ m, StepData p K a FF P ℓA (spliceChart D Y m) (spliceChart D Y (m + 1))
  | 0 => E 0 (by norm_num)
  | 1 => E 1 (by norm_num)
  | 2 => E 2 (by norm_num)
  | 3 => E 3 (by norm_num)
  | 4 => E 4 (by norm_num)
  | 5 => E 5 (by norm_num)
  | 6 => E₆
  | m + 7 => F m

/-- **The level data of a sequence of steps** over a monomial chart `D 0` over `C₁`, with
`νA = ν`. -/
def LevelData.ofSteps {C₁ : Chart k κ} {D : ℕ → Chart k κ} (hD : IsMonomialChart K (D 0))
    (hd : (D 0).Dominates C₁)
    (E : ∀ m, StepData p K a FF P ℓA (D m) (D (m + 1))) : LevelData p K a FF P C₁ ℓA where
  D := D
  mono := fun | 0 => hD | m + 1 => (E m).mono
  dom_zero := hd
  dom_succ m := (E m).dom
  ν m := (E m).ν
  T m := (E m).T
  hT m := (E m).hT
  νA m := (E m).ν
  TA m := (E m).TA
  hTA m := (E m).hTA
  g_step m := (E m).g_step
  u_step m := (E m).u_step

/-- **A chain of steps** over a monomial chart `C`, if every monomial chart has a step. -/
theorem exists_stepTail
    (hS : ∀ C : Chart k κ, IsMonomialChart K C → ∃ C', Nonempty (StepData p K a FF P ℓA C C'))
    {C : Chart k κ} (hC : IsMonomialChart K C) :
    ∃ Y : ℕ → Chart k κ, Nonempty (StepData p K a FF P ℓA C (Y 0)) ∧
      ∀ m, Nonempty (StepData p K a FF P ℓA (Y m) (Y (m + 1))) := by
  obtain ⟨X, h0, hX⟩ := exists_levelChain hC
    (R := fun D D' => Nonempty (StepData p K a FF P ℓA D D')) fun D hD => by
      obtain ⟨D', ⟨E⟩⟩ := hS D hD
      exact ⟨D', E.mono, E.dom, ⟨E⟩⟩
  exact ⟨X.D, h0, hX⟩

end Singularity.Charts.Tower
