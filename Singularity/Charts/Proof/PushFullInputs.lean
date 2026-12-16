/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisTransport
import Singularity.Charts.Proof.PushGaussLater
import Singularity.Charts.Proof.PushJacobian
import Singularity.Charts.Tower.OverChartBase

/-!
# The inputs of the fullness theorem for a push

On a push over a tower record `R`, the map `Q` is the top lift `T₄` at the point
`π₀ = (K on C₄, X ↦ ν₄ s′ / u)` on the ring of `C₃`. This file proves the inputs that
`isFull_fieldRange_of_push` asks of `Q` on that ring.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.isAdmissiblePoint_top`: `π₀` is admissible for the
  ideal of small constants.
* `Charts.Descent.PushView.IsPushCoreView.absVal_Q_le_one`: `Q` maps the ring of `C₃` into the
  closed unit ball and its elements of absolute value `< 1` into the open one.
* `Charts.Descent.PushView.IsPushCoreView.absVal_Q_of_isMonomial`: `Q` keeps the absolute value
  of the monomials of `C₃`.
* `Charts.Descent.PushView.IsPushCoreView.isPushSeries`: `Q` has the series shape of
  `Charts.IsPushSeries` over `K(a)`, in the tuple `s′ / u`.
* `Charts.Tower.TowerData.ring_C₁_subset_C₃`, `Charts.Tower.TowerData.isMonomial_C₃_of_C₁`: the
  ring of `C₁` lies in that of `C₃`, and monomials of `C₁` are monomials of `C₃`.

## The proofs

The point `π₀` is the inclusion of the closed unit ball `chartSub K C₄` evaluated at a tuple of
the closed unit polydisc, since `|ν₄| ≤ r` and `|s′_i / u| = 1 / r`. A Henselian function is
within `1` of its residue at an admissible point, which gives the bounds; for a monomial `m`
the lift is `m` times a Henselian function with residue `1`, of absolute value `1`. The series
is the series of the action lift `T₄` at the inclusion, rescaled by `ν₄`.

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

namespace Tower.TowerData

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} (R : TowerData p K a FF ℓA)

/-- The ring of `C₁` lies in the ring of `C₃`. -/
theorem ring_C₁_subset_C₃ : (R.C₁.ring : Set Ω) ⊆ R.C₃.ring :=
  fun _ hx => (R.h₃ true).ring_le ((R.h₂ true).ring_le hx)

/-- A monomial of `C₁` is a monomial of `C₃`. -/
theorem isMonomial_C₃_of_C₁ : ∀ f, IsMonomial R.C₁ f → IsMonomial R.C₃ f :=
  fun _ hf => Chart.Dominates.isMonomial R.mono.2.1.toIsRegularLocalChart
    R.mono.2.2.1.toIsRegularLocalChart (R.h₃ true).dom
    (Chart.Dominates.isMonomial R.mono.1.toIsRegularLocalChart
      R.mono.2.1.toIsRegularLocalChart (R.h₂ true).dom hf)

end Tower.TowerData

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView

namespace IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- On a push, the tuple `ν₄ s′ / u` lies in the closed unit polydisc. -/
theorem absVal_ν₄_mul_le_one (i : Fin R.e) :
    absVal (((R.ν₄ : K) : Ω) * (P.s' i / P.u)) ≤ 1 := by
  have hτ := isGaussTuple_div hP.r_pos hP.isGaussTuple_us
  have hν : absVal ((R.ν₄ : K) : Ω) ≤ P.r :=
    le_of_mul_le_mul_left (R.ν_le.2.2.trans hP.push.le) (zero_lt_one.trans R.one_lt_ρ)
  rw [map_mul, hτ.absVal_eq i]
  calc absVal ((R.ν₄ : K) : Ω) * P.r⁻¹ ≤ P.r * P.r⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hP.r_pos.ne'

/-- **The top point is admissible.** On a push, `π₀ = (K on C₄, X ↦ ν₄ s′ / u)` is admissible for
the ideal of small constants of `chartSub K C₄`. -/
theorem isAdmissiblePoint_top :
    IsAdmissiblePoint (HenselFun.ballCIdeal (chartSub K R.C₄) R.e)
      (extendPt (restrictPt K.val R.C₄) fun i => ((R.ν₄ : K) : Ω) * (P.s' i / P.u)) :=
  HenselFun.isAdmissiblePoint_evalPt
    (absVal_le_one_of_mem_chartSub R.mono.2.2.2.toIsRegularLocalChart)
    (HenselFun.isIsometricPt_inclusion _) hP.absVal_ν₄_mul_le_one

/-- **The centre goes to the centre.** On a push, `Q` maps the ring of `C₃` into the closed unit
ball, and its elements of absolute value `< 1` into the open unit ball. -/
theorem absVal_Q_le_one (f : adjoinTuple K ![P.u]) (hf : (f : Ω) ∈ R.C₃.ring) :
    absVal (P.Q f) ≤ 1 ∧ (absVal (f : Ω) < 1 → absVal (P.Q f) < 1) := by
  let f' : chartSub K R.C₃ :=
    ⟨⟨f, Chart.ring_subset_of_model_subset R.mono.2.2.1.model.2.1 hf⟩, mem_chartSub.2 hf⟩
  obtain ⟨h1, h2⟩ := (R.h₄.hens f').absVal_sub_lt_and_le_one hP.isAdmissiblePoint_top
  have hC : (extendPt (restrictPt K.val R.C₄) fun i => ((R.ν₄ : K) : Ω) * (P.s' i / P.u))
      (MvPolynomial.C (chartSubIncl K R.h₄.dom.ring_le f')) = f :=
    MvPolynomial.eval₂_C _ _ _
  rw [hC] at h1
  rw [hP.Q_top f' f rfl]
  refine ⟨h2, fun hlt => ?_⟩
  rw [← sub_add_cancel (R.T₄ _ f') (f : Ω)]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 hlt)

/-- **Monomials keep their absolute value.** On a push, `|Q m| = |m|` for every monomial `m` of
`C₃` in its ring. -/
theorem absVal_Q_of_isMonomial (f : adjoinTuple K ![P.u]) (hf : (f : Ω) ∈ R.C₃.ring)
    (hm : IsMonomial R.C₃ (f : Ω)) : absVal (P.Q f) = absVal (f : Ω) := by
  let f' : chartSub K R.C₃ :=
    ⟨⟨f, Chart.ring_subset_of_model_subset R.mono.2.2.1.model.2.1 hf⟩, mem_chartSub.2 hf⟩
  have hπ := hP.isAdmissiblePoint_top
  obtain ⟨y, hy, hT⟩ := R.h₄.unit f' hm
  have hy1 := (hy.absVal_sub_lt_and_le_one hπ).1
  rw [map_one] at hy1
  have hC : (extendPt (restrictPt K.val R.C₄) fun i => ((R.ν₄ : K) : Ω) * (P.s' i / P.u))
      (MvPolynomial.C (chartSubIncl K R.h₄.dom.ring_le f')) = f :=
    MvPolynomial.eval₂_C _ _ _
  rw [hP.Q_top f' f rfl, hT _ hπ, hC, map_mul, ← sub_add_cancel (y _) 1,
    absVal.map_add_eq_of_lt_right (by rwa [map_one]), map_one, mul_one]

/-- **The series shape of a push.** On a push, `Q` has the shape of `Charts.IsPushSeries` over
`K(a)` on the ring of `C₃`, in the tuple `s′ / u` of radius `1 / r`, with base point the action
`Θ` at `K` and `0`. -/
theorem isPushSeries : ∃ (θ : ℝ≥0) (P₀ : K →ₐ[k] Ω),
    IsPushSeries K (adjoinTuple K a) R.C₃ P.u P.Q (fun i => P.s' i / P.u) P.r P.r⁻¹ θ P₀ := by
  obtain ⟨θ, hθ, hnear⟩ := (R.zero K.val fun _ => rfl).1
  have hν1 : absVal ((R.ν₄ : K) : Ω) ≤ 1 :=
    le_of_mul_le_mul_left (R.ν_le.2.2.trans (R.one_lt_ρ.le.trans_eq (mul_one _).symm))
      (zero_lt_one.trans R.one_lt_ρ)
  refine ⟨θ, R.Θ.act K.val 0, le_adjoinTuple K a,
    isGaussTuple_cons_div hP.r_pos hP.isGaussTuple_us, hP.r_pos, inv_pos.2 hP.r_pos, hθ, hnear,
    fun f hf => ?_⟩
  obtain ⟨c, h0, -, hcl, hc1, hnull, hsum⟩ :=
    R.h₄.exists_isSeriesSum (absVal_le_one_of_mem_chartSub R.mono.2.2.2.toIsRegularLocalChart)
      (⟨f, hf⟩ : chartSub K R.C₃)
  have hb (n : Fin R.e → ℕ) :
      absVal (c n * ((R.ν₄ : K) : Ω) ^ (∑ i, n i)) ≤ absVal (c n) := by
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_right' (pow_le_one' hν1 _)
  refine ⟨fun n => c n * ((R.ν₄ : K) : Ω) ^ (∑ i, n i), fun n => ?_, fun n => (hb n).trans (hc1 n),
    fun ε hε => (hnull ε hε).subset fun n hn => le_trans hn (hb n), ?_, ?_⟩
  · exact mul_mem (limitClosure_mono (le_adjoinTuple K a) (hcl n))
      (pow_mem (le_limitClosure _ (le_adjoinTuple K a (R.ν₄ : K).2)) _)
  · simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, mul_one]
    exact h0
  · have hs := (isSeriesSum_mul_iff ((R.ν₄ : K) : Ω) (fun i => P.s' i / P.u) _).1
      (hsum _ hP.absVal_ν₄_mul_le_one)
    rw [hP.Q_top ⟨f, hf⟩ (toAdjoinParam K P.u f) rfl]
    exact hs

end IsPushCoreView

end PushView

end Descent

end Singularity.Charts
