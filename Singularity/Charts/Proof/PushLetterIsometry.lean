/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFunSeriesAdm
import Singularity.Charts.Proof.PushTowerLemmas
import Singularity.Charts.Proof.TowerBasePoint
import Singularity.Charts.Tower.PointContraction

/-!
# The letter move at an isometric centred point

The letter move `mΘ` of a tower record, at a centred point of the product chart of `C₂`, commutes
with isometries of `Ω`. This holds for every centred point and every parameter in the disc of
radius `ρ`, with no push in sight.

## Main statements

* `Charts.Tower.TowerData.mΘ_comp_isometry_of_centred_bool`: the letter move in either direction
  at a centred point commutes with an isometry of `Ω`.
* `Charts.Tower.TowerData.mΘ_comp_isometry_of_centred`: the forward case.

## The proofs

At a centred point `ψ` and a parameter `s` in the disc of radius `ρ`, the point of `mΘ_eq` is
admissible, so the action lift `T₂` commutes with an isometry `j` there. On the ring of `C₁` the
move is `T₂` at this point, and on `a` both sides are `j` of the coordinates, by `coord_eq`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Tower.TowerData

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} (R : TowerData p K a FF ℓA)

/-- At a centred point `ψ` of the product chart of `C₂` and a parameter in the disc of radius `ρ`,
the point of `mΘ_eq` is admissible. -/
private theorem isAdmissiblePoint_mΘ {ψ : ChartPt R.C₂ a}
    (hψ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) ψ) {s : Fin R.e → Ω}
    (hs : ∀ i, absVal (s i) ≤ R.ρ) :
    IsAdmissiblePoint (HenselFun.ballCIdeal (chartSub K R.C₂) R.e)
      (extendPt ((ψ : _ →+* Ω).comp (chartPtIncl K R.C₂ a))
        fun i => ψ (chartPtIncl K R.C₂ a R.ν₂) * s i) := by
  have hC := R.mono.2.1.toIsRegularLocalChart
  have hφ : ∀ r, absVal (((ψ : _ →+* Ω).comp (chartPtIncl K R.C₂ a)) r) ≤ 1 := fun r =>
    hψ.1 _ (absVal_le_one_of_mem_chartSub hC r)
  have hν : absVal (ψ (chartPtIncl K R.C₂ a R.ν₂)) = absVal ((R.ν₂ : K) : Ω) :=
    hψ.absVal_map_of_isMonomial hC (mem_chartSub.1 R.ν₂.2) (R.h₂ true).mono
  rw [HenselFun.ballCIdeal_eq_map]
  refine IsAdmissiblePoint.eval₂Hom ⟨hφ, fun r hr => ?_⟩ fun i => ?_
  · induction hr using Submodule.span_induction with
    | mem y hy => exact hψ.2.1 _ hy
    | zero => rw [map_zero, Valuation.map_zero]; exact zero_lt_one
    | add y y' _ _ hy hy' =>
      rw [RingHom.map_add]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt hy hy')
    | smul b y _ hy =>
      rw [smul_eq_mul, map_mul, Valuation.map_mul]
      exact (mul_le_of_le_one_left' (hφ b)).trans_lt hy
  · refine (le_of_eq ?_).trans (R.absVal_ν₂_mul_le_one (hs i))
    rw [map_mul, map_mul, hν]

/-- **The letter move commutes with an isometry, in either direction.** At any centred point `ψ`
of the product chart of `C₂` and an isometry `j` of `Ω`, the move in the direction `b` at `j ∘ ψ`
with parameter `j s` is `j` after the move at `ψ` with parameter `s`. -/
theorem mΘ_comp_isometry_of_centred_bool {ψ : ChartPt R.C₂ a}
    (hψ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) ψ) (j : Ω →ₐ[k] Ω)
    (hj : ∀ z, absVal (j z) = absVal z) {s : Fin R.e → Ω} (hs : ∀ i, absVal (s i) ≤ R.ρ)
    (b : Bool) :
    R.mΘ b (fun i => j (s i)) (restrictChartPt (j.comp ψ) (R.h₂ b).dom.ring_le) =
      j.comp (R.mΘ b s (restrictChartPt ψ (R.h₂ b).dom.ring_le)) := by
  have hjψ := hψ.comp_isometry j hj
  have hjs : ∀ i, absVal (j (s i)) ≤ R.ρ := fun i => (hj _).trans_le (hs i)
  refine chartPt_ext R.mono.1.toIsRegularLocalChart (fun f => ?_) fun i => ?_
  · have hpt : extendPt (((j.comp ψ : ChartPt R.C₂ a) : _ →+* Ω).comp (chartPtIncl K R.C₂ a))
          (fun i => (j.comp ψ) (chartPtIncl K R.C₂ a R.ν₂) * j (s i)) =
        (j : Ω →+* Ω).comp (extendPt ((ψ : _ →+* Ω).comp (chartPtIncl K R.C₂ a))
          fun i => ψ (chartPtIncl K R.C₂ a R.ν₂) * s i) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_ <;>
        simp only [extendPt, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', map_mul, AlgHom.coe_toRingHom, AlgHom.comp_apply]
    rw [R.mΘ_eq _ hjψ b _ hjs f]
    refine (congrArg (fun π => R.T₂ b π f) hpt).trans ?_
    rw [AlgHom.comp_apply, R.mΘ_eq ψ hψ b s hs f]
    exact (R.h₂ b).apply_comp_isometry (j : Ω →+* Ω) hj (R.isAdmissiblePoint_mΘ hψ hs) f
  · have hlev : ∀ ψ' : ChartPt R.C₂ a, IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) ψ' →
        restrictChartPt ψ' (R.h₂ b).dom.ring_le ∈ R.Lev 1 := fun ψ' h =>
      R.lev_anti (by norm_num : 1 ≤ 6) (R.lev_six ψ' h)
    rw [(R.coord_eq _ (hlev _ hjψ) i).1 b _ hjs, AlgHom.comp_apply,
      (R.coord_eq _ (hlev ψ hψ) i).1 b s hs, restrictChartPt_apply, restrictChartPt_apply,
      AlgHom.comp_apply]

/-- **The letter move commutes with an isometry.** At any centred point `ψ` of the product chart of
`C₂` and an isometry `j` of `Ω`, the move at `j ∘ ψ` with parameter `j s` is `j` after the move at
`ψ` with parameter `s`; unlike `mΘ_comp_isometry` this needs no push. -/
theorem mΘ_comp_isometry_of_centred {ψ : ChartPt R.C₂ a}
    (hψ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) ψ) (j : Ω →ₐ[k] Ω)
    (hj : ∀ z, absVal (j z) = absVal z) {s : Fin R.e → Ω} (hs : ∀ i, absVal (s i) ≤ R.ρ) :
    R.mΘ true (fun i => j (s i)) (restrictChartPt (j.comp ψ) (R.h₂ true).dom.ring_le) =
      j.comp (R.mΘ true s (restrictChartPt ψ (R.h₂ true).dom.ring_le)) :=
  R.mΘ_comp_isometry_of_centred_bool hψ j hj hs true

end Tower.TowerData

end Singularity.Charts
