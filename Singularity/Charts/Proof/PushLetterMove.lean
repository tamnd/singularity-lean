/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushSolve
import Singularity.Charts.Proof.PushTowerLemmas
import Singularity.Charts.Proof.TowerBasePoint

/-!
# The letter move at an isometric point

Let `P` be a push over a tower record `R`, with `τ = s′ / u`, and let `j` be an isometry of `Ω`.
Take the inclusion of the ring of the product chart of `C₂` and `a`, follow it by `j` and
restrict it to `C₁`. The letter move `mΘ` with parameter `j τ` sends this point to `j ∘ π₁`, for
every point `π₁` of the product chart of `C₁` that is `Q` on the ring of `C₁` in `K` and fixes `a`.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.mΘ_comp_isometry`: the letter move at `j` after the
  inclusion, with parameter `j τ`, is `j ∘ π₁`.

## The proofs

The point `j` after the inclusion is centred, so its restriction lies in the sixth level and hence
in the first, and `|j τ_i| = 1 / r < ρ`. Two points of the product chart agree once they agree on
the ring of `C₁` in `K` and at `a` (`Tower.chartPt_ext`). At `a`, the move keeps the coordinates
(`coord_eq`). On the ring, the move is the lift `T₂` at `j` after the point `ν₂ τ` (`mΘ_eq`), the
lift commutes with `j` at this admissible point (`Tower.IsActionLift.apply_comp_isometry`), and
`T₂` at `ν₂ τ` is `Q` there (`QK_eq_T₂`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView.IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- **The letter move at an isometric point.** On a push, with `τ = s′ / u` and `j` an isometry of
`Ω`, the move `mΘ` with parameter `j τ` at `j` after the inclusion is `j ∘ π₁`, for every `π₁` that
is `Q` on the ring of `C₁` in `K` and fixes `a`. -/
theorem mΘ_comp_isometry (j : Ω →ₐ[k] Ω) (hj : ∀ z, absVal (j z) = absVal z)
    (π₁ : ChartPt R.C₁ a)
    (hK : ∀ f : chartSub K R.C₁, π₁ (chartPtIncl K R.C₁ a f) = P.QK (f : K))
    (ha : ∀ i, π₁ (aPt R.C₁ a i) = a i) :
    R.mΘ true (fun i => j (P.s' i / P.u))
        (restrictChartPt (j.comp (Monomialization.productChart R.C₂ a).ring.val)
          (R.h₂ true).dom.ring_le) = j.comp π₁ := by
  set ψ : ChartPt R.C₂ a := j.comp (Monomialization.productChart R.C₂ a).ring.val with hψdef
  have hψK : ∀ r : chartSub K R.C₂, ψ (chartPtIncl K R.C₂ a r) = j ((r : K) : Ω) := fun r => by
    rw [hψdef, AlgHom.comp_apply, Subalgebra.val_apply, coe_chartPtIncl]
  have hψ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) ψ :=
    (isCentredPt_val _ _).comp_isometry j hj
  have hτ : ∀ i, absVal (P.s' i / P.u) ≤ R.ρ := fun i =>
    (hP.isGaussTuple_div_u.absVal_eq i).trans_le hP.inv_r_lt_ρ.le
  have hs : ∀ i, absVal (j (P.s' i / P.u)) ≤ R.ρ := fun i => (hj _).trans_le (hτ i)
  have hlev : restrictChartPt ψ (R.h₂ true).dom.ring_le ∈ R.Lev 1 :=
    R.lev_anti (by norm_num : 1 ≤ 6) (R.lev_six ψ hψ)
  refine chartPt_ext R.mono.1.toIsRegularLocalChart (fun f => ?_) fun i => ?_
  · have hadm : IsAdmissiblePoint (HenselFun.ballCIdeal (chartSub K R.C₂) R.e)
        (extendPt (restrictPt K.val R.C₂) fun i => ((R.ν₂ : K) : Ω) * (P.s' i / P.u)) :=
      HenselFun.isAdmissiblePoint_evalPt
        (absVal_le_one_of_mem_chartSub R.mono.2.1.toIsRegularLocalChart) (fun _ => rfl)
        fun i => R.absVal_ν₂_mul_le_one (hτ i)
    -- The point of `mΘ_eq` at `ψ` is `j` after the point `ν₂ τ` over `K`.
    have hpt : extendPt ((ψ : _ →+* Ω).comp (chartPtIncl K R.C₂ a))
          (fun i => ψ (chartPtIncl K R.C₂ a R.ν₂) * j (P.s' i / P.u)) =
        (j : Ω →+* Ω).comp
          (extendPt (restrictPt K.val R.C₂) fun i => ((R.ν₂ : K) : Ω) * (P.s' i / P.u)) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp only [extendPt, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        rw [AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, hψK, restrictPt_apply,
          IntermediateField.coe_val]
      · simp only [extendPt, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_mul]
        rw [AlgHom.coe_toRingHom, hψK]
    rw [R.mΘ_eq ψ hψ true _ hs f]
    refine (congrArg (fun π => R.T₂ true π f) hpt).trans ?_
    refine ((R.h₂ true).apply_comp_isometry (j : Ω →+* Ω) hj hadm f).trans ?_
    rw [← hP.QK_eq_T₂ f, AlgHom.comp_apply, hK f, AlgHom.coe_toRingHom]
  · rw [(R.coord_eq _ hlev i).1 true _ hs, AlgHom.comp_apply, ha, restrictChartPt_apply, hψdef,
      AlgHom.comp_apply, Subalgebra.val_apply, Subtype.coe_mk, coe_aPt]

end PushView.IsPushCoreView

end Descent

end Singularity.Charts
