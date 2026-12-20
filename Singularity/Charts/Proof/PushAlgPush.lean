/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Equivariant.Family
import Singularity.Charts.Proof.ConfigurationLater
import Singularity.Charts.Proof.HenselFunIsometry
import Singularity.Charts.Proof.Push
import Singularity.Charts.Proof.PushFullInputs
import Singularity.Charts.Proof.PushGround

/-!
# A push of a configuration is a Hensel push

Let `P` be a push of a configuration `X` over a tower record `R`, with new variable `u`, push
point `s′` and push embedding `Q`. Put `τ = s′ / u`. This file shows that `Q` sends `K` into the
henselization of `K(τ)`, so that the later configuration is a Hensel push of `X`
(`Charts.Configuration.IsAlgPushOf`) along the tuple `τ`.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.T₄_top_mem_henselizationField`: on the ring of `C₃`,
  the top lift `T₄` at `ν₄ τ` takes values in the henselization of `K(τ)`.
* `Charts.Descent.PushView.IsPushCoreView.field_le_henselizationField`: `Q(K)` lies in the
  henselization of `K(τ)`.
* `Charts.Configuration.PushData.IsPush.isAlgPushOf`: the later configuration of a push is a
  Hensel push of `X`.

## The proofs

The lift `f ↦ T₄ π f` is a Henselian function and `π = (K on C₄, X ↦ ν₄ τ)` is an admissible
point. The ring `K(τ)^h ∩ 𝒪` is Hensel closed and contains the values of `π`: the elements of
`chartSub K C₄` lie in `K` and have `|·| ≤ 1`, and `ν₄ τ_i` lies in `K(τ)` with `|·| ≤ 1`. So the
value `T₄ π f` lies in that ring. On the ring of `C₃` the map `Q` is `T₄ π`, and `K` is the field
of fractions of that ring, so `Q(K)` lies in `K(τ)^h`. For the push, `τ` is Gauss of radius
`1 / r` over `K`, and `Q(K₀)` is the ground field of the later configuration.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent.PushView.IsPushCoreView

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1} {R : TowerData p K a FF ℓA}
  {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- **The top lift is Henselian over `K(τ)`.** On a push, with `τ = s′ / u`, the top lift `T₄` at
`ν₄ τ` sends the ring of `C₃` into the henselization of `K(τ)`. -/
theorem T₄_top_mem_henselizationField (f : chartSub K R.C₃) :
    R.T₄ (extendPt (restrictPt K.val R.C₄) fun i => ((R.ν₄ : K) : Ω) * (P.s' i / P.u)) f ∈
      henselizationField (adjoinTuple K fun i => P.s' i / P.u) := by
  -- The values of the top point lie in `K(τ)^h ∩ 𝒪`.
  have hπ (b : MvPolynomial (Fin R.e) (chartSub K R.C₄)) :
      extendPt (restrictPt K.val R.C₄) (fun i => ((R.ν₄ : K) : Ω) * (P.s' i / P.u)) b ∈
        (henselizationField (adjoinTuple K fun i => P.s' i / P.u)).toSubalgebra.toSubring ⊓
          (absVal (κ := κ)).integer := by
    rw [extendPt, MvPolynomial.coe_eval₂Hom]
    refine MvPolynomial.eval₂_mem (fun d _ => Subring.mem_inf.2 ⟨?_, ?_⟩)
      fun i => Subring.mem_inf.2 ⟨?_, ?_⟩
    · exact le_henselizationField_adjoinTuple K _ (b.coeff d : K).2
    · exact (Valuation.mem_integer_iff _ _).2
        (absVal_le_one_of_mem_chartSub R.mono.2.2.2.toIsRegularLocalChart (b.coeff d))
    · exact mul_mem (le_henselizationField_adjoinTuple K _ (R.ν₄ : K).2)
        (mem_henselizationField_adjoinTuple K i)
    · exact (Valuation.mem_integer_iff _ _).2 (hP.absVal_ν₄_mul_le_one i)
  exact (Subring.mem_inf.1 ((R.h₄.hens f).apply_mem_of_isHenselClosed hP.isAdmissiblePoint_top
    (isHenselClosed_henselization_integer _) hπ)).1

/-- **`Q(K)` in the henselization of `K(τ)`.** On a push, every element of `Q(K)` lies in the
henselization of `K(s′ / u)`. -/
theorem field_le_henselizationField :
    P.field ≤ henselizationField (adjoinTuple K fun i => P.s' i / P.u) := by
  intro y hy
  obtain ⟨x, rfl⟩ := (AlgHom.mem_fieldRange (f := P.QK)).1 hy
  have hsub (f : chartSub K R.C₃) :
      P.QK f ∈ henselizationField (adjoinTuple K fun i => P.s' i / P.u) := by
    rw [show P.QK f = _ from
      hP.Q_top f (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) (f : K)) rfl]
    exact hP.T₄_top_mem_henselizationField f
  have := isFractionRing_chartSub R.mono.2.2.1.toIsRegularLocalChart
  obtain ⟨f, g, -, rfl⟩ := IsFractionRing.div_surjective (chartSub K R.C₃) x
  rw [map_div₀]
  exact div_mem (hsub f) (hsub g)

end Descent.PushView.IsPushCoreView

namespace Configuration.PushData

variable {X : Configuration k κ} {P : X.PushData} {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}

/-- **A push is a Hensel push.** The later configuration of a push of `X` is a Hensel push of `X`
along the tuple `s′ / u`, which is Gauss of radius `1 / r` over `K`. -/
theorem IsPush.isAlgPushOf (hP : P.IsPush G) {q' g' A'} : X.IsAlgPushOf (P.later q' g' A') := by
  have hC := hP.view.isPushCoreView
  refine ⟨P.R.e, fun i => P.V.s' i / P.V.u, fun _ => P.V.r⁻¹,
    P.V.QK.comp (IntermediateField.inclusion (le_adjoinTuple X.K₀ X.T : X.K₀ ≤ X.field)),
    (isGaussTuple_div hC.r_pos hC.isGaussTuple_us).mono (le_adjoinTuple _ _),
    fun _ => inv_pos.2 hC.r_pos, fun y hy => ?_, P.laterK₀_eq_fieldRange⟩
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  rw [← coe_henselizationField]
  exact hC.field_le_henselizationField ((AlgHom.mem_fieldRange (f := P.V.QK)).2
    ⟨IntermediateField.inclusion (le_adjoinTuple X.K₀ X.T : X.K₀ ≤ X.field) x, rfl⟩)

end Configuration.PushData

end

end Singularity.Charts
