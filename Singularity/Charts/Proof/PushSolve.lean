/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Henselization
import Singularity.Charts.Rescaled
import Singularity.Charts.Proof.GaussNear
import Singularity.Charts.Proof.GaussPow
import Singularity.Charts.Proof.PushGaussLater
import Singularity.Charts.Proof.TwistSolve
import Singularity.Charts.Tower.ActionLiftSeries
import Singularity.Charts.Tower.LiftInputs

/-!
# The base of a push and a generic twist zero

Let `P` be a push over a tower record `R`, with `τ = s′ / u`. On the ring of the bottom chart
`C₁`, the push `Q` is the lift `T₂` at `ν₂ τ`. For each family `t`, the twist system of `t` has a
zero `(s, τ)` with `|s_i| ≤ 1 / r`, and `s` is Gauss of radius `1 / r` over the image of `K(a)`
under the flow of `t`, in the form that extends that flow to an automorphism sending `τ` to `s`.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.isGaussTuple_div_u`: `τ` is Gauss of radius `1 / r` over
  `K(a)`.
* `Charts.Descent.PushView.IsPushCoreView.inv_r_lt_ρ`: `1 / r < ρ`.
* `Charts.Descent.PushView.IsPushCoreView.QK_eq_T₂`: `Q = T₂ (ν₂ τ)` on the ring of `C₁`.
* `Charts.Descent.PushView.IsPushCoreView.exists_twistPoly_eq_zero_isGaussTuple`: a twist zero
  that is Gauss over every field over which `τ` is Gauss.
* `Charts.Descent.PushView.IsPushCoreView.exists_twistPoly_eq_zero_gauss`: the generic twist zero.

## The proofs

`Q` is the top lift `T₄` at `ν₄ τ` on the ring of `C₃`, and two lifts of the same action agree at
the inclusion (`Tower.IsActionLift.transport_eq`), since `|ν τ_i| ≤ |ν| / r < ρ |ν| ≤ 1`. For the
twist zero, `Letter.exists_twistPoly_eq_zero_absVal_le` gives `s`, and
`Letter.exists_pow_eq_mulVec_add_of_twistPoly_eq_zero` writes `s^(p^D) = M τ^(p^D) + δ` with `M`
over `K(a)`, so `s` is Gauss over every field `F ⊇ K(a)` over which `τ` is Gauss
(`Charts.isGaussTuple_of_pow_eq_mulVec_add`), in particular over `K(a)`. The flow
maps `K(a)` into its henselization, whose elements are limits from `K(a)`, so `s` stays Gauss over
the image (`Charts.IsGaussTuple.of_limit`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

open scoped Matrix

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView.IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- On a push, `τ = s′ / u` is Gauss of radius `1 / r` over `K(a)`. -/
theorem isGaussTuple_div_u :
    IsGaussTuple (adjoinTuple K a) (fun i => P.s' i / P.u) fun _ => P.r⁻¹ :=
  isGaussTuple_div hP.r_pos hP.isGaussTuple_us

/-- On a push, `1 / r < ρ`. -/
theorem inv_r_lt_ρ : P.r⁻¹ < R.ρ :=
  (inv_lt_iff_one_lt_mul₀ hP.r_pos).2 hP.push

/-- **Transport at the base.** On a push, `Q` on the ring of `C₁` is the lift `T₂` at `ν₂ τ`,
with `τ = s′ / u`. -/
theorem QK_eq_T₂ (f : chartSub K R.C₁) :
    P.QK (f : K) = R.T₂ true (extendPt (restrictPt K.val R.C₂)
      fun i => ((R.ν₂ : K) : Ω) * (P.s' i / P.u)) f := by
  have hτ : ∀ i, absVal (P.s' i / P.u) = P.r⁻¹ := fun i => hP.isGaussTuple_div_u.absVal_eq i
  have hρ : 0 < R.ρ := zero_lt_one.trans R.one_lt_ρ
  have hs : ∀ ν : Ω, R.ρ * absVal ν ≤ 1 → ∀ i, absVal (ν * (P.s' i / P.u)) ≤ 1 := fun ν hν i => by
    have hνr : absVal ν ≤ P.r := le_of_mul_le_mul_left (hν.trans hP.push.le) hρ
    rw [map_mul, hτ i]
    calc absVal ν * P.r⁻¹ ≤ P.r * P.r⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hP.r_pos.ne'
  -- `s′` is a Gauss tuple of radius `1` over `K`.
  have hK : IsGaussTuple K P.s' fun _ => 1 := by
    have h := (hP.isGaussTuple_us.mono (le_adjoinTuple K a)).comp (Fin.succ_injective R.e)
    have e1 : Fin.cons (α := fun _ => Ω) P.u P.s' ∘ Fin.succ = P.s' :=
      funext fun i => Fin.cons_succ _ _ _
    have e2 : Fin.cons (α := fun _ => ℝ≥0) P.r 1 ∘ Fin.succ = fun _ : Fin R.e => (1 : ℝ≥0) :=
      funext fun i => Fin.cons_succ _ _ _
    rwa [e1, e2] at h
  let f₃ : chartSub K R.C₃ :=
    ⟨f, mem_chartSub.2 ((R.h₃ true).ring_le ((R.h₂ true).ring_le (mem_chartSub.1 f.2)))⟩
  calc P.QK (f : K) = P.Q (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) (f : K)) := rfl
    _ = R.T₄ (extendPt (restrictPt K.val R.C₄)
          fun i => ((R.ν₄ : K) : Ω) * (P.s' i / P.u)) f₃ := hP.Q_top f₃ _ rfl
    _ = _ := (IsActionLift.transport_eq (R.h₂ true) R.h₄
          (absVal_le_one_of_mem_chartSub R.mono.2.1.toIsRegularLocalChart)
          (absVal_le_one_of_mem_chartSub R.mono.2.2.2.toIsRegularLocalChart) ⟨P.s', hK⟩ f f₃ rfl
          (hs _ R.ν_le.1) (hs _ R.ν_le.2.2)).symm

/-- **The twist zero over a larger field.** On a push, with `τ = s′ / u`, let `F ⊇ K(a)` be a
field over which `τ` is Gauss of radius `1 / r`. The twist system of the family `t` has a zero
`(s, τ)` with `|s_i| ≤ 1 / r` and `s` Gauss of radius `1 / r` over `F`. -/
theorem exists_twistPoly_eq_zero_isGaussTuple [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    {F : IntermediateField k Ω} (hKF : adjoinTuple K a ≤ F)
    (hτF : IsGaussTuple F (fun j => P.s' j / P.u) fun _ => P.r⁻¹) (t : Fin n) :
    ∃ s : Fin R.e → Ω,
      (∀ i, MvPolynomial.eval (Sum.elim s fun j => P.s' j / P.u) (twistPoly p (R.c t) i) = 0) ∧
      (∀ i, absVal (s i) ≤ P.r⁻¹) ∧ IsGaussTuple F s fun _ => P.r⁻¹ := by
  classical
  set τ : Fin R.e → Ω := fun j => P.s' j / P.u
  have hR : 1 < P.r⁻¹ := (one_lt_inv₀ hP.r_pos).2 hP.r_lt_one
  have hτ : ∀ j, absVal (τ j) ≤ P.r⁻¹ := fun j => (hτF.absVal_eq j).le
  have hc : ∀ i j d, absVal (R.c t i j d) ≤ 1 := fun i j d => (R.c_adj t i j d).2
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨s, hz, hs⟩ := exists_twistPoly_eq_zero_absVal_le hp hc (R.c_top t).2 hR.le hτ
  -- The top `inl` block `A`, over `F`, and its inverse.
  set A : Matrix (Fin R.e) (Fin R.e) Ω := Matrix.of fun i j => R.c t i (Sum.inl j) (Fin.last R.D)
  have hdetA : absVal A.det = 1 := (R.c_top t).2
  let AF : Matrix (Fin R.e) (Fin R.e) F :=
    Matrix.of fun i j => ⟨R.c t i (Sum.inl j) (Fin.last R.D), hKF (R.c_adj t _ _ _).1⟩
  have hAF : AF.map (algebraMap F Ω) = A := Matrix.ext fun _ _ => rfl
  have hu : IsUnit AF.det := isUnit_iff_ne_zero.2 fun h0 => by
    have h := (algebraMap F Ω).map_det AF
    rw [h0, map_zero, RingHom.mapMatrix_apply, hAF] at h
    rw [← h, map_zero] at hdetA
    exact zero_ne_one hdetA
  set Nm := (AF⁻¹).map (algebraMap F Ω) with hNm
  have hN : Nm * A = 1 := by
    rw [hNm, ← hAF, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hN1 : ∀ i j, absVal (Nm i j) ≤ 1 := fun i j => by
    rw [← Matrix.inv_eq_left_inv hN]
    exact Polydisc.valuation_inv_apply_le_one (w := absVal) (M := A)
      (fun l m => hc l (Sum.inl m) (Fin.last R.D)) hdetA i j
  obtain ⟨δ, hδ, hδeq⟩ :=
    exists_pow_eq_mulVec_add_of_twistPoly_eq_zero hp hc (R.c_top t).1 hN hN1 hR hs hτ hz
  -- `s` is Gauss of radius `1 / r` over `F`.
  set M : Matrix (Fin R.e) (Fin R.e) F := -AF⁻¹
  have hMN : M.map ((↑) : F → Ω) = -Nm :=
    Matrix.ext fun i j => IntermediateField.coe_neg _ (AF⁻¹ i j)
  have hM : ∀ i j, absVal ((M i j : F) : Ω) ≤ 1 := fun i j => by
    rw [show ((M i j : F) : Ω) = -Nm i j from IntermediateField.coe_neg _ (AF⁻¹ i j),
      Valuation.map_neg]
    exact hN1 i j
  have hdetM : absVal ((M.det : F) : Ω) = 1 := by
    have h1 : ((M.det : F) : Ω) = (-Nm).det := by
      rw [← congrArg Matrix.det hMN]
      exact (algebraMap F Ω).map_det M
    have h3 : absVal Nm.det = 1 := by
      have h2 := congrArg absVal
        (show Nm.det * A.det = 1 by rw [← Matrix.det_mul, hN, Matrix.det_one])
      rwa [map_mul, hdetA, mul_one, map_one] at h2
    rw [h1, Matrix.det_neg, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, h3]
  exact ⟨s, hz, hs, isGaussTuple_of_pow_eq_mulVec_add (p := p) hτF hM hdetM (D := R.D)
    (fun i => by rw [hMN]; exact hδeq i) hδ⟩

/-- **The generic twist zero.** On a push, with `τ = s′ / u` and `g` the flow of the family `t`,
the twist system of `t` has a zero `(s, τ)` with `|s_i| ≤ 1 / r` and `|P^g(s)| = ‖P‖_{1/r}` for
every polynomial `P` over `K(a)`. -/
theorem exists_twistPoly_eq_zero_gauss [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω] (t : Fin n) :
    ∃ s : Fin R.e → Ω,
      (∀ i, MvPolynomial.eval (Sum.elim s fun j => P.s' j / P.u) (twistPoly p (R.c t) i) = 0) ∧
      (∀ i, absVal (s i) ≤ P.r⁻¹) ∧
      ∀ Pol : MvPolynomial (Fin R.e) (adjoinTuple K a),
        absVal (MvPolynomial.eval₂ (((FF t).flow true : Ω →+* Ω).comp
          (algebraMap (adjoinTuple K a) Ω)) s Pol) = gaussNorm Pol fun _ => P.r⁻¹ := by
  set F := adjoinTuple K a
  obtain ⟨s, hz, hs, hsF⟩ := hP.exists_twistPoly_eq_zero_isGaussTuple le_rfl hP.isGaussTuple_div_u t
  -- The flow maps `F` into its henselization, so `s` stays Gauss over the image.
  let ψ : F →ₐ[k] Ω := ((FF t).toAlgEquiv : Ω →ₐ[k] Ω).comp F.val
  have hlim : ∀ x ∈ ψ.fieldRange, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ F, absVal (x - y) < ε := by
    intro x hx ε hε
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hx
    have hy : (y : Ω) ∈ henselization F := by
      rw [← coe_henselizationField]
      exact le_henselizationField F y.2
    have hgy : (FF t).g y ∈ henselization F := (FF t).image_henselization.subset ⟨y, hy, rfl⟩
    exact hgy.2 ε hε
  have hψ : (ψ : F →+* Ω) = ((FF t).flow true : Ω →+* Ω).comp (algebraMap F Ω) :=
    RingHom.ext fun _ => rfl
  refine ⟨s, hz, hs, fun Pol => ?_⟩
  rw [← hψ, (isGaussTuple_fieldRange_iff ψ s _).1 (hsF.of_limit hlim) Pol, gaussNorm]
  exact Finset.sup_congr rfl fun d _ => by rw [show ψ (Pol.coeff d) = (FF t).g (Pol.coeff d) from
    rfl, (FF t).isIsometric]

end PushView.IsPushCoreView

end Descent

end Singularity.Charts
