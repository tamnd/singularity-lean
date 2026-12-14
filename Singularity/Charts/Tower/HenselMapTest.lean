/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LiftInputs
import Singularity.Charts.Proof.HenselFamily
import Singularity.Charts.Proof.HenselFunGauss

/-!
# Lifts of point actions at their test points

Let `C'` be a regular local chart of `K` and `ν` a monomial of `C'`. A **test point** of the
polynomial ring `chartSub K C'[X₁, …, X_e]` is a point that is a point `P` of `K` on
`chartSub K C'` and sends `X_i` to `P ν · s_i`, with `s` in the closed unit polydisc. A lift of a
point action is fixed at the test points by its clause `act`. This file shows that the test points
determine Henselian functions, and reads off two consequences for lifts.

## Main definitions

* `Tower.chartScale K h r`: the map of polynomial rings that includes `chartSub K C₁` into
  `chartSub K C₂` on constants and sends `X_i` to `r X_i`.

## Main results

* `Tower.isAdmissiblePoint_testPt`: the test points are admissible.
* `Tower.eq_of_forall_isPt`: two Henselian functions that agree at the test points agree at every
  admissible point.
* `Tower.IsActionLift.isHenselFamily`: a lift is a Henselian family, over the residue map `f ↦ f`.
* `Tower.IsActionLift.apply_chartScale`: two lifts of the same action along `ν₁ = r ν₂` agree,
  the first read through `chartScale`.

## Proof outline

The point `K → Ω` is a point of `K`, and at a Gauss tuple `s₀` of radius `1` over `K` the test
point `X_i ↦ ν s₀_i` has injective evaluation (`injective_evalPt_scaled`). The identity principle
`IsHenselFun.eq_of_injective_evalPt` then gives the first result. For the third, a test point of
`C₂` read through `chartScale` is the test point of `C₁` with the same `P` and `s`, since
`P ν₁ = P r · P ν₂`; there both lifts are `ℓ.act P s`.

This is part of item B4.5a of route R1 for Statement C (issue #1435).
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Tower

open HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- A monomial of a regular local chart is not zero. -/
theorem coe_ne_zero_of_isMonomial {C : Chart k κ} (hC : IsRegularLocalChart K C)
    {ν : chartSub K C} (hν : IsMonomial C ((ν : K) : HahnSeries ℝ κ)) : (ν : K) ≠ 0 := by
  intro h0
  obtain ⟨u, hu, m, hm⟩ := hν
  rw [h0, IntermediateField.coe_zero] at hm
  exact mul_ne_zero hu.2.1 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hC.z_ne_zero i))
    hm.symm

/-- A test point is admissible for the small constants. -/
theorem isAdmissiblePoint_testPt {C' : Chart k κ} (hC' : IsRegularLocalChart K C')
    {P : K →ₐ[k] HahnSeries ℝ κ} (hP : Letter.IsPt P) (ν : chartSub K C')
    {s : Fin e → HahnSeries ℝ κ} (hs : ∀ i, absVal (s i) ≤ 1) :
    IsAdmissiblePoint (ballCIdeal (chartSub K C') e)
      (extendPt (restrictPt P C') fun i => P (ν : K) * s i) := by
  have hR := absVal_le_one_of_mem_chartSub hC'
  refine isAdmissiblePoint_evalPt hR (fun r => hP r) fun i => ?_
  rw [map_mul]
  exact mul_le_one' ((hP _).trans_le (hR ν)) (hs i)

/-- **The identity principle at the test points.** Over a regular local chart `C'`, with `ν ≠ 0`
in `chartSub K C'` and a Gauss tuple of radius `1` over `K`, two Henselian functions for the small
constants of `chartSub K C'[X₁, …, X_e]` that agree at every test point agree at every admissible
point. A test point is `P` on `chartSub K C'` and sends `X_i` to `P ν · s_i`, for a point `P` of
`K` and `s` in the closed unit polydisc. -/
theorem eq_of_forall_isPt {C' : Chart k κ} (hC' : IsRegularLocalChart K C') {ν : chartSub K C'}
    (hν : (ν : K) ≠ 0) {s₀ : Fin e → HahnSeries ℝ κ} (hs₀ : IsGaussTuple K s₀ 1)
    {f g : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) → HahnSeries ℝ κ}
    {a b : MvPolynomial (Fin e) (chartSub K C')}
    (hf : IsHenselFun (ballCIdeal (chartSub K C') e) f a)
    (hg : IsHenselFun (ballCIdeal (chartSub K C') e) g b)
    (hfg : ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin e → HahnSeries ℝ κ), Letter.IsPt P →
      (∀ i, absVal (s i) ≤ 1) →
        f (extendPt (restrictPt P C') fun i => P (ν : K) * s i) =
          g (extendPt (restrictPt P C') fun i => P (ν : K) * s i))
    {π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π) : f π = g π := by
  have := isIntegrallyClosed_chartSub hC'
  have hR := absVal_le_one_of_mem_chartSub hC'
  have hs : ∀ i, absVal (s₀ i) ≤ 1 := fun i => (hs₀.absVal_eq i).le
  have hνs : ∀ i, absVal (((ν : K) : HahnSeries ℝ κ) * s₀ i) ≤ 1 := fun i => by
    rw [map_mul]
    exact mul_le_one' (hR ν) (hs i)
  exact IsHenselFun.eq_of_injective_evalPt hR hf hg (fun _ => rfl) hνs
    (injective_evalPt_scaled hs₀ hν) (hfg K.val s₀ (fun _ => rfl) hs) hπ

/-- The map of polynomial rings in `e` variables that is the inclusion
`chartSub K C₁ → chartSub K C₂` on constants and sends `X_i` to `r X_i`. -/
noncomputable def chartScale (K : IntermediateField k (HahnSeries ℝ κ)) {C₁ C₂ : Chart k κ}
    (h : C₁.ring ≤ C₂.ring) (r : chartSub K C₂) :
    MvPolynomial (Fin e) (chartSub K C₁) →+* MvPolynomial (Fin e) (chartSub K C₂) :=
  eval₂Hom (C.comp (chartSubIncl K h)) fun i => C r * X i

/-- `chartScale` maps small constants to small constants. -/
theorem ballCIdeal_le_comap_chartScale {C₁ C₂ : Chart k κ} (h : C₁.ring ≤ C₂.ring)
    (r : chartSub K C₂) :
    ballCIdeal (chartSub K C₁) e ≤ (ballCIdeal (chartSub K C₂) e).comap (chartScale K h r) := by
  rw [ballCIdeal, Ideal.span_le]
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, chartScale, eval₂Hom_C, RingHom.comp_apply]
  exact C_mem_ballCIdeal hc

/-- A test point of `C₂` read through `chartScale K h r` is the test point of `C₁` with the same
point and tuple, when `ν₁ = r ν₂`. -/
theorem extendPt_comp_chartScale {C₁ C₂ : Chart k κ} (h : C₁.ring ≤ C₂.ring)
    {r : chartSub K C₂} {ν₁ : chartSub K C₁} {ν₂ : chartSub K C₂}
    (hr : (ν₁ : K) = (r : K) * (ν₂ : K)) (P : K →ₐ[k] HahnSeries ℝ κ)
    (s : Fin e → HahnSeries ℝ κ) :
    (extendPt (restrictPt P C₂) fun i => P (ν₂ : K) * s i).comp (chartScale K h r) =
      extendPt (restrictPt P C₁) fun i => P (ν₁ : K) * s i := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · simp only [RingHom.comp_apply, chartScale, eval₂Hom_C, extendPt, restrictPt_apply,
      coe_chartSubIncl]
  · simp only [RingHom.comp_apply, chartScale, eval₂Hom_X', extendPt, map_mul, eval₂Hom_C,
      restrictPt_apply, hr, mul_assoc]

namespace IsActionLift

variable {ℓ : Letter.HenselianPointAction K e} {C : Chart k κ}

/-- **A lift is a Henselian family**, over the residue map `chartSub K C → chartSub K C'[X] / I`
that sends `f` to the class of the constant `f`, for the ideal `I` of small constants. -/
theorem isHenselFamily {C' : Chart k κ} {ν : chartSub K C'}
    {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ} (h : IsActionLift K ℓ C C' ν T) :
    IsHenselFamily (ballCIdeal (chartSub K C') e)
      (RingHom.ker ((Ideal.Quotient.mk (ballCIdeal (chartSub K C') e)).comp
        (MvPolynomial.C.comp (chartSubIncl K h.ring_le)))) T
      ((Ideal.Quotient.mk (ballCIdeal (chartSub K C') e)).comp
        (MvPolynomial.C.comp (chartSubIncl K h.ring_le))) :=
  ⟨fun f _ ha => (h.hens f).of_sub_mem (Ideal.Quotient.eq.1 ha.symm), fun _ hf => hf⟩

/-- **Lifts along a monomial ratio agree.** Let `T₁` lift `ℓ` from `C` to `C₁` along `ν₁` and
`T₂` lift `ℓ` from `C` to `C₂` along `ν₂`, with the ring of `C₁` in the ring of `C₂`, `C₂`
regular, and `ν₁ = r ν₂` for `r` in `chartSub K C₂`. If `K` has a Gauss tuple of radius `1`,
then at every admissible point `π` of `chartSub K C₂[X]`, `T₁` at `π ∘ chartScale` is `T₂` at
`π`. -/
theorem apply_chartScale {C₁ C₂ : Chart k κ} (hC₂ : IsRegularLocalChart K C₂)
    {s₀ : Fin e → HahnSeries ℝ κ} (hs₀ : IsGaussTuple K s₀ 1) {ν₁ : chartSub K C₁}
    {ν₂ : chartSub K C₂}
    {T₁ : (MvPolynomial (Fin e) (chartSub K C₁) →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    {T₂ : (MvPolynomial (Fin e) (chartSub K C₂) →+* HahnSeries ℝ κ) →
      chartSub K C →+* HahnSeries ℝ κ}
    (h₁ : IsActionLift K ℓ C C₁ ν₁ T₁) (h₂ : IsActionLift K ℓ C C₂ ν₂ T₂)
    (h₁₂ : C₁.ring ≤ C₂.ring) {r : chartSub K C₂} (hr : (ν₁ : K) = (r : K) * (ν₂ : K))
    (f : chartSub K C) {π : MvPolynomial (Fin e) (chartSub K C₂) →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C₂) e) π) :
    T₁ (π.comp (chartScale K h₁₂ r)) f = T₂ π f := by
  refine eq_of_forall_isPt (f := fun π => T₁ (π.comp (chartScale K h₁₂ r)) f)
    (g := fun π => T₂ π f) hC₂ (coe_ne_zero_of_isMonomial hC₂ h₂.mono) hs₀
    ((IsHenselFamily.ofRingHom (κ := κ) (chartScale K h₁₂ r)
      (ballCIdeal_le_comap_chartScale h₁₂ r)).isHenselFun (h₁.hens f) rfl)
    (h₂.hens f) (fun P s hP hs => ?_) hπ
  rw [extendPt_comp_chartScale h₁₂ hr P s, h₁.act P s hP hs, h₂.act P s hP hs]

end IsActionLift

end Singularity.Charts.Tower
