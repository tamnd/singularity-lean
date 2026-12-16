/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LiftData
import Singularity.Charts.Tower.ActionLift
import Singularity.Charts.Tower.MonicRelation

/-!
# The lift from generator data is an action lift

Let `D` be generator data for a lift of a Henselian point action `ℓ` from a chart `C` to a chart
`C'` along `ν`. The lift `D.lift` has the fields of `IsActionLift` other than domination and
`ν` being a monomial, which are passed in.

## Main results

* `Tower.LiftData.ev_extendPt`: at the point of `P` scaled by `P ν`, a polynomial in the values
  `y g` is `ℓ.act` of the polynomial in the generators.
* `Tower.LiftData.isHenselFun_lift`: the lift of `f` is Henselian with residue `f`.
* `Tower.LiftData.lift_chartSubOfK`: the lift is `π` on the image of `k`.
* `Tower.LiftData.lift_extendPt`: at the point of `P` scaled by `P ν`, the lift is `ℓ.act`.
* `Tower.LiftData.exists_lift_eq_mul`: the lift of a monomial `m` of `C` is `π m` times a
  Henselian function with residue `1`, when the chart coordinates of `C` are generators.
* `Tower.LiftData.isActionLift`: the lift is an action lift.

## Proof outline

The lift of `f = p(S) / q(S)` is `p(y π) · q(y π)⁻¹`, a product of Henselian functions. At a
scaled point `y g` is `ℓ.act` at `g` by the data, and `ℓ.act` is a ring hom, so the lift is
`ℓ.act` there. For a monomial `m = e z^μ` take `T e · π e⁻¹ · ∏ (w z_i)^{μ_i}`, which has
residue `1`. The difference of the two sides of the unit field is Henselian and vanishes at the
scaled Gauss point, where every term is `ℓ.act` of the corresponding element of `K`, so it
vanishes at every admissible point by the identity principle.

This is item B4.4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Tower

open HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

variable {A : Type u} [CommRing A] {I : Ideal A}

/-- Integer powers of a Henselian function with residue `1` are Henselian with residue `1`. -/
theorem isHenselFun_zpow {f : (A →+* HahnSeries ℝ κ) → HahnSeries ℝ κ} (hf : IsHenselFun I f 1)
    (n : ℤ) : IsHenselFun I (fun π => f π ^ n) 1 := by
  have hpow : ∀ m : ℕ, IsHenselFun I (fun π => f π ^ m) 1 := fun m => by
    simpa using hf.pow m
  cases n with
  | ofNat m => exact (hpow m).congr fun π _ => zpow_natCast _ _
  | negSucc m =>
    exact ((hpow (m + 1)).inv (u := 1) (by simp)).congr fun π _ => zpow_negSucc _ _

/-- Finite products of Henselian functions with residue `1` are Henselian with residue `1`. -/
theorem isHenselFun_prod {ι : Type*} (t : Finset ι)
    {f : ι → (A →+* HahnSeries ℝ κ) → HahnSeries ℝ κ} (hf : ∀ i ∈ t, IsHenselFun I (f i) 1) :
    IsHenselFun I (fun π => ∏ i ∈ t, f i π) 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (isHenselFun_apply 1).congr fun π _ => by simp
  | insert a t ha ih =>
    exact (((hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))).of_sub_mem (by simp)).congr
        fun π _ => Finset.prod_insert ha

/-- The point of `P` scaled by `P ν` is admissible. -/
theorem isAdmissiblePoint_extendPt {C' : Chart k κ} (hC' : IsRegularLocalChart K C')
    {ν : chartSub K C'} {P : K →ₐ[k] HahnSeries ℝ κ} (hP : Letter.IsPt P)
    {s : Fin e → HahnSeries ℝ κ} (hs : ∀ i, absVal (s i) ≤ 1) :
    IsAdmissiblePoint (ballCIdeal (chartSub K C') e)
      (extendPt (restrictPt P C') fun i => P (ν : K) * s i) := by
  have hR := absVal_le_one_of_mem_chartSub hC'
  refine isAdmissiblePoint_evalPt hR (fun r => hP r) fun i => ?_
  rw [map_mul]
  exact mul_le_one' ((hP (ν : K)).le.trans (hR ν)) (hs i)

namespace LiftData

variable {ℓ : Letter.HenselianPointAction K e} {C C' : Chart k κ} {ν : chartSub K C'}
  {h : C.ring ≤ C'.ring} (D : LiftData ℓ C C' ν h)

/-- At the point of `P` scaled by `P ν`, `p(y π)` is `ℓ.act P s (p(S))`. -/
theorem ev_extendPt {P : K →ₐ[k] HahnSeries ℝ κ} (hP : Letter.IsPt P)
    {s : Fin e → HahnSeries ℝ κ} (hs : ∀ i, absVal (s i) ≤ 1) (p : MvPolynomial D.S k) :
    D.ev (extendPt (restrictPt P C') fun i => P (ν : K) * s i) p =
      ℓ.act P s (aeval (fun g : D.S => (g : K)) p) := by
  have hy : ∀ g, D.y g (extendPt (restrictPt P C') fun i => P (ν : K) * s i) =
      ℓ.act P s g := fun g => by
    rw [← D.hact P s hP hs g]
    simp only [y, extendPt, coe_eval₂Hom, eval₂_C]
    rfl
  rw [← AlgHom.comp_apply, comp_aeval, aeval_def]
  simp only [ev, coe_eval₂Hom, hy]
  congr 1
  ext c : 1
  simp [extendPt]
  exact P.commutes c

/-- The lift of `f` is Henselian with residue `f`. -/
theorem isHenselFun_lift (f : chartSub K C) :
    IsHenselFun (ballCIdeal (chartSub K C') e) (fun π => D.lift π f)
      (MvPolynomial.C (chartSubIncl K h f)) := by
  obtain ⟨hq, hpq⟩ := D.den_spec f
  have hq' : absVal ((((eval₂ (chartSubOfK K C') D.incl (D.den f) : chartSub K C') : K) :
      HahnSeries ℝ κ)) = 1 := by
    rw [D.coe_eval₂_incl]
    exact hq
  obtain ⟨u, hu⟩ := exists_mul_eq_one_of_absVal_eq_one hq'
  have hnu : eval₂ (chartSubOfK K C') D.incl (D.num f) * u = chartSubIncl K h f := by
    apply Subtype.ext
    have hu' := congrArg (fun x : chartSub K C' => (x : K)) hu
    simp only [Subring.coe_mul, Subring.coe_one, D.coe_eval₂_incl] at hu' ⊢
    rw [← hpq, coe_chartSubIncl]
    linear_combination (f : K) * hu'
  refine (((D.isHenselFun_ev (D.num f)).mul ((D.isHenselFun_ev (D.den f)).inv
    (u := MvPolynomial.C u) ?_)).of_sub_mem ?_).congr fun π hπ => ?_
  · rw [← map_mul, hu, map_one, sub_self]
    exact zero_mem _
  · rw [← map_mul, hnu, sub_self]
    exact zero_mem _
  · rw [D.lift_eq hπ f hq hpq, div_eq_mul_inv]

/-- At an admissible point the lift is `π` on the image of `k`. -/
theorem lift_chartSubOfK {π : MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π) (c : k) :
    D.lift π (chartSubOfK K C c) = π (MvPolynomial.C (chartSubOfK K C' c)) := by
  rw [D.lift_eq hπ _ (p := MvPolynomial.C c) (q := 1) (by simp) (by simp; rfl)]
  simp [ev]

/-- At the point of `P` scaled by `P ν`, the lift is `ℓ.act P s`. -/
theorem lift_extendPt {P : K →ₐ[k] HahnSeries ℝ κ} (hP : Letter.IsPt P)
    {s : Fin e → HahnSeries ℝ κ} (hs : ∀ i, absVal (s i) ≤ 1) (f : chartSub K C) :
    D.lift (extendPt (restrictPt P C') fun i => P (ν : K) * s i) f = ℓ.act P s (f : K) := by
  obtain ⟨hq, hpq⟩ := D.den_spec f
  have hq0 : aeval (fun g : D.S => (g : K)) (D.den f) ≠ 0 := fun h0 => by simp [h0] at hq
  rw [D.lift_eq (isAdmissiblePoint_extendPt D.reg hP hs) f hq hpq, D.ev_extendPt hP hs,
    D.ev_extendPt hP hs, ← hpq, map_mul]
  exact mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (ℓ.act P s).toRingHom.injective).2 hq0)

/-- **The unit field.** When the chart coordinates of `C` are generators, the lift of a monomial
`m` of `C` is `π m` times a Henselian function with residue `1`, at every admissible point. -/
theorem exists_lift_eq_mul (hz : ∀ i, ∃ g ∈ D.S, (g : HahnSeries ℝ κ) = C.z i)
    (hzne : ∀ i, C.z i ≠ 0) (m : chartSub K C) (hm : IsMonomial C ((m : K) : HahnSeries ℝ κ)) :
    ∃ y : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) → HahnSeries ℝ κ,
      IsHenselFun (ballCIdeal (chartSub K C') e) y 1 ∧
      ∀ π, IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π →
        D.lift π m = π (MvPolynomial.C (chartSubIncl K h m)) * y π := by
  choose gz hgzS hgz using hz
  obtain ⟨u, ⟨hu, hu0, hui⟩, μ, hmu⟩ := hm
  have hgz0 : ∀ i, gz i ≠ 0 := fun i h0 => hzne i (by rw [← hgz i, h0]; rfl)
  set eK : K := (m : K) * ∏ i, gz i ^ (-μ i) with heK
  have hmK : (m : K) = eK * ∏ i, gz i ^ μ i := by
    rw [heK, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => by
      rw [← zpow_add₀ (hgz0 i), neg_add_cancel, zpow_zero], mul_one]
  have hZ : ∏ i, C.z i ^ μ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hzne i)
  have heK' : ((eK : K) : HahnSeries ℝ κ) = u := by
    have h1 : ((m : K) : HahnSeries ℝ κ) = ((eK : K) : HahnSeries ℝ κ) * ∏ i, C.z i ^ μ i := by
      rw [hmK]
      simp
      exact Or.inl (Finset.prod_congr rfl fun i _ => by rw [← hgz i]; rfl)
    rw [hmu] at h1
    exact (mul_right_cancel₀ hZ h1).symm
  have heK0 : eK ≠ 0 := fun h0 => hu0 (by rw [← heK', h0]; rfl)
  let E : chartSub K C := ⟨eK, mem_chartSub.2 (heK' ▸ hu)⟩
  let Ei : chartSub K C :=
    ⟨eK⁻¹, mem_chartSub.2 (by rw [IntermediateField.coe_inv, heK']; exact hui)⟩
  have hEE : chartSubIncl K h E * chartSubIncl K h Ei = 1 := by
    rw [← map_mul, show E * Ei = 1 from Subtype.ext (mul_inv_cancel₀ heK0), map_one]
  let W : Fin C.r → (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
    HahnSeries ℝ κ := fun i => D.w ⟨gz i, hgzS i⟩
  have hy : IsHenselFun (ballCIdeal (chartSub K C') e)
      (fun π => D.lift π E * π (MvPolynomial.C (chartSubIncl K h Ei)) * ∏ i, W i π ^ μ i) 1 :=
    (((D.isHenselFun_lift E).mul (isHenselFun_apply _)).mul (isHenselFun_prod _ fun i _ =>
      isHenselFun_zpow (D.hw _) (μ i))).of_sub_mem (by
        rw [mul_one, ← map_mul, hEE, map_one, sub_self]
        exact zero_mem _)
  refine ⟨_, hy, fun π hπ => ?_⟩
  have := isIntegrallyClosed_mvPolynomial_chartSub (e := e) D.reg
  have := isPrime_ballCIdeal_chartSub (e := e) D.reg
  have hP : Letter.IsPt K.val := fun _ => rfl
  have hs : ∀ i, absVal (D.s₀ i) ≤ 1 := fun i => (D.hs₀.absVal_eq i).le
  have hd := ((D.isHenselFun_lift m).add ((isHenselFun_apply _).mul hy).neg).congr
    (g := fun π => D.lift π m - π (MvPolynomial.C (chartSubIncl K h m)) *
      (D.lift π E * π (MvPolynomial.C (chartSubIncl K h Ei)) * ∏ i, W i π ^ μ i))
    fun π _ => sub_eq_add_neg _ _
  refine sub_eq_zero.1 (hd.eq_zero (isAdmissiblePoint_extendPt D.reg hP hs)
    (injective_evalPt_scaled D.hs₀ D.hν) ?_ hπ)
  have hC : ∀ x : chartSub K C', (extendPt (restrictPt K.val C') fun i => K.val (ν : K) * D.s₀ i)
      (MvPolynomial.C x) = ((x : K) : HahnSeries ℝ κ) := fun x => by
    simp [extendPt]
  have hW : ∀ i, W i (extendPt (restrictPt K.val C') fun i => K.val (ν : K) * D.s₀ i) =
      ℓ.act K.val D.s₀ (gz i) / C.z i := fun i => by
    rw [eq_div_iff (hzne i), mul_comm, ← hgz i]
    exact D.hact K.val D.s₀ hP hs ⟨gz i, hgzS i⟩
  simp only [D.lift_extendPt hP hs, hC, coe_chartSubIncl, hW]
  have hEi : ((Ei : K) : HahnSeries ℝ κ) = u⁻¹ := by
    show ((eK⁻¹ : K) : HahnSeries ℝ κ) = u⁻¹
    rw [IntermediateField.coe_inv, heK']
  have hm' : ℓ.act K.val D.s₀ (m : K) =
      ℓ.act K.val D.s₀ eK * ∏ i, ℓ.act K.val D.s₀ (gz i) ^ μ i := by
    rw [hmK, map_mul, map_prod]
    simp_rw [map_zpow₀]
  have hE' : ℓ.act K.val D.s₀ (E : K) = ℓ.act K.val D.s₀ eK := rfl
  have hu' : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  have hZ' : (∏ i, C.z i ^ μ i) * (∏ i, C.z i ^ μ i)⁻¹ = 1 := mul_inv_cancel₀ hZ
  rw [hm', hE', hEi, hmu]
  simp_rw [div_zpow]
  rw [Finset.prod_div_distrib]
  linear_combination (-(ℓ.act K.val D.s₀ eK * ∏ i, ℓ.act K.val D.s₀ (gz i) ^ μ i)) * hu' +
    (-(ℓ.act K.val D.s₀ eK * (∏ i, ℓ.act K.val D.s₀ (gz i) ^ μ i) * u * u⁻¹)) * hZ'

/-- **The lift is an action lift**, when `C'` dominates `C`, `ν` is a monomial of `C'`, and the
chart coordinates of `C` are generators. -/
theorem isActionLift (hdom : C'.Dominates C) (hmono : IsMonomial C' ((ν : K) : HahnSeries ℝ κ))
    (hz : ∀ i, ∃ g ∈ D.S, (g : HahnSeries ℝ κ) = C.z i) (hzne : ∀ i, C.z i ≠ 0) :
    IsActionLift K ℓ C C' ν D.lift where
  dom := hdom
  mono := hmono
  hens := D.isHenselFun_lift
  const c _ hπ := D.lift_chartSubOfK hπ c
  unit m hm := D.exists_lift_eq_mul hz hzne m hm
  act _ _ hP hs f := D.lift_extendPt hP hs f

end LiftData

end Singularity.Charts.Tower
