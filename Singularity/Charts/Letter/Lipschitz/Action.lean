/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.PointAction
import Singularity.Charts.Letter.Lipschitz.Solution
import Singularity.Charts.Proof.HenselFunIsometry

/-!
# Henselian point actions are equivariant and Lipschitz

A Henselian point action `ℓ` multiplies each value `P f` by a Henselian function of the
evaluation point `(P, s)` of `(unitBall K)[X₁, …, X_e]`. Henselian functions commute with isometric
endomorphisms of `HahnSeries ℝ κ` (`Singularity.Charts.Proof.HenselFunIsometry`) and are
`1`-Lipschitz in the point (`Singularity.Charts.Letter.Lipschitz.Solution`). So `ℓ` keeps points,
commutes with the isometric `k`-automorphisms, and is `θ`-Lipschitz for every `0 ≤ θ < 1`.

## Main results

* `Letter.isAdmissiblePoint_evalPt_of_isPt`: the evaluation point of a point over `k` is
  admissible.
* `Letter.absVal_eq_one_of_isHenselFun`: the Henselian factor of an action is a unit there.
* `Letter.HenselianPointAction.isPt_act`: the action keeps points.
* `Letter.HenselianPointAction.isAutEquivariant`: the action is equivariant.
* `Letter.isPt_of_absVal_sub_le`: a map relatively `θ`-close to a point, `θ < 1`, is a point.
* `Letter.HenselianPointAction.isLipschitzWith`: the action is `θ`-Lipschitz for `0 ≤ θ < 1`.
* `Letter.HenselianPointAction.isAutEquivariant_and_isLipschitzWith`: both together.

This is item B3.5 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- **Admissible evaluation points.** At a point `P` over `k` and a tuple `s` of the closed unit
polydisc, evaluation of `(unitBall K)[X₁, …, X_e]` is admissible for the small constants. -/
theorem isAdmissiblePoint_evalPt_of_isPt {P : K →ₐ[k] Ω} (hP : IsPt P) {s : Fin e → Ω}
    (hs : ∀ i, absVal (s i) ≤ 1) :
    IsAdmissiblePoint (HenselFun.ballCIdeal (unitBall K) e)
      (HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s) :=
  HenselFun.isAdmissiblePoint_evalPt (fun r => r.2) (fun r => hP r) hs

/-- The Henselian factor of an action has absolute value `1` at the evaluation point of a point. -/
theorem absVal_eq_one_of_isHenselFun {P : K →ₐ[k] Ω} (hP : IsPt P) {s : Fin e → Ω}
    (hs : ∀ i, absVal (s i) ≤ 1) {c : unitBall K} (hc : absVal ((c : K) : Ω) = 1)
    {g : (MvPolynomial (Fin e) (unitBall K) →+* Ω) → Ω}
    (hg : HenselFun.IsHenselFun (HenselFun.ballCIdeal (unitBall K) e) g (C c)) :
    absVal (g (HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s)) = 1 := by
  set π := HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s
  have h := (hg.absVal_sub_lt_and_le_one (isAdmissiblePoint_evalPt_of_isPt hP hs)).1
  have hu : absVal (π (C c)) = 1 := by
    rw [HenselFun.evalPt_apply, eval₂_C]
    exact (hP _).trans hc
  exact (absVal.map_eq_of_sub_lt (by rwa [hu])).trans hu

namespace HenselianPointAction

variable (ℓ : HenselianPointAction K e)

/-- **The action keeps points.** -/
theorem isPt_act {P : K →ₐ[k] Ω} {s : Fin e → Ω} (hP : IsPt P) (hs : ∀ i, absVal (s i) ≤ 1) :
    IsPt (ℓ.act P s) := by
  intro f
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨c, hc, g, hg, hact⟩ := ℓ.hens f hf
  show absVal (ℓ.act P s f) = _
  rw [hact P s hP hs, map_mul, absVal_eq_one_of_isHenselFun hP hs hc hg, mul_one]
  exact hP f

/-- **Equivariance.** The action commutes with the isometric `k`-automorphisms of `Ω`. -/
theorem isAutEquivariant : IsAutEquivariant ℓ := by
  intro g hg P s hP hs
  let σ : Ω →+* Ω := ((g : Ω →ₐ[k] Ω) : Ω →+* Ω)
  have hσ : ∀ x, absVal (σ x) = absVal x := hg
  have hgP : IsPt ((g : Ω →ₐ[k] Ω).comp P) := fun f => (hσ _).trans (hP f)
  have hgs : ∀ i, absVal (g (s i)) ≤ 1 := fun i => (hσ _).trans_le (hs i)
  have e1 : σ.comp ((P : K →+* Ω).comp (unitBall K).subtype) =
      ((((g : Ω →ₐ[k] Ω).comp P : K →ₐ[k] Ω) : K →+* Ω).comp (unitBall K).subtype) :=
    RingHom.ext fun _ => rfl
  refine AlgHom.ext fun f => ?_
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨c, -, h, hh, hact⟩ := ℓ.hens f hf
  have key : h (HenselFun.evalPt
        ((((g : Ω →ₐ[k] Ω).comp P : K →ₐ[k] Ω) : K →+* Ω).comp (unitBall K).subtype)
        (fun i => g (s i))) =
      σ (h (HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s)) := by
    rw [← hh.apply_comp_isometry σ hσ (isAdmissiblePoint_evalPt_of_isPt hP hs),
      HenselFun.comp_evalPt, e1]
    rfl
  rw [AlgHom.comp_apply, hact _ _ hgP hgs, hact P s hP hs, map_mul]
  exact congrArg₂ (· * ·) rfl key

end HenselianPointAction

/-- **Close maps are points.** A map relatively `θ`-close to a point, with `θ < 1`, is a point. -/
theorem isPt_of_absVal_sub_le {P Q : K →ₐ[k] Ω} (hP : IsPt P) {θ : ℝ≥0} (hθ : θ < 1)
    (hQ : ∀ f : K, absVal (Q f - P f) ≤ θ * absVal (P f)) : IsPt Q := by
  intro f
  by_cases hf : f = 0
  · simp [hf]
  have hpos : 0 < absVal (P f) :=
    lt_of_lt_of_eq ((Valuation.pos_iff _).2 (by simpa using hf)) (hP f).symm
  have hlt : absVal (Q f - P f) < absVal (P f) :=
    (hQ f).trans_lt (mul_lt_of_lt_one_left hpos hθ)
  show absVal (Q f) = _
  rw [show Q f = (Q f - P f) + P f by ring, Valuation.map_add_eq_of_lt_right _ hlt]
  exact hP f

/-- **Close evaluation points.** If `Q` is relatively `θ`-close to the point `P` and `s'` is
`θ`-close to `s`, with `θ ≤ 1`, the evaluation points are `θ`-close. -/
theorem absVal_evalPt_sub_evalPt_le {P Q : K →ₐ[k] Ω} (hP : IsPt P) {s s' : Fin e → Ω}
    (hs : ∀ i, absVal (s i) ≤ 1) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (hQ : ∀ f : K, absVal (Q f - P f) ≤ θ * absVal (P f)) (hs' : ∀ i, absVal (s' i - s i) ≤ θ)
    (q : MvPolynomial (Fin e) (unitBall K)) :
    absVal (HenselFun.evalPt ((Q : K →+* Ω).comp (unitBall K).subtype) s' q -
      HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s q) ≤ θ := by
  have hP1 : ∀ r : unitBall K, absVal (((P : K →+* Ω).comp (unitBall K).subtype) r) ≤ 1 :=
    fun r => (hP _).trans_le r.2
  exact (absVal_eval₂_sub_eval₂_le hθ hP1
    (fun r => (hQ r).trans (mul_le_of_le_one_right zero_le (hP1 r))) hs hs' q).1

namespace HenselianPointAction

variable (ℓ : HenselianPointAction K e)

/-- **The action is `θ`-Lipschitz** for `0 ≤ θ < 1`. -/
theorem isLipschitzWith {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) : IsLipschitzWith ℓ θ := by
  intro P Q s s' hP hs hs' hQ hss' f
  set θ' : ℝ≥0 := ⟨θ, hθ0⟩
  have hθ' : θ' < 1 := hθ1
  have hQ' : ∀ f : K, absVal (Q f - P f) ≤ θ' * absVal (P f) := fun f => hQ f
  have hss'' : ∀ i, absVal (s' i - s i) ≤ θ' := fun i => hss' i
  show ((absVal _ : ℝ≥0) : ℝ) ≤ ((θ' * absVal (P f) : ℝ≥0) : ℝ)
  rw [NNReal.coe_le_coe]
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨c, hc, g, hg, hact⟩ := ℓ.hens f hf
  have hQpt := isPt_of_absVal_sub_le hP hθ' hQ'
  have hπ := isAdmissiblePoint_evalPt_of_isPt hP hs
  have hπ' := isAdmissiblePoint_evalPt_of_isPt hQpt hs'
  rw [hact Q s' hQpt hs', hact P s hP hs]
  set π := HenselFun.evalPt ((P : K →+* Ω).comp (unitBall K).subtype) s
  set π' := HenselFun.evalPt ((Q : K →+* Ω).comp (unitBall K).subtype) s'
  have hg1 : absVal (g π') = 1 := absVal_eq_one_of_isHenselFun hQpt hs' hc hg
  have hgd : absVal (g π' - g π) ≤ θ' :=
    hg.absVal_sub_le hπ hπ' hθ' (absVal_evalPt_sub_evalPt_le hP hs hθ'.le hQ' hss'')
  rw [show Q f * g π' - P f * g π = (Q f - P f) * g π' + P f * (g π' - g π) by ring]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · rw [hg1, mul_one]
    exact hQ' f
  · rw [mul_comm θ']
    exact mul_le_mul' le_rfl hgd

/-- **Equivariant and Lipschitz.** -/
theorem isAutEquivariant_and_isLipschitzWith :
    IsAutEquivariant ℓ ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 → IsLipschitzWith ℓ θ :=
  ⟨ℓ.isAutEquivariant, fun _ h0 h1 => ℓ.isLipschitzWith h0 h1⟩

end HenselianPointAction

end Singularity.Charts.Letter
