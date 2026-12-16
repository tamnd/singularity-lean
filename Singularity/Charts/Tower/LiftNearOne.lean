/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LiftInputs

/-!
# A Henselian point action near the identity

The value of a Henselian point action `ℓ` of `K` on an element `g` is `P g` times a unit of the
closed unit ball plus a Henselian function with residue `0` in variables scaled by `P ν`, over
any subring of the closed unit ball that contains a finite set. When `ℓ` keeps the graded data,
the unit is near `1`. These are inputs of the lift of `ℓ` from a chart to a dominating chart.

## Main results

* `Letter.HenselianPointAction.exists_act_eq_mul_near_one`: the value of `ℓ.act P s g` is `P g`
  times a unit `P c` plus a Henselian function with residue `0` in the scaled variables.
* `Letter.HenselianPointAction.absVal_sub_one_lt`: when `ℓ` keeps the graded data, `|c - 1| < 1`.

This is item B4.4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Letter.HenselianPointAction

open HenselFun

variable {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- **The letter near the identity.** For `g ∈ K` there are a unit `c` of the closed unit ball
and `ρ < 1` such that for each `ν` with `ρ < |ν|` there is a finite set `S` with this property:
over each subring `R` of the closed unit ball that contains `S`, `ℓ.act P s g = P g · (P c + f')`
at the points `P` and the tuples `s` of the closed polydisc, for a Henselian `f'` with residue `0`
evaluated at the scaled point `(P, P ν · s)`. The function `ℓ.act P s g / P g - P c` has residue
`0`, so it is small at a Gauss point, and the overconvergent evaluation applies with `ϖ = 1`. -/
theorem exists_act_eq_mul_near_one (hB2 : ClosureProperties κ)
    (hO3 : OverconvergentEvaluation κ) (ℓ : Letter.HenselianPointAction K e)
    {s₀ : Fin e → HahnSeries ℝ κ} (hs₀ : IsGaussTuple K s₀ 1)
    (hL : ∃ r : K, r ≠ 0 ∧ absVal (r : HahnSeries ℝ κ) < 1) (g : K) :
    ∃ c : Letter.unitBall K, absVal (((c : K) : HahnSeries ℝ κ)) = 1 ∧
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : Letter.unitBall K, ρ < absVal (((ν : K) : HahnSeries ℝ κ)) →
      ∃ S : Finset K, (∀ x ∈ S, absVal (x : HahnSeries ℝ κ) ≤ 1) ∧
        ∀ R : Subring K, R ≤ Letter.unitBall K → (↑S : Set K) ⊆ R →
          ∃ f' : (MvPolynomial (Fin e) R →+* HahnSeries ℝ κ) → HahnSeries ℝ κ,
            IsHenselFun (ballCIdeal R e) f' 0 ∧
            ∀ P : K →ₐ[k] HahnSeries ℝ κ, Letter.IsPt P → ∀ s : Fin e → HahnSeries ℝ κ,
              (∀ i, absVal (s i) ≤ 1) →
                ℓ.act P s g = P g * (P c + f' (evalPt ((P : K →+* HahnSeries ℝ κ).comp R.subtype)
                  fun i => P ν * s i)) := by
  by_cases hg : g = 0
  · refine ⟨1, by simp, 0, zero_lt_one, fun _ _ => ⟨∅, by simp, fun R _ _ =>
      ⟨fun _ => 0, (isHenselFun_apply 0).congr fun π _ => (map_zero π).symm,
        fun P _ s _ => by simp [hg]⟩⟩⟩
  obtain ⟨c, hc, G, hG, hact⟩ := ℓ.hens g hg
  have hcl := hB2 _ (ballCIdeal (Letter.unitBall K) e)
  have hf : IsHenselFun (ballCIdeal (Letter.unitBall K) e)
      (fun π => G π + -π (MvPolynomial.C c)) 0 :=
    (hcl.add hG (hcl.neg (isHenselFun_apply _))).of_sub_mem (by simp)
  have hP₀ := isIsometricPt_inclusion (Letter.unitBall K)
  have hπ₀ := isAdmissiblePoint_evalPt (fun r : Letter.unitBall K => r.2) hP₀
    fun i => (hs₀.absVal_eq i).le
  have hθ := (hf.absVal_sub_lt_and_le_one hπ₀).1
  rw [map_zero, sub_zero] at hθ
  obtain ⟨ρ, hρ, hO⟩ := hO3 k K e _ ⟨0, hf⟩ _ hP₀ s₀ (isGaussPt_of_isGaussTuple hs₀) _ le_rfl 1
    (hθ.trans_eq (by simp)) hL
  refine ⟨c, hc, ρ, hρ, fun ν hν => ?_⟩
  obtain ⟨S, hS1, hS⟩ := hO ν hν
  refine ⟨S, hS1, fun R hR hSR => ?_⟩
  obtain ⟨f', hf', hff'⟩ := hS R hR hSR
  refine ⟨f', hf', fun P hP s hs => ?_⟩
  have h := hff' ((P : K →+* HahnSeries ℝ κ).comp (Letter.unitBall K).subtype) (fun r => hP r) s hs
  simp only [map_one, one_mul] at h
  have h' : G (evalPt ((P : K →+* HahnSeries ℝ κ).comp (Letter.unitBall K).subtype) s) +
      -evalPt ((P : K →+* HahnSeries ℝ κ).comp (Letter.unitBall K).subtype) s (MvPolynomial.C c) =
      f' (evalPt ((P : K →+* HahnSeries ℝ κ).comp R.subtype) fun i => P ν * s i) := h
  rw [evalPt_apply, eval₂_C] at h'
  have hc' : ((P : K →+* HahnSeries ℝ κ).comp (Letter.unitBall K).subtype) c = P (c : K) := rfl
  rw [hact P s hP hs, ← h', hc']
  ring

/-- **Letters that keep the graded data are near `1`.** If `ℓ` keeps the graded data and
`ℓ.act P s g = P g · (P c + f')` as in `exists_act_eq_mul_near_one`, for some `g ≠ 0`, then
`|c - 1| < 1`. At the inclusion and `s = 0`, `|ℓ.act g - g| < |g|` gives `|c - 1 + f'| < 1`, and
`|f'| < 1` because its residue is `0`. -/
theorem absVal_sub_one_lt {ℓ : Letter.HenselianPointAction K e}
    (hℓ : Letter.PreservesSameGraded ℓ) {g : K} (hg : g ≠ 0) {c ν : K}
    {R : Subring K}
    (hR : ∀ r : R, absVal (((r : K) : HahnSeries ℝ κ)) ≤ 1)
    {f' : (MvPolynomial (Fin e) R →+* HahnSeries ℝ κ) → HahnSeries ℝ κ}
    (hf' : IsHenselFun (ballCIdeal R e) f' 0)
    (hact : ∀ P : K →ₐ[k] HahnSeries ℝ κ, Letter.IsPt P → ∀ s : Fin e → HahnSeries ℝ κ,
      (∀ i, absVal (s i) ≤ 1) → ℓ.act P s g =
        P g * (P c + f' (evalPt ((P : K →+* HahnSeries ℝ κ).comp R.subtype) fun i => P ν * s i))) :
    absVal ((c : HahnSeries ℝ κ) - 1) < 1 := by
  have hP : Letter.IsPt K.val := fun _ => rfl
  have hs : ∀ i : Fin e, absVal ((0 : Fin e → HahnSeries ℝ κ) i) ≤ 1 := fun _ => by simp
  set π := evalPt ((K.val : K →+* HahnSeries ℝ κ).comp R.subtype)
    fun i => K.val ν * (0 : Fin e → HahnSeries ℝ κ) i with hπdef
  have hπ : IsAdmissiblePoint (ballCIdeal R e) π :=
    isAdmissiblePoint_evalPt hR (fun _ => rfl) fun i => by simp
  have h1 := (hf'.absVal_sub_lt_and_le_one hπ).1
  rw [map_zero, sub_zero] at h1
  have h2 : absVal (ℓ.act K.val 0 g - K.val g) < absVal (K.val g) := hℓ K.val 0 hP hs g hg
  rw [hact K.val hP 0 hs, ← hπdef,
    show K.val g * (K.val c + f' π) - K.val g = K.val g * ((K.val c - 1) + f' π) by ring,
    map_mul] at h2
  have hg0 : 0 < absVal (K.val g) := by
    rw [Valuation.pos_iff]
    exact fun h => hg (K.val.injective (h.trans (map_zero _).symm))
  have h3 := (mul_lt_iff_lt_one_right hg0).1 h2
  have h4 := Valuation.map_sub absVal (K.val c - 1 + f' π) (f' π)
  rw [add_sub_cancel_right] at h4
  exact h4.trans_lt (max_lt h3 h1)

end Letter.HenselianPointAction

end Singularity.Charts
