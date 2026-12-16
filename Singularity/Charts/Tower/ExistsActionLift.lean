/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LiftAction
import Singularity.Charts.Tower.HensCharts.Eventually
import Singularity.Charts.Letter.Equivariant.Basic
import Singularity.Charts.GaussRadius
import Singularity.Charts.Proof.HenselFunClosure

/-!
# Henselian point actions lift along elements of absolute value close to `1`

Let `ℓ` be a Henselian point action of a function field `K` with local monomialization that keeps
the graded data, and let `C` be a monomial chart of `K`. There is `ρ < 1` such that for every
`ν ∈ K` with `ρ < |ν| < 1`, every monomial chart `C'` far enough up over `C` in which `ν` is an
adapted monomial carries a lift of `ℓ` from `C` to `C'` along `ν`.

The proof assembles the generator data of `Tower.LiftData`.

1. The ring of `C` has finitely many generators `S` (`Tower.exists_finset_generators`).
2. For `g ∈ S`, `ℓ.act P s g = P g · (P c_g + f'_g)` with `|c_g| = 1` and `f'_g` Henselian with
   residue `0` in the variables scaled by `P ν`, as soon as `ρ_g < |ν|`, over every subring of the
   closed unit ball that contains a finite set `S_g`
   (`Letter.HenselianPointAction.exists_act_eq_mul_near_one`). Put `ρ = max ρ_g`.
3. The finitely many elements of the `S_g` and the `c_g` lie in the ring of every monomial chart far
   enough up over `C` (`Tower.eventuallyDom_forall_mem_ring`).
4. On such a chart `C'`, `w_g = π c_g + f'_g` has residue `1`, since `|c_g - 1| < 1`
   (`Letter.HenselianPointAction.absVal_sub_one_lt`), and the lift of `Tower.LiftData` is an action
   lift (`Tower.LiftData.isActionLift`).

## Main results

* `Tower.ExistsActionLift`: the statement, under the standing hypotheses.
* `Tower.existsActionLift_of`: the proof, from the overconvergent evaluation.

This is item B4.4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Tower

open HenselFun
open Bridge (StandingHypotheses₁)
open Letter (HenselianPointAction PreservesSameGraded)

/-- B4.4. A same-graded letter lifts along monomials of value close to 1: there is ρ < 1 such that
for every ν ∈ K with ρ < |ν| < 1 some C₀ dominates C, and every monomial chart C' over C₀ in which ν
is adapted carries a lift T of ℓ from C to C' along ν. -/
def ExistsActionLift : Prop := StandingHypotheses₁.{u} fun k κ _ =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K → HasLM K →
    IsFull K →
  ∀ (C : Chart k κ), IsMonomialChart K C →
  ∀ (e : ℕ) (ℓ : HenselianPointAction K e), PreservesSameGraded ℓ →
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : K, ρ < absVal (ν : HahnSeries ℝ κ) → absVal (ν : HahnSeries ℝ κ) < 1 →
      ∃ C₀, IsMonomialChart K C₀ ∧ C₀.Dominates C ∧
        ∀ C', IsMonomialChart K C' → C'.Dominates C₀ → IsAdapted C' (ν : HahnSeries ℝ κ) →
          ∀ hν : ν ∈ chartSub K C', ∃ T, IsActionLift K ℓ C C' ⟨ν, hν⟩ T

/-- **Henselian point actions that keep the graded data lift along elements of absolute value close
to `1`**, given the overconvergent evaluation. The generators `S` of the ring of `C`, the units
`c_g` and the thresholds `ρ_g` of `exists_act_eq_mul_near_one` give `ρ = max ρ_g`. For `ν` above
`ρ`, the finite sets `S_g` and the `c_g` lie in the ring of every monomial chart `C'` far enough up,
and on such a chart the functions `π c_g + f'_g` are the generator data of a lift. -/
theorem existsActionLift_of
    (hO3 : ∀ (κ : Type u) [Field κ], OverconvergentEvaluation κ) : ExistsActionLift.{u} := by
  classical
  intro k κ p _ _ _ _ _ _ _ h0 h1 K hK hLM _ C hC e ℓ hℓ
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin e → HahnSeries ℝ κ, IsGaussTuple K s₀ 1 := by
    obtain ⟨ω, hω⟩ := exists_isGaussTuple h0 h1
      (Monomialization.trdeg_lt_aleph0_of_fg hK.1).le (fun _ : Fin e => (1 : ℝ≥0))
      fun _ => one_pos
    exact ⟨_, hω⟩
  obtain ⟨S, hSC, hz, hgen⟩ := exists_finset_generators hC.toIsRegularLocalChart
  choose c hc ρ hρ hO using fun g : S => ℓ.exists_act_eq_mul_near_one (henselFun_closure κ)
    (hO3 κ) hs₀ (Letter.exists_absVal_lt_one_of_isFunctionFieldIn hK) (g : K)
  refine ⟨Finset.univ.sup ρ, (Finset.sup_lt_iff zero_lt_one).2 fun g _ => hρ g,
    fun ν hρν hν1 => ?_⟩
  have hν0 : ν ≠ 0 := by
    rintro rfl
    simp at hρν
  choose T hT1 hTR using fun g : S => hO g ⟨ν, (Valuation.mem_integer_iff _ _).2 hν1.le⟩
    ((Finset.le_sup (Finset.mem_univ g)).trans_lt hρν)
  set X : Finset (HahnSeries ℝ κ) :=
    Finset.univ.biUnion (fun g : S => (T g).image fun x : K => (x : HahnSeries ℝ κ)) ∪
      Finset.univ.image fun g : S => (((c g : K) : HahnSeries ℝ κ))
  have hX : ∀ x ∈ X, x ∈ K ∧ absVal x ≤ 1 := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨g, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨y.2, hT1 g y hy⟩
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨(c g : K).2, (hc g).le⟩
  obtain ⟨C₀, h₀, hd₀, hX₀⟩ := eventuallyDom_forall_mem_ring hLM hC X hX
  refine ⟨C₀, h₀, hd₀, fun C' hC' hd' had hν => ?_⟩
  have hdom : C'.Dominates C := hd'.trans_of_isMonomialChart hC' hd₀
  have hR : ∀ r : chartSub K C', absVal (((r : K) : HahnSeries ℝ κ)) ≤ 1 :=
    absVal_le_one_of_mem_chartSub hC'.toIsRegularLocalChart
  have hTC : ∀ g, (↑(T g) : Set K) ⊆ chartSub K C' := fun g y hy =>
    mem_chartSub.2 (hX₀ C' hC' hd' _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨g, Finset.mem_univ g, Finset.mem_image_of_mem _ hy⟩)))
  have hcC : ∀ g, (c g : K) ∈ chartSub K C' := fun g =>
    mem_chartSub.2 (hX₀ C' hC' hd' _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ g))))
  choose F hF hFact using fun g : S => hTR g (chartSub K C')
    (fun r hr => (Valuation.mem_integer_iff _ _).2 (hR ⟨r, hr⟩)) (hTC g)
  let w : S → (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) → HahnSeries ℝ κ :=
    fun g π => if (g : K) = 0 then 1 else π (MvPolynomial.C ⟨c g, hcC g⟩) + F g π
  have hw : ∀ g, IsHenselFun (ballCIdeal (chartSub K C') e) (w g) 1 := by
    intro g
    by_cases hg : (g : K) = 0
    · exact (isHenselFun_apply 1).congr fun π _ => by simp [w, hg]
    refine (((isHenselFun_apply (MvPolynomial.C ⟨(c g : K), hcC g⟩)).add (hF g)).of_sub_mem
      ?_).congr fun π _ => by simp [w, hg]
    have h := Letter.HenselianPointAction.absVal_sub_one_lt hℓ hg hR (hF g) (hFact g)
    rw [add_zero, ← map_one MvPolynomial.C, ← map_sub]
    exact C_mem_ballCIdeal (by simpa using h)
  let D : LiftData ℓ C C' ⟨ν, hν⟩ fun _ hx => hdom.1.1 hx :=
    { reg := hC'.toIsRegularLocalChart
      s₀ := s₀
      hs₀ := hs₀
      hν := hν0
      S := S
      mem := hSC
      gen := hgen
      w := w
      hw := hw
      hact := fun P s hP hs g => by
        by_cases hg : (g : K) = 0
        · simp [w, hg]
        rw [hFact g P hP s hs]
        simp [w, hg, extendPt]
        rfl }
  exact ⟨_, D.isActionLift hdom had.1 hz hC.z_ne_zero⟩

end Singularity.Charts.Tower
