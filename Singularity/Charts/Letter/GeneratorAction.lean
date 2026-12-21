/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.PointAction
import Singularity.Charts.Letter.Spec.Defs
import Singularity.Charts.Tower.Overconvergent

/-!
# Henselian point actions from their values on generators

Let `act` send a point `P` of `K` over `k` and a parameter `s` to a point `act P s` of `K`. Say
that `act` is Henselian at `x ∈ K` when `act P s x = G (P, s)` for a Henselian function `G` of the
small constants of `(unitBall K)[X]`, at every point `P` and every `s` with `|s| ≤ 1`. Since each
`act P s` is a `k`-algebra map, the elements where `act` is Henselian form a `k`-subalgebra. If
moreover `act` keeps the leading terms of the inclusion at one Gauss parameter of radius `1`, the
overconvergent evaluation divides `act P s x - P x` by `P x` for each nonzero `x` of the unit ball,
and a quotient `a / b` of such elements gives the `hens` field of a `HenselianPointAction`.

## Main results

* `Charts.Letter.IsHenselianAt`: the action is Henselian at `x`.
* `Charts.Letter.IsHenselianAt.of_mem_adjoin`: from a finite set to its `k`-algebra.
* `Charts.Letter.exists_eq_mul_of_isHenselianAt`: `act P s x = P x · g (P, s)` with `g` of
  residue `1`.
* `Charts.Letter.exists_henselianPointAction_of_isHenselianAt`: the action of a Henselian point
  action with one parameter.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts.Letter

open HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)}

/-- The action `act` is Henselian at `x ∈ K`: some Henselian function `G`, with some residue, for
the small constants of `(unitBall K)[X]`, gives `act P s x = G (P, s)` at every point `P` over `k`
and every `s` with `|s| ≤ 1`. -/
def IsHenselianAt
    (act : (K →ₐ[k] HahnSeries ℝ κ) → (Fin 1 → HahnSeries ℝ κ) → (K →ₐ[k] HahnSeries ℝ κ))
    (x : K) : Prop :=
  ∃ (G : (MvPolynomial (Fin 1) (unitBall K) →+* HahnSeries ℝ κ) → HahnSeries ℝ κ)
    (r : MvPolynomial (Fin 1) (unitBall K)), IsHenselFun (ballCIdeal (unitBall K) 1) G r ∧
    ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin 1 → HahnSeries ℝ κ), IsPt P →
      (∀ i, absVal (s i) ≤ 1) →
      act P s x = G (evalPt ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) s)

variable {act : (K →ₐ[k] HahnSeries ℝ κ) → (Fin 1 → HahnSeries ℝ κ) → (K →ₐ[k] HahnSeries ℝ κ)}

/-- An action that is Henselian at each element of a finite set `A` is Henselian at each element
of the `k`-algebra of `A`. -/
theorem IsHenselianAt.of_mem_adjoin {A : Finset K}
    (hA : ∀ x ∈ A, IsHenselianAt act x) {x : K} (hx : x ∈ Algebra.adjoin k (A : Set K)) :
    IsHenselianAt act x := by
  have hcl := henselFun_closure κ _ (ballCIdeal (unitBall K) 1)
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hA x hx
  | algebraMap c =>
    have hc : algebraMap k K c ∈ unitBall K :=
      (Valuation.mem_integer_iff _ _).2 (absVal_C_le_one (algebraMap k κ c))
    refine ⟨fun π => π (C ⟨algebraMap k K c, hc⟩), C ⟨algebraMap k K c, hc⟩,
      isHenselFun_apply _, fun P s _ _ => ?_⟩
    simp [evalPt_apply]
  | add x y _ _ hx hy =>
    obtain ⟨G₁, r₁, h₁, e₁⟩ := hx
    obtain ⟨G₂, r₂, h₂, e₂⟩ := hy
    exact ⟨_, _, hcl.add h₁ h₂, fun P s hP hs => by rw [map_add, e₁ P s hP hs, e₂ P s hP hs]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨G₁, r₁, h₁, e₁⟩ := hx
    obtain ⟨G₂, r₂, h₂, e₂⟩ := hy
    exact ⟨_, _, hcl.mul h₁ h₂, fun P s hP hs => by rw [map_mul, e₁ P s hP hs, e₂ P s hP hs]⟩

/-- **Division by the point.** If `act` keeps the leading terms of the inclusion at a Gauss
parameter of radius `1` and is Henselian at `x ≠ 0` with `|x| ≤ 1`, then
`act P s x = P x · g (P, s)` for a Henselian `g` with residue `1`. The function `G - x` is
Henselian and smaller than `|x|` at the Gauss point, so the overconvergent evaluation with `ϖ = x`
and `ν = 1` divides it by `P x`. -/
theorem exists_eq_mul_of_isHenselianAt
    (hL : ∃ r : K, r ≠ 0 ∧ absVal (r : HahnSeries ℝ κ) < 1) {s₀ : Fin 1 → HahnSeries ℝ κ}
    (hs₀ : IsGaussTuple K s₀ 1) (hgr : SameGraded K.val (act K.val s₀)) {x : K}
    (hx1 : absVal (x : HahnSeries ℝ κ) ≤ 1) (hx : IsHenselianAt act x) (hx0 : x ≠ 0) :
    ∃ g : (MvPolynomial (Fin 1) (unitBall K) →+* HahnSeries ℝ κ) → HahnSeries ℝ κ,
      IsHenselFun (ballCIdeal (unitBall K) 1) g 1 ∧
      ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin 1 → HahnSeries ℝ κ), IsPt P →
        (∀ i, absVal (s i) ≤ 1) →
        act P s x = P x * g (evalPt ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) s) := by
  obtain ⟨G, r, hG, hGe⟩ := hx
  have hxb : x ∈ unitBall K := (Valuation.mem_integer_iff _ _).2 hx1
  have hcl := henselFun_closure κ _ (ballCIdeal (unitBall K) 1)
  have hf := hcl.add hG (hcl.neg (isHenselFun_apply (C ⟨x, hxb⟩)))
  have hθ : absVal (G (evalPt ((algebraMap K (HahnSeries ℝ κ)).comp (unitBall K).subtype) s₀) +
      -evalPt ((algebraMap K (HahnSeries ℝ κ)).comp (unitBall K).subtype) s₀ (C ⟨x, hxb⟩)) <
      absVal (((⟨x, hxb⟩ : unitBall K) : K) : HahnSeries ℝ κ) := by
    have e := hGe K.val s₀ (fun _ => rfl) fun i => (hs₀.absVal_eq i).le
    rw [evalPt_apply, eval₂_C, ← sub_eq_add_neg]
    exact (congrArg (fun z => absVal (z - (x : HahnSeries ℝ κ))) e).symm.trans_lt (hgr x hx0)
  obtain ⟨ρ, hρ, hO⟩ := overconvergentEvaluation κ k K 1 _ ⟨_, hf⟩ _ (isIsometricPt_inclusion _) s₀
    (isGaussPt_of_isGaussTuple hs₀) _ le_rfl ⟨x, hxb⟩ hθ hL
  obtain ⟨S, hS1, hS⟩ := hO 1 (hρ.trans_eq (by simp))
  obtain ⟨f', hf', hff'⟩ := hS (unitBall K) le_rfl fun y hy => (Valuation.mem_integer_iff _ _).2
    (hS1 y hy)
  have hg := hcl.add (isHenselFun_apply 1) hf'
  rw [add_zero] at hg
  refine ⟨fun π => 1 + f' π, hcl.congr hg fun π _ => by simp, fun P s hP hs => ?_⟩
  have e : G (evalPt ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) s) +
      -evalPt ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) s (C ⟨x, hxb⟩) =
      ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) ⟨x, hxb⟩ *
        f' (evalPt ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) s) := by
    have e₁ := hff' ((P : K →+* HahnSeries ℝ κ).comp (unitBall K).subtype) (fun r => hP r) s hs
    simp only [map_one, one_mul] at e₁
    exact e₁
  rw [evalPt_apply, eval₂_C] at e
  change _ + -P x = P x * _ at e
  dsimp only
  rw [hGe P s hP hs]
  linear_combination e

/-- **The generic presentation lemma.** An action on the points of `K` that is Henselian at each
element of a unit-ball generating set and keeps the leading terms of the inclusion at one Gauss
parameter of radius `1` is the action of a Henselian point action with one parameter: each
`f ≠ 0` is `a / b` with `a` and `b` in the algebra of the generators, so
`act P s f = P f · g_a g_b⁻¹` with residue `1`. -/
theorem exists_henselianPointAction_of_isHenselianAt
    (hL : ∃ r : K, r ≠ 0 ∧ absVal (r : HahnSeries ℝ κ) < 1) {s₀ : Fin 1 → HahnSeries ℝ κ}
    (hs₀ : IsGaussTuple K s₀ 1) (hgr : SameGraded K.val (act K.val s₀)) {A : Finset K}
    (hA : IsUnitBallGenerating K A) (hG : ∀ x ∈ A, IsHenselianAt act x) :
    ∃ ℓ : HenselianPointAction K 1, ℓ.act = act := by
  have hcl := henselFun_closure κ _ (ballCIdeal (unitBall K) 1)
  have hball : ∀ x ∈ Algebra.adjoin k (A : Set K), absVal (x : HahnSeries ℝ κ) ≤ 1 :=
    fun x hx => (Valuation.mem_integer_iff _ _).1 (Algebra.adjoin_induction
      (p := fun x _ => x ∈ unitBall K)
      (fun x hx => (Valuation.mem_integer_iff _ _).2 (hA.1 x hx))
      (fun c => (Valuation.mem_integer_iff _ _).2 (absVal_C_le_one (algebraMap k κ c)))
      (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx)
  refine ⟨{ act := act, hens := fun f hf => ?_ }, rfl⟩
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2 f
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hf (zero_div b)
  obtain ⟨ga, hga, ea⟩ :=
    exists_eq_mul_of_isHenselianAt hL hs₀ hgr (hball a ha) (.of_mem_adjoin hG ha) ha0
  obtain ⟨gb, hgb, eb⟩ :=
    exists_eq_mul_of_isHenselianAt hL hs₀ hgr (hball b hb) (.of_mem_adjoin hG hb) hb0
  have h1 : (1 : MvPolynomial (Fin 1) (unitBall K)) * 1 - 1 ∈ ballCIdeal (unitBall K) 1 := by
    simp
  have hg := hcl.mul hga (hcl.inv hgb h1)
  refine ⟨1, by simp, fun π => ga π * (gb π)⁻¹, by simpa only [mul_one, C_1] using hg,
    fun P s hP hs => ?_⟩
  rw [map_div₀, ea P s hP hs, eb P s hP hs, map_div₀]
  ring

end Singularity.Charts.Letter
