/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ExistsPush
import Singularity.Charts.Tower.TowerData
import Singularity.Charts.Tower.ValueBetween

/-!
# The stable tower

The top statement of the tower part of the proof of Statement C. A tower record over a monomial
chart exists for the data of the equivariant flow letter together with extra letters, an affine
model, finite sets to be made adapted, a radius cap and a floor. Its pushed action fixes every
element that every family multiplies by a parameter and the distinguished family fixes.

## Main definitions

* `Tower.ExistsTowerOverChart`: for a pushed-action record there is a bottom chart, then a radius
  ceiling, and then for every admissible radius a tower record with the record's action.
* `Tower.ExistsStableTower`: the tower statement for the data of the equivariant flow letter.

## Main results

* `Tower.fixes_of_heq`: the fixing clause passes along an equality of parameter counts.
* `Tower.existsStableTower_of`: the assembly of `Tower.ExistsStableTower` from the pushed-action
  record, dense values and the tower over a chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The tower over a monomial chart. For a pushed-action record `P` of group-law families, letters
`ℓA` of the families, an affine model `A`, a finite `S₁ ⊆ K` and a floor `θ₀ < 1`, there is a
monomial chart `C₁` with monomial denominators over `A` in which `S₁` is adapted, and a ceiling
`ρ₁ > 1`. For every radius `ρA ∈ (1, ρ₁]` whose inverse is a value of `K`, every finite `Dn` with
`|d| ρA < 1` and every finite `S₂`, there is a tower record over `C₁` with the action of `P`, with
`ρA |νA| = 1`, with each `d / νA` and each element of `S₂` adapted in `C₂`, and with `θ₀ < θ`. -/
def ExistsTowerOverChart : Prop := Bridge.StandingHypotheses₁.{u} fun k κ p =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K → HasLM K →
    IsFull K → 0 < Monomialization.corank K → ¬ IsAddCyclic (orderGroup K) →
  ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ (n : ℕ) (FF : Fin n → Bridge.IsometricFamily K a), (∀ t, (FF t).IsGroupLaw) →
  ∀ (P : PushAxioms p K a FF) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction K 1),
    (∀ i, ∃ t j, IsLetterOfFamily (FF t) j (ℓA i)) →
  ∀ (A : Subalgebra k (HahnSeries ℝ κ)), IsAffineModelIn K A →
  ∀ S₁ : Finset (HahnSeries ℝ κ), (∀ x ∈ S₁, x ∈ K ∧ x ≠ 0) →
  ∀ θ₀ : ℝ≥0, θ₀ < 1 →
    ∃ C₁ : Chart k κ, IsMonomialChart K C₁ ∧ HasMonomialDenominators C₁ A ∧
      (∀ x ∈ S₁, IsAdapted C₁ x) ∧
      ∃ ρ₁ : ℝ≥0, 1 < ρ₁ ∧ ∀ ρA : ℝ≥0, 1 < ρA → ρA ≤ ρ₁ → (∃ r ∈ K, ρA * absVal r = 1) →
      ∀ Dn : Finset (HahnSeries ℝ κ), (∀ d ∈ Dn, d ∈ K ∧ d ≠ 0 ∧ absVal d * ρA < 1) →
      ∀ S₂ : Finset (HahnSeries ℝ κ), (∀ x ∈ S₂, x ∈ K ∧ x ≠ 0) →
        ∃ X : TowerData p K a FF ℓA, X.C₁ = C₁ ∧ X.e = P.e ∧ HEq X.Θ P.Θ ∧ HEq X.Θi P.Θi ∧
          X.ρA = ρA ∧ ρA * absVal ((X.νA : K) : HahnSeries ℝ κ) = 1 ∧
          (∀ d ∈ Dn, IsAdapted X.C₂ (d / ((X.νA : K) : HahnSeries ℝ κ))) ∧ θ₀ < X.θ ∧
          (∀ x ∈ S₂, IsAdapted X.C₂ x)

/-- The fixing clause passes from one pair of actions to another pair with an equal number of
parameters that agrees with it up to that equality. -/
theorem fixes_of_heq {K : IntermediateField k (HahnSeries ℝ κ)} {e e₁ : ℕ}
    {Θ Θi : HenselianPointAction K e} {Θ₁ Θi₁ : HenselianPointAction K e₁} (he : e = e₁)
    (h : HEq Θ Θ₁) (hi : HEq Θi Θi₁) {f : K}
    (H : ∀ Q s, IsPt Q → (∀ i, absVal (s i) ≤ 1) → Θ₁.act Q s f = Q f ∧ Θi₁.act Q s f = Q f) :
    ∀ Q s, IsPt Q → (∀ i, absVal (s i) ≤ 1) → Θ.act Q s f = Q f ∧ Θi.act Q s f = Q f := by
  subst he
  cases h
  cases hi
  exact H

/-- The stable tower. For a function field `K` with LM, full, of positive corank, with a non-cyclic
order group, a Gauss tuple `a` of radius `1`, group-law families `FF` with additive action data at
`(t₀, j₀)`, an element `ω ∈ K` as in the equivariant flow letter, letters `ℓA` of the families, an
affine model `A`, a finite `S₁ ⊆ K`, a cap `ρ₀ > 1`, a finite `Dn ⊆ K` with `|d| ρ₀ < 1` and a floor
`θ₀ < 1`: there are a monomial chart `C₁` over `A` in which `S₁` is adapted and a radius
`ρA ∈ (1, ρ₀]`, and for every finite `S₂` a tower record over `C₁` of radius `ρA` with
`ρA |νA| = 1`, each `d / νA` and each element of `S₂` adapted in `C₂`, at least one parameter and
`θ₀ < θ`, whose action and inverse fix every `f ∈ K` that every family multiplies by a parameter
and `FF t₀` fixes. -/
def ExistsStableTower : Prop := Bridge.StandingHypotheses₁.{u} fun k κ p =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K → HasLM K →
    IsFull K → 0 < Monomialization.corank K → ¬ IsAddCyclic (orderGroup K) →
  ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ (n : ℕ) (FF : Fin n → Bridge.IsometricFamily K a), (∀ t, (FF t).IsGroupLaw) →
  ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : AdditiveActionData (FF t₀) j₀) (ω : K),
    (∀ g : Polynomial k, g ≠ 0 → absVal ((Polynomial.aeval ω g : K) : HahnSeries ℝ κ) = 1) →
    (∀ t, (FF t).MulByParameterField ω) → (FF t₀).g ω = ω →
  ∀ (nA : ℕ) (ℓA : Fin nA → HenselianPointAction K 1),
    (∀ i, ∃ t j, IsLetterOfFamily (FF t) j (ℓA i)) →
  ∀ (A : Subalgebra k (HahnSeries ℝ κ)), IsAffineModelIn K A →
  ∀ S₁ : Finset (HahnSeries ℝ κ), (∀ x ∈ S₁, x ∈ K ∧ x ≠ 0) →
  ∀ ρ₀ : ℝ≥0, 1 < ρ₀ → ∀ Dn : Finset (HahnSeries ℝ κ),
    (∀ d ∈ Dn, d ∈ K ∧ d ≠ 0 ∧ absVal d * ρ₀ < 1) →
  ∀ θ₀ : ℝ≥0, θ₀ < 1 →
    ∃ (C₁ : Chart k κ) (ρA : ℝ≥0), IsMonomialChart K C₁ ∧ HasMonomialDenominators C₁ A ∧
      (∀ x ∈ S₁, IsAdapted C₁ x) ∧ 1 < ρA ∧ ρA ≤ ρ₀ ∧
      ∀ S₂ : Finset (HahnSeries ℝ κ), (∀ x ∈ S₂, x ∈ K ∧ x ≠ 0) →
        ∃ X : TowerData p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧
          ρA * absVal ((X.νA : K) : HahnSeries ℝ κ) = 1 ∧
          (∀ d ∈ Dn, IsAdapted X.C₂ (d / ((X.νA : K) : HahnSeries ℝ κ))) ∧ 1 ≤ X.e ∧
          (∀ x ∈ S₂, IsAdapted X.C₂ x) ∧ θ₀ < X.θ ∧
          ∀ f : K, (∀ t, (FF t).MulByParameterField f) → (FF t₀).g f = f →
            ∀ Q s, IsPt Q → (∀ i, absVal (s i) ≤ 1) → X.Θ.act Q s f = Q f ∧ X.Θi.act Q s f = Q f

/-- The stable tower from the pushed-action record, dense values and the tower over a chart: the
tower over a chart gives `C₁` and a ceiling `ρ₁`, dense values give `ρA ∈ (1, min ρ₀ ρ₁)` with
`1 / ρA` a value of `K`, and the record's fixing clause passes to the tower record. -/
theorem existsStableTower_of (_h35b : Letter.ExistsEquivariantFlowLetter.{u})
    (h1 : ExistsPushAxioms.{u}) (h2 : ExistsValueBetween.{u}) (h8 : ExistsTowerOverChart.{u}) :
    ExistsStableTower.{u} := by
  intro k κ p _ _ _ _ _ _ _ h₀ h₁ K hK hLM hF hc hr N a ha n FF hFF t₀ j₀ hA ω hω hmul hfix
    nA ℓA hℓA A hAm S₁ hS₁ ρ₀ hρ₀ Dn hDn θ₀ hθ₀
  obtain ⟨P, hP⟩ := h1 k κ p h₀ h₁ K hK N a ha n FF hFF t₀ j₀ hA ω hω hmul hfix
  obtain ⟨C₁, hC₁, hden, hS₁a, ρ₁, hρ₁, H⟩ :=
    h8 k κ p h₀ h₁ K hK hLM hF hc hr N a ha n FF hFF P nA ℓA hℓA A hAm S₁ hS₁ θ₀ hθ₀
  have hm : 1 < min ρ₀ ρ₁ := lt_min hρ₀ hρ₁
  have hm0 : 0 < min ρ₀ ρ₁ := zero_lt_one.trans hm
  obtain ⟨r, hrK, hlo, hhi⟩ :=
    h2 k κ p h₀ K hK hr (min ρ₀ ρ₁)⁻¹ 1 ((inv_lt_one₀ hm0).2 hm) le_rfl
  have hr0 : 0 < absVal r := lt_of_le_of_lt (by positivity) hlo
  have hlt : (absVal r)⁻¹ < min ρ₀ ρ₁ := inv_lt_of_inv_lt₀ hm0 hlo
  have h0 : (absVal r)⁻¹ ≤ ρ₀ := hlt.le.trans (min_le_left _ _)
  refine ⟨C₁, (absVal r)⁻¹, hC₁, hden, hS₁a, (one_lt_inv₀ hr0).2 hhi, h0, fun S₂ hS₂ => ?_⟩
  obtain ⟨X, hX₁, he, hΘ, hΘi, hρA, hν, hDnX, hθ, hS₂X⟩ :=
    H _ ((one_lt_inv₀ hr0).2 hhi) (hlt.le.trans (min_le_right _ _))
      ⟨r, hrK, inv_mul_cancel₀ hr0.ne'⟩ Dn
      (fun d hd => ⟨(hDn d hd).1, (hDn d hd).2.1,
        (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_lt (hDn d hd).2.2⟩) S₂ hS₂
  refine ⟨X, hX₁, hρA, hν, hDnX, he ▸ P.e_pos, hS₂X, hθ, fun f hf hf₀ => ?_⟩
  exact fixes_of_heq he hΘ hΘi (hP f hf hf₀)

end Singularity.Charts.Tower
