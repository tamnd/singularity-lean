/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.TerminalPairInvariants
import Singularity.Monomialization.OneVariable.BaseChange
import Singularity.Monomialization.OneVariable.ResolvingChart
import Singularity.Monomialization.Wild.ReducedPoly

/-!
# The new state of the outside case

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook. The third claim
gives a function field `l'` with the invariants of `l`, an element `ζ` transcendental over `l'`
with `|ζ| = 1`, and `l(U)^h = l'(ζ)^h`; the second claim gives a nonzero `ψ'` over `l'` with
`p pot(l', ζ, ψ') ≤ pot(l, U, ψ)`. This file recentres `ζ` to a state over `l'` and gets the good
charts for that state from the induction hypothesis of Statement O.

* `exists_isState_sub_of_henselizationIn_eq`: there is `c' ∈ l'` with `(l', ζ - c')` a state,
  where `c' = 0` (a unit start) or `|ζ - c'| < 1`. If no element of `l'` is closer than `1` to
  `ζ`, then `ζ` itself is a unit start; otherwise such an element gives a small start. The rational
  rank and the residue transcendence degree of `l'(ζ - c') = l'(ζ)` are those of `l'(ζ)^h`, that
  is of `l(U)^h`, that is of `l`, that is of `l'`.
* `resolvingChartsExist_sub_of_pot_le`: the hypothesis on charts in Statement 16.5.6 gives
  `RC(l', ζ - c', ψ'(Y + c'))`, since the translate has the same potential as `ψ'` at `ζ`.
* `exists_outsideNewState`: the two results on top of the second and third claims, for the
  exchanged field and the new coordinate of a monomial chart.

What is left of the fourth claim is to carry a resolving chart for the new state back to one for
`(l, U, ψ; A, Ψ)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section NewState

variable {l l' : IntermediateField k (HahnSeries ℝ κ)} {U ζ : HahnSeries ℝ κ}

/-- The new state of the outside case. Let `(l, U)` be a state and `l'` a function field with the
rational rank and the residue transcendence degree of `l`, and let `ζ` be transcendental over `l'`
with `|ζ| = 1` and `l(U)^h = l'(ζ)^h`. Then `(l', ζ - c')` is a state for some `c' ∈ l'` with
`c' = 0` or `|ζ - c'| < 1`. -/
theorem exists_isState_sub_of_henselizationIn_eq (hU : IsState l U) (hl' : IsFunctionFieldIn l')
    (hζ : Transcendental l' ζ) (hζ1 : absVal ζ = 1) (hrr : ratRank l' = ratRank l)
    (hs : Charts.residueTrdeg l' = Charts.residueTrdeg l)
    (hh : henselizationIn (adjoinOne l U) = henselizationIn (adjoinOne l' ζ)) :
    ∃ c' : l', IsState l' (ζ - (c' : HahnSeries ℝ κ)) ∧
      ((c' : HahnSeries ℝ κ) = 0 ∨ absVal (ζ - (c' : HahnSeries ℝ κ)) < 1) := by
  have hst : ∀ c' : l', (absVal (ζ - (c' : HahnSeries ℝ κ)) < 1 ∨
      (absVal (ζ - (c' : HahnSeries ℝ κ)) = 1 ∧
        ∀ c ∈ l', 1 ≤ absVal (ζ - (c' : HahnSeries ℝ κ) - c))) →
      IsState l' (ζ - (c' : HahnSeries ℝ κ)) := fun c' hlt => by
    refine ⟨hl', fun h => hζ ?_, ?_, ?_, hlt⟩
    · have h' := h.add (isAlgebraic_algebraMap (R := l') c')
      rwa [IntermediateField.algebraMap_apply, sub_add_cancel] at h'
    · rw [adjoinOne_sub_eq c'.2, ← ratRank_henselizationIn (adjoinOne l' ζ), ← hh,
        ratRank_henselizationIn, hU.ratRank_eq, hrr]
    · rw [adjoinOne_sub_eq c'.2, ← residueTrdeg_henselizationIn (adjoinOne l' ζ), ← hh,
        residueTrdeg_henselizationIn, hU.residueTrdeg_eq, hs]
  by_cases hc : ∃ c ∈ l', absVal (ζ - c) < 1
  · obtain ⟨c, hcl, hlt⟩ := hc
    exact ⟨⟨c, hcl⟩, hst ⟨c, hcl⟩ (Or.inl hlt), Or.inr hlt⟩
  · push Not at hc
    refine ⟨0, hst 0 (Or.inr ⟨?_, fun c hcl => ?_⟩), Or.inl rfl⟩
    · rw [ZeroMemClass.coe_zero, sub_zero, hζ1]
    · rw [ZeroMemClass.coe_zero, sub_zero]
      exact hc c hcl

/-- The hypothesis on charts in Statement 16.5.6 applied to the new state: if `(l', ζ - c')` is
a state of transcendence degree `d` and `p pot(l', ζ, ψ') ≤ pot(l, U, ψ)` for a nonzero `ψ'`,
then `RC(l', ζ - c', ψ'(Y + c'))`. -/
theorem resolvingChartsExist_sub_of_pot_le {p d : ℕ} {ψ : Polynomial l} {ψ' : Polynomial l'}
    {c' : l'}
    (hRC : ∀ (l'' : IntermediateField k (HahnSeries ℝ κ)) (U'' : HahnSeries ℝ κ),
      IsState l'' U'' → Algebra.trdeg k l'' = d → ∀ ψ'' : Polynomial l'', ψ'' ≠ 0 →
        p * pot l'' U'' ψ'' ≤ pot l U ψ → ResolvingChartsExist l'' U'' ψ'')
    (hs : IsState l' (ζ - (c' : HahnSeries ℝ κ))) (hd : Algebra.trdeg k l' = d) (hψ' : ψ' ≠ 0)
    (hpot : p * pot l' ζ ψ' ≤ pot l U ψ) :
    ResolvingChartsExist l' (ζ - (c' : HahnSeries ℝ κ)) (ψ'.comp (X + C c')) :=
  hRC l' _ hs hd _ (by rwa [Ne, comp_X_add_C_eq_zero_iff]) (by rwa [pot_comp_X_add_C])

end NewState

section Outside

variable [IsAlgClosed (HahnSeries ℝ κ)] {p i : ℕ} [hp : Fact p.Prime] [CharP k p]
  {l : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {U : HahnSeries ℝ κ}
  {g : Fin C.r → ℤ} {m : Fin C.r}

/-- Good charts for the new state of the outside case, on the second and third claims after
Statement 16.5.6. Let `C` be a monomial chart of a state `(l, U)` of transcendence degree `d`,
`c_0 ∈ l` with `|U - c_0|` outside the value set of `l`, and let the unit monomials at
`U - c_0` be the powers of `(U - c_0)^{p^i} x^{-g}`, with `A g_m + B p^i = 1`. Assume the
hypothesis on charts of Statement 16.5.6 for `ψ`. Then for some `θ_1`, the exchanged field
`l' = exchangedFieldOut C (U - c_0) g (p^i) m θ_1` and the new coordinate `ζ` satisfy
`l(U)^h = l'(ζ)^h`, and if `ψ ≠ 0` has monomial coefficients at `c_0` there are a nonzero `ψ'`
over `l'` with coefficients of absolute value at most `1` and `p pot(l', ζ, ψ') ≤ pot(l, U, ψ)`,
and `c' ∈ l'` with `c' = 0` or `|ζ - c'| < 1`, such that `(l', ζ - c')` is a state of
transcendence degree `d` and `RC(l', ζ - c', ψ'(Y + c'))` holds. -/
theorem exists_outsideNewState (hC : IsMonomialChart l C) (hU : IsState l U) {d : ℕ}
    (hd : Algebra.trdeg k l = d) {c₀ : l}
    (hv : absVal (U - (c₀ : HahnSeries ℝ κ)) ∉ valueSet l) (hi : 1 ≤ i)
    (hker : ∀ b, absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) b) = 1 ↔
      ∃ t : ℤ, b = t • (((p ^ i : ℕ) : ℤ), -g))
    (hAB : Int.gcdA (g m) (p ^ i : ℕ) * g m + Int.gcdB (g m) (p ^ i : ℕ) * (p ^ i : ℕ) = 1)
    {ψ : Polynomial l}
    (hRC : ∀ (l'' : IntermediateField k (HahnSeries ℝ κ)) (U'' : HahnSeries ℝ κ),
      IsState l'' U'' → Algebra.trdeg k l'' = d → ∀ ψ'' : Polynomial l'', ψ'' ≠ 0 →
        p * pot l'' U'' ψ'' ≤ pot l U ψ → ResolvingChartsExist l'' U'' ψ'') :
    ∃ θ₁ : HahnSeries ℝ κ, ∃ (l' : IntermediateField k (HahnSeries ℝ κ)) (ζ : HahnSeries ℝ κ),
      l' = exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁ ∧
      ζ = adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) ∧
      Algebra.trdeg k l' = d ∧ henselizationIn (adjoinOne l U) = henselizationIn (adjoinOne l' ζ) ∧
      (ψ ≠ 0 → (∀ n ∈ (ψ.comp (X + Polynomial.C c₀)).support,
        Charts.IsMonomial C ((ψ.comp (X + Polynomial.C c₀)).coeff n : HahnSeries ℝ κ)) →
        ∃ (ψ' : Polynomial l') (c' : l'), ψ' ≠ 0 ∧
          (∀ j, absVal (ψ'.coeff j : HahnSeries ℝ κ) ≤ 1) ∧ p * pot l' ζ ψ' ≤ pot l U ψ ∧
          IsState l' (ζ - (c' : HahnSeries ℝ κ)) ∧
          ((c' : HahnSeries ℝ κ) = 0 ∨ absVal (ζ - (c' : HahnSeries ℝ κ)) < 1) ∧
          ResolvingChartsExist l' (ζ - (c' : HahnSeries ℝ κ)) (ψ'.comp (X + Polynomial.C c'))) := by
  obtain ⟨θ₁, hl', htd, hrr, hs, hζ, hh, hred⟩ :=
    exists_reducedPoly_exchangedFieldOut hC hU hv hi hker hAB
  have hζ1 : absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) = 1 :=
    (hker _).2 ⟨1, (one_smul _ _).symm⟩
  obtain ⟨c', hst, hc'⟩ :=
    exists_isState_sub_of_henselizationIn_eq hU hl' hζ hζ1 hrr hs hh
  refine ⟨θ₁, _, _, rfl, rfl, htd.trans hd, hh, fun hψ hφ => ?_⟩
  obtain ⟨ψ', h0, h1, hpot⟩ := hred ψ hψ hφ
  exact ⟨ψ', c', h0, h1, hpot, hst, hc',
    resolvingChartsExist_sub_of_pot_le hRC hst (htd.trans hd) h0 hpot⟩

end Outside

end Singularity.Monomialization
