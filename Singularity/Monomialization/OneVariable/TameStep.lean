/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.LocalMonomialization
import Singularity.Monomialization.Main.Bookkeeping
import Singularity.Monomialization.OneVariable.Recentre

/-!
# The tame step

Section 15.5 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`: Theorem 15.5.3, the tame step. If `(a, 0)` is a Krasner pair for the state `(l, U)`, the induction hypothesis for the state `(l(a), U - a)` of smaller measure gives resolving charts over `l(a)`, recentring (Lemma 15.2.4) moves them to `U`, Lemma 15.5.1(b) makes them small, and Lemma 15.5.2 descends from `l(a)` to `l`.

## Main definitions

* `SmallChartsOfPowerApproximation k κ p`: Lemma 15.5.1(b).
* `DescentFromAdjoin k κ p`: Lemma 15.5.2.

## Main results

* `IsKrasnerPair.resolvingChartsExist`: Steps 5 and 6 of Theorem 15.5.3, from Lemmas 15.5.1(b) and 15.5.2, for a Krasner pair `(a, j)` of any level. The proof of Theorem 17.3.2 uses it in case W-out.
* `IsKrasnerPair.resolvingChartsExist_of_tame`: Theorem 15.5.3, for `κ` algebraically closed, using (H1).

## What is not proved

Lemmas 15.5.1(b) and 15.5.2 are named inputs, and the book proves both of them. The tame step takes them as hypotheses. It uses the inclusion (H1) of Proposition 13.3.2 (`exists_absVal_sub_lt_of_mem_henselizationIn`).
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]

/-- Lemma 15.5.1(b), smallness, in the big field `Ω = κ((t^ℝ))`: let `l` be a function field in `Ω`, `U ∈ Ω` transcendental over `l` with `|U| ≤ 1`, `ψ ∈ l[Y]` non-zero, `ρ ≤ 1`, and `(a, j)` a minimal power approximation of `U` over `l` at radius `ρ`, with `q = p^j`; if `|U| = 1`, let `ρ = 1`. Suppose that for every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there are a resolving chart `C` for `(l, U, ψ; A, Ψ)` and a monomial `β` of `C` with `|β| < ρ^q` and `(U^q - a) / β ∈ R_C`. Then for every `h ∈ l[Y]` small integral at `U` there is such a chart that is also small for `h`. The book proves it, and the main line does not prove it yet. -/
def SmallChartsOfPowerApproximation (p : ℕ) : Prop :=
  ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsFunctionFieldIn l →
    Transcendental l U → absVal U ≤ 1 → ∀ ψ : Polynomial l, ψ ≠ 0 →
      ∀ (ρ : ℝ≥0) (a : HahnSeries ℝ κ) (j : ℕ), ρ ≤ 1 → IsMinimalPowerApproximation p l U ρ a j →
        (absVal U = 1 → ρ = 1) →
        (∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
          ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
            ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C ∧
              IsMonomial C β ∧ absVal β < ρ ^ p ^ j ∧ (U ^ p ^ j - a) / β ∈ C.ring) →
        ∀ h : Polynomial l, IsSmallIntegral l U h →
          ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
            ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
              ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C ∧
                IsSmallFor C (Polynomial.aeval U h) ∧ IsMonomial C β ∧ absVal β < ρ ^ p ^ j ∧
                (U ^ p ^ j - a) / β ∈ C.ring

/-- Lemma 15.5.2, descent from `l(a)`, in the big field `Ω = κ((t^ℝ))`: let `(l, U)` be a state such that `l` has LM, and `ψ ∈ l[Y]` non-zero. Let `a ∈ Ω` be separable over `l`, with the same minimal polynomial `f` over `l` and over `l^h`. Let `ρ ≤ 1` be such that `a` is an isolated simple root of `f` at radius `ρ`, and let `q = p^j` with `|U^q - a| < ρ`. Assume that for every `h ∈ l[Y]` small integral at `U`, every affine model `A'` of `l(a)` and every finite `Ψ' ⊆ l(a)^×` there are a resolving chart `C'` for `(l(a), U, ψ; A', Ψ')`, small for `h`, and a monomial `β` of `C'` with `|β| < ρ` and `(U^q - a) / β ∈ R_{C'}`. Then `RC(l, U, ψ)` holds. The book proves it, and the main line does not prove it yet. -/
def DescentFromAdjoin (p : ℕ) : Prop :=
  ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsState l U → HasLM l →
    ∀ ψ : Polynomial l, ψ ≠ 0 → ∀ a : HahnSeries ℝ κ, IsSeparable l a →
      (minpoly (henselizationIn l) a).natDegree = (minpoly l a).natDegree →
      ∀ (ρ : ℝ≥0) (j : ℕ), ρ ≤ 1 →
        IsIsolatedSimpleRoot ((minpoly l a).map (algebraMap l (HahnSeries ℝ κ))) a ρ →
        absVal (U ^ p ^ j - a) < ρ →
        (∀ h : Polynomial l, IsSmallIntegral l U h →
          ∀ A' : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn (adjoinOne l a) A' →
            ∀ Ψ' : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ', f ∈ adjoinOne l a ∧ f ≠ 0) →
              ∃ (C' : Chart k κ) (β : HahnSeries ℝ κ),
                IsResolvingChart (adjoinOne l a) U
                  (ψ.map (IntermediateField.inclusion (le_adjoinOne l a) : l →+* adjoinOne l a))
                  A' Ψ' C' ∧
                IsSmallFor C' (Polynomial.aeval U h) ∧ IsMonomial C' β ∧ absVal β < ρ ∧
                (U ^ p ^ j - a) / β ∈ C'.ring) →
        ResolvingChartsExist l U ψ

variable {k κ}

variable {F F' l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

/-- A polynomial over `F ⊆ F'` small integral at `U` stays small integral when read over `F'`. -/
theorem IsSmallIntegral.map_inclusion {g : Polynomial F} (hg : IsSmallIntegral F U g)
    (h : F ≤ F') : IsSmallIntegral F' U (g.map (IntermediateField.inclusion h : F →+* F')) :=
  ⟨fun i => by rw [Polynomial.coeff_map]; exact hg.1 i, by rw [aeval_map_inclusion]; exact hg.2⟩

/-- Steps 5 and 6 of Theorem 15.5.3, smallness and descent, for a Krasner pair `(a, j)` of any level, with `δ = dist(U, l)`, `q = p^j` and `l` with LM: if for every affine model `A'` of `l(a)` and every finite `Ψ' ⊆ l(a)^×` there are a resolving chart `C` for `(l(a), U, ψ; A', Ψ')` and a monomial `β` of `C` with `|β| < δ^q` and `(U^q - a) / β ∈ R_C`, then `RC(l, U, ψ)` holds. Lemma 15.5.1(b) makes the charts small, and Lemma 15.5.2 descends from `l(a)` to `l`. -/
theorem IsKrasnerPair.resolvingChartsExist {p j : ℕ} {a : HahnSeries ℝ κ}
    (h1551 : SmallChartsOfPowerApproximation k κ p) (h152 : DescentFromAdjoin k κ p)
    (hK : IsKrasnerPair p l U a j) (hLM : HasLM l) {ψ : Polynomial l} (hψ : ψ ≠ 0)
    (hC : ∀ A' : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn (adjoinOne l a) A' →
      ∀ Ψ' : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ', f ∈ adjoinOne l a ∧ f ≠ 0) →
        ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart (adjoinOne l a) U
            (ψ.map (IntermediateField.inclusion (le_adjoinOne l a) : l →+* adjoinOne l a))
            A' Ψ' C ∧
          IsMonomial C β ∧ absVal β < distance l U ^ p ^ j ∧ (U ^ p ^ j - a) / β ∈ C.ring) :
    ResolvingChartsExist l U ψ := by
  have hs := hK.isState
  have ha : IsAlgebraic l a := hK.isSeparable.isIntegral.isAlgebraic
  have hle := le_adjoinOne l a
  have hU1 := hs.absVal_le_one
  have hδ1 : distance l U ≤ 1 := distance_le_absVal.trans hU1
  -- Step 5: Lemma 15.5.1(b) over `l(a)`, at radius `δ`.
  have hsmall := h1551 (adjoinOne l a) U (isFunctionFieldIn_adjoinOne hs.isFunctionFieldIn a)
    (transcendental_adjoinOne hs.transcendental ha) hU1 _
    ((Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hψ) (distance l U) a j hδ1
    hK.isMinimalPowerApproximation hs.distance_eq_one hC
  -- Step 6: Lemma 15.5.2, at radius `δ^q`.
  refine h152 l U hs hLM ψ hψ a hK.isSeparable hK.natDegree_minpoly_henselizationIn
    (distance l U ^ p ^ j) j (pow_le_one₀ (by positivity) hδ1) hK.isIsolatedSimpleRoot
    hK.isMinimalPowerApproximation.2.1.2 fun g hg A' hA' Ψ' hΨ' => ?_
  obtain ⟨C, β, hC', hCg, hβ⟩ := hsmall _ (hg.map_inclusion hle) A' hA' Ψ' hΨ'
  rw [aeval_map_inclusion] at hCg
  exact ⟨C, β, hC', hCg, hβ⟩

/-- Theorem 15.5.3, the tame step, for `κ` algebraically closed, with Lemmas 15.5.1(b) and 15.5.2: let `(l, U)` be a state with `trdeg_k l = d`, let `ψ ∈ l[Y]` be non-zero with positive first measure entry, and let `(a, 0)` be a Krasner pair for `(l, U)`. Assume `LM_d(Ω)`, and `RC(l', U', ψ')` for every state `(l', U')` with `trdeg_k l' = d` and every non-zero `ψ' ∈ l'[Y]` with `μ(l', U', ψ') < μ(l, U, ψ)`. Then `RC(l, U, ψ)` holds. -/
theorem IsKrasnerPair.resolvingChartsExist_of_tame [IsAlgClosed κ]
    {p d : ℕ} (h1551 : SmallChartsOfPowerApproximation k κ p)
    (h152 : DescentFromAdjoin k κ p) (hLM : LMInDim k κ d) {a : HahnSeries ℝ κ}
    (hK : IsKrasnerPair p l U a 0) (hd : Algebra.trdeg k l = d) {ψ : Polynomial l}
    (hψ : ψ ≠ 0) (hn : 0 < (ofLex (measure l U ψ)).1)
    (IH : ∀ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ), IsState l' U' →
      Algebra.trdeg k l' = d → ∀ ψ' : Polynomial l', ψ' ≠ 0 →
        measure l' U' ψ' < measure l U ψ → ResolvingChartsExist l' U' ψ') :
    ResolvingChartsExist l U ψ := by
  have hs := hK.isState
  have ha : IsAlgebraic l a := hK.isSeparable.isIntegral.isAlgebraic
  have hUa := hK.absVal_sub_lt
  have hU1 := hs.absVal_le_one
  -- Step 1: the new state `(l(a), U - a)`, of transcendence degree `d`.
  have hs' : IsState (adjoinOne l a) (U - a) :=
    hs.adjoin_algebraic_sub ha (hUa.trans_le (distance_le_absVal.trans hU1))
  have hd' : Algebra.trdeg k (adjoinOne l a) = d := (trdeg_adjoinOne_of_isAlgebraic ha).trans hd
  -- Steps 2 and 3: the measure drops (Lemma 17.3.1(c)), and the induction hypothesis applies.
  have hRC := IH _ _ hs' hd' _
    (comp_X_add_C_ne_zero_iff.2 ((Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hψ))
    (hK.measure_comp_X_add_C_lt hn)
  -- Step 4: recentring at radius `δ`.
  refine hK.resolvingChartsExist h1551 h152 (hLM l hs.isFunctionFieldIn hd) hψ
    fun A' hA' Ψ' hΨ' => ?_
  obtain ⟨C, hC, β, hβ, hβδ, hUβ⟩ := resolvingChart_recentre
    (transcendental_adjoinOne hs.transcendental ha) _ ⟨a, mem_adjoinOne_self⟩ hUa
    distance_le_absVal hU1
    (fun A hA Ψ hΨ => (hRC 0 ⟨fun i => by simp, by simp⟩ A hA Ψ hΨ).imp fun _ h => h.1)
    A' hA' Ψ' hΨ'
  -- Steps 5 and 6.
  refine ⟨C, β, hC, hβ, ?_, ?_⟩
  · rwa [pow_zero, pow_one]
  · rwa [pow_zero, pow_one]

end Singularity.Monomialization
