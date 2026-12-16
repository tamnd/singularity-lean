/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.LocalMonomialization
import Singularity.Monomialization.Main.Bookkeeping
import Singularity.Monomialization.OneVariable.Descent
import Singularity.Monomialization.OneVariable.Recentre

/-!
# The tame step

Section 15.5 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`: Theorem 15.5.3, the tame step. If `(a, 0)` is a Krasner pair for the state `(l, U)`, the induction hypothesis for the state `(l(a), U - a)` of smaller measure gives resolving charts over `l(a)`, recentring (Lemma 15.2.4) moves them to `U`, Lemma 15.5.1(b) makes them small, and Lemma 15.5.2 descends from `l(a)` to `l`.

## Main results

* `IsKrasnerPair.resolvingChartsExist`: Steps 5 and 6 of Theorem 15.5.3, from Lemma 15.5.1(b) (`resolvingChart_isSmallFor`) and Lemma 15.5.2 (`resolvingChartsExist_of_adjoin`), for a Krasner pair `(a, j)` of any level. The proof of Theorem 17.3.2 uses it in case W-out.
* `IsKrasnerPair.exists_data_resolvingChart`: the same steps pointwise, for one `h`, `A` and `Ψ`, with the model `A'` and the set `Ψ'` over `l(a)` at which a chart is needed.
* `IsKrasnerPair.exists_resolvingChart_isSmallFor_of_tame`: Theorem 15.5.3, for `κ` algebraically closed: resolving charts over `l(a)`, small for any `h`, with `U - a = β r` for a monomial `β` with `|β| < δ`.
* `IsKrasnerPair.resolvingChartsExist_of_tame`: the conclusion `RC(l, U, ψ)` of Theorem 15.5.3, for `κ` algebraically closed, using (H1).

Lemma 15.5.2 is proved from Proposition 13.3.4(c) (`exists_isMonomialChart_rescaledRoot`). The tame step uses the inclusion (H1) of Proposition 13.3.2 (`exists_absVal_sub_lt_of_mem_henselizationIn`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]

variable {k κ}

variable {F F' l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

/-- A polynomial over `F ⊆ F'` small integral at `U` stays small integral when read over `F'`. -/
theorem IsSmallIntegral.map_inclusion {g : Polynomial F} (hg : IsSmallIntegral F U g)
    (h : F ≤ F') : IsSmallIntegral F' U (g.map (IntermediateField.inclusion h : F →+* F')) :=
  ⟨fun i => by rw [Polynomial.coeff_map]; exact hg.1 i, by rw [aeval_map_inclusion]; exact hg.2⟩

/-- Steps 5 and 6 of Theorem 15.5.3, smallness and descent, for a Krasner pair `(a, j)` of any level, with `δ = dist(U, l)`, `q = p^j` and `l` with LM: if for every affine model `A'` of `l(a)` and every finite `Ψ' ⊆ l(a)^×` there are a resolving chart `C` for `(l(a), U, ψ; A', Ψ')` and a monomial `β` of `C` with `|β| < δ^q` and `(U^q - a) / β ∈ R_C`, then `RC(l, U, ψ)` holds. Lemma 15.5.1(b) makes the charts small, and Lemma 15.5.2, from Proposition 13.3.4(c), descends from `l(a)` to `l`. -/
theorem IsKrasnerPair.resolvingChartsExist [IsAlgClosed (HahnSeries ℝ κ)] {p j : ℕ} [ExpChar k p]
    {a : HahnSeries ℝ κ}
    (hK : IsKrasnerPair p l U a j) (hLM : HasLM l) {ψ : Polynomial l}
    (hC : ∀ A' : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn (adjoinOne l a) A' →
      ∀ Ψ' : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ', f ∈ adjoinOne l a ∧ f ≠ 0) →
        ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart (adjoinOne l a) U
            (ψ.map (IntermediateField.inclusion (le_adjoinOne l a) : l →+* adjoinOne l a))
            A' Ψ' C ∧
          IsMonomial C β ∧ absVal β < distance l U ^ p ^ j ∧ (U ^ p ^ j - a) / β ∈ C.ring) :
    ResolvingChartsExist l U ψ := by
  have hs := hK.isState
  have hle := le_adjoinOne l a
  have hU1 := hs.absVal_le_one
  have hδ1 : distance l U ≤ 1 := distance_le_absVal.trans hU1
  -- Step 5: Lemma 15.5.1(b) over `l(a)`, at radius `δ`.
  have hsmall := fun h => resolvingChart_isSmallFor p hU1 _ hK.isMinimalPowerApproximation
    hs.distance_eq_one hC (h := h)
  -- Step 6: Lemma 15.5.2, at radius `δ^q`.
  refine resolvingChartsExist_of_adjoin hs hLM hK.isSeparable
    hK.natDegree_minpoly_henselizationIn (pow_le_one₀ (by positivity) hδ1) hK.isIsolatedSimpleRoot
    hK.isMinimalPowerApproximation.2.1.2 fun g hg A' hA' Ψ' hΨ' => ?_
  obtain ⟨C, β, hC', hCg, hβ⟩ := hsmall _ (hg.map_inclusion hle) A' hA' Ψ' hΨ'
  rw [aeval_map_inclusion] at hCg
  exact ⟨C, β, hC', hCg, hβ⟩

/-- Steps 5 and 6 of Theorem 15.5.3, pointwise, for a Krasner pair `(a, j)` of any level, with `δ = dist(U, l)`, `q = p^j` and `l` with LM: for every `h ∈ l[Y]` small integral at `U`, every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there are an affine model `A'` of `l(a)` and a finite `Ψ' ⊆ l(a)^×` such that a resolving chart `C` for `(l(a), U, ψ; A', Ψ')` with a monomial `β` of `C` such that `|β| < δ^q` and `(U^q - a) / β ∈ R_C` gives a resolving chart for `(l, U, ψ; A, Ψ)` small for `h`. The data come from the pointwise Lemma 15.5.2 (`exists_data_resolvingChart_of_adjoin`), then the pointwise Lemma 15.5.1(b) (`exists_data_resolvingChart_isSmallFor`) at its model. -/
theorem IsKrasnerPair.exists_data_resolvingChart [IsAlgClosed (HahnSeries ℝ κ)] {p j : ℕ}
    [ExpChar k p] {a : HahnSeries ℝ κ} (hK : IsKrasnerPair p l U a j) (hLM : HasLM l)
    (ψ : Polynomial l) {h : Polynomial l} (hh : IsSmallIntegral l U h)
    (A : Subalgebra k (HahnSeries ℝ κ)) (hA : IsAffineModelIn l A)
    (Ψ : Finset (HahnSeries ℝ κ)) (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) :
    ∃ (A' : Subalgebra k (HahnSeries ℝ κ)) (Ψ' : Finset (HahnSeries ℝ κ)),
      IsAffineModelIn (adjoinOne l a) A' ∧ (∀ f ∈ Ψ', f ∈ adjoinOne l a ∧ f ≠ 0) ∧
      ∀ (C : Chart k κ) (β : HahnSeries ℝ κ),
        IsResolvingChart (adjoinOne l a) U
          (ψ.map (IntermediateField.inclusion (le_adjoinOne l a) : l →+* adjoinOne l a)) A' Ψ' C →
        IsMonomial C β → absVal β < distance l U ^ p ^ j → (U ^ p ^ j - a) / β ∈ C.ring →
        ∃ C₀ : Chart k κ, IsResolvingChart l U ψ A Ψ C₀ ∧ IsSmallFor C₀ (aeval U h) := by
  have hs := hK.isState
  have hle := le_adjoinOne l a
  have hU1 := hs.absVal_le_one
  have hδ1 : distance l U ≤ 1 := distance_le_absVal.trans hU1
  -- Lemma 15.5.2 at `(h, A, Ψ)`, at radius `δ^q`: the data `(A₁, Ψ₁)` over `l(a)`.
  obtain ⟨A₁, Ψ₁, hA₁, hΨ₁, H₂⟩ := exists_data_resolvingChart_of_adjoin (ψ := ψ) hs hLM
    hK.isSeparable hK.natDegree_minpoly_henselizationIn (pow_le_one₀ (by positivity) hδ1)
    hK.isIsolatedSimpleRoot hK.isMinimalPowerApproximation.2.1.2 hh A hA Ψ hΨ
  -- Lemma 15.5.1(b) over `l(a)` at `(h, A₁, Ψ₁)`, at radius `δ`.
  obtain ⟨Ψ', hΨ', H₁⟩ := exists_data_resolvingChart_isSmallFor p hU1 _
    hK.isMinimalPowerApproximation hs.distance_eq_one (hh.map_inclusion hle) A₁ Ψ₁ hΨ₁
  refine ⟨A₁, Ψ', hA₁, hΨ', fun C β hC hβ hβδ hUβ => ?_⟩
  obtain ⟨C', hC', hC'h, hβ', hβδ', hUβ'⟩ := H₁ C β hC hβ hβδ hUβ
  rw [aeval_map_inclusion] at hC'h
  exact H₂ C' β hC' hC'h hβ' hβδ' hUβ'

/-- Theorem 15.5.3, the tame step, the charts over `l(a)`, for `κ` algebraically closed: let `(l, U)` be a state with `trdeg_k l = d`, let `ψ ∈ l[Y]` be non-zero with positive first measure entry, and let `(a, 0)` be a Krasner pair for `(l, U)`, with `δ = dist(U, l)`. Assume `RC(l', U', ψ')` for every state `(l', U')` with `trdeg_k l' = d` and every non-zero `ψ' ∈ l'[Y]` with `μ(l', U', ψ') < μ(l, U, ψ)`. Then for every `h ∈ l(a)[Y]` small integral at `U`, every affine model `A'` of `l(a)` and every finite `Ψ' ⊆ l(a)^×` there is a resolving chart for `(l(a), U, ψ; A', Ψ')`, small for `h`, with `U - a = β r` for a monomial `β` with `|β| < δ` and `r ∈ R`.

Steps 1 to 3: `(l(a), U - a)` is a state of transcendence degree `d` and smaller measure (Lemma 17.3.1(c)), so the induction hypothesis gives resolving charts for it. Step 4: recentring (Lemma 15.2.4) at radius `δ` moves them to `U`. Step 5: Lemma 15.5.1(b) with `q = 1` makes them small for `h`. -/
theorem IsKrasnerPair.exists_resolvingChart_isSmallFor_of_tame [IsAlgClosed κ]
    {p d : ℕ} [ExpChar k p] {a : HahnSeries ℝ κ}
    (hK : IsKrasnerPair p l U a 0) (hd : Algebra.trdeg k l = d) {ψ : Polynomial l}
    (hψ : ψ ≠ 0) (hn : 0 < (ofLex (measure l U ψ)).1)
    (IH : ∀ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ), IsState l' U' →
      Algebra.trdeg k l' = d → ∀ ψ' : Polynomial l', ψ' ≠ 0 →
        measure l' U' ψ' < measure l U ψ → ResolvingChartsExist l' U' ψ')
    {h : Polynomial (adjoinOne l a)} (hh : IsSmallIntegral (adjoinOne l a) U h)
    (A' : Subalgebra k (HahnSeries ℝ κ)) (hA' : IsAffineModelIn (adjoinOne l a) A')
    (Ψ' : Finset (HahnSeries ℝ κ)) (hΨ' : ∀ f ∈ Ψ', f ∈ adjoinOne l a ∧ f ≠ 0) :
    ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart (adjoinOne l a) U
        (ψ.map (IntermediateField.inclusion (le_adjoinOne l a) : l →+* adjoinOne l a)) A' Ψ' C ∧
      IsSmallFor C (aeval U h) ∧ IsMonomial C β ∧ absVal β < distance l U ∧
      (U - a) / β ∈ C.ring := by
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
  have hrec := fun A hA Ψ hΨ => resolvingChart_recentre
    (transcendental_adjoinOne hs.transcendental ha) _ ⟨a, mem_adjoinOne_self⟩ hUa
    distance_le_absVal hU1
    (fun A hA Ψ hΨ => (hRC 0 ⟨fun i => by simp, by simp⟩ A hA Ψ hΨ).imp fun _ h => h.1) A hA Ψ hΨ
  -- Step 5: Lemma 15.5.1(b) with `q = 1`, at radius `δ`.
  obtain ⟨C, β, hC, hCh, hβ, hβδ, hUβ⟩ := resolvingChart_isSmallFor p hU1 _
    hK.isMinimalPowerApproximation hs.distance_eq_one (fun A hA Ψ hΨ => by
      obtain ⟨C, hC, β, hβ, hβδ, hUβ⟩ := hrec A hA Ψ hΨ
      exact ⟨C, β, hC, hβ, by rwa [pow_zero, pow_one], by rwa [pow_zero, pow_one]⟩)
    hh A' hA' Ψ' hΨ'
  rw [pow_zero, pow_one] at hβδ hUβ
  exact ⟨C, β, hC, hCh, hβ, hβδ, hUβ⟩

/-- Theorem 15.5.3, the tame step, for `κ` algebraically closed: under the hypotheses of `IsKrasnerPair.exists_resolvingChart_isSmallFor_of_tame` and `LM_d(Ω)`, `RC(l, U, ψ)` holds. This is Step 6, the descent from `l(a)` to `l` by Lemma 15.5.2, applied to the charts over `l(a)` for `h = 0`. -/
theorem IsKrasnerPair.resolvingChartsExist_of_tame [IsAlgClosed κ]
    {p d : ℕ} [ExpChar k p] (hLM : LMInDim k κ d)
    {a : HahnSeries ℝ κ}
    (hK : IsKrasnerPair p l U a 0) (hd : Algebra.trdeg k l = d) {ψ : Polynomial l}
    (hψ : ψ ≠ 0) (hn : 0 < (ofLex (measure l U ψ)).1)
    (IH : ∀ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ), IsState l' U' →
      Algebra.trdeg k l' = d → ∀ ψ' : Polynomial l', ψ' ≠ 0 →
        measure l' U' ψ' < measure l U ψ → ResolvingChartsExist l' U' ψ') :
    ResolvingChartsExist l U ψ := by
  refine hK.resolvingChartsExist (hLM l hK.isState.isFunctionFieldIn hd) fun A' hA' Ψ' hΨ' => ?_
  obtain ⟨C, β, hC, -, hβ, hβδ, hUβ⟩ := hK.exists_resolvingChart_isSmallFor_of_tame hd hψ hn IH
    (h := 0) ⟨fun i => by simp, by simp⟩ A' hA' Ψ' hΨ'
  exact ⟨C, β, hC, hβ, by rwa [pow_zero, pow_one], by rwa [pow_zero, pow_one]⟩

end Singularity.Monomialization
