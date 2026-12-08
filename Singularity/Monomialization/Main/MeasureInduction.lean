/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.TameStep
import Singularity.Monomialization.Statements

/-!
# The measure induction

Theorem 17.3.2 of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))` with `κ` algebraically closed: under `LM_d(Ω)` and Statements O and X in transcendence degree `d`, `RC(l, U, ψ)` holds for every state `(l, U)` with `trdeg_k l = d` and every non-zero `ψ ∈ l[Y]`.

The proof is the book's, by induction on the measure `μ(l, U, ψ)` (Lemma 15.1.4). If the first measure entry is `0`, Theorem 15.2.3 and Lemma 15.5.1 give the charts. Otherwise the distance `δ` is positive, Lemma 15.4.4(a) and Theorem 15.4.5 give a Krasner pair `(a, j)`, and there are three cases. In case T (`j = 0`) the tame step, Theorem 15.5.3 (`IsKrasnerPair.resolvingChartsExist_of_tame`), applies. In case W-out, `|U| < 1` by Proposition 15.4.6(c), Statement O applies to the state `(l(a), U)`, and Steps 5 and 6 of the tame step (`IsKrasnerPair.resolvingChartsExist`) make its charts small by Lemma 15.5.1(b) and descend from `l(a)` to `l` by Lemma 15.5.2. In case W-in, Statement X gives a state of smaller measure. Lemma 17.3.1(a) and (b) check that the measure drops in the wild cases.

## Main definitions

* `ResolvingChartOfPotentialZero k κ`: Theorem 15.2.3.
* `CloserAlgebraicExists k κ`: Lemma 15.4.4(a).
* `KrasnerPairExists k κ p`: Theorem 15.4.5.
* `MeasureInductionInputs k κ p`: the three results above, with Lemmas 15.5.1(b) (`SmallChartsOfPowerApproximation`) and 15.5.2 (`DescentFromAdjoin`) of `OneVariable/TameStep.lean`.

## Main results

* `IsKrasnerPair.not_isCaseWOut`: Proposition 15.4.6(c), no Krasner pair of a state with `|U| = 1` is in case W-out.
* `resolvingChartsExist_of_absVal_lt`: Lemma 15.5.1(a), from Lemma 15.5.1(b).
* `resolvingChartsExist_of_statements`: Theorem 17.3.2.

## What is not proved

The five results of Chapter 15 in `MeasureInductionInputs` are named inputs, and the book proves each of them. The proof also takes the inclusion (H1) of Proposition 13.3.2 (`HenselizationInClosure`) as a hypothesis, for the tame step.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]

/-- Theorem 15.2.3, potential zero, in the big field `Ω = κ((t^ℝ))`: let `(l, U)` be a state with `|U| < 1` and `ψ ∈ l[Y]` non-zero with `pot(l, U, ψ) = 0`, and assume that `l` has LM. Then for every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there is a resolving chart for `(l, U, ψ; A, Ψ)`. The book proves it, and the main line does not prove it yet. -/
def ResolvingChartOfPotentialZero : Prop :=
  ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsState l U →
    absVal U < 1 → ∀ ψ : Polynomial l, ψ ≠ 0 → pot l U ψ = 0 → HasLM l →
      ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
        ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
          ∃ C : Chart k κ, IsResolvingChart l U ψ A Ψ C

/-- Lemma 15.4.4(a), progress, in the big field `Ω = κ((t^ℝ))`: let `(l, U)` be a state with distance `δ`. If some `τ ∈ Ω` algebraic over `l` has `|U - τ| ≤ δ`, then some `τ' ∈ Ω` algebraic over `l` has `|U - τ'| < δ`. The book proves it from Lemma 14.1.3, and the main line does not prove it yet. -/
def CloserAlgebraicExists : Prop :=
  ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsState l U →
    ∀ τ : HahnSeries ℝ κ, IsAlgebraic l τ → absVal (U - τ) ≤ distance l U →
      ∃ τ' : HahnSeries ℝ κ, IsAlgebraic l τ' ∧ absVal (U - τ') < distance l U

/-- Theorem 15.4.5, Krasner approximation, in the big field `Ω = κ((t^ℝ))`: let `(l, U)` be a state with distance `δ > 0`. If some `τ ∈ Ω` algebraic over `l` has `|U - τ| < δ`, then `(l, U)` has a Krasner pair. The book proves it, and the main line does not prove it yet. -/
def KrasnerPairExists (p : ℕ) : Prop :=
  ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsState l U →
    0 < distance l U → ∀ τ : HahnSeries ℝ κ, IsAlgebraic l τ → absVal (U - τ) < distance l U →
      ∃ (a : HahnSeries ℝ κ) (j : ℕ), IsKrasnerPair p l U a j

/-- The results of Chapter 15 that the proof of Theorem 17.3.2 uses and the main line does not prove yet, in the big field `Ω = κ((t^ℝ))`: Theorem 15.2.3, Lemma 15.4.4(a), Theorem 15.4.5, Lemma 15.5.1(b) and Lemma 15.5.2. -/
structure MeasureInductionInputs (p : ℕ) : Prop where
  /-- Theorem 15.2.3. -/
  resolvingChartOfPotentialZero : ResolvingChartOfPotentialZero k κ
  /-- Lemma 15.4.4(a). -/
  closerAlgebraicExists : CloserAlgebraicExists k κ
  /-- Theorem 15.4.5. -/
  krasnerPairExists : KrasnerPairExists k κ p
  /-- Lemma 15.5.1(b). -/
  smallChartsOfPowerApproximation : SmallChartsOfPowerApproximation k κ p
  /-- Lemma 15.5.2. -/
  descentFromAdjoin : DescentFromAdjoin k κ p

variable {k κ}

variable {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

/-- Lemma 15.1.3(d), for `δ = 0`: if `U` is transcendental over `l` and `dist(U, l) = 0`, then `B_l(U) = {U}` contains no zero of `ψ`, and `pot(l, U, ψ) = 0`. -/
theorem pot_eq_zero_of_distance_eq_zero (hU : Transcendental l U) (hδ : distance l U = 0)
    (ψ : Polynomial l) : pot l U ψ = 0 := by
  classical
  unfold pot
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro z hz hzd
  have hle : absVal (U - z) ≤ distance l U := le_distance_iff.2 fun c hc => (hzd c hc).le
  rw [hδ, nonpos_iff_eq_zero, map_eq_zero, sub_eq_zero] at hle
  subst hle
  exact hU (isAlgebraic_of_mem_roots hz)

/-- Step 2 of the proof of Theorem 17.3.2: if `pot(l, U, ψ) > 0`, a zero `τ` of `ψ` in `B_l(U)` is algebraic over `l` and has `|U - τ| ≤ dist(U, l)`. -/
theorem exists_isAlgebraic_le_distance {ψ : Polynomial l} (hπ : pot l U ψ ≠ 0) :
    ∃ τ : HahnSeries ℝ κ, IsAlgebraic l τ ∧ absVal (U - τ) ≤ distance l U := by
  classical
  unfold pot at hπ
  obtain ⟨τ, hτ⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero hπ)
  obtain ⟨hτr, hτd⟩ := Multiset.mem_filter.1 hτ
  exact ⟨τ, isAlgebraic_of_mem_roots hτr, le_distance_iff.2 fun c hc => (hτd c hc).le⟩

/-- Proposition 15.4.6(c), unit start: no Krasner pair for a state `(l, U)` with `|U| = 1` is in case W-out. By (K3) no `c ∈ l(a)` has `|U - c| < 1`, so `|U - c|` is `1` or `|c|`, a value of `l(a)`. -/
theorem IsKrasnerPair.not_isCaseWOut {p j : ℕ} {a : HahnSeries ℝ κ}
    (hK : IsKrasnerPair p l U a j) (hU : absVal U = 1) : ¬ IsCaseWOut l U a j := by
  rintro ⟨hj, c, hc, hcv⟩
  have hδ := hK.isState.distance_eq_one hU
  have h1 : 1 ≤ absVal (U - c) := not_lt.1 fun hlt =>
    hK.isMinimalPowerApproximation.2.2 0 hj c
      ⟨hc, by rw [pow_zero, pow_one, pow_one, hδ]; exact hlt⟩
  apply hcv
  rcases le_or_gt (absVal c) 1 with hc1 | hc1
  · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
    rw [map_one]
    exact (le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hU.le hc1)) h1).symm
  · have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc1
    refine ⟨c, hc, hc0, ?_⟩
    rw [Valuation.map_sub_swap]
    exact (Valuation.map_eq_of_sub_lt _
      (by rw [sub_sub_cancel_left, Valuation.map_neg, hU]; exact hc1)).symm

/-- Lemma 15.5.1(a), from Lemma 15.5.1(b) with `(a, j) = (0, 0)` and `ρ = 1`: let `l` be a function field in `Ω`, `U` transcendental over `l` with `|U| < 1`, and `ψ ∈ l[Y]` non-zero. If `(l, U, ψ; A, Ψ)` has a resolving chart for every affine model `A` of `l` and every finite `Ψ ⊆ l^×`, then `RC(l, U, ψ)` holds. -/
theorem resolvingChartsExist_of_absVal_lt {p : ℕ}
    (h1551 : SmallChartsOfPowerApproximation k κ p) (hl : IsFunctionFieldIn l)
    (hU : Transcendental l U) (hU1 : absVal U < 1) {ψ : Polynomial l} (hψ : ψ ≠ 0)
    (hC : ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
      ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
        ∃ C : Chart k κ, IsResolvingChart l U ψ A Ψ C) :
    ResolvingChartsExist l U ψ := by
  intro g hg A hA Ψ hΨ
  have hmin : IsMinimalPowerApproximation p l U 1 0 0 :=
    ⟨one_pos, ⟨zero_mem l, by rw [pow_zero, pow_one, sub_zero, one_pow]; exact hU1⟩,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hCβ : ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
      ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
        ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C ∧
          IsMonomial C β ∧ absVal β < 1 ^ p ^ 0 ∧ (U ^ p ^ 0 - 0) / β ∈ C.ring := by
    intro A hA Ψ hΨ
    obtain ⟨C, hC'⟩ := hC A hA Ψ hΨ
    obtain ⟨β, hβ, hβU, hUβ⟩ := hC'.exists_monomial hU1
    exact ⟨C, β, hC', hβ, by rw [one_pow, hβU]; exact hU1, by rwa [pow_zero, pow_one, sub_zero]⟩
  obtain ⟨C, -, hC', hCg, -⟩ := h1551 l U hl hU hU1.le ψ hψ 1 0 0 le_rfl hmin
    (fun h => absurd h hU1.ne) hCβ g hg A hA Ψ hΨ
  exact ⟨C, hC', hCg⟩

/-- Theorem 17.3.2, the measure induction, in the big field `Ω = κ((t^ℝ))` with `κ` algebraically closed, with (H1): fix `d ≥ 1` and let `2 ≤ p`. Assume `LM_d(Ω)` and Statements O and X in transcendence degree `d`. Then `RC(l, U, ψ)` holds for every state `(l, U)` with `trdeg_k l = d` and every non-zero `ψ ∈ l[Y]`.

The proof is the book's, by induction on `μ(l, U, ψ)`. The results of Chapter 15 that it uses and the main line does not prove yet are the hypothesis `h`. -/
theorem resolvingChartsExist_of_statements [IsAlgClosed κ]
    (hcl : HenselizationInClosure k κ) {p d : ℕ} (hp : 2 ≤ p)
    (h : MeasureInductionInputs k κ p) (hLM : LMInDim k κ d) (hO : StatementOIn k κ p d)
    (hX : StatementXIn k κ p d) :
    ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsState l U →
      Algebra.trdeg k l = d → ∀ ψ : Polynomial l, ψ ≠ 0 → ResolvingChartsExist l U ψ := by
  suffices H : ∀ (μ : ℕ ×ₗ ℕ) (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ),
      IsState l U → Algebra.trdeg k l = d → ∀ ψ : Polynomial l, ψ ≠ 0 → measure l U ψ = μ →
        ResolvingChartsExist l U ψ from
    fun l U hs hd ψ hψ => H _ l U hs hd ψ hψ rfl
  intro μ
  induction μ using measure_wellFounded.induction with
  | _ μ ih => ?_
  intro l U hs hd ψ hψ hμ
  subst hμ
  have IH : ∀ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ), IsState l' U' →
      Algebra.trdeg k l' = d → ∀ ψ' : Polynomial l', ψ' ≠ 0 →
        measure l' U' ψ' < measure l U ψ → ResolvingChartsExist l' U' ψ' :=
    fun l' U' hs' hd' ψ' hψ' hlt => ih _ hlt l' U' hs' hd' ψ' hψ' rfl
  have hLMl : HasLM l := hLM l hs.isFunctionFieldIn hd
  have hU1 := hs.absVal_le_one
  -- If `pot = 0` and the first entry is positive, then `|U| = 1`.
  have hunit : pot l U ψ = 0 → (ofLex (measure l U ψ)).1 ≠ 0 → absVal U = 1 := by
    intro hπ hn
    by_contra hU
    rw [fst_measure, hπ, ite_eq_right hU] at hn
    exact hn rfl
  -- Step 1: first entry `0`.
  by_cases hn : (ofLex (measure l U ψ)).1 = 0
  · have hUlt : absVal U < 1 := by
      refine lt_of_le_of_ne hU1 fun hU => ?_
      rw [fst_measure, ite_eq_left hU] at hn
      omega
    have hπ : pot l U ψ = 0 := by
      rw [fst_measure_of_absVal_lt hUlt] at hn
      omega
    exact resolvingChartsExist_of_absVal_lt h.smallChartsOfPowerApproximation
      hs.isFunctionFieldIn hs.transcendental hUlt hψ
      (h.resolvingChartOfPotentialZero l U hs hUlt ψ hψ hπ hLMl)
  -- Step 2: a Krasner pair.
  have hn0 : 0 < (ofLex (measure l U ψ)).1 := Nat.pos_of_ne_zero hn
  have hδ : 0 < distance l U := by
    refine pos_iff_ne_zero.2 fun hδ => ?_
    have hU := hunit (pot_eq_zero_of_distance_eq_zero hs.transcendental hδ ψ) hn
    rw [hs.distance_eq_one hU] at hδ
    exact one_ne_zero hδ
  obtain ⟨τ, hτ, hτU⟩ : ∃ τ : HahnSeries ℝ κ, IsAlgebraic l τ ∧ absVal (U - τ) ≤ distance l U := by
    by_cases hπ : pot l U ψ = 0
    · have hU := hunit hπ hn
      exact ⟨0, isAlgebraic_zero, by rw [sub_zero, hs.distance_eq_one hU, hU]⟩
    · exact exists_isAlgebraic_le_distance hπ
  obtain ⟨τ', hτ', hτ'U⟩ := h.closerAlgebraicExists l U hs τ hτ hτU
  obtain ⟨a, j, hK⟩ := h.krasnerPairExists l U hs hδ τ' hτ' hτ'U
  -- Step 3: case T.
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hK.resolvingChartsExist_of_tame hcl h.smallChartsOfPowerApproximation
      h.descentFromAdjoin hLM hd hψ hn0 IH
  by_cases hW : ∃ c ∈ adjoinOne l a, absVal (U - c) ∉ valueSet (adjoinOne l a)
  · -- Step 4: case W-out.
    have ha : IsAlgebraic l a := hK.isSeparable.isIntegral.isAlgebraic
    have hUlt : absVal U < 1 :=
      lt_of_le_of_ne hU1 fun hU => hK.not_isCaseWOut hU ⟨hj, hW⟩
    have hπ : 1 ≤ pot l U ψ := by
      rw [fst_measure_of_absVal_lt hUlt] at hn0
      omega
    have hle := le_adjoinOne l a
    have hψa : ψ.map (IntermediateField.inclusion hle : l →+* adjoinOne l a) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hψ
    have hdist : distance (adjoinOne l a) U = distance l U :=
      le_antisymm (le_distance_iff.2 fun c hc => distance_le (hle hc))
        (le_distance_iff.2 fun c hc => not_lt.1 fun hlt =>
          hK.isMinimalPowerApproximation.2.2 0 hj c
            ⟨hc, by rw [pow_zero, pow_one, pow_one]; exact hlt⟩)
    have hsa : IsState (adjoinOne l a) U := hs.adjoin_algebraic ha (Or.inl hUlt)
    have hda : Algebra.trdeg k (adjoinOne l a) = d := (trdeg_adjoinOne_of_isAlgebraic ha).trans hd
    have hKa : IsMinimalPowerApproximation p (adjoinOne l a) U (distance (adjoinOne l a) U) a j :=
      hdist ▸ hK.isMinimalPowerApproximation
    have hOa := hO (adjoinOne l a) U hsa hda _ hψa a j hj hKa
      (hLM _ hsa.isFunctionFieldIn hda) hW fun l'' U'' hs'' hd'' ψ'' hψ'' hpot =>
        IH l'' U'' hs'' hd'' ψ'' hψ'' (measure_lt_of_fst_lt (fst_measure_lt_of_absVal_lt hp hUlt hπ
          (hpot.trans (pot_map_inclusion_le hle ψ))))
    rw [hdist] at hOa
    exact hK.resolvingChartsExist h.smallChartsOfPowerApproximation h.descentFromAdjoin hLMl hψ hOa
  · -- Step 5: case W-in.
    have hWin : IsCaseWIn l U a j := ⟨hj, fun c hc => not_not.1 fun h' => hW ⟨c, hc, h'⟩⟩
    obtain ⟨l', U', ψ', hs', hd', hU'1, hψ', hpot, htr⟩ := hX l U hs hd ψ hψ a j hK hWin hLM
    have hRC' := IH l' U' hs' hd' ψ' hψ'
      (measure_lt_of_fst_lt (fst_measure_lt_of_absVal_lt' hp hn0 hU'1 hpot))
    intro g hg A hA Ψ hΨ
    obtain ⟨g', A', Ψ', hg', hA', hΨ', himp⟩ := htr g hg A hA Ψ hΨ
    exact himp (hRC' g' hg' A' hA' Ψ' hΨ')

end Singularity.Monomialization
