/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Main.Bookkeeping
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.BaseChange
import Singularity.Monomialization.Statements

/-!
# The measure induction

Theorem 17.3.2 of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))`: under `LM_d(Ω)` and Statements O and X in transcendence degree `d`, `RC(l, U, ψ)` holds for every state `(l, U)` with `trdeg_k l = d` and every non-zero `ψ ∈ l[Y]`.

The proof is the book's, by induction on the measure `μ(l, U, ψ)` (Lemma 15.1.4). If the first measure entry is `0`, Theorem 15.2.3 and Lemma 15.5.1 give the charts. Otherwise the distance `δ` is positive, Lemma 15.4.4(a) and Theorem 15.4.5 give a Krasner pair `(a, j)`, and there are three cases. In case T (`j = 0`) the tame step, Theorem 15.5.3, applies. In case W-out, `|U| < 1` by Proposition 15.4.6(c), Statement O applies to the state `(l(a), U)`, Lemma 15.5.1(b) makes its charts small, and Lemma 15.5.2 descends from `l(a)` to `l`. In case W-in, Statement X gives a state of smaller measure. Lemma 17.3.1(a) and (b) check that the measure drops in the wild cases.

## Main definitions

* `ResolvingChartOfPotentialZero k κ`: Theorem 15.2.3.
* `CloserAlgebraicExists k κ`: Lemma 15.4.4(a).
* `KrasnerPairExists k κ p`: Theorem 15.4.5.
* `SmallChartsOfPowerApproximation k κ p`: Lemma 15.5.1(b).
* `DescentFromAdjoin k κ p`: Lemma 15.5.2.
* `TameStep k κ p d`: Theorem 15.5.3.
* `MeasureInductionInputs k κ p d`: the six results above.

## Main results

* `IsKrasnerPair.not_isCaseWOut`: Proposition 15.4.6(c), no Krasner pair of a state with `|U| = 1` is in case W-out.
* `resolvingChartsExist_of_absVal_lt`: Lemma 15.5.1(a), from Lemma 15.5.1(b).
* `resolvingChartsExist_of_statements`: Theorem 17.3.2.

## What is not proved

The six results above that are definitions are named inputs, and the book proves each of them in Chapter 15.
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

/-- Theorem 15.5.3, the tame step, in the big field `Ω = κ((t^ℝ))`: let `(l, U)` be a state with `trdeg_k l = d`, let `ψ ∈ l[Y]` be non-zero with positive first measure entry, and let `(a, 0)` be a Krasner pair for `(l, U)`. Assume `LM_d(Ω)`, and `RC(l', U', ψ')` for every state `(l', U')` with `trdeg_k l' = d` and every non-zero `ψ' ∈ l'[Y]` with `μ(l', U', ψ') < μ(l, U, ψ)`. Then `RC(l, U, ψ)` holds. The book proves it, with Lemma 17.3.1(c) as its measure drop, and the main line does not prove it yet. -/
def TameStep (p d : ℕ) : Prop :=
  LMInDim k κ d → ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsState l U →
    Algebra.trdeg k l = d → ∀ ψ : Polynomial l, ψ ≠ 0 → 0 < (ofLex (measure l U ψ)).1 →
      ∀ a : HahnSeries ℝ κ, IsKrasnerPair p l U a 0 →
        (∀ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ), IsState l' U' →
          Algebra.trdeg k l' = d → ∀ ψ' : Polynomial l', ψ' ≠ 0 →
            measure l' U' ψ' < measure l U ψ → ResolvingChartsExist l' U' ψ') →
        ResolvingChartsExist l U ψ

/-- The results of Chapter 15 that the proof of Theorem 17.3.2 uses and the main line does not prove yet, in the big field `Ω = κ((t^ℝ))`: Theorem 15.2.3, Lemma 15.4.4(a), Theorem 15.4.5, Lemma 15.5.1(b), Lemma 15.5.2 and Theorem 15.5.3. -/
structure MeasureInductionInputs (p d : ℕ) : Prop where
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
  /-- Theorem 15.5.3. -/
  tameStep : TameStep k κ p d

variable {k κ}

variable {F F' l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

/-- A polynomial over `F ⊆ F'`, read over `F'`, has the same values in `Ω`. -/
theorem aeval_map_inclusion (h : F ≤ F') (f : Polynomial F) (x : HahnSeries ℝ κ) :
    Polynomial.aeval x (f.map (IntermediateField.inclusion h : F →+* F')) = Polynomial.aeval x f := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

/-- A polynomial over `F ⊆ F'` small integral at `U` stays small integral when read over `F'`. -/
theorem IsSmallIntegral.map_inclusion {g : Polynomial F} (hg : IsSmallIntegral F U g)
    (h : F ≤ F') : IsSmallIntegral F' U (g.map (IntermediateField.inclusion h : F →+* F')) :=
  ⟨fun i => by rw [Polynomial.coeff_map]; exact hg.1 i, by rw [aeval_map_inclusion]; exact hg.2⟩

/-- A root of `ψ ∈ l[Y]` in `Ω` is algebraic over `l`. -/
theorem isAlgebraic_of_mem_roots {ψ : Polynomial l} {τ : HahnSeries ℝ κ}
    (hτ : τ ∈ (ψ.map (algebraMap l (HahnSeries ℝ κ))).roots) : IsAlgebraic l τ := by
  obtain ⟨hψ0, hroot⟩ := Polynomial.mem_roots'.1 hτ
  exact ⟨ψ, fun h0 => hψ0 (by rw [h0, Polynomial.map_zero]),
    by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hroot⟩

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

/-- Theorem 17.3.2, the measure induction, in the big field `Ω = κ((t^ℝ))`: fix `d ≥ 1` and let `2 ≤ p`. Assume `LM_d(Ω)` and Statements O and X in transcendence degree `d`. Then `RC(l, U, ψ)` holds for every state `(l, U)` with `trdeg_k l = d` and every non-zero `ψ ∈ l[Y]`.

The proof is the book's, by induction on `μ(l, U, ψ)`. The results of Chapter 15 that it uses are the hypothesis `h`. -/
theorem resolvingChartsExist_of_statements {p d : ℕ} (hp : 2 ≤ p)
    (h : MeasureInductionInputs k κ p d) (hLM : LMInDim k κ d) (hO : StatementOIn k κ p d)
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
  · exact h.tameStep hLM l U hs hd ψ hψ hn0 a hK IH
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
    have hsmall := h.smallChartsOfPowerApproximation (adjoinOne l a) U hsa.isFunctionFieldIn
      hsa.transcendental hU1 _ hψa (distance l U) a j (distance_le_absVal.trans hU1)
      hK.isMinimalPowerApproximation (fun hU => absurd hU hUlt.ne) hOa
    refine h.descentFromAdjoin l U hs hLMl ψ hψ a hK.isSeparable
      hK.natDegree_minpoly_henselizationIn (distance l U ^ p ^ j) j
      (pow_le_one₀ (by positivity) (distance_le_absVal.trans hU1)) hK.isIsolatedSimpleRoot
      hK.isMinimalPowerApproximation.2.1.2 fun g hg A' hA' Ψ' hΨ' => ?_
    obtain ⟨C, β, hC, hCg, hβ⟩ := hsmall _ (hg.map_inclusion hle) A' hA' Ψ' hΨ'
    rw [aeval_map_inclusion] at hCg
    exact ⟨C, β, hC, hCg, hβ⟩
  · -- Step 5: case W-in.
    have hWin : IsCaseWIn l U a j := ⟨hj, fun c hc => not_not.1 fun h' => hW ⟨c, hc, h'⟩⟩
    obtain ⟨l', U', ψ', hs', hd', hU'1, hψ', hpot, htr⟩ := hX l U hs hd ψ hψ a j hK hWin hLM
    have hRC' := IH l' U' hs' hd' ψ' hψ'
      (measure_lt_of_fst_lt (fst_measure_lt_of_absVal_lt' hp hn0 hU'1 hpot))
    intro g hg A hA Ψ hΨ
    obtain ⟨g', A', Ψ', hg', hA', hΨ', himp⟩ := htr g hg A hA Ψ hΨ
    exact himp (hRC' g' hg' A' hA' Ψ' hΨ')

end Singularity.Monomialization
