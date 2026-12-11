/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.GaussExtension
import Singularity.Charts.Proof.CorankStep

/-!
# The push

This file states the corank step of Statement C (Volume 10, Section 21.3, Part 4) in the form of the book, and reduces `Charts.PushStep` (item SC9) to it.

**The corank.** The induction of the book runs on `cork(K₀)`. The corank of a configuration is `cork(K(a))` (`Charts.Configuration.corank`). The two agree when the generic flows are isometric (`Charts.Configuration.IsConfiguration.corank_eq_corank_K₀`). The torus flows make `T` a Gauss tuple over `K₀` (Lemma 20.2.9(c), `Charts.isGaussTuple_of_isGenericFlow`), and adjoining a Gauss tuple keeps the corank (Lemma 20.2.9(a), `Charts.corank_adjoinTuple`).

**The push.** In move 3, new Gauss variables `u` with positive radii are adjoined to `K`, and `K₀` is replaced by `K₀' = Q(K₀) ⊆ K(u)` for a `k`-embedding `Q` of `K₀` (`Charts.Configuration.IsPushOf`). By Proposition 20.4.3, the push keeps hypothesis (H1) of `K₀`. It stays finitely generated (`Charts.Configuration.IsPushOf.fg`), it keeps its transcendence degree (`Charts.Configuration.IsPushOf.trdeg_eq`), and it keeps LM at all embeddings (`Charts.Configuration.IsPushOf.lm`).

**The Hensel push.** The push map of the corank step sends the element `θ` of a polynomial model to a Hensel root over `K(u)`, which need not lie in `K(u)` (#1435, comment 7606927586). So the step asks only for `Q(K₀) ⊆ K(u)^h` (`Charts.Configuration.IsAlgPushOf`). The field `K₀'` is still `Q(K₀)`, not an algebraic extension of it, so the three facts above hold with the same proofs (`Charts.Configuration.IsAlgPushOf.fg`, `trdeg_eq` and `lm`). Every push is a Hensel push (`Charts.Configuration.IsPushOf.isAlgPushOf`), since `K(u) ⊆ K(u)^h` (`Charts.subset_henselization`).

**The step in the form of the book.** `Charts.PushStepK₀` asks that every configuration with `cork(K₀) > 0` has a Hensel push `X'` that is again a configuration, with `cork(K₀') < cork(K₀)`, such that a conclusion of `X'` gives a conclusion of `X`. Section 21.3, Part 6 lists the drop of the corank (item 6) and descent (item 3) as not proved, and the action `Θ` of move 1, from which `Q` comes, is item 1. When the generic flows are isometric, `Charts.PushStepK₀` implies `Charts.PushStep` (`Charts.pushStep_of_pushStepK₀`). So the perfect form of Statement C follows from positive radii, corank `0` and `Charts.PushStepK₀` (`Charts.stableChartPerfectInDim_of_pushStepK₀`).

## Main definitions and results

* `Charts.Configuration.IsConfiguration.corank_eq_corank_K₀`: `cork(K(a)) = cork(K₀)`.
* `Charts.Configuration.IsPushOf`, with `fg`, `trdeg_eq` and `lm`: the push of move 3 and hypothesis (H1) for it.
* `Charts.subset_henselization`: `F ⊆ F^h`.
* `Charts.Configuration.IsAlgPushOf`, with `fg`, `trdeg_eq`, `lm` and `Charts.Configuration.IsPushOf.isAlgPushOf`: the Hensel push, with `Q(K₀) ⊆ K(u)^h`, and hypothesis (H1) for it.
* `Charts.PushStepK₀`, `Charts.pushStep_of_pushStepK₀`: the corank step as stated in the book.
* `Charts.stableChartPerfectInDim_of_pushStepK₀`, `Charts.stableChartFFiniteInDim_of_pushStepK₀`: Statement C from it.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A subfield lies in its henselization: `F ⊆ F^h`. -/
theorem subset_henselization (F : IntermediateField k (HahnSeries ℝ κ)) :
    (F : Set (HahnSeries ℝ κ)) ⊆ henselization F := fun f hf =>
  ⟨isSeparable_algebraMap (⟨f, hf⟩ : F), fun ε hε => ⟨f, hf, by rwa [sub_self, map_zero]⟩⟩

namespace Configuration

/-- **The corank of a configuration is `cork(K₀)`.** If the generic flows are isometric, the torus flows make `T` a Gauss tuple over `K₀` with radii `|T_i| > 0` (Lemma 20.2.9(c)). So `cork(K(a)) = cork(K) = cork(K₀)` by Lemma 20.2.9(a). -/
theorem IsConfiguration.corank_eq_corank_K₀ {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {n : ℕ} {X : Configuration k κ} (hX : X.IsConfiguration G n)
    (hG : ∀ g, G g → IsIsometric g) : X.corank = Monomialization.corank X.K₀ := by
  rw [hX.corank_eq]
  refine corank_adjoinTuple hX.fg (isGaussTuple_of_isGenericFlow hG hX.gauss fun i => ?_)
    fun i => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hX.algebraicIndependent.ne_zero i))
  obtain ⟨t, ht⟩ := hX.torus i
  exact ⟨X.g t, hX.flow t, ht⟩

/-- **The push** (move 3 of Section 21.3, Part 4). `X'` is a push of `X` if there are new variables `u`, a Gauss tuple over `K` with positive radii, and a `k`-embedding `Q` of `K₀` with `Q(K₀) ⊆ K(u)` and `K₀' = Q(K₀)`. -/
def IsPushOf (X X' : Configuration k κ) : Prop :=
  ∃ (d : ℕ) (u : Fin d → HahnSeries ℝ κ) (c : Fin d → ℝ≥0) (Q : X.K₀ →ₐ[k] HahnSeries ℝ κ),
    IsGaussTuple X.field u c ∧ (∀ b, 0 < c b) ∧ Q.fieldRange ≤ adjoinTuple X.field u ∧
      X'.K₀ = Q.fieldRange

variable {X X' : Configuration k κ}

/-- The field `K₀'` of a push is finitely generated over `k` if `K₀` is (Proposition 20.4.3). -/
theorem IsPushOf.fg (h : X.IsPushOf X') (hX : X.K₀.FG) : X'.K₀.FG := by
  obtain ⟨_, _, _, Q, -, -, -, hK⟩ := h
  rw [hK]
  exact fg_fieldRange hX Q

/-- The field `K₀'` of a push has the transcendence degree of `K₀` (Proposition 20.4.3). -/
theorem IsPushOf.trdeg_eq (h : X.IsPushOf X') :
    Algebra.trdeg k X'.K₀ = Algebra.trdeg k X.K₀ := by
  obtain ⟨_, _, _, Q, -, -, -, hK⟩ := h
  rw [hK]
  exact trdeg_fieldRange Q

/-- The field `K₀'` of a push has LM at all embeddings if `K₀` has (Proposition 20.4.3). -/
theorem IsPushOf.lm (h : X.IsPushOf X') (hX : HasLMAtAllEmbeddings X.K₀) :
    HasLMAtAllEmbeddings X'.K₀ := by
  obtain ⟨_, _, _, Q, -, -, -, hK⟩ := h
  rw [hK]
  exact hX.image Q

/-- **The Hensel push** (move 3 of Section 21.3, Part 4). `X'` is a Hensel push of `X` if there are new variables `u`, a Gauss tuple over `K` with positive radii, and a `k`-embedding `Q` of `K₀` with `Q(K₀) ⊆ K(u)^h` and `K₀' = Q(K₀)`. Unlike `Charts.Configuration.IsPushOf`, `Q(K₀)` need not lie in `K(u)`: the push map of the corank step sends Hensel roots to Hensel roots over `K(u)`. -/
def IsAlgPushOf (X X' : Configuration k κ) : Prop :=
  ∃ (d : ℕ) (u : Fin d → HahnSeries ℝ κ) (c : Fin d → ℝ≥0) (Q : X.K₀ →ₐ[k] HahnSeries ℝ κ),
    IsGaussTuple X.field u c ∧ (∀ b, 0 < c b) ∧
      (Q.fieldRange : Set (HahnSeries ℝ κ)) ⊆ henselization (adjoinTuple X.field u) ∧
      X'.K₀ = Q.fieldRange

/-- Every push is a Hensel push, as `K(u) ⊆ K(u)^h`. -/
theorem IsPushOf.isAlgPushOf (h : X.IsPushOf X') : X.IsAlgPushOf X' := by
  obtain ⟨d, u, c, Q, hu, hc, hle, hK⟩ := h
  exact ⟨d, u, c, Q, hu, hc, fun f hf => subset_henselization _ (hle hf), hK⟩

/-- The field `K₀'` of a Hensel push is finitely generated over `k` if `K₀` is (Proposition 20.4.3). -/
theorem IsAlgPushOf.fg (h : X.IsAlgPushOf X') (hX : X.K₀.FG) : X'.K₀.FG := by
  obtain ⟨_, _, _, Q, -, -, -, hK⟩ := h
  rw [hK]
  exact fg_fieldRange hX Q

/-- The field `K₀'` of a Hensel push has the transcendence degree of `K₀` (Proposition 20.4.3). -/
theorem IsAlgPushOf.trdeg_eq (h : X.IsAlgPushOf X') :
    Algebra.trdeg k X'.K₀ = Algebra.trdeg k X.K₀ := by
  obtain ⟨_, _, _, Q, -, -, -, hK⟩ := h
  rw [hK]
  exact trdeg_fieldRange Q

/-- The field `K₀'` of a Hensel push has LM at all embeddings if `K₀` has (Proposition 20.4.3). -/
theorem IsAlgPushOf.lm (h : X.IsAlgPushOf X') (hX : HasLMAtAllEmbeddings X.K₀) :
    HasLMAtAllEmbeddings X'.K₀ := by
  obtain ⟨_, _, _, Q, -, -, -, hK⟩ := h
  rw [hK]
  exact hX.image Q

end Configuration

variable (k) in
/-- **The corank step in the form of the book** (Section 21.3, Part 4, moves 1 to 5). Every configuration `X` with `cork(K₀) > 0` has a Hensel push `X'` (`Charts.Configuration.IsAlgPushOf`) that is again a configuration, with `cork(K₀') < cork(K₀)`, such that a conclusion of `X'` gives a conclusion of `X`. The drop of the corank and descent are open in the book (Section 21.3, Part 6, items 6 and 3). -/
def PushStepK₀ (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ X : Configuration k κ, X.IsConfiguration (G κ) n →
        0 < Monomialization.corank X.K₀ →
          ∃ X' : Configuration k κ, X'.IsConfiguration (G κ) n ∧ X.IsAlgPushOf X' ∧
            Monomialization.corank X'.K₀ < Monomialization.corank X.K₀ ∧
            ((∃ S' : X'.Conclusion, S'.IsConclusion (G κ)) →
              ∃ S : X.Conclusion, S.IsConclusion (G κ))

variable {n : ℕ}
  {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}

/-- **The step of the book gives `Charts.PushStep`.** If every generic flow of the class `G` is isometric, the corank of a configuration is `cork(K₀)`, so `Charts.PushStepK₀` gives `Charts.PushStep`. -/
theorem pushStep_of_pushStepK₀
    (hG : ∀ (κ : Type u) [Field κ] [Algebra k κ] (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ),
      G κ g → IsIsometric g)
    (h : PushStepK₀ k n G) : PushStep k n G := by
  intro κ _ _ _ h₀ hcard X hX hpos
  rw [hX.corank_eq_corank_K₀ (hG κ)] at hpos
  obtain ⟨X', hX', -, hlt, hdesc⟩ := h κ h₀ hcard X hX hpos
  refine ⟨X', hX', ?_, hdesc⟩
  rwa [hX.corank_eq_corank_K₀ (hG κ), hX'.corank_eq_corank_K₀ (hG κ)]

/-- **The perfect form of Statement C from the step of the book.** If over every perfect field of characteristic `p` the translations of data have positive radius, configurations of corank `0` have conclusions, and `Charts.PushStepK₀` holds, all for generic flows that fix `k`, then `StableChartPerfectInDim p n` holds. -/
theorem stableChartPerfectInDim_of_pushStepK₀ {p : ℕ} [Fact p.Prime]
    (hpos : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      TranslationsHavePositiveRadius k n (groundFixingFlows k))
    (h₀ : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      ConclusionsUpToCorank k n (groundFixingFlows k) 0)
    (hstep : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      PushStepK₀ k n (groundFixingFlows k)) :
    StableChartPerfectInDim.{u} p n :=
  stableChartPerfectInDim_of_pushStep hpos h₀ fun k _ _ _ =>
    pushStep_of_pushStepK₀ (fun _ _ _ _ hg => hg.1) (hstep k)

/-- **Statement C over F-finite fields from the step of the book.** If over every F-finite field of characteristic `p` the translations of data have positive radius, configurations of corank `0` have conclusions, and `Charts.PushStepK₀` holds, all for generic flows near the identity on `k`, then `StableChartFFiniteInDim p n` holds. -/
theorem stableChartFFiniteInDim_of_pushStepK₀ {p : ℕ} [Fact p.Prime]
    (hpos : ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
      TranslationsHavePositiveRadius k n (nearIdentityFlows k))
    (h₀ : ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
      ConclusionsUpToCorank k n (nearIdentityFlows k) 0)
    (hstep : ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
      PushStepK₀ k n (nearIdentityFlows k)) :
    StableChartFFiniteInDim.{u} p n :=
  stableChartFFiniteInDim_of_pushStep hpos h₀ fun k _ _ hk =>
    pushStep_of_pushStepK₀ (fun _ _ _ _ hg => hg.1) (hstep k hk)

end Singularity.Charts
