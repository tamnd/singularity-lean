/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Configuration

/-!
# The corank step

The proof of Statement C (Volume 10, Chapter 21) runs by induction on the corank of a configuration (`Charts.Configuration`, item SC7). This file states the induction step as one named hypothesis, `Charts.PushStep`, and assembles the perfect form of Statement C from it.

**The step.** Section 21.3, Part 4 describes the step in five moves. Let `X` be a configuration of positive corank. First an action of additive groups and tori is built on a Gauss extension of `K` (move 1). Translations that are not tight are replaced by towers (move 2). Then new Gauss variables `u` are adjoined, and `K₀` is replaced by its image `Q(K₀)` under a `k`-embedding `Q : K₀ → K(u)`. This gives a configuration `X'` of smaller corank, the push (move 3). A conclusion of `X'` is then brought back to a conclusion of `X` (moves 4 and 5). `Charts.PushStep` asks for exactly this: every configuration `X` of positive corank has a configuration `X'` of smaller corank such that a conclusion of `X'` gives one of `X`. Section 21.3, Part 6 lists the results this needs, and none of them is proved in the book. Items SC10 to SC20 of the plan of #1435 prove `Charts.PushStep`.

**The induction.** With `Charts.PushStep`, conclusions up to corank `c` give conclusions up to corank `c + 1` (`Charts.conclusionsUpToCorank_succ`). With the case of corank `0` (item SC8d), every configuration then has a conclusion (`Charts.configurationsHaveConclusions_of_pushStep`).

**The assembly.** Statement C needs one more input: positive radii of the translations of its data (`Charts.TranslationsHavePositiveRadius`, Question 21.3.1 for these fields), which Statement C implies. So the perfect form of Statement C follows from three named hypotheses: positive radii, corank `0` and `Charts.PushStep` (`Charts.stableChartPerfectInDim_of_pushStep`). The F-finite form follows in the same way (`Charts.stableChartFFiniteInDim_of_pushStep`).

**Splitting the step.** `Charts.pushStep_of_relation` splits `Charts.PushStep` along any relation between a configuration and its pushes. One part asks that pushes of smaller corank exist (moves 1 to 3). The other asks that a conclusion of a push gives a conclusion of the configuration (moves 4 and 5). The relation has to record the action of move 1 and the embedding `Q`, since descent uses both. It is therefore fixed with item SC10, and not here.

## Main definitions and results

* `Charts.PushStep`: the induction step as a named hypothesis.
* `Charts.conclusionsUpToCorank_succ`, `Charts.configurationsHaveConclusions_of_pushStep`: the induction on the corank.
* `Charts.pushStep_of_relation`: the split of the step into existence of pushes and descent.
* `Charts.stableChartWith_of_pushStep`, `Charts.stableChartPerfectInDim_of_pushStep`, `Charts.stableChartFFiniteInDim_of_pushStep`: Statement C from positive radii, corank `0` and the step.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k]

variable (k) in
/-- **The corank step** (Section 21.3, Part 4), as a named hypothesis. Every configuration `X` of positive corank has a configuration `X'` with the same `G` and `n` and smaller corank, such that a conclusion of `X'` gives a conclusion of `X`. In the book `X'` is the push of `X`: its field `K₀'` is the image of `K₀` under a `k`-embedding into a Gauss extension `K(u)`. -/
def PushStep (n : ℕ)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ X : Configuration k κ, X.IsConfiguration (G κ) n → 0 < X.corank →
        ∃ X' : Configuration k κ, X'.IsConfiguration (G κ) n ∧ X'.corank < X.corank ∧
          ((∃ S' : X'.Conclusion, S'.IsConclusion (G κ)) →
            ∃ S : X.Conclusion, S.IsConclusion (G κ))

variable {n : ℕ}
  {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}

/-- **The induction step.** With `Charts.PushStep`, conclusions for configurations of corank at most `c` give conclusions for configurations of corank at most `c + 1`. A configuration of corank `c + 1` is pushed to one of corank at most `c`, whose conclusion comes back. -/
theorem conclusionsUpToCorank_succ {c : ℕ} (hstep : PushStep k n G)
    (ih : ConclusionsUpToCorank k n G c) : ConclusionsUpToCorank k n G (c + 1) := by
  intro κ _ _ _ h₀ hcard X hX hc
  by_cases hle : X.corank ≤ c
  · exact ih κ h₀ hcard X hX hle
  · obtain ⟨X', hX', hlt, hdesc⟩ := hstep κ h₀ hcard X hX (by omega)
    exact hdesc (ih κ h₀ hcard X' hX' (by omega))

/-- **The induction on the corank.** If configurations of corank `0` have conclusions and `Charts.PushStep` holds, then every configuration has a conclusion. -/
theorem configurationsHaveConclusions_of_pushStep (h₀ : ConclusionsUpToCorank k n G 0)
    (hstep : PushStep k n G) : ConfigurationsHaveConclusions k n G :=
  configurationsHaveConclusions_of_step h₀ fun _ ih => conclusionsUpToCorank_succ hstep ih

/-- **Splitting the step.** For any relation `Rel` between a configuration and its candidate pushes, `Charts.PushStep` follows from two parts. Existence: every configuration of positive corank has a related configuration of smaller corank (moves 1 to 3 of Section 21.3, Part 4). Descent: a conclusion of a related configuration gives a conclusion of the original one (moves 4 and 5). -/
theorem pushStep_of_relation
    (Rel : ∀ (κ : Type u) [Field κ] [Algebra k κ], Configuration k κ → Configuration k κ → Prop)
    (hex : ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
      Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
        ∀ X : Configuration k κ, X.IsConfiguration (G κ) n → 0 < X.corank →
          ∃ X' : Configuration k κ, Rel κ X X' ∧ X'.IsConfiguration (G κ) n ∧
            X'.corank < X.corank)
    (hdesc : ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
      Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
        ∀ X X' : Configuration k κ, X.IsConfiguration (G κ) n → Rel κ X X' →
          X'.IsConfiguration (G κ) n → (∃ S' : X'.Conclusion, S'.IsConclusion (G κ)) →
            ∃ S : X.Conclusion, S.IsConclusion (G κ)) :
    PushStep k n G := by
  intro κ _ _ _ h₀ hcard X hX hpos
  obtain ⟨X', hrel, hX', hlt⟩ := hex κ h₀ hcard X hX hpos
  exact ⟨X', hX', hlt, hdesc κ h₀ hcard X X' hX hrel hX'⟩

/-- **Statement C from the step.** Over an F-finite field `k`, positive radii of the translations of data, conclusions in corank `0` and `Charts.PushStep` give Statement C over `k` for the class `G`. -/
theorem stableChartWith_of_pushStep {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hpos : TranslationsHavePositiveRadius k n G)
    (h₀ : ConclusionsUpToCorank k n G 0) (hstep : PushStep k n G) : StableChartWith k n G :=
  stableChartWith_of_configurationsHaveConclusions hk hpos
    (configurationsHaveConclusions_of_pushStep h₀ hstep)

/-- **The perfect form of Statement C from the step.** If over every perfect field of characteristic `p` the translations of data have positive radius, configurations of corank `0` have conclusions, and `Charts.PushStep` holds, all for generic flows that fix `k`, then `StableChartPerfectInDim p n` holds. -/
theorem stableChartPerfectInDim_of_pushStep {p : ℕ} [Fact p.Prime]
    (hpos : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      TranslationsHavePositiveRadius k n (groundFixingFlows k))
    (h₀ : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      ConclusionsUpToCorank k n (groundFixingFlows k) 0)
    (hstep : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      PushStep k n (groundFixingFlows k)) :
    StableChartPerfectInDim.{u} p n :=
  stableChartPerfectInDim_of_configurationsHaveConclusions hpos fun k _ _ _ =>
    configurationsHaveConclusions_of_pushStep (h₀ k) (hstep k)

/-- **Statement C over F-finite fields from the step.** If over every F-finite field of characteristic `p` the translations of data have positive radius, configurations of corank `0` have conclusions, and `Charts.PushStep` holds, all for generic flows near the identity on `k`, then `StableChartFFiniteInDim p n` holds. -/
theorem stableChartFFiniteInDim_of_pushStep {p : ℕ} [Fact p.Prime]
    (hpos : ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
      TranslationsHavePositiveRadius k n (nearIdentityFlows k))
    (h₀ : ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
      ConclusionsUpToCorank k n (nearIdentityFlows k) 0)
    (hstep : ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
      PushStep k n (nearIdentityFlows k)) :
    StableChartFFiniteInDim.{u} p n :=
  stableChartFFiniteInDim_of_configurationsHaveConclusions hpos fun k _ _ hk =>
    configurationsHaveConclusions_of_pushStep (h₀ k hk) (hstep k hk)

end Singularity.Charts
