/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5HenselAlgebraic
import Singularity.Valuation.T5RationalType
import Singularity.Valuation.T5ExchangeFailure
import Singularity.Valuation.T5SettingSDescent
import Singularity.Valuation.T5ExchangeOneStep
import Singularity.Valuation.T5SwapLemma
import Singularity.Valuation.T1HenselizationDense

/-!
# Theorem 9.4.10, part A4: `h(B)` is relatively algebraically closed in `h(B(η))`

Let `Ω` be an algebraically closed field with a valuation subring `W` whose value group is archimedean, let `B` be an intermediate field of `Ω/k`, and let `η ∈ Ω` have a finite distance from `B` and a transcendental approximation type over `B`. This file proves part A4 of Theorem 9.4.10 of Volume 9 of the handbook: each element `z` of the henselization of `B(η)` that is algebraic over `B` lies in the henselization of `B`.

The proof follows the handbook.

1. The element `η` is transcendental over `B` (Lemma 9.4.1), and it is a limit of a pseudo Cauchy sequence `c` in `B` of transcendental type (Lemma 3.58.4, part 2).
2. If `z` is a limit of elements of `B`, then `z` lies in `h(B)` by Step 0 (`Singularity.T5HenselAlgebraic.mem_henselization_of_isValuationLimit`).
3. Otherwise the distance of `z` from `B` is finite: there is `y₀ ≠ 0` with `v(y₀) ≤ v(z - b)` for each `b ∈ B`. The field `B(η)` is dense in its henselization (Lemma 3.58.4, part 3), so there is `y ∈ B(η)` with `v(z - y) < v(y₀)`. Then `y ∉ B`, and `v(y - b) = v(z - b)` for each `b ∈ B`.
4. By Lemma 9.4.7 (`Singularity.IsTranscendentalPseudoLimit.exists_isTranscendentalPseudoLimit_of_mem_sup`), `y` is a limit of a pseudo Cauchy sequence `d` in `B` of transcendental type. As `z` has the same distances to the elements of `B`, `z` is a limit of `d` too, so `z` is transcendental over `B`. This contradicts the hypothesis.

## Main results

* `Singularity.T5HenselRelAlg.mem_henselization_of_isAlgebraic`: part A4 of Theorem 9.4.10, for an archimedean value group.
* `Singularity.T5HenselRelAlg.henselizationRelAlgClosed_holds`: the named statement `Singularity.T5ExchangeFailure.HenselizationRelAlgClosed` holds for each `p`.

## References

* The handbook, Volume 9, Theorem 9.4.10 (part A4 and its proof), Lemmas 9.4.1 and 9.4.7, and Lemma 3.58.4.
-/

universe u

open IntermediateField

namespace Singularity

namespace T5HenselRelAlg

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **Theorem 9.4.10, part A4** (Volume 9 of the handbook). Let `Ω` be algebraically closed, let the value group of `W` be archimedean, and let `η` have a finite distance from `B` and a transcendental approximation type over `B`. An element `z` of the henselization of `B(η)` that is algebraic over `B` lies in the henselization of `B`.

If `z` is a limit of elements of `B`, this is Step 0. Otherwise pick `y₀ ≠ 0` below the distance of `z` from `B`, and `y ∈ B(η)` with `v(z - y) < v(y₀)`. Then `y ∉ B`, and `y` has the distances of `z` to the elements of `B`. By Lemma 9.4.7, `y` is a limit of a pseudo Cauchy sequence in `B` of transcendental type, so `z` is a limit of it too, and `z` is transcendental over `B`. -/
theorem mem_henselization_of_isAlgebraic [IsAlgClosed Ω] {W : ValuationSubring Ω}
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {B : IntermediateField k Ω} {η : Ω} (hfd : HasFiniteDistance W B η)
    (htt : T5Bridge.HasTranscendentalApproximationType W B η) {z : Ω}
    (hz : z ∈ henselization W.valuation (B ⊔ adjoin k {η})) (halg : IsAlgebraic B z) :
    z ∈ henselization W.valuation B := by
  have := T9ApproximationType.mulArchimedean_of_forall_pow_lt harch
  obtain ⟨hη, -⟩ := T5SettingS.transcendental_and_hasFiniteAlgebraicDistance harch hfd htt
  by_cases hlim : IsValuationLimit B W z
  · exact T5HenselAlgebraic.mem_henselization_of_isValuationLimit hη hz halg hlim
  exfalso
  have hfz : HasFiniteDistance W B z := by
    by_contra h
    exact hlim (T5SwapLemma.not_hasFiniteDistance_iff.1 h)
  obtain ⟨y₀, hy₀, hle⟩ := hfz
  obtain ⟨y, hyE, hyz⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ hz hy₀
  have hyB : y ∉ B := fun hyB => (not_lt.2 (hle y hyB)) hyz
  have hdist : ∀ b ∈ B, W.valuation (z - b) = W.valuation (y - b) := by
    intro b hb
    have h1 : W.valuation (z - y) < W.valuation (z - b) := hyz.trans_le (hle b hb)
    rw [show y - b = (z - b) - (z - y) by ring, Valuation.map_sub_eq_of_lt_left _ h1]
  obtain ⟨c, hc, hcl, -, -, hct⟩ := T5Bridge.exists_isTranscendentalType htt
  have hT : IsTranscendentalPseudoLimit W c η := ⟨hc, hcl, hct⟩
  obtain ⟨d, hd⟩ := hT.exists_isTranscendentalPseudoLimit_of_mem_sup hyE hyB
  have hdz : IsTranscendentalPseudoLimit W d z :=
    T5ExchangeOneStep.isTranscendentalPseudoLimit_of_valuation_sub_eq hd
      (fun n => hdist _ (d n).2)
  exact hdz.transcendental halg

/-- **The named statement A4 holds** (Volume 9, Theorem 9.4.10, part A4, of the handbook). `Singularity.T5ExchangeFailure.HenselizationRelAlgClosed` holds for each `p`. The value group of `W` is archimedean, since `W` lies over the valuation ring `V` of rank one of `F` and `Ω` is algebraic over `F` (`Singularity.exists_valuation_pow_lt_of_comap_eq`), so `mem_henselization_of_isAlgebraic` applies. -/
theorem henselizationRelAlgClosed_holds (p : ℕ) :
    T5ExchangeFailure.HenselizationRelAlgClosed.{u} p := by
  intro _ k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW _ hV B η hfd htt z hz halg
  exact mem_henselization_of_isAlgebraic
    (fun e y he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy) hfd htt hz halg

end T5HenselRelAlg

end Singularity
