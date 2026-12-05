/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeOneStep
import Singularity.Valuation.T1Perturbation
import Singularity.Valuation.T1ApproximationType
import Singularity.Valuation.T5Bridge
import Singularity.Valuation.T9ApproximationType

/-!
# The transcendental type of the element of an exchange step

This file is part of the Lean work on Target T5 (milestone S13, issue #678), block (a) of box G8. It proves Volume 9, Proposition 9.5.57, part 2, of the handbook, from two facts of the data of Target T5. Then it removes the hypothesis `hT` from Corollary 9.5.59, part 1 (`Singularity.T5ExchangeOneStep.IsExchange.le_one`, `IsExchange.not_isStep` and `IsExchange.stops`).

The notation is the notation of `Singularity/Valuation/T5ExchangeStep.lean`. The values are in multiplicative notation. So the additive statement `ν(t - d) > ν(t - α)` is `W.valuation (t - d) < W.valuation (t - α)`.

1. **The algebraic point condition** (`exists_valuation_sub_lt_of_isAlgebraic`). Let the value group be archimedean, let the henselization `K₀^h` of `K₀` be algebraically maximal, and let `t` have no best approximation in `K₀`. Let `α ∈ Ω` be algebraic over `K₀` with `α ≠ t`. Then some `d ∈ K₀` is nearer to `t` than `α`. If not, then `α` has the distances of `t` to `K₀`. The element `α` has a best approximation `b ∈ K₀^h` (Kaplansky, `Singularity.exists_bestApprox_of_isAlgebraicallyMaximalIn`), and `K₀` is dense in `K₀^h` (`Singularity.exists_valuation_sub_lt_of_mem_henselization`). An element `d ∈ K₀` near `b` and an element `d' ∈ K₀` nearer to `t` than `d` give a contradiction.
2. **The transcendental type** (`isTranscendentalPseudoLimit_of_forall_isAlgebraic`, Lemma 3.58.4, part 2, in rank one). Let the value group be archimedean, let `t` have no best approximation in `K₀`, and let the algebraic point condition hold. Take a sequence in `K₀` whose distances to `t` decrease strictly and are cofinal (`Singularity.T5Bridge.exists_strictAnti_cofinal`). A nonzero polynomial over `K₀` is a product of linear factors `X - β` in `Ω`, each root `β` is algebraic over `K₀`, and one `d ∈ K₀` is nearer to `t` than all roots. From the index where the sequence is nearer to `t` than `d`, each value `W.valuation (c n - β)` is `W.valuation (t - β)`. So the value of the polynomial along the sequence is constant from this index on.
3. **Proposition 9.5.57, part 2, first claim** (`exists_isTranscendentalPseudoLimit`, `IsStep.exists_isTranscendentalPseudoLimit`). Points 1 and 2 give a pseudo Cauchy sequence in `K₀` of transcendental type with the limit `t`, if `t` is transcendental over `K₀`. For an exchange step, Setting S gives the archimedean value group, and the pointed state gives the transcendence of the element over `K₀`. If `F^h` is immediate over `K₀`, then the element has no best approximation in `K₀` (`IsPointedState.hasNoBestApprox_element`, from `Singularity.T5Isoclinic.hasNoBestApprox_of_isImmediateOver`).
4. **Corollary 9.5.59, part 1, with basic inputs** (`IsExchange.le_one_of_hasNoBestApprox`, `IsExchange.le_one_of_isImmediateOver` and the forms of `not_isStep` and `stops`). Point 3 for the first step gives the hypothesis `hT` of `Singularity.T5ExchangeOneStep.IsExchange.le_one`.
5. **Proposition 9.5.57, part 2, the distance claim** (`IsExchangeStep.lowerBounds_image_eq`, `IsStep.exists_lowerBounds_image_eq`). The set of the values `W.valuation (y - z)` and the set of the values `W.valuation (t - d) ^ deg P`, with `z, d ∈ K₀`, have the same lower bounds. In additive notation, `dist(u, K₀) = d dist(v, K₀)` for a step on side 1. Part 1 gives one inclusion. For the other inclusion, assume that `W.valuation (y - z) < W.valuation (t - d) ^ deg P` for each `d ∈ K₀`. Then the value of `P - z` at `d` is `W.valuation (t - d) ^ deg P`. Along the pseudo Cauchy sequence of transcendental type this value decreases strictly, and this contradicts the transcendental type. The distance of the element to `K₀` is finite (`IsExchangeStep.hasFiniteDistance`, from Lemma 3.59.2, part 2).

## Main results

* `exists_valuation_sub_lt_of_isAlgebraic`, `isTranscendentalPseudoLimit_of_forall_isAlgebraic` and `exists_isTranscendentalPseudoLimit`: the transcendental type over `K₀` from the algebraic maximality of `K₀^h` (Remark 3.58.10 and Lemma 3.58.4).
* `IsStep.exists_isTranscendentalPseudoLimit` and `IsStep.exists_isTranscendentalPseudoLimit_of_isImmediateOver`: Proposition 9.5.57, part 2, first claim.
* `IsExchange.exists_isTranscendentalPseudoLimit`, `IsExchange.not_isStep_of_hasNoBestApprox`, `IsExchange.le_one_of_hasNoBestApprox`, `IsExchange.stops_of_hasNoBestApprox`, and the forms `_of_isImmediateOver`: Corollary 9.5.59, part 1, with basic inputs.
* `IsExchangeStep.hasFiniteDistance`, `IsExchangeStep.exists_valuation_sub_pow_le`, `IsExchangeStep.lowerBounds_image_eq`, `IsExchangeStep.isGLB_iff` and `IsStep.exists_lowerBounds_image_eq`: Proposition 9.5.57, part 2, the distance claim.

## The hypotheses

The results take two facts of the data of Target T5 as hypotheses. Both are statements on the data, not on the element of the step.

* `hmax`: the henselization `K₀^h` of `K₀` in `Ω` is algebraically maximal in `Ω` (`Singularity.IsAlgebraicallyMaximalIn`). The handbook gets it from Volume 5, Corollary 4.5.6, for `K₀ = k(x)`. The exchange of `Singularity/Valuation/T5ExchangeStep.lean` has an arbitrary intermediate field `K₀`, and this fact is not in Lean for it.
* `hnb`: the element has no best approximation in `K₀` (`Singularity.T5Isoclinic.HasNoBestApprox`). This is condition (ii) of Remark 3.58.10. The form `_of_isImmediateOver` gets it from the hypothesis `hFh` that `F^h` is immediate over `K₀` (`Singularity.IsImmediateOver`). The handbook gets this from Lemma 9.1.2, part 2. It is not in Lean for the exchange, because the exchange does not fix the field `F`.

Both hypotheses are weaker than `hT` in the following sense. The hypothesis `hmax` does not depend on the step, and `hnb` follows from `hT` (`Singularity.IsTranscendentalPseudoLimit.exists_lt_valuation_sub`).

## What is not proved

* The facts `hmax` and `hFh` are not proved in the data of Target T5.
* Proposition 9.5.57, part 2, the claim that `dist(v, K₀)` is a real number, is stated as the finite distance `IsExchangeStep.hasFiniteDistance`. The file does not define the distance as a real number.
* Proposition 9.5.57, part 3 (`λ₁ = d dist(t₂, K₀)` for a first step), Corollary 9.5.59, parts 2 and 3, box G8, Target T5 and `Res(p, 4)` stay open.

## References

* The handbook, Volume 9, Proposition 9.5.57, Theorem 9.5.58 and Corollary 9.5.59.
* The handbook, Volume 9, Lemma 3.58.4, Remark 3.58.10 and Lemma 3.59.2.
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5ExchangeTransType

open T5SettingS T5ExchangeStep T5Isoclinic

/-! ### The transcendental type from the algebraic maximality of `K₀^h` -/

section General

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {K₀ : IntermediateField K Ω}

/-- **The algebraic point condition** (Volume 9, Proposition 9.5.57, part 2, from Remark 3.58.10). Let the value group be archimedean, let the henselization `K₀^h` of `K₀` be algebraically maximal, and let `t` have no best approximation in `K₀`. Let `α` be algebraic over `K₀` with `α ≠ t`. Then some `d ∈ K₀` has `W.valuation (t - d) < W.valuation (t - α)`. In additive notation, `ν(t - α) < dist(t, K₀)`. -/
theorem exists_valuation_sub_lt_of_isAlgebraic
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation) {t : Ω}
    (hnb : HasNoBestApprox W.valuation K₀ t) {α : Ω} (hα : IsAlgebraic K₀ α) (htα : t ≠ α) :
    ∃ d ∈ K₀, W.valuation (t - d) < W.valuation (t - α) := by
  by_contra hcon
  push Not at hcon
  have hstrict : ∀ d ∈ K₀, W.valuation (t - α) < W.valuation (t - d) := fun d hd => by
    obtain ⟨d', hd', hlt⟩ := hnb d hd
    exact (hcon d' hd').trans_lt hlt
  have hαd : ∀ d ∈ K₀, W.valuation (α - d) = W.valuation (t - d) := fun d hd => by
    rw [show α - d = (t - d) - (t - α) by ring]
    exact Valuation.map_sub_eq_of_lt_left _ (hstrict d hd)
  have hle := T5SettingS.le_henselization W K₀
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmax
    (T1Perturbation.isAlgebraic_of_le hle hα)
  obtain ⟨d, hd, hbd⟩ :=
    exists_valuation_sub_lt_of_mem_henselization W harch K₀ b.2 (sub_ne_zero.2 htα)
  obtain ⟨d', hd', hlt⟩ := hnb d hd
  have h1 : W.valuation (α - b) < W.valuation (α - d) :=
    calc W.valuation (α - b) ≤ W.valuation (α - d') := hb ⟨d', hle hd'⟩
      _ = W.valuation (t - d') := hαd d' hd'
      _ < W.valuation (t - d) := hlt
      _ = W.valuation (α - d) := (hαd d hd).symm
  have h2 : W.valuation ((b : Ω) - d) < W.valuation (α - d) :=
    hbd.trans ((hstrict d hd).trans_eq (hαd d hd).symm)
  have h3 : W.valuation (α - d) ≤ max (W.valuation (α - b)) (W.valuation ((b : Ω) - d)) := by
    rw [show α - d = (α - b) + ((b : Ω) - d) by ring]
    exact Valuation.map_add _ _ _
  exact lt_irrefl _ (h3.trans_lt (max_lt h1 h2))

/-- **The transcendental type from the algebraic point condition** (Volume 9, Lemma 3.58.4, part 2, in rank one). Let the value group be archimedean, let `t` have no best approximation in `K₀`, and let each `α` algebraic over `K₀` have `d ∈ K₀` with `W.valuation (t - d) < W.valuation (t - α)`. Then `t` is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. -/
theorem isTranscendentalPseudoLimit_of_forall_isAlgebraic
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {t : Ω} (hnb : HasNoBestApprox W.valuation K₀ t)
    (hT : ∀ α : Ω, IsAlgebraic K₀ α → ∃ d ∈ K₀, W.valuation (t - d) < W.valuation (t - α)) :
    ∃ cs : ℕ → K₀, IsTranscendentalPseudoLimit W cs t := by
  have : MulArchimedean W.ValueGroup := T9ApproximationType.mulArchimedean_of_forall_pow_lt harch
  obtain ⟨cs, hcs, hcof⟩ := T5Bridge.exists_strictAnti_cofinal (V := W) (t := t) (K := K₀)
    fun a => by
      obtain ⟨a', ha', hlt⟩ := hnb a a.2
      exact ⟨⟨a', ha'⟩, hlt⟩
  refine ⟨cs, isPseudoCauchySeq_of_strictAnti hcs, isPseudoLimit_of_strictAnti hcs, fun f => ?_⟩
  by_cases hf : f = 0
  · exact ⟨0, fun n _ => by simp [hf]⟩
  have hS : ∀ β ∈ (f.map (algebraMap K₀ Ω)).roots,
      ∃ d ∈ K₀, W.valuation (t - d) < W.valuation (t - β) := fun β hβ => by
    rw [mem_roots (Polynomial.map_ne_zero hf), IsRoot.def, eval_map_algebraMap] at hβ
    exact hT β ⟨f, hf, hβ⟩
  obtain ⟨d, hd, hdlt⟩ := T5ExactDistance.exists_forall_valuation_sub_lt _ hS
  obtain ⟨N, hN⟩ := hcof ⟨d, hd⟩
  have key : ∀ n, N ≤ n → W.valuation (algebraMap K₀ Ω (f.eval (cs n))) =
      W.valuation (f.map (algebraMap K₀ Ω)).leadingCoeff *
        ((f.map (algebraMap K₀ Ω)).roots.map fun β => W.valuation (t - β)).prod := by
    intro n hn
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, ← eval_map_algebraMap,
      T5Perturb.eval_eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun β hβ => ?_))
    have hlt : W.valuation (t - algebraMap K₀ Ω (cs n)) < W.valuation (t - β) :=
      ((hcs.antitone hn).trans_lt hN).trans (hdlt β hβ)
    change W.valuation (algebraMap K₀ Ω (cs n) - β) = W.valuation (t - β)
    rw [show algebraMap K₀ Ω (cs n) - β = (t - β) - (t - algebraMap K₀ Ω (cs n)) by ring]
    exact Valuation.map_sub_eq_of_lt_left _ hlt
  exact ⟨N, fun n hn => (key n hn).trans (key N le_rfl).symm⟩

/-- **The transcendental type over `K₀`** (Volume 9, Proposition 9.5.57, part 2, first claim, from Remark 3.58.10 and Lemma 3.58.4). Let the value group be archimedean, let the henselization `K₀^h` of `K₀` be algebraically maximal, let `t` be transcendental over `K₀`, and let `t` have no best approximation in `K₀`. Then `t` is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. -/
theorem exists_isTranscendentalPseudoLimit
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation) {t : Ω}
    (ht : Transcendental K₀ t) (hnb : HasNoBestApprox W.valuation K₀ t) :
    ∃ cs : ℕ → K₀, IsTranscendentalPseudoLimit W cs t :=
  isTranscendentalPseudoLimit_of_forall_isAlgebraic harch hnb fun _ hα =>
    exists_valuation_sub_lt_of_isAlgebraic harch hmax hnb hα fun h => ht (by rw [h]; exact hα)

omit [IsAlgClosed Ω] in
/-- An element transcendental over `K₀` is not in `K₀`. -/
theorem not_mem_of_transcendental {t : Ω} (ht : Transcendental K₀ t) : t ∉ K₀ := fun h =>
  ht (isAlgebraic_algebraMap (⟨t, h⟩ : K₀))

end General

/-! ### Proposition 9.5.57, part 2, for an exchange step -/

section Step

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {K₀ Fh : IntermediateField K Ω}

omit [IsAlgClosed Ω] in
/-- **No best approximation from an immediate `F^h`** (Volume 9, Proposition 9.5.57, part 2, from Lemma 9.1.2, part 2, and Remark 3.58.10). Let `(u, v)` be a pointed state, and let `Fh` be immediate over `K₀`. Then the element of a step on the side `s` from `(u, v)` has no best approximation in `K₀`. -/
theorem IsPointedState.hasNoBestApprox_element {u v : Ω} (hp : IsPointedState W K₀ Fh u v)
    (hFh : IsImmediateOver W K₀ Fh) (s : Side) : HasNoBestApprox W.valuation K₀ (s.element u v) := by
  cases s
  · exact hasNoBestApprox_of_isImmediateOver W hp.le hFh hp.mem_right
      (not_mem_of_transcendental hp.transcendental_right)
  · exact hasNoBestApprox_of_isImmediateOver W hp.le hFh hp.mem_left
      (not_mem_of_transcendental hp.transcendental_left)

/-- **The transcendental type of the element of a step** (Volume 9, Proposition 9.5.57, part 2, first claim). Let the henselization of `K₀` be algebraically maximal, and let the element of a step on the side `s` from `(u, v)` have no best approximation in `K₀`. Then this element is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. -/
theorem IsStep.exists_isTranscendentalPseudoLimit {s : Side} {u v u' v' : Ω}
    (hs : IsStep W K₀ Fh s u v u' v')
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation)
    (hnb : HasNoBestApprox W.valuation K₀ (s.element u v)) :
    ∃ cs : ℕ → K₀, IsTranscendentalPseudoLimit W cs (s.element u v) := by
  cases s
  · obtain ⟨hp, -, c, g, P, h⟩ := hs
    exact T5ExchangeTransType.exists_isTranscendentalPseudoLimit h.settingS.arch hmax
      hp.transcendental_right hnb
  · obtain ⟨hp, -, c, g, P, h⟩ := hs
    exact T5ExchangeTransType.exists_isTranscendentalPseudoLimit h.settingS.arch hmax
      hp.transcendental_left hnb

/-- **The transcendental type of the element of a step, from an immediate `F^h`** (Volume 9, Proposition 9.5.57, part 2, first claim). Let the henselization of `K₀` be algebraically maximal, and let `Fh` be immediate over `K₀`. Then the element of a step on the side `s` from `(u, v)` is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. -/
theorem IsStep.exists_isTranscendentalPseudoLimit_of_isImmediateOver {s : Side} {u v u' v' : Ω}
    (hs : IsStep W K₀ Fh s u v u' v')
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation)
    (hFh : IsImmediateOver W K₀ Fh) :
    ∃ cs : ℕ → K₀, IsTranscendentalPseudoLimit W cs (s.element u v) := by
  refine IsStep.exists_isTranscendentalPseudoLimit hs hmax ?_
  cases s
  · exact IsPointedState.hasNoBestApprox_element hs.1 hFh _
  · exact IsPointedState.hasNoBestApprox_element hs.1 hFh _

variable {y t : Ω} {c : ℕ → Ω} {g : (genField K₀ y)[X]} {P : K₀[X]} {η : Ω}

omit [IsAlgClosed Ω] in
/-- **The distance of the element is finite** (Volume 9, Proposition 9.5.57, part 2, from Lemma 3.59.2, part 2). The element `t` of a step has a finite distance to `K₀`. -/
theorem IsExchangeStep.hasFiniteDistance (h : IsExchangeStep W K₀ Fh y t c g P η) :
    HasFiniteDistance W K₀ t := by
  obtain ⟨z, hz, hb⟩ := h.settingS.hasFiniteDistance
  exact ⟨z, hz, fun d hd => hb d (le_genField K₀ y hd)⟩

/-- **The base generator is not nearer than the power** (Volume 9, Proposition 9.5.57, part 2, the proof). Let the element `t` of a step be a limit of a pseudo Cauchy sequence `cs` in `K₀` of transcendental type, and let `d = deg P`. Then for each `z ∈ K₀` there is `e ∈ K₀` with `W.valuation (t - e) ^ d ≤ W.valuation (y - z)`. In additive notation, `ν(y - z) ≤ d dist(t, K₀)`. If not, then the value of `P - z` at each `e ∈ K₀` is `W.valuation (t - e) ^ d`, and along `cs` this value decreases strictly. This contradicts the transcendental type. -/
theorem IsExchangeStep.exists_valuation_sub_pow_le (h : IsExchangeStep W K₀ Fh y t c g P η)
    {cs : ℕ → K₀} (hT : IsTranscendentalPseudoLimit W cs t) {z : Ω} (hz : z ∈ K₀) :
    ∃ e ∈ K₀, W.valuation (t - e) ^ P.natDegree ≤ W.valuation (y - z) := by
  by_contra hcon
  push Not at hcon
  have hval : ∀ n, W.valuation (algebraMap K₀ Ω (P.eval (cs n)) - algebraMap K₀ Ω ⟨z, hz⟩) =
      W.valuation (t - algebraMap K₀ Ω (cs n)) ^ P.natDegree := by
    intro n
    have h1 := T5ExchangeOneStep.IsExchangeStep.valuation_sub_aeval_eq_pow h (cs n).2
    have h2 := hcon _ (cs n).2
    rw [← h1] at h2
    have e : algebraMap K₀ Ω (P.eval (cs n)) - algebraMap K₀ Ω ⟨z, hz⟩ =
        (y - z) - (y - aeval (cs n : Ω) P) := by
      rw [← aeval_algebraMap_apply_eq_algebraMap_eval]
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [e, Valuation.map_sub_eq_of_lt_right _ h2, h1]
    rfl
  obtain ⟨N, hN⟩ := hT.exists_valuation_eval_sub_eq P ⟨z, hz⟩
  have hNe := hN (N + 1) (Nat.le_succ N)
  rw [hval, hval] at hNe
  have hd : P.natDegree ≠ 0 := by
    have := T5ExchangeOneStep.IsExchangeStep.two_le_natDegree_P h
    omega
  exact (pow_lt_pow_left₀ (hT.strictAnti (Nat.lt_succ_self N)) zero_le hd).ne hNe

/-- **The distance identity** (Volume 9, Proposition 9.5.57, part 2, the distance claim). Let the element `t` of a step be a limit of a pseudo Cauchy sequence in `K₀` of transcendental type, and let `d = deg P`. Then the set of the values `W.valuation (y - z)` and the set of the values `W.valuation (t - e) ^ d`, with `z, e ∈ K₀`, have the same lower bounds. In additive notation, `dist(u, K₀) = d dist(v, K₀)` for a step on side 1. -/
theorem IsExchangeStep.lowerBounds_image_eq (h : IsExchangeStep W K₀ Fh y t c g P η)
    {cs : ℕ → K₀} (hT : IsTranscendentalPseudoLimit W cs t) :
    lowerBounds ((fun z => W.valuation (y - z)) '' (K₀ : Set Ω)) =
      lowerBounds ((fun e => W.valuation (t - e) ^ P.natDegree) '' (K₀ : Set Ω)) := by
  ext b
  simp only [mem_lowerBounds, Set.forall_mem_image, SetLike.mem_coe]
  constructor
  · intro hb e he
    rw [← T5ExchangeOneStep.IsExchangeStep.valuation_sub_aeval_eq_pow h he]
    refine hb ?_
    rw [show e = algebraMap K₀ Ω ⟨e, he⟩ from rfl, aeval_algebraMap_apply_eq_algebraMap_eval]
    exact SetLike.coe_mem _
  · intro hb z hz
    obtain ⟨e, he, hle⟩ := IsExchangeStep.exists_valuation_sub_pow_le h hT hz
    exact (hb he).trans hle

/-- **The distance identity for the greatest lower bounds** (Volume 9, Proposition 9.5.57, part 2). In the situation of `IsExchangeStep.lowerBounds_image_eq`, a value is the greatest lower bound of the values `W.valuation (y - z)` if and only if it is the greatest lower bound of the values `W.valuation (t - e) ^ d`. -/
theorem IsExchangeStep.isGLB_iff (h : IsExchangeStep W K₀ Fh y t c g P η)
    {cs : ℕ → K₀} (hT : IsTranscendentalPseudoLimit W cs t) (b : W.ValueGroup) :
    IsGLB ((fun z => W.valuation (y - z)) '' (K₀ : Set Ω)) b ↔
      IsGLB ((fun e => W.valuation (t - e) ^ P.natDegree) '' (K₀ : Set Ω)) b := by
  unfold IsGLB
  rw [IsExchangeStep.lowerBounds_image_eq h hT]

/-- **The distance identity of a step from basic inputs** (Volume 9, Proposition 9.5.57, part 2). Let the henselization of `K₀` be algebraically maximal, and let the element of a step on the side `s` from `(u, v)` have no best approximation in `K₀`. Then there is `d ≥ 2` such that the set of the values `W.valuation (b - z)` for the base generator `b` and the set of the values `W.valuation (e₀ - z) ^ d` for the element `e₀`, with `z ∈ K₀`, have the same lower bounds. That is, `dist(b, K₀) = d dist(e₀, K₀)`. -/
theorem IsStep.exists_lowerBounds_image_eq {s : Side} {u v u' v' : Ω}
    (hs : IsStep W K₀ Fh s u v u' v')
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation)
    (hnb : HasNoBestApprox W.valuation K₀ (s.element u v)) :
    ∃ d : ℕ, 2 ≤ d ∧ lowerBounds ((fun z => W.valuation (s.base u v - z)) '' (K₀ : Set Ω)) =
      lowerBounds ((fun z => W.valuation (s.element u v - z) ^ d) '' (K₀ : Set Ω)) := by
  obtain ⟨cs, hcs⟩ := IsStep.exists_isTranscendentalPseudoLimit hs hmax hnb
  cases s
  · obtain ⟨-, -, c, g, P, h⟩ := hs
    exact ⟨P.natDegree, T5ExchangeOneStep.IsExchangeStep.two_le_natDegree_P h,
      IsExchangeStep.lowerBounds_image_eq h hcs⟩
  · obtain ⟨-, -, c, g, P, h⟩ := hs
    exact ⟨P.natDegree, T5ExchangeOneStep.IsExchangeStep.two_le_natDegree_P h,
      IsExchangeStep.lowerBounds_image_eq h hcs⟩

end Step

/-! ### Corollary 9.5.59, part 1, with basic inputs -/

section Exchange

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {K₀ Fh : IntermediateField K Ω}

namespace IsExchange

variable {t₁ t₂ : Ω} {r : ℕ∞} {side : ℕ → Side} {u v : ℕ → Ω}

omit [IsAlgClosed Ω] in
/-- **No best approximation for the element of the first step** (Volume 9, Proposition 9.5.57, part 2). Let `Fh` be immediate over `K₀`. Then the element `e₁` of the first step of an exchange has no best approximation in `K₀`. -/
theorem hasNoBestApprox_firstElement (hx : IsExchange W K₀ Fh t₁ t₂ r side u v)
    (hFh : IsImmediateOver W K₀ Fh) : HasNoBestApprox W.valuation K₀ (firstElement side u v) :=
  IsPointedState.hasNoBestApprox_element hx.start.1 hFh (side 0)

/-- **The transcendental type of the element of the first step** (Volume 9, Proposition 9.5.57, part 2, first claim). Let an exchange have at least one step, let the henselization of `K₀` be algebraically maximal, and let the element `e₁` of the first step have no best approximation in `K₀`. Then `e₁` is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. This is the hypothesis `hT` of `Singularity.T5ExchangeOneStep.IsExchange.le_one`. -/
theorem exists_isTranscendentalPseudoLimit (hx : IsExchange W K₀ Fh t₁ t₂ r side u v)
    (hr : 1 ≤ r) (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation)
    (hnb : HasNoBestApprox W.valuation K₀ (firstElement side u v)) :
    ∃ cs : ℕ → K₀, IsTranscendentalPseudoLimit W cs (firstElement side u v) :=
  IsStep.exists_isTranscendentalPseudoLimit
    (hx.step 0 (by rw [Nat.cast_zero]; exact zero_lt_one.trans_le hr)) hmax hnb

/-- **No step after the first, from basic inputs** (Volume 9, Corollary 9.5.59, part 1). Let an exchange have at least one step, let the henselization of `K₀` be algebraically maximal, and let the element `e₁` of the first step have no best approximation in `K₀`. Then no exchange step on any side starts at the pointed state `(u 1, v 1)`. -/
theorem not_isStep_of_hasNoBestApprox (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) (hr : 1 ≤ r)
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation)
    (hnb : HasNoBestApprox W.valuation K₀ (firstElement side u v)) (s : Side) (u' v' : Ω) :
    ¬ IsStep W K₀ Fh s (u 1) (v 1) u' v' := by
  obtain ⟨cs, hcs⟩ := exists_isTranscendentalPseudoLimit hx hr hmax hnb
  exact T5ExchangeOneStep.IsExchange.not_isStep hx hr hcs s u' v'

/-- **No step after the first, from an immediate `F^h`** (Volume 9, Corollary 9.5.59, part 1). Let an exchange have at least one step, let the henselization of `K₀` be algebraically maximal, and let `Fh` be immediate over `K₀`. Then no exchange step on any side starts at the pointed state `(u 1, v 1)`. -/
theorem not_isStep_of_isImmediateOver (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) (hr : 1 ≤ r)
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation)
    (hFh : IsImmediateOver W K₀ Fh) (s : Side) (u' v' : Ω) :
    ¬ IsStep W K₀ Fh s (u 1) (v 1) u' v' :=
  not_isStep_of_hasNoBestApprox hx hr hmax (hasNoBestApprox_firstElement hx hFh) s u' v'

/-- **Every exchange has at most one step, from basic inputs** (Volume 9, Corollary 9.5.59, part 1). Let the henselization of `K₀` be algebraically maximal, and let the element `e₁` of the first step of an exchange have no best approximation in `K₀`. Then the exchange has at most one step: `r ≤ 1`. -/
theorem le_one_of_hasNoBestApprox (hx : IsExchange W K₀ Fh t₁ t₂ r side u v)
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation)
    (hnb : HasNoBestApprox W.valuation K₀ (firstElement side u v)) : r ≤ 1 := by
  by_contra h
  obtain ⟨cs, hcs⟩ := exists_isTranscendentalPseudoLimit hx (not_le.1 h).le hmax hnb
  exact h (T5ExchangeOneStep.IsExchange.le_one hx hcs)

/-- **Every exchange has at most one step, from an immediate `F^h`** (Volume 9, Corollary 9.5.59, part 1). Let the henselization of `K₀` be algebraically maximal, and let `Fh` be immediate over `K₀`. Then each exchange has at most one step: `r ≤ 1`. -/
theorem le_one_of_isImmediateOver (hx : IsExchange W K₀ Fh t₁ t₂ r side u v)
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation)
    (hFh : IsImmediateOver W K₀ Fh) : r ≤ 1 :=
  le_one_of_hasNoBestApprox hx hmax (hasNoBestApprox_firstElement hx hFh)

/-- **An exchange with one step stops, from basic inputs** (Volume 9, Corollary 9.5.59, part 1). Let an exchange have one step, let the henselization of `K₀` be algebraically maximal, and let the element `e₁` of this step have no best approximation in `K₀`. Then no exchange step on the other side starts at its last pointed state. -/
theorem stops_of_hasNoBestApprox (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) (hr : r = 1)
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation)
    (hnb : HasNoBestApprox W.valuation K₀ (firstElement side u v)) :
    Stops W K₀ Fh r side u v := by
  obtain ⟨cs, hcs⟩ := exists_isTranscendentalPseudoLimit hx hr.ge hmax hnb
  exact T5ExchangeOneStep.IsExchange.stops hx hr hcs

/-- **An exchange with one step stops, from an immediate `F^h`** (Volume 9, Corollary 9.5.59, part 1). Let an exchange have one step, let the henselization of `K₀` be algebraically maximal, and let `Fh` be immediate over `K₀`. Then no exchange step on the other side starts at its last pointed state. -/
theorem stops_of_isImmediateOver (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) (hr : r = 1)
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation K₀) W.valuation)
    (hFh : IsImmediateOver W K₀ Fh) : Stops W K₀ Fh r side u v :=
  stops_of_hasNoBestApprox hx hr hmax (hasNoBestApprox_firstElement hx hFh)

end IsExchange

end Exchange

end T5ExchangeTransType

end Singularity
