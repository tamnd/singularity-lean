/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Bridge
import Singularity.Valuation.T9Assembly
import Singularity.Valuation.T9Henselization
import Singularity.Valuation.T9Immediate
import Singularity.Valuation.T9Kaplansky
import Singularity.Valuation.T9Subfield
import Singularity.Valuation.T9Tower

/-!
# Target T9 for a pseudo Cauchy sequence with any index set

This file is part of the Lean work on Target T9 (milestone S13, issue #763). The handbook states Theorem 3.58.7 of Volume 9 (Theorem 10.1.1 in Chapter 10) for a pseudo Cauchy sequence (pCs) indexed by a totally ordered set `Λ` with no largest element. The earlier files prove it for `Λ = ℕ` (`Singularity.T9Assembly.propertyMPseudoLimitStep_holds` and the files of issue #677). This file proves it for each `Λ`, with all the claims of the theorem, and it proves Corollary 3.58.14 for each `Λ`, with part 3.

The valuations are multiplicative, as in `Singularity/Valuation/PropertyM.lean`. So a large additive value is a small multiplicative value, and "the values `ν(t - c ρ)` increase" is "the values `v(t - c ρ)` decrease".

## Main definitions

* `Singularity.IsPseudoCauchyFamily`, `Singularity.IsPseudoLimitFamily` and `Singularity.IsTranscendentalTypeFamily`: a pCs indexed by `Λ`, a limit of it, and the transcendental type (Volume 9, Definition 3.58.1, Definition 10.3.3). For `Λ = ℕ` they are `IsPseudoCauchySeq`, `IsPseudoLimit` and `IsTranscendentalType` (`isPseudoCauchyFamily_nat_iff` and the two lemmas after it).
* `Singularity.PropertyMPseudoLimitStepFamily`: the statement of Target T9 for each index set.

## Main results

* `Singularity.T9Family.exists_cofinal_nat`: if the value group is archimedean, then a pCs indexed by `Λ` with a limit has a strictly increasing cofinal map `e : ℕ → Λ` (Lemma 10.3.8, part 2, for a pCs).
* `Singularity.T9Family.isPseudoCauchySeq_comp` and `Singularity.T9Family.isPseudoLimit_comp`: the subsequence `c ∘ e` is a pCs with the same limit.
* `Singularity.T9Family.exists_valuation_eval_eq_of_le`: the ball claim of Lemma 10.3.8, part 1, for a pCs indexed by `ℕ`.
* `Singularity.T9Family.isTranscendentalTypeFamily_iff_comp`: the family is of transcendental type if and only if the subsequence is.
* `Singularity.T9Family.propertyMPseudoLimitStepFamily_holds`: Target T9 for each index set.
* `Singularity.T9Family.hasPropertyM_adjoin`, `Singularity.T9Family.transcendental`, `Singularity.T9Family.isImmediateWithin_adjoin`, `Singularity.T9Family.isTranscendentalTypeFamily_henselization_iff` and `Singularity.T9Family.stepOfTranscendentalType`: the claims of Theorem 3.58.7 for each index set.
* `Singularity.T9Family.tower` and `Singularity.T9Family.tower_le_henselization`: Corollary 3.58.14, parts 1 and 2, for each index set.
* `Singularity.T9Family.tower_hypothesis_henselization_iff`, `Singularity.T9Family.not_isTranscendentalTypeFamily_of_mem` and `Singularity.T9Family.tower_hypothesis_not_of_base`: Corollary 3.58.14, part 3.

## The proofs

The passage from `Λ` to `ℕ`. Let `c` be a pCs indexed by `Λ` with the limit `t`. For `ρ < σ` take `τ > σ`. Then `v(t - c σ) = v(c τ - c σ) < v(c σ - c ρ) = v(t - c ρ)`. So `ρ ↦ v(t - c ρ)` is strictly decreasing, and the set of these values has no smallest element. An archimedean value group embeds in the real numbers with its order (`Singularity.exists_strictMono_nnreal`). So the set has a strictly decreasing sequence `v(t - c (e n))` whose real values tend to the infimum (`exists_strictAnti_coinitial`). Then `e` is strictly increasing, and for each `ρ` some `e n` is larger than `ρ`.

The transcendental type. If the family is of transcendental type, then so is the subsequence: the value of `f(c ρ)` is constant from some `ρ₀` on, and `e n ≥ ρ₀` for large `n`. For the converse, let `c ∘ e` be of transcendental type, and let `f` be a polynomial. By the lemma of Kaplansky (`Singularity.T9Kaplansky.exists_valuation_aeval_hasseDeriv_mul_lt`) there is `N` such that each term of index `i ≥ 1` of the Taylor expansion of `f` at `t` with the step `v(t - c (e N))` is smaller than `v(f(t))`. So each `a` with `v(t - a) ≤ v(t - c (e N))` has `v(f(a)) = v(f(t))`. For `ρ ≥ e N` this holds for `a = c ρ`. So `v(f(c ρ))` is constant from `e N` on. The converse does not use that `e` is cofinal.

The theorem. Each claim of Theorem 3.58.7 for `Λ` follows from the claim for `ℕ`, applied to `c ∘ e`. For the claim on the henselization `E^h`, the subsequence is of transcendental type over `E^h` by the claim for `ℕ`, and the converse above, over `E^h`, gives the family.

Part 3 of Corollary 3.58.14. The first sentence is the claim on the henselization for the base `E(t₁)`. For the second sentence, take `t₂ = t₁`. A pCs in a field `K` with a limit `b ∈ K` is not of transcendental type: the value of `X - b` at `c ρ` is `v(t - c ρ)`, which decreases strictly. Since `t₁ ∈ E(t₁)`, no pCs in `E(t₁)` of transcendental type has the limit `t₁`, although `t₁` is a limit of one in `E`.

## What is not proved

* The example of Test 2 (Volume 9, Proposition 3.58.12, Proposition 10.7.4) is not in Lean. It gives `t₁` and `t₂` that are algebraically independent over `K₀`, each a limit of a pCs in `K₀` of transcendental type, such that `t₂` has an algebraic approximation type over `K₀(t₁)`. Part 3 of Corollary 3.58.14 does not need this example: the witness `t₂ = t₁` shows that the hypothesis over `E(t₁)` does not follow from the hypothesis over `E`. The example is an example, and it is not a part of Theorem 3.58.7.
* The claim on the henselization is stated, as in `Singularity.T9Henselization.isTranscendentalType_henselization_iff`, inside an algebraically closed field `Ω` that is algebraic over a field of rank one.

## References

* The handbook, Volume 9, Section 3.58 (Definition 3.58.1, Lemmas 3.58.4 and 3.58.5, Theorem 3.58.7 and Corollary 3.58.14), and Chapter 10 (Definition 10.3.3, Lemma 10.3.8, Theorem 10.1.1 and Corollary 10.7.7).
* I. Kaplansky, "Maximal fields with valuations", Duke Math. J. 9 (1942).
-/

open Polynomial
open scoped NNReal

namespace Singularity

section Definitions

variable {K : Type*} [Field K] {Λ : Type*} [LinearOrder Λ]

/-- **A pseudo Cauchy sequence indexed by `Λ`** (Volume 9, Definition 3.58.1, part 1, and Definition 10.3.3, part 1). For `ρ < σ < τ` in `Λ`, the value `v(c τ - c σ)` is less than `v(c σ - c ρ)`. In additive notation this is `ν(c_σ - c_ρ) < ν(c_τ - c_σ)`. -/
def IsPseudoCauchyFamily (V : ValuationSubring K) (c : Λ → K) : Prop :=
  ∀ ρ σ τ : Λ, ρ < σ → σ < τ → V.valuation (c τ - c σ) < V.valuation (c σ - c ρ)

/-- **A limit of a pseudo Cauchy sequence indexed by `Λ`** (Definition 10.3.3, part 2). The element `t` is a limit of `c`: `v(t - c ρ) = v(c σ - c ρ)` for `ρ < σ`. -/
def IsPseudoLimitFamily (V : ValuationSubring K) (c : Λ → K) (t : K) : Prop :=
  ∀ ρ σ : Λ, ρ < σ → V.valuation (t - c ρ) = V.valuation (c σ - c ρ)

/-- **A family of transcendental type** (Volume 9, Definition 3.58.1, part 3). The family `c` in `E` is of transcendental type for the valuation subring `W` of `F`: for each polynomial `f` over `E`, the value `v(f(c ρ))` is constant from some index `ρ₀` on. The values are taken in `F`. -/
def IsTranscendentalTypeFamily {E F : Type*} [Field E] [Field F] [Algebra E F]
    (W : ValuationSubring F) (c : Λ → E) : Prop :=
  ∀ f : Polynomial E, ∃ ρ₀ : Λ, ∀ ρ : Λ, ρ₀ ≤ ρ →
    W.valuation (algebraMap E F (f.eval (c ρ))) = W.valuation (algebraMap E F (f.eval (c ρ₀)))

end Definitions

section Statement

universe u v

/-- **The statement of Target T9 for each index set** (Volume 9, Theorem 3.58.7 of the handbook, Theorem 10.1.1). This is `Singularity.PropertyMPseudoLimitStep` with a pseudo Cauchy sequence indexed by a totally ordered set `Λ` with no largest element in place of `ℕ`. It is proved as `Singularity.T9Family.propertyMPseudoLimitStepFamily_holds`. -/
def PropertyMPseudoLimitStepFamily : Prop :=
  ∀ (k E F : Type u) [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
    [IsScalarTower k E F], IsFunctionField k F → ∀ W : ValuationSubring F,
      (∀ a : k, algebraMap k F a ∈ W) → ringKrullDim W = 1 →
        ∀ (Λ : Type v) [LinearOrder Λ] [NoMaxOrder Λ] (t : F) (c : Λ → E),
          IntermediateField.adjoin E {t} = ⊤ →
          IsPseudoCauchyFamily W (fun ρ => algebraMap E F (c ρ)) →
          IsPseudoLimitFamily W (fun ρ => algebraMap E F (c ρ)) t →
          IsTranscendentalTypeFamily W c →
          HasPropertyM k (W.comap (algebraMap E F)) → HasPropertyM k W

end Statement

namespace T9Family

section Nat

variable {K : Type*} [Field K] {V : ValuationSubring K}

/-- For `Λ = ℕ`, a pseudo Cauchy family is a pseudo Cauchy sequence. -/
theorem isPseudoCauchyFamily_nat_iff {c : ℕ → K} :
    IsPseudoCauchyFamily V c ↔ IsPseudoCauchySeq V c :=
  Iff.rfl

/-- For `Λ = ℕ`, a limit of a family is a limit of a sequence. -/
theorem isPseudoLimitFamily_nat_iff {c : ℕ → K} {t : K} :
    IsPseudoLimitFamily V c t ↔ IsPseudoLimit V c t :=
  Iff.rfl

/-- For `Λ = ℕ`, the transcendental type of a family is the transcendental type of a sequence. -/
theorem isTranscendentalTypeFamily_nat_iff {E F : Type*} [Field E] [Field F] [Algebra E F]
    {W : ValuationSubring F} {c : ℕ → E} :
    IsTranscendentalTypeFamily W c ↔ IsTranscendentalType W c :=
  Iff.rfl

end Nat

section Cofinal

/-- **A strictly decreasing coinitial sequence.** Let the value group `Γ₀` be archimedean, and let `g : α → Γ₀` have no smallest value. Then there is a sequence `d n ∈ α` such that the values `g (d n)` decrease strictly and each value `g a` is larger than some `g (d n)`. The proof is the proof of `Singularity.T5Bridge.exists_strictAnti_cofinal` for a general function `g`. -/
theorem exists_strictAnti_coinitial {α Γ₀ : Type*} [Nonempty α]
    [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀] (g : α → Γ₀)
    (hbetter : ∀ a, ∃ a', g a' < g a) :
    ∃ d : ℕ → α, StrictAnti (fun n => g (d n)) ∧ ∀ a, ∃ n, g (d n) < g a := by
  obtain ⟨φ, hφ⟩ := exists_strictMono_nnreal Γ₀
  set S := Set.range g
  have hS : S.Nonempty := Set.range_nonempty g
  have hmin : ∀ s ∈ S, ∃ s' ∈ S, s' < s := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨a', h⟩ := hbetter a
    exact ⟨_, ⟨a', rfl⟩, h⟩
  have hd : ∀ n : ℕ, ∃ a : α, φ (g a) < realEndpoint φ S + 1 / ((n : ℝ≥0) + 1) := by
    intro n
    have hlt : sInf (φ '' S) < realEndpoint φ S + 1 / ((n : ℝ≥0) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hS.image φ) hlt
    exact ⟨a, h⟩
  choose d hd using hd
  obtain ⟨c, hc, hcd⟩ := exists_strictAnti_le g hbetter d
  refine ⟨c, hc, fun a => ?_⟩
  have he : realEndpoint φ S < φ (g a) := realEndpoint_lt hφ hmin ⟨a, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt he)
  have hdn : φ (g (d n)) < φ (g a) := (hd n).trans (lt_tsub_iff_left.mp hn)
  exact ⟨n + 1, (hc (Nat.lt_succ_self n)).trans_le ((hcd n).trans (hφ.lt_iff_lt.mp hdn).le)⟩

variable {F : Type*} [Field F] {V : ValuationSubring F} {Λ : Type*} [LinearOrder Λ]

/-- **The distances to a limit decrease** (Lemma 10.3.4). Let `c` be a pseudo Cauchy family indexed by `Λ` with no largest element, and let `t` be a limit of `c`. Then the values `v(t - c ρ)` decrease strictly. -/
theorem strictAnti_valuation_sub [NoMaxOrder Λ] {x : Λ → F} {t : F}
    (hcs : IsPseudoCauchyFamily V x) (hlim : IsPseudoLimitFamily V x t) :
    StrictAnti fun ρ => V.valuation (t - x ρ) := by
  intro ρ σ hρσ
  obtain ⟨τ, hστ⟩ := exists_gt σ
  show V.valuation (t - x σ) < V.valuation (t - x ρ)
  rw [hlim σ τ hστ, hlim ρ σ hρσ]
  exact hcs ρ σ τ hρσ hστ

/-- **A cofinal subsequence indexed by `ℕ`** (Volume 9, Lemma 10.3.8, part 2, for a pseudo Cauchy sequence). Let the value group be archimedean (rank one). Let `c` be a pseudo Cauchy family indexed by a nonempty `Λ` with no largest element, and let `t` be a limit of `c`. Then there is a strictly increasing map `e : ℕ → Λ` such that each `ρ ∈ Λ` is less than some `e n`. -/
theorem exists_cofinal_nat [NoMaxOrder Λ] [Nonempty Λ] [MulArchimedean V.ValueGroup]
    {x : Λ → F} {t : F} (hcs : IsPseudoCauchyFamily V x) (hlim : IsPseudoLimitFamily V x t) :
    ∃ e : ℕ → Λ, StrictMono e ∧ ∀ ρ, ∃ n, ρ < e n := by
  have hanti := strictAnti_valuation_sub hcs hlim
  obtain ⟨d, hd, hcof⟩ := exists_strictAnti_coinitial (fun ρ => V.valuation (t - x ρ))
    (fun ρ => by
      obtain ⟨σ, hσ⟩ := exists_gt ρ
      exact ⟨σ, hanti hσ⟩)
  refine ⟨d, fun m n hmn => hanti.lt_iff_gt.mp (hd hmn), fun ρ => ?_⟩
  obtain ⟨n, hn⟩ := hcof ρ
  exact ⟨n, hanti.lt_iff_gt.mp hn⟩

/-- **The subsequence is pseudo Cauchy.** For a pseudo Cauchy family `c` and a strictly increasing `e : ℕ → Λ`, the sequence `c ∘ e` is pseudo Cauchy. -/
theorem isPseudoCauchySeq_comp {x : Λ → F} (hcs : IsPseudoCauchyFamily V x) {e : ℕ → Λ}
    (he : StrictMono e) : IsPseudoCauchySeq V (fun n => x (e n)) :=
  fun _ _ _ h₁ h₂ => hcs _ _ _ (he h₁) (he h₂)

/-- **The subsequence has the same limit.** For a limit `t` of a family `c` and a strictly increasing `e : ℕ → Λ`, the element `t` is a limit of `c ∘ e`. -/
theorem isPseudoLimit_comp {x : Λ → F} {t : F} (hlim : IsPseudoLimitFamily V x t) {e : ℕ → Λ}
    (he : StrictMono e) : IsPseudoLimit V (fun n => x (e n)) t :=
  fun _ _ h => hlim _ _ (he h)

end Cofinal

section Transfer

variable {E F : Type*} [Field E] [Field F] [Algebra E F] {W : ValuationSubring F} {t : F}

/-- **The ball claim** (Volume 9, Lemma 3.58.4, part 1, and Lemma 10.3.8, part 1). Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, and let `f` be a polynomial over `E`. Then there is `N` such that each `a ∈ E` with `v(t - a) ≤ v(t - c N)` has `v(f(a)) = v(f(t))`.

By the lemma of Kaplansky there is `N` such that each term `v(f_i(t)) v(t - c N) ^ i` with `i ≥ 1` is less than `v(f(t))`. The Taylor expansion of `f` at `t` gives `f(a) - f(t) = ∑_{i ≥ 1} f_i(t) (a - t) ^ i`, and each term has a value at most `v(f_i(t)) v(t - c N) ^ i`. -/
theorem exists_valuation_eval_eq_of_le {c : ℕ → E} (h : IsTranscendentalPseudoLimit W c t)
    (f : E[X]) : ∃ N, ∀ a : E,
      W.valuation (t - algebraMap E F a) ≤ W.valuation (t - algebraMap E F (c N)) →
        W.valuation (algebraMap E F (f.eval a)) = W.valuation (aeval t f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, fun a _ => by simp⟩
  obtain ⟨N, hN⟩ := T9Kaplansky.exists_valuation_aeval_hasseDeriv_mul_lt h hf
  refine ⟨N, fun a ha => ?_⟩
  have hlt := (hN N le_rfl).2
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval,
    T9Kaplansky.aeval_eq_sum_hasseDeriv f t (algebraMap E F a), Finset.sum_range_succ']
  simp only [hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one]
  refine Valuation.map_add_eq_of_lt_right _ ?_
  refine Valuation.map_sum_lt _ (h.valuation_aeval_ne_zero hf) fun i _ => ?_
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_sub_swap]
  calc W.valuation (aeval t (hasseDeriv (i + 1) f)) *
        W.valuation (t - algebraMap E F a) ^ (i + 1)
      ≤ W.valuation (aeval t (hasseDeriv (i + 1) f)) *
        W.valuation (t - algebraMap E F (c N)) ^ (i + 1) := by
        gcongr
        exact zero_le
    _ < W.valuation (aeval t f) := hlt (i + 1) (by omega)

variable {Λ : Type*} [LinearOrder Λ]

/-- **The family has the type of the subsequence** (the converse of `isTranscendentalType_comp`). Let `c` be a pseudo Cauchy family in `E`, indexed by `Λ` with no largest element, with the limit `t`, and let `e : ℕ → Λ` be strictly increasing. If `c ∘ e` is of transcendental type, then `c` is of transcendental type. This does not use that `e` is cofinal. -/
theorem isTranscendentalTypeFamily_of_comp [NoMaxOrder Λ] {c : Λ → E}
    (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E F (c ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E F (c ρ)) t) {e : ℕ → Λ}
    (he : StrictMono e) (htt : IsTranscendentalType W (fun n => c (e n))) :
    IsTranscendentalTypeFamily W c := fun f => by
  have h : IsTranscendentalPseudoLimit W (fun n => c (e n)) t :=
    ⟨isPseudoCauchySeq_comp hcs he, isPseudoLimit_comp hlim he, htt⟩
  obtain ⟨N, hN⟩ := exists_valuation_eval_eq_of_le h f
  have hanti := strictAnti_valuation_sub hcs hlim
  exact ⟨e N, fun ρ hρ => by rw [hN (c ρ) (hanti.antitone hρ), hN (c (e N)) le_rfl]⟩

/-- **The subsequence has the type of the family.** If the family `c` is of transcendental type and `e : ℕ → Λ` is strictly increasing and cofinal, then `c ∘ e` is of transcendental type. -/
theorem isTranscendentalType_comp {c : Λ → E} (htt : IsTranscendentalTypeFamily W c)
    {e : ℕ → Λ} (he : StrictMono e) (hcof : ∀ ρ, ∃ n, ρ < e n) :
    IsTranscendentalType W (fun n => c (e n)) := fun f => by
  obtain ⟨ρ₀, h₀⟩ := htt f
  obtain ⟨N, hN⟩ := hcof ρ₀
  exact ⟨N, fun n hn => by rw [h₀ _ (hN.le.trans (he.monotone hn)), h₀ _ hN.le]⟩

/-- **The family and the subsequence have the same type** (Lemma 10.3.8, parts 1 and 2, in the form used for the passage to `ℕ`). Let `c` be a pseudo Cauchy family in `E` with the limit `t`, and let `e : ℕ → Λ` be strictly increasing and cofinal. Then `c` is of transcendental type if and only if `c ∘ e` is of transcendental type. -/
theorem isTranscendentalTypeFamily_iff_comp [NoMaxOrder Λ] {c : Λ → E}
    (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E F (c ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E F (c ρ)) t) {e : ℕ → Λ}
    (he : StrictMono e) (hcof : ∀ ρ, ∃ n, ρ < e n) :
    IsTranscendentalTypeFamily W c ↔ IsTranscendentalType W (fun n => c (e n)) :=
  ⟨fun htt => isTranscendentalType_comp htt he hcof,
    isTranscendentalTypeFamily_of_comp hcs hlim he⟩

/-- **A family of transcendental type is not empty.** The definition of the transcendental type for the zero polynomial gives an index. -/
theorem nonempty_of_isTranscendentalTypeFamily {c : Λ → E} (htt : IsTranscendentalTypeFamily W c) :
    Nonempty Λ :=
  ⟨(htt 0).choose⟩

/-- **The passage to `ℕ`.** Let the value group be archimedean (rank one), and let `t` be a limit of a pseudo Cauchy family `c` in `E` of transcendental type, indexed by `Λ` with no largest element. Then there is a strictly increasing cofinal `e : ℕ → Λ`, and `t` is a limit of the sequence `c ∘ e`, which is pseudo Cauchy and of transcendental type. -/
theorem exists_isTranscendentalPseudoLimit [NoMaxOrder Λ] [MulArchimedean W.ValueGroup]
    {c : Λ → E} (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E F (c ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E F (c ρ)) t)
    (htt : IsTranscendentalTypeFamily W c) :
    ∃ e : ℕ → Λ, StrictMono e ∧ (∀ ρ, ∃ n, ρ < e n) ∧
      IsTranscendentalPseudoLimit W (fun n => c (e n)) t := by
  have := nonempty_of_isTranscendentalTypeFamily htt
  obtain ⟨e, he, hcof⟩ := exists_cofinal_nat hcs hlim
  exact ⟨e, he, hcof, isPseudoCauchySeq_comp hcs he, isPseudoLimit_comp hlim he,
    isTranscendentalType_comp htt he hcof⟩

/-- **No limit in the field** (Volume 9, Lemma 10.3.8, part 1, and Corollary 3.58.14, part 3). A pseudo Cauchy family in `E` with a limit `b ∈ E` is not of transcendental type. For `f = X - b` the value `v(f(c ρ)) = v(b - c ρ)` decreases strictly, so it is not constant from any index on. -/
theorem not_isTranscendentalTypeFamily_of_mem [NoMaxOrder Λ] {c : Λ → E} {b : E}
    (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E F (c ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E F (c ρ)) (algebraMap E F b)) :
    ¬ IsTranscendentalTypeFamily W c := by
  intro htt
  have hanti := strictAnti_valuation_sub hcs hlim
  obtain ⟨ρ₀, h₀⟩ := htt (X - C b)
  obtain ⟨ρ₁, h₁⟩ := exists_gt ρ₀
  have hval : ∀ ρ, W.valuation (algebraMap E F ((X - C b).eval (c ρ))) =
      W.valuation (algebraMap E F b - algebraMap E F (c ρ)) := fun ρ => by
    rw [eval_sub, eval_X, eval_C, map_sub, Valuation.map_sub_swap]
  have h := h₀ ρ₁ h₁.le
  rw [hval, hval] at h
  exact (hanti h₁).ne h

end Transfer

section Henselization

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]

/-- **An archimedean value group from powers.** If for each `e` with `v(e) < 1` and each `y ≠ 0` some power `v(e) ^ n` is less than `v(y)`, then the value group is archimedean. The proof is the proof of `Singularity.T5Bridge.mulArchimedean_valueGroup`. -/
theorem mulArchimedean_of_pow_lt {W : ValuationSubring Ω}
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    MulArchimedean W.ValueGroup := by
  refine ⟨fun γ g hg => ?_⟩
  obtain ⟨a, rfl⟩ := W.valuation_surjective γ
  obtain ⟨b, rfl⟩ := W.valuation_surjective g
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by simp⟩
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hg
  have hb' : W.valuation b⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hg
  obtain ⟨n, hn⟩ := harch _ _ hb' (inv_ne_zero ha)
  refine ⟨n, ?_⟩
  rw [map_inv₀, map_inv₀, inv_pow] at hn
  have ha0 : 0 < W.valuation a := zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 ha)
  have hbn : 0 < W.valuation b ^ n := pow_pos (zero_lt_one.trans hg) n
  exact ((inv_lt_inv₀ hbn ha0).1 hn).le

/-- **The value group of `Ω` is archimedean.** Let `Ω` be algebraic over a field `K` such that `W ∩ K` has dimension 1. Then the value group of `W` is archimedean. -/
theorem mulArchimedean_of_comap {K : Type*} [Field K] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (W : ValuationSubring Ω) (hdim : ringKrullDim (W.comap (algebraMap K Ω)) = 1) :
    MulArchimedean W.ValueGroup :=
  mulArchimedean_of_pow_lt fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq rfl hdim he hy

variable {Λ : Type*} [LinearOrder Λ]

/-- **Transcendental type over `E` and over `E^h` for each index set** (box F2, Volume 9, Lemma 3.58.5, part 3, Lemma 10.3.11, part 3, and Theorem 3.58.7 of the handbook). Let `Ω` be an algebraically closed field with a valuation subring `W`, and let `K ⊆ Ω` be a subfield with `Ω/K` algebraic, such that `W ∩ K` has dimension 1. Let `E^h` be the henselization `Singularity.henselizationOver W` of `E` in `Ω`. Let `t ∈ Ω` be a limit of a pseudo Cauchy family `c` in `E`, indexed by `Λ` with no largest element. Then `c` is of transcendental type over `E` if and only if it is of transcendental type over `E^h`.

For the direction from `E` to `E^h`, take the cofinal subsequence `c ∘ e`. It is of transcendental type over `E`, so over `E^h` by `Singularity.T9Henselization.isTranscendentalType_henselization_iff`. Then `isTranscendentalTypeFamily_of_comp` over `E^h` gives the family. The other direction is clear. -/
theorem isTranscendentalTypeFamily_henselization_iff [IsAlgClosed Ω] [NoMaxOrder Λ] {K : Type*}
    [Field K] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (W : ValuationSubring Ω)
    (hdim : ringKrullDim (W.comap (algebraMap K Ω)) = 1) {c : Λ → E} {t : Ω}
    (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E Ω (c ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E Ω (c ρ)) t) :
    IsTranscendentalTypeFamily W c ↔
      IsTranscendentalTypeFamily W (fun ρ => algebraMap E (henselizationOver (F := E) W) (c ρ)) := by
  set H := henselizationOver (F := E) W
  have hmap : ∀ x : E, algebraMap H Ω (algebraMap E H x) = algebraMap E Ω x := fun _ => rfl
  constructor
  · intro htt
    have := mulArchimedean_of_comap W hdim
    obtain ⟨e, he, hcof, h⟩ := exists_isTranscendentalPseudoLimit hcs hlim htt
    have hH := (T9Henselization.isTranscendentalType_henselization_iff W hdim h.pseudoCauchy
      h.pseudoLimit).mp h.transcendentalType
    refine isTranscendentalTypeFamily_of_comp (E := H) (t := t) ?_ ?_ he hH
    · simpa only [hmap] using hcs
    · simpa only [hmap] using hlim
  · intro htt f
    obtain ⟨ρ₀, h₀⟩ := htt (f.map (algebraMap E H))
    refine ⟨ρ₀, fun ρ hρ => ?_⟩
    have hev : ∀ σ, algebraMap H Ω ((f.map (algebraMap E H)).eval (algebraMap E H (c σ))) =
        algebraMap E Ω (f.eval (c σ)) := fun σ => by
      rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, hmap]
    have := h₀ ρ hρ
    rwa [hev, hev] at this

end Henselization

section Theorem

universe u v

variable {Λ : Type v} [LinearOrder Λ] [NoMaxOrder Λ]

/-- **Target T9 for each index set** (Volume 9, Theorem 3.58.7 of the handbook, Theorem 10.1.1). Let `k ⊆ E ⊆ F` be fields, let `F` be finitely generated over `k`, and let `W` be a valuation subring of `F` of rank one that contains `k`. Let `t ∈ F` with `F = E(t)`, and let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, indexed by a totally ordered set `Λ` with no largest element. If `E` has the property M, then `F` has the property M.

Rank one gives an archimedean value group (`Singularity.T5Bridge.mulArchimedean_valueGroup`). So `c` has a cofinal subsequence indexed by `ℕ` of transcendental type with the limit `t`, and `Singularity.T9Assembly.propertyMPseudoLimitStep_holds` applies to it. -/
theorem propertyMPseudoLimitStepFamily_holds : PropertyMPseudoLimitStepFamily.{u, v} := by
  intro k E F _ _ _ _ _ _ _ hF W hk hdim Λ _ _ t c hadj hcs hlim htt hM
  have := T5Bridge.mulArchimedean_valueGroup hdim
  obtain ⟨e, -, -, h⟩ := exists_isTranscendentalPseudoLimit hcs hlim htt
  exact T9Assembly.propertyMPseudoLimitStep_holds k E F hF W hk hdim t (fun n => c (e n)) hadj
    h.pseudoCauchy h.pseudoLimit h.transcendentalType hM

variable {k E F : Type u} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
  [IsScalarTower k E F] {W : ValuationSubring F} {t : F} {c : Λ → E}

/-- **The property M of `E(t)` for each index set** (Volume 9, Theorem 3.58.7 of the handbook, the main claim, for a subfield `E(t)` of `F`). Let `W` have rank one, and let `t ∈ F` be a limit of a pseudo Cauchy family `c` in `E` of transcendental type, indexed by `Λ` with no largest element. If `E` has the property M, then `E(t)` has the property M for the restriction of `W`. -/
theorem hasPropertyM_adjoin (hdim : ringKrullDim W = 1)
    (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E F (c ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E F (c ρ)) t)
    (htt : IsTranscendentalTypeFamily W c) (hM : HasPropertyM k (W.comap (algebraMap E F))) :
    HasPropertyM k (W.comap (algebraMap (IntermediateField.adjoin E {t}) F)) := by
  have := T5Bridge.mulArchimedean_valueGroup hdim
  obtain ⟨e, -, -, h⟩ := exists_isTranscendentalPseudoLimit hcs hlim htt
  exact T9Subfield.hasPropertyM_adjoin W t (fun n => c (e n)) h.pseudoCauchy h.pseudoLimit
    h.transcendentalType hM

omit [Algebra k E] [Algebra k F] [IsScalarTower k E F] in
/-- **The limit is transcendental for each index set** (Volume 9, Lemma 3.58.4, part 3, and Theorem 3.58.7 of the handbook). Let `W` have rank one, and let `t` be a limit of a pseudo Cauchy family in `E` of transcendental type. Then `t` is transcendental over `E`. -/
theorem transcendental (hdim : ringKrullDim W = 1)
    (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E F (c ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E F (c ρ)) t)
    (htt : IsTranscendentalTypeFamily W c) : Transcendental E t := by
  have := T5Bridge.mulArchimedean_valueGroup hdim
  obtain ⟨e, -, -, h⟩ := exists_isTranscendentalPseudoLimit hcs hlim htt
  exact h.transcendental

omit [Algebra k E] [Algebra k F] [IsScalarTower k E F] in
/-- **The step is immediate for each index set** (box F1, Volume 9, Lemma 3.58.4, part 3, and Theorem 3.58.7 of the handbook). Let `W` have rank one, and let `t` be a limit of a pseudo Cauchy family in `E` of transcendental type. Then `E(t)|E` is immediate: each nonzero `z ∈ E(t)` has `a ∈ E` with `v(z - a) < v(z)`. -/
theorem isImmediateWithin_adjoin (hdim : ringKrullDim W = 1)
    (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E F (c ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E F (c ρ)) t)
    (htt : IsTranscendentalTypeFamily W c) :
    IsImmediateWithin W (Set.range (algebraMap E F)) (IntermediateField.adjoin E {t} : Set F) := by
  have := T5Bridge.mulArchimedean_valueGroup hdim
  obtain ⟨e, -, -, h⟩ := exists_isTranscendentalPseudoLimit hcs hlim htt
  exact T9Immediate.isImmediateWithin_adjoin h.pseudoCauchy h.pseudoLimit h.transcendentalType

/-- **Theorem 3.58.7 for each index set** (Volume 9 of the handbook, Theorem 10.1.1). Let `k ⊆ E ⊆ F` be fields, let `W` be a valuation subring of `F` of rank one, and let `t ∈ F` be a limit of a pseudo Cauchy family `c` in `E` of transcendental type, indexed by a totally ordered set `Λ` with no largest element. If `E` has the property M, then `E(t)` has the property M, `t` is transcendental over `E`, and `E(t)|E` is immediate. The claim on the henselization is `isTranscendentalTypeFamily_henselization_iff`. -/
theorem stepOfTranscendentalType (hdim : ringKrullDim W = 1)
    (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E F (c ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E F (c ρ)) t)
    (htt : IsTranscendentalTypeFamily W c) (hM : HasPropertyM k (W.comap (algebraMap E F))) :
    HasPropertyM k (W.comap (algebraMap (IntermediateField.adjoin E {t}) F)) ∧
      Transcendental E t ∧
      IsImmediateWithin W (Set.range (algebraMap E F)) (IntermediateField.adjoin E {t} : Set F) :=
  ⟨hasPropertyM_adjoin hdim hcs hlim htt hM, transcendental hdim hcs hlim htt,
    isImmediateWithin_adjoin hdim hcs hlim htt⟩

end Theorem

section Tower

universe u v w

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}
  {Λ₁ : Type v} [LinearOrder Λ₁] [NoMaxOrder Λ₁] {Λ₂ : Type w} [LinearOrder Λ₂] [NoMaxOrder Λ₂]

/-- **Towers of transcendental type for each index set** (box F3, Volume 9, Corollary 3.58.14, part 1, and Corollary 10.7.7, part 1, of the handbook). Let `V` have rank one, and let `E` be an intermediate field of `K/k` with the property M. Let `t₁ ∈ K` be a limit of a pseudo Cauchy family `c₁` in `E` of transcendental type, and let `t₂ ∈ K` be a limit of a pseudo Cauchy family `c₂` in `E(t₁) = k(E ∪ {t₁})` of transcendental type. The index sets have no largest element. Then `E(t₁)` and `E(t₁, t₂)` have the property M, `E(t₁, t₂)` is immediate over `E`, and `t₁, t₂` are algebraically independent over `E`. -/
theorem tower (hdim : ringKrullDim V = 1) {E : IntermediateField k K} {t₁ t₂ : K} {c₁ : Λ₁ → E}
    {c₂ : Λ₂ → IntermediateField.adjoin k (insert t₁ (E : Set K))}
    (hcs₁ : IsPseudoCauchyFamily V (fun ρ => algebraMap E K (c₁ ρ)))
    (hlim₁ : IsPseudoLimitFamily V (fun ρ => algebraMap E K (c₁ ρ)) t₁)
    (htt₁ : IsTranscendentalTypeFamily V c₁)
    (hcs₂ : IsPseudoCauchyFamily V (fun ρ => algebraMap _ K (c₂ ρ)))
    (hlim₂ : IsPseudoLimitFamily V (fun ρ => algebraMap _ K (c₂ ρ)) t₂)
    (htt₂ : IsTranscendentalTypeFamily V c₂) (hM : HasPropertyM k (V.comap (algebraMap E K))) :
    HasPropertyM k (V.comap (algebraMap (IntermediateField.adjoin k (insert t₁ (E : Set K))) K)) ∧
      HasPropertyM k (V.comap (algebraMap (IntermediateField.adjoin k
        (insert t₂ (IntermediateField.adjoin k (insert t₁ (E : Set K)) : Set K))) K)) ∧
      IsImmediateWithin V (E : Set K) (IntermediateField.adjoin k
        (insert t₂ (IntermediateField.adjoin k (insert t₁ (E : Set K)) : Set K)) : Set K) ∧
      AlgebraicIndependent E ![t₁, t₂] := by
  have := T5Bridge.mulArchimedean_valueGroup hdim
  obtain ⟨e₁, -, -, h₁⟩ := exists_isTranscendentalPseudoLimit hcs₁ hlim₁ htt₁
  obtain ⟨e₂, -, -, h₂⟩ := exists_isTranscendentalPseudoLimit hcs₂ hlim₂ htt₂
  exact T9Tower.tower h₁ h₂ hM

/-- **A finite step inside the henselization after a tower, for each index set** (box F3, Volume 9, Corollary 3.58.14, part 2, and Corollary 10.7.7, part 2, of the handbook). Let `K` be a function field over `k`, let `Ω` be an algebraically closed field algebraic over `K`, and let `V = W ∩ K` have rank one. Let `E`, `t₁` and `t₂` be as in `tower`, and let `K` lie in the henselization of `E(t₁, t₂)` in `Ω`. Then `K` has the property M for `V`, and `V` has local uniformization. -/
theorem tower_le_henselization {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω] {W : ValuationSubring Ω}
    (hVW : W.comap (algebraMap K Ω) = V) (hdim : ringKrullDim V = 1) (hK : IsFunctionField k K)
    {E : IntermediateField k K} {t₁ t₂ : K} {c₁ : Λ₁ → E}
    {c₂ : Λ₂ → IntermediateField.adjoin k (insert t₁ (E : Set K))}
    (hcs₁ : IsPseudoCauchyFamily V (fun ρ => algebraMap E K (c₁ ρ)))
    (hlim₁ : IsPseudoLimitFamily V (fun ρ => algebraMap E K (c₁ ρ)) t₁)
    (htt₁ : IsTranscendentalTypeFamily V c₁)
    (hcs₂ : IsPseudoCauchyFamily V (fun ρ => algebraMap _ K (c₂ ρ)))
    (hlim₂ : IsPseudoLimitFamily V (fun ρ => algebraMap _ K (c₂ ρ)) t₂)
    (htt₂ : IsTranscendentalTypeFamily V c₂) (hM : HasPropertyM k (V.comap (algebraMap E K)))
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
      ((IntermediateField.adjoin k (insert t₂
        (IntermediateField.adjoin k (insert t₁ (E : Set K)) : Set K))).map
          (IsScalarTower.toAlgHom k K Ω))) :
    HasPropertyM k V ∧ HasLocalUniformization k V :=
  T9Tower.hasPropertyM_of_le_henselization hVW hdim hK hle
    (tower hdim hcs₁ hlim₁ htt₁ hcs₂ hlim₂ htt₂ hM).2.1

/-- **The hypothesis on `t₂` over the henselization** (Volume 9, Corollary 3.58.14, part 3, first sentence, and Corollary 10.7.7, part 3). The hypothesis on `t₂` in `tower` is that `t₂` is a limit of a pseudo Cauchy family in the base `E₁ = E(t₁)` of transcendental type. Inside an algebraically closed field `Ω` as in `isTranscendentalTypeFamily_henselization_iff`, this can be checked over the henselization `E₁^h` in place of `E₁`. This is `isTranscendentalTypeFamily_henselization_iff` for the base `E₁`. -/
theorem tower_hypothesis_henselization_iff {E₁ Ω : Type*} [Field E₁] [Field Ω] [Algebra E₁ Ω]
    [IsAlgClosed Ω] {K' : Type*} [Field K'] [Algebra K' Ω] [Algebra.IsAlgebraic K' Ω]
    (W : ValuationSubring Ω) (hdim : ringKrullDim (W.comap (algebraMap K' Ω)) = 1)
    {c₂ : Λ₂ → E₁} {t₂ : Ω}
    (hcs : IsPseudoCauchyFamily W (fun ρ => algebraMap E₁ Ω (c₂ ρ)))
    (hlim : IsPseudoLimitFamily W (fun ρ => algebraMap E₁ Ω (c₂ ρ)) t₂) :
    IsTranscendentalTypeFamily W c₂ ↔
      IsTranscendentalTypeFamily W
        (fun ρ => algebraMap E₁ (henselizationOver (F := E₁) W) (c₂ ρ)) :=
  isTranscendentalTypeFamily_henselization_iff W hdim hcs hlim

omit [NoMaxOrder Λ₁] in
/-- **The hypothesis on `t₂` does not follow from the same condition over `E`** (Volume 9, Corollary 3.58.14, part 3, second sentence, and Corollary 10.7.7, part 3). Let `t₁ ∈ K` be a limit of a pseudo Cauchy family `c₁` in `E` of transcendental type. Take `t₂ = t₁`. Then `t₂` is a limit of a pseudo Cauchy family in `E` of transcendental type, namely `c₁`. But no pseudo Cauchy family in `E(t₁) = k(E ∪ {t₁})` of transcendental type, with any index set with no largest element, has the limit `t₂`, because `t₂ ∈ E(t₁)` (`not_isTranscendentalTypeFamily_of_mem`). -/
theorem tower_hypothesis_not_of_base {E : IntermediateField k K} {t₁ : K} {c₁ : Λ₁ → E}
    (hcs₁ : IsPseudoCauchyFamily V (fun ρ => algebraMap E K (c₁ ρ)))
    (hlim₁ : IsPseudoLimitFamily V (fun ρ => algebraMap E K (c₁ ρ)) t₁)
    (htt₁ : IsTranscendentalTypeFamily V c₁) :
    (IsPseudoCauchyFamily V (fun ρ => algebraMap E K (c₁ ρ)) ∧
      IsPseudoLimitFamily V (fun ρ => algebraMap E K (c₁ ρ)) t₁ ∧
      IsTranscendentalTypeFamily V c₁) ∧
    ∀ (Λ : Type w) [LinearOrder Λ] [NoMaxOrder Λ]
      (c₂ : Λ → IntermediateField.adjoin k (insert t₁ (E : Set K))),
      IsPseudoCauchyFamily V (fun ρ => algebraMap _ K (c₂ ρ)) →
      IsPseudoLimitFamily V (fun ρ => algebraMap _ K (c₂ ρ)) t₁ →
      ¬ IsTranscendentalTypeFamily V c₂ := by
  refine ⟨⟨hcs₁, hlim₁, htt₁⟩, fun Λ _ _ c₂ hcs₂ hlim₂ => ?_⟩
  set E₁ := IntermediateField.adjoin k (insert t₁ (E : Set K))
  have ht : t₁ ∈ E₁ := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  exact not_isTranscendentalTypeFamily_of_mem (b := (⟨t₁, ht⟩ : E₁)) hcs₂ hlim₂

end Tower

end T9Family

end Singularity
