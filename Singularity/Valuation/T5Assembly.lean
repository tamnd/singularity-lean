/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Bridge
import Singularity.Valuation.T4Assembly

/-!
# The assembly of Target T5 from named hypotheses

This file is Level 0 of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678). It states the second statement of Target T5, the henselian rationality `HenselianRationalSecondLevel p` (T5-HR, box A4). It proves the statement `Singularity.PropertyMSecondLevel p` of Part T5-R and the statement `HenselianRationalSecondLevel p` from named hypotheses of type `Prop`. Each hypothesis is one statement of the plan of Target T5 or of the handbook, Volume 9, Sections 3.45 to 3.60, cited by its number. The reductions are fully proved. The hypotheses are not proved, so Target T5 is not proved here.

Let `(x, t₁, t₂)` be the data of Part T5-R (`Singularity.IsRationalSecondLevel`), let `K₀ = k(x)`, `E₁ = k(x, t₁)`, and let `λ₁` be the distance of `t₁` from `K₀`. Let `Ω` be an algebraically closed field that is algebraic over `F`, with a valuation ring `W` over `V`, let `ι : F → Ω` be the embedding, and let `N₂ = h(ι F)` be the henselization of `F` in `Ω`. The values are in multiplicative notation.

1. **The base field** (box D1). Theorem 3.47.2, part 3 (`Singularity.T4Assembly.RationalFieldM`) gives M(`E₁`) for each `λ₁`, finite or infinite (`hasPropertyM_baseField`).
2. **The case of transcendental type** (cells 1 and 2 of the plan, Volume 9, Corollary 3.59.11). Box B2 gives a pseudo Cauchy sequence in `E₁` of transcendental type with the limit `t₂`, indexed by `ℕ`, and `F = E₁(t₂)`. So Target T9 (`Singularity.PropertyMPseudoLimitStep`) and step 1 give M(`F`). The proof does not split on `λ₁`.
3. **The case `λ₁ = ∞`** (cell 1 of the plan, Proposition 9.2.1 of Part 9 of the handbook). The element `t₁` is in the closure of `K₀`, so `k(x, t₂)` is immediate over `K₀` and dense in `F` (`ExchangeOfLevels`). Theorem 3.47.2, part 3, gives M(`k(x, t₂)`). The element `t₁` is transcendental over `k(x, t₂)` (box B1), and `F = k(x, t₂)(t₁)`. So Proposition 3.45.10 (`Singularity.T4Assembly.PurelyTranscendentalStep`) and the transfer of Theorem 5.10.3 give M(`F`). This case needs no Target T4. Target T4 (`Singularity.PropertyMCompleteFirstLevel`) with `s = 2` gives a second proof.
4. **The case `λ₁ < ∞` of algebraic type** (cells 3 and 4 of the plan, Section 3.5 of the plan). The second level exchange (`SecondLevelExchange`, which is false at `τ = 1` by the handbook, Theorem 9.71.8) gives an exchange pair `(u, v)` with `u ∈ F` and `v ∈ N₂` (`IsExchangePair`). Corollaries P' and P'' of the plan give M(`k(x, u, v)`) (`ExchangeBasePropertyM`). If `v ∉ ι F`, the descent by perturbation (`DescentByPerturbation`, Theorem P of the plan) gives M(`F`). If `v ∈ ι F`, then `F ⊆ k(x, u, v)^h`, and Lemma 3.45.8 (proved in Lean, `Singularity.T2Transfer.hasPropertyM_of_denseSubfield` with `Singularity.T2Assembly.finite_separable_dense_of_le_henselization`) gives M(`F`).
5. **The weak form of the exchange** (box G7). If the first Krasner exchange of Setting S stops (`IsOneStepCase`), then `SecondLevelExchangeOneStep` gives an exchange pair, and step 4 gives M(`F`).
6. **The case `m = 1`** (box A5). The data of Part T5-R do not hold for `m = 1` (box B4): both distances are infinite (Theorem 9.2.4 of Part 9 of the handbook). So M(`F`) holds in this case with no hypothesis.
7. **The henselian rationality** (box A4). The skeleton of the proof of Target T1 at the second level (`HenselianSkeleton`, steps HR1, HR2, HR3a, HR3b, HR3d and HR3e of the plan) reduces T5-HR to the approximate Frobenius grading (`ApproximateFrobeniusGrading`, HR3c), the termination of the algebraic type (`AlgebraicTypeTermination`, HR4) and the purely inseparable step (`PurelyInseparableSecondLevel`, HR5). The statement `AlgebraicTypeTermination` is false at `τ = 1` (handbook Theorem 9.71.8), so this reduction is vacuous. `Singularity.T5FrobeniusGrading` gives the reduction from the live statements.

## Main definitions

* `HenselianRationalSecondLevel`: the statement T5-HR of Target T5 (box A4).
* `baseIn`: the field `k(x, u)` of `F`, as an intermediate field of `Ω/k`.
* `HasFiniteAlgebraicDistance`: the distance of `η` from the algebraic closure of `B` is finite.
* `IsGoodOver`: the element `η` is dense over `B`, or of transcendental type over `B`.
* `IsExchangePair`: the conclusion of the second level exchange.
* `IsOneStepCase`: the first Krasner exchange of Setting S stops.
* The named hypotheses `ExchangeOfLevels` (Lemma 3.57.3 for cell 1), `DescentByPerturbation` (Theorem P), `ExchangeBasePropertyM` (Corollaries P' and P''), `SecondLevelExchange` (SLE), `SecondLevelExchangeOneStep` (the weak form of SLE), `ApproximateFrobeniusGrading` (HR3c), `AlgebraicTypeTermination` (HR4), `PurelyInseparableSecondLevel` (HR5) and `HenselianSkeleton` (the skeleton of T5-HR).
* `T5TranscendentalHypotheses`, `T5DescentHypotheses` and `T5Hypotheses`: the hypotheses of the main theorems. `T5Hypotheses` has no false statement. The false statements `SecondLevelExchange` and `AlgebraicTypeTermination` are explicit hypotheses of the vacuous theorems, with the imported statements Theorem 3.47.2 (`Singularity.T4Assembly.RationalFieldM`) and Proposition 3.45.10 (`Singularity.T4Assembly.PurelyTranscendentalStep`) of Target T4 and Target T9 (`Singularity.PropertyMPseudoLimitStep`).

## Main results

* `propertyMSecondLevelTranscendental_of_hypotheses`: `T5TranscendentalHypotheses p` gives `Singularity.PropertyMSecondLevelTranscendental p` (box A2 in a conditional form).
* `propertyMSecondLevelAlgebraic_of_hypotheses`: `T5DescentHypotheses p` and `SecondLevelExchange p` give `Singularity.PropertyMSecondLevelAlgebraic p` (box A3 in a conditional form).
* `propertyMSecondLevel_of_hypotheses`: `T5Hypotheses p` and `SecondLevelExchange p` give `Singularity.PropertyMSecondLevel p` (box A1). It is vacuous.
* `henselianRationalSecondLevel_of_hypotheses`: `T5Hypotheses p`, `AlgebraicTypeTermination p` and `HenselianSkeleton p` give `HenselianRationalSecondLevel p` (box A4). It is vacuous.
* The theorems with the hypothesis `SecondLevelExchange p` or `AlgebraicTypeTermination p` are vacuous: these statements are false at `τ = 1` (handbook Theorem 9.71.8). The live forms are in `Singularity.T5FrobeniusGrading`.
* `hasPropertyM_of_eq_one`: the case `m = 1` (box A5), with no hypothesis.
* `hasPropertyM_baseField`: M(`k(x, t₁)`) for each `λ₁` (box D1 from Theorem 3.47.2).
* `hasPropertyM_of_not_hasFiniteDistance`: the case `λ₁ = ∞` from Lemma 3.57.3, Theorem 3.47.2 and Proposition 3.45.10, with no Target T4. `hasPropertyM_of_not_hasFiniteDistance_of_completeFirstLevel` is the proof with Target T4.
* `hasPropertyM_of_not_isAlgebraicApproximationType`: the case of transcendental type, for each `λ₁`.
* `hasPropertyM_of_isExchangePair`: an exchange pair gives M(`F`).
* `hasPropertyM_of_oneStepCase` and `secondLevelExchangeOneStep_of_secondLevelExchange`: the weak form of the exchange (box G7 in a conditional form).

## The choices

* The fields of the second level that are not subfields of `F` are intermediate fields of `Ω/k`, with an algebraically closed field `Ω` that is algebraic over `F` and a valuation ring `W` of `Ω` with `W ∩ F = V`. These are the binders of `Singularity.T1DescentAssembly` and `Singularity.T2Assembly`. The henselization is `Singularity.henselization`. The main theorems take `Ω = AlgebraicClosure F` and `W` from `Singularity.ValuationSubring.exists_comap_eq`.
* `HenselianRationalSecondLevel` states T5-HR for the data of Part T5-R inside `Ω`. The field `L` contains `N₂`, `L/N₂` is finite and immediate, and the conclusion is that `L` is a henselization of `k(x, t₁', t₂')` (`Singularity.IsHenselizationIn`) for some `t₁', t₂' ∈ L`. The data of Part T5-R include `λ₂ < ∞`. The case `λ₂ = ∞` belongs to Target T4.
* The plan first used Target T4 for cell 1. The handbook proves cell 1 from Theorem 3.47.2, part 3, and Proposition 3.45.10 (Proposition 9.2.1 of Part 9), so the hypotheses of the main theorems do not contain Target T4. The file keeps the proof from Target T4 as a second proof.
* The handbook proves M(`k(x, t₁)`) for each `λ₁` (Proposition 9.3.2 of Part 9). So the case of transcendental type needs no case split on `λ₁`, and the base field is the imported statement `Singularity.T4Assembly.RationalFieldM` with `z = t₁`.
* The distance `dist(η, B^ac)` of Theorem P is finite if there is `y ≠ 0` with `v y ≤ v(η - a)` for each `a` algebraic over `B` (`HasFiniteAlgebraicDistance`). This is the form of `Singularity.HasFiniteDistance` for the algebraic closure.
* The plan states SLE with the condition that `v` is dense or of transcendental type over `k(x, u)`. The pair of case (b) of Section 3.5 of the plan has the condition on `u - v` over `k(x, v)` in place of it. `IsExchangePair` accepts the two conditions, so that the pair of case (b) is an exchange pair, and `ExchangeBasePropertyM` covers Corollary P''. This makes `SecondLevelExchange` weaker than the form of the plan. `SecondLevelExchange` also has the hypothesis that the approximation type of `t₂` is algebraic, because the other case does not need it.
* `ExchangeBasePropertyM` gives M(`k(x, u, v)`) as a subfield of `Ω`, and also as a subfield of `F` if `v ∈ ι F`. The second form is the first form after a valued isomorphism (box E6 of the plan, `Singularity.T5Perturb.hasPropertyM_of_algEquiv`), which this file does not import. With the second form, the case `v ∈ ι F` uses Lemma 3.45.8 in Lean and needs no other hypothesis.
* `IsOneStepCase` is Setting S in the main case with the condition (K) and a separable polynomial `g`, where one of the cases (a) and (b) of Section 3.5 of the plan holds and the distance of `η` from `k(x, t₂)^ac` is finite if `η ∉ ι F`. The main case is `ι t₁ ∈ k(x, η)` (the case `g = P(X) - t₁` of Theorem 3.59.14, part 4). The condition (K) is the condition of Krasner's lemma: `v(t₂ - η) < v(η' - η)` for each other root `η'` of `g`. Then the pair `(t₂, η)` is an exchange pair by Krasner's lemma. The file does not prove this. It states `SecondLevelExchangeOneStep` with an exchange pair as its conclusion, so that it is a consequence of `SecondLevelExchange`.
* `ExchangeOfLevels` has the full data of Part T5-R as hypotheses. With `ringKrullDim V = 1` the data give `m > 0` (box B3). Without `m > 0` the valuation can be trivial on `K₀`.
* `ApproximateFrobeniusGrading` states the bound of HR3c with a fixed loss: there is `y₀ ≠ 0` with `v(c_{a,j}^p x^a t₁^j) · v(y₀) ≤ v(∑ c_{a,j}^p x^a t₁^j)` for each family `c` in `N₁ = h(k(x, t₁))`. In additive notation the value of each component is at least the value of the sum minus a constant.
* `AlgebraicTypeTermination` states HR4 with its conclusion: new coordinates `t₁', t₂' ∈ N₂` such that `N₂` is the henselization of `k(x, t₁', t₂')` and `t₂'` is dense or of transcendental type over the henselization of `k(x, t₁')`.
* `HenselianSkeleton` is the implication from HR3c, HR4 and HR5 to T5-HR. It holds the steps HR1, HR2, HR3a, HR3b, HR3d and HR3e, which the plan marks as a transfer of the proof of Target T1 to the base `N₁`. It is a long reduction, so it is a named hypothesis. Its hypothesis HR4 is false, so it is true with no content.
* The henselian rationality of Target T4 is `Singularity.T4Assembly.HenselianRationalCompleteFirstLevel`. The file does not use it: `HenselianSkeleton` holds the part of it that T5-HR needs.

## What is not proved

* None of the named hypotheses is proved here. Target T5 is not proved here.
* `SecondLevelExchange` and `AlgebraicTypeTermination` are false at `τ = 1`: the field `F_ex` of the handbook, Theorem 9.71.8, is a counterexample. `HenselianSkeleton` is true with no content.
* The file does not prove that the pair `(t₂, η)` of `IsOneStepCase` is an exchange pair (Krasner's lemma, box G3 of the plan).
* The file does not state local uniformization (box A7). It follows from M by `Singularity.hasLocalUniformization_of_hasPropertyM` (Lemma 3.45.6).

## References

* The handbook, Volume 9, Section 3.45 (Lemma 3.45.6, Lemma 3.45.8, Proposition 3.45.10), Section 3.47 (Theorem 3.47.2), Section 3.57 (Lemma 3.57.1, Lemma 3.57.3), Section 3.58 (Definition 3.58.2, Lemma 3.58.4, Theorem 3.58.7), Section 3.59 (Definition 3.59.1, Corollary 3.59.11, Theorem 3.59.14, Question 3.59.15), Section 3.60 and Section 5.10 (Theorem 5.10.3).
* The handbook, Part 9, Proposition 9.2.1 (cell 1), Theorem 9.2.4 (the case `m = 1`) and Proposition 9.3.2 (the base field).
* The plan of Target T5 (issue #678): Theorem P, Corollaries P' and P'', the statement SLE, HR1 to HR5, and the boxes A1 to A7, B1 to B5, C1, D1 and G1 to G8.
-/

open IntermediateField

namespace Singularity

namespace T5Assembly

universe u

open T5Bridge

/-! ### The vocabulary -/

section Defs

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k Ω) in
/-- **The field `k(x, u)` in `Ω`.** The field `k(x, u)` of `F`, as an intermediate field of `Ω/k` by the embedding `F → Ω`. -/
noncomputable def baseIn {m : ℕ} (x : Fin m → F) (u : F) : IntermediateField k Ω :=
  (adjoin k (insert u (Set.range x))).map (IsScalarTower.toAlgHom k F Ω)

/-- **A finite distance from the algebraic closure** (the distance `Λ = dist(η, B^ac)` of Lemma P2 of the plan). There is `y ≠ 0` with `v y ≤ v(η - a)` for each `a` algebraic over `B`. -/
def HasFiniteAlgebraicDistance (W : ValuationSubring Ω) (B : IntermediateField k Ω) (η : Ω) :
    Prop :=
  ∃ y : Ω, y ≠ 0 ∧ ∀ a : Ω, IsAlgebraic B a → W.valuation y ≤ W.valuation (η - a)

/-- **A good element.** The element `η` is dense over `B` (its distance from `B` is infinite), or the approximation type of `η` over `B` is transcendental. These are the two cases where the exchange of Section 3.5 of the plan stops. -/
def IsGoodOver (W : ValuationSubring Ω) (B : IntermediateField k Ω) (η : Ω) : Prop :=
  ¬ HasFiniteDistance W B η ∨ HasTranscendentalApproximationType W B η

variable (k) in
/-- **An exchange pair** (the conclusion of the statement SLE of the plan, Section 3.5). The element `u` is in `F` and `v` is in the henselization `N₂` of `F`. The element `v` is transcendental over `k(x, u)`, and `F ⊆ k(x, u, v)^h`. The element `v` is good over `k(x, u)`, or `u - v` is good over `k(x, v)` (`IsGoodOver`). If `v ∉ F`, then the distance of `v` from `k(x, u)^ac` is finite. -/
def IsExchangePair (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (u : F) (v : Ω) : Prop :=
  v ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
    Transcendental (baseIn k Ω x u) v ∧
    (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (baseIn k Ω x u ⊔ adjoin k {v}) ∧
    (IsGoodOver W (baseIn k Ω x u) v ∨
      IsGoodOver W (adjoin k (insert v (Set.range (algebraMap F Ω ∘ x)))) (algebraMap F Ω u - v)) ∧
    (v ∉ (IsScalarTower.toAlgHom k F Ω).fieldRange →
      HasFiniteAlgebraicDistance W (baseIn k Ω x u) v)

variable (k) in
/-- **The first Krasner exchange stops** (Setting S of Volume 9, Definition 3.59.1, in the main case, with the cases (a) and (b) of Section 3.5 of the plan). The element `η` is a root of a separable polynomial `g` over `k(x, t₁)`, and `t₂` is nearer to `η` than each other root of `g` is (the condition (K)). The element `t₁` is in `k(x, η)` (the main case). The element `η` is transcendental over `k(x, t₂)`. The element `η` is good over `k(x, t₂)` (case (a)), or `t₂ - η` is good over `k(x, η)` (case (b)). If `η ∉ F`, then the distance of `η` from `k(x, t₂)^ac` is finite. -/
def IsOneStepCase (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) (η : Ω) : Prop :=
  (∃ g : Polynomial (baseIn k Ω x t₁), g.Separable ∧ Polynomial.aeval η g = 0 ∧
      ∀ η' : Ω, Polynomial.aeval η' g = 0 → η' ≠ η →
        W.valuation (algebraMap F Ω t₂ - η) < W.valuation (η' - η)) ∧
    algebraMap F Ω t₁ ∈ adjoin k (insert η (Set.range (algebraMap F Ω ∘ x))) ∧
    Transcendental (baseIn k Ω x t₂) η ∧
    (IsGoodOver W (baseIn k Ω x t₂) η ∨
      IsGoodOver W (adjoin k (insert η (Set.range (algebraMap F Ω ∘ x)))) (algebraMap F Ω t₂ - η)) ∧
    (η ∉ (IsScalarTower.toAlgHom k F Ω).fieldRange →
      HasFiniteAlgebraicDistance W (baseIn k Ω x t₂) η)

end Defs

/-! ### The statement T5-HR -/

section Statement

/-- **The statement T5-HR of Target T5 of the milestone HR3** (box A4 of the plan). Let `p` be prime, let `k` be an algebraically closed field with `CharP k p`, and let `(x, t₁, t₂)` be the data of Part T5-R for a valuation `V` of `F/k` of rank one. Let `Ω` be an algebraically closed field that is algebraic over `F`, with a valuation ring `W` over `V`, and let `N₂` be the henselization of `F` in `Ω`. Let `L` be an intermediate field of `Ω/k` with `N₂ ⊆ L`, `L/N₂` finite and `L/N₂` immediate. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')`.

This is a definition of a proposition, not an axiom. It is open. -/
def HenselianRationalSecondLevel (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

end Statement

/-! ### The named hypotheses -/

section Hypotheses

/-- **The exchange of the levels** (box C1 of the plan, Volume 9, Lemma 3.57.1 and Lemma 3.57.3 of the handbook). In the data of Part T5-R, if the distance `λ₁` of `t₁` from `K₀ = k(x)` is infinite, then `t₁` is in the closure of `K₀`, and the data of Target T4 hold for `(x, t₂)`: `k(x, t₂)` is immediate over `K₀` and dense in `F`. -/
def ExchangeOfLevels (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    (V : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁ → IsCompleteOverFirstLevel k V x t₂

/-- **The descent by perturbation** (Theorem P of the plan, box E7, with Volume 9, Lemma 3.45.8 of the handbook). Let `F` be a function field over `k` with a valuation `V` of rank one, and let `B` be a subfield of `F` that contains `k`. Let `η` be in the henselization of `F`, transcendental over `B`, with `F ⊆ B(η)^h`, and with a finite distance from the algebraic closure of `B`. If `B(η)` has the property M, then `F` has the property M.

The plan proves it with a perturbation `η'` of `η` in `F`: `B(η) → B(η')` is a valued isomorphism (box E4), `B(η')^h = B(η)^h` (box E5), M is invariant under a valued isomorphism (box E6), and Lemma 3.45.8 gives M(`F`). The file `Singularity/Valuation/T5Perturb.lean` proves a form of Theorem P (`Singularity.T5Perturb.descentByPerturbation_of_perturbationSeparable`) from the named statement `Singularity.T5Perturb.PerturbationSeparable`. This file does not use it. -/
def DescentByPerturbation (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      IsFunctionField k F → ∀ (B : IntermediateField k F) (η : Ω),
        η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange →
        Transcendental (B.map (IsScalarTower.toAlgHom k F Ω)) η →
        (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
          henselization W.valuation (B.map (IsScalarTower.toAlgHom k F Ω) ⊔ adjoin k {η}) →
        HasFiniteAlgebraicDistance W (B.map (IsScalarTower.toAlgHom k F Ω)) η →
        HasPropertyM k (W.comap
          (algebraMap ↥(B.map (IsScalarTower.toAlgHom k F Ω) ⊔ adjoin k {η}) Ω)) →
          HasPropertyM k V

/-- **The property M of an exchange pair** (Corollaries P' and P'' of the plan, with Volume 9, Theorem 3.47.2, Theorem 3.58.7 and Theorem 3.59.14 of the handbook). In the data of Part T5-R with `λ₁ < ∞`, let `(u, v)` be an exchange pair. Then `k(x, u, v)` has the property M as a subfield of `Ω`. If `v = ι v₀` with `v₀ ∈ F`, then `k(x, u, v₀)` has the property M as a subfield of `F`.

The plan proves M(`k(x, u, v)`) from Target T4 if the element is dense, and from Target T9 if it is of transcendental type. The second part is the first part after the valued isomorphism `ι` (box E6 of the plan). -/
def ExchangeBasePropertyM (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        ∀ (u : F) (v : Ω), IsExchangePair k W x u v →
          HasPropertyM k (W.comap (algebraMap ↥(baseIn k Ω x u ⊔ adjoin k {v}) Ω)) ∧
            ∀ v₀ : F, algebraMap F Ω v₀ = v →
              HasPropertyM k
                (V.comap (algebraMap ↥(adjoin k (insert v₀ (insert u (Set.range x)))) F))

/-- **The second level exchange** (the statement SLE of the plan, Section 3.5). In the data of Part T5-R with `λ₁ < ∞` and with `t₂` of algebraic type over `k(x, t₁)`, there is an exchange pair `(u, v)`.

The plan marked it as the hardest step, close to Problem 2.6.19 of Kuhlmann. It holds the termination of the alternating exchange, the gap case and the failure of (K) for an Artin-Schreier root of negative breadth (box G8 of the plan).

This statement is false. It fails at `τ = 1`: the field `F_ex` of the handbook, Theorem 9.71.8 (Section 9.79 of the handbook, in preparation), gives data of Part T5-R with `τ = 1` and no exchange pair. So each result that takes `SecondLevelExchange p` as a hypothesis is vacuous. The live forms are `Singularity.T5CellThree.WeakSecondLevelExchange` and the restriction to the class (O) of `Singularity.T5Exchange`. -/
def SecondLevelExchange (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ →
          ∃ (u : F) (v : Ω), IsExchangePair k W x u v

/-- **The second level exchange in one step** (the weak form of SLE, box G7 of the plan). In the data of Part T5-R with `λ₁ < ∞` and with `t₂` of algebraic type, if the first Krasner exchange stops at `η` (`IsOneStepCase`), then there is an exchange pair. The plan expects the pair `(t₂, η)`, by Krasner's lemma (Volume 9, Theorem 3.59.14, part 1). -/
def SecondLevelExchangeOneStep (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ →
        ∀ η : Ω, IsOneStepCase k W x t₁ t₂ η → ∃ (u : F) (v : Ω), IsExchangePair k W x u v

/-- **The approximate Frobenius grading** (HR3c of the plan, box H6). In the data of Part T5-R with `λ₁ < ∞`, let `N₁` be the henselization of `k(x, t₁)` in `Ω`. There is `y₀ ≠ 0` such that for each family `c_{a,j}` in `N₁`, indexed by `a ∈ {0, ..., p - 1} ^ m` and `0 ≤ j < p`, each component `c_{a,j}^p x^a t₁^j` of the sum `g = ∑ c_{a,j}^p x^a t₁^j` has `v(c_{a,j}^p x^a t₁^j) · v(y₀) ≤ v(g)`.

It is proved for each `p` in `Singularity.T5FrobeniusGrading.approximateFrobeniusGrading_holds`, with the witness `y₀ = (e / t₁)^(p - 1)`. -/
def ApproximateFrobeniusGrading (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
          ∃ y₀ : Ω, y₀ ≠ 0 ∧ ∀ c : (Fin m → Fin p) → Fin p → Ω,
            (∀ a j, c a j ∈ henselization W.valuation (baseIn k Ω x t₁)) → ∀ a j,
              W.valuation (c a j ^ p * (∏ i, algebraMap F Ω (x i) ^ (a i : ℕ)) *
                  algebraMap F Ω t₁ ^ (j : ℕ)) * W.valuation y₀ ≤
                W.valuation (∑ a', ∑ j', c a' j' ^ p *
                  (∏ i, algebraMap F Ω (x i) ^ (a' i : ℕ)) * algebraMap F Ω t₁ ^ (j' : ℕ))

/-- **The termination of the algebraic type** (HR4 of the plan, box H8). In the data of Part T5-R with `λ₁ < ∞`, let `t₂` be of algebraic type over the henselization `N₁` of `k(x, t₁)`. Then there are `t₁', t₂' ∈ N₂` such that `N₂` is the henselization of `k(x, t₁', t₂')` and `t₂'` is dense or of transcendental type over the henselization of `k(x, t₁')`.

The plan marked it hard. It is the termination part of SLE.

This statement is false. It fails at `τ = 1`: the field `F_ex` of the handbook, Theorem 9.71.8 (Section 9.79 of the handbook, in preparation), is a counterexample. So each result that takes `AlgebraicTypeTermination p` as a hypothesis is vacuous. The live forms are `Singularity.T5HenselDescent.AlgebraicTypeTerminationTauTwo` (the case `τ = 2`) and `Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne` (the fields of the class (O) with `τ = 1`). -/
def AlgebraicTypeTermination (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsAlgebraicApproximationType W (henselization W.valuation (baseIn k Ω x t₁))
          (algebraMap F Ω t₂) →
          ∃ t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
            ∃ t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
              IsHenselizationIn W.valuation
                (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
                (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
              IsGoodOver W
                (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
                t₂'

/-- **The purely inseparable step** (HR5 of the plan, box H8, Volume 9, Section 3.60 of the handbook). The statement T5-HR for the fields `L` that are purely inseparable over `N₂`.

The plan marks it hard. Question 3.60.42 of the handbook is open. -/
def PurelyInseparableSecondLevel (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsPurelyInseparable ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-- **The skeleton of T5-HR** (HR1, HR2, HR3a, HR3b, HR3d and HR3e of the plan, boxes H1 to H5 and H7, with Volume 9, Chapter 4 of the handbook at the second level). The approximate Frobenius grading, the termination of the algebraic type and the purely inseparable step give T5-HR.

The plan marks the steps of the skeleton as a transfer of the proof of Target T1 to the base `N₁`.

This statement is true with no content: its hypothesis `AlgebraicTypeTermination p` is false (handbook Theorem 9.71.8), so the implication holds vacuously and gives nothing toward T5-HR. The live form is `Singularity.T5HenselDescent.RestrictedHenselianSkeleton`, which is open. -/
def HenselianSkeleton (p : ℕ) : Prop :=
  ApproximateFrobeniusGrading.{u} p → AlgebraicTypeTermination.{u} p →
    PurelyInseparableSecondLevel.{u} p → HenselianRationalSecondLevel.{u} p

/-- **The hypotheses of the transcendental case.** Target T9 and Theorem 3.47.2. -/
structure T5TranscendentalHypotheses (p : ℕ) : Prop where
  /-- Target T9 (Volume 9, Theorem 3.58.7). -/
  pseudoLimit : PropertyMPseudoLimitStep.{u}
  /-- Volume 9, Theorem 3.47.2, part 3, a named statement of Target T4 (box D1). -/
  rational : T4Assembly.RationalFieldM.{u} p

/-- **The hypotheses of the descent.** The hypotheses of the transcendental case, the exchange of the levels, Proposition 3.45.10, Theorem P, and Corollaries P' and P''. -/
structure T5DescentHypotheses (p : ℕ) : Prop extends T5TranscendentalHypotheses.{u} p where
  /-- Lemma 3.57.3 for cell 1 (box C1). -/
  exchangeOfLevels : ExchangeOfLevels.{u} p
  /-- Volume 9, Proposition 3.45.10, a named statement of Target T4. -/
  transcendentalStep : T4Assembly.PurelyTranscendentalStep.{u} p
  /-- Theorem P. -/
  descent : DescentByPerturbation.{u} p
  /-- Corollaries P' and P''. -/
  exchangeBase : ExchangeBasePropertyM.{u} p

/-- **The hypotheses of Target T5 at this level.** The hypotheses of the descent, the approximate Frobenius grading (HR3c) and the purely inseparable step (HR5).

The structure had the fields `SecondLevelExchange p`, `AlgebraicTypeTermination p` and `HenselianSkeleton p`. The first two are false (handbook Theorem 9.71.8), and the third is true with no content, so the structure has them no more. Their live forms (`Singularity.T5CellThree.WeakSecondLevelExchange`, `Singularity.T5HenselDescent.AlgebraicTypeTerminationTauTwo`, `Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne` and `Singularity.T5HenselDescent.RestrictedHenselianSkeleton`) come later in the import order. The bundle with the live forms is `Singularity.T5FrobeniusGrading.T5OpenHypotheses`. -/
structure T5Hypotheses (p : ℕ) : Prop extends T5DescentHypotheses.{u} p where
  /-- HR3c. -/
  grading : ApproximateFrobeniusGrading.{u} p
  /-- HR5. -/
  inseparable : PurelyInseparableSecondLevel.{u} p

end Hypotheses

/-! ### The proved steps -/

section Steps

variable {p : ℕ}

/-- **The base field** (box D1, Volume 9, Theorem 3.47.2, part 3 of the handbook, Proposition 9.3.2 of Part 9). In the data of Part T5-R, the field `E₁ = k(x, t₁)` has the property M, for each `λ₁`. This is `Singularity.T4Assembly.RationalFieldM` with `z = t₁`. Box B3 gives `m > 0`. -/
theorem hasPropertyM_baseField (hrat : T4Assembly.RationalFieldM.{u} p) (hp : p.Prime)
    {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    {V : ValuationSubring F} (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    {m : ℕ} {x : Fin m → F} {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) :
    HasPropertyM k (V.comap (algebraMap (adjoin k (insert t₁ (Set.range x))) F)) :=
  hrat hp k F V hk hV m x t₁ (pos_of_isRationalSecondLevel hk hV hd) hd.1 hd.2.2.1 hd.2.1

/-- **The case `λ₁ = ∞` with no Target T4** (cell 1 of the plan, Proposition 9.2.1 of Part 9 of the handbook). If the distance of `t₁` from `k(x)` is infinite, then `k(x, t₂)` is immediate over `k(x)` and dense in `F` (`ExchangeOfLevels`), Theorem 3.47.2, part 3, gives M(`k(x, t₂)`), and `t₁` is transcendental over `k(x, t₂)` with `F = k(x, t₂)(t₁)` (box B1). Proposition 3.45.10 and the transfer of Theorem 5.10.3 (`Singularity.T4Assembly.completionPrinciple_of_purelyTranscendentalStep`) give M(`F`). The residue field of `V` is `k` by `Singularity.T4PBasis.algebraMap_residueField_surjective`. -/
theorem hasPropertyM_of_not_hasFiniteDistance (hR1 : ExchangeOfLevels.{u} p)
    (hrat : T4Assembly.RationalFieldM.{u} p) (hstep : T4Assembly.PurelyTranscendentalStep.{u} p)
    (hp : p.Prime) {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    {V : ValuationSubring F} (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    {m : ℕ} {x : Fin m → F} {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁) : HasPropertyM k V := by
  have hT := hR1 hp k F V hk hV m x t₁ t₂ hd hlam
  let _ : Algebra k V := ((algebraMap k F).codRestrict V.toSubring hk).toAlgebra
  have _ : IsScalarTower k V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htop : adjoin k ((adjoin k (insert t₂ (Set.range x)) : Set F) ∪ {t₁}) = ⊤ := by
    rw [eq_top_iff, ← hd.2.2.2.2.2.2, adjoin_le_iff]
    rintro z (rfl | rfl | ⟨i, rfl⟩)
    · exact subset_adjoin k _ (Or.inl (subset_adjoin k _ (Set.mem_insert _ _)))
    · exact subset_adjoin k _ (Or.inr (Set.mem_singleton _))
    · exact subset_adjoin k _
        (Or.inl (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))))
  have hfin : FiniteDimensional
      (adjoin k ((adjoin k (insert t₂ (Set.range x)) : Set F) ∪ {t₁})) F := by
    rw [htop]
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; exact one_pos)
  have hsep : Algebra.IsSeparable
      (adjoin k ((adjoin k (insert t₂ (Set.range x)) : Set F) ∪ {t₁})) F := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ adjoin k ((adjoin k (insert t₂ (Set.range x)) : Set F) ∪ {t₁}) := by
      rw [htop]
      exact IntermediateField.mem_top
    exact isSeparable_algebraMap
      (⟨z, hz⟩ : adjoin k ((adjoin k (insert t₂ (Set.range x)) : Set F) ∪ {t₁}))
  have hY : AlgebraicIndependent (adjoin k (insert t₂ (Set.range x)))
      ((↑) : ({t₁} : Set F) → F) :=
    (algebraicIndependent_singleton_iff (⟨t₁, Set.mem_singleton _⟩ : ({t₁} : Set F))).2
      (transcendental_swap hk hd)
  have hM : HasPropertyM k (V.comap (algebraMap (adjoin k (insert t₂ (Set.range x))) F)) :=
    hrat hp k F V hk hV m x t₂ (pos_of_isRationalSecondLevel hk hV hd) hd.1
      (transcendental_adjoin_range hk hd) hT.2.1
  exact T4Assembly.completionPrinciple_of_purelyTranscendentalStep hstep k F V
    (isFunctionField hd) hV (T4PBasis.algebraMap_residueField_surjective hT) _ {t₁} hT.2.2 hY
    hfin hsep hM

/-- **The case `λ₁ = ∞` from Target T4** (cell 1 of the plan, the second proof). If the distance of `t₁` from `k(x)` is infinite, then `ExchangeOfLevels` and Target T4 with `s = 2` give M(`F`). Boxes B1 and B3 give the other hypotheses of Target T4. The main theorems use `hasPropertyM_of_not_hasFiniteDistance`, which needs no Target T4. -/
theorem hasPropertyM_of_not_hasFiniteDistance_of_completeFirstLevel
    (hT4 : PropertyMCompleteFirstLevel.{u} p) (hR1 : ExchangeOfLevels.{u} p) (hp : p.Prime)
    {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    {V : ValuationSubring F} (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    {m : ℕ} {x : Fin m → F} {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁) : HasPropertyM k V :=
  hT4 hp k F (isFunctionField hd) V hk hV m 2 x t₂ (pos_of_isRationalSecondLevel hk hV hd)
    (by norm_num) (trdeg_eq hk hd) (hR1 hp k F V hk hV m x t₁ t₂ hd hlam)

/-- **The case of transcendental type** (cells 1 and 2 of the plan, Volume 9, Corollary 3.59.11 of the handbook). Theorem 3.47.2, part 3, gives M(`k(x, t₁)`) for each `λ₁` (`hasPropertyM_baseField`). Box B2 gives a pseudo Cauchy sequence of transcendental type with the limit `t₂`, and Target T9 gives M(`F`). -/
theorem hasPropertyM_of_not_isAlgebraicApproximationType (hT9 : PropertyMPseudoLimitStep.{u})
    (hrat : T4Assembly.RationalFieldM.{u} p) (hp : p.Prime) {k F : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] {V : ValuationSubring F}
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) :
    HasPropertyM k V := by
  obtain ⟨c, h1, h2, h3⟩ := exists_isTranscendentalType_secondLevel hV hd hnot
  exact hT9 k (adjoin k (insert t₁ (Set.range x))) F (isFunctionField hd) V hk hV t₂ c
    (adjoin_eq_top hd) h1 h2 h3 (hasPropertyM_baseField hrat hp hk hV hd)

/-- The field `k(x, u)(v)` for `v = ι v₀` is the image of `k(x, u, v₀)`. -/
theorem baseIn_sup_eq_map {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω]
    [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] {m : ℕ} (x : Fin m → F) (u v₀ : F) :
    baseIn k Ω x u ⊔ adjoin k {IsScalarTower.toAlgHom k F Ω v₀} =
      (adjoin k (insert v₀ (insert u (Set.range x)))).map (IsScalarTower.toAlgHom k F Ω) := by
  rw [baseIn, IntermediateField.adjoin_map, IntermediateField.adjoin_map]
  apply le_antisymm
  · refine sup_le (IntermediateField.adjoin.mono k _ _ (Set.image_mono (Set.subset_insert _ _)))
      ?_
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin k _ ⟨v₀, Set.mem_insert _ _, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    rcases ha with rfl | ha
    · exact le_sup_right (α := IntermediateField k Ω)
        (IntermediateField.mem_adjoin_simple_self k _)
    · exact le_sup_left (α := IntermediateField k Ω)
        (IntermediateField.subset_adjoin k _ ⟨a, ha, rfl⟩)

/-- **An exchange pair gives the property M** (the end of Section 3.5 of the plan). In the data of Part T5-R with `λ₁ < ∞`, let `(u, v)` be an exchange pair. Corollaries P' and P'' give M(`k(x, u, v)`). If `v ∉ F`, Theorem P gives M(`F`). If `v ∈ F`, then `F ⊆ k(x, u, v)^h`, so `F/k(x, u, v)` is finite and separable and `k(x, u, v)` is dense in `F` (`Singularity.T2Assembly.finite_separable_dense_of_le_henselization`), and Lemma 3.45.8 (`Singularity.T2Transfer.hasPropertyM_of_denseSubfield`) gives M(`F`). -/
theorem hasPropertyM_of_isExchangePair (h : T5DescentHypotheses.{u} p) (hp : p.Prime)
    {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    {V : ValuationSubring F} {W : ValuationSubring Ω} (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) {u : F} {v : Ω}
    (hpair : IsExchangePair k W x u v) : HasPropertyM k V := by
  obtain ⟨hMΩ, hMF⟩ := h.exchangeBase hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam u v hpair
  obtain ⟨hvN, htr, hle, -, hdist⟩ := hpair
  by_cases hvF : v ∈ (IsScalarTower.toAlgHom k F Ω).fieldRange
  · obtain ⟨v₀, rfl⟩ := AlgHom.mem_fieldRange.1 hvF
    rw [baseIn_sup_eq_map] at hle
    obtain ⟨hfd, hsep, hden⟩ := T2Assembly.finite_separable_dense_of_le_henselization hW
      (isFunctionField hd) hle (fun _ _ hz hy => exists_valuation_sub_lt_of_mem_henselization W
        (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy) _ hz hy)
    have := hfd
    have := hsep
    exact T2Transfer.hasPropertyM_of_denseSubfield hden (hMF v₀ rfl)
  · exact h.descent hp k F Ω V W hW hk hV (isFunctionField hd) (adjoin k (insert u (Set.range x)))
      v hvN htr hle (hdist hvF) hMΩ

end Steps

/-! ### The main theorems -/

section Main

variable {p : ℕ}

/-- **The case of transcendental type** (box A2 of the plan in a conditional form, Volume 9, Corollary 3.59.11). The hypotheses `T5TranscendentalHypotheses p` (Target T9 and Theorem 3.47.2) give `Singularity.PropertyMSecondLevelTranscendental p`. The proof does not split on `λ₁`. This is not a proof of the case of transcendental type: the hypotheses are not proved. -/
theorem propertyMSecondLevelTranscendental_of_hypotheses (h : T5TranscendentalHypotheses.{u} p) :
    PropertyMSecondLevelTranscendental.{u} p := by
  intro hp k F _ _ _ _ _ V hk hV m x t₁ t₂ hd hnot
  exact hasPropertyM_of_not_isAlgebraicApproximationType h.pseudoLimit h.rational hp hk hV hd hnot

/-- **The case `m = 1`** (box A5 of the plan, Theorem 9.2.4 of Part 9 of the handbook). If `m = 1`, the data of Part T5-R do not hold (box B4): both distances are infinite. So M(`F`) holds with no hypothesis, and Part T5-R has no case to prove in dimension 3. -/
theorem hasPropertyM_of_eq_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    {V : ValuationSubring F} (hk : ∀ a : k, algebraMap k F a ∈ V) {x : Fin 1 → F} {t₁ t₂ : F}
    (hd : IsRationalSecondLevel k V x t₁ t₂) : HasPropertyM k V :=
  (not_isRationalSecondLevel_one hk x hd).elim

/-- **The case of algebraic type** (box A3 of the plan in a conditional form). The hypotheses `T5DescentHypotheses p` and the second level exchange give `Singularity.PropertyMSecondLevelAlgebraic p`. If `λ₁ = ∞`, the proof is the proof of cell 1, with no Target T4. If `λ₁ < ∞`, it takes `Ω = AlgebraicClosure F`, a valuation ring `W` of `Ω` over `V`, and an exchange pair. This is not a proof of the case of algebraic type: the hypotheses are not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `SecondLevelExchange p` fails at `τ = 1`. The live form is `Singularity.T5CellThree.propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange`. -/
theorem propertyMSecondLevelAlgebraic_of_hypotheses (h : T5DescentHypotheses.{u} p)
    (hE : SecondLevelExchange.{u} p) : PropertyMSecondLevelAlgebraic.{u} p := by
  intro hp k F _ _ _ _ _ V hk hV m x t₁ t₂ hd ha
  by_cases hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁
  · obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure F) V
    obtain ⟨u, v, hpair⟩ := hE hp k F (AlgebraicClosure F) V W hW hk hV m x t₁ t₂ hd hlam ha
    exact hasPropertyM_of_isExchangePair h hp hW hk hV hd hlam hpair
  · exact hasPropertyM_of_not_hasFiniteDistance h.exchangeOfLevels h.rational h.transcendentalStep
      hp hk hV hd hlam

/-- **The statement of Part T5-R from the hypotheses** (box A1 of the plan). The hypotheses `T5Hypotheses p` and the second level exchange give `Singularity.PropertyMSecondLevel p`. This is not a proof of Part T5-R: the hypotheses are not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `SecondLevelExchange p` fails at `τ = 1`. The live form is `Singularity.T5FrobeniusGrading.propertyMSecondLevel_of_hypotheses`. -/
theorem propertyMSecondLevel_of_hypotheses (h : T5Hypotheses.{u} p)
    (hE : SecondLevelExchange.{u} p) : PropertyMSecondLevel.{u} p :=
  propertyMSecondLevel_of_cases
    (propertyMSecondLevelAlgebraic_of_hypotheses h.toT5DescentHypotheses hE)
    (propertyMSecondLevelTranscendental_of_hypotheses
      h.toT5DescentHypotheses.toT5TranscendentalHypotheses)

/-- **The statement of Part T5-R in the transcendental case from all the hypotheses.** The same as `propertyMSecondLevelTranscendental_of_hypotheses`, from `T5Hypotheses p`. -/
theorem propertyMSecondLevelTranscendental_of_t5Hypotheses (h : T5Hypotheses.{u} p) :
    PropertyMSecondLevelTranscendental.{u} p :=
  propertyMSecondLevelTranscendental_of_hypotheses
    h.toT5DescentHypotheses.toT5TranscendentalHypotheses

/-- **The second level exchange gives its weak form.** The weak form has more hypotheses and the same conclusion.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). -/
theorem secondLevelExchangeOneStep_of_secondLevelExchange (hE : SecondLevelExchange.{u} p) :
    SecondLevelExchangeOneStep.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hlam ha _ _ =>
    hE hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam ha

/-- **The class where the first exchange stops** (box G7 of the plan in a conditional form). In the data of Part T5-R with `t₂` of algebraic type, if the first Krasner exchange stops at some `η` (`IsOneStepCase`), then the hypotheses `T5DescentHypotheses p` and the weak form of the exchange give M(`F`). This is not a proof of box G7: the hypotheses are not proved. -/
theorem hasPropertyM_of_oneStepCase (h : T5DescentHypotheses.{u} p)
    (hO : SecondLevelExchangeOneStep.{u} p) (hp : p.Prime) {k F Ω : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
    {W : ValuationSubring Ω} (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) {η : Ω}
    (hη : IsOneStepCase k W x t₁ t₂ η) : HasPropertyM k V := by
  by_cases hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁
  · obtain ⟨u, v, hpair⟩ := hO hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam ha η hη
    exact hasPropertyM_of_isExchangePair h hp hW hk hV hd hlam hpair
  · exact hasPropertyM_of_not_hasFiniteDistance h.exchangeOfLevels h.rational h.transcendentalStep
      hp hk hV hd hlam

/-- **The statement T5-HR from the hypotheses** (box A4 of the plan). The hypotheses `T5Hypotheses p`, the termination of the algebraic type and the skeleton give `HenselianRationalSecondLevel p`: the skeleton applies to the approximate Frobenius grading, the termination of the algebraic type and the purely inseparable step. This is not a proof of T5-HR: the hypotheses are not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `AlgebraicTypeTermination p` fails at `τ = 1`. The live form is `Singularity.T5FrobeniusGrading.henselianRationalSecondLevel_of_hypotheses`. -/
theorem henselianRationalSecondLevel_of_hypotheses (h : T5Hypotheses.{u} p)
    (hT : AlgebraicTypeTermination.{u} p) (hS : HenselianSkeleton.{u} p) :
    HenselianRationalSecondLevel.{u} p :=
  hS h.grading hT h.inseparable

end Main

end T5Assembly

end Singularity
