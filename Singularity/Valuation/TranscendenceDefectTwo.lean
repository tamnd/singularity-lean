/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.PropertyM
import Singularity.Valuation.DenseSubfield
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Defs

/-!
# The statements of Target T4 and Target T5 of the milestone HR3

This file states Target T4 and Part T5-R of Target T5 of the milestone HR3 as definitions of type `Prop`. The milestone HR3 is the property M for the transcendence defect 2. The property M is `Singularity.HasPropertyM` of `Singularity/Valuation/PropertyM.lean` (Volume 9, Definition 3.45.3 of the handbook).

Let `k` be an algebraically closed field of characteristic `p > 0`, let `F` be a function field over `k`, and let `V` be a valuation of `F/k` of rank one. Let `x₁, ..., xₘ ∈ F` have values that are linearly independent over `ℚ`, and let `K₀ = k(x)`. Let `t₁ ∈ F` be immediate over `K₀`, that is, the extension `k(x, t₁)/K₀` keeps the value group and the residue field.

Target T4 (the complete case over the first level, Volume 9, Theorem 3.57.5 and Corollary 3.57.6 of the handbook): if `k(x, t₁)` is dense in `F` and `trdeg_k F = m + s` with `s ≥ 1`, then `F` has the property M, and `V` has local uniformization. A proof is in the handbook, with a line by line check inside the project and no outside reading. `Singularity/Valuation/T4Final.lean` proves it in Lean, in the form with `t₁ ∈ F`.

Part T5-R of Target T5 (the closure of the second level): let `F = k(x, t₁, t₂)` be a rational function field, let `t₂` be immediate over `k(x, t₁)`, and let the distance of `t₂` from `k(x, t₁)` be finite. Then `F` has the property M. This statement is open. The file also states the two cases of Part T5-R: the approximation type of `t₂` over `k(x, t₁)` is algebraic, or it is not. Target T9 (`Singularity.PropertyMPseudoLimitStep`) is the step of transcendental type.

The statements are definitions of type `Prop`. They are not axioms, and no theorem of the library assumes them. The file proves only the relations between Part T5-R and its two cases. Nothing in this file proves the property M or local uniformization.

## Main definitions

* `Singularity.IsValueIndependent`: the values of the elements `x i` are linearly independent over `ℚ`.
* `Singularity.IsImmediateOver`: the extension `L/K` of intermediate fields keeps the value group and the residue field.
* `Singularity.HasFiniteDistance`: the distance of `t` from the field `E` is finite.
* `Singularity.IsAlgebraicApproximationType`: the approximation type of `t` over `E` is algebraic (Volume 9, Definition 3.58.2 of the handbook).
* `Singularity.IsCompleteOverFirstLevel`: the data `(x, t₁)` of Target T4.
* `Singularity.IsRationalSecondLevel`: the data `(x, t₁, t₂)` of Part T5-R.
* `Singularity.PropertyMCompleteFirstLevel`: the statement of Target T4 with the conclusion M.
* `Singularity.LocalUniformizationCompleteFirstLevel`: the statement of Target T4 with the conclusion local uniformization.
* `Singularity.PropertyMSecondLevel`: the statement of Part T5-R of Target T5.
* `Singularity.PropertyMSecondLevelAlgebraic`: Part T5-R when the approximation type of `t₂` is algebraic.
* `Singularity.PropertyMSecondLevelTranscendental`: Part T5-R when the approximation type of `t₂` is not algebraic.

## Main results

* `Singularity.propertyMSecondLevel_of_cases`: the two case statements give Part T5-R.
* `Singularity.propertyMSecondLevelAlgebraic_of_secondLevel` and `Singularity.propertyMSecondLevelTranscendental_of_secondLevel`: Part T5-R gives each case statement.
* `Singularity.propertyMSecondLevel_iff_cases`: Part T5-R is equivalent to the two case statements together.

## The proof

Each case statement is Part T5-R with one more hypothesis, so Part T5-R gives it. Conversely, the approximation type of `t₂` is algebraic or it is not, and in each case one of the case statements applies. This is the form of the proofs of `Singularity.localUniformizationPthRootStep_iff_cases`.

## The choices

The field `k` is algebraically closed (`IsAlgClosed k`) and has characteristic `p` (`CharP k p`), and each statement asks that `p` is prime, as in Volume 9, Sections 3.46 and 3.57 of the handbook. A valuation is a valuation subring `V` of `F` that contains the image of `k`, and rank one is `ringKrullDim V = 1`, as in `Singularity.PropertyMPseudoLimitStep`. The valuations are multiplicative. A larger additive value is a smaller multiplicative value.

The values of `x₁, ..., xₘ` are linearly independent over `ℚ` if each `xᵢ` is not zero and `v(∏ xᵢ ^ nᵢ) = 1` with `n ∈ ℤ ^ m` gives `n = 0`. This is independence over `ℤ`. The value group has no torsion, because it is totally ordered, so independence over `ℤ` is the same as independence over `ℚ`. The fields `K₀ = k(x)`, `k(x, t₁)` and `k(x, t₁, t₂)` are `IntermediateField.adjoin k` of the sets `Set.range x`, `insert t₁ (Set.range x)` and `insert t₂ (insert t₁ (Set.range x))`.

An extension `L/K` is immediate if it keeps the value group and the residue field. `Singularity.IsImmediateOver V K L` asks that each element of `L` has the value of an element of `K`, and that each element `z` of `L` with `v z = 1` has an element `c` of `K` with `v(z - c) < 1`, that is, with the same residue. The definition does not ask `K ≤ L`. In the statements `K ≤ L` holds. The distance of `t` from `E` is the supremum of the additive values `ν(t - c)` for `c ∈ E`. It is finite if there is `y ≠ 0` with `v y ≤ v(t - c)` for each `c ∈ E`. For a valuation of rank one the value group is not bounded, so this is the same as a real bound.

Target T4 in the handbook takes `t₁` in the completion of `F`, and it asks that `F` lies in the closure of `k(x, t₁)`. The library has no completion of a valued field, so the Lean statement takes `t₁ ∈ F`. Then `F` lies in the closure of `k(x, t₁)` if and only if `k(x, t₁)` is dense in `F`, and this is `Singularity.DenseSubfield` of `Singularity/Valuation/DenseSubfield.lean` (Volume 9, Definition 3.45.4 of the handbook). So the Lean statement is the case `t₁ ∈ F` of the handbook statement, and the handbook statement implies it. The condition `trdeg_k F = m + s` with `s ≥ 1` has the form of `Singularity.LocalUniformizationCell`, and `m ≥ 1` is part of the setting of Section 3.57 of the handbook. The file states Target T4 two times: with the conclusion `Singularity.HasPropertyM k V` and with the conclusion `Singularity.HasLocalUniformization k V`. The property M gives local uniformization (Volume 9, Lemma 3.45.6 of the handbook). This is `Singularity.hasLocalUniformization_of_hasPropertyM` of `Singularity/Valuation/PropertyMLocalUniformization.lean`, so the first statement gives the second.

Part T5-R asks the property M for the rational field `k(x, t₁, t₂)`. The Lean statement asks that `t₁` is transcendental over `K₀`, that `t₂` is transcendental over `k(x, t₁)` and that `F = k(x, t₁, t₂)`. The values of `x` are independent, so `x` is algebraically independent over `k`, and `F` is a rational function field in `m + 2` variables. The plan of the milestone asks a valuation of rank one with residue field `k` and value group `ℤ ^ m`. The Lean statement does not ask these two conditions on `F`, because they follow from the other hypotheses: the field `K₀` with the restriction of `V` has the residue field `k` and the value group generated by the values of `x`, and `F/K₀` is immediate. The file does not prove these facts.

The case split of Part T5-R uses the approximation type of Volume 9, Definition 3.58.2 of the handbook, and not the predicate `Singularity.IsTranscendentalType` of a pseudo Cauchy sequence. The approximation type of `t` over `E` does not fix the value of `f ∈ E[X]` if for each `c₀ ∈ E` the ball `{c ∈ E : v(t - c) ≤ v(t - c₀)}` has two elements `c` and `c'` with `v(f(c)) ≠ v(f(c'))`. It is algebraic if the set of the values `v(t - c)` has no smallest element in multiplicative notation and the approximation type does not fix the value of some `f`. A pseudo Cauchy sequence with the limit `t` whose distances are not cofinal can be of algebraic type when the approximation type of `t` is transcendental. An example is a sequence that has a second limit `b ∈ E`, because then `v(c n - b)` is not constant. So the negation of `Singularity.IsTranscendentalType` for one sequence is not the case of algebraic type. In the setting of Part T5-R the set of the values `v(t₂ - c)` has no smallest element, because `F/k(x, t₁)` is immediate and `t₂ ∉ k(x, t₁)`. So the negation of `Singularity.IsAlgebraicApproximationType` is the case of transcendental type. The file does not prove this.

In rank one, an approximation type is transcendental over `E` if and only if it is transcendental over the henselization `E^h` (Volume 9, Lemma 3.58.5 of the handbook). So the case of transcendental type is the case of Target T9. The handbook treats this case with Theorem 3.58.7 (Target T9), Lemma 3.58.4 (a pseudo Cauchy sequence of transcendental type with the limit `t₂`) and Theorem 3.47.2 (the property M for the base `k(x, t₁)`). The file does not prove this reduction, and it does not prove that `Singularity.PropertyMPseudoLimitStep` gives `Singularity.PropertyMSecondLevelTranscendental`. The case of algebraic type is open.

## What is not proved

* This file does not prove Target T4 (`Singularity.PropertyMCompleteFirstLevel` and `Singularity.LocalUniformizationCompleteFirstLevel`). A proof is in the handbook (Volume 9, Theorem 3.57.5 and Corollary 3.57.6), with a line by line check inside the project and no outside reading. `Singularity/Valuation/T4Assembly.lean` proves Target T4 from three named statements, and other modules prove these statements. `Singularity.T4Final.propertyMCompleteFirstLevel_holds` and `Singularity.T4Final.localUniformizationCompleteFirstLevel_holds` prove Target T4 with no hypothesis.
* The first part of Target T4, henselian rationality of `F`, is not stated in this file. It is the statement `Singularity.T4Assembly.HenselianRationalCompleteFirstLevel` of `Singularity/Valuation/T4Assembly.lean`, and `Singularity.T4Final.henselianRationalCompleteFirstLevel_holds` proves it. Part T5-HR of Target T5 (each finite immediate extension of `k(x, t₁, t₂)^h` is of the form `k(x, t₁', t₂')^h`) is not stated.
* The wider form of Target T4, where only `t₂` lies in the completion of `k(x, t₁)` (Volume 9, Theorem 3.57.8 of the handbook), is not stated. The file does not state Target T4 with `t₁` in the completion of `F`.
* Part T5-R (`Singularity.PropertyMSecondLevel`) is open, and its case of algebraic type (`Singularity.PropertyMSecondLevelAlgebraic`) is open. The file does not prove them.
* The file does not prove that the case of transcendental type follows from Target T9 and Theorem 3.47.2 of the handbook.
* The form of Krasner's lemma that Target T4 uses is not in this file.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. Resolution of singularities in characteristic `p` in dimension 4 or more is open. This file does not prove them.

## References

* Volume 9, Sections 3.45, 3.46 and 3.47 of the handbook (the property M, dense subfields, the completion principle and the rational function field over a monomial base).
* Volume 9, Section 3.57 of the handbook (the complete case over the first level).
* Volume 9, Section 3.58 of the handbook (approximation types and the step of transcendental type).
* [Kap42] I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. 9 (1942).
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009).
-/

universe u

namespace Singularity

section Vocabulary

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Values that are linearly independent over `ℚ`.** Each `x i` is not zero, and for `n ∈ ℤ ^ m` the value `v(∏ x i ^ n i)` is 1 only for `n = 0`. The value group has no torsion, so independence over `ℤ` is the same as independence over `ℚ`. -/
def IsValueIndependent (V : ValuationSubring F) {m : ℕ} (x : Fin m → F) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ n : Fin m → ℤ, V.valuation (∏ i, x i ^ n i) = 1 → n = 0

/-- **An immediate extension.** The extension `L/K` keeps the value group and the residue field: each element of `L` has the value of an element of `K`, and each element `z` of `L` with `v z = 1` has an element `c` of `K` with `v(z - c) < 1`, so `z` and `c` have the same residue. The statements of this file use it for `K ≤ L`. -/
def IsImmediateOver (V : ValuationSubring F) (K L : IntermediateField k F) : Prop :=
  (∀ z ∈ L, ∃ c ∈ K, V.valuation z = V.valuation c) ∧
    ∀ z ∈ L, V.valuation z = 1 → ∃ c ∈ K, V.valuation (z - c) < 1

/-- **A finite distance.** The distance of `t` from `E`, the supremum of the additive values `ν(t - c)` for `c ∈ E`, is finite: there is `y ≠ 0` with `v y ≤ v(t - c)` for each `c ∈ E`. -/
def HasFiniteDistance (V : ValuationSubring F) (E : IntermediateField k F) (t : F) : Prop :=
  ∃ y : F, y ≠ 0 ∧ ∀ c ∈ E, V.valuation y ≤ V.valuation (t - c)

/-- **An approximation type of algebraic type** (Volume 9, Definition 3.58.2 of the handbook). The set of the values `v(t - c)` for `c ∈ E` has no smallest element in multiplicative notation, and there is a polynomial `f` over `E` such that for each `c₀ ∈ E` the ball `{c ∈ E : v(t - c) ≤ v(t - c₀)}` has two elements `c` and `c'` with `v(f(c)) ≠ v(f(c'))`. -/
def IsAlgebraicApproximationType (V : ValuationSubring F) (E : IntermediateField k F) (t : F) :
    Prop :=
  (∀ c₀ : E, ∃ c : E, V.valuation (t - (c : F)) < V.valuation (t - (c₀ : F))) ∧
    ∃ f : Polynomial E, ∀ c₀ : E, ∃ c c' : E,
      V.valuation (t - (c : F)) ≤ V.valuation (t - (c₀ : F)) ∧
        V.valuation (t - (c' : F)) ≤ V.valuation (t - (c₀ : F)) ∧
          V.valuation ((f.eval c : E) : F) ≠ V.valuation ((f.eval c' : E) : F)

variable (k) in
/-- **The data of Target T4.** The values of `x` are linearly independent over `ℚ`, the field `k(x, t₁)` is immediate over `K₀ = k(x)`, and `k(x, t₁)` is dense in `F`. -/
def IsCompleteOverFirstLevel (V : ValuationSubring F) {m : ℕ} (x : Fin m → F) (t₁ : F) : Prop :=
  IsValueIndependent V x ∧
    IsImmediateOver V (IntermediateField.adjoin k (Set.range x))
      (IntermediateField.adjoin k (insert t₁ (Set.range x))) ∧
    DenseSubfield V.valuation (IntermediateField.adjoin k (insert t₁ (Set.range x))).toSubfield

variable (k) in
/-- **The data of Part T5-R.** The values of `x` are linearly independent over `ℚ`. The element `t₁` is transcendental over `K₀ = k(x)`, and `k(x, t₁)` is immediate over `K₀`. The element `t₂` is transcendental over `k(x, t₁)`, the field `F` is immediate over `k(x, t₁)`, and the distance of `t₂` from `k(x, t₁)` is finite. The field `F` is `k(x, t₁, t₂)`. -/
def IsRationalSecondLevel (V : ValuationSubring F) {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) :
    Prop :=
  IsValueIndependent V x ∧
    IsImmediateOver V (IntermediateField.adjoin k (Set.range x))
      (IntermediateField.adjoin k (insert t₁ (Set.range x))) ∧
    Transcendental (IntermediateField.adjoin k (Set.range x)) t₁ ∧
    IsImmediateOver V (IntermediateField.adjoin k (insert t₁ (Set.range x))) ⊤ ∧
    Transcendental (IntermediateField.adjoin k (insert t₁ (Set.range x))) t₂ ∧
    HasFiniteDistance V (IntermediateField.adjoin k (insert t₁ (Set.range x))) t₂ ∧
    IntermediateField.adjoin k (insert t₂ (insert t₁ (Set.range x))) = ⊤

end Vocabulary

section Statements

/-- **The statement of Target T4 of the milestone HR3, the property M** (Volume 9, Theorem 3.57.5 and Corollary 3.57.6 of the handbook). Let `p` be prime, let `k` be an algebraically closed field with `CharP k p`, let `F` be a function field over `k`, and let `V` be a valuation of `F/k` of rank one. Let `m ≥ 1`, `s ≥ 1` and `trdeg_k F = m + s`. Let `x ∈ F ^ m` have values that are linearly independent over `ℚ`, and let `t₁ ∈ F` be immediate over `k(x)` with `k(x, t₁)` dense in `F`. Then `F` has the property M.

This is a definition of a proposition, not an axiom. A proof is in the handbook, with a line by line check inside the project and no outside reading. `Singularity.T4Final.propertyMCompleteFirstLevel_holds` proves it in Lean. The handbook takes `t₁` in the completion of `F`, and this statement is the case `t₁ ∈ F`. -/
def PropertyMCompleteFirstLevel (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F],
    IsFunctionField k F → ∀ V : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ V) →
      ringKrullDim V = 1 → ∀ (m s : ℕ) (x : Fin m → F) (t₁ : F), 0 < m → 1 ≤ s →
        Algebra.trdeg k F = (m + s : ℕ) → IsCompleteOverFirstLevel k V x t₁ →
          HasPropertyM k V

/-- **The statement of Target T4 of the milestone HR3, local uniformization** (Volume 9, Corollary 3.57.6 of the handbook). The hypotheses are those of `Singularity.PropertyMCompleteFirstLevel`. The conclusion is that `V` has local uniformization.

This is a definition of a proposition, not an axiom. A proof is in the handbook, with a line by line check inside the project and no outside reading. `Singularity.T4Final.localUniformizationCompleteFirstLevel_holds` proves it in Lean. The property M gives local uniformization (Lemma 3.45.6, `Singularity.hasLocalUniformization_of_hasPropertyM`), so `Singularity.PropertyMCompleteFirstLevel` gives this statement. -/
def LocalUniformizationCompleteFirstLevel (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F],
    IsFunctionField k F → ∀ V : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ V) →
      ringKrullDim V = 1 → ∀ (m s : ℕ) (x : Fin m → F) (t₁ : F), 0 < m → 1 ≤ s →
        Algebra.trdeg k F = (m + s : ℕ) → IsCompleteOverFirstLevel k V x t₁ →
          HasLocalUniformization k V

/-- **The statement of Part T5-R of Target T5 of the milestone HR3.** Let `p` be prime, let `k` be an algebraically closed field with `CharP k p`, and let `V` be a valuation of `F/k` of rank one. Let `x ∈ F ^ m` have values that are linearly independent over `ℚ`, let `t₁` be transcendental and immediate over `k(x)`, let `t₂` be transcendental and immediate over `k(x, t₁)` with a finite distance from `k(x, t₁)`, and let `F = k(x, t₁, t₂)`. Then `F` has the property M.

This is a definition of a proposition, not an axiom. It is open. The two case statements together are equivalent to it (`Singularity.propertyMSecondLevel_iff_cases`). -/
def PropertyMSecondLevel (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    (V : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasPropertyM k V

/-- **Part T5-R in the case of algebraic type.** The statement `Singularity.PropertyMSecondLevel` for the elements `t₂` whose approximation type over `k(x, t₁)` is algebraic (`Singularity.IsAlgebraicApproximationType`). This is a definition of a proposition, not an axiom. It is open. -/
def PropertyMSecondLevelAlgebraic (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    (V : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        IsAlgebraicApproximationType V (IntermediateField.adjoin k (insert t₁ (Set.range x))) t₂ →
          HasPropertyM k V

/-- **Part T5-R in the case of transcendental type.** The statement `Singularity.PropertyMSecondLevel` for the elements `t₂` whose approximation type over `k(x, t₁)` is not algebraic. In the setting of Part T5-R this is the case of transcendental type, the case of Target T9. This is a definition of a proposition, not an axiom. The file does not prove it, and it does not prove that it follows from `Singularity.PropertyMPseudoLimitStep`. `Singularity.T5Transcendental.propertyMSecondLevelTranscendental_holds` proves it. -/
def PropertyMSecondLevelTranscendental (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    (V : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ¬ IsAlgebraicApproximationType V
          (IntermediateField.adjoin k (insert t₁ (Set.range x))) t₂ →
          HasPropertyM k V

end Statements

section CaseSplit

variable {p : ℕ}

/-- **The two cases give Part T5-R.** The approximation type of `t₂` is algebraic or it is not, so the two case statements give the statement of Part T5-R. The theorem does not prove a case. -/
theorem propertyMSecondLevel_of_cases (hA : PropertyMSecondLevelAlgebraic.{u} p)
    (hT : PropertyMSecondLevelTranscendental.{u} p) : PropertyMSecondLevel.{u} p := by
  intro hp k F _ _ _ _ _ V hk hV m x t₁ t₂ hd
  by_cases hc : IsAlgebraicApproximationType V
    (IntermediateField.adjoin k (insert t₁ (Set.range x))) t₂
  · exact hA hp k F V hk hV m x t₁ t₂ hd hc
  · exact hT hp k F V hk hV m x t₁ t₂ hd hc

/-- **Part T5-R gives the case of algebraic type.** The statement in the case of algebraic type has one more hypothesis. -/
theorem propertyMSecondLevelAlgebraic_of_secondLevel (h : PropertyMSecondLevel.{u} p) :
    PropertyMSecondLevelAlgebraic.{u} p := by
  intro hp k F _ _ _ _ _ V hk hV m x t₁ t₂ hd _
  exact h hp k F V hk hV m x t₁ t₂ hd

/-- **Part T5-R gives the case of transcendental type.** The statement in the case of transcendental type has one more hypothesis. -/
theorem propertyMSecondLevelTranscendental_of_secondLevel (h : PropertyMSecondLevel.{u} p) :
    PropertyMSecondLevelTranscendental.{u} p := by
  intro hp k F _ _ _ _ _ V hk hV m x t₁ t₂ hd _
  exact h hp k F V hk hV m x t₁ t₂ hd

/-- **Part T5-R is the two case statements.** The statement of Part T5-R holds if and only if the statements in the case of algebraic type and in the case of transcendental type hold. The theorem does not prove a case. -/
theorem propertyMSecondLevel_iff_cases :
    PropertyMSecondLevel.{u} p ↔
      PropertyMSecondLevelAlgebraic.{u} p ∧ PropertyMSecondLevelTranscendental.{u} p :=
  ⟨fun h => ⟨propertyMSecondLevelAlgebraic_of_secondLevel h,
    propertyMSecondLevelTranscendental_of_secondLevel h⟩,
    fun h => propertyMSecondLevel_of_cases h.1 h.2⟩

end CaseSplit

end Singularity
