/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T4PBasis
import Singularity.Valuation.T2Transfer
import Singularity.Valuation.PropertyMLocalUniformization
import Singularity.Valuation.T1Henselization

/-!
# The assembly of Target T4

This file is a step to Target T4 of the milestone S12 (issue #676), the complete case over the first level (Volume 9, Theorem 3.57.5 and Corollary 3.57.6 of the handbook). It proves Target T4 in the form `Singularity.PropertyMCompleteFirstLevel p` and `Singularity.LocalUniformizationCompleteFirstLevel p` of `Singularity/Valuation/TranscendenceDefectTwo.lean`, where `t₁ ∈ F`, from three named statements of the handbook. These are the boxes A1 to A3 (Level 0) and the use of the boxes D1 to D4 and E6 (Level 3) of issue #676. The file also states the first part of Theorem 3.57.5, the henselian rationality of `F`. Other modules prove the three named statements and the henselian rationality, and `Singularity/Valuation/T4Final.lean` puts them together. So Target T4 is proved in Lean with no hypothesis, in the form with `t₁ ∈ F`.

Let `k` be an algebraically closed field of characteristic `p > 0`, let `F` be a function field over `k` with `trdeg_k F = m + s`, `m ≥ 1` and `s ≥ 1`, and let `V` be a valuation of `F/k` of rank one. Let `x ∈ F ^ m` have values that are linearly independent, let `K₀ = k(x)`, and let `t₁ ∈ F` be immediate over `K₀` with `k(x, t₁)` dense in `F`.

## The named statements

* `Singularity.T4Assembly.CompletionPrinciple p` (Volume 9, Theorem 3.45.12 of the handbook): let `E` be dense in `F`, let `Y ⊆ F` be algebraically independent over `E`, and let `F` be finite and separable over `E(Y)`. If `E` has the property M, then `F` has the property M.
* `Singularity.T4Assembly.PerturbationInClosure p` (Lemmas 3.57.3 and 3.57.4): let the distance of `t₁` from `K₀` be finite with the witness `y₀`, and let `v(z - t₁) < v y₀`. Then `t₁` is a limit of elements of `k(x, z)`.
* `Singularity.T4Assembly.RationalFieldM p` (Theorem 3.47.2): let `z` be transcendental over `K₀` with `k(x, z)` immediate over `K₀`. Then `k(x, z)` has the property M.

Lemma 3.45.6 of the handbook (the property M gives local uniformization) is proved: it is `Singularity.hasLocalUniformization_of_hasPropertyM`. So it is not a named statement here.

## The proof

The proof follows Steps 3, 4 and 5 of the proof of Theorem 3.57.5 and the proof of Corollary 3.57.6 of the handbook.

1. The residue field of `V` is `k`, and `F` is immediate over `K₀` (`Singularity.T4PBasis.algebraMap_residueField_surjective` and `Singularity.T4PBasis.isImmediateOver`, box D1).
2. There is `z ∉ F^p(x)` such that `k(x, z)` is dense in `F` (`Singularity.T4PBasis.exists_dense_not_mem_adjoin`, box E6). This step uses `PerturbationInClosure`.
3. The family `(x, z)` is a part of a `p`-basis `B` of `F`. So `z` is transcendental over `K₀`, the set `Y = B \ {x, z}` is algebraically independent over `k(x, z)`, and `F` is finite and separable over `k(x, z)(Y) = k(B)` (`Singularity.T4PBasis.exists_completion_data`, boxes D2 to D4).
4. `RationalFieldM` gives the property M for `k(x, z)`, and `CompletionPrinciple` gives the property M for `F`.
5. The property M gives local uniformization (Lemma 3.45.6).

The statement `CompletionPrinciple` follows from the transfer `Singularity.T2Assembly.Transfer` (Theorem 5.10.3, proved as `Singularity.T2Transfer.transfer_holds`) and the purely transcendental step of Proposition 3.45.10 (`Singularity.T4Assembly.PurelyTranscendentalStep`). This is `Singularity.T4Assembly.completionPrinciple_of_purelyTranscendentalStep`.

## Main definitions

* `Singularity.T4Assembly.CompletionPrinciple`, `Singularity.T4Assembly.PurelyTranscendentalStep`, `Singularity.T4Assembly.PerturbationInClosure` and `Singularity.T4Assembly.RationalFieldM`: the named statements.
* `Singularity.T4Assembly.T4Hypotheses`: the three named statements that the assembly uses.
* `Singularity.T4Assembly.HenselianRationalCompleteFirstLevel`: the henselian rationality of `F` (Theorem 3.57.5, the first part). `Singularity.T4Final.henselianRationalCompleteFirstLevel_holds` proves it.

## Main results

* `Singularity.T4Assembly.completionPrinciple_of_purelyTranscendentalStep`: the completion principle from the purely transcendental step.
* `Singularity.T4Assembly.propertyMCompleteFirstLevel_of_hypotheses`: Target T4 with the conclusion M from `T4Hypotheses p`.
* `Singularity.T4Assembly.localUniformizationCompleteFirstLevel_of_hypotheses`: Target T4 with the conclusion local uniformization from `T4Hypotheses p`.

## Where the named statements are proved

This file does not prove the named statements. Other modules prove them.

* `PurelyTranscendentalStep` (Proposition 3.45.10) is `Singularity.T4CompletionPrinciple.purelyTranscendentalStep_holds`.
* `CompletionPrinciple` (Theorem 3.45.12) is `Singularity.T4CompletionPrinciple.completionPrinciple_holds`.
* `PerturbationInClosure` (Lemmas 3.57.3 and 3.57.4) is `Singularity.T4Perturbation.perturbationInClosure_holds`.
* `RationalFieldM` (Theorem 3.47.2) is `Singularity.T4Final.rationalFieldM_holds`. It uses `Singularity.T4RationalField.rationalFieldM_of_propertyM` and the property M of Target T1 (`Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds`).
* `HenselianRationalCompleteFirstLevel` is `Singularity.T4Final.henselianRationalCompleteFirstLevel_holds`. It uses `Singularity.T4HenselianRational.henselianRationalCompleteFirstLevel_of_perturbation` with `PerturbationInClosure`.
* `Singularity.T4Final.propertyMCompleteFirstLevel_holds` and `Singularity.T4Final.localUniformizationCompleteFirstLevel_holds` prove Target T4 with no hypothesis.

## What is not proved

* The file takes `t₁ ∈ F`, as `Singularity.PropertyMCompleteFirstLevel` does. The handbook takes `t₁` in the completion of `F`. The form with `t₁` in the completion is box A4 of issue #676, and it is not proved here.

## References

* Volume 9, Section 3.57 of the handbook (Lemmas 3.57.2, 3.57.3 and 3.57.4, Theorem 3.57.5 and Corollary 3.57.6).
* Volume 9, Sections 3.45 and 3.47 of the handbook (Lemma 3.45.6, Proposition 3.45.10, Theorem 3.45.12 and Theorem 3.47.2).
* Volume 9, Section 5.10 of the handbook (Theorem 5.10.3).
-/

universe u

namespace Singularity

namespace T4Assembly

/-! ### The named statements -/

/-- **The completion principle** (Volume 9, Theorem 3.45.12 of the handbook). Let `K` be a function field over `k`, and let `V` have rank one and residue field `k`. Let `E` be dense in `K`, let `Y ⊆ K` be algebraically independent over `E`, and let `K` be finite and separable over `E(Y) = k(E ∪ Y)`. If `E` has the property M for `V ∩ E`, then `K` has the property M for `V`.

This is a definition of a proposition, not an axiom. It follows from `PurelyTranscendentalStep` and the transfer of Theorem 5.10.3 (`completionPrinciple_of_purelyTranscendentalStep`). `Singularity.T4CompletionPrinciple.completionPrinciple_holds` proves it. -/
def CompletionPrinciple (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    IsFunctionField k K → ringKrullDim V = 1 →
      Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
      ∀ (E : IntermediateField k K) (Y : Set K), DenseSubfield V.valuation E.toSubfield →
        AlgebraicIndependent E ((↑) : Y → K) →
        FiniteDimensional (IntermediateField.adjoin k ((E : Set K) ∪ Y)) K →
        Algebra.IsSeparable (IntermediateField.adjoin k ((E : Set K) ∪ Y)) K →
        HasPropertyM k (V.comap (algebraMap E K)) → HasPropertyM k V

/-- **The purely transcendental step** (Volume 9, Proposition 3.45.10 of the handbook). Let `K` be a function field over `k`, and let `V` have rank one. Let `E` be dense in `K`, and let `Y ⊆ K` be algebraically independent over `E`. If `E` has the property M for `V ∩ E`, then `E(Y) = k(E ∪ Y)` has the property M for `V ∩ E(Y)`.

This is a definition of a proposition, not an axiom. `Singularity.T4CompletionPrinciple.purelyTranscendentalStep_holds` proves it. -/
def PurelyTranscendentalStep (p : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    IsFunctionField k K → ringKrullDim V = 1 →
      Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
      ∀ (E : IntermediateField k K) (Y : Set K), DenseSubfield V.valuation E.toSubfield →
        AlgebraicIndependent E ((↑) : Y → K) →
        HasPropertyM k (V.comap (algebraMap E K)) →
          HasPropertyM k (V.comap (algebraMap (IntermediateField.adjoin k ((E : Set K) ∪ Y)) K))

/-- **The perturbation inside the closure** (Volume 9, Lemmas 3.57.3 and 3.57.4 of the handbook). In the setting of Target T4, let the distance of `t₁` from `K₀ = k(x)` be finite with the witness `y₀ ≠ 0`: `v y₀ ≤ v(t₁ - c)` for each `c ∈ K₀`. Let `z ∈ F` with `v(z - t₁) < v y₀`. Then `t₁` is a limit of elements of `k(x, z)`: for each `y ≠ 0` there is `c ∈ k(x, z)` with `v(t₁ - c) < v y`.

In additive notation the hypothesis on `z` is `ν(z - t₁) > ν(y₀) ≥ λ`, where `λ` is the distance of `t₁` from `K₀`. So the hypothesis of Lemma 3.57.4 holds. This is a definition of a proposition, not an axiom. `Singularity.T4Perturbation.perturbationInClosure_holds` proves it. -/
def PerturbationInClosure (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F],
    IsFunctionField k F → ∀ V : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ V) →
      ringKrullDim V = 1 → ∀ (m : ℕ) (x : Fin m → F) (t₁ : F), IsCompleteOverFirstLevel k V x t₁ →
        ∀ y₀ : F, y₀ ≠ 0 →
          (∀ c ∈ IntermediateField.adjoin k (Set.range x), V.valuation y₀ ≤ V.valuation (t₁ - c)) →
          ∀ z : F, V.valuation (z - t₁) < V.valuation y₀ → ∀ y : F, y ≠ 0 →
            ∃ c ∈ IntermediateField.adjoin k (insert z (Set.range x)),
              V.valuation (t₁ - c) < V.valuation y

/-- **The property M for the rational field `k(x, z)`** (Volume 9, Theorem 3.47.2 of the handbook). Let `p` be prime, let `k` be an algebraically closed field with `CharP k p`, and let `V` be a valuation of `F/k` of rank one. Let `m ≥ 1`, let `x ∈ F ^ m` have values that are linearly independent, let `z ∈ F` be transcendental over `K₀ = k(x)`, and let `E' = k(x, z)` be immediate over `K₀`. Then `E'` has the property M for `V ∩ E'`.

This is a definition of a proposition, not an axiom. `Singularity.T4Final.rationalFieldM_holds` proves it. It is the case `F = E'` of a rational function field `k(x, z)` over a monomial base, as in `Singularity.PropertyMDefectOneFinitelyGenerated`. -/
def RationalFieldM (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    (V : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (z : F), 0 < m → IsValueIndependent V x →
        Transcendental (IntermediateField.adjoin k (Set.range x)) z →
        IsImmediateOver V (IntermediateField.adjoin k (Set.range x))
          (IntermediateField.adjoin k (insert z (Set.range x))) →
          HasPropertyM k
            (V.comap (algebraMap (IntermediateField.adjoin k (insert z (Set.range x))) F))

/-- **The hypotheses of Target T4.** The three named statements of the handbook that the assembly uses. This file does not prove them. `Singularity.T4Final.hypotheses_holds` proves them. -/
structure T4Hypotheses (p : ℕ) : Prop where
  /-- Theorem 3.45.12. -/
  completion : CompletionPrinciple.{u} p
  /-- Lemmas 3.57.3 and 3.57.4. -/
  perturbation : PerturbationInClosure.{u} p
  /-- Theorem 3.47.2. -/
  rational : RationalFieldM.{u} p

/-- **The henselian rationality of `F`** (Volume 9, Theorem 3.57.5 of the handbook, the first part). In the setting of Target T4, let `Ω` be an algebraically closed field that contains `F`, with a valuation `W` that extends `V`. Then there is a `p`-basis `B` of `F` such that `F` lies in the henselization of `k(B)` in `Ω`.

This is a definition of a proposition, not an axiom. `Singularity.T4Final.henselianRationalCompleteFirstLevel_holds` proves it. The henselization is `Singularity.henselization` of `Singularity/Valuation/T1Henselization.lean`. -/
def HenselianRationalCompleteFirstLevel (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω],
    IsFunctionField k F → ∀ V : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ V) →
      ringKrullDim V = 1 → ∀ W : ValuationSubring Ω, W.comap (algebraMap F Ω) = V →
        ∀ (m s : ℕ) (x : Fin m → F) (t₁ : F), 0 < m → 1 ≤ s →
          Algebra.trdeg k F = (m + s : ℕ) → IsCompleteOverFirstLevel k V x t₁ →
            ∃ B : Finset F, Singularity.Algebra.IsPBasis k p B ∧ ∀ a : F,
              algebraMap F Ω a ∈ henselization W.valuation
                (IntermediateField.adjoin k (algebraMap F Ω '' (B : Set F)))

/-! ### The assembly -/

variable {p : ℕ}

/-- **The completion principle from the purely transcendental step** (Volume 9, proof of Theorem 3.45.12 of the handbook). The purely transcendental step gives the property M for `E(Y)`. The field `E(Y)` contains `E`, so it is dense in `K`, and the transfer of Theorem 5.10.3 (`Singularity.T2Transfer.transfer_holds`) gives the property M for `K`. -/
theorem completionPrinciple_of_purelyTranscendentalStep (h : PurelyTranscendentalStep.{u} p) :
    CompletionPrinciple.{u} p := by
  intro k K _ _ _ _ _ V _ _ hK hV hres E Y hE hY hfin hsep hM
  have hle : E ≤ IntermediateField.adjoin k ((E : Set K) ∪ Y) :=
    fun _ ha => IntermediateField.subset_adjoin _ _ (Or.inl ha)
  exact T2Transfer.transfer_holds p k K V hK hV hres _ hfin hsep (hE.of_le fun _ ha => hle ha)
    (h k K V hK hV hres E Y hE hY hM)

/-- **Target T4 with the conclusion M from the named statements** (Volume 9, Theorem 3.57.5 and Corollary 3.57.6 of the handbook). The three named statements of `T4Hypotheses p` give `Singularity.PropertyMCompleteFirstLevel p`. -/
theorem propertyMCompleteFirstLevel_of_hypotheses (h : T4Hypotheses.{u} p) :
    PropertyMCompleteFirstLevel.{u} p := by
  intro hp k F _ _ _ _ _ hF V hkV hV m s x t₁ hm hs htr hT
  let _ : Algebra k V := ((algebraMap k F).codRestrict V.toSubring hkV).toAlgebra
  have _ : IsScalarTower k V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := Fact.mk hp
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : Algebra.EssFiniteType k F := IntermediateField.fg_top_iff.mp hF
  classical
  obtain ⟨z, hzA, hdense⟩ := T4PBasis.exists_dense_not_mem_adjoin (p := p) hT hV hm hs htr
    (h.perturbation hp k F hF V hkV hV m x t₁ hT)
  obtain ⟨hztr, Y, hY, hfin, hsep⟩ := T4PBasis.exists_completion_data hT htr hzA
  exact h.completion k F V hF hV (T4PBasis.algebraMap_residueField_surjective hT) _ Y hdense hY
    hfin hsep (h.rational hp k F V hkV hV m x z hm hT.1 hztr (T4PBasis.isImmediateOver hT _))

/-- **Target T4 with the conclusion local uniformization from the named statements** (Volume 9, Corollary 3.57.6 of the handbook). The three named statements of `T4Hypotheses p` give `Singularity.LocalUniformizationCompleteFirstLevel p`. The property M gives local uniformization by Lemma 3.45.6 (`Singularity.hasLocalUniformization_of_hasPropertyM`). -/
theorem localUniformizationCompleteFirstLevel_of_hypotheses (h : T4Hypotheses.{u} p) :
    LocalUniformizationCompleteFirstLevel.{u} p := by
  intro hp k F _ _ _ _ _ hF V hkV hV m s x t₁ hm hs htr hT
  exact hasLocalUniformization_of_hasPropertyM
    (propertyMCompleteFirstLevel_of_hypotheses h hp k F hF V hkV hV m s x t₁ hm hs htr hT)

end T4Assembly

end Singularity
