/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7GoodRing
import Singularity.Valuation.T3RationalDense
import Singularity.Valuation.T3StepDerivationAlgebra

/-!
# The form of Theorem 6.7.4 that box D12 uses

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. In link L9 of the note A11, Theorem 6.7.4 of Volume 9 (box D8) gives HR(`E_0`) for the field `E_0 = K^p(c_1, ..., c_m)`. This file states the exact form of Theorem 6.7.4 that the assembly of box D12 uses, so that box D12 and box D8 can be written apart. Box D8 proves this statement.

## Main definitions

* `Singularity.GoodRingStepStatement p m`: Theorem 6.7.4 of Volume 9 in the form of box D12. Let `V` be a valuation subring of rank 1 of `K` with residue field `k`, and let `W` extend `V` to an algebraically closed field `Ω`. Let `R` be a good ring for `V` with parameters `ξ_1, ..., ξ_m` and `t`. Let `K/F` be a step of degree `p` (`K^p ⊆ F` and `[K : F] = p`), and let `D` be a derivation of `K` over `k` that kills `F`, with `J_R(D) = R`. Then HR(`F`) holds for the restriction of `V`. This is a definition of a proposition. It is not proved here.
* `Singularity.T3GoodRingStepForm.GoodRingStepInput`: the data `R`, `ξ`, `t`, `D` and their properties, in one structure.

## Main results

* `Singularity.T3GoodRingStepForm.GoodRingStepInput.hasRationalHenselianSubfield`: the statement and the data give HR(`F`).

## The scope

* The field `Ω` is a field over `F` by the instance `IntermediateField.toAlgebra` of Mathlib. The statement has no other structure of an algebra over `F` on `Ω`: a second one does not agree with the action of `F` on `Ω` that Mathlib finds first.
* Theorem 6.7.4 is not proved here. Box D8 (`T3GoodRingStep.hasRationalHenselianSubfield_of_isGoodRing`) has the same hypotheses and the same conclusion, so it proves `GoodRingStepStatement p m` with one line.
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 6.7: Lemma 6.7.3 and Theorem 6.7.4; Section 7.5: Proposition 7.5.34 and Lemma 7.5.7; Definition 3.50.1 (a good ring) and Proposition 3.50.7, part 3 (HR). Chapter 7 has no restatement of Section 6.7; Theorem 7.4.9 of Chapter 7 uses its conclusion.
* The research notes on Target T3: A11 (link L9) and D12-assembly-plan.md (gaps G1, G2 and G6).
-/

open IsLocalRing

universe u

namespace Singularity

open T3Assembly T3StepDerivationAlgebra T3LogDerivationModule

/-- **Theorem 6.7.4 in the form of box D12.** Volume 9, Theorem 6.7.4 of the handbook, with Lemma 6.7.3, Proposition 7.5.34 and Lemma 7.5.7. Let `V` be a valuation subring of rank 1 of `K` with residue field `k`, and let `W` extend `V` to an algebraically closed field `Ω`. Let `R` be a good ring for `V` with parameters `ξ_1, ..., ξ_m` and `t`. Let `K/F` be a step of degree `p`, and let `D` be a derivation of `K` over `k` that kills `F`, with `J_R(D) = R`. Then HR(`F`) holds for the restriction of `V` to `F`. This is a definition of a proposition. `Singularity.T3GoodRingStep.goodRingStepStatement` proves it. -/
def GoodRingStepStatement (p m : ℕ) : Prop :=
  p.Prime → ∀ (k K Ω : Type u) [Field k] [Field K] [Algebra k K] [CharP K p] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) (W : ValuationSubring Ω) [Algebra k V] [IsScalarTower k V K]
    (F : IntermediateField k K),
    W.comap (algebraMap K Ω) = V → ringKrullDim V = 1 →
      Function.Surjective (algebraMap k (ResidueField V)) →
      ∀ (R : Subalgebra k K) (ξ : Fin m → R) (t : R), IsGoodRing V R ξ t → IsPStep F K p →
        ∀ D : Derivation k K K, (∀ c ∈ F, D c = 0) →
          logModule R D (fun i => (ξ i : K)) (t : K) = Submodule.span R {1} →
            HasRationalHenselianSubfield m k F (V.comap (algebraMap F K)) W

namespace T3GoodRingStepForm

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The input of Theorem 6.7.4.** A good ring `R` with parameters `ξ` and `t`, and a derivation `D` of `K` over `k` that kills `F`, with `J_R(D) = R`, for a step `K/F` of degree `p`. Box D12 builds these data from the adapted chart of box D7 (links L4 to L8 of the note A11). -/
structure GoodRingStepInput (p m : ℕ) (V : ValuationSubring K) (F : IntermediateField k K) where
  /-- The good ring. -/
  R : Subalgebra k K
  /-- The parameters `ξ_1, ..., ξ_m`. -/
  ξ : Fin m → R
  /-- The last parameter `t`. -/
  t : R
  /-- The derivation. -/
  D : Derivation k K K
  /-- `R` is a good ring for `V` with the parameters `ξ` and `t`. -/
  isGoodRing : IsGoodRing V R ξ t
  /-- `K/F` is a step of degree `p`. -/
  isPStep : IsPStep F K p
  /-- `D` kills `F`. -/
  apply_eq_zero : ∀ c ∈ F, D c = 0
  /-- `J_R(D) = R`. -/
  logModule_eq : logModule R D (fun i => (ξ i : K)) (t : K) = Submodule.span R {1}

/-- **Theorem 6.7.4 applied to its input.** -/
theorem GoodRingStepInput.hasRationalHenselianSubfield {p m : ℕ}
    (h : GoodRingStepStatement.{u} p m) (hp : p.Prime) {k K Ω : Type u} [Field k] [Field K]
    [Algebra k K] [CharP K p] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω] {V : ValuationSubring K} {W : ValuationSubring Ω} [Algebra k V]
    [IsScalarTower k V K] {F : IntermediateField k K} (hW : W.comap (algebraMap K Ω) = V) (hV : ringKrullDim V = 1)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) (I : GoodRingStepInput p m V F) :
    HasRationalHenselianSubfield m k F (V.comap (algebraMap F K)) W :=
  h hp k K Ω V W F hW hV hres I.R I.ξ I.t I.isGoodRing I.isPStep I.D I.apply_eq_zero
    I.logModule_eq

end T3GoodRingStepForm

end Singularity
