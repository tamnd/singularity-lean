/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7UnobstructedStep
import Singularity.Valuation.T7Statements

/-!
# The valuation of Target T7 is given (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7. It formalizes Proposition 11.63.1 of Section 11.63 of Volume 9 of the handbook, "Choosing the valuation and the second order tie".

The proposition is about the order of the quantifiers in three Props: Target T7, `Singularity.LocalUniformizationPthRootStep`, Target T7 with a regular center, `Singularity.RegularCenterPthRootStep`, and the obstructed part of the form M, `Singularity.PropertyMObstructedStep`. In each of them the binder of the valuation `V` comes before the binder of the element `a`. This module makes this precise. It defines the step over one valuation, and it shows that each of the three Props is the statement "for each field of the class and each valuation `V` that satisfies the hypotheses on `V`, the step over `V` holds".

## Main results

* `PthRootStepFor`, `PthRootStepAt`, `localUniformizationPthRootStep_iff_forall_at` (Proposition 11.63.1, part 1, Target T7): Target T7 is the statement that the step holds over each valuation `V` of the class with local uniformization, and the step over `V` is a statement for each `a ∈ K \ K^p`.
* `RegularCenterStepFor`, `RegularCenterStepAt`, `regularCenterPthRootStep_iff_forall_at` (Proposition 11.63.1, part 1, Target T7 with a regular center): the same, with no hypothesis on `V` beyond the class.
* `ObstructedStepFor`, `ObstructedStepAt`, `propertyMObstructedStep_iff_forall_at`, `propertyMPthRootStep_iff_forall_at` (Proposition 11.63.1, part 1, the form M): the same for the Prop `Singularity.PropertyMObstructedStep`, which `Singularity.T7OpenProblems.propertyMObstructedStep_holds` proves for each `p`. Here the hypotheses on `a` depend on `V`. With `Singularity.T7UnobstructedStep.propertyMPthRootStep_iff_obstructed` this gives the form M of Target T7, `Singularity.PropertyMPthRootStep`, in the same shape.
* `forall_valuation_of_localUniformizationPthRootStep`, `forall_valuation_of_regularCenterPthRootStep`, `forall_valuation_of_propertyMObstructedStep` (Proposition 11.63.1, part 2): for a fixed field `K` and a fixed element `a`, each Prop gives the step for `a` over each valuation of `K` that satisfies its hypotheses.
* `not_forall_of_exists` (Proposition 11.63.1, part 1, the last sentence): the rule "if `P` holds for one `V` with `H(V)`, then `P` holds for each `V` with `H(V)`" is false in general. So a proof for one chosen valuation does not by itself prove a statement of the form above.

## What is not proved

The second claim of part 2, that Theorem 11.51.5, part 1, gives at least one valuation and does not fix `τ = ν(t)`, is about the valuations of [Kuh10c]. It is not in Lean. The module does not show that the three Props are false or true. It only shows their form.
-/

universe u

namespace Singularity

namespace T7ValuationChoice

/-! ### Target T7 -/

section LocalUniformization

variable (p : ℕ) (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- **The step of Target T7 for one valuation and one element.** For each extension `L = K[z]` with `z ^ p = a` and each valuation subring `W` of `L` over `V`, the ring `W` has local uniformization. -/
def PthRootStepFor (V : ValuationSubring K) (a : K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
    z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
      ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → HasLocalUniformization k W

/-- **The step of Target T7 over one valuation.** The step `PthRootStepFor` holds for each `a ∈ K` that is not a `p`-th power. The element `a` is bound after the valuation `V`. -/
def PthRootStepAt (V : ValuationSubring K) : Prop :=
  ∀ a : K, (∀ b : K, b ^ p ≠ a) → PthRootStepFor p k K V a

/-- **Proposition 11.63.1, part 1, for Target T7.** Target T7 holds if and only if, for each field `K` of the class and each valuation `V` of `K` of rank one with residue field `k` that has local uniformization, the step over `V` holds. -/
theorem localUniformizationPthRootStep_iff_forall_at (p n : ℕ) :
    LocalUniformizationPthRootStep.{u} p n ↔
      ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
        IsFunctionField k K → Algebra.trdeg k K = n →
          ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
            ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
              HasLocalUniformization k V → PthRootStepAt p k K V :=
  Iff.rfl

/-- **Proposition 11.63.1, part 2, for Target T7.** Fix the field `K` and the element `a`. Target T7 gives the step for `a` over each valuation `V` of `K` of rank one with residue field `k` that has local uniformization. -/
theorem forall_valuation_of_localUniformizationPthRootStep {p n : ℕ}
    (h : LocalUniformizationPthRootStep.{u} p n) (k K : Type u) [Field k] [IsAlgClosed k]
    [CharP k p] [Field K] [Algebra k K] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = n)
    (a : K) (ha : ∀ b : K, b ^ p ≠ a) :
    ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
        HasLocalUniformization k V → PthRootStepFor p k K V a :=
  fun V _ _ hV hres hLU => h k K hK htr V hV hres hLU a ha

end LocalUniformization

/-! ### Target T7 with a regular center -/

section RegularCenter

variable (p : ℕ) (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- **The step of Target T7 with a regular center for one valuation and one element.** For each extension `L = K[z]` with `z ^ p = a`, each valuation subring `W` of `L` over `V` and each finite set `s ⊆ K`, if `V` has a regular center on a model that contains `s`, then `W` has a regular center on a model that contains the image of `s`. -/
def RegularCenterStepFor (V : ValuationSubring K) (a : K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
    z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
      ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
        ∀ s : Finset K, HasRegularCenter k V (s : Set K) →
          HasRegularCenter k W (algebraMap K L '' (s : Set K))

/-- **The step of Target T7 with a regular center over one valuation.** The step `RegularCenterStepFor` holds for each `a ∈ K` that is not a `p`-th power. -/
def RegularCenterStepAt (V : ValuationSubring K) : Prop :=
  ∀ a : K, (∀ b : K, b ^ p ≠ a) → RegularCenterStepFor p k K V a

/-- **Proposition 11.63.1, part 1, for Target T7 with a regular center.** The statement holds if and only if, for each field `K` of the class and each valuation `V` of `K` of rank one with residue field `k`, the step over `V` holds. There is no hypothesis of local uniformization on `V`. -/
theorem regularCenterPthRootStep_iff_forall_at (p n : ℕ) :
    RegularCenterPthRootStep.{u} p n ↔
      ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
        IsFunctionField k K → Algebra.trdeg k K = n →
          ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
            ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
              RegularCenterStepAt p k K V :=
  Iff.rfl

/-- **Proposition 11.63.1, part 2, for Target T7 with a regular center.** Fix the field `K` and the element `a`. The statement gives the step for `a` over each valuation `V` of `K` of rank one with residue field `k`. -/
theorem forall_valuation_of_regularCenterPthRootStep {p n : ℕ}
    (h : RegularCenterPthRootStep.{u} p n) (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    [Field K] [Algebra k K] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = n) (a : K)
    (ha : ∀ b : K, b ^ p ≠ a) :
    ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
        RegularCenterStepFor p k K V a :=
  fun V _ _ hV hres => h k K hK htr V hV hres a ha

end RegularCenter

/-! ### The obstructed part of the form M -/

section PropertyM

variable (p r : ℕ) (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- **The obstructed step of the form M for one valuation and one element.** For each extension `L = K[z]` with `z ^ p = a` and each valuation subring `W` of `L` over `V`, the valuation `W` has the property M. -/
def ObstructedStepFor (V : ValuationSubring K) (a : K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
    z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
      ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → HasPropertyM k W

/-- **The obstructed step of the form M over one valuation.** The step `ObstructedStepFor` holds for each `a ∈ K` that is not a `p`-th power, has no best approximation by `p`-th powers for `V` and gives an obstructed step for `V`. These hypotheses on `a` depend on `V`. -/
def ObstructedStepAt (V : ValuationSubring K) : Prop :=
  ∀ a : K, (∀ b : K, b ^ p ≠ a) → ¬ HasBestPthPowerApproximation p V a →
    ¬ T7UnobstructedStep.IsUnobstructedStep k p r V a → ObstructedStepFor p k K V a

/-- **Proposition 11.63.1, part 1, for the obstructed part of the form M.** The Prop `Singularity.PropertyMObstructedStep p r` holds if and only if, for each field `K` of the class and each valuation `V` of `K` of rank one with residue field `k`, rational rank `r` and the property M, the obstructed step over `V` holds. -/
theorem propertyMObstructedStep_iff_forall_at (p r : ℕ) :
    PropertyMObstructedStep.{u} p r ↔
      ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
        IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
          ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
            ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
              rationalRank V = r → HasPropertyM k V → ObstructedStepAt p r k K V :=
  Iff.rfl

/-- **Proposition 11.63.1, part 1, for the form M of Target T7.** For a prime `p`, the form M of Target T7, `Singularity.PropertyMPthRootStep p r`, holds if and only if the obstructed step holds over each valuation of the class with rational rank `r` and the property M. This uses `Singularity.T7UnobstructedStep.propertyMPthRootStep_iff_obstructed`. -/
theorem propertyMPthRootStep_iff_forall_at (p r : ℕ) [Fact p.Prime] :
    PropertyMPthRootStep.{u} p r ↔
      ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
        IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
          ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
            ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
              rationalRank V = r → HasPropertyM k V → ObstructedStepAt p r k K V :=
  (T7UnobstructedStep.propertyMPthRootStep_iff_obstructed p r).trans
    (propertyMObstructedStep_iff_forall_at p r)

/-- **Proposition 11.63.1, part 2, for the obstructed part of the form M.** Fix the field `K` and the element `a`. The Prop `Singularity.PropertyMObstructedStep p r` gives the step for `a` over each valuation `V` of `K` of the class with rational rank `r` and the property M, for which `a` has no best approximation and the step is obstructed. -/
theorem forall_valuation_of_propertyMObstructedStep {p r : ℕ}
    (h : PropertyMObstructedStep.{u} p r) (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    [Field K] [Algebra k K] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = (r + 1 : ℕ))
    (a : K) (ha : ∀ b : K, b ^ p ≠ a) :
    ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
        rationalRank V = r → HasPropertyM k V → ¬ HasBestPthPowerApproximation p V a →
          ¬ T7UnobstructedStep.IsUnobstructedStep k p r V a → ObstructedStepFor p k K V a :=
  fun V _ _ hV hres hr hM hD hU => h k K hK htr V hV hres hr hM a ha hD hU

end PropertyM

/-! ### One valuation does not give each valuation -/

/-- **Proposition 11.63.1, part 1, the logic.** The rule "if `P(V)` holds for one `V` with `H(V)`, then `P(V)` holds for each `V` with `H(V)`" is not valid. Take `V` in `Bool`, `H = True` and `P(V)` the statement `V = true`. So a proof of the step over one chosen valuation of `K` does not by itself prove a statement of the form `∀ V, H(V) → P(V)`, as the three Props of this module are. -/
theorem not_forall_of_exists :
    ¬ ∀ (α : Type) (H P : α → Prop), (∃ v, H v ∧ P v) → ∀ v, H v → P v := by
  intro h
  exact Bool.false_ne_true (h Bool (fun _ => True) (fun v => v = true) ⟨true, trivial, rfl⟩
    false trivial)

/-- **Proposition 11.63.1, the direction that holds.** A statement for each `V` with `H(V)` gives the statement for each chosen `V₀` with `H(V₀)`. -/
theorem of_forall {α : Type*} {H P : α → Prop} (h : ∀ v, H v → P v) {v₀ : α} (hv₀ : H v₀) :
    P v₀ :=
  h v₀ hv₀

end T7ValuationChoice

end Singularity
