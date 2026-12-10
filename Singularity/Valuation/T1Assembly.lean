/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.T1PBasisExists
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.T1ChainTower
import Singularity.Valuation.T1PerturbationSeparable
import Singularity.Valuation.T1DefectStep
import Singularity.Valuation.T1TameComponent
import Singularity.Valuation.T1TieRootObstruction
import Singularity.Valuation.T1DominanceOffValue

/-!
# What is left for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). Target T1 is a case of local uniformization in characteristic `p`: a function field `K` of transcendence degree `r + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ r`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The file `Singularity/Valuation/T1DescentAssembly.lean` deduces Target T1 from eight named hypotheses (`Singularity.T1DescentAssembly.DescentHypotheses`). Other files prove some of them and reduce the others to smaller named hypotheses. This file puts all these results together. For a prime `p`, it deduces Target T1 from six named hypotheses. It states exactly what is left. It also gives the version with four coarser hypotheses.

This file does not prove Target T1. The hypotheses are open.

## Main results

* `Singularity.T1Assembly.monomialBaseMaximal_holds`: for a prime `p`, the hypothesis `MonomialBaseMaximal p r` of `Singularity/Valuation/T1Perturbation.lean` holds (Volume 9, Section 3.55, fact (M1), in the form of Volume 5, Corollary 4.5.6).
* `Singularity.T1Assembly.perturbation_holds_of_prime`: for a prime `p`, `Perturbation p r` holds (Volume 9, Lemma 4.5.18).
* `Singularity.T1Assembly.taylorPoints_holds_of_prime`: for a prime `p`, `TaylorPoints p r` holds (Volume 9, Lemma 4.6.12).
* `Singularity.T1Assembly.chainTower_holds_of_prime`, `Singularity.T1Assembly.chainExists_holds_of_prime`, `Singularity.T1Assembly.completeCase_holds_of_prime` and `Singularity.T1Assembly.perturbationSeparable_holds_of_prime`: for a prime `p`, `ChainTower p r`, `ChainExists p r`, `CompleteCase p r` and `PerturbationSeparable p r` hold, with no named hypothesis (Volume 9, Propositions 4.5.14 and 3.55.3, part 2, and Lemma 4.5.18).
* `Singularity.T1Assembly.exists_valuation_eq_of_mem_sup_holds`, `Singularity.T1Assembly.isCoordinate_initial_holds` and `Singularity.T1Assembly.isCoordinate_of_component_holds`: the steps of the chain and of the tame descent with `HenselizationDense` put in (Volume 9, Lemmas 4.5.4 and 4.5.5 and Propositions 4.5.14, 4.6.2 and 4.6.4).
* `Singularity.T1Assembly.descentHypotheses_of_remaining`: for a prime `p`, the four remaining hypotheses give `DescentHypotheses p r`.
* `Singularity.T1Assembly.localUniformizationDefectOneFinitelyGenerated_of_remaining`: for a prime `p`, the four remaining hypotheses give the statement of Target T1.
* `Singularity.T1Assembly.T1Remaining`: the four remaining hypotheses in one structure.
* `Singularity.T1Assembly.descentHypotheses_of_open` and `Singularity.T1Assembly.localUniformizationDefectOneFinitelyGenerated_of_open`: for a prime `p`, the six open hypotheses give `DescentHypotheses p r` and the statement of Target T1.

## The eight hypotheses of the descent

For a prime `p`, the eight hypotheses of `DescentHypotheses p r` come from these results.

* `HenselizationDense` (Lemma 4.5.1): `Singularity.T1HenselizationDense.henselizationDense_holds`. Proved.
* `PBasisExists` (Proposition 3.55.7): `Singularity.T1PBasisExists.pBasisExists_holds`. Proved.
* `CompleteCase` (Proposition 3.55.3, part 2): `Singularity.completeCase_of_henselizationDense`. Proved.
* `ChainExists` (Proposition 4.5.14, parts 2 and 3): `Singularity.T1ChainTower.chainExists_of_henselizationDense`. Proved.
* `Perturbation` (Lemma 4.5.18): `Singularity.T1PerturbationSeparable.perturbation_of_two` with `monomialBaseMaximal_holds`. Proved.
* `TaylorPoints` (Lemma 4.6.12): `Singularity.T1Perturbation.taylorPoints_holds` with `monomialBaseMaximal_holds`. Proved.
* `DefectStep` (Proposition 4.5.12): `Singularity.T1DefectStep.defectStep_of_dominance`. It needs `DominanceAtValue` and `DominanceOffValue`.
* `TameDescent` (Proposition 4.6.2): `Singularity.T1TameComponent.tameDescent_holds`. It needs `ConjugateApproximation`, `SwapCoordinate` and `Perturbation`.

## The four remaining hypotheses

* `Singularity.T1DefectStep.DominanceAtValue`: Volume 9, Theorem 4.4.4, in the case where the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` is the value of an element of `B`.
* `Singularity.T1DefectStep.DominanceOffValue`: Volume 9, Theorem 4.4.4, in the other case.
* `Singularity.T1TameComponent.ConjugateApproximation`: Volume 9, Lemmas 4.5.8 and 4.5.11.
* `Singularity.T1TameComponent.SwapCoordinate`: Volume 9, Lemma 4.5.10, for `β_1 = 0`.

## The six open hypotheses

Two of the four hypotheses above have finer reductions.

* `Singularity.T1TieRootObstruction.dominanceAtValue_of_oddPartObstruction`: `OddPartObstruction` gives `DominanceAtValue`. It uses `tieRootObstruction_of_oddPartObstruction` (`OddPartObstruction` gives `TieRootObstruction`), `Singularity.T1TieValue.tieValue_holds` (`TieRootObstruction` gives `TieValue`) and `Singularity.T1DominanceInputs.dominanceAtValue_of_tieValue` (`TieValue` gives `DominanceAtValue`).
* `Singularity.T1DominanceOffValue.dominanceOffValue_of_cases`: `BaseAlgebraicallyMaximal`, `CaseOneDichotomy` and `CaseTwoOffValue` give `DominanceOffValue`.

So the open hypotheses are these six.

* `Singularity.T1TieRootObstruction.OddPartObstruction`: Volume 9, Theorem 5.7.9, Step 2, over the base `B = k(z)^h` with `N' = L`. Let `L(θ)/L` be a defect step, let `κ, A ∈ B`, let `w(κ) < 1`, and let `w(κ)` not be the `p`-th power of a value of `L`. Let `1 < w(κ) w(θ - b) ^ p` for each `b ∈ B`, and for each `ρ > 1` let some `b ∈ B` have `w(κ) w(θ - b) ^ p < ρ`. Then the equation `X ^ p - X = κ (θ ^ p - θ - A)` has no root `X ∈ L`.
* `Singularity.T1DominanceOffValue.CaseOneDichotomy`: Volume 9, Theorem 4.4.4, the proof, Case 1 with Theorem 4.4.2.
* `Singularity.T1DominanceOffValue.CaseTwoOffValue`: Volume 9, Theorem 4.4.4, the proof, Case 2 with Sub-cases 2a and 2b.
* `Singularity.T1DominanceOffValue.BaseAlgebraicallyMaximal`: Volume 5, Corollary 4.5.6. The henselian monomial base `B = k(z)^h` is algebraically maximal. For a prime `p` this is the statement of `Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting`, but this file keeps it as a hypothesis.
* `Singularity.T1TameComponent.ConjugateApproximation`: Volume 9, Lemmas 4.5.8 and 4.5.11.
* `Singularity.T1TameComponent.SwapCoordinate`: Volume 9, Lemma 4.5.10, for `β_1 = 0`.

## What is not proved

* The hypotheses above are not proved here.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 3.55 (Proposition 3.55.3, Proposition 3.55.7, fact (M1)), Section 4.4 (Theorem 4.4.2, Theorem 4.4.4), Section 4.5 (Lemma 4.5.1, Lemmas 4.5.8, 4.5.10, 4.5.11, Proposition 4.5.12, Proposition 4.5.14, Lemma 4.5.18) Section 4.6 (Proposition 4.6.2, Lemma 4.6.12) and Section 5.7 (Theorem 5.7.9). Volume 5, Corollary 4.5.6.
-/

namespace Singularity

namespace T1Assembly

universe u

open T1DescentAssembly T1DefectStep T1TameComponent

/-! ### The hypotheses that hold for a prime `p` -/

section Prime

/-- **The henselian monomial base is algebraically maximal** (Volume 9, Section 3.55, fact (M1), and Volume 5, Corollary 4.5.6 of the handbook). For a prime `p`, the hypothesis `Singularity.T1Perturbation.MonomialBaseMaximal p r` holds. This is `Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting`. -/
theorem monomialBaseMaximal_holds (p r : ℕ) [Fact p.Prime] :
    T1Perturbation.MonomialBaseMaximal.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z hz hfree
  exact isAlgebraicallyMaximalIn_henselization_of_isT1Setting p hS hz hfree

/-- **Perturbation** (Volume 9, Lemma 4.5.18 of the handbook). For a prime `p`, the hypothesis `Perturbation p r` of the descent holds. -/
theorem perturbation_holds_of_prime (p r : ℕ) [Fact p.Prime] : Perturbation.{u} p r :=
  T1PerturbationSeparable.perturbation_of_two (T1HenselizationDense.henselizationDense_holds p r)
    (monomialBaseMaximal_holds p r)

/-- **Taylor points** (Volume 9, Lemma 4.6.12 of the handbook). For a prime `p`, the hypothesis `TaylorPoints p r` of the descent holds. -/
theorem taylorPoints_holds_of_prime (p r : ℕ) [Fact p.Prime] : TaylorPoints.{u} p r :=
  T1Perturbation.taylorPoints_holds (T1HenselizationDense.henselizationDense_holds p r)
    (monomialBaseMaximal_holds p r)

/-- **The tower of the chain** (Volume 9, Proposition 4.5.14 of the handbook). For a prime `p`, `Singularity.T1ChainTameDescent.ChainTower p r` holds. This is `Singularity.T1ChainTower.chainTower_holds` with `HenselizationDense`, proved in Lean as `Singularity.T1HenselizationDense.henselizationDense_holds`. There is no named hypothesis. -/
theorem chainTower_holds_of_prime (p r : ℕ) [Fact p.Prime] :
    T1ChainTameDescent.ChainTower.{u} p r :=
  T1ChainTower.chainTower_holds (T1HenselizationDense.henselizationDense_holds p r)

/-- **The chain** (Volume 9, Proposition 4.5.14, parts 2 and 3, of the handbook). For a prime `p`, `ChainExists p r` holds. This is `Singularity.T1ChainTower.chainExists_of_henselizationDense` with `Singularity.T1HenselizationDense.henselizationDense_holds`. There is no named hypothesis. -/
theorem chainExists_holds_of_prime (p r : ℕ) [Fact p.Prime] : ChainExists.{u} p r :=
  T1ChainTower.chainExists_of_henselizationDense (T1HenselizationDense.henselizationDense_holds p r)

/-- **The complete case** (Volume 9, Proposition 3.55.3, part 2, of the handbook). For a prime `p`, `CompleteCase p r` holds. This is `Singularity.completeCase_of_henselizationDense` with `Singularity.T1HenselizationDense.henselizationDense_holds`. There is no named hypothesis. -/
theorem completeCase_holds_of_prime (p r : ℕ) [Fact p.Prime] : CompleteCase.{u} p r :=
  completeCase_of_henselizationDense (T1HenselizationDense.henselizationDense_holds p r)

/-- **Perturbation, the separable case** (Volume 9, Lemma 4.5.18 of the handbook). For a prime `p`, `Singularity.T1Perturbation.PerturbationSeparable p r` holds. This is `Singularity.T1PerturbationSeparable.perturbationSeparable_holds` with `Singularity.T1HenselizationDense.henselizationDense_holds` and `monomialBaseMaximal_holds`. There is no named hypothesis. -/
theorem perturbationSeparable_holds_of_prime (p r : ℕ) [Fact p.Prime] :
    T1Perturbation.PerturbationSeparable.{u} p r :=
  T1PerturbationSeparable.perturbationSeparable_holds
    (T1HenselizationDense.henselizationDense_holds p r) (monomialBaseMaximal_holds p r)

end Prime

/-! ### The steps of the chain with no named hypothesis -/

section Chain

open IntermediateField T1RationalChart T1LocalUniformization T1ChainTameDescent

variable (p : ℕ) {r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

include p

/-- **The values of `K^h(y)` are monomials** (Volume 9, Lemma 4.5.4 and Lemma 4.5.5, part 1, of the handbook). This is `Singularity.T1ChainTameDescent.exists_valuation_eq_of_mem_sup` with `Singularity.T1HenselizationDense.henselizationDense_holds`. There is no named hypothesis. -/
theorem exists_valuation_eq_of_mem_sup_holds (hS : IsT1Setting r k K Ω V W) {x : Fin r → K}
    (hx : IsValueBasis V x) {n₀ : ℕ} (hn₀ : 0 < n₀) {y : Fin r → Ω}
    (hy : ∀ i, y i ^ n₀ = algebraMap K Ω (x i)) {u : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
      adjoin k (Set.range y)) (hu0 : u ≠ 0) :
    ∃ a : Fin r → ℤ, W.valuation u = W.valuation (laurentMonomial y a) :=
  exists_valuation_eq_of_mem_sup (T1HenselizationDense.henselizationDense_holds p r) hS hx hn₀
    hy hu hu0

/-- **The first coordinate of the chain** (Volume 9, Proposition 4.5.14, step (d) and part 3, of the handbook). This is `Singularity.T1ChainTameDescent.isCoordinate_initial` with `Singularity.T1HenselizationDense.henselizationDense_holds`. There is no named hypothesis. -/
theorem isCoordinate_initial_holds (hS : IsT1Setting r k K Ω V W) {x : Fin r → K}
    (hx : IsValueBasis V x) {t : K}
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x))
    (hdist : ∃ y : K, y ≠ 0 ∧ ∀ c ∈ adjoin k (Set.range x), V.valuation y ≤ V.valuation (t - c))
    {n₀ : ℕ} (hn₀ : 0 < n₀) {y : Fin r → Ω} (hy : ∀ i, y i ^ n₀ = algebraMap K Ω (x i)) :
    IsCoordinate k W y (henselization W.valuation
      ((adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) ⊔
        adjoin k (Set.range y)) (algebraMap K Ω t) :=
  isCoordinate_initial (T1HenselizationDense.henselizationDense_holds p r) hS hx hind hdist hn₀ hy

/-- **The coordinate of a component** (Volume 9, Proposition 4.6.2, Steps 4 and 5, and Proposition 4.6.4, parts 1 and 2, of the handbook). This is `Singularity.T1ChainTameDescent.isCoordinate_of_component` with `Singularity.T1HenselizationDense.henselizationDense_holds`. There is no named hypothesis. -/
theorem isCoordinate_of_component_holds (hS : IsT1Setting r k K Ω V W) {x : Fin r → K}
    (hx : IsValueBasis V x) {n₀ : ℕ} (hn₀ : 0 < n₀) {y : Fin r → Ω}
    (hy : ∀ i, y i ^ n₀ = algebraMap K Ω (x i)) {a : Fin r → ℕ} {s : Ω}
    (hs : s ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hT : IsCoordinate k W y (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
      adjoin k (Set.range y)) ((∏ i, y i ^ a i) * s)) :
    IsCoordinate k W (fun i => algebraMap K Ω (x i))
      (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) s :=
  isCoordinate_of_component (T1HenselizationDense.henselizationDense_holds p r) hS hx hn₀ hy hs hT

end Chain

/-! ### The remaining hypotheses -/

section Remaining

variable {p r : ℕ}

/-- **The eight hypotheses of the descent from four.** For a prime `p`, the four remaining hypotheses `DominanceAtValue`, `DominanceOffValue` (Volume 9, Theorem 4.4.4 in the two cases), `ConjugateApproximation` (Lemmas 4.5.8 and 4.5.11) and `SwapCoordinate` (Lemma 4.5.10) give `DescentHypotheses p r`. The other hypotheses of the descent are proved. -/
theorem descentHypotheses_of_remaining [Fact p.Prime] (hAt : DominanceAtValue.{u} p r)
    (hOff : DominanceOffValue.{u} p r) (hA : ConjugateApproximation.{u} p r)
    (hW : SwapCoordinate.{u} p r) : DescentHypotheses.{u} p r :=
  have hD := T1HenselizationDense.henselizationDense_holds.{u} p r
  have hP := perturbation_holds_of_prime.{u} p r
  { dense := hD
    pBasis := T1PBasisExists.pBasisExists_holds p r
    complete := completeCase_of_henselizationDense hD
    chain := T1ChainTower.chainExists_of_henselizationDense hD
    defect := defectStep_of_dominance hAt hOff
    tame := tameDescent_holds hD hA hW hP
    perturb := hP
    taylor := taylorPoints_holds_of_prime p r }

/-- **Target T1 from the four remaining hypotheses.** For a prime `p`, the hypotheses `DominanceAtValue`, `DominanceOffValue`, `ConjugateApproximation` and `SwapCoordinate` give the statement of Target T1 for the rational rank `r` (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`).

This is not a proof of Target T1. The four hypotheses are open. They are:

* `DominanceAtValue`: Volume 9, Theorem 4.4.4 of the handbook, in the case where the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` is the value of an element of `B`.
* `DominanceOffValue`: Volume 9, Theorem 4.4.4, in the other case.
* `ConjugateApproximation`: Volume 9, Lemmas 4.5.8 and 4.5.11.
* `SwapCoordinate`: Volume 9, Lemma 4.5.10.

All the other parts of the descent are proved. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_remaining [Fact p.Prime]
    (hAt : DominanceAtValue.{u} p r) (hOff : DominanceOffValue.{u} p r)
    (hA : ConjugateApproximation.{u} p r) (hW : SwapCoordinate.{u} p r) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  localUniformizationDefectOneFinitelyGenerated_of_hypotheses
    (descentHypotheses_of_remaining hAt hOff hA hW)

/-- **The remaining hypotheses for Target T1.** The four named hypotheses that are still open: `DominanceAtValue` and `DominanceOffValue` (Volume 9, Theorem 4.4.4 in the two cases), `ConjugateApproximation` (Lemmas 4.5.8 and 4.5.11) and `SwapCoordinate` (Lemma 4.5.10). None of them is proved. -/
structure T1Remaining (p r : ℕ) : Prop where
  /-- Theorem 4.4.4, when the greatest lower bound is a value of `B`. -/
  atValue : DominanceAtValue.{u} p r
  /-- Theorem 4.4.4, in the other case. -/
  offValue : DominanceOffValue.{u} p r
  /-- Lemmas 4.5.8 and 4.5.11. -/
  conjugate : ConjugateApproximation.{u} p r
  /-- Lemma 4.5.10. -/
  swap : SwapCoordinate.{u} p r

/-- **The descent from the remaining hypotheses.** For a prime `p`, `T1Remaining p r` gives `DescentHypotheses p r`. -/
theorem T1Remaining.descentHypotheses [Fact p.Prime] (h : T1Remaining.{u} p r) :
    DescentHypotheses.{u} p r :=
  descentHypotheses_of_remaining h.atValue h.offValue h.conjugate h.swap

/-- **Target T1 from the remaining hypotheses.** For a prime `p`, `T1Remaining p r` gives the statement of Target T1 for the rational rank `r`. This is not a proof of Target T1: the four hypotheses in `T1Remaining` are open. -/
theorem T1Remaining.localUniformizationDefectOneFinitelyGenerated [Fact p.Prime]
    (h : T1Remaining.{u} p r) : LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  localUniformizationDefectOneFinitelyGenerated_of_remaining h.atValue h.offValue h.conjugate
    h.swap

/-- **The eight hypotheses of the descent from the six open hypotheses.** For a prime `p`, `OddPartObstruction` (Volume 9, Theorem 5.7.9, Step 2), `CaseOneDichotomy` and `CaseTwoOffValue` (Theorem 4.4.4, Cases 1 and 2), `BaseAlgebraicallyMaximal` (Volume 5, Corollary 4.5.6), `ConjugateApproximation` (Lemmas 4.5.8 and 4.5.11) and `SwapCoordinate` (Lemma 4.5.10) give `DescentHypotheses p r`. -/
theorem descentHypotheses_of_open [Fact p.Prime]
    (hO : T1TieRootObstruction.OddPartObstruction.{u} p r)
    (h₁ : T1DominanceOffValue.CaseOneDichotomy.{u} p r)
    (h₂ : T1DominanceOffValue.CaseTwoOffValue.{u} p r)
    (hM : T1DominanceOffValue.BaseAlgebraicallyMaximal.{u} p r)
    (hA : ConjugateApproximation.{u} p r) (hW : SwapCoordinate.{u} p r) :
    DescentHypotheses.{u} p r :=
  descentHypotheses_of_remaining
    (T1TieRootObstruction.dominanceAtValue_of_oddPartObstruction hO)
    (T1DominanceOffValue.dominanceOffValue_of_cases hM h₁ h₂) hA hW

/-- **Target T1 from the six open hypotheses.** For a prime `p`, the hypotheses `OddPartObstruction`, `CaseOneDichotomy`, `CaseTwoOffValue`, `BaseAlgebraicallyMaximal`, `ConjugateApproximation` and `SwapCoordinate` give the statement of Target T1 for the rational rank `r` (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`).

This is not a proof of Target T1. The six hypotheses are open. They are:

* `OddPartObstruction`: Volume 9, Theorem 5.7.9 of the handbook, Step 2, over the base `B = k(z)^h`.
* `CaseOneDichotomy`: Volume 9, Theorem 4.4.4, the proof, Case 1 with Theorem 4.4.2.
* `CaseTwoOffValue`: Volume 9, Theorem 4.4.4, the proof, Case 2 with Sub-cases 2a and 2b.
* `BaseAlgebraicallyMaximal`: Volume 5, Corollary 4.5.6, for the henselian monomial base.
* `ConjugateApproximation`: Volume 9, Lemmas 4.5.8 and 4.5.11.
* `SwapCoordinate`: Volume 9, Lemma 4.5.10.

All the other parts of the descent are proved. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_open [Fact p.Prime]
    (hO : T1TieRootObstruction.OddPartObstruction.{u} p r)
    (h₁ : T1DominanceOffValue.CaseOneDichotomy.{u} p r)
    (h₂ : T1DominanceOffValue.CaseTwoOffValue.{u} p r)
    (hM : T1DominanceOffValue.BaseAlgebraicallyMaximal.{u} p r)
    (hA : ConjugateApproximation.{u} p r) (hW : SwapCoordinate.{u} p r) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  localUniformizationDefectOneFinitelyGenerated_of_hypotheses
    (descentHypotheses_of_open hO h₁ h₂ hM hA hW)

end Remaining

end T1Assembly

end Singularity
