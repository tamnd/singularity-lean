/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3TypeFourGenerator
import Singularity.Valuation.T3TameKummer
import Singularity.Valuation.T3Proof

/-!
# Target T3 with no named hypothesis

This file is the end of the Lean work on Target T3 (milestone S11, issue #673), boxes K3, K4, A4 and A4′ of the proof tree. It proves Target T3 (Volume 9 of the handbook, Theorem 7.1.3 and Section 7.14) with no named hypothesis.

Target T3 is the wild case of corank one. Let `k` be an algebraically closed field of characteristic `p`, let `K/k` be a function field of transcendence degree `r + 1`, and let `V` be a valuation of `K/k` of rank 1 with residue field `k` and rational rank `r`. Let no `r` elements of the value group be independent modulo `p`. Then `V` has local uniformization, and `K` has the property M for `V`. The Lean statements are `Singularity.LocalUniformizationWildCorankOne p r` and `Singularity.PropertyMWildCorankOne p r`.

## Main results

* `Singularity.T3Main.typeFourSplitStatement_holds`: Theorem C (Volume 9, Theorem 7.13.36), `T3TypeFourSplit.TypeFourSplitStatement p`, with both sentences of the conclusion, for each `p`.
* `Singularity.T3Main.temkinTypeFourSplit_holds`: the field form of the theorem of Temkin, `T3QuotedInputs.TemkinTypeFourSplit p` (Volume 9, Theorem 7.13.36, [Tem13, Theorem 3.2.3] in field form), for each `p`.
* `Singularity.T3Main.temkinSplitDiscOver_holds`: `T3QuotedInputs.TemkinSplitDiscOver p` (Volume 9, Theorem 7.4.13, [Tem13, Theorem 3.2.6] in field form), for each `p`.
* `Singularity.T3Main.t3Hypotheses_holds`: the four fields of `T3Assembly.T3Hypotheses p r`.
* `Singularity.T3Main.localUniformizationWildCorankOne_holds`: Target T3 for local uniformization.
* `Singularity.T3Main.propertyMWildCorankOne_holds`: Target T3 for the property M.
* `Singularity.T3Main.localUniformization_rankOne_holds` and `Singularity.T3Main.propertyM_rankOne_holds`: Target T2 and Target T3 together for the cell `(r, 1)` and a prime `p`, with no condition on `Γ/pΓ`.
* `Singularity.T3Main.hrWith_fieldFn_holds`: Theorem 7.4.19, the case `d = m + 1`, with no named hypothesis.
* `Singularity.T3Main.exists_isDenseCoordinates_holds`: Theorem 7.4.27, part 4, in a complete field, with no named hypothesis.
* `Singularity.T3Main.hasRationalHenselianSubfield_of_isAnalyticCompletion_holds`: HR in the case `d = r + 1` (Theorem 7.4.27, part 4), with no named hypothesis.
* `Singularity.T3Main.hasPropertyM_of_hasRationalHenselianSubfield_holds` and `Singularity.T3Main.hasLocalUniformization_of_hasRationalHenselianSubfield_holds`: HR gives M and local uniformization (Proposition 3.50.7), with no named hypothesis.
* `Singularity.T3Main.exists_free_basis_henselization_holds`, `Singularity.T3Main.hrWith_of_le_henselization_holds`, `Singularity.T3Main.hrWith_fieldFn_of_coordinate_holds`, `Singularity.T3Main.hrWith_of_condG_holds` and `Singularity.T3Main.exists_splitDisc_over_holds`: Lemma 7.4.17, the steps of Theorem 7.4.19, Proposition 7.4.25 and Proposition 7.4.15, with no named hypothesis.
* `Singularity.T3Main.exists_isDenseCoordinates_of_isClosed_holds`, `Singularity.T3Main.exists_isDenseCoordinates_closure_holds` and `Singularity.T3Main.exists_isDenseCoordinates_descent_holds`: Theorem 7.4.27, parts 2 and 4, with no named hypothesis.
* `Singularity.T3Main.hasRationalHenselianSubfield_of_not_isAnalyticCompletion_holds`: HR in the case `d ≤ r` (Theorem 7.3.12), with no named hypothesis.
* `Singularity.T3Main.hasRationalHenselianSubfield_stepFieldOver_holds`, `Singularity.T3Main.nonFGStepDownAbsStatement_holds` and `Singularity.T3Main.nonFGStepDownAbsProblem_holds`: HR for the step field and Part I of Theorem A11.1, with no named hypothesis.

## The proof

1. Theorem A (Volume 9, Theorem 7.13.29) is `T3TypeFourGenerator.typeFourGeneratorStatement_holds` (#1063, with #1060). It is the hypothesis `hA` of Theorem B.
2. `T3TameKummer.temkinTypeFourSplit_of_generator` (#1050) gives `TemkinTypeFourSplit p` from Theorem A. It uses Theorem 7.13.36 (`T3TypeFourSplit`, #1043), the hypotheses `htame` and `htype` (`T3TameClosureType`), and the hypotheses `hreg` and `hdesc` (`T3TameKummer`).
3. `T3TameKummer.temkinSplitDiscOver_of_generator` gives `TemkinSplitDiscOver p` in the same way.
4. `T3Proof.t3Hypotheses_of_typeFour`, `T3Proof.localUniformizationWildCorankOne_of_typeFour` and `T3Proof.propertyMWildCorankOne_of_typeFour` (#1039, #1042) give Target T3 from `TemkinTypeFourSplit p`. They use (UP_m) for each `m` (`T3StepByPthRootProof.stepByPthRootProblem_holds`, #1035).

All statements use one universe `u`, the universe of the fields `k`, `K` and `Ω`.

## The scope

* `#print axioms` of each theorem of this file shows only `propext`, `Classical.choice` and `Quot.sound`. There is no named hypothesis, no sorry and no new axiom.
* The definitions `TemkinTypeFourSplit` and `TemkinSplitDiscOver` in `T3QuotedInputs` keep their texts. Their docstrings point to the two theorems of this file that prove them.
* The Lean proof of (UP_m) follows the route of Section 7.12 of the handbook (Theorem 7.12.7), and the Lean proof of Theorem A follows Section 7.13 (the route C report). No outside expert has read these routes.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9: Problem 6.1.2, Proposition 3.50.7, Theorem 7.1.3, Theorem 7.4.13, Theorem 7.12.7, Theorem 7.13.29, Theorem 7.13.36 and Section 7.14.
* [Tem3] M. Temkin, Stable modification of relative curves, J. Algebraic Geom. 19 (2010), 603-677, arXiv:0707.3953, Theorem 6.3.1.
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013), Theorems 3.2.3 and 3.2.6.
-/

namespace Singularity

namespace T3Main

universe u

open T3QuotedInputs

/-- **The theorem of Temkin in field form** (Volume 9, Theorem 7.13.36 of the handbook, Theorem C of the route C report, and [Tem13, Theorem 3.2.3] in field form). The statement `TemkinTypeFourSplit p` holds for each `p`. This is `T3TameKummer.temkinTypeFourSplit_of_generator` with Theorem A (Theorem 7.13.29, `T3TypeFourGenerator.typeFourGeneratorStatement_holds`). -/
theorem temkinTypeFourSplit_holds (p : ℕ) : TemkinTypeFourSplit.{u} p :=
  T3TameKummer.temkinTypeFourSplit_of_generator
    (T3TypeFourGenerator.typeFourGeneratorStatement_holds p)

/-- **Theorem C** (Volume 9, Theorem 7.13.36 of the handbook, Theorem C of the route C report, and [Tem13, Theorem 3.2.3] in field form). The statement `T3TypeFourSplit.TypeFourSplitStatement p`, with both sentences of the conclusion, holds for each `p`. This is `T3TypeFourSplit.typeFourSplitStatement_of_parts` with the five parts of Theorem B proved: `T3TameKummer.kummerRegularStatement_holds`, `T3TypeFourGenerator.typeFourGeneratorStatement_holds`, `T3TameClosureType.tameClosedStatement_holds`, `T3TameClosureType.tameTypeFourStatement_holds` and `T3TameKummer.tameKummerDescentStatement_holds`. -/
theorem typeFourSplitStatement_holds (p : ℕ) : T3TypeFourSplit.TypeFourSplitStatement.{u} p :=
  T3TypeFourSplit.typeFourSplitStatement_of_parts (T3TameKummer.kummerRegularStatement_holds p)
    (T3TypeFourGenerator.typeFourGeneratorStatement_holds p)
    (T3TameClosureType.tameClosedStatement_holds p)
    (T3TameClosureType.tameTypeFourStatement_holds p)
    (T3TameKummer.tameKummerDescentStatement_holds p)

/-- **The split disc** (Volume 9, Theorem 7.4.13 and Theorem 7.4.47, part 2, of the handbook, and [Tem13, Theorem 3.2.6] in field form). The statement `TemkinSplitDiscOver p` holds for each `p`. This is `T3TameKummer.temkinSplitDiscOver_of_generator` with Theorem A. -/
theorem temkinSplitDiscOver_holds (p : ℕ) : TemkinSplitDiscOver.{u} p :=
  T3TameKummer.temkinSplitDiscOver_of_generator
    (T3TypeFourGenerator.typeFourGeneratorStatement_holds p)

/-- **The four fields of `T3Hypotheses`** (Volume 9, Theorems 7.5.30, 7.3.12, 7.4.27, part 4, and 7.4.47, and Problem 6.11.13 of the handbook). `T3Assembly.T3Hypotheses p r` holds for each `p` and `r`. -/
theorem t3Hypotheses_holds (p r : ℕ) : T3Assembly.T3Hypotheses.{u} p r :=
  T3Proof.t3Hypotheses_of_typeFour (temkinTypeFourSplit_holds p)

/-- **Target T3 for local uniformization** (Volume 9, Theorem 7.1.3, Problem 6.1.2, Proposition 3.50.7 and Lemma 3.45.6 of the handbook). `LocalUniformizationWildCorankOne p r` holds for each `p` and `r`, with no named hypothesis. -/
theorem localUniformizationWildCorankOne_holds (p r : ℕ) :
    LocalUniformizationWildCorankOne.{u} p r :=
  T3Proof.localUniformizationWildCorankOne_of_typeFour (temkinTypeFourSplit_holds p)

/-- **Target T3 for the property M** (Volume 9, Theorem 7.1.3, Problem 6.1.2 and Proposition 3.50.7 of the handbook). `PropertyMWildCorankOne p r` holds for each `p` and `r`, with no named hypothesis. -/
theorem propertyMWildCorankOne_holds (p r : ℕ) : PropertyMWildCorankOne.{u} p r :=
  T3Proof.propertyMWildCorankOne_of_typeFour (temkinTypeFourSplit_holds p)

/-- **Local uniformization for the cell `(r, 1)`** (Volume 9, Theorem 5.1.1 and Problem 6.1.2 of the handbook). Let `p` be a prime. Each valuation of rank 1 with residue field `k` and rational rank `r`, of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`, has local uniformization. There is no condition on `Γ/pΓ`, so this joins Target T2 and Target T3. -/
theorem localUniformization_rankOne_holds (p r : ℕ) [Fact p.Prime] :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
            rationalRank V = r → HasLocalUniformization k V :=
  T3Proof.localUniformization_rankOne_of_typeFour p r (temkinTypeFourSplit_holds p)

/-- **The property M for the cell `(r, 1)`** (Volume 9, Theorem 5.1.1 and Problem 6.1.2 of the handbook). Let `p` be a prime. Each valuation of rank 1 with residue field `k` and rational rank `r`, of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`, has the property M. There is no condition on `Γ/pΓ`, so this joins Target T2 and Target T3. -/
theorem propertyM_rankOne_holds (p r : ℕ) [Fact p.Prime] :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
            rationalRank V = r → HasPropertyM k V :=
  T3Proof.propertyM_rankOne_of_typeFour p r (temkinTypeFourSplit_holds p)

end T3Main

namespace T3Main

open scoped NNReal

open IntermediateField

open T1DescentAssembly T2Assembly T3Assembly T3QuotedInputs T3CompletionDegree T3ClosurePDegree
  T3PDegreeAtMostM T3StepUpLink T3InseparableBase T3SeparableTower T3FrobeniusLink T3BaseChangeHR
  T3BaseChangeSplit T3HRCriterionSplit

universe u

section Field

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

/-- **Theorem 7.4.19, the case `d = m + 1`, with no named hypothesis** (Volume 9 of the handbook, which is Theorem 6.9.9). This is `T3RankOneDefectless.hrWith_fieldFn_of_temkinOver_holds` with the corrected theorem of Temkin `temkinSplitDiscOver_holds`. Let `F` be finitely generated over `k` with `d = m + 1`, let `x ∈ F^m` be nonzero with values that are linearly independent over `ℚ`, let `F` be separable over `k(x, t)`, and let each value of `F` have a power in the values of `K = k(x)`. Then there is `n₀` such that for each `n ≥ n₀` and each `u` with `u_i ^ p ^ n = x_i` there are `y ∈ F_n^m` and `T' ∈ F_n` such that HR(`F_n`) holds with `(y, T')` and HR(`E_n`) holds with `(y ^ p ^ n, T' ^ p ^ n)`. -/
theorem hrWith_fieldFn_holds (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG) {x : Fin m → Ω} (hxF : ∀ i, x i ∈ F)
    (hx0 : ∀ i, x i ≠ 0) (hx : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring x)
    {t : Ω} (htF : t ∈ F) (hind : AlgebraicIndependent k (pairFamily x t))
    (hsep : ∀ z ∈ F, IsSeparable (adjoin k (insert t (Set.range x))) z)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ genField k x,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ N) =
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b)
    (hd : T3CompletionDegree.pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u : Fin m → Ω, (∀ i, u i ^ p ^ n = x i) →
      ∃ (y : Fin m → Ω) (T' : Ω),
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
          (fun i => y i ^ p ^ n) (T' ^ p ^ n) :=
  T3RankOneDefectless.hrWith_fieldFn_of_temkinOver_holds (temkinSplitDiscOver_holds p) hm hk hres
    hFfg hxF hx0 hx htF hind hsep htor hd

/-- **Theorem 7.4.27, part 4, in a complete field, with no named hypothesis** (Volume 9 of the handbook, which is Theorem 6.11.10, part 4, with Theorem 7.4.19). This is `T3HRLargeProof.exists_isDenseCoordinates_of_temkin_rankOne` with `temkinSplitDiscOver_holds`, `T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds` and (UP`_m`) (`T3StepByPthRootProof.stepByPthRootProblem_holds`). Let the values of `k` be `1`, let `k` be the residue field of `Ω`, and let no `m + 1` nonzero elements of `Ω` have free values. Let `φ : K → Ω` be a map of fields whose image `F` contains `k` and is finitely generated over `k`, with `[F̂ : F̂^p] = p ^ (m + 1)`, and let `(z, t)` generate `K` over `K^p` with the conditions of Theorem 7.4.19 on `(φ (z), φ (t))`. Then the closure of `F` has a rational coordinate system. -/
theorem exists_isDenseCoordinates_holds {K : Type*} [Field K] [CharP K p] (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (c : Ω) = 1)
    (hres : ∀ a : Ω, Valued.v a = 1 → ∃ c : k, Valued.v (a - c) < 1)
    (hrank : ∀ e : Fin (m + 1) → Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (m + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1)
    (φ : K →+* Ω) {F : IntermediateField k Ω} (hF : F.toSubfield = φ.fieldRange) (hFfg : F.FG)
    {z : Fin m → K} {t : K}
    (hgen : Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range z)) = ⊤)
    (hK : T3CompletionDegree.pDegree K p = p ^ (m + 1)) (hz0 : ∀ i, z i ≠ 0)
    (hfree : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring fun i => φ (z i))
    (hind : AlgebraicIndependent k (pairFamily (fun i => φ (z i)) (φ t)))
    (hsep : ∀ a ∈ F, IsSeparable (adjoin k (insert (φ t) (Set.range fun i => φ (z i)))) a)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ genField k (fun i => φ (z i)),
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ N) =
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b)
    (hd : T3CompletionDegree.pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ ζ : Fin (m + 1) → Ω, IsDenseCoordinates k φ.fieldRange.topologicalClosure ζ :=
  T3HRLargeProof.exists_isDenseCoordinates_of_temkin_rankOne (temkinSplitDiscOver_holds p)
    T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds
    (T3StepByPthRootProof.stepByPthRootProblem_holds p m) hm hk hres hrank φ hF hFfg hgen hK hz0
    hfree hind hsep htor hd

end Field

section HR

open T3HRSmall

variable {p r : ℕ} [hp : Fact p.Prime] {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- **HR in the case `d = r + 1`, with no named hypothesis** (Volume 9, Theorem 7.4.27, part 4, of the handbook, which is Theorem 6.11.10, part 4, with Theorem 7.4.19 and Lemma 7.2.3). This is `T3HRLargeProof.hasRationalHenselianSubfield_of_isAnalyticCompletion_rankOne` with `temkinSplitDiscOver_holds`, `T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds` and (UP`_r`) (`T3StepByPthRootProof.stepByPthRootProblem_holds`). -/
theorem hasRationalHenselianSubfield_of_isAnalyticCompletion_holds (hr : 0 < r)
    (hS : IsT2Setting r k K Ω V W) (hL : IsAnalyticCompletion p r V) :
    HasRationalHenselianSubfield r k K V W :=
  T3HRLargeProof.hasRationalHenselianSubfield_of_isAnalyticCompletion_rankOne
    (temkinSplitDiscOver_holds p) T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds
    (T3StepByPthRootProof.stepByPthRootProblem_holds p r) hr hS hL

end HR

section HRM

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

/-- **HR gives M, with no named hypothesis** (Volume 9, Proposition 3.50.7 of the handbook, the step from part 3 to part 1, which is Theorem 7.5.36). Let `p` be a prime. In the setting of Target T2, let the value group of `V` not be finitely generated, and let HR(`K`) hold. Then `K` has the property M for `V`. This is `T3Assembly.hasPropertyM_of_hasRationalHenselianSubfield` with Theorem 7.5.30 (`T3RankOneDefectless.rationalM_holds`). -/
theorem hasPropertyM_of_hasRationalHenselianSubfield_holds (hp : p.Prime)
    (hS : IsT2Setting r k K Ω V W) (hfin : ¬ Module.Finite ℤ (Additive V.ValueGroupˣ))
    (hHR : HasRationalHenselianSubfield r k K V W) : HasPropertyM k V :=
  T3Assembly.hasPropertyM_of_hasRationalHenselianSubfield T3RankOneDefectless.rationalM_holds hp hS
    hfin hHR

/-- **HR gives local uniformization, with no named hypothesis** (Volume 9, Proposition 3.50.7 and Lemma 3.45.6 of the handbook). Let `p` be a prime. In the setting of Target T2, let the value group of `V` not be finitely generated, and let HR(`K`) hold. Then `V` has local uniformization. This is `T3Assembly.hasLocalUniformization_of_hasRationalHenselianSubfield` with Theorem 7.5.30 (`T3RankOneDefectless.rationalM_holds`). -/
theorem hasLocalUniformization_of_hasRationalHenselianSubfield_holds (hp : p.Prime)
    (hS : IsT2Setting r k K Ω V W) (hfin : ¬ Module.Finite ℤ (Additive V.ValueGroupˣ))
    (hHR : HasRationalHenselianSubfield r k K V W) : HasLocalUniformization k V :=
  T3Assembly.hasLocalUniformization_of_hasRationalHenselianSubfield
    T3RankOneDefectless.rationalM_holds hp hS hfin hHR

end HRM

section Steps

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

include hp in
/-- **The perturbation step for HR(`L`) and HR(`φ_n(L)`), with no named hypothesis** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, the case `d = m + 1` after Proposition 7.4.18). This is `T3BaseChangeHR.hrWith_of_le_henselization` with the perturbation of generators (Theorem 3.52.6) discharged by `T3PerturbGenerators.perturbationOfGenerators_holds`. -/
theorem hrWith_of_le_henselization_holds
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    {L : IntermediateField k Ω} (hLv : ∃ a ∈ L, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    (hd : T3CompletionDegree.pDegree L.toSubfield.topologicalClosure p = p ^ (m + 1)) {T' : Ω}
    (hT' : T' ∈ L)
    {y : Fin m → Ω} (hyL : ∀ i, y i ∈ henselization (Valued.v : Valuation Ω ℝ≥0) L)
    (hy0 : ∀ i, y i ≠ 0) (hy : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring y)
    (hind : AlgebraicIndependent k (Fin.cons T' y : Fin (m + 1) → Ω))
    (hLH : L ≤ henselization (Valued.v : Valuation Ω ℝ≥0) (adjoin k (insert T' (Set.range y))))
    (n : ℕ) :
    ∃ y' : Fin m → Ω, (∀ i, y' i ∈ L) ∧
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring L.toSubfield y' T' ∧
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (L.toSubfield.map (iterateFrobenius Ω p n)) (fun i => y' i ^ p ^ n) (T' ^ p ^ n) :=
  T3BaseChangeHR.hrWith_of_le_henselization T3PerturbGenerators.perturbationOfGenerators_holds hW
    hm hLv hd hT' hyL hy0 hy hind hLH n

include hp in
/-- **HR(`F_n`) and HR(`E_n`) from a coordinate, with no named hypothesis** (Volume 9, Proposition 7.4.18 and Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, the case `d = m + 1` from the data of Proposition 7.4.15). This is `T3BaseChangeHR.hrWith_fieldFn_of_coordinate_rankOne` with the theorem of Knaf and Kuhlmann in rank one (`T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds`) and the perturbation of generators (`T3PerturbGenerators.perturbationOfGenerators_holds`). -/
theorem hrWith_fieldFn_of_coordinate_holds
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG) {x : Fin m → Ω} (hxF : ∀ i, x i ∈ F)
    (hx0 : ∀ i, x i ≠ 0) (hx : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring x)
    {t : Ω} (htF : t ∈ F) (hind : AlgebraicIndependent k (pairFamily x t))
    (hsep : ∀ z ∈ F, IsSeparable (adjoin k (insert t (Set.range x))) z)
    (hd : T3CompletionDegree.pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) (n : ℕ)
    {u : Fin m → Ω} (hu : ∀ i, u i ^ p ^ n = x i) {Kc l : Subfield Ω}
    (hKc : (Kc : Set Ω) = closure (adjoin k (Set.range u) : Set Ω)) {b : Ω}
    (hb : IsSeparable Kc b) (hl : (l : Set Ω) = (Kc⟮b⟯ : Set Ω)) {T : Ω} {ρ : ℝ≥0}
    (hρ0 : 0 < ρ) (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hlT : closure (l⟮T⟯ : Set Ω) = closure (fieldFn k F u : Set Ω))
    {B : IntermediateField k Ω} (hFB : F ≤ B) (hBF : B ≤ fieldFn k F u)
    (hTB : T ∈ closure (B : Set Ω)) :
    ∃ y : Fin m → Ω, ∃ T' ∈ B,
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
        (fun i => y i ^ p ^ n) (T' ^ p ^ n) :=
  T3BaseChangeHR.hrWith_fieldFn_of_coordinate_rankOne
    T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds
    T3PerturbGenerators.perturbationOfGenerators_holds hW hm hk hres hFfg hxF hx0 hx htF hind
    hsep hd n hu hKc hb hl hρ0 hρ hlT hFB hBF hTB

include hp in
/-- **Statement 2 gives statement 1, with no named hypothesis** (Volume 9, Proposition 7.4.25 of the handbook, which is Proposition 6.9.14). This is `T3HRCriterionSplit.hrWith_of_condG_rankOne` with the theorem of Knaf and Kuhlmann in rank one (`T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds`) and the perturbation of generators (`T3PerturbGenerators.perturbationOfGenerators_holds`). -/
theorem hrWith_of_condG_holds
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG)
    (hd : T3CompletionDegree.pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1))
    {x : Fin m → Ω} {t : Ω} (hx : T3HRCriterionSplit.IsAdmissible k F x t) {n : ℕ} (hG : T3HRCriterionSplit.CondG p F x n) :
    ∃ y : Fin m → Ω, ∃ T' ∈ F,
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring F.toSubfield y T' :=
  T3HRCriterionSplit.hrWith_of_condG_rankOne
    T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds
    T3PerturbGenerators.perturbationOfGenerators_holds hW hm hk hres hFfg hd hx hG

end Steps

section Descent

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [CompleteSpace Ω] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ} {K : Type*} [Field K] [CharP K p]

/-- **The descent in the tower `E_n`, with no named hypothesis** (Volume 9, Theorem 7.4.27, part 4, of the handbook, the induction step, with Lemma 7.4.21 and Lemma 7.4.12, part 4). This is `T3HRLargeProof.exists_isDenseCoordinates_descent` with (UP`_m`) discharged by `T3StepByPthRootProof.stepByPthRootProblem_holds`. -/
theorem exists_isDenseCoordinates_descent_holds (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (c : Ω) = 1)
    (hres : ∀ a : Ω, Valued.v a = 1 → ∃ c : k, Valued.v (a - c) < 1)
    (hrank : ∀ e : Fin (m + 1) → Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (m + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1)
    (φ : K →+* Ω) (hkφ : k ≤ φ.fieldRange) {z : Fin m → K} {t : K}
    (hgen : Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range z)) = ⊤)
    (hK : T3CompletionDegree.pDegree K p = p ^ (m + 1))
    (hzv : Valued.v (φ (z ⟨0, hm⟩)) ≠ 0 ∧ Valued.v (φ (z ⟨0, hm⟩)) ≠ 1)
    (hd : ∀ j, T3CompletionDegree.pDegree ((towerField p z j).map φ).topologicalClosure p =
      p ^ (m + 1)) (N : ℕ)
    {ζ : Fin (m + 1) → Ω}
    (hζ : IsDenseCoordinates k ((towerField p z N).map φ).topologicalClosure ζ) :
    ∃ ζ' : Fin (m + 1) → Ω, IsDenseCoordinates k φ.fieldRange.topologicalClosure ζ' :=
  T3HRLargeProof.exists_isDenseCoordinates_descent
    (T3StepByPthRootProof.stepByPthRootProblem_holds p m) hm hk hres hrank φ hkφ hgen hK hzv hd N
    hζ

end Descent

section StepUp

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

/-- **The step by a `p`-th root for a closed field, with no named hypothesis** (Volume 9, Theorem 7.4.27, part 2, of the handbook, for `C = L̂`). This is `T3StepUpLink.exists_isDenseCoordinates_of_isClosed` with (UP`_m`) discharged by `T3StepByPthRootProof.stepByPthRootProblem_holds`. -/
theorem exists_isDenseCoordinates_of_isClosed_holds (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (c : Ω) = 1)
    (hres : ∀ a : Ω, Valued.v a = 1 → ∃ c : k, Valued.v (a - c) < 1)
    (hrank : ∀ e : Fin (m + 1) → Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (m + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1)
    {C : Subfield Ω} (hCc : IsClosed (C : Set Ω)) (hkC : k ≤ C)
    (hC : T3CompletionDegree.pDegree C p = p ^ (m + 1))
    {ζ : Fin (m + 1) → Ω} (hζ : IsDenseCoordinates k C ζ) {g : Ω} (hg : g ∈ C)
    (hgp : ∀ b ∈ C, b ^ p ≠ g) :
    ∃ ζ' : Fin (m + 1) → Ω,
      IsDenseCoordinates k (Subfield.closure (insert g (C.map (frobenius Ω p) : Set Ω))) ζ' :=
  T3StepUpLink.exists_isDenseCoordinates_of_isClosed
    (T3StepByPthRootProof.stepByPthRootProblem_holds p m) hm hk hres hrank hCc hkC hC hζ hg hgp

/-- **Theorem 7.4.27, part 2, with no named hypothesis** (Volume 9 of the handbook, in the form with the Frobenius map). This is `T3StepUpLink.exists_isDenseCoordinates_closure` with (UP`_m`) discharged by `T3StepByPthRootProof.stepByPthRootProblem_holds`. -/
theorem exists_isDenseCoordinates_closure_holds (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (c : Ω) = 1)
    (hres : ∀ a : Ω, Valued.v a = 1 → ∃ c : k, Valued.v (a - c) < 1)
    (hrank : ∀ e : Fin (m + 1) → Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (m + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1)
    {L : Subfield Ω} (hkL : k ≤ L) (hLv : ∃ a ∈ L, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    (hL : T3CompletionDegree.pDegree L p = p ^ (m + 1))
    (hd : T3CompletionDegree.pDegree L.topologicalClosure p = p ^ (m + 1))
    {ζ : Fin (m + 1) → Ω} (hζ : IsDenseCoordinates k L.topologicalClosure ζ) {g : Ω}
    (hg : g ∈ L) (hgp : ∀ b ∈ L, b ^ p ≠ g) :
    ∃ ζ' : Fin (m + 1) → Ω, IsDenseCoordinates k
      (Subfield.closure (insert g (L.map (frobenius Ω p) : Set Ω))).topologicalClosure ζ' :=
  T3StepUpLink.exists_isDenseCoordinates_closure
    (T3StepByPthRootProof.stepByPthRootProblem_holds p m) hm hk hres hrank hkL hLv hL hd hζ hg hgp

end StepUp

section Abhyankar

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ} {u : Fin m → Ω}

/-- **Abhyankar subfields in rank one, with no named hypothesis** (Volume 9, Lemma 7.4.17 of the handbook, which is Lemma 6.9.7). This is `T3AbhyankarSubfield.exists_free_basis_henselization_rankOne` with the theorem of Knaf and Kuhlmann in rank one discharged by `T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds`. -/
theorem exists_free_basis_henselization_holds [IsAlgClosed k] [IsAlgClosed Ω]
    (W : ValuationSubring Ω) [MulArchimedean W.ValueGroupˣ]
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) {x : Fin m → Ω}
    (hx0 : ∀ i, x i ≠ 0) (hx : HasFreeValues W x) {p : ℕ} (hp : p ≠ 0) (n : ℕ)
    (hu : ∀ i, u i ^ p ^ n = x i) (l₀ : IntermediateField (adjoin k (Set.range u)) Ω)
    [FiniteDimensional (adjoin k (Set.range u)) l₀] :
    ∃ y : Fin m → Ω, (∀ i, y i ∈ l₀) ∧ AlgebraicIndependent k y ∧ (∀ i, y i ≠ 0) ∧
      HasFreeValues W y ∧ ∀ a ∈ l₀, a ∈ henselization W.valuation (adjoin k (Set.range y)) :=
  T3AbhyankarSubfield.exists_free_basis_henselization_rankOne
    T3RankOneDefectless.knafKuhlmannTrivialBaseRankOne_holds W hk hres hx0 hx hp n hu l₀

end Abhyankar

section SplitDisc

open T3SplitDisc

/-- **The split disc over `k`, with no named hypothesis** (Volume 9, Proposition 7.4.15 of the handbook, which is Proposition 6.9.5). This is `T3SplitDisc.exists_splitDisc_over` with the corrected theorem of Temkin discharged by `temkinSplitDiscOver_holds`. -/
theorem exists_splitDisc_over_holds {p : ℕ} (hp : p.Prime)
    {k Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [ExpChar Ω p]
    [Algebra k Ω]
    (W : ValuationSubring Ω) (hW : ringKrullDim W = 1) (hc : IsSeqComplete W)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1)
    {K Kc Fc : Subfield Ω} {F : IntermediateField K Ω} {t : Ω}
    (hkK : ∀ c : k, algebraMap k Ω c ∈ K)
    (hKKc : K ≤ Kc) (hKcFc : Kc ≤ Fc) (hFFc : ∀ a ∈ F, a ∈ Fc)
    (hKd : ∀ y ∈ Kc, IsLimit W K y) (hFd : ∀ y ∈ Fc, IsLimit W F y)
    (hKcl : IsClosedField W Kc) (hFcl : IsClosedField W Fc)
    (hFfg : F.FG) (htF : t ∈ F) (ht : Transcendental K t) (hsep : ∀ a ∈ F, IsSeparable K⟮t⟯ a)
    (htor : ∀ a ∈ Fc, a ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ b ∈ Kc, W.valuation (a ^ n) = W.valuation b)
    (hFC : ∃ a ∈ F, ¬ IsLimit W {z | IsAlgebraic K z} a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (B : Finset Ω) (T : Ω),
      (∀ b ∈ B, b ∈ hatF Fc Kc p n ∧ IsSeparable (hatK Kc p n) b) ∧
      Subfield.closure ((hatK Kc p n : Set Ω) ∪ B) ≤ hatF Fc Kc p n ∧
      T ∈ hatF Fc Kc p n ∧
      (∀ y ∈ hatF Fc Kc p n,
        IsLimit W (Subfield.closure (insert T ((hatK Kc p n : Set Ω) ∪ B))) y) ∧
      Transcendental (Subfield.closure ((hatK Kc p n : Set Ω) ∪ B)) T ∧
      ¬ IsLimit W {z | IsAlgebraic (Subfield.closure ((hatK Kc p n : Set Ω) ∪ B)) z} T :=
  T3SplitDisc.exists_splitDisc_over (temkinSplitDiscOver_holds p) hp W hW hc hk hres hkK hKKc
    hKcFc hFFc hKd hFd hKcl hFcl hFfg htF ht hsep htor hFC

end SplitDisc

section Small

open T3HRSmall

variable {p r : ℕ} [hp : Fact p.Prime] {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- **HR in the case `d ≤ r`, with no named hypothesis** (Volume 9, Theorem 7.3.12 of the handbook, which is Theorem 6.8.3, with Lemma 7.2.3 and fact (F6) of Section 7.2). This is `T3HRSmall.hasRationalHenselianSubfield_of_not_isAnalyticCompletion` with fact (F6) discharged by `T3CompletionRegime.completionIsAlgClosed`. -/
theorem hasRationalHenselianSubfield_of_not_isAnalyticCompletion_holds
    (hS : IsT2Setting r k K Ω V W) (hnot : ¬ IsAnalyticCompletion p r V) :
    HasRationalHenselianSubfield r k K V W :=
  T3HRSmall.hasRationalHenselianSubfield_of_not_isAnalyticCompletion
    T3CompletionRegime.completionIsAlgClosed hS hnot

end Small

section NonFG

open T3RationalComplete T3StepFieldOver T3CoordinateStep

variable {p m : ℕ} {k G Ω : Type u} [Field k] [Field G] [Algebra k G] {v : Valuation G ℝ≥0}
  {ζ : Fin (m + 1) → G} {w : Fin (m + 1) → G} {j : Fin (m + 1)}

/-- **HR for the step field of `k(ζ)`, with no named hypothesis** (Volume 9, Theorem 6.7.4 in Setting RF, with Lemma 7.4.10, part 1, and links L2 to L8 of the research note A11). This is `T3CoordinateStep.hasRationalHenselianSubfield_stepFieldOver` with Lemma 7.5.21 discharged by `T3RankOneDefectless.limitStepFactsRF_holds`. -/
theorem hasRationalHenselianSubfield_stepFieldOver_holds [hp : Fact p.Prime] [IsAlgClosed k]
    [CharP k p]
    (hG : IsRationalCompleteField k v m) (hζ : IsRationalCoordinateSystem k v ⊤ ζ)
    (hnfg : ¬ (v : G →*₀ ℝ≥0).valueGroup.FG) [CharP G p] (hw : IsPBasisFamily p w)
    (hwζ : ∀ i ≠ j, w i ∈ Algebra.adjoin k (Set.range ζ))
    [DecidableEq (adjoin k (Set.range ζ))] {V : ValuationSubring (adjoin k (Set.range ζ))}
    (hVK : (v.comap (algebraMap (adjoin k (Set.range ζ)) G)).IsEquiv V.valuation) [Field Ω]
    [IsAlgClosed Ω] [Algebra (adjoin k (Set.range ζ)) Ω] [Algebra k Ω]
    [IsScalarTower k (adjoin k (Set.range ζ)) Ω] {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap (adjoin k (Set.range ζ)) Ω) = V) :
    HasRationalHenselianSubfield m k (stepFieldOver k p (stepCoord hwζ))
      (V.comap (algebraMap (stepFieldOver k p (stepCoord hwζ)) (adjoin k (Set.range ζ)))) W :=
  T3CoordinateStep.hasRationalHenselianSubfield_stepFieldOver
    T3RankOneDefectless.limitStepFactsRF_holds hG hζ hnfg hw hwζ hVK hW

/-- **Part I of Theorem A11.1 for one valued field, with no named hypothesis** (the research notes on Target T3, A11, Theorem A11.1, Part I). Let `k` be an algebraically closed field of characteristic `p` and let `G` be a valued field over `k`. Let `E` be an intermediate field with `G^p ⊆ E` and `[G : E] = p`. If `G` is a rational complete field of rational rank `m` in the analytic regime and the value group of `G` is not finitely generated, then `E` is a rational complete field of rational rank `m`. This is `T3NonFGAssembly.nonFGStepDownAbsStatement_holds` with Lemma 7.5.21 discharged by `T3RankOneDefectless.limitStepFactsRF_holds`. -/
theorem nonFGStepDownAbsStatement_holds (hp : p.Prime)
    {k G : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field G] [Algebra k G]
    [Valued G ℝ≥0] : NonFGStepDownAbsStatement k G p m :=
  T3NonFGAssembly.nonFGStepDownAbsStatement_holds T3RankOneDefectless.limitStepFactsRF_holds hp

/-- **Part I of Theorem A11.1 for each valued field, with no named hypothesis.** This is `T3NonFGAssembly.nonFGStepDownAbsProblem_holds` with Lemma 7.5.21 discharged by `T3RankOneDefectless.limitStepFactsRF_holds`. -/
theorem nonFGStepDownAbsProblem_holds (p m : ℕ) : NonFGStepDownAbsProblem.{u} p m :=
  T3NonFGAssembly.nonFGStepDownAbsProblem_holds T3RankOneDefectless.limitStepFactsRF_holds p

end NonFG

end T3Main

end Singularity
