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

end T3Main

end Singularity
