/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Transfer
import Singularity.Valuation.T1EtaleLift
import Singularity.Valuation.StepByPthRoot

/-!
# The assembly of Target T3 from named hypotheses

This file is Level 0 of the Lean work on Target T3 (milestone S11, issue #673). Target T3 is the wild case of corank one. Let `k` be an algebraically closed field of characteristic `p`, let `K/k` be a function field of transcendence degree `r + 1`, and let `V` be a valuation of `K/k` of rank 1 with residue field `k` and rational rank `r`. Let no `r` elements of the value group be independent modulo `p`, that is `dim_{F_p} Γ/pΓ < r`. Then `K` has the property M for `V`, and `V` has local uniformization. The Lean statements are `Singularity.PropertyMWildCorankOne p r` and `Singularity.LocalUniformizationWildCorankOne p r` in `Singularity/Valuation/TameCorankOne.lean`.

The file proves the two statements from the four named hypotheses of `T3Hypotheses`. The reduction is fully proved. This file does not prove the hypotheses. `Singularity.T3Main.t3Hypotheses_holds` proves them (#1065), so `Singularity.T3Main` proves Target T3 with no named hypothesis.

## Main definitions

* `HasRationalHenselianSubfield`: the condition HR(`K`) of Volume 9, Proposition 3.50.7, part 3. There are `x_1, ..., x_r, t ∈ K` such that the values of the `x_i` are linearly independent and `K ⊆ k(x, t)^h`.
* `IsAnalyticCompletion`: the completion of `K` has the `p`-degree `p ^ (r + 1)`, that is `d = r + 1` in the notation of Lemma 6.1.3.
* `RationalM`, `HRSmall`, `HRLarge`, `HRLargeOfStep`, `HRWild`: the statements that the hypotheses use.
* `T3Hypotheses`: the four named hypotheses.

## Main results

* `propertyMWildCorankOne_of_hypotheses`: `T3Hypotheses p r` gives `Singularity.PropertyMWildCorankOne p r`.
* `localUniformizationWildCorankOne_of_hypotheses`: `T3Hypotheses p r` gives `Singularity.LocalUniformizationWildCorankOne p r`.
* `hasPropertyM_of_le_henselization` and `hasLocalUniformization_of_le_henselization`: if `K ⊆ k(x, t)^h`, then M and local uniformization go up from `k(x, t)` to `K` (items B1.1 to B1.3 of #673).
* `hasPropertyM_of_hasRationalHenselianSubfield`: HR(`K`) gives M(`K`) in the wild case, from `RationalM` (Proposition 3.50.7, the step from part 3 to part 1).
* `prime_of_wild`: in the wild case the characteristic `p` is a prime.
* `propertyMWildCorankOne_of_hrWild` and `localUniformizationWildCorankOne_of_hrWild`: `RationalM` and HR for each field of the wild case give the two statements.
* `localUniformization_of_pDegree_le`: the case `d ≤ r`, with no hypothesis on (UP). Here `RationalM` and `HRSmall` give M and local uniformization.
* `localUniformization_of_tame_of_hypotheses`, `localUniformization_of_t2Hypotheses_of_t3Hypotheses` and `propertyM_of_t2Hypotheses_of_t3Hypotheses`: Target T2 and Target T3 together give the cell `(r, 1)` for the residue field `k`.

## The proof

Let `Ω` be an algebraic closure of `K`, and let `W` be an extension of `V` to `Ω`.

1. **The value group.** In the wild case the value group is not finitely generated. If it were, it would be isomorphic to `ℤ ^ r`, and the images of the standard basis vectors would be independent modulo `p` (`not_finite_of_wild`). Also `p` is a prime, because in characteristic 0 there are `r` values that are linearly independent over `ℤ` (`prime_of_wild`).
2. **HR.** If the completion of `K` has the `p`-degree `p ^ (r + 1)` (`IsAnalyticCompletion`), then `HRLargeOfStep` and (UP) give HR(`K`). Otherwise `HRSmall` gives HR(`K`). So there are `x` and `t` with `K ⊆ E^h` for `E = k(x, t)`.
3. **The field `E`.** The theorem `Singularity.T2Assembly.finite_separable_dense_of_le_henselization` shows that `K/E` is finite and separable, and that `E` is dense in `K`. The density of `E` in `E^h` is `Singularity.T2Assembly.exists_valuation_sub_lt` (Lemma 4.5.1).
4. **M(`E`).** The field `E` is in Setting RF (Section 3.46, Definition 7.5.9), in case (a), so `RationalM` (Theorem 7.5.30) gives M(`E`).
5. **The transfer.** The transfer of the property M along a dense finite separable extension (`Singularity.T2Transfer.hasPropertyM_of_denseSubfield`, Theorem 5.10.3, which is Lemma 3.45.8 in this case) gives M(`K`).
6. **Local uniformization.** M(`K`) gives local uniformization (`Singularity.hasLocalUniformization_of_hasPropertyM`, Lemma 3.45.6). The file also has the direct route for local uniformization of item B1.2 of #673: local uniformization of `E` goes up to `K` by the étale lift `Singularity.T1EtaleLift.hasLocalUniformization_of_denseSubfield`.

Steps 1, 3, 5 and 6 are proved in Lean. Steps 2 and 4 are the named hypotheses.

## The choices

* The setting of Target T3 is `Singularity.T2Assembly.IsT2Setting`, which has no condition on the value group, with the wild condition `¬ ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g` of `Singularity.LocalUniformizationWildCorankOne`.
* HR(`K`) is stated for the field `Ω` and the extension `W` of the setting. The handbook does not fix an extension. The condition does not depend on the choice: two extensions of `V` to `Ω` are conjugate by an automorphism of `Ω/K`, and this automorphism fixes `K`. The form `K ⊆ k(x, t)^h` is the conclusion of `Singularity.T2Assembly.exists_rationalSubfield`, so the end of the proof of Target T2 applies without change.
* The values of `x` are linearly independent over `ℤ` (`Singularity.T1DescentAssembly.HasFreeValues`), and the `x_i` are not zero. In an ordered group this is linear independence over `ℚ`. HR does not ask that `x, t` are algebraically independent: this follows from HR (the proof of Proposition 3.50.7), but this file does not need it.
* The `p`-degree `d` is the `p`-degree of the completion `K̂`. The file states `d = r + 1` as `IsAnalyticCompletion`: there is a field `L` over `K` with a valuation `w` with values in `ℝ≥0`, such that `w` restricts to a valuation equivalent to `V`, `L` is sequentially complete for `w`, `K` is dense in `L`, and `[L : L^p] = p ^ (r + 1)` (`Singularity.IsAnalyticRegime`). The completion of `K` exists in the universe of `K`, it has such a valuation because `V` has rank 1, and it is unique up to an isomorphism of valued fields over `K`. So `IsAnalyticCompletion` holds if and only if `d = r + 1`. By Lemma 6.1.3, `d ≤ r + 1`, so the negation of `IsAnalyticCompletion` is `d ≤ r`. These facts on the completion are not proved in Lean. The file uses `IsAnalyticCompletion` only to split HR into two named hypotheses.
* `HRLargeOfStep` has (UP) in the form `Singularity.StepByPthRootProblem p r` as its premise. That form uses the field `F^p(s)` in place of `F(s^{1/p})`. The two forms agree by `Singularity.T3StepCriterion.isGoodElement_iff` (item B7.1 of #673).
* `RationalM` has the premise `p.Prime`, because Section 7.5 of the handbook works in characteristic `p > 0`. The wild case gives this premise (`prime_of_wild`). The other hypotheses need no such premise: in characteristic 0 there is no wild case, so `HRSmall` and `HRLarge` are true for trivial reasons, and `StepByPthRootProblem` has the premise `p.Prime`.
* `RationalM` asks for the property M of `E = k(x, t)` only when `K/E` is finite and the value group of `V` is not finitely generated. Then `E` is in Setting RF in case (a) of Theorem 3.47.2, as the docstring of `RationalM` explains. The existing hypotheses `Singularity.T2Assembly.ChainM` and `Singularity.T2Assembly.FiniteChainM` of Target T2 do not give `RationalM`, because they ask that the values of `x` are independent modulo `p` (`Singularity.T2Assembly.IsMonomialData`). In the wild case this condition is false.

## What is not proved

* This file does not prove the four fields of `T3Hypotheses`. `Singularity.T3Main.t3Hypotheses_holds` proves them (#1065). The field `stepByPthRoot` is (UP), Problem 6.11.13, and `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves it in Lean for each `r` (#1035).
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.
* The facts on the completion in "The choices" are not proved in Lean.

## References

* The handbook, Volume 9, Proposition 3.50.7, Theorem 3.47.2 and Lemmas 3.45.6 and 3.45.8 (Chapter 3).
* The handbook, Volume 9, Chapter 7, "The proof of Target T3": Definition 7.1.1, Theorem 7.3.12 (Theorem 6.8.3), Theorems 7.4.19 and 7.4.27 (Theorems 6.9.9 and 6.11.10), Definition 7.5.9, Corollary 7.5.23, Theorem 7.5.30 (Theorem 3.47.2 in case (a)) and Theorem 7.5.36 (Proposition 3.50.7).
* The handbook, Volume 9, Lemma 6.1.3, Theorem 6.8.3, Corollary 6.8.14, Theorem 6.9.9 and Theorem 6.11.10 (Chapter 6, "The wild case of corank one").
* The handbook, Volume 9, Theorem 5.10.3 and Lemma 4.5.1.
-/

open IntermediateField IsLocalRing
open scoped NNReal

namespace Singularity

namespace T3Assembly

universe u

open T1DescentAssembly T2Assembly

/-! ### The definitions -/

section Defs

/-- **HR(`K`)** (Volume 9, Proposition 3.50.7, part 3, of the handbook). There are `x_1, ..., x_r, t ∈ K` such that the `x_i` are not zero, their values are linearly independent over `ℤ`, and `K ⊆ k(x, t)^h`. The henselization is taken in `Ω` for the valuation subring `W`. -/
def HasRationalHenselianSubfield (r : ℕ) (k K : Type*) {Ω : Type*} [Field k] [Field K]
    [Algebra k K] [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) (W : ValuationSubring Ω) : Prop :=
  ∃ (x : Fin r → K) (t : K), (∀ i, x i ≠ 0) ∧ HasFreeValues V x ∧
    (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
      ((adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω))

/-- **The `p`-degree of the completion is `p ^ (r + 1)`** (Volume 9, Lemma 6.1.3 of the handbook, the case `d = r + 1`). There is a field `L` over `K` with a valuation `w` with values in `ℝ≥0`, such that the restriction of `w` to `K` is equivalent to the valuation of `V`, `L` is sequentially complete for `w`, `K` is dense in `L`, and `[L : L^p] = p ^ (r + 1)`. Such a field `L` is a completion of `K`. -/
def IsAnalyticCompletion (p r : ℕ) {K : Type u} [Field K] (V : ValuationSubring K) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (w : Valuation L ℝ≥0),
    (w.comap (algebraMap K L)).IsEquiv V.valuation ∧ IsSequentiallyComplete w ∧
      DenseSubfield w (algebraMap K L).fieldRange ∧ IsAnalyticRegime L p r

end Defs

/-! ### The hypotheses -/

section Hypotheses

/-- **The property M of a rational subfield in case (a)** (Volume 9, Theorem 3.47.2, part 3, of the handbook, in case (a), which is Theorem 7.5.30). Let `p` be a prime. In the setting of Target T2, with no condition on `Γ/pΓ`, let the value group of `V` not be finitely generated. Let `x_1, ..., x_r, t ∈ K`, with `x_i ≠ 0` and values that are linearly independent, and let `K` be finite over `E = k(x, t)`. Then `E` has the property M for the restriction of `V`.

The field `E` is in Setting RF (Definition 7.5.9) in case (a), by Corollary 7.5.23, as in the step from part 3 to part 1 of the proof of Theorem 7.5.36 (Proposition 3.50.7). The transcendence degree of `E` is `r + 1`, so `x, t` are algebraically independent. The restriction of `V` has rank 1 and residue field `k`. The value group of `E` has a finite index in the value group of `K`, because `K/E` is finite, so it is not finitely generated. The premise `p.Prime` is there because Section 7.5 works in characteristic `p > 0`. Status: Theorem 7.5.30 is a result of the project with a written proof and cited input: Theorems 7.5.11, 7.5.12 and 7.5.13, among them the stability theorem of Kuhlmann [Kuh10, Theorem 1.1], and [Har, Chapter I, Theorem 1.8A]. It is not in Lean. -/
def RationalM (p r : ℕ) : Prop :=
  p.Prime → ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
    IsT2Data r k K V → ¬ Module.Finite ℤ (Additive V.ValueGroupˣ) →
      ∀ (x : Fin r → K) (t : K), (∀ i, x i ≠ 0) → HasFreeValues V x →
        FiniteDimensional (adjoin k (insert t (Set.range x))) K →
          HasPropertyM k (V.comap (algebraMap (adjoin k (insert t (Set.range x))) K))

/-- **HR in the case `d ≤ r`** (Volume 9, Theorem 6.8.3 of the handbook, which is Theorem 7.3.12, with Lemma 6.1.3). In the setting of Target T3, let the `p`-degree of the completion of `K` not be `p ^ (r + 1)`. Then HR(`K`) holds. Theorem 7.3.12 gives `x ∈ K ^ r` with values that are linearly independent over `ℚ` and `t' ∈ K` such that `K` embeds in `k(x, t')^h` over `k(x, t')`. Status: a written proof in the project with no open step (Sections 7.3, 6.6 and 6.8). `Singularity.T3CompletionAlgClosed.hrSmall_holds` proves it in Lean. -/
def HRSmall (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → (¬ ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) →
      ¬ IsAnalyticCompletion p r V → HasRationalHenselianSubfield r k K V W

/-- **HR in the case `d = r + 1`.** In the setting of Target T3, let the `p`-degree of the completion of `K` be `p ^ (r + 1)`. Then HR(`K`) holds. This is the case of Target T3 that Volume 9, Remark 6.11.14, part 1, of the handbook leaves open. `Singularity.T3Main.t3Hypotheses_holds` proves it in Lean (#1065), by the route of Section 7.14 of the handbook. -/
def HRLarge (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → (¬ ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) →
      IsAnalyticCompletion p r V → HasRationalHenselianSubfield r k K V W

/-- **(UP) gives HR in the case `d = r + 1`** (Volume 9, Theorem 6.11.10, part 4, of the handbook, which is Theorem 7.4.27, part 4, with Theorem 6.9.9, which is Theorem 7.4.19). The statement (UP) for the rational rank `r`, in the form `Singularity.StepByPthRootProblem p r`, gives `HRLarge p r`. Part 4 of Theorem 7.4.27 gives HR(`K`) for each field of the Setting, and `HRLarge` asks it only for the fields of the wild case with `d = r + 1`. Status: a written proof in the project. Part 4 uses Theorem 7.4.19, which quotes Temkin [Tem13, Theorem 3.2.6] and Knaf and Kuhlmann [KK05, Theorem 3.4]. `StepByPthRootProblem` uses the field `F^p(s)` in place of `F(s^{1/p})`. The two forms of the condition agree by `Singularity.T3StepCriterion.isGoodElement_iff` (item B7.1 of #673). It is not in Lean. -/
def HRLargeOfStep (p r : ℕ) : Prop :=
  StepByPthRootProblem.{u} p r → HRLarge.{u} p r

/-- **HR in the wild case.** In the setting of Target T3, HR(`K`) holds. This is Problem 6.1.2 of Volume 9 of the handbook in the form of Proposition 3.50.7. `hrWild_of_hrSmall_of_hrLarge` proves it from `HRSmall` and `HRLarge`. -/
def HRWild (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → (¬ ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) →
      HasRationalHenselianSubfield r k K V W

/-- **The hypotheses of Target T3.** The four named statements of the handbook that this file uses. `Singularity.T3Main.t3Hypotheses_holds` proves all four in Lean (#1065). -/
structure T3Hypotheses (p r : ℕ) : Prop where
  /-- Volume 9, Theorem 3.47.2, part 3, in case (a), which is Theorem 7.5.30. The input of the step from HR to M in Proposition 3.50.7 (Theorem 7.5.36). A result of the project with a written proof and quoted input [Kuh10]. -/
  rationalM : RationalM.{u} p r
  /-- Volume 9, Theorem 6.8.3, which is Theorem 7.3.12, with Lemma 6.1.3: HR in the case `d ≤ r`. A written proof in the project with no open step. -/
  hrSmall : HRSmall.{u} p r
  /-- The step by a `p`-th root (UP), Problem 6.11.13 of Volume 9, in the form `Singularity.StepByPthRootProblem p r`. Proved in Lean for each `r` as `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` (#1035). For `r = 1` and `r = 2` the handbook gets it from Theorem 3.48.7, which quotes Cossart and Piltant and Cossart, Jannsen and Saito (Remark 6.11.14, part 2). -/
  stepByPthRoot : StepByPthRootProblem.{u} p r
  /-- Volume 9, Theorem 6.11.10, part 4, which is Theorem 7.4.27, part 4, with Theorem 7.4.19: (UP) gives HR in the case `d = r + 1`. A written proof in the project. The first proof quotes [Tem13] and [KK05]. The second proof (Theorem 7.4.47 and Corollary 7.4.48) uses Theorem 7.13.36 and has no quoted input. -/
  hrLarge : HRLargeOfStep.{u} p r

end Hypotheses

/-! ### The proved steps -/

/-- **The wild case has a value group that is not finitely generated.** If the value group of `V` is finitely generated of rational rank `r`, then it is isomorphic to `ℤ ^ r`, and the images of the standard basis vectors are `r` elements that are independent modulo `p`. -/
theorem not_finite_of_wild {K : Type*} [Field K] (V : ValuationSubring K) {p r : ℕ}
    (hr : rationalRank V = r)
    (hw : ¬ ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) :
    ¬ Module.Finite ℤ (Additive V.ValueGroupˣ) := by
  intro hfin
  obtain ⟨e⟩ := nonempty_valueGroup_linearEquiv_fin V hr
  exact hw ⟨_, isIndependentModP_of_linearEquiv e p⟩

/-- **In characteristic 0 there is no wild case.** If the rational rank of `V` is `r`, then the value group has `r` elements that are linearly independent over `ℤ`, and these are independent modulo `0`. -/
theorem exists_isIndependentModP_zero {K : Type*} [Field K] (V : ValuationSubring K) {r : ℕ}
    (hr : rationalRank V = r) : ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP 0 g := by
  rw [rationalRank_eq_rank_int] at hr
  obtain ⟨g, hg⟩ := exists_linearIndependent_of_le_rank hr.ge
  refine ⟨g, fun c h hc i => ?_⟩
  rw [zero_smul] at hc
  rw [Fintype.linearIndependent_iff.mp hg c hc i]
  exact dvd_zero _

/-- **The wild case has a prime characteristic.** Let `k` have the characteristic `p`, and let `V` have the rational rank `r`. If no `r` elements of the value group are independent modulo `p`, then `p` is a prime. -/
theorem prime_of_wild (k : Type*) [Field k] {p : ℕ} [CharP k p] {K : Type*} [Field K]
    (V : ValuationSubring K) {r : ℕ} (hr : rationalRank V = r)
    (hw : ¬ ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) : p.Prime := by
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · exact hp
  · exact absurd (exists_isIndependentModP_zero V hr) hw

/-- **HR in the wild case from the two cases of `d`** (Volume 9, Theorem 6.11.10, part 4, of the handbook, the case split). `HRSmall` and `HRLarge` give `HRWild`. The split is on `IsAnalyticCompletion`. -/
theorem hrWild_of_hrSmall_of_hrLarge {p r : ℕ} (hs : HRSmall.{u} p r) (hl : HRLarge.{u} p r) :
    HRWild.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS hw
  by_cases hd : IsAnalyticCompletion p r V
  · exact hl k K Ω V W hS hw hd
  · exact hs k K Ω V W hS hw hd

/-- **HR from the hypotheses of Target T3.** The fields `hrSmall`, `stepByPthRoot` and `hrLarge` of `T3Hypotheses` give `HRWild`. -/
theorem hrWild_of_hypotheses {p r : ℕ} (h : T3Hypotheses.{u} p r) : HRWild.{u} p r :=
  hrWild_of_hrSmall_of_hrLarge h.hrSmall (h.hrLarge h.stepByPthRoot)

section HR

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

omit [IsAlgClosed k] [IsScalarTower k V K] in
/-- **Local uniformization goes up from `E = k(x, t)` to `K`** (Volume 9, Proposition 3.50.7 of the handbook, item B1.2 of #673). In the setting of Target T2, let `K ⊆ E^h` with `E = k(x, t)`. If the restriction of `V` to `E` has local uniformization, then `V` has local uniformization. The field `K` is finite, separable and dense over `E` (`Singularity.T2Assembly.finite_separable_dense_of_le_henselization`), and the étale lift `Singularity.T1EtaleLift.hasLocalUniformization_of_denseSubfield` does the rest. -/
theorem hasLocalUniformization_of_le_henselization (hS : IsT2Setting r k K Ω V W)
    {x : Fin r → K} {t : K}
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
      ((adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)))
    (h : HasLocalUniformization k (V.comap (algebraMap (adjoin k (insert t (Set.range x))) K))) :
    HasLocalUniformization k V := by
  obtain ⟨hfd, hsep, hden⟩ := finite_separable_dense_of_le_henselization hS.comap_eq
    hS.data.isFunctionField hle (fun _ _ hz hy => exists_valuation_sub_lt hS _ hz hy)
  exact T1EtaleLift.hasLocalUniformization_of_denseSubfield hden h

omit [IsAlgClosed k] [IsScalarTower k V K] in
/-- **The property M goes up from `E = k(x, t)` to `K`** (Volume 9, Lemma 3.45.8 and Proposition 3.50.7 of the handbook, item B1.3 of #673). In the setting of Target T2, let `K ⊆ E^h` with `E = k(x, t)`. If `E` has the property M for the restriction of `V`, then `K` has the property M for `V`. The proof uses `Singularity.T2Assembly.finite_separable_dense_of_le_henselization` and the transfer `Singularity.T2Transfer.hasPropertyM_of_denseSubfield` (Theorem 5.10.3). -/
theorem hasPropertyM_of_le_henselization (hS : IsT2Setting r k K Ω V W)
    {x : Fin r → K} {t : K}
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
      ((adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)))
    (h : HasPropertyM k (V.comap (algebraMap (adjoin k (insert t (Set.range x))) K))) :
    HasPropertyM k V := by
  obtain ⟨hfd, hsep, hden⟩ := finite_separable_dense_of_le_henselization hS.comap_eq
    hS.data.isFunctionField hle (fun _ _ hz hy => exists_valuation_sub_lt hS _ hz hy)
  exact T2Transfer.hasPropertyM_of_denseSubfield hden h

/-- **HR gives M** (Volume 9, Proposition 3.50.7 of the handbook, the step from part 3 to part 1, which is Theorem 7.5.36). Let `p` be a prime. In the setting of Target T2, let the value group of `V` not be finitely generated, and let HR(`K`) hold. Then `K` has the property M for `V`. Let `K ⊆ E^h` with `E = k(x, t)`. Then `K/E` is finite and separable and `E` is dense in `K` (`Singularity.T2Assembly.finite_separable_dense_of_le_henselization`). `RationalM` gives M(`E`), and `hasPropertyM_of_le_henselization` gives M(`K`). -/
theorem hasPropertyM_of_hasRationalHenselianSubfield (hM : RationalM.{u} p r) (hp : p.Prime)
    (hS : IsT2Setting r k K Ω V W) (hfin : ¬ Module.Finite ℤ (Additive V.ValueGroupˣ))
    (hHR : HasRationalHenselianSubfield r k K V W) : HasPropertyM k V := by
  obtain ⟨x, t, hx0, hx, hle⟩ := hHR
  obtain ⟨hfd, -, -⟩ := finite_separable_dense_of_le_henselization hS.comap_eq
    hS.data.isFunctionField hle (fun _ _ hz hy => exists_valuation_sub_lt hS _ hz hy)
  exact hasPropertyM_of_le_henselization hS hle (hM hp k K V hS.data hfin x t hx0 hx hfd)

/-- **HR gives local uniformization** (Volume 9, Proposition 3.50.7 and Lemma 3.45.6 of the handbook). Let `p` be a prime. In the setting of Target T2, let the value group of `V` not be finitely generated, and let HR(`K`) hold. Then `V` has local uniformization. -/
theorem hasLocalUniformization_of_hasRationalHenselianSubfield (hM : RationalM.{u} p r)
    (hp : p.Prime) (hS : IsT2Setting r k K Ω V W) (hfin : ¬ Module.Finite ℤ (Additive V.ValueGroupˣ))
    (hHR : HasRationalHenselianSubfield r k K V W) : HasLocalUniformization k V :=
  hasLocalUniformization_of_hasPropertyM
    (hasPropertyM_of_hasRationalHenselianSubfield hM hp hS hfin hHR)

end HR

/-! ### The main theorems -/

/-- **The property M of Target T3 from HR** (Volume 9, Problem 6.1.2 and Proposition 3.50.7 of the handbook). `RationalM` and HR for each field of the wild case give `Singularity.PropertyMWildCorankOne p r`. The proof takes an algebraic closure `Ω` of `K` and an extension `W` of `V` to `Ω`. -/
theorem propertyMWildCorankOne_of_hrWild {p r : ℕ} (hM : RationalM.{u} p r)
    (hHR : HRWild.{u} p r) : PropertyMWildCorankOne.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hw
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure K) V
  have hS : IsT2Setting r k K (AlgebraicClosure K) V W := ⟨⟨hK, htr, hV, hres, hr⟩, hW⟩
  exact hasPropertyM_of_hasRationalHenselianSubfield hM (prime_of_wild k V hr hw) hS
    (not_finite_of_wild V hr hw) (hHR k K (AlgebraicClosure K) V W hS hw)

/-- **The local uniformization of Target T3 from HR** (Volume 9, Problem 6.1.2, Proposition 3.50.7 and Lemma 3.45.6 of the handbook). `RationalM` and HR for each field of the wild case give `Singularity.LocalUniformizationWildCorankOne p r`. -/
theorem localUniformizationWildCorankOne_of_hrWild {p r : ℕ} (hM : RationalM.{u} p r)
    (hHR : HRWild.{u} p r) : LocalUniformizationWildCorankOne.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hw
  exact hasLocalUniformization_of_hasPropertyM
    (propertyMWildCorankOne_of_hrWild hM hHR k K hK htr V hV hres hr hw)

/-- **The property M of Target T3 from the hypotheses.** The four named hypotheses `T3Hypotheses p r` give `Singularity.PropertyMWildCorankOne p r`. `Singularity.T3Main.t3Hypotheses_holds` proves the hypotheses, and `Singularity.T3Main.propertyMWildCorankOne_holds` is Target T3 with no named hypothesis (#1065). -/
theorem propertyMWildCorankOne_of_hypotheses {p r : ℕ} (h : T3Hypotheses.{u} p r) :
    PropertyMWildCorankOne.{u} p r :=
  propertyMWildCorankOne_of_hrWild h.rationalM (hrWild_of_hypotheses h)

/-- **The local uniformization of Target T3 from the hypotheses.** The four named hypotheses `T3Hypotheses p r` give `Singularity.LocalUniformizationWildCorankOne p r`. `Singularity.T3Main.t3Hypotheses_holds` proves the hypotheses, and `Singularity.T3Main.localUniformizationWildCorankOne_holds` is Target T3 with no named hypothesis (#1065). -/
theorem localUniformizationWildCorankOne_of_hypotheses {p r : ℕ} (h : T3Hypotheses.{u} p r) :
    LocalUniformizationWildCorankOne.{u} p r :=
  localUniformizationWildCorankOne_of_hrWild h.rationalM (hrWild_of_hypotheses h)

/-- **The case `d ≤ r`** (Volume 9, Theorem 6.8.3, Proposition 3.50.7 and Lemma 3.45.6 of the handbook). `RationalM` and `HRSmall` give the property M and local uniformization for each field of the wild case whose completion does not have the `p`-degree `p ^ (r + 1)`. This case does not use (UP). -/
theorem localUniformization_of_pDegree_le {p r : ℕ} (hM : RationalM.{u} p r) (hs : HRSmall.{u} p r) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
            rationalRank V = r →
              (¬ ∃ g : Fin r → Additive V.ValueGroupˣ, IsIndependentModP p g) →
                ¬ IsAnalyticCompletion p r V → HasPropertyM k V ∧ HasLocalUniformization k V := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hw hd
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure K) V
  have hS : IsT2Setting r k K (AlgebraicClosure K) V W := ⟨⟨hK, htr, hV, hres, hr⟩, hW⟩
  have hMK := hasPropertyM_of_hasRationalHenselianSubfield hM (prime_of_wild k V hr hw) hS
    (not_finite_of_wild V hr hw) (hs k K (AlgebraicClosure K) V W hS hw hd)
  exact ⟨hMK, hasLocalUniformization_of_hasPropertyM hMK⟩

/-! ### Target T2 and Target T3 together -/

/-- **The cell `(r, 1)` for the residue field `k`, from Target T2 and the hypotheses of Target T3.** The statement of Target T2 for local uniformization and `T3Hypotheses p r` give local uniformization for each valuation of rank 1 with residue field `k` and rational rank `r`, of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`. There is no condition on `Γ/pΓ`. -/
theorem localUniformization_of_tame_of_hypotheses {p r : ℕ}
    (hT : LocalUniformizationTameCorankOne.{u} p r) (h : T3Hypotheses.{u} p r) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
            rationalRank V = r → HasLocalUniformization k V :=
  localUniformization_of_tame_of_wild hT (localUniformizationWildCorankOne_of_hypotheses h)

/-- **The cell `(r, 1)` for the residue field `k`, from the hypotheses of Target T2 and Target T3.** The statement of Target T1, the fourteen named hypotheses `Singularity.T2Assembly.T2Hypotheses p r` and the four named hypotheses `T3Hypotheses p r` give local uniformization for each valuation of rank 1 with residue field `k` and rational rank `r`. For a prime `p`, the statement of Target T1 is `Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds p r`. This file takes it as a hypothesis, so that it does not import the proof of Target T1. This is not a proof of Target T2 or Target T3: the hypotheses are not proved. -/
theorem localUniformization_of_t2Hypotheses_of_t3Hypotheses {p r : ℕ}
    (h1 : LocalUniformizationDefectOneFinitelyGenerated.{u} p r) (h2 : T2Hypotheses.{u} p r)
    (h3 : T3Hypotheses.{u} p r) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
            rationalRank V = r → HasLocalUniformization k V :=
  localUniformization_of_tame_of_hypotheses
    (localUniformizationTameCorankOne_of_hypotheses h2 h1) h3

/-- **The property M for the class, from the hypotheses of Target T2 and Target T3.** The named hypotheses `Singularity.T2Assembly.T2Hypotheses p r` and `T3Hypotheses p r` give the property M for each valuation of rank 1 with residue field `k` and rational rank `r`, of a function field of transcendence degree `r + 1` over an algebraically closed field `k` of characteristic `p`. This is not a proof of Target T2 or Target T3: the hypotheses are not proved. -/
theorem propertyM_of_t2Hypotheses_of_t3Hypotheses {p r : ℕ} (h2 : T2Hypotheses.{u} p r)
    (h3 : T3Hypotheses.{u} p r) :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
            rationalRank V = r → HasPropertyM k V :=
  propertyM_of_tame_of_wild (propertyMTameCorankOne_of_hypotheses h2)
    (propertyMWildCorankOne_of_hypotheses h3)

end T3Assembly

end Singularity
