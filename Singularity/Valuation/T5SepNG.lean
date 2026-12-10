/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Unconditional

/-!
# T5-HR from (SEP) and (SEP-NG), and the cell `τ = 0`, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes Section 9.99 of the handbook (Volume 9): Target T5-HR needs only (SEP) and (SEP-NG). It does not use (TERM) or (PURE).

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` that extends `V`. Let `N₂` be the henselization of `F` in `Ω`.

* An *NG base* (`IsNGBase`, Definition 9.99.1, part 2) is a field with data of T5-R such that (C) fails and `N₂` has no henselian good pair.
* (SEP-NG) (`SeparableNoGoodPair`, Definition 9.99.1, part 3) says: for each NG base, each finite separable immediate extension `L` of `N₂` is `h(k(x, t₁', t₂'))` with `t₁', t₂' ∈ L`. The forms with `τ = 1` and `τ = 2` are `SeparableNoGoodPairTauOne` and `SeparableNoGoodPairTauTwo`.
* (SEP) is `Singularity.T5TermSepHR.SeparableCellTwo`, and (HR-R) is `Singularity.T5Assembly.HenselianRationalSecondLevel`.

## The statements that are open for T5-HR

The assembly `targetT5HR_of_sep` gives T5-HR for all data of Target T5 from three research-open statements (Corollary 9.99.15 of the handbook):

* `Singularity.T5TermSepHR.SeparableCellTwo`: (SEP) on cell 2 with `λ₁ < ∞`.
* `SeparableNoGoodPairTauTwo`: (SEP-NG) at `τ = 2` (Question 9.99.19).
* `SeparableNoGoodPairTauOne`: (SEP-NG) at `τ = 1` (Question 9.99.18). By `isNGBase_iff_of_hasTauOne` (Lemma 9.99.3, part 2), an NG base with `τ = 1` is a datum of T5-R with `τ = 1` for which (C) fails.

The assembly also uses these named statements. They are proved in the handbook or in the literature, but not in Lean (formalization-open):

* `Singularity.T5TermSepHR.SeparableChangeOfBase` (Proposition 9.24.31).
* `Singularity.T5TermSepHR.NotBothDistancesInfinite` (Lemma 9.51.4, part 3).
* `Singularity.T5LambdaTwoInfinite.ClosureCoordinate` (Theorem 9.51.2, part 2, from Section 9.10).
* `ConditionCHenselianRational` (Theorem 9.51.2, case (iii), part 3, from Section 9.10).
* `ImmediateInClosureOfDenseBase` (Theorem 9.99.13, part 1, from Lemma 9.99.11 or Theorem 6.23.8, so from [Kuh10]).
* `HenselianRationalOfClosure` (Theorem 9.50.16, part 2, from [ER2, Theorem 2.3]).

## The proof

The proof is the proof of Theorem 9.99.7, (b) implies (a), in the form with the full statements (SEP) and (SEP-NG), not the minimal forms. With the full forms the induction on the degree is not necessary. Let `L` be a finite immediate extension of `N₂`. The change of base gives `s₁, s₂ ∈ L` such that `(x, s₁, s₂)` are data of Target T5 for `K = k(x, s₁, s₂)` and `L/h(K)` is finite, separable and immediate. At most one distance of `K` is infinite.

1. **Case A, one distance is infinite.** Theorem 9.51.2, case (i) or (ii), gives the claim.
2. **Case B1, both distances are finite and (C) holds for `K`.** Theorem 9.51.2, case (iii), gives the claim (`ConditionCHenselianRational`).
3. **Case B2, (C) fails and `h(K)` has a henselian good pair `(u, v)`.** The triple `(x, u, v)` are data of Target T5 for `K' = k(x, u, v)` with `h(K') = h(K)`. If one distance of `K'` is infinite, Case A applies to `K'`. If not, `v` is good over `h(k(x, u))` and not dense, so its type is transcendental, and (SEP) for `K'` gives the claim.
4. **Case B3, `K` is an NG base.** (SEP-NG) for `K` gives the claim. The invariant `τ` of `K` is 1 or 2, and the two forms of (SEP-NG) cover the two cases.

The Lean proof does not split on `τ₀`. The handbook proves the equivalence for each `τ₀ ∈ {1, 2}` separately, with the invariance of `τ` under the change of base (fact (T4) of Section 9.99). This fact is not in Lean, so this file proves the equivalence for all `τ` at once (`henselianRationalSecondLevel_iff_sep`).

For the cell `λ₁ = λ₂ = ∞` (Theorem 9.99.13), `denseSubfield_base_of_not_hasFiniteDistance` shows that `k(x)` is dense in `F`. Then each element of `L` has infinite distance from `k(x)` (`ImmediateInClosureOfDenseBase`), so it has infinite distance from `C = h(k(x))`, and Theorem 9.50.16, part 2, gives the claim (`henselianRationalBothInfinite_of_closure`).

## Main definitions

* `IsNGBase`: Definition 9.99.1, part 2.
* `SeparableNoGoodPair`, `SeparableNoGoodPairTauOne`, `SeparableNoGoodPairTauTwo`: Definition 9.99.1, part 3.
* `ConditionCHenselianRational`, `ImmediateInClosureOfDenseBase`, `HenselianRationalOfClosure`: named statements, not axioms.
* `HenselianRationalBothInfinite`: T5-HR in the cell `λ₁ = λ₂ = ∞`.
* `HenselianRationalTargetT5`: T5-HR for all data of Target T5, with `λ₂ = ∞` allowed.

## Main results

* `not_exists_isHenselianGoodPair_of_hasTauOne` and `isNGBase_iff_of_hasTauOne`: Lemma 9.99.3, part 2, and Corollary 9.99.4, the part on good pairs. If `τ = 1` and (C) fails, then `N₂` has no henselian good pair.
* `exists_of_fieldIn_of_sep`: Cases A, B1, B2 and B3 of the proof of Theorem 9.99.7.
* `henselianRationalSecondLevel_of_sep`: Theorem 9.99.7, (b) implies (a), for all `τ`.
* `henselianRationalSecondLevel_iff_sep`: Theorem 9.99.7, (a) and (b) are equivalent, for all `τ`.
* `henselianRationalBothInfinite_of_closure`: Theorem 9.99.13, part 2.
* `henselianRationalTargetT5_of_cases`, `targetT5HR_of_sep` and `henselianRationalTargetT5_iff_sep`: Corollary 9.99.15, (a) and (b).
* `targetT5_of_sep`: Target T5, with T5-R from the three open statements of `Singularity.T5Unconditional.propertyMSecondLevel_iff`.

## What is not proved

* (SEP), (SEP-NG) at `τ = 1` and (SEP-NG) at `τ = 2` are open in the handbook (research-open).
* The minimal forms of Definition 9.99.1, part 4, and the part (c) of Theorem 9.99.7 and Corollary 9.99.15 are not in Lean. They need the induction on `[L : h(F')]`.
* The form of Theorem 9.99.7 for one value `τ₀` is not in Lean. It needs the invariant `τ` under a change of base (Lemma 9.51.4).
* Lemma 9.99.2, Lemma 9.99.3, parts 1 and 3, and Theorem 9.99.13, part 3, are not in Lean.

## References

* Volume 9, Section 9.99 of the handbook (Definition 9.99.1, Lemma 9.99.3, Theorem 9.99.7, Theorem 9.99.13, Corollary 9.99.15).
* Volume 9, Sections 9.24, 9.50 and 9.51 of the handbook (Proposition 9.24.31, Theorem 9.50.16, Theorem 9.51.2, Lemma 9.51.4).
-/

open IntermediateField

universe u

namespace Singularity

namespace T5SepNG

open T1DescentAssembly T5Bridge T5Assembly T5DimThree T5LambdaTwoInfinite T5Termination T5TermSepHR
  T5ClassO T5ExchangeTauOne

/-! ### NG bases -/

section Base

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **An NG base** (Definition 9.99.1, part 2, of the handbook, Volume 9, Section 9.99). The triple `(x, t₁, t₂)` are data of T5-R for `F`, condition (C) fails for `F` (in the closure form of `Singularity.T5ConditionC.ConditionC`), and the henselization `N₂` of `F` in `Ω` has no henselian good pair. "NG" stands for "no good pair". -/
def IsNGBase (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F)
    (t₁ t₂ : F) : Prop :=
  IsRationalSecondLevel k V x t₁ t₂ ∧
    (¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∧
    ¬ ∃ u v : Ω, IsHenselianGoodPair k W x u v

end Base

/-! ### The statements -/

/-- **The separable statement on the NG bases** ((SEP-NG), Definition 9.99.1, part 3, of the handbook, Volume 9, Section 9.99). Let `(x, t₁, t₂)` be an NG base for `F`. Let `L` be a finite, separable and immediate extension of the henselization `N₂` of `F` in `Ω`. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')` in `Ω`.

This is a definition of a proposition, not an axiom. It is open in the handbook. -/
def SeparableNoGoodPair (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsNGBase k V W x t₁ t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          Algebra.IsSeparable ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-- **(SEP-NG) at `τ = 1`** ((SEP-NG)`_{τ=1}`, Definition 9.99.1, part 3, and Question 9.99.18 of the handbook, Volume 9, Section 9.99). The statement `SeparableNoGoodPair` for the NG bases with `τ = 1` (`Singularity.T5ClassO.HasTauOne`). The field `F_ex` of Theorem 9.71.8 is such a base (Example 9.99.5), so the statement is not vacuous.

This is a definition of a proposition, not an axiom. Question 9.99.18 asks for it, and Theorem 9.112.9 of the handbook proves it. `Singularity.T5PerfectDensity.separableNoGoodPairTauOne_holds` proves it in Lean. -/
def SeparableNoGoodPairTauOne (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsNGBase k V W x t₁ t₂ →
        HasTauOne k W x t₁ t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          Algebra.IsSeparable ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-- **(SEP-NG) at `τ = 2`** ((SEP-NG)`_{τ=2}`, Definition 9.99.1, part 3, and Question 9.99.19 of the handbook, Volume 9, Section 9.99). The statement `SeparableNoGoodPair` for the NG bases with `τ = 2`, that is, with `Singularity.T5ClassO.HasTauOne` false. Each field of (O2) is such a base (Lemma 9.99.3, part 3).

This is a definition of a proposition, not an axiom. It is open in the handbook. -/
def SeparableNoGoodPairTauTwo (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsNGBase k V W x t₁ t₂ →
        ¬ HasTauOne k W x t₁ t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          Algebra.IsSeparable ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-- **Condition (C) gives T5-HR** (Theorem 9.51.2, case (iii), part 3, of the handbook, Volume 9, Section 9.51). Let `(x, t₁, t₂)` be the data of T5-R, and let condition (C) hold: `F` is in the closure of `k(x, t)` for some `t ∈ Ω`. Let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')` in `Ω`.

The proof in the handbook takes an element `V` of the completion of `F` with `F ⊆ L_V` (Corollary 9.10.10, part 1), and then uses Section 9.10 as in the cases (i) and (ii). The element `V` need not lie in `F`, so `Singularity.T5LambdaTwoInfinite.ClosureCoordinate` does not give this statement.

This is a definition of a proposition, not an axiom. It is not proved in Lean. Section 9.10 has had no outside reading. -/
def ConditionCHenselianRational (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        (∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-- **T5-HR in the cell `λ₁ = λ₂ = ∞`** (Theorem 9.99.13, part 2, of the handbook, Volume 9, Section 9.99). Let `(x, t₁, t₂)` be the data of Target T5, and let both distances be infinite. Let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')` in `Ω`. -/
def HenselianRationalBothInfinite (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsImmediateSecondLevel k V x t₁ t₂ →
        ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        ¬ HasFiniteDistance V (adjoin k (insert t₁ (Set.range x))) t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-- **A dense base keeps the immediate extensions in its closure** (Theorem 9.99.13, part 1, of the handbook, Volume 9, Section 9.99, in the form with `K₀ = k(x)` dense in `F`). Let `(x, t₁, t₂)` be the data of Target T5, and let `K₀` be dense in `F`. Let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then each element of `L` has infinite distance from `K₀`: for each `z ∈ L` and each `y ≠ 0` there is `c ∈ K₀` with `w(z - c) < w(y)`.

On paper: `F` lies in the completion `K̂₀`, so `N₂` does too ((R6) of Section 9.60). The compositum of `L` and `K̂₀` is finite and immediate over `K̂₀`, and `K̂₀` has no proper immediate algebraic extension (Lemma 9.99.11, or Theorem 6.23.8 for `m ≥ 2`, so (M1) of Section 3.55 and [Kuh10]). So `L ⊆ K̂₀`.

This is a definition of a proposition, not an axiom. `Singularity.T5SepOpen.immediateInClosureOfDenseBase_holds` proves it. -/
def ImmediateInClosureOfDenseBase (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsImmediateSecondLevel k V x t₁ t₂ →
        DenseSubfield V.valuation (adjoin k (Set.range x)).toSubfield →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∀ z ∈ L, ∀ y : Ω, y ≠ 0 → ∃ c ∈ adjoin k (Set.range (algebraMap F Ω ∘ x)),
              W.valuation (z - c) < W.valuation y

/-- **T5-HR in the closure of `C`** (Theorem 9.50.16, part 2, of the handbook, Volume 9, Section 9.50). Let `(x, t₁, t₂)` be the data of Target T5, and let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Let each element of `L` have infinite distance from the henselization `C` of `k(x)` in `Ω`. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')` in `Ω`.

On paper: `F' = C(t₁, t₂, θ₁, ..., θᵣ)` with `L = N₂(θ₁, ..., θᵣ)` lies in the completion of `C`, and it is separable over `C`. Kuhlmann's theorem [ER2, Theorem 2.3] (Theorem 2.6.7 of the handbook) gives a separating transcendence basis `(T₁, T₂)` of `F'/C` with `F' ⊆ C(T₁, T₂)^h`.

This is a definition of a proposition, not an axiom. `Singularity.T5SepOpen.henselianRationalOfClosure_holds` proves it. -/
def HenselianRationalOfClosure (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsImmediateSecondLevel k V x t₁ t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
          (∀ z ∈ L, ∀ y : Ω, y ≠ 0 → ∃ c ∈ henselization W.valuation
              (adjoin k (Set.range (algebraMap F Ω ∘ x))), W.valuation (z - c) < W.valuation y) →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-- **Target T5-HR** (Volume 9, Definition 9.1.5 and Corollary 9.99.15 of the handbook). This is the statement `Singularity.T5Assembly.HenselianRationalSecondLevel p` with the data of T5-R replaced by the data of Target T5, so `λ₂ = ∞` is allowed. Let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')` in `Ω`. -/
def HenselianRationalTargetT5 (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsImmediateSecondLevel k V x t₁ t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
              (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L

/-! ### Lemma 9.99.3, part 2 -/

section TauOne

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

/-- **`τ = 1` and the failure of (C) exclude a henselian good pair** (Lemma 9.99.3, part 2, and Corollary 9.99.4 of the handbook, Volume 9, Section 9.99). Let `(x, t₁, t₂)` be the data of T5-R with `τ = 1`, and let (C) fail. Then `N₂` has no henselian good pair.

For a henselian good pair `(u, v)`, the field `K' = k(x, u, v)` has data of T5-R with `τ(K') = 1` (`Singularity.T5KindsTwoToFour.isRationalSecondLevel_fieldIn` and `hasTauOne_fieldIn`, with Theorem 9.8.4). So `K'` is discontinuous (`Singularity.T5TauOnePDegree.fullPDegreeTauOneEmpty_holds`). Theorem C (`Singularity.T5GoodPairPDegree.not_isDiscontinuous_fieldIn_of_isHenselianGoodPair`) says that it is not. -/
theorem not_exists_isHenselianGoodPair_of_hasTauOne (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t)
    (hτ : HasTauOne k W x t₁ t₂) : ¬ ∃ u v : Ω, IsHenselianGoodPair k W x u v := by
  rintro ⟨u, v, hP⟩
  have hX := hd.1
  have hF := T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1
  have htr := T5Bridge.trdeg_eq hk hd
  have hc : ∃ c : Ω,
      IsInClosure k F W (adjoin k (insert c (Set.range (algebraMap F Ω ∘ x)))) := by
    rcases hτ with h | h
    · rw [T5SettingS.baseIn_eq] at h
      exact ⟨_, h⟩
    · rw [T5SettingS.baseIn_eq] at h
      exact ⟨_, h⟩
  have := T5KindsTwoToFour.isAlgebraic_fieldIn hP.1
  exact T5GoodPairPDegree.not_isDiscontinuous_fieldIn_of_isHenselianGoodPair hp hW hk hV hX hF hC
    hP (T5TauOnePDegree.fullPDegreeTauOneEmpty_holds hp k (fieldIn k (algebraMap F Ω ∘ x) u v) Ω
      _ W rfl (T5KindsTwoToFour.mem_comap_fieldIn hW hk u v)
      (T5KindsTwoToFour.ringKrullDim_comap_fieldIn hW hk hV hX hF u v) m _ _ _
      (T5KindsTwoToFour.isRationalSecondLevel_fieldIn hW hV hX hF htr hC hP.1)
      (T5KindsTwoToFour.hasTauOne_fieldIn (T5TwoAgainstOne.twoAgainstOne_holds p) hp hW hk hV hc
        hP.1))

/-- **The NG bases with `τ = 1`** (Lemma 9.99.3, part 2, of the handbook). Let `τ = 1`. Then `(x, t₁, t₂)` is an NG base if and only if it is a datum of T5-R for which (C) fails. -/
theorem isNGBase_iff_of_hasTauOne (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {t₁ t₂ : F}
    (hτ : HasTauOne k W x t₁ t₂) :
    IsNGBase k V W x t₁ t₂ ↔ IsRationalSecondLevel k V x t₁ t₂ ∧
      ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hd, hC⟩ =>
    ⟨hd, hC, not_exists_isHenselianGoodPair_of_hasTauOne hp hW hk hV hd hC hτ⟩⟩

end TauOne

/-! ### The case analysis -/

section Cases

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

/-- **Cases A, B1, B2 and B3 of the proof of Theorem 9.99.7** (handbook, Volume 9, Section 9.99). Let `(x, t₁, t₂)` be the data of T5-R, and let `L` be immediate over `k(x)`. Let `s₁, s₂ ∈ L`, let `Ω` be algebraic over `k[x, s₁, s₂]`, and let `L` be finite, separable and immediate over `N₂' = h(K)` with `K = k(x, s₁, s₂)`. Then `L = h(k(x, t₁', t₂'))` with `t₁', t₂' ∈ L`.

If one distance of `K` is infinite, Theorem 9.51.2, case (i) or (ii), applies (Case A). If both are finite and (C) holds for `K`, Theorem 9.51.2, case (iii), applies (Case B1). If (C) fails and `N₂'` has a henselian good pair `(u, v)`, then `(x, u, v)` are data of Target T5 with `h(k(x, u, v)) = N₂'`, and Case A or (SEP) applies to them (Case B2). If not, `K` is an NG base, and (SEP-NG) applies (Case B3). -/
theorem exists_of_fieldIn_of_sep (hp : p.Prime) (hCC : ClosureCoordinate.{u} p)
    (hCC3 : ConditionCHenselianRational.{u} p) (hS : SeparableCellTwo.{u} p)
    (hNG : SeparableNoGoodPair.{u} p) (hNB : NotBothDistancesInfinite.{u} p)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (hd : IsRationalSecondLevel k V x t₁ t₂) {L : IntermediateField k Ω}
    (hLimm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) L) {s₁ s₂ : Ω}
    (hs₁ : s₁ ∈ L) (hs₂ : s₂ ∈ L)
    (halg : ∀ z : Ω, IsAlgebraic
      (Algebra.adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) z)
    (hL : IsFiniteSeparableImmediate k W
      (henselization W.valuation (fieldIn k (algebraMap F Ω ∘ x) s₁ s₂)) L) :
    ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
      (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L := by
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by rw [hW]; exact hV
  have hd' := IsImmediateSecondLevel.of_isRationalSecondLevel hd
  set X := algebraMap F Ω ∘ x with hX
  set K := fieldIn k X s₁ s₂ with hK
  have hKL : henselization W.valuation K ≤ L := hL.1
  have hxL : ∀ i, X i ∈ L := fun i =>
    hKL (T5SettingS.le_henselization W K (xIn k X s₁ s₂ i).2)
  obtain ⟨hKalg, hdK, hkK, hVK⟩ := data_fieldIn hW hk hV hd' hLimm hxL hs₁ hs₂ halg
  have hFK : ∀ a : F, IsAlgebraic K (algebraMap F Ω a) := fun a =>
    Algebra.IsAlgebraic.isAlgebraic _
  have hnbK := hNB hp k F Ω V W hW hk hV m x t₁ t₂ hd K (xIn k X s₁ s₂) (firstIn k X s₁ s₂)
    (secondIn k X s₁ s₂) (fun i => rfl) hdK hFK
  have hLK : IsFiniteSeparableImmediate k W
      (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) L := by
    rw [fieldRange_toAlgHom]
    exact hL
  by_cases hcase : HasFiniteDistance (W.comap (algebraMap K Ω))
      (adjoin k (Set.range (xIn k X s₁ s₂))) (firstIn k X s₁ s₂) ∧
    HasFiniteDistance (W.comap (algebraMap K Ω))
      (adjoin k (insert (firstIn k X s₁ s₂) (Set.range (xIn k X s₁ s₂)))) (secondIn k X s₁ s₂)
  swap
  · -- Case A: one distance is infinite.
    have hres := exists_of_isGood hp hCC hS rfl hkK hVK hdK hnbK
      (fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hcase) hLK
    rw [comp_xIn] at hres
    exact hres
  obtain ⟨-, h₂⟩ := hcase
  have hdR := hdK.isRationalSecondLevel h₂
  by_cases hC : ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k (W.comap (algebraMap K Ω)) W
      (xIn k X s₁ s₂) t
  · -- Case B1: (C) holds for `K`.
    obtain ⟨hle, hfin, -, himm⟩ := hLK
    have hres := hCC3 hp k K Ω (W.comap (algebraMap K Ω)) W rfl hkK hVK m (xIn k X s₁ s₂)
      (firstIn k X s₁ s₂) (secondIn k X s₁ s₂) hdR hC L hle hfin himm
    rw [comp_xIn] at hres
    exact hres
  by_cases hG : ∃ u v : Ω, IsHenselianGoodPair k W (xIn k X s₁ s₂) u v
  swap
  · -- Case B3: `K` is an NG base.
    obtain ⟨hle, hfin, hsep, himm⟩ := hLK
    have hres := hNG hp k K Ω (W.comap (algebraMap K Ω)) W rfl hkK hVK m (xIn k X s₁ s₂)
      (firstIn k X s₁ s₂) (secondIn k X s₁ s₂) ⟨hdR, hC, hG⟩ L hle hfin hsep himm
    rw [comp_xIn] at hres
    exact hres
  -- Case B2: `h(K)` has a henselian good pair.
  obtain ⟨u₁, u₂, ⟨hu₁, hu₂, hhens⟩, hgood⟩ := hG
  rw [comp_xIn] at hhens hgood
  rw [fieldRange_toAlgHom] at hu₁ hu₂ hhens
  set K' := fieldIn k X u₁ u₂ with hK'
  have hh := isHenselizationIn_henselization W.valuation K'
  have heq : henselization W.valuation K' = henselization W.valuation K :=
    le_antisymm (hh.le_of_isHenselianIn _ hhens.isHenselianIn hhens.le)
      (hhens.le_of_isHenselianIn _ hh.isHenselianIn hh.le)
  have hL' : IsFiniteSeparableImmediate k W (henselization W.valuation K') L := by
    rw [heq]
    exact hL
  have halg' : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (insert u₂ (insert u₁ (Set.range X)))) z :=
    fun z => IsAlgebraic.adjoin_of_forall_isAlgebraic (fun y hy => by
      have hyK : y ∈ henselization W.valuation K' :=
        heq ▸ T5SettingS.le_henselization W K (subset_adjoin k _ hy.1)
      exact IntermediateField.isAlgebraic_adjoin_iff.1
        (T5ExchangeBase.isAlgebraic_of_mem_henselization W hyK)) (halg z)
  obtain ⟨hKalg', hdK', hkK', hVK'⟩ :=
    data_fieldIn hW hk hV hd' hLimm hxL (hKL hu₁) (hKL hu₂) halg'
  have hFK' : ∀ a : F, IsAlgebraic K' (algebraMap F Ω a) := fun a =>
    Algebra.IsAlgebraic.isAlgebraic _
  have hnbK' := hNB hp k F Ω V W hW hk hV m x t₁ t₂ hd K' (xIn k X u₁ u₂) (firstIn k X u₁ u₂)
    (secondIn k X u₁ u₂) (fun i => rfl) hdK' hFK'
  have hLK' : IsFiniteSeparableImmediate k W
      (henselization W.valuation (IsScalarTower.toAlgHom k K' Ω).fieldRange) L := by
    rw [fieldRange_toAlgHom]
    exact hL'
  have hres := exists_of_isGood hp hCC hS rfl hkK' hVK' hdK' hnbK' (fun _ h₂' => by
    rw [baseIn_fieldIn]
    rcases hgood with hnf | htr
    · exfalso
      have hfinW := hasFiniteDistance_map_val h₂'
      rw [map_adjoin_insert_xIn] at hfinW
      exact not_hasFiniteDistance_of_henselization hdim hnf hfinW
    · exact htr) hLK'
  rw [comp_xIn] at hres
  exact hres

end Cases

/-! ### Theorem 9.99.7 -/

section Main

variable {p : ℕ}

/-- **The two forms of (SEP-NG) give (SEP-NG).** The invariant `τ` is 1 or 2 (`Singularity.T5ClassO.HasTauOne` holds or fails). -/
theorem separableNoGoodPair_of_tau (h₁ : SeparableNoGoodPairTauOne.{u} p)
    (h₂ : SeparableNoGoodPairTauTwo.{u} p) : SeparableNoGoodPair.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB
  by_cases hτ : HasTauOne k W x t₁ t₂
  · exact h₁ hp k F Ω V W hW hk hV m x t₁ t₂ hB hτ
  · exact h₂ hp k F Ω V W hW hk hV m x t₁ t₂ hB hτ

/-- **(SEP-NG) is its two forms.** (SEP-NG) holds if and only if (SEP-NG)`_{τ=1}` and (SEP-NG)`_{τ=2}` hold. -/
theorem separableNoGoodPair_iff : SeparableNoGoodPair.{u} p ↔
    SeparableNoGoodPairTauOne.{u} p ∧ SeparableNoGoodPairTauTwo.{u} p :=
  ⟨fun h => ⟨fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB _ =>
      h hp k F Ω V W hW hk hV m x t₁ t₂ hB,
    fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB _ =>
      h hp k F Ω V W hW hk hV m x t₁ t₂ hB⟩,
    fun ⟨h₁, h₂⟩ => separableNoGoodPair_of_tau h₁ h₂⟩

/-- **Theorem 9.99.7, (b) implies (a), of the handbook** (Volume 9, Section 9.99: (SEP) and (SEP-NG) give (HR-R)). The named statements `SeparableChangeOfBase` (Proposition 9.24.31), `NotBothDistancesInfinite` (Lemma 9.51.4, part 3), `ClosureCoordinate` (Theorem 9.51.2, part 2) and `ConditionCHenselianRational` (Theorem 9.51.2, case (iii)), with (SEP) and (SEP-NG), give (HR-R) for all data of T5-R. Neither (TERM) nor (PURE) is used.

Let `L` be a finite immediate extension of `N₂`. The change of base gives `s₁, s₂ ∈ L` with `L` finite and separable over `N₂' = h(k(x, s₁, s₂))`. Then `Ω` is algebraic over `k(x, s₁, s₂)`, and `L` is immediate over `N₂'`. So `exists_of_fieldIn_of_sep` gives the claim. -/
theorem henselianRationalSecondLevel_of_sep (hCB : SeparableChangeOfBase.{u} p)
    (hNB : NotBothDistancesInfinite.{u} p) (hCC : ClosureCoordinate.{u} p)
    (hCC3 : ConditionCHenselianRational.{u} p) (hS : SeparableCellTwo.{u} p)
    (hNG : SeparableNoGoodPair.{u} p) : HenselianRationalSecondLevel.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd L hle hfin himm
  have hd' := IsImmediateSecondLevel.of_isRationalSecondLevel hd
  obtain ⟨s₁, hs₁, s₂, hs₂, hle', hfin', hsep'⟩ :=
    hCB hp k F Ω V W hW hk hV m x t₁ t₂ hd L hle hfin himm
  have hLimm := isImmediateOver_of_henselization hW hV hd' himm
  have hmem : ∀ a : F, IsAlgebraic
      (Algebra.adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x)))))
      (algebraMap F Ω a) := fun a =>
    isAlgebraic_algebraAdjoin_of_henselization W
      (isAlgebraic_of_mem_of_finiteDimensional hle' (hle (algebraMap_mem_henselization a)))
  have halg := isAlgebraic_of_isAlgebraic hd' (hmem t₁) (hmem t₂)
  have hXK : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤
      henselization W.valuation (fieldIn k (algebraMap F Ω ∘ x) s₁ s₂) :=
    (adjoin.mono k _ _ ((Set.subset_insert _ _).trans (Set.subset_insert _ _))).trans
      (T5SettingS.le_henselization W _)
  have himm' : IsImmediateOver W
      (henselization W.valuation (fieldIn k (algebraMap F Ω ∘ x) s₁ s₂)) L :=
    ⟨fun z hz => by
      obtain ⟨c, hc, hzc⟩ := hLimm.1 z hz
      exact ⟨c, hXK hc, hzc⟩,
     fun z hz h1 => by
      obtain ⟨c, hc, hzc⟩ := hLimm.2 z hz h1
      exact ⟨c, hXK hc, hzc⟩⟩
  exact exists_of_fieldIn_of_sep hp hCC hCC3 hS hNG hNB hW hk hV hd hLimm hs₁ hs₂ halg
    ⟨hle', hfin', hsep', himm'⟩

/-- **(HR-R) gives (SEP)** (Theorem 9.99.7, (a) implies (b), of the handbook). (SEP) is a special case of (HR-R). -/
theorem separableCellTwo_of_henselianRationalSecondLevel
    (h : HenselianRationalSecondLevel.{u} p) : SeparableCellTwo.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd _ _ L hle hfin _ himm
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hd L hle hfin himm

/-- **(HR-R) gives (SEP-NG)** (Theorem 9.99.7, (a) implies (b), of the handbook). (SEP-NG) is a special case of (HR-R). -/
theorem separableNoGoodPair_of_henselianRationalSecondLevel
    (h : HenselianRationalSecondLevel.{u} p) : SeparableNoGoodPair.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB L hle hfin _ himm
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hB.1 L hle hfin himm

/-- **Theorem 9.99.7 of the handbook, (a) and (b), for all `τ`** (Volume 9, Section 9.99). Relative to the named statements `SeparableChangeOfBase`, `NotBothDistancesInfinite`, `ClosureCoordinate` and `ConditionCHenselianRational`, (HR-R) holds if and only if (SEP), (SEP-NG)`_{τ=2}` and (SEP-NG)`_{τ=1}` hold. -/
theorem henselianRationalSecondLevel_iff_sep (hCB : SeparableChangeOfBase.{u} p)
    (hNB : NotBothDistancesInfinite.{u} p) (hCC : ClosureCoordinate.{u} p)
    (hCC3 : ConditionCHenselianRational.{u} p) : HenselianRationalSecondLevel.{u} p ↔
      SeparableCellTwo.{u} p ∧ SeparableNoGoodPairTauTwo.{u} p ∧
        SeparableNoGoodPairTauOne.{u} p :=
  ⟨fun h => ⟨separableCellTwo_of_henselianRationalSecondLevel h,
      (separableNoGoodPair_iff.1 (separableNoGoodPair_of_henselianRationalSecondLevel h)).2,
      (separableNoGoodPair_iff.1 (separableNoGoodPair_of_henselianRationalSecondLevel h)).1⟩,
    fun ⟨hS, h₂, h₁⟩ => henselianRationalSecondLevel_of_sep hCB hNB hCC hCC3 hS
      (separableNoGoodPair_of_tau h₁ h₂)⟩

end Main

/-! ### Theorem 9.99.13: the cell `λ₁ = λ₂ = ∞` -/

section BothInfinite

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The base is dense when both distances are infinite** (Theorem 9.99.13, proof of part 1, of the handbook). Let `(x, t₁, t₂)` be the data of Target T5 with `λ₁ = λ₂ = ∞`. Then `K₀ = k(x)` is dense in `F`. The field `k(x, t₁)` is in the closure of `K₀`, and `t₂` is in the closure of `k(x, t₁)`, so in the closure of `K₀`. -/
theorem denseSubfield_base_of_not_hasFiniteDistance (h : IsImmediateSecondLevel k V x t₁ t₂)
    (h₁ : ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (h₂ : ¬ HasFiniteDistance V (adjoin k (insert t₁ (Set.range x))) t₂) :
    DenseSubfield V.valuation (adjoin k (Set.range x)).toSubfield := by
  have hl₁ : adjoin k (insert t₁ (Set.range x)) ≤
      T1CompleteCase.limits V.valuation (adjoin k (Set.range x)) :=
    T5ExchangeOfLevels.adjoin_insert_le_limits h₁
  have hl₂ : adjoin k (insert t₂ (insert t₁ (Set.range x))) ≤
      T1CompleteCase.limits V.valuation (adjoin k (Set.range x)) :=
    (T5ExchangeOfLevels.adjoin_insert_le_limits h₂).trans (limits_le_limits hl₁)
  rw [h.2.2.2.2.2] at hl₂
  intro z y hy
  obtain ⟨c, hc, hlt⟩ := T1CompleteCase.mem_limits_iff.1 (hl₂ (IntermediateField.mem_top (x := z)))
    (V.valuation y) ((Valuation.ne_zero_iff _).2 hy)
  exact ⟨c, hc, hlt⟩

end BothInfinite

section Assembly

variable {p : ℕ}

/-- **Theorem 9.99.13, part 2, of the handbook** (Volume 9, Section 9.99: T5-HR in the cell `λ₁ = λ₂ = ∞`). The named statements `ImmediateInClosureOfDenseBase` (Theorem 9.99.13, part 1) and `HenselianRationalOfClosure` (Theorem 9.50.16, part 2) give T5-HR for all data of Target T5 with `λ₁ = λ₂ = ∞`, for every `m`.

Both distances are infinite, so `K₀` is dense in `F` (`denseSubfield_base_of_not_hasFiniteDistance`). So each element of `L` has infinite distance from `K₀`, and so from its henselization `C ⊇ K₀`. Theorem 9.50.16, part 2, gives the claim. -/
theorem henselianRationalBothInfinite_of_closure (h₁ : ImmediateInClosureOfDenseBase.{u} p)
    (h₂ : HenselianRationalOfClosure.{u} p) : HenselianRationalBothInfinite.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hl₁ hl₂ L hle hfin himm
  refine h₂ hp k F Ω V W hW hk hV m x t₁ t₂ hd L hle hfin himm fun z hz y hy => ?_
  obtain ⟨c, hc, hlt⟩ := h₁ hp k F Ω V W hW hk hV m x t₁ t₂ hd
    (denseSubfield_base_of_not_hasFiniteDistance hd hl₁ hl₂) L hle hfin himm z hz y hy
  exact ⟨c, T5SettingS.le_henselization W _ hc, hlt⟩

/-! ### Corollary 9.99.15 -/

/-- **T5-HR from its three cells** (Corollary 9.99.15, proof of (c) implies (a), of the handbook). (HR-R) for the cell `λ₂ < ∞`, the closure coordinate for the cell `λ₁ < ∞ = λ₂` (Theorem 9.51.2, case (i)) and T5-HR for the cell `λ₁ = λ₂ = ∞` give T5-HR for all data of Target T5. -/
theorem henselianRationalTargetT5_of_cases (hR : HenselianRationalSecondLevel.{u} p)
    (hCC : ClosureCoordinate.{u} p) (hBI : HenselianRationalBothInfinite.{u} p) :
    HenselianRationalTargetT5.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd L hle hfin himm
  by_cases h₂ : HasFiniteDistance V (adjoin k (insert t₁ (Set.range x))) t₂
  · exact hR hp k F Ω V W hW hk hV m x t₁ t₂ (hd.isRationalSecondLevel h₂) L hle hfin himm
  by_cases h₁ : HasFiniteDistance V (adjoin k (Set.range x)) t₁
  · exact henselianRationalLambdaTwoInfinite_of_closureCoordinate hCC hp k F Ω V W hW hk hV m x
      t₁ t₂ hd h₁ h₂ L hle hfin himm
  · exact hBI hp k F Ω V W hW hk hV m x t₁ t₂ hd h₁ h₂ L hle hfin himm

/-- **T5-HR gives (HR-R).** (HR-R) is the case `λ₂ < ∞` of T5-HR. -/
theorem henselianRationalSecondLevel_of_targetT5 (h : HenselianRationalTargetT5.{u} p) :
    HenselianRationalSecondLevel.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd L hle hfin himm
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ (IsImmediateSecondLevel.of_isRationalSecondLevel hd) L
    hle hfin himm

/-- **Corollary 9.99.15, (b) implies (a), of the handbook** (Volume 9, Section 9.99: T5-HR from (SEP) and (SEP-NG)). Target T5-HR holds for all data of Target T5 if these statements hold:

* the three research-open statements (SEP) on cell 2 (`Singularity.T5TermSepHR.SeparableCellTwo`), (SEP-NG) at `τ = 2` (`SeparableNoGoodPairTauTwo`) and (SEP-NG) at `τ = 1` (`SeparableNoGoodPairTauOne`);
* the formalization-open named statements `SeparableChangeOfBase`, `NotBothDistancesInfinite`, `ClosureCoordinate`, `ConditionCHenselianRational`, `ImmediateInClosureOfDenseBase` and `HenselianRationalOfClosure`.

Neither (TERM) nor (PURE) is used. -/
theorem targetT5HR_of_sep (hCB : SeparableChangeOfBase.{u} p)
    (hNB : NotBothDistancesInfinite.{u} p) (hCC : ClosureCoordinate.{u} p)
    (hCC3 : ConditionCHenselianRational.{u} p) (hD : ImmediateInClosureOfDenseBase.{u} p)
    (hHC : HenselianRationalOfClosure.{u} p) (hS : SeparableCellTwo.{u} p)
    (h₂ : SeparableNoGoodPairTauTwo.{u} p) (h₁ : SeparableNoGoodPairTauOne.{u} p) :
    HenselianRationalTargetT5.{u} p :=
  henselianRationalTargetT5_of_cases
    (henselianRationalSecondLevel_of_sep hCB hNB hCC hCC3 hS (separableNoGoodPair_of_tau h₁ h₂))
    hCC (henselianRationalBothInfinite_of_closure hD hHC)

/-- **Corollary 9.99.15, (a) and (b), of the handbook** (Volume 9, Section 9.99). Relative to the six formalization-open named statements of `targetT5HR_of_sep`, Target T5-HR holds if and only if (SEP), (SEP-NG)`_{τ=2}` and (SEP-NG)`_{τ=1}` hold. -/
theorem henselianRationalTargetT5_iff_sep (hCB : SeparableChangeOfBase.{u} p)
    (hNB : NotBothDistancesInfinite.{u} p) (hCC : ClosureCoordinate.{u} p)
    (hCC3 : ConditionCHenselianRational.{u} p) (hD : ImmediateInClosureOfDenseBase.{u} p)
    (hHC : HenselianRationalOfClosure.{u} p) : HenselianRationalTargetT5.{u} p ↔
      SeparableCellTwo.{u} p ∧ SeparableNoGoodPairTauTwo.{u} p ∧
        SeparableNoGoodPairTauOne.{u} p :=
  ⟨fun h => (henselianRationalSecondLevel_iff_sep hCB hNB hCC hCC3).1
      (henselianRationalSecondLevel_of_targetT5 h),
    fun ⟨hS, h₂, h₁⟩ => targetT5HR_of_sep hCB hNB hCC hCC3 hD hHC hS h₂ h₁⟩

/-- **Target T5 from (SEP), (SEP-NG) and the open statements of T5-R.** Part T5-R holds if (O2) is empty, (N1) holds in the form with the closure and (N2-disc) holds (`Singularity.T5Unconditional.propertyMSecondLevel_iff`). Part T5-HR, for all data of Target T5, holds by `targetT5HR_of_sep`. -/
theorem targetT5_of_sep (hO2 : T5ClassO.ClassOTwoEmpty.{u} p)
    (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p) (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCB : SeparableChangeOfBase.{u} p) (hNB : NotBothDistancesInfinite.{u} p)
    (hCC : ClosureCoordinate.{u} p) (hCC3 : ConditionCHenselianRational.{u} p)
    (hD : ImmediateInClosureOfDenseBase.{u} p) (hHC : HenselianRationalOfClosure.{u} p)
    (hS : SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (h₁ : SeparableNoGoodPairTauOne.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  ⟨T5Unconditional.propertyMSecondLevel_iff.2 ⟨hO2, hN1, hN2⟩,
    targetT5HR_of_sep hCB hNB hCC hCC3 hD hHC hS h₂ h₁⟩

end Assembly

end T5SepNG

end Singularity
