/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5CellThree

/-!
# The class (O), exchange pairs and the reduction of cell 4

This file is a step to Target T5 of the milestone S13 (issue #678), boxes G8 and A3 of the plan. It formalizes the reduction of cell 4 of Section 9.46 of the handbook (Volume 9). It defines the class (O) of Definition 9.10.15, its parts (O2) and (O1-bi), and the statements (N1) and (N2). It proves that cell 4 of the case of algebraic type of Part T5-R (`Singularity.T5CellThree.PropertyMSecondLevelAlgebraicCellFour`) is equivalent to the three statements "(O2) is empty", (N1) and (N2). So the open Lean hypothesis for cell 4 becomes three named statements, and later work can attack each of them separately.

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The words

We fix an algebraically closed field `Ω` that is algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`, and the embedding `ι : F → Ω`.

* **The closure** (`IsInClosure`, Definition 9.8.1 and Lemma 9.8.2, part 3). For a subfield `B` of `Ω`, the field `F` lies in `cl(B)` if the distance of `ι a` from `B^ac` is infinite for each `a ∈ F`. The elements of `F` and `B^ac` lie in `Ω`, so the big field of the handbook is not necessary (Lemma 9.8.2, part 2).
* **Bi-closed data** (`IsBiClosed`). `F ⊆ cl(t₁) ∩ cl(t₂)`.
* **The invariant `τ(F) = 1`** (`HasTauOne`). `F ⊆ cl(t₁)` or `F ⊆ cl(t₂)`. By Lemma 9.8.5 this is `τ(F) ≤ 1`, and by Proposition 9.8.6 the value `τ(F) = 0` does not occur in the data of Part T5-R. So `¬ HasTauOne` is the statement `τ(F) = 2`. The file uses only this form, so it does not need Lemma 9.8.5 or Proposition 9.8.6.
* **The class (O)** (`IsClassO`, Definition 9.10.15). The field `F` lies in cell 4 (the data of Part T5-R, `λ₁ < ∞`, `t₂` of algebraic type over `k(x, t₁)`, and no good pair generates `F`), the closure form (C) fails for each `t ∈ Ω` (`Singularity.T4ClosureForm.IsCompleteOverFirstLevelIn`), and `F` has no datum of Theorem 9.4.6 (`Singularity.T5CellThree.IsDescentDatum`).
* **The parts** (`IsClassOTwo`, `IsClassOOneBi`). (O2) is the part of (O) with `τ(F) = 2`. (O1-bi) is the part of (O) with bi-closed data.
* **The statements** (`ClassOEmpty`, `PropertyMClassO`, `ClassOTwoEmpty`, `ClassONOne`, `ClassONTwo`). The class (O) is empty; M holds on (O); (O2) is empty; (N1) the data of each field of (O) with `τ(F) = 1` are bi-closed; (N2) M holds on (O1-bi). These are definitions of propositions, not axioms. The last three are open.
* **The termination on (O) at `τ = 1`** (`AlgebraicTypeTerminationClassOTauOne`). The statement (TERM) on the fields of (O) with `τ(F) = 1`. It is open. The full (TERM) is false at `τ = 1` (handbook Theorem 9.71.8), and this is its live form at `τ = 1`.

## Main results

* `closure_or_isDescentDatum_of_isGoodOver`: Proposition 9.46.1, part 1 (Step A), for `w ∈ F`.
* `Singularity.T5CellThree.closure_or_isDescentDatum_of_isExchangePair`: Proposition 9.46.1, part 2.
* `not_isExchangePair_of_isClassO`: Proposition 9.46.1, part 3. No field of (O) has an exchange pair.
* `classOEmpty_of_secondLevelExchange` and `classOEmpty_iff_weakSecondLevelExchange`: Corollary 9.46.2, parts 1 and 2. SLE gives that (O) is empty, and (O) is empty if and only if WSLE holds. SLE is false at `τ = 1` (handbook Theorem 9.71.8), so the first one is vacuous.
* `algebraicTypeTerminationClassOTauOne_of_cellFour`: (TERM) on cell 4 gives (TERM) on (O) at `τ = 1`. It is vacuous.
* `not_isClassO_iff_hasPropertyM_of_not_hasTauOne` and `not_isClassO_iff_closure_or_isDescentDatum`: Corollary 9.46.2, part 3. In cell 4 with `τ(F) = 2`, `F` is not in (O) if and only if M(`F`) holds, and if and only if WSLE holds at `F`.
* `isInClosure_of_not_hasFiniteAlgebraicDistance`: Lemma 9.11.8.
* `isInClosure_of_isClassO_of_hasPropertyM` and `isBiClosed_of_isClassO_of_hasPropertyM`: Corollary 9.46.3. A field of (O) with M is bi-closed, so `τ(F) = 1`.
* `isClassO_of_not_hasPropertyM` and `not_hasPropertyM_of_isClassO_of_not_isBiClosed`: Corollary 9.46.4, parts 1 and 2.
* `propertyMSecondLevelAlgebraicCellFour_iff_propertyMClassO`, `propertyMSecondLevelAlgebraic_iff_propertyMClassO` and `propertyMSecondLevel_iff_propertyMClassO`: Theorem 9.46.5, part 1.
* `propertyMClassO_iff`: Theorem 9.46.5, part 2. M holds on (O) if and only if (O2) is empty, (N1) holds and (N2) holds.
* `propertyMSecondLevelAlgebraicCellFour_iff` and `propertyMSecondLevel_iff`: cell 4, and Part T5-R, are equivalent to "(O2) is empty, (N1) and (N2)".
* `propertyMClassO_of_classOEmpty` and `isClassOOneBi_of_propertyMSecondLevelAlgebraic`: Theorem 9.46.5, part 3.

## What is not proved

* The statements "(O2) is empty" (`ClassOTwoEmpty`, Question 9.11.18), (N1) (`ClassONOne`) and (N2) (`ClassONTwo`) are open. So cell 4, the case of algebraic type (box A3) and Part T5-R (box A1) are open.
* Theorem 9.46.5, part 4 (the finiteness FIN and the classes (O1-K) and (O1-W)), and Parts C and D of Section 9.46 are not in this file.
* Step A is proved for `w ∈ F` only, with the transcendence of `y` over `k(x, w)` as a hypothesis. This is the case that Proposition 9.46.1, part 2, uses.

## References

* The handbook, Volume 9, Section 9.46 (Proposition 9.46.1, Corollaries 9.46.2 to 9.46.4, Theorem 9.46.5), Definitions 9.8.1 and 9.10.15, Lemmas 9.8.2, 9.8.5 and 9.11.8, Proposition 9.8.6, Theorem 9.10.16 and Corollary 9.11.9.
-/

universe u

open IntermediateField Polynomial

namespace Singularity

namespace T5ClassO

open T5Bridge T5Assembly T5Termination T1DescentAssembly T5CellThree

/-! ### The words -/

section Words

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k F) in
/-- **The field `F` lies in the closure `cl(B)`** (Volume 9, Definition 9.8.1 and Lemma 9.8.2, part 3, of the handbook). For each `a ∈ F`, the distance of `ι a` from `B^ac` is infinite. -/
def IsInClosure (W : ValuationSubring Ω) (B : IntermediateField k Ω) : Prop :=
  ∀ a : F, ¬ HasFiniteAlgebraicDistance W B (algebraMap F Ω a)

variable (k) in
/-- **Bi-closed data** (Volume 9, Section 9.46 of the handbook). `F ⊆ cl(t₁) ∩ cl(t₂)`. -/
def IsBiClosed (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) : Prop :=
  IsInClosure k F W (baseIn k Ω x t₁) ∧ IsInClosure k F W (baseIn k Ω x t₂)

variable (k) in
/-- **The invariant `τ(F)` is 1** (Volume 9, Definition 9.8.1, in the form of Lemma 9.8.5 and Proposition 9.8.6, of the handbook). `F ⊆ cl(t₁)` or `F ⊆ cl(t₂)`. Its negation is the statement `τ(F) = 2`. -/
def HasTauOne (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) : Prop :=
  IsInClosure k F W (baseIn k Ω x t₁) ∨ IsInClosure k F W (baseIn k Ω x t₂)

variable (k) in
/-- **The class (O)** (Volume 9, Definition 9.10.15 of the handbook). The field `F` lies in cell 4: the data of Part T5-R, `λ₁ < ∞`, `t₂` of algebraic type over `k(x, t₁)`, and no good pair generates `F`. The closure form (C) of Target T4 fails for each `t ∈ Ω`, and `F` has no datum of Theorem 9.4.6. -/
def IsClassO (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F)
    (t₁ t₂ : F) : Prop :=
  IsRationalSecondLevel k V x t₁ t₂ ∧ HasFiniteDistance V (adjoin k (Set.range x)) t₁ ∧
    IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ ∧
    (∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) ∧
    (¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∧ ¬ IsDescentDatum k F W

variable (k) in
/-- **The class (O2)** (Volume 9, Theorem 9.11.17 of the handbook). The fields of (O) with `τ(F) = 2`. -/
def IsClassOTwo (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F)
    (t₁ t₂ : F) : Prop :=
  IsClassO k V W x t₁ t₂ ∧ ¬ HasTauOne k W x t₁ t₂

variable (k) in
/-- **The class (O1-bi)** (Volume 9, Section 9.46 of the handbook). The fields of (O) whose data are bi-closed. -/
def IsClassOOneBi (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F)
    (t₁ t₂ : F) : Prop :=
  IsClassO k V W x t₁ t₂ ∧ IsBiClosed k W x t₁ t₂

/-- Bi-closed data have `τ(F) = 1`. -/
theorem IsBiClosed.hasTauOne {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (h : IsBiClosed k W x t₁ t₂) : HasTauOne k W x t₁ t₂ :=
  Or.inl h.1

end Words

/-! ### The statements -/

section Statements

/-- **The class (O) is empty** (Volume 9, Section 9.46 of the handbook). In the data of Part T5-R, no field lies in (O). This is a definition of a proposition, not an axiom. It is open. It is equivalent to WSLE (`classOEmpty_iff_weakSecondLevelExchange`). -/
def ClassOEmpty (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), ¬ IsClassO k V W x t₁ t₂

/-- **M holds on the class (O)** (Volume 9, Theorem 9.46.5, part 1, of the handbook). This is a definition of a proposition, not an axiom. It is open. It is equivalent to cell 4 of the case of algebraic type (`propertyMSecondLevelAlgebraicCellFour_iff_propertyMClassO`). -/
def PropertyMClassO (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ → HasPropertyM k V

/-- **The class (O2) is empty** (Volume 9, Question 9.11.18 and Theorem 9.46.5, part 2, of the handbook). No field of (O) has `τ(F) = 2`. This is a definition of a proposition, not an axiom. It is open. -/
def ClassOTwoEmpty (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), ¬ IsClassOTwo k V W x t₁ t₂

/-- **The statement (N1)** (Volume 9, Section 9.46 of the handbook). The data of each field of (O) with `τ(F) = 1` are bi-closed. This is a definition of a proposition, not an axiom. It is open. -/
def ClassONOne (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ →
        HasTauOne k W x t₁ t₂ → IsBiClosed k W x t₁ t₂

/-- **The statement (N2)** (Volume 9, Section 9.46 of the handbook). M(`F`) holds for each field `F` of (O1-bi). This is a definition of a proposition, not an axiom. It is open. -/
def ClassONTwo (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOneBi k V W x t₁ t₂ → HasPropertyM k V

/-- **The termination on the class (O) at `τ = 1`** (the statement (TERM) of Definition 9.24.17 of the handbook, restricted to the fields of (O) with `τ(F) = 1`, as in Corollary 9.66.14 and Corollary 9.71.12, part 3). For each field of (O) with `τ(F) = 1` there are `t₁', t₂' ∈ N₂` such that `N₂` is the henselization of `k(x, t₁', t₂')` and `t₂'` is dense or of transcendental type over the henselization of `k(x, t₁')`.

This is a definition of a proposition, not an axiom. It is open. The full statements `Singularity.T5Assembly.AlgebraicTypeTermination` and `Singularity.T5Termination.AlgebraicTypeTerminationCellFour` are false at `τ = 1` (handbook Theorem 9.71.8). This statement asks (TERM) only on the class (O), and the handbook keeps it as a hypothesis on this class. Together with `Singularity.T5HenselDescent.AlgebraicTypeTerminationTauTwo` it is the live form of (TERM). -/
def AlgebraicTypeTerminationClassOTauOne (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ →
        HasTauOne k W x t₁ t₂ →
          ∃ t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
            ∃ t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
              IsHenselizationIn W.valuation
                (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
                (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
              IsGoodOver W
                (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
                t₂'

end Statements

/-! ### Part A: exchange pairs and the class (O) -/

section PartA

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Step A** (Volume 9, Proposition 9.46.1, part 1, of the handbook, for `w ∈ F`). In the data of Part T5-R with `λ₁ < ∞`, let `w ∈ F`, let `y ∈ N₂ = F^h` be transcendental over `B = k(x, w)` with `F ⊆ h(B(y))`, and let `y` be good over `B`. Then the closure form (C) holds for some `t ∈ Ω`, or `F` has a datum of Theorem 9.4.6. If `y` is dense over `B`, then (C) holds for `ι w`. If not, then the distance of `y` from `B^ac` is finite, so `(w, y)` is an exchange pair. -/
theorem closure_or_isDescentDatum_of_isGoodOver (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) {w : F} {y : Ω}
    (hyN : y ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hy : Transcendental (baseIn k Ω x w) y)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (baseIn k Ω x w ⊔ adjoin k {y}))
    (hg : IsGoodOver W (baseIn k Ω x w) y) :
    (∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∨ IsDescentDatum k F W := by
  by_cases hfd : HasFiniteDistance W (baseIn k Ω x w) y
  · have harch : ∀ e z : Ω, W.valuation e < 1 → z ≠ 0 →
        ∃ n : ℕ, W.valuation e ^ n < W.valuation z :=
      fun _ _ he hz => exists_valuation_pow_lt_of_comap_eq hW hV he hz
    obtain ⟨-, hdist⟩ := T5SettingS.transcendental_and_hasFiniteAlgebraicDistance harch hfd
      (hg.resolve_left (not_not.2 hfd))
    exact closure_or_isDescentDatum_of_isExchangePair hp hW hk hV hd hlam
      ⟨hyN, hy, hle, Or.inl hg, fun _ => hdist⟩
  · exact Or.inl ⟨_, isCompleteOverFirstLevelIn_of_dense hW hV hd hle hfd⟩

/-- **No field of (O) has an exchange pair** (Volume 9, Proposition 9.46.1, part 3, of the handbook). An exchange pair gives (C) or a datum of Theorem 9.4.6 (`Singularity.T5CellThree.closure_or_isDescentDatum_of_isExchangePair`), and a field of (O) has neither. -/
theorem not_isExchangePair_of_isClassO (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassO k V W x t₁ t₂) (u : F) (v : Ω) : ¬ IsExchangePair k W x u v := fun hpair =>
  (closure_or_isDescentDatum_of_isExchangePair hp hW hk hV hO.1 hO.2.1 hpair).elim hO.2.2.2.2.1
    hO.2.2.2.2.2

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **A field of cell 4 outside (O) has (C) or a datum of Theorem 9.4.6** (Volume 9, Definition 9.10.15 of the handbook). -/
theorem closure_or_isDescentDatum_of_not_isClassO (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (hno : ∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) (hO : ¬ IsClassO k V W x t₁ t₂) :
    (∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∨ IsDescentDatum k F W := by
  by_contra h
  exact hO ⟨hd, hlam, ha, hno, fun hC => h (Or.inl hC), fun hD => h (Or.inr hD)⟩

/-- **WSLE holds at each field of the data outside (O)** (Volume 9, Corollary 9.46.2, part 2, of the handbook). In the data of Part T5-R with `λ₁ < ∞` and `t₂` of algebraic type, let `F` not lie in (O). Then (C) holds, or `F` has a datum of Theorem 9.4.6. In cell 3 a good pair that generates `F` is an exchange pair (Lemma L1), and Proposition 9.46.1, part 2, applies. -/
theorem closure_or_isDescentDatum_of_not_isClassO' (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (hO : ¬ IsClassO k V W x t₁ t₂) :
    (∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∨ IsDescentDatum k F W := by
  by_cases hg : ∃ u v : F, IsGeneratingGoodPair k V x u v
  · obtain ⟨u, v, huv⟩ := hg
    exact closure_or_isDescentDatum_of_isExchangePair hp hW hk hV hd hlam
      (isExchangePair_of_isGeneratingGoodPair hW huv)
  · exact closure_or_isDescentDatum_of_not_isClassO hd hlam ha
      (fun u v huv => hg ⟨u, v, huv⟩) hO

/-- **(C) or a datum of Theorem 9.4.6 gives M(`F`)** (Volume 9, Theorem 9.10.16, part 1, of the handbook). The closure form (C) gives M(`F`) by Target T4 (`Singularity.T4Final.propertyMCompleteFirstLevelClosure_holds`), and a datum of Theorem 9.4.6 gives M(`F`) by the descent (`Singularity.T5Descent.t5DescentHypotheses_holds`). -/
theorem hasPropertyM_of_closure_or_isDescentDatum (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (h : (∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∨ IsDescentDatum k F W) :
    HasPropertyM k V := by
  rcases h with ⟨t, hC⟩ | ⟨B, η, hηN, hle, hdist, hM⟩
  · exact T4Final.propertyMCompleteFirstLevelClosure_holds p hp k F Ω (isFunctionField hd) V hk hV
      W hW m 2 x t (pos_of_isRationalSecondLevel hk hV hd) (by norm_num) (trdeg_eq hk hd) hC
  · exact (T5Descent.t5DescentHypotheses_holds p).descent hp k F Ω V W hW hk hV
      (isFunctionField hd) B η hηN (T5SettingS.transcendental_of_hasFiniteAlgebraicDistance hdist)
      hle hdist hM

/-- **Cell 4 outside (O) has M** (Volume 9, Theorem 9.10.16, part 1, of the handbook). -/
theorem hasPropertyM_of_not_isClassO (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (hno : ∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) (hO : ¬ IsClassO k V W x t₁ t₂) :
    HasPropertyM k V :=
  hasPropertyM_of_closure_or_isDescentDatum hp hW hk hV hd
    (closure_or_isDescentDatum_of_not_isClassO hd hlam ha hno hO)

/-- **Where M fails in cell 4** (Volume 9, Corollary 9.46.4, part 1, of the handbook). If `F` lies in cell 4 and M(`F`) fails, then `F` lies in (O). -/
theorem isClassO_of_not_hasPropertyM (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (hno : ∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) (hM : ¬ HasPropertyM k V) :
    IsClassO k V W x t₁ t₂ :=
  not_not.1 fun hO => hM (hasPropertyM_of_not_isClassO hp hW hk hV hd hlam ha hno hO)

end PartA

/-! ### Lemma 9.11.8 and Corollary 9.46.3 -/

section Closure

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  [Algebra F Ω] [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

omit [IsAlgClosed Ω] in
/-- **The distance from `B^ac` is the distance from the algebraic closure of `B` in `Ω`.** -/
theorem hasFiniteDistance_algebraicClosure_iff (B : IntermediateField k Ω) (z : Ω) :
    HasFiniteDistance W ((algebraicClosure B Ω).restrictScalars k) z ↔
      HasFiniteAlgebraicDistance W B z := by
  unfold HasFiniteDistance HasFiniteAlgebraicDistance
  simp only [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

/-- **Lemma 9.11.8** (the distance condition off `cl(B)`, Volume 9 of the handbook). Let the rank of `W` be one, let `η ∈ Ω`, and let `F ⊆ h(B(η))`. If the distance of `η` from `B^ac` is infinite, then `F ⊆ cl(B)`. The algebraic closure `D` of `B` in `Ω` has `F ⊆ h(D(η))`, and `η` lies in the closure of `D`, so `h(D(η))` does too (`Singularity.T5SettingS.not_hasFiniteDistance_of_mem_henselization`). -/
theorem isInClosure_of_not_hasFiniteAlgebraicDistance
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {B : IntermediateField k Ω} {η : Ω}
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (B ⊔ adjoin k {η}))
    (hη : ¬ HasFiniteAlgebraicDistance W B η) : IsInClosure k F W B := by
  intro a ha
  set D : IntermediateField k Ω := (algebraicClosure B Ω).restrictScalars k
  have hBD : B ≤ D := fun b hb => by
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨b, hb⟩ : B)
  have hz : algebraMap F Ω a ∈ henselization W.valuation (D ⊔ adjoin k {η}) :=
    henselization_mono (sup_le_sup_right hBD _) (hle (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩))
  exact T5SettingS.not_hasFiniteDistance_of_mem_henselization harch hz
    ((hasFiniteDistance_algebraicClosure_iff B η).not.2 hη)
    ((hasFiniteDistance_algebraicClosure_iff B _).2 ha)

omit [IsAlgClosed Ω] in
/-- If `F = k(x, s, η)`, then `ι F = k(x, s)(ι η)`. -/
theorem fieldRange_eq_baseIn_sup {s η : F}
    (htop : adjoin k (insert η (insert s (Set.range x))) = ⊤) :
    (IsScalarTower.toAlgHom k F Ω).fieldRange = baseIn k Ω x s ⊔ adjoin k {algebraMap F Ω η} := by
  rw [show algebraMap F Ω η = IsScalarTower.toAlgHom k F Ω η from rfl, baseIn_sup_eq_map, htop,
    AlgHom.fieldRange_eq_map]

/-- **A finite distance gives a datum of Theorem 9.4.6.** Let M(`F`) hold, let `F = k(x, s, η)`, and let the distance of `ι η` from `k(x, s)^ac` be finite. Then `(k(x, s), ι η)` is a datum of Theorem 9.4.6. -/
theorem isDescentDatum_of_hasPropertyM (hW : W.comap (algebraMap F Ω) = V) (hM : HasPropertyM k V)
    {s η : F} (htop : adjoin k (insert η (insert s (Set.range x))) = ⊤)
    (hfin : HasFiniteAlgebraicDistance W (baseIn k Ω x s) (algebraMap F Ω η)) :
    IsDescentDatum k F W := by
  have hK := fieldRange_eq_baseIn_sup (Ω := Ω) htop
  refine ⟨adjoin k (insert s (Set.range x)), algebraMap F Ω η, algebraMap_mem_henselization η,
    ?_, hfin, ?_⟩
  · exact hK.le.trans (T5SettingS.le_henselization W _)
  · let e : F ≃ₐ[k] ↥(baseIn k Ω x s ⊔ adjoin k {algebraMap F Ω η}) :=
      IntermediateField.topEquiv.symm.trans ((IntermediateField.equivOfEq htop.symm).trans
        ((IntermediateField.equivMap _ (IsScalarTower.toAlgHom k F Ω)).trans
          (IntermediateField.equivOfEq (baseIn_sup_eq_map x s η).symm)))
    refine T5Perturb.hasPropertyM_of_algEquiv e (fun z => ?_) hM
    show algebraMap F Ω z ∈ W ↔ z ∈ V
    rw [← hW]
    exact Iff.rfl

/-- **Corollary 9.46.3, one side** (Volume 9 of the handbook, through Corollary 9.11.9, part 1). Let the rank of `V` be one, let `F` have no datum of Theorem 9.4.6, let M(`F`) hold, and let `F = k(x, s, η)`. Then `F ⊆ cl(s)`. -/
theorem isInClosure_of_hasPropertyM [Algebra.IsAlgebraic F Ω] (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hno : ¬ IsDescentDatum k F W) (hM : HasPropertyM k V) {s η : F}
    (htop : adjoin k (insert η (insert s (Set.range x))) = ⊤) :
    IsInClosure k F W (baseIn k Ω x s) := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  refine isInClosure_of_not_hasFiniteAlgebraicDistance harch (η := algebraMap F Ω η) ?_
    fun h => hno (isDescentDatum_of_hasPropertyM hW hM htop h)
  rw [← fieldRange_eq_baseIn_sup htop]
  exact T5SettingS.le_henselization W _

/-- **Corollary 9.46.3** (M on (O) forces the data to be bi-closed, Volume 9 of the handbook). Let `F` lie in (O), and let M(`F`) hold. Then `F ⊆ cl(t₁) ∩ cl(t₂)`. -/
theorem isBiClosed_of_isClassO_of_hasPropertyM [Algebra.IsAlgebraic F Ω] {t₁ t₂ : F}
    (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂)
    (hM : HasPropertyM k V) : IsBiClosed k W x t₁ t₂ := by
  have htop := hO.1.2.2.2.2.2.2
  refine ⟨isInClosure_of_hasPropertyM hW hV hO.2.2.2.2.2 hM htop,
    isInClosure_of_hasPropertyM hW hV hO.2.2.2.2.2 hM (η := t₁) ?_⟩
  rwa [Set.insert_comm]

/-- **Corollary 9.46.3, the form with `τ`.** A field of (O) with M has `τ(F) = 1`, so it is not in (O2). -/
theorem not_isClassOTwo_of_hasPropertyM [Algebra.IsAlgebraic F Ω] {t₁ t₂ : F}
    (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1) (hM : HasPropertyM k V) :
    ¬ IsClassOTwo k V W x t₁ t₂ := fun hO =>
  hO.2 (isBiClosed_of_isClassO_of_hasPropertyM hW hV hO.1 hM).hasTauOne

/-- **Corollary 9.46.4, part 2** (Volume 9 of the handbook). If `F` lies in (O) and the data are not bi-closed, then M(`F`) fails. -/
theorem not_hasPropertyM_of_isClassO_of_not_isBiClosed [Algebra.IsAlgebraic F Ω] {t₁ t₂ : F}
    (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂)
    (hb : ¬ IsBiClosed k W x t₁ t₂) : ¬ HasPropertyM k V := fun hM =>
  hb (isBiClosed_of_isClassO_of_hasPropertyM hW hV hO hM)

end Closure

/-! ### Corollary 9.46.2, part 3: the case `τ(F) = 2` -/

section TauTwo

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Corollary 9.46.2, part 3, (i) if and only if (iii)** (Volume 9 of the handbook, with Remark 9.19.1). Let `F` lie in cell 4 with `τ(F) = 2`. Then `F` is not in (O) if and only if M(`F`) holds. -/
theorem not_isClassO_iff_hasPropertyM_of_not_hasTauOne (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (hno : ∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) (hτ : ¬ HasTauOne k W x t₁ t₂) :
    ¬ IsClassO k V W x t₁ t₂ ↔ HasPropertyM k V :=
  ⟨hasPropertyM_of_not_isClassO hp hW hk hV hd hlam ha hno, fun hM hO =>
    not_isClassOTwo_of_hasPropertyM hW hV hM ⟨hO, hτ⟩⟩

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **Corollary 9.46.2, part 3, (i) if and only if (ii)** (Volume 9 of the handbook). Let `F` lie in cell 4. Then `F` is not in (O) if and only if WSLE holds at `F`: (C) holds, or `F` has a datum of Theorem 9.4.6. -/
theorem not_isClassO_iff_closure_or_isDescentDatum (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂)
    (hno : ∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) :
    ¬ IsClassO k V W x t₁ t₂ ↔
      (∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∨ IsDescentDatum k F W :=
  ⟨closure_or_isDescentDatum_of_not_isClassO hd hlam ha hno, fun h hO =>
    h.elim hO.2.2.2.2.1 hO.2.2.2.2.2⟩

end TauTwo

/-! ### Corollary 9.46.2 and Theorem 9.46.5 -/

section Reduction

variable {p : ℕ}

/-- **Corollary 9.46.2, part 1** (Volume 9 of the handbook). SLE gives that the class (O) is empty: a field of (O) has no exchange pair (Proposition 9.46.1, part 3).

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The live form is `classOEmpty_iff_weakSecondLevelExchange`. -/
theorem classOEmpty_of_secondLevelExchange (hE : SecondLevelExchange.{u} p) :
    ClassOEmpty.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
  obtain ⟨u, v, hpair⟩ := hE hp k F Ω V W hW hk hV m x t₁ t₂ hO.1 hO.2.1 hO.2.2.1
  exact not_isExchangePair_of_isClassO hp hW hk hV hO u v hpair

/-- **Corollary 9.46.2, part 2** (Volume 9 of the handbook). The class (O) is empty if and only if WSLE holds. -/
theorem classOEmpty_iff_weakSecondLevelExchange :
    ClassOEmpty.{u} p ↔ WeakSecondLevelExchange.{u} p := by
  constructor
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hlam ha
    exact closure_or_isDescentDatum_of_not_isClassO' hp hW hk hV hd hlam ha
      (h hp k F Ω V W hW hk hV m x t₁ t₂)
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
    exact (h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1 hO.2.1 hO.2.2.1).elim hO.2.2.2.2.1
      hO.2.2.2.2.2

/-- **Theorem 9.46.5, part 1, cell 4** (Volume 9 of the handbook). Cell 4 of the case of algebraic type holds if and only if M holds on each field of (O). A field of (O) lies in cell 4. Conversely, a field of cell 4 outside (O) has M by Theorem 9.10.16, part 1, with `Ω` the algebraic closure of `F`. -/
theorem propertyMSecondLevelAlgebraicCellFour_iff_propertyMClassO :
    PropertyMSecondLevelAlgebraicCellFour.{u} p ↔ PropertyMClassO.{u} p := by
  constructor
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W _ hk hV m x t₁ t₂ hO
    exact h hp k F V hk hV m x t₁ t₂ hO.1 hO.2.1 hO.2.2.1 hO.2.2.2.1
  · intro h hp k F _ _ _ _ _ V hk hV m x t₁ t₂ hd hlam ha hno
    obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure F) V
    by_cases hO : IsClassO k V W x t₁ t₂
    · exact h hp k F (AlgebraicClosure F) V W hW hk hV m x t₁ t₂ hO
    · exact hasPropertyM_of_not_isClassO hp hW hk hV hd hlam ha hno hO

/-- **Theorem 9.46.5, part 1, the case of algebraic type** (Volume 9 of the handbook). The case of algebraic type of Part T5-R holds if and only if M holds on each field of (O). -/
theorem propertyMSecondLevelAlgebraic_iff_propertyMClassO :
    PropertyMSecondLevelAlgebraic.{u} p ↔ PropertyMClassO.{u} p :=
  propertyMSecondLevelAlgebraic_iff_cellFour.trans
    propertyMSecondLevelAlgebraicCellFour_iff_propertyMClassO

/-- **Theorem 9.46.5, part 1** (Volume 9 of the handbook). Part T5-R holds if and only if M holds on each field of (O). The case of transcendental type is proved (`Singularity.T5Transcendental.propertyMSecondLevelTranscendental_holds`). -/
theorem propertyMSecondLevel_iff_propertyMClassO :
    PropertyMSecondLevel.{u} p ↔ PropertyMClassO.{u} p := by
  rw [← propertyMSecondLevelAlgebraic_iff_propertyMClassO]
  exact ⟨propertyMSecondLevelAlgebraic_of_secondLevel, fun h => propertyMSecondLevel_of_cases h
    (T5Transcendental.propertyMSecondLevelTranscendental_holds p)⟩

/-- **Theorem 9.46.5, part 2** (Volume 9 of the handbook). M holds on each field of (O) if and only if (O2) is empty, (N1) holds and (N2) holds. The forward direction is Corollary 9.46.3. For the converse, a field of (O) has `τ(F) = 1` because (O2) is empty, so its data are bi-closed by (N1), and (N2) gives M. -/
theorem propertyMClassO_iff :
    PropertyMClassO.{u} p ↔ ClassOTwoEmpty.{u} p ∧ ClassONOne.{u} p ∧ ClassONTwo.{u} p := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
      exact not_isClassOTwo_of_hasPropertyM hW hV (h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1) hO
    · intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO _
      exact isBiClosed_of_isClassO_of_hasPropertyM hW hV hO
        (h hp k F Ω V W hW hk hV m x t₁ t₂ hO)
    · intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
      exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1
  · rintro ⟨h2, h1, hb⟩ hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
    have hτ : HasTauOne k W x t₁ t₂ :=
      not_not.1 fun hτ => h2 hp k F Ω V W hW hk hV m x t₁ t₂ ⟨hO, hτ⟩
    exact hb hp k F Ω V W hW hk hV m x t₁ t₂ ⟨hO, h1 hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ⟩

/-- **The reduction of cell 4** (Volume 9, Theorem 9.46.5, parts 1 and 2, of the handbook). Cell 4 of the case of algebraic type holds if and only if (O2) is empty, (N1) holds and (N2) holds. -/
theorem propertyMSecondLevelAlgebraicCellFour_iff : PropertyMSecondLevelAlgebraicCellFour.{u} p ↔
    ClassOTwoEmpty.{u} p ∧ ClassONOne.{u} p ∧ ClassONTwo.{u} p :=
  propertyMSecondLevelAlgebraicCellFour_iff_propertyMClassO.trans propertyMClassO_iff

/-- **The reduction of Part T5-R** (Volume 9, Theorem 9.46.5, parts 1 and 2, of the handbook). Part T5-R holds if and only if (O2) is empty, (N1) holds and (N2) holds. -/
theorem propertyMSecondLevel_iff : PropertyMSecondLevel.{u} p ↔
    ClassOTwoEmpty.{u} p ∧ ClassONOne.{u} p ∧ ClassONTwo.{u} p :=
  propertyMSecondLevel_iff_propertyMClassO.trans propertyMClassO_iff

/-- **Theorem 9.46.5, part 3, the empty class** (Volume 9 of the handbook). If (O) is empty, then M holds on (O), so the case of algebraic type holds. -/
theorem propertyMClassO_of_classOEmpty (h : ClassOEmpty.{u} p) : PropertyMClassO.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
  exact absurd hO (h hp k F Ω V W hW hk hV m x t₁ t₂)

/-- **Theorem 9.46.5, part 3, the last claim** (Volume 9 of the handbook). If the case of algebraic type holds, then each field of (O) lies in (O1-bi), and M holds on it. -/
theorem isClassOOneBi_of_propertyMSecondLevelAlgebraic (h : PropertyMSecondLevelAlgebraic.{u} p)
    (hp : p.Prime) {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (hO : IsClassO k V W x t₁ t₂) : IsClassOOneBi k V W x t₁ t₂ ∧ HasPropertyM k V := by
  have hM :=
    propertyMSecondLevelAlgebraic_iff_propertyMClassO.1 h hp k F Ω V W hW hk hV m x t₁ t₂ hO
  exact ⟨⟨hO, isBiClosed_of_isClassO_of_hasPropertyM hW hV hO hM⟩, hM⟩

/-- **The full termination on cell 4 gives the termination on (O) at `τ = 1`.** A field of (O) lies in cell 4.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). -/
theorem algebraicTypeTerminationClassOTauOne_of_cellFour
    (h : AlgebraicTypeTerminationCellFour.{u} p) : AlgebraicTypeTerminationClassOTauOne.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO _
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1 hO.2.1 hO.2.2.1 hO.2.2.2.1

end Reduction

end T5ClassO

end Singularity
