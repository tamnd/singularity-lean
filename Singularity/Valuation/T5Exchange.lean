/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ClassO
import Singularity.Valuation.T5ExchangeData
import Singularity.Valuation.T5ExchangeTransType
import Singularity.Valuation.T4TaylorBound

/-!
# The exchange property on the class (O) with `τ(F) = 1`

This file is a step to Target T5 of the milestone S13 (issue #678), box G8 of the plan. It formalizes the links of the exchange property (EX) of the closure operator `u ↦ cl(u)` to the reduction of cell 4 of Section 9.46 of the handbook (Volume 9).

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The form of the exchange property

The exchange property is stated only on the fields of the class (O) with `τ(F) = 1` (`ExchangeOnClassO`). The form for all data of Part T5-R with `τ(F) = 1` is false: there are data of Part T5-R with `τ(F) = 1` where the exchange fails at `(t₁, t₂)` (research note on (EX), Theorem EX.7, not yet refereed). Remark 9.55.4 states that (N1) is an exchange property, and that the exchange fails in general (Temkin).

Under the termination statement (TERM) on the fields of (O) with `τ(F) = 1` (`Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne`) and the transitivity of the closure (`ClosureAbsorption`, Lemma 9.8.2, part 1), `ExchangeOnClassO` is equivalent to the statement "no field of (O) has `τ(F) = 1`" (`exchangeOnClassO_iff_classOTauOneEmpty`). So `ExchangeOnClassO` is a restatement of the open target on `τ(F) = 1`. It is not a reduction to an easier statement.

## The words

We fix an algebraically closed field `Ω` that is algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`, the embedding `ι : F → Ω`, the set `S = ι x`, the field `K₀ = k(S)` and the henselization `N₂ = h(ι F)` of `ι F` in `Ω`.

* **The closure** (`MemClosure`, Definition 9.8.1 and Lemma 9.8.2, part 3). For a subfield `B` of `Ω`, `y ∈ cl(B)` if the distance of `y` from `B^ac` is infinite. Then `cl(w)` is `cl(K₀(w))`, and `cl(∅)` is `cl(K₀)`.
* **The exchange at a field** (`HasExchange`). For `y, w ∈ N₂`: if `y ∈ cl(w)` and `y ∉ cl(∅)`, then `w ∈ cl(y)`.
* **The statements** (`ExchangeOnClassO`, `ClassOTauOneEmpty`, `ClosureAbsorption`). The exchange holds on each field of (O) with `τ(F) = 1`; no field of (O) has `τ(F) = 1`; the closure is transitive. These are definitions of propositions, not axioms.

## Main results

* `memClosure_of_mem_henselization`: if each element of `L` is in `cl(B)`, then each element of `h(L)` is in `cl(B)` (Lemma 4.5.1 and Lemma 9.8.2, part 1, in the form for a henselization).
* `not_hasFiniteDistance_of_isGoodOver_of_memClosure`: a good element in the closure is dense (Lemma 9.6.1, part 1, through `Singularity.T5SettingS.transcendental_and_hasFiniteAlgebraicDistance`).
* `hasFiniteAlgebraicDistance_of_mem_henselization`: Proposition 9.8.6 in `N₂`. An element of `N₂` with a finite distance from `K₀` is not in `cl(∅)`. The proof uses the algebraic maximality of `h(K₀)` (Section 3.55, fact (M1)), the transcendental type (Proposition 9.5.57, part 2) and Lemma P1.
* `isCompleteOverFirstLevelIn_of_dense_of_mem`: the closure form (C) of Target T4 at an element `t ∈ N₂` from a dense element (Lemma 3.57.1 and Corollary 9.4.8).
* `isBiClosed_of_hasExchange` and `classONOne_of_exchangeOnClassO`: the exchange gives (N1).
* `propertyMSecondLevel_iff_of_exchangeOnClassO`: under the exchange, Part T5-R is equivalent to "(O2) is empty" and (N2) (Theorem 9.46.5, part 2).
* `false_of_hasExchange_of_termination` and `classOTauOneEmpty_of_exchangeOnClassO`: the exchange, (TERM) and the transitivity give that no field of (O) has `τ(F) = 1`.
* `exchangeOnClassO_iff_classOTauOneEmpty`: under (TERM) and the transitivity, the exchange is equivalent to "no field of (O) has `τ(F) = 1`".
* `classOEmpty_of_classOTauOneEmpty`, `propertyMSecondLevel_of_exchangeOnClassO` and `propertyMSecondLevel_of_exchangeOnClassO'`: with "(O2) is empty", Part T5-R holds (Theorem 9.46.5, parts 1 and 3).

## What is not proved

* `ExchangeOnClassO` and `ClassOTauOneEmpty` are open. The research note on (EX) shows that the exchange cannot be weakened to a statement on all data of Part T5-R with `τ(F) = 1`.
* `ClosureAbsorption` (Lemma 9.8.2, part 1) is not proved in this file. `Singularity.T5ClosureAbsorption.closureAbsorption` proves it, and `Singularity.T5ClosureAbsorption` gives the theorems of this file without this hypothesis.
* The statement "(O2) is empty" (`Singularity.T5ClassO.ClassOTwoEmpty`) and (N2) (`Singularity.T5ClassO.ClassONTwo`) are open.
* The termination (TERM) on the fields of (O) with `τ(F) = 1` (`Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne`) is open. The full (TERM) on cell 4 (`Singularity.T5Termination.AlgebraicTypeTerminationCellFour`) is false at `τ = 1` (handbook Theorem 9.71.8), so `propertyMSecondLevel_of_exchangeOnClassO'`, which takes it as a hypothesis, is vacuous.
* The reduction of the research note through Question 3.59.15 (repair R4) is not in this file: no Lean name states Question 3.59.15.
* The link of the descent through the henselization (Section 9.60, Proposition 9.62.5) is not in this file.

## References

* The handbook, Volume 9: Definition 9.8.1, Lemma 9.8.2, Proposition 9.8.6, Lemma 9.6.1, Theorem 9.10.9, Section 9.46 (Theorem 9.46.5), Remark 9.55.4, Section 9.60 and Proposition 9.62.5.
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5Exchange

open T5Bridge T5Assembly T5Termination T1DescentAssembly T5CellThree T5ClassO

universe u

/-! ### The closure in `Ω` -/

section Closure

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **The closure `cl(B)`** (Volume 9, Definition 9.8.1 and Lemma 9.8.2, part 3, of the handbook). The element `y` lies in `cl(B)` if the distance of `y` from `B^ac` is infinite. -/
def MemClosure (W : ValuationSubring Ω) (B : IntermediateField k Ω) (y : Ω) : Prop :=
  ¬ HasFiniteAlgebraicDistance W B y

variable {W : ValuationSubring Ω}

/-- **The closure is monotone.** If `B ⊆ B'`, then `cl(B) ⊆ cl(B')`. -/
theorem MemClosure.mono {B B' : IntermediateField k Ω} (hBB' : B ≤ B') {y : Ω}
    (hy : MemClosure W B y) : MemClosure W B' y := by
  rintro ⟨e, he, hle⟩
  exact hy ⟨e, he, fun a ha => hle a (T1Perturbation.isAlgebraic_of_le hBB' ha)⟩

/-- **A limit of dense elements is dense.** If for each `y ≠ 0` there is `a` dense over `D` with `w(z - a) < w(y)`, then `z` is dense over `D`. -/
theorem not_hasFiniteDistance_of_forall_approx {D : IntermediateField k Ω} {z : Ω}
    (h : ∀ y : Ω, y ≠ 0 → ∃ a : Ω, ¬ HasFiniteDistance W D a ∧
      W.valuation (z - a) < W.valuation y) :
    ¬ HasFiniteDistance W D z := by
  rintro ⟨e, he, hle⟩
  obtain ⟨a, ha, hza⟩ := h e he
  refine ha ⟨e, he, fun c hc => ?_⟩
  by_contra hlt
  push Not at hlt
  have hzc : W.valuation (z - c) < W.valuation e := by
    rw [show z - c = (z - a) + (a - c) by ring]
    exact Valuation.map_add_lt _ hza hlt
  exact absurd (hle c hc) (not_le.2 hzc)

/-- The field `k(T ∪ {a})` is `k(T) ⊔ k(a)`. -/
theorem adjoin_insert_eq_sup (a : Ω) (T : Set Ω) :
    adjoin k (insert a T) = adjoin k T ⊔ adjoin k {a} := by
  apply le_antisymm
  · rw [adjoin_le_iff, Set.insert_subset_iff]
    refine ⟨(le_sup_right : adjoin k {a} ≤ adjoin k T ⊔ adjoin k {a})
      (subset_adjoin k {a} (Set.mem_singleton a)), fun z hz => ?_⟩
    exact (le_sup_left : adjoin k T ≤ adjoin k T ⊔ adjoin k {a}) (subset_adjoin k T hz)
  · refine sup_le (adjoin_le_iff.2 fun z hz => subset_adjoin k _ (Set.mem_insert_of_mem _ hz))
      (adjoin_le_iff.2 fun z hz => subset_adjoin k _ ?_)
    rw [Set.mem_singleton_iff.1 hz]
    exact Set.mem_insert _ _

variable [IsAlgClosed Ω]

/-- **The closure contains the henselization** (Volume 9, Lemma 9.8.2, part 1, in the form for a henselization, with Lemma 4.5.1 of the handbook). Let the rank of `W` be one. If each element of `L` lies in `cl(B)`, then each element of `h(L)` lies in `cl(B)`. Each element of `h(L)` is a limit of elements of `L`, and a limit of elements of `cl(B)` lies in `cl(B)`. -/
theorem memClosure_of_mem_henselization
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {B L : IntermediateField k Ω} (hL : ∀ a ∈ L, MemClosure W B a) {z : Ω}
    (hz : z ∈ henselization W.valuation L) : MemClosure W B z := by
  intro hfad
  rw [← hasFiniteDistance_algebraicClosure_iff] at hfad
  refine not_hasFiniteDistance_of_forall_approx (fun y hy => ?_) hfad
  obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch L hz hy
  exact ⟨c, fun h => hL c hc ((hasFiniteDistance_algebraicClosure_iff B c).1 h), hlt⟩

/-- **Box G2: a good element in the closure is dense** (Volume 9, Lemma 9.6.1, part 1, with Lemma 3.58.4 of the handbook). Let the rank of `W` be one, let `y` be dense or of transcendental type over `B`, and let `y ∈ cl(B)`. Then `y` is dense over `B`. If the distance of `y` from `B` is finite, then the type is transcendental, and the distance of `y` from `B^ac` is finite. -/
theorem not_hasFiniteDistance_of_isGoodOver_of_memClosure
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {B : IntermediateField k Ω} {y : Ω} (hg : IsGoodOver W B y) (hy : MemClosure W B y) :
    ¬ HasFiniteDistance W B y := fun hfd =>
  hy (T5SettingS.transcendental_and_hasFiniteAlgebraicDistance harch hfd
    (hg.resolve_left (not_not.2 hfd))).2

end Closure

/-! ### The statements -/

section Exchange

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **The exchange at a field** (Volume 9, Remark 9.55.4 of the handbook, in the form of the research note on (EX)). For `y, w ∈ N₂ = h(ι F)`: if `y ∈ cl(w)` and `y ∉ cl(∅)`, then `w ∈ cl(y)`. Here `cl(w)` is the closure of `k(ι x, w)` and `cl(∅)` is the closure of `k(ι x)`. -/
def HasExchange (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) : Prop :=
  ∀ y ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
    ∀ w ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      MemClosure W (adjoin k (insert w (Set.range (algebraMap F Ω ∘ x)))) y →
        ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y →
          MemClosure W (adjoin k (insert y (Set.range (algebraMap F Ω ∘ x)))) w

end Exchange

section Statements

/-- **The exchange on the fields of (O) with `τ(F) = 1`** (Volume 9, Remark 9.55.4 and Section 9.66 (in preparation) of the handbook, form (EX-O) of the research note on (EX)). For each field of the class (O) with `τ(F) = 1`, the exchange holds for all elements of `N₂ = h(ι F)`. This is a definition of a proposition, not an axiom. It is open.

The form for all data of Part T5-R with `τ(F) = 1` is false (research note on (EX), Theorem EX.7), so the statement is restricted to the class (O). Under the termination (TERM) on the fields of (O) with `τ(F) = 1` (`Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne`) and the transitivity of the closure (`ClosureAbsorption`), this statement is equivalent to "(O) has no field with `τ(F) = 1`" (`exchangeOnClassO_iff_classOTauOneEmpty`, Proposition EX.2, part 4, of the research note). So it is a restatement of the goal on `τ(F) = 1`, not a reduction to an easier statement. -/
def ExchangeOnClassO (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ →
        HasTauOne k W x t₁ t₂ → HasExchange k W x

/-- **No field of (O) has `τ(F) = 1`** (Volume 9, Section 9.46 and Section 9.66 (in preparation) of the handbook). This is a definition of a proposition, not an axiom. It is open. With "(O2) is empty" it gives that (O) is empty (`classOEmpty_of_classOTauOneEmpty`). -/
def ClassOTauOneEmpty (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), ¬ (IsClassO k V W x t₁ t₂ ∧ HasTauOne k W x t₁ t₂)

/-- **The transitivity of the closure** (Volume 9, Lemma 9.8.2, part 1, of the handbook). Let the rank of `W` be one. If `c ∈ cl(B)`, then `cl(B(c)) = cl(B)`. This is a definition of a proposition, not an axiom. The handbook proves it: the closure of an algebraically closed field of rank one is complete and algebraically closed. `Singularity.T5ClosureAbsorption.closureAbsorption` proves it in Lean. -/
def ClosureAbsorption : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (W : ValuationSubring Ω),
    (∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) →
      ∀ (B : IntermediateField k Ω) (c z : Ω), MemClosure W B c →
        MemClosure W (B ⊔ adjoin k {c}) z → MemClosure W B z

end Statements

/-! ### The data of Part T5-R in `Ω` -/

section Map

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

/-- **A finite distance in `Ω`.** Let `W ∩ F = V`. If the distance of `a` from `E` is finite, then the distance of `ι a` from `ι E` is finite. -/
theorem hasFiniteDistance_map (hW : W.comap (algebraMap F Ω) = V) {E : IntermediateField k F}
    {a : F} (h : HasFiniteDistance V E a) :
    HasFiniteDistance W (E.map (IsScalarTower.toAlgHom k F Ω)) (algebraMap F Ω a) := by
  obtain ⟨e, he, hle⟩ := h
  refine ⟨algebraMap F Ω e, (_root_.map_ne_zero _).2 he, fun c hc => ?_⟩
  obtain ⟨b, hb, rfl⟩ := (mem_map _).1 hc
  have h1 := (valuation_le_iff_of_comap_eq hW e (a - b)).1 (hle b hb)
  rw [map_sub] at h1
  exact h1

/-- The field `k(ι x)` is `ι k(x)`. -/
theorem map_adjoin_range {m : ℕ} (x : Fin m → F) :
    (adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k F Ω) =
      adjoin k (Set.range (algebraMap F Ω ∘ x)) := by
  rw [adjoin_map, ← Set.range_comp]
  rfl

/-- The field `k(ι x)` lies in `ι F`. -/
theorem adjoin_range_le_fieldRange {m : ℕ} (x : Fin m → F) :
    adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤ (IsScalarTower.toAlgHom k F Ω).fieldRange := by
  rw [← map_adjoin_range]
  intro z hz
  obtain ⟨a, -, rfl⟩ := (mem_map _).1 hz
  exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩

end Map

section Field

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- The field `k(ι x)` lies in `N₂`. -/
theorem adjoin_range_le_henselization :
    adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
  (adjoin_range_le_fieldRange x).trans (T5SettingS.le_henselization W _)

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- The field `k(ι x, t)` lies in `N₂` if `t` does. -/
theorem adjoin_insert_le_henselization {t : Ω}
    (ht : t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    adjoin k (insert t (Set.range (algebraMap F Ω ∘ x))) ≤
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := by
  rw [adjoin_le_iff, Set.insert_subset_iff]
  exact ⟨ht, fun z hz => adjoin_range_le_henselization (subset_adjoin k _ hz)⟩

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- The image of an element of `F` lies in `N₂`. -/
theorem algebraMap_mem_henselization' (a : F) :
    algebraMap F Ω a ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
  T5SettingS.le_henselization W _ (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)

omit [IsAlgClosed k] [CharP k p] in
/-- **`N₂` is immediate over `k(ι x)`.** Let `W ∩ F = V`, let the rank be one, and let `F` be immediate over `k(x)`. Then `N₂ = h(ι F)` is immediate over `k(ι x)` (Volume 9, Lemma 4.5.1 of the handbook). -/
theorem isImmediateOver_henselization (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) :
    IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x)))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have h2 := isImmediateOver_map hW hF
  rw [map_adjoin_range, ← AlgHom.fieldRange_eq_map] at h2
  exact T5SettingSMain.isImmediateOver_of_le_henselization W harch h2 le_rfl

/-- **Proposition 9.8.6 in `N₂`** (Volume 9 of the handbook, `τ` is never `0`). In the data of Part T5-R, let `y ∈ N₂` have a finite distance from `K₀ = k(ι x)`. Then the distance of `y` from `K₀^ac` is finite, so `y ∉ cl(∅)`.

The henselization `h(K₀)` is algebraically maximal (Section 3.55, fact (M1)), and `N₂` is immediate over `K₀`. If `y` is transcendental over `K₀`, then `y` has no best approximation in `K₀`, so `y` is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type (Proposition 9.5.57, part 2), and Lemma P1 bounds the distance of `y` from `K₀^ac`. If `y` is algebraic over `K₀`, then `y` has a best approximation in `h(K₀)`. So `y ∈ h(K₀)`, since `N₂` is immediate over `h(K₀)`, and then `y` is dense over `K₀`, against the hypothesis. -/
theorem hasFiniteAlgebraicDistance_of_mem_henselization (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hx : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) {y : Ω}
    (hy : y ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y) :
    HasFiniteAlgebraicDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have harch : ∀ e z : Ω, W.valuation e < 1 → z ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation z :=
    fun _ _ he hz => exists_valuation_pow_lt_of_comap_eq hW hV he hz
  have := T4TaylorBound.mulArchimedean_of_forall_pow_lt W harch
  have hkW : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k F Ω, ← valuation_eq_one_iff_of_comap_eq hW]
    exact T5Bridge.valuation_algebraMap_eq_one hk hc
  have hy0 : ∀ i, (algebraMap F Ω ∘ x) i ≠ 0 := fun i => (_root_.map_ne_zero _).2 (hx.1 i)
  have hind : HasFreeValues W (algebraMap F Ω ∘ x) := by
    intro a ha
    refine hx.2 a ?_
    rw [show laurentMonomial (algebraMap F Ω ∘ x) a = algebraMap F Ω (laurentMonomial x a) from
      (map_laurentMonomial (algebraMap F Ω) x a).symm,
      ← valuation_eq_one_iff_of_comap_eq hW] at ha
    exact ha
  have hinj : Function.Injective (MvPolynomial.aeval (R := k) (algebraMap F Ω ∘ x)) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant W hy0 hkW hind hf0
    rw [hf, map_zero, eq_comm, Valuation.zero_iff] at hd
    exact laurentMonomial_ne_zero hy0 _ hd
  have hindy : AlgebraicIndependent k (algebraMap F Ω ∘ x) :=
    algebraicIndependent_iff_injective_aeval.2 hinj
  have hmax := isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hkW hindy hind
  set K₀ := adjoin k (Set.range (algebraMap F Ω ∘ x)) with hK₀
  set N := henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange with hN
  have himm : IsImmediateOver W K₀ N := isImmediateOver_henselization hW hV hF
  have hK₀N : K₀ ≤ N := adjoin_range_le_henselization
  obtain ⟨e, he, hz⟩ := hfd
  by_cases halg : IsAlgebraic K₀ y
  · exfalso
    set H := henselization W.valuation K₀ with hH
    have hHN : H ≤ N := henselization_mono (adjoin_range_le_fieldRange x)
    obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmax
      (T1Perturbation.isAlgebraic_of_le (T5SettingS.le_henselization W K₀) halg)
    by_cases hyH : y ∈ H
    · obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch K₀ hyH he
      exact absurd (hz c hc) (not_le.2 hlt)
    · have hHimm : IsImmediateOver W H N :=
        ⟨fun z hz => let ⟨c, hc, h⟩ := himm.1 z hz; ⟨c, T5SettingS.le_henselization W K₀ hc, h⟩,
          fun z hz h1 => let ⟨c, hc, h⟩ := himm.2 z hz h1;
            ⟨c, T5SettingS.le_henselization W K₀ hc, h⟩⟩
      obtain ⟨b', hb', hlt⟩ :=
        T5Isoclinic.hasNoBestApprox_of_isImmediateOver W hHN hHimm hy hyH b b.2
      exact absurd (hb ⟨b', hb'⟩) (not_le.2 hlt)
  · have hyK₀ : y ∉ K₀ := T5ExchangeTransType.not_mem_of_transcendental halg
    have hnb := T5Isoclinic.hasNoBestApprox_of_isImmediateOver W hK₀N himm hy hyK₀
    obtain ⟨cs, hcs⟩ := T5ExchangeTransType.exists_isTranscendentalPseudoLimit harch hmax halg hnb
    refine ⟨e, he, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := T5Perturb.exists_valuation_sub_lt_of_isTranscendentalType W
      hcs.pseudoCauchy hcs.pseudoLimit hcs.transcendentalType ha
    exact (hz _ (cs n).2).trans hn.le

omit [IsAlgClosed k] [CharP k p] in
/-- **The closure form (C) from a dense element, at an element of `N₂`** (Volume 9, Lemma 3.57.1, with Corollary 9.4.8 of the handbook). In the data of Part T5-R, let `t ∈ N₂`, let `ι F ⊆ h(k(ι x, t)(η))` in `Ω`, and let `η` be dense over `k(ι x, t)`. Then the closure form (C) of Target T4 holds at `t`. -/
theorem isCompleteOverFirstLevelIn_of_dense_of_mem (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) {t η : Ω}
    (ht : t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (adjoin k (insert t (Set.range (algebraMap F Ω ∘ x))) ⊔
        adjoin k {η}))
    (hη : ¬ HasFiniteDistance W (adjoin k (insert t (Set.range (algebraMap F Ω ∘ x)))) η) :
    T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  refine ⟨hd.1, ?_, fun a z hz => ?_, fun z hz => ?_⟩
  · exact T5SettingSMain.isImmediateOver_of_le_henselization W harch
      (isImmediateOver_henselization hW hV
        (T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1))
      ((adjoin_insert_le_henselization ht).trans (T5SettingS.le_henselization W _))
  · have hnd := T5SettingS.not_hasFiniteDistance_of_mem_henselization harch
      (hle (show algebraMap F Ω a ∈ _ from AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)) hη
    exact T1CompleteCase.mem_limits_iff.1 (T5ExchangeOfLevels.not_hasFiniteDistance_iff.1 hnd)
      (W.valuation z) ((Valuation.ne_zero_iff _).2 hz)
  · obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ ht hz
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc
    exact ⟨a, hlt⟩

omit [IsAlgClosed k] [CharP k p] in
/-- **Lemma 1.1 of the research note on box G8** (Volume 9, Lemma 9.8.2, part 1, of the handbook). Let the rank of `W` be one. If `F ⊆ cl(B)`, then `N₂ ⊆ cl(B)`. -/
theorem memClosure_of_isInClosure (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    {B : IntermediateField k Ω} (hc : IsInClosure k F W B) {z : Ω}
    (hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    MemClosure W B z := by
  refine memClosure_of_mem_henselization
    (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy) (fun a ha => ?_) hz
  obtain ⟨b, rfl⟩ := AlgHom.mem_fieldRange.1 ha
  exact hc b

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- The closure `cl(t)` of an element `t ∈ F` is the closure of `k(ι x, ι t)`. -/
theorem memClosure_baseIn_iff {t : F} {z : Ω} :
    MemClosure W (baseIn k Ω x t) z ↔
      MemClosure W (adjoin k (insert (algebraMap F Ω t) (Set.range (algebraMap F Ω ∘ x)))) z := by
  rw [T5SettingS.baseIn_eq]

/-- **One half of box G8, part 1.** In the data of Part T5-R with `λ₁ < ∞`, let `F ⊆ cl(s)` with `{s, u} = {t₁, t₂}`, let the distance of `u` from `k(x)` be finite, and let the exchange hold at the field. Then `F ⊆ cl(u)`. -/
theorem isInClosure_of_hasExchange (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hEX : HasExchange k W x) {s u : F}
    (htop : adjoin k (insert s (insert u (Set.range x))) = ⊤)
    (hu : HasFiniteDistance V (adjoin k (Set.range x)) u)
    (hs : IsInClosure k F W (baseIn k Ω x s)) : IsInClosure k F W (baseIn k Ω x u) := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hfd := hasFiniteDistance_map hW hu
  rw [map_adjoin_range] at hfd
  have hnc : ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) (algebraMap F Ω u) :=
    not_not.2 (hasFiniteAlgebraicDistance_of_mem_henselization hp hW hk hV hd.1
      (T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1)
      (algebraMap_mem_henselization' u) hfd)
  have hex := hEX _ (algebraMap_mem_henselization' u) _ (algebraMap_mem_henselization' s)
    (memClosure_baseIn_iff.1 (hs u)) hnc
  exact isInClosure_of_not_hasFiniteAlgebraicDistance harch
    ((fieldRange_eq_baseIn_sup htop).le.trans (T5SettingS.le_henselization W _))
    (memClosure_baseIn_iff.2 hex)

/-- **Box G8, part 1, at a field** (Volume 9, Remark 9.55.4 and Section 9.66 (in preparation) of the handbook). Let a field of (O) have `τ(F) = 1`, and let the exchange hold at it. Then its data are bi-closed. If `F ⊆ cl(t₁)`, then the exchange at `(ι t₂, ι t₁)` gives `ι t₁ ∈ cl(t₂)`, so `F ⊆ cl(t₂)` (Lemma 9.11.8). Here `ι t₂ ∉ cl(∅)` by Proposition 9.8.6. The case `F ⊆ cl(t₂)` is the same with `λ₁ < ∞`. -/
theorem isBiClosed_of_hasExchange (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassO k V W x t₁ t₂) (hτ : HasTauOne k W x t₁ t₂) (hEX : HasExchange k W x) :
    IsBiClosed k W x t₁ t₂ := by
  have hd := hO.1
  have htop := hd.2.2.2.2.2.2
  have htop' : adjoin k (insert t₁ (insert t₂ (Set.range x))) = ⊤ := by
    rw [Set.insert_comm]
    exact htop
  have hd₂ : HasFiniteDistance V (adjoin k (Set.range x)) t₂ := by
    obtain ⟨e, he, hle⟩ := hd.2.2.2.2.2.1
    exact ⟨e, he, fun c hc => hle c (adjoin_le_iff.2
      (fun z hz => subset_adjoin k _ (Set.mem_insert_of_mem _ hz)) hc)⟩
  rcases hτ with h₁ | h₂
  · exact ⟨h₁, isInClosure_of_hasExchange hp hW hk hV hd hEX htop' hd₂ h₁⟩
  · exact ⟨isInClosure_of_hasExchange hp hW hk hV hd hEX htop hO.2.1 h₂, h₂⟩

omit [IsAlgClosed k] [CharP k p] in
/-- **The closure `cl(t₁')` contains `F`.** In box G8, part 2: let `F ⊆ cl(c)` with `c ∈ F`, let `t₁' ∈ N₂` with `t₁' ∉ cl(∅)`, and let the exchange and the transitivity of the closure hold. Then `N₂ ⊆ cl(t₁')`. The element `t₁'` lies in `cl(c)` (Lemma 1.1 of the research note), so the exchange gives `ι c ∈ cl(t₁')`, and the transitivity gives `F ⊆ cl(t₁')`. -/
theorem memClosure_of_hasExchange (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hEX : HasExchange k W x) (hA : ClosureAbsorption.{u}) {c : F}
    (hc : IsInClosure k F W (baseIn k Ω x c)) {t : Ω}
    (ht : t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hnc : ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) t) {z : Ω}
    (hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    MemClosure W (adjoin k (insert t (Set.range (algebraMap F Ω ∘ x)))) z := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  set A := adjoin k (insert t (Set.range (algebraMap F Ω ∘ x))) with hAdef
  have hex : MemClosure W A (algebraMap F Ω c) := hEX _ ht _ (algebraMap_mem_henselization' c)
    (memClosure_baseIn_iff.1 (memClosure_of_isInClosure hW hV hc ht)) hnc
  have hle : baseIn k Ω x c ≤ A ⊔ adjoin k {algebraMap F Ω c} := by
    rw [T5SettingS.baseIn_eq, adjoin_insert_eq_sup]
    refine sup_le_sup_right (adjoin_le_iff.2 fun w hw => subset_adjoin k _ ?_) _
    exact Set.mem_insert_of_mem _ hw
  refine memClosure_of_mem_henselization harch (fun a ha => ?_) hz
  obtain ⟨b, rfl⟩ := AlgHom.mem_fieldRange.1 ha
  exact hA k Ω W harch A _ _ hex (MemClosure.mono hle (hc b))

/-- **Box G8, part 2, at a field** (Volume 9, Section 9.66 (in preparation) of the handbook, Corollary G8' of the research note on box G8 with the repairs of its referee report). Let a field of (O) have `τ(F) = 1`, let the exchange hold at it, let the transitivity of the closure hold, and let `(t₁', t₂')` be a pair of `N₂` as in the termination (TERM): `N₂ = h(k(ι x, t₁', t₂'))` and `t₂'` is good over `h(k(ι x, t₁'))`. Then this is a contradiction.

The element `t₁'` is not dense over `K₀`, since otherwise (C) holds at `t₂'`. So `t₁' ∉ cl(∅)` by Proposition 9.8.6. With `F ⊆ cl(c)`, `c ∈ {t₁, t₂}`, the exchange and the transitivity give `t₂' ∈ cl(t₁')` (`memClosure_of_hasExchange`). By box G2 the element `t₂'` is dense over `h(k(ι x, t₁'))`, so over `k(ι x, t₁')`, and (C) holds at `t₁'`. This contradicts the definition of (O). -/
theorem false_of_hasExchange_of_termination (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassO k V W x t₁ t₂) (hτ : HasTauOne k W x t₁ t₂) (hEX : HasExchange k W x)
    (hA : ClosureAbsorption.{u}) {t₁' t₂' : Ω}
    (ht₁ : t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (ht₂ : t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hN : IsHenselizationIn W.valuation
      (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange))
    (hg : IsGoodOver W
      (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) t₂') :
    False := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by
    rw [hW]
    exact hV
  have hd := hO.1
  set S := Set.range (algebraMap F Ω ∘ x) with hS
  -- `ι F ⊆ h(k(ι x, t₁', t₂'))`, in both orders
  have hFN : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (adjoin k (insert t₂' (insert t₁' S))) :=
    (T5SettingS.le_henselization W _).trans (hN.le_of_isHenselianIn
      (henselization W.valuation (adjoin k (insert t₂' (insert t₁' S))))
      (isHenselizationIn_henselization W.valuation
        (adjoin k (insert t₂' (insert t₁' S)))).isHenselianIn
      (T5SettingS.le_henselization W _))
  have hFA : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (adjoin k (insert t₁' S) ⊔ adjoin k {t₂'}) := by
    rw [← adjoin_insert_eq_sup]
    exact hFN
  have hFA' : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (adjoin k (insert t₂' S) ⊔ adjoin k {t₁'}) := by
    rw [← adjoin_insert_eq_sup, Set.insert_comm]
    exact hFN
  -- `t₁' ∉ cl(∅)`
  have hfd₁ : HasFiniteDistance W (adjoin k S) t₁' := by
    by_contra hnd
    exact hO.2.2.2.2.1 ⟨t₂', isCompleteOverFirstLevelIn_of_dense_of_mem hW hV hd ht₂ hFA'
      (not_hasFiniteDistance_of_le (adjoin_le_iff.2
        fun z hz => subset_adjoin k _ (Set.mem_insert_of_mem _ hz)) hnd)⟩
  have hnc₁ : ¬ MemClosure W (adjoin k S) t₁' :=
    not_not.2 (hasFiniteAlgebraicDistance_of_mem_henselization hp hW hk hV hd.1
      (T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1) ht₁ hfd₁)
  -- `t₂' ∈ cl(t₁')`
  have hcl : MemClosure W (adjoin k (insert t₁' S)) t₂' := by
    rcases hτ with h | h
    · exact memClosure_of_hasExchange hW hV hEX hA h ht₁ hnc₁ ht₂
    · exact memClosure_of_hasExchange hW hV hEX hA h ht₁ hnc₁ ht₂
  -- box G2, and (C) at `t₁'`
  have hnd₂ : ¬ HasFiniteDistance W (adjoin k (insert t₁' S)) t₂' :=
    not_hasFiniteDistance_of_henselization hdim
      (not_hasFiniteDistance_of_isGoodOver_of_memClosure harch hg
        (MemClosure.mono (T5SettingS.le_henselization W _) hcl))
  exact hO.2.2.2.2.1 ⟨t₁', isCompleteOverFirstLevelIn_of_dense_of_mem hW hV hd ht₁ hFA hnd₂⟩

end Field

/-! ### The reductions -/

section Reduction

variable {p : ℕ}

/-- **Box G8, part 1** (Volume 9, Remark 9.55.4 and Section 9.66 (in preparation) of the handbook). The exchange on the fields of (O) with `τ(F) = 1` gives (N1). -/
theorem classONOne_of_exchangeOnClassO (hEX : ExchangeOnClassO.{u} p) : ClassONOne.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ
  exact isBiClosed_of_hasExchange hp hW hk hV hO hτ
    (hEX hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ)

/-- **Box G8, part 1, with Theorem 9.46.5, part 2** (Volume 9 of the handbook). Under the exchange on the fields of (O) with `τ(F) = 1`, Part T5-R holds if and only if (O2) is empty and (N2) holds. -/
theorem propertyMSecondLevel_iff_of_exchangeOnClassO (hEX : ExchangeOnClassO.{u} p) :
    PropertyMSecondLevel.{u} p ↔ ClassOTwoEmpty.{u} p ∧ ClassONTwo.{u} p := by
  rw [propertyMSecondLevel_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, classONOne_of_exchangeOnClassO hEX, h.2⟩⟩

/-- **Box G8, part 2** (Volume 9, Section 9.66 (in preparation) of the handbook, Corollary G8' of the research note on box G8). The exchange on the fields of (O) with `τ(F) = 1`, the termination (TERM) on these fields and the transitivity of the closure give that no field of (O) has `τ(F) = 1`. -/
theorem classOTauOneEmpty_of_exchangeOnClassO (hEX : ExchangeOnClassO.{u} p)
    (hT : AlgebraicTypeTerminationClassOTauOne.{u} p) (hA : ClosureAbsorption.{u}) :
    ClassOTauOneEmpty.{u} p := by
  rintro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ ⟨hO, hτ⟩
  obtain ⟨t₁', ht₁, t₂', ht₂, hN, hg⟩ := hT hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ
  exact false_of_hasExchange_of_termination hp hW hk hV hO hτ
    (hEX hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ) hA ht₁ ht₂ hN hg

/-- If no field of (O) has `τ(F) = 1`, then the exchange on these fields holds, with no field to check. -/
theorem exchangeOnClassO_of_classOTauOneEmpty (h : ClassOTauOneEmpty.{u} p) :
    ExchangeOnClassO.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ
  exact absurd ⟨hO, hτ⟩ (h hp k F Ω V W hW hk hV m x t₁ t₂)

/-- **The exchange is the goal on `τ(F) = 1`** (Proposition EX.2, part 4, of the research note on (EX)). Under the termination (TERM) on the fields of (O) with `τ(F) = 1` and the transitivity of the closure, the exchange on these fields holds if and only if no field of (O) has `τ(F) = 1`. -/
theorem exchangeOnClassO_iff_classOTauOneEmpty (hT : AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hA : ClosureAbsorption.{u}) : ExchangeOnClassO.{u} p ↔ ClassOTauOneEmpty.{u} p :=
  ⟨fun h => classOTauOneEmpty_of_exchangeOnClassO h hT hA, exchangeOnClassO_of_classOTauOneEmpty⟩

/-- If no field of (O) has `τ(F) = 1`, then (N1) holds, with no field to check. -/
theorem classONOne_of_classOTauOneEmpty (h : ClassOTauOneEmpty.{u} p) : ClassONOne.{u} p :=
  classONOne_of_exchangeOnClassO (exchangeOnClassO_of_classOTauOneEmpty h)

/-- If no field of (O) has `τ(F) = 1`, then (N2) holds, with no field to check: bi-closed data have `τ(F) = 1`. -/
theorem classONTwo_of_classOTauOneEmpty (h : ClassOTauOneEmpty.{u} p) : ClassONTwo.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
  exact absurd ⟨hO.1, hO.2.hasTauOne⟩ (h hp k F Ω V W hW hk hV m x t₁ t₂)

/-- **The class (O) is empty** (Volume 9, Section 9.46 of the handbook). If (O2) is empty and no field of (O) has `τ(F) = 1`, then (O) is empty. -/
theorem classOEmpty_of_classOTauOneEmpty (h1 : ClassOTauOneEmpty.{u} p)
    (h2 : ClassOTwoEmpty.{u} p) : ClassOEmpty.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
  by_cases hτ : HasTauOne k W x t₁ t₂
  · exact h1 hp k F Ω V W hW hk hV m x t₁ t₂ ⟨hO, hτ⟩
  · exact h2 hp k F Ω V W hW hk hV m x t₁ t₂ ⟨hO, hτ⟩

/-- **Part T5-R from the exchange** (Volume 9, Theorem 9.46.5, parts 1 and 3, of the handbook, with box G8, part 2). The exchange on the fields of (O) with `τ(F) = 1`, the termination (TERM) on these fields, the transitivity of the closure and "(O2) is empty" give Part T5-R. -/
theorem propertyMSecondLevel_of_exchangeOnClassO (hEX : ExchangeOnClassO.{u} p)
    (hT : AlgebraicTypeTerminationClassOTauOne.{u} p) (hA : ClosureAbsorption.{u})
    (h2 : ClassOTwoEmpty.{u} p) : PropertyMSecondLevel.{u} p :=
  propertyMSecondLevel_iff_propertyMClassO.2 (propertyMClassO_of_classOEmpty
    (classOEmpty_of_classOTauOneEmpty (classOTauOneEmpty_of_exchangeOnClassO hEX hT hA) h2))

/-- **Part T5-R from the exchange, with the termination HR4** (Volume 9, Theorem 9.46.5, parts 1 and 3, of the handbook). The form of `propertyMSecondLevel_of_exchangeOnClassO` with the termination `Singularity.T5Assembly.AlgebraicTypeTermination`.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The live form is `propertyMSecondLevel_of_exchangeOnClassO`. -/
theorem propertyMSecondLevel_of_exchangeOnClassO' (hEX : ExchangeOnClassO.{u} p)
    (hT : AlgebraicTypeTermination.{u} p) (hA : ClosureAbsorption.{u})
    (h2 : ClassOTwoEmpty.{u} p) : PropertyMSecondLevel.{u} p :=
  propertyMSecondLevel_of_exchangeOnClassO hEX
    (algebraicTypeTerminationClassOTauOne_of_cellFour (algebraicTypeTermination_iff_cellFour.1 hT))
    hA h2

end Reduction

end T5Exchange

end Singularity
