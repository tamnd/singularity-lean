/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ClosureAbsorption
import Singularity.Valuation.T5FirstLevel

/-!
# The exchange property and the case `τ = 1`, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes results of Section 9.66 of the handbook (Volume 9), "The exchange property and the case tau = 1".

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `ι : F → Ω` be the embedding, `S = ι(x)`, `K₀ = k(S)`, `K₀(a) = k(S, a)` for `a ∈ Ω`, and `N₂ = h(ι F)`. The closure `cl(B)` is `Singularity.T5Exchange.MemClosure`, `cl(a)` is `cl(K₀(a))` and `cl(∅)` is `cl(K₀)`. In Lean, the closures are taken in `Ω`, not in a complete big field.

## The words

* **A henselian presentation** (`IsHenselianPresentation`). A pair `(t₁', t₂')` of elements of `N₂` with `N₂ = h(K₀(t₁', t₂'))`.
* **A henselian good pair** (`IsHenselianGoodPair`). A henselian presentation such that `t₂'` is good over `h(K₀(t₁'))`. This is the form of the termination (TERM) in `Singularity.T5Exchange.false_of_hasExchange_of_termination`.
* **The kinds** (`IsKindOne` to `IsKindFour`). The kinds (K1) to (K4) of Part C of Section 9.66. Each field has the first kind that fits it.
* **M on the fields of (O) with `τ(F) = 1`** (`PropertyMClassOTauOne`). This is a definition of a proposition, not an axiom. It is open.

## Main results

* `memClosure_iff_not_hasFiniteDistance`: Lemma 9.66.3. A good element is in `cl(B)` if and only if it is dense over `B`. The converse direction `memClosure_of_not_hasFiniteDistance` (Lemma 9.8.2, part 4) needs no goodness.
* `memClosure_or_memClosure`, `hasFiniteAlgebraicDistance_iff_not_isInClosure`, `memClosure_of_hasFiniteAlgebraicDistance` and `descentDatum_iff`: Lemma 9.66.4, parts 1 to 3. Part 1 uses Theorem 9.8.4 (`Singularity.T5HenselDescent.TwoAgainstOne`).
* `isKindOne_of_isClassO`, `propertyMClassOTauOne_iff`, `classONOne_and_classONTwo_of_propertyMClassO`, `isKind_cases` and `not_isBiClosedPresentation_of_isHenselianGoodPair`: Proposition 9.66.7, parts 1 to 3, the case split of part 4, and the claim of part 4 on kind (K3).
* `isCompleteOverFirstLevelIn_of_memClosure` and `hasPropertyM_of_memClosure`: Corollary 9.66.9, part 1.
* `closure_or_isDescentDatum_of_isHenselianGoodPair` and `hasPropertyM_of_isHenselianGoodPair`: Corollary 9.66.10. The proof does not use `τ(F) = 1`.
* `memClosure_of_isHenselianGoodPair` and `ne_algebraMap_of_isHenselianGoodPair`: Corollary 9.66.11, part 2, without the claims on M and on configuration (R).
* `exchange_fails_of_isHenselianGoodPair` and `not_hasExchange_of_isHenselianGoodPair`: Proposition 9.66.13, part 1. A henselian good pair on a field of (O) with `τ(F) = 1` breaks the exchange property at `(t₁', t₂')`.
* `exchange_fails_at_base_of_isHenselianGoodPair`: Proposition 9.66.13, part 2, at each `c ∈ F` with `F ⊆ cl(c)`.
* `closure_ssubset_of_isHenselianGoodPair`: Proposition 9.66.13, part 3, without the isometric embedding: `cl(t₁') ⊊ cl(t₂') = cl(c)`.
* `closureForm` and `closureForm_of_valuation_sub_lt`: Proposition 9.66.13, part 4, without the isometric isomorphism `ψ̂`. For `y ∈ cl(w) \ cl(∅)`: the distance `λ_y` of `y` from `cl(∅)` is finite, `w` is transcendental over `K₀`, there are elements `a` algebraic over `K₀(w)` near `y`, and for each `a` with `w(y - a)` below `λ_y`, `cl(a) = cl(w) ⊇ cl(y)`. Also `w ∈ cl(y)` if and only if `cl(y) = cl(w)`. The exchange of algebraic dependence (`isAlgebraic_insert_of_isAlgebraic_insert`) comes from the algebraic matroid of Mathlib.
* `classOEmpty_of_exchangeOnClassO` and `propertyMSecondLevel_of_exchangeOnClassO`: Corollary 9.66.14, part 2, second sentence. (EX-O), (TERM) on cell 4 with `τ = 2`, (TERM) on the fields of (O) with `τ = 1` and Theorem 9.8.4 give that (O) is empty, and Part T5-R. Corollary 9.66.14, part 1, and the first sentence of part 2 are `Singularity.T5Exchange.classONOne_of_exchangeOnClassO` and `Singularity.T5ClosureAbsorption.classOTauOneEmpty_of_exchangeOnClassO`.

## What is not proved

* Theorem 9.8.4 (`Singularity.T5HenselDescent.TwoAgainstOne`) is a hypothesis. It is a case of [Te, Theorem 3.2.1]. It is proved in `Singularity.T5TwoAgainstOne` (`twoAgainstOne_holds`), and `Singularity.T5Unconditional` states the results of this file with no such hypothesis.
* The isometric isomorphism `ψ̂ : cl(y) → cl(w)` of Proposition 9.66.13, parts 3 and 4, and the map `φ = ψ̂⁻¹`, are not in Lean. They come from Lemma 9.8.3, part 2, which needs closures in a complete algebraically closed field. The field `Ω` of this file need not be complete, so the file does not state them, also not as named propositions.
* The statements on M(`K₀(t₁', t₂')`) (Step A in Setting G, Corollary 9.66.9, part 2) and on configuration (R) (Theorem 9.66.8, Corollary 9.66.9, part (2b), and Corollary 9.66.11, part 2) are not in this file. Setting G of Section 9.60 is not in Lean, so the file states the results for the data of T5-R.
* The claim on kind (K2) in Proposition 9.66.7, part 4, uses Proposition 9.60.13, which is not in Lean.
* (EX-O) (`Singularity.T5Exchange.ExchangeOnClassO`), the termination (TERM) and M on the fields of (O) with `τ(F) = 1` are open. The full (TERM) on cell 4 is false at `τ = 1` (handbook Theorem 9.71.8).

## References

* The handbook, Volume 9, Section 9.66 (Lemmas 9.66.3 and 9.66.4, Propositions 9.66.7 and 9.66.13, Corollaries 9.66.9, 9.66.10, 9.66.11 and 9.66.14), Section 9.8 (Lemma 9.8.2, Lemma 9.8.3, Theorem 9.8.4), Section 9.46 and Section 9.60.
* [Te] M. Temkin, Topological transcendence degree, Theorem 3.2.1.
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5ExchangeTauOne

open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption

universe u

/-! ### The exchange of algebraic dependence -/

section Algebraic

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- An element is algebraic over `k(T)` if and only if it lies in the closure of `T` in the algebraic matroid of `Ω` over `k`. -/
theorem isAlgebraic_adjoin_iff_mem_closure (T : Set Ω) (z : Ω) :
    IsAlgebraic (adjoin k T) z ↔ z ∈ (AlgebraicIndependent.matroid k Ω).closure T := by
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
  exact IntermediateField.isAlgebraic_adjoin_iff

/-- **The exchange of algebraic dependence.** Let `a` be algebraic over `k(T, w)` and transcendental over `k(T)`. Then `w` is algebraic over `k(T, a)`. -/
theorem isAlgebraic_insert_of_isAlgebraic_insert {T : Set Ω} {a w : Ω}
    (ha : IsAlgebraic (adjoin k (insert w T)) a) (hat : Transcendental (adjoin k T) a) :
    IsAlgebraic (adjoin k (insert a T)) w := by
  rw [isAlgebraic_adjoin_iff_mem_closure] at ha ⊢
  rw [Transcendental, isAlgebraic_adjoin_iff_mem_closure] at hat
  exact (Matroid.closure_exchange ⟨ha, hat⟩).1

/-- The field `k(T, s)(η)` is the field `k(T, η)(s)`. -/
theorem adjoin_insert_sup_comm (s η : Ω) (T : Set Ω) :
    adjoin k (insert s T) ⊔ adjoin k {η} = adjoin k (insert η T) ⊔ adjoin k {s} := by
  rw [← T5Exchange.adjoin_insert_eq_sup, ← T5Exchange.adjoin_insert_eq_sup, Set.insert_comm]

/-- The field `k(T)` lies in `k(T, a)`. -/
theorem adjoin_le_adjoin_insert (a : Ω) (T : Set Ω) : adjoin k T ≤ adjoin k (insert a T) :=
  adjoin_le_iff.2 fun _ hz => subset_adjoin k _ (Set.mem_insert_of_mem _ hz)

end Algebraic

/-! ### Closures -/

section Closure

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- The field `B` lies in `cl(B)`. -/
theorem memClosure_of_mem {B : IntermediateField k Ω} {c : Ω} (hc : c ∈ B) : MemClosure W B c :=
  mem_closureField_iff.1 (le_closureField hc)

/-- **A dense element is in the closure** (Volume 9, Lemma 9.8.2, part 4, of the handbook). If the distance of `y` from `B` is infinite, then `y ∈ cl(B)`. -/
theorem memClosure_of_not_hasFiniteDistance {B : IntermediateField k Ω} {y : Ω}
    (h : ¬ HasFiniteDistance W B y) : MemClosure W B y := fun ⟨e, he, hle⟩ =>
  h ⟨e, he, fun c hc => hle c (isAlgebraic_algebraMap (⟨c, hc⟩ : B))⟩

/-- If `c ∈ cl(B)` and `k(T) ⊆ B`, then each element of `T ∪ {c}` lies in `cl(B)`. -/
theorem forall_mem_insert_memClosure {B : IntermediateField k Ω} {T : Set Ω} {c : Ω}
    (hc : MemClosure W B c) (hT : adjoin k T ≤ B) : ∀ d ∈ insert c T, MemClosure W B d := by
  rintro d (rfl | hd)
  · exact hc
  · exact memClosure_of_mem (hT (subset_adjoin k T hd))

variable [IsAlgClosed Ω]

/-- **Lemma 9.66.3** (a good element in a closure is dense, Volume 9 of the handbook). Let the rank of `W` be one, and let `y` be good over `B`. Then `y ∈ cl(B)` if and only if `y` is dense over `B`. The direction from the closure is `Singularity.T5Exchange.not_hasFiniteDistance_of_isGoodOver_of_memClosure`, and the other direction is Lemma 9.8.2, part 4. -/
theorem memClosure_iff_not_hasFiniteDistance
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {B : IntermediateField k Ω} {y : Ω} (hg : IsGoodOver W B y) :
    MemClosure W B y ↔ ¬ HasFiniteDistance W B y :=
  ⟨not_hasFiniteDistance_of_isGoodOver_of_memClosure harch hg,
    memClosure_of_not_hasFiniteDistance⟩

/-- **The closure of a generated field** (Volume 9, Lemma 9.8.2, part 1, of the handbook, in the form (R4)). If each element of `T` lies in `cl(B)`, then `cl(k(T)) ⊆ cl(B)`. -/
theorem memClosure_of_memClosure_adjoin {B : IntermediateField k Ω} {T : Set Ω}
    (hT : ∀ c ∈ T, MemClosure W B c) {z : Ω} (hz : MemClosure W (adjoin k T) z) :
    MemClosure W B z :=
  memClosure_of_forall_memClosure (fun _ hc => mem_closureField_iff.1
    ((adjoin_le_iff.2 fun d hd => mem_closureField_iff.2 (hT d hd)) hc)) hz

/-- **The closure of one more element** (Volume 9, (R4) of the handbook). If `c ∈ cl(B)` and `k(T) ⊆ B`, then `cl(k(T, c)) ⊆ cl(B)`. -/
theorem memClosure_of_memClosure_insert {B : IntermediateField k Ω} {T : Set Ω} {c : Ω}
    (hc : MemClosure W B c) (hT : adjoin k T ≤ B) {z : Ω}
    (hz : MemClosure W (adjoin k (insert c T)) z) : MemClosure W B z :=
  memClosure_of_memClosure_adjoin (forall_mem_insert_memClosure hc hT) hz

/-- An element algebraic over `B` lies in `cl(B)`. -/
theorem memClosure_of_isAlgebraic' {B : IntermediateField k Ω} {a : Ω} (ha : IsAlgebraic B a) :
    MemClosure W B a :=
  memClosure_of_isAlgebraic (fun _ hc => memClosure_of_mem hc) ha

/-! ### Proposition 9.66.13, part 4: the closure form -/

variable {T : Set Ω} {y w : Ω}

/-- **Proposition 9.66.13, part 4, the first claims** (Volume 9 of the handbook, without the isometric isomorphism). Let `y ∈ cl(w) \ cl(∅)`, with `cl(w) = cl(k(T, w))` and `cl(∅) = cl(k(T))`.

1. The distance `λ_y` of `y` from `cl(∅)` is finite.
2. The element `w` is transcendental over `k(T)`.
3. For each `e ≠ 0` there is `a` algebraic over `k(T, w)` with `w(y - a) < w(e)`.
4. `cl(y) ⊆ cl(w)`.
5. `w ∈ cl(y)` if and only if `cl(y) = cl(w)`.

If `w` were algebraic over `k(T)`, then `w ∈ cl(∅)`, and (R4) would give `y ∈ cl(∅)`. -/
theorem closureForm (hy : MemClosure W (adjoin k (insert w T)) y)
    (hny : ¬ MemClosure W (adjoin k T) y) :
    HasFiniteDistance W (closureField W (adjoin k T)) y ∧ Transcendental (adjoin k T) w ∧
      (∀ e : Ω, e ≠ 0 → ∃ a : Ω, IsAlgebraic (adjoin k (insert w T)) a ∧
        W.valuation (y - a) < W.valuation e) ∧
      (∀ z : Ω, MemClosure W (adjoin k (insert y T)) z →
        MemClosure W (adjoin k (insert w T)) z) ∧
      (MemClosure W (adjoin k (insert y T)) w ↔
        ∀ z : Ω, MemClosure W (adjoin k (insert y T)) z ↔
          MemClosure W (adjoin k (insert w T)) z) := by
  have hle : ∀ z : Ω, MemClosure W (adjoin k (insert y T)) z →
      MemClosure W (adjoin k (insert w T)) z := fun _ hz =>
    memClosure_of_memClosure_insert hy (adjoin_le_adjoin_insert w T) hz
  refine ⟨?_, fun hw => ?_, fun e he => ?_, hle, ⟨fun hw z => ⟨hle z, fun hz => ?_⟩, fun h => ?_⟩⟩
  · by_contra h
    exact hny (memClosure_of_not_hasFiniteDistance_closureField h)
  · exact hny (memClosure_of_memClosure_insert (memClosure_of_isAlgebraic' hw) le_rfl hy)
  · by_contra h
    exact hy ⟨e, he, fun a ha => not_lt.1 fun hlt => h ⟨a, ha, hlt⟩⟩
  · exact memClosure_of_memClosure_insert hw (adjoin_le_adjoin_insert y T) hz
  · exact (h w).2 (memClosure_of_mem (subset_adjoin k _ (Set.mem_insert w T)))

/-- **Proposition 9.66.13, part 4, the claims on `a`** (Volume 9 of the handbook, without the isometric isomorphism). Let `y ∈ cl(w) \ cl(∅)`, let `e ≠ 0` bound the distance of `y` from `cl(∅)`, and let `a` be algebraic over `k(T, w)` with `w(y - a) < w(e)`. Then `a ∉ cl(∅)`, `a` is transcendental over `k(T)`, and `cl(a) = cl(w)`. The element `w` is algebraic over `k(T, a)` by the exchange of algebraic dependence. -/
theorem closureForm_of_valuation_sub_lt {e a : Ω}
    (he : ∀ c ∈ closureField W (adjoin k T), W.valuation e ≤ W.valuation (y - c))
    (ha : IsAlgebraic (adjoin k (insert w T)) a) (hlt : W.valuation (y - a) < W.valuation e) :
    ¬ MemClosure W (adjoin k T) a ∧ Transcendental (adjoin k T) a ∧
      ∀ z : Ω, MemClosure W (adjoin k (insert a T)) z ↔
        MemClosure W (adjoin k (insert w T)) z := by
  have hna : ¬ MemClosure W (adjoin k T) a := fun h =>
    not_le.2 hlt (he a (mem_closureField_iff.2 h))
  have hat : Transcendental (adjoin k T) a := fun h => hna (memClosure_of_isAlgebraic' h)
  have hw := isAlgebraic_insert_of_isAlgebraic_insert ha hat
  refine ⟨hna, hat, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · exact memClosure_of_memClosure_insert (memClosure_of_isAlgebraic' ha)
      (adjoin_le_adjoin_insert w T) hz
  · exact memClosure_of_memClosure_insert (memClosure_of_isAlgebraic' hw)
      (adjoin_le_adjoin_insert a T) hz

end Closure

/-! ### The words of Section 9.66 -/

section Words

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **A henselian presentation** (Volume 9, Section 9.66, Setting, of the handbook). The elements `t₁', t₂'` lie in `N₂ = h(ι F)`, and `N₂ = h(K₀(t₁', t₂'))`. -/
def IsHenselianPresentation (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁' t₂' : Ω) :
    Prop :=
  t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
    t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
    IsHenselizationIn W.valuation
      (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)

variable (k) in
/-- **A henselian good pair** (Volume 9, Definition 9.24.17, part 1, and Section 9.66 of the handbook). A henselian presentation `(t₁', t₂')` such that `t₂'` is good over `h(K₀(t₁'))`. -/
def IsHenselianGoodPair (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁' t₂' : Ω) : Prop :=
  IsHenselianPresentation k W x t₁' t₂' ∧
    IsGoodOver W (henselization W.valuation
      (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) t₂'

variable (k) in
/-- **A presentation with M** (Volume 9, Section 9.66 of the handbook). M(`K₀(t₁', t₂')`) holds. -/
def HasPresentationM (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁' t₂' : Ω) : Prop :=
  HasPropertyM k (W.comap (algebraMap
    ↥(adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) Ω))

variable (k) in
/-- **A bi-closed presentation** (Volume 9, Section 9.66 of the handbook). `t₁' ∈ cl(t₂')` and `t₂' ∈ cl(t₁')`. -/
def IsBiClosedPresentation (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁' t₂' : Ω) :
    Prop :=
  MemClosure W (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) t₁' ∧
    MemClosure W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) t₂'

variable (k) in
/-- **Kind (K1)** (Volume 9, Section 9.66, Part C, of the handbook). There are `a, b ∈ F` with `F ⊆ h(K₀(a, b))`. -/
def IsKindOne (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) : Prop :=
  ∃ a b : F, (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
    (adjoin k (insert (algebraMap F Ω b) (insert (algebraMap F Ω a)
      (Set.range (algebraMap F Ω ∘ x)))))

variable (k) in
/-- **Kind (K2)** (Volume 9, Section 9.66, Part C, of the handbook). Not kind (K1), and `N₂` has a henselian presentation with M that is not bi-closed. -/
def IsKindTwo (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) : Prop :=
  ¬ IsKindOne k W x ∧ ∃ t₁' t₂' : Ω, IsHenselianPresentation k W x t₁' t₂' ∧
    HasPresentationM k W x t₁' t₂' ∧ ¬ IsBiClosedPresentation k W x t₁' t₂'

variable (k) in
/-- **Kind (K3)** (Volume 9, Section 9.66, Part C, of the handbook). Not kind (K1) or (K2), and `N₂` has a bi-closed henselian presentation with M. -/
def IsKindThree (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) : Prop :=
  ¬ IsKindOne k W x ∧ ¬ IsKindTwo k W x ∧ ∃ t₁' t₂' : Ω, IsHenselianPresentation k W x t₁' t₂' ∧
    HasPresentationM k W x t₁' t₂' ∧ IsBiClosedPresentation k W x t₁' t₂'

variable (k) in
/-- **Kind (K4)** (Volume 9, Section 9.66, Part C, of the handbook). Not kind (K1), and `N₂` has no henselian presentation with M. -/
def IsKindFour (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) : Prop :=
  ¬ IsKindOne k W x ∧ ¬ ∃ t₁' t₂' : Ω, IsHenselianPresentation k W x t₁' t₂' ∧
    HasPresentationM k W x t₁' t₂'

variable {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F}

/-- **Proposition 9.66.7, part 4, the case split** (Volume 9 of the handbook). Each field has one of the kinds (K1) to (K4). -/
theorem isKind_cases :
    IsKindOne k W x ∨ IsKindTwo k W x ∨ IsKindThree k W x ∨ IsKindFour k W x := by
  by_cases h1 : IsKindOne k W x
  · exact Or.inl h1
  by_cases h2 : IsKindTwo k W x
  · exact Or.inr (Or.inl h2)
  by_cases h4 : ∃ t₁' t₂' : Ω, IsHenselianPresentation k W x t₁' t₂' ∧
      HasPresentationM k W x t₁' t₂'
  · obtain ⟨t₁', t₂', hP, hM⟩ := h4
    refine Or.inr (Or.inr (Or.inl ⟨h1, h2, t₁', t₂', hP, hM, ?_⟩))
    by_contra hb
    exact h2 ⟨h1, t₁', t₂', hP, hM, hb⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h4⟩))

/-- **Proposition 9.66.7, part 4, the kinds are exclusive** (Volume 9 of the handbook). -/
theorem isKind_exclusive :
    (IsKindOne k W x → ¬ IsKindTwo k W x ∧ ¬ IsKindThree k W x ∧ ¬ IsKindFour k W x) ∧
      (IsKindTwo k W x → ¬ IsKindThree k W x ∧ ¬ IsKindFour k W x) ∧
      (IsKindThree k W x → ¬ IsKindFour k W x) := by
  refine ⟨fun h1 => ⟨fun h => h.1 h1, fun h => h.1 h1, fun h => h.1 h1⟩,
    fun h2 => ⟨fun h => h.2.1 h2, fun h => ?_⟩, fun h3 h => ?_⟩
  · obtain ⟨-, t₁', t₂', hP, hM, -⟩ := h2
    exact h.2 ⟨t₁', t₂', hP, hM⟩
  · obtain ⟨-, -, t₁', t₂', hP, hM, -⟩ := h3
    exact h.2 ⟨t₁', t₂', hP, hM⟩

variable [IsAlgClosed Ω]

/-- `ι F ⊆ h(K₀(t₁')(t₂'))` for a henselian presentation. -/
theorem fieldRange_le_of_isHenselianPresentation {t₁' t₂' : Ω}
    (h : IsHenselianPresentation k W x t₁' t₂') :
    (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x))) ⊔ adjoin k {t₂'}) := by
  rw [← T5Exchange.adjoin_insert_eq_sup]
  exact (T5SettingS.le_henselization W _).trans
    (h.2.2.unique (isHenselizationIn_henselization W.valuation _)).le

/-- `ι F ⊆ h(K₀(t₂')(t₁'))` for a henselian presentation. -/
theorem fieldRange_le_of_isHenselianPresentation' {t₁' t₂' : Ω}
    (h : IsHenselianPresentation k W x t₁' t₂') :
    (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x))) ⊔ adjoin k {t₁'}) := by
  rw [← adjoin_insert_sup_comm]
  exact fieldRange_le_of_isHenselianPresentation h

end Words

/-! ### Lemma 9.66.4, parts 2 and 3 -/

section Orientation

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

/-- **Lemma 9.66.4, part 2** (Volume 9 of the handbook). Let the rank of `W` be one, let `η ∈ N₂`, and let `F ⊆ h(B(η))`. Then the distance of `η` from `B^ac` is finite if and only if `F ⊄ cl(B)`. If `F ⊆ cl(B)`, then `η ∈ N₂ ⊆ cl(B)` (Lemma 9.60.1). If `η ∈ cl(B)`, then `F ⊆ cl(B)` (Lemma 9.11.8). -/
theorem hasFiniteAlgebraicDistance_iff_not_isInClosure (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {B : IntermediateField k Ω} {η : Ω}
    (hη : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (B ⊔ adjoin k {η})) :
    HasFiniteAlgebraicDistance W B η ↔ ¬ IsInClosure k F W B := by
  refine ⟨fun h hc => memClosure_of_isInClosure hW hV hc hη h, fun h => ?_⟩
  by_contra hn
  exact h (isInClosure_of_not_hasFiniteAlgebraicDistance
    (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy) hle hn)

/-- **Lemma 9.66.4, part 3** (Volume 9 of the handbook). Let the rank of `W` be one, let `B` be a subfield of `F` over `k`, let `η ∈ N₂`, and let `F ⊆ h(ι B(η))`. Then `(B, η)` is a datum of Theorem 9.4.6 if and only if M(`ι B(η)`) holds and `F ⊄ cl(ι B)`. The handbook states this for `B = k(x, s)` with `s ∈ F`. -/
theorem descentDatum_iff (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    {B : IntermediateField k F} {η : Ω}
    (hη : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (B.map (IsScalarTower.toAlgHom k F Ω) ⊔ adjoin k {η})) :
    (HasFiniteAlgebraicDistance W (B.map (IsScalarTower.toAlgHom k F Ω)) η ∧
      HasPropertyM k (W.comap
        (algebraMap ↥(B.map (IsScalarTower.toAlgHom k F Ω) ⊔ adjoin k {η}) Ω))) ↔
      (HasPropertyM k (W.comap
        (algebraMap ↥(B.map (IsScalarTower.toAlgHom k F Ω) ⊔ adjoin k {η}) Ω)) ∧
        ¬ IsInClosure k F W (B.map (IsScalarTower.toAlgHom k F Ω))) := by
  rw [hasFiniteAlgebraicDistance_iff_not_isInClosure hW hV hη hle, and_comm]

/-- **Lemma 9.66.4, part 3, the datum** (Volume 9 of the handbook). Under the hypotheses of `descentDatum_iff`, if M(`ι B(η)`) holds and `F ⊄ cl(ι B)`, then `F` has a datum of Theorem 9.4.6. -/
theorem isDescentDatum_of_not_isInClosure (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {B : IntermediateField k F} {η : Ω}
    (hη : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (B.map (IsScalarTower.toAlgHom k F Ω) ⊔ adjoin k {η}))
    (hM : HasPropertyM k (W.comap
      (algebraMap ↥(B.map (IsScalarTower.toAlgHom k F Ω) ⊔ adjoin k {η}) Ω)))
    (hc : ¬ IsInClosure k F W (B.map (IsScalarTower.toAlgHom k F Ω))) : IsDescentDatum k F W :=
  ⟨B, η, hη, hle, ((descentDatum_iff hW hV hη hle).2 ⟨hM, hc⟩).1, hM⟩

end Orientation

/-! ### The data of T5-R -/

section Field

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Lemma 9.66.4, part 1** (Volume 9 of the handbook). Let `τ(F) = 1`, let `s, η ∈ N₂`, and let `F ⊆ h(K₀(s)(η))`. Then `N₂ ⊆ cl(s)` or `N₂ ⊆ cl(η)`. Let `F ⊆ cl(c)`. Then `s, η ∈ N₂ ⊆ cl(c)`, and Theorem 9.8.4 gives `s ∈ cl(η)` or `η ∈ cl(s)`. In the first case Lemma 9.11.8 gives `F ⊆ cl(η)`, and in the second case `F ⊆ cl(s)`. Then Lemma 9.60.1 gives the claim. -/
theorem memClosure_or_memClosure (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hτ : HasTauOne k W x t₁ t₂) {s η : Ω}
    (hs : s ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hη : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert s (Set.range (algebraMap F Ω ∘ x))) ⊔ adjoin k {η})) :
    (∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        MemClosure W (adjoin k (insert s (Set.range (algebraMap F Ω ∘ x)))) z) ∨
      ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        MemClosure W (adjoin k (insert η (Set.range (algebraMap F Ω ∘ x)))) z := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hc : ∃ c : F, IsInClosure k F W
      (adjoin k (insert (algebraMap F Ω c) (Set.range (algebraMap F Ω ∘ x)))) := by
    rcases hτ with h | h
    · rw [T5SettingS.baseIn_eq] at h
      exact ⟨t₁, h⟩
    · rw [T5SettingS.baseIn_eq] at h
      exact ⟨t₂, h⟩
  obtain ⟨c, hc⟩ := hc
  rcases hTA hp k F Ω V W hW hk hV m x s η (algebraMap F Ω c)
    (memClosure_of_isInClosure hW hV hc hs) (memClosure_of_isInClosure hW hV hc hη) with h | h
  · refine Or.inr fun z hz => memClosure_of_isInClosure hW hV ?_ hz
    refine isInClosure_of_not_hasFiniteAlgebraicDistance harch ?_ h
    rw [← adjoin_insert_sup_comm]
    exact hle
  · exact Or.inl fun z hz => memClosure_of_isInClosure hW hV
      (isInClosure_of_not_hasFiniteAlgebraicDistance harch hle h) hz

/-- **Lemma 9.66.4, part 2, the last claim** (Volume 9 of the handbook). Let `τ(F) = 1`, let `s, η ∈ N₂`, let `F ⊆ h(K₀(s)(η))`, and let the distance of `η` from `K₀(s)^ac` be finite. Then `N₂ ⊆ cl(η)`. -/
theorem memClosure_of_hasFiniteAlgebraicDistance (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hτ : HasTauOne k W x t₁ t₂) {s η : Ω}
    (hs : s ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hη : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert s (Set.range (algebraMap F Ω ∘ x))) ⊔ adjoin k {η}))
    (hd : HasFiniteAlgebraicDistance W (adjoin k (insert s (Set.range (algebraMap F Ω ∘ x)))) η)
    {z : Ω} (hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    MemClosure W (adjoin k (insert η (Set.range (algebraMap F Ω ∘ x)))) z :=
  ((memClosure_or_memClosure hTA hp hW hk hV hτ hs hη hle).resolve_left
    fun h => h η hη hd) z hz

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- **Proposition 9.66.7, part 1** (Volume 9 of the handbook). The data of T5-R have kind (K1), with `a = t₁` and `b = t₂`: `ι F = K₀(t₁, t₂) ⊆ h(K₀(t₁, t₂))`. -/
theorem isKindOne_of_isRationalSecondLevel (hd : IsRationalSecondLevel k V x t₁ t₂) :
    IsKindOne k W x := by
  refine ⟨t₁, t₂, ?_⟩
  rw [fieldRange_eq_baseIn_sup (Ω := Ω) hd.2.2.2.2.2.2, T5SettingS.baseIn_eq,
    ← T5Exchange.adjoin_insert_eq_sup]
  exact T5SettingS.le_henselization W _

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- **Proposition 9.66.7, part 1** (Volume 9 of the handbook). A field of (O) has kind (K1). -/
theorem isKindOne_of_isClassO (hO : IsClassO k V W x t₁ t₂) : IsKindOne k W x :=
  isKindOne_of_isRationalSecondLevel hO.1

omit [IsAlgClosed k] [CharP k p] in
/-- **Corollary 9.66.9, part 1** (Volume 9 of the handbook). In the data of T5-R, let `(t₁', t₂')` be a henselian good pair with `t₂' ∈ cl(t₁')`. Then `t₂'` is dense over `K₀(t₁')` (Lemma 9.66.3), and the closure form (C) holds at `t₁'`. -/
theorem isCompleteOverFirstLevelIn_of_memClosure (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) {t₁' t₂' : Ω}
    (hP : IsHenselianGoodPair k W x t₁' t₂')
    (hcl : MemClosure W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) t₂') :
    T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t₁' := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by
    rw [hW]
    exact hV
  exact isCompleteOverFirstLevelIn_of_dense_of_mem hW hV hd hP.1.1
    (fieldRange_le_of_isHenselianPresentation hP.1)
    (not_hasFiniteDistance_of_henselization hdim
      (not_hasFiniteDistance_of_isGoodOver_of_memClosure harch hP.2
        (MemClosure.mono (T5SettingS.le_henselization W _) hcl)))

/-- **Corollary 9.66.9, part 1, M(`F`)** (Volume 9 of the handbook). In the data of T5-R, let `(t₁', t₂')` be a henselian good pair with `t₂' ∈ cl(t₁')`. Then M(`F`) holds. This applies when the pair is bi-closed. -/
theorem hasPropertyM_of_memClosure (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {t₁' t₂' : Ω}
    (hP : IsHenselianGoodPair k W x t₁' t₂')
    (hcl : MemClosure W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) t₂') :
    HasPropertyM k V :=
  hasPropertyM_of_closure_or_isDescentDatum hp hW hk hV hd
    (Or.inl ⟨t₁', isCompleteOverFirstLevelIn_of_memClosure hW hV hd hP hcl⟩)

/-- **Corollary 9.66.10** (Proposition 9.24.20 at `τ = 1`, Volume 9 of the handbook). In the data of T5-R with `λ₁ < ∞`, let `(ι w, t₂')` be a henselian good pair with `w ∈ F`. Then (C) holds, or `F` has a datum of Theorem 9.4.6. If `t₂'` is dense over `K₀(w)`, then (C) holds at `ι w`. If not, `t₂'` is of transcendental type over `K₀(w)` with a finite distance from `K₀(w)^ac`, so `(w, t₂')` is an exchange pair of case (a), and Proposition 9.46.1, part 2, applies. The proof does not use `τ(F) = 1`. -/
theorem closure_or_isDescentDatum_of_isHenselianGoodPair (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) {w : F} {t₂' : Ω}
    (hP : IsHenselianGoodPair k W x (algebraMap F Ω w) t₂') :
    (∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∨ IsDescentDatum k F W := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by
    rw [hW]
    exact hV
  have hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (baseIn k Ω x w ⊔ adjoin k {t₂'}) := by
    rw [T5SettingS.baseIn_eq]
    exact fieldRange_le_of_isHenselianPresentation hP.1
  have hgB : IsGoodOver W (baseIn k Ω x w) t₂' := by
    rw [T5SettingS.baseIn_eq]
    exact (isGoodOver_henselization_iff hdim _ _).2 hP.2
  by_cases hfd : HasFiniteDistance W (baseIn k Ω x w) t₂'
  · obtain ⟨hy, hdist⟩ := T5SettingS.transcendental_and_hasFiniteAlgebraicDistance harch hfd
      (hgB.resolve_left (not_not.2 hfd))
    exact closure_or_isDescentDatum_of_isExchangePair hp hW hk hV hd hlam
      ⟨hP.1.2.1, hy, hle, Or.inl hgB, fun _ => hdist⟩
  · exact Or.inl ⟨_, isCompleteOverFirstLevelIn_of_dense hW hV hd hle hfd⟩

/-- **Corollary 9.66.10, M(`F`)** (Volume 9 of the handbook). In the data of T5-R with `λ₁ < ∞`, let `N₂` have a henselian good pair `(ι w, t₂')` with `w ∈ F`. Then M(`F`) holds. -/
theorem hasPropertyM_of_isHenselianGoodPair (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) {w : F} {t₂' : Ω}
    (hP : IsHenselianGoodPair k W x (algebraMap F Ω w) t₂') : HasPropertyM k V :=
  hasPropertyM_of_closure_or_isDescentDatum hp hW hk hV hd
    (closure_or_isDescentDatum_of_isHenselianGoodPair hp hW hk hV hd hlam hP)

/-- **A henselian good pair on (O)** (Volume 9, Corollary 9.66.11, part 2, and Proposition 9.66.13, part 1, of the handbook). Let `F` lie in (O), and let `(t₁', t₂')` be a henselian good pair. Then `t₁' ∉ cl(∅)` and `t₂' ∉ cl(t₁')`. If `t₁'` were dense over `K₀`, then (C) would hold at `t₂'`, so `t₁'` has a finite distance from `K₀`, and Proposition 9.8.6 gives `t₁' ∉ cl(∅)`. If `t₂' ∈ cl(t₁')`, then (C) holds at `t₁'` (Corollary 9.66.9, part 1). Both contradict the definition of (O). The proof does not use `τ(F) = 1`. -/
theorem not_memClosure_of_isHenselianGoodPair (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassO k V W x t₁ t₂) {t₁' t₂' : Ω} (hP : IsHenselianGoodPair k W x t₁' t₂') :
    ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) t₁' ∧
      ¬ MemClosure W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) t₂' := by
  have hd := hO.1
  refine ⟨?_, fun hcl => hO.2.2.2.2.1 ⟨t₁', isCompleteOverFirstLevelIn_of_memClosure hW hV hd hP hcl⟩⟩
  have hfd₁ : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) t₁' := by
    by_contra hnd
    exact hO.2.2.2.2.1 ⟨t₂', isCompleteOverFirstLevelIn_of_dense_of_mem hW hV hd hP.1.2.1
      (fieldRange_le_of_isHenselianPresentation' hP.1)
      (not_hasFiniteDistance_of_le (adjoin_le_adjoin_insert _ _) hnd)⟩
  exact not_not.2 (hasFiniteAlgebraicDistance_of_mem_henselization hp hW hk hV hd.1
    (T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1) hP.1.1 hfd₁)

/-- **Proposition 9.66.7, part 4, kind (K3)** (Volume 9 of the handbook). On a field of (O), no henselian good pair is bi-closed. -/
theorem not_isBiClosedPresentation_of_isHenselianGoodPair (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂) {t₁' t₂' : Ω}
    (hP : IsHenselianGoodPair k W x t₁' t₂') : ¬ IsBiClosedPresentation k W x t₁' t₂' :=
  fun h => (not_memClosure_of_isHenselianGoodPair hp hW hk hV hO hP).2 h.2

/-- **Corollary 9.66.11, part 2, `t₁' ∉ F`** (Volume 9 of the handbook). On a field of (O), the first element of a henselian good pair does not lie in `ι F`. This is `Singularity.T5FirstLevel.not_exists_henselianGoodPair_of_isClassO` (Proposition 9.59.9). -/
theorem ne_algebraMap_of_isHenselianGoodPair (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassO k V W x t₁ t₂) {t₁' t₂' : Ω} (hP : IsHenselianGoodPair k W x t₁' t₂')
    (w : F) : algebraMap F Ω w ≠ t₁' := by
  rintro rfl
  exact T5FirstLevel.not_exists_henselianGoodPair_of_isClassO hp hW hk hV hO
    ⟨w, t₂', hP.1.2.1, hP.1.2.2, hP.2⟩

/-- **Corollary 9.66.11, part 2** (Volume 9 of the handbook, without the claims on M and on configuration (R)). Let `F` lie in (O) with `τ(F) = 1`, and let `(t₁', t₂')` be a henselian good pair. Then `N₂ ⊆ cl(t₂')` and `F ⊄ cl(t₁')`. Lemma 9.66.4, part 1, gives `N₂ ⊆ cl(t₁')` or `N₂ ⊆ cl(t₂')`, and the first case gives `t₂' ∈ cl(t₁')`, which is excluded. -/
theorem memClosure_of_isHenselianGoodPair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂) (hτ : HasTauOne k W x t₁ t₂)
    {t₁' t₂' : Ω} (hP : IsHenselianGoodPair k W x t₁' t₂') :
    (∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        MemClosure W (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) z) ∧
      ¬ IsInClosure k F W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) := by
  have h1 := (not_memClosure_of_isHenselianGoodPair hp hW hk hV hO hP).2
  refine ⟨(memClosure_or_memClosure hTA hp hW hk hV hτ hP.1.1 hP.1.2.1
    (fieldRange_le_of_isHenselianPresentation hP.1)).resolve_left fun h => h1 (h t₂' hP.1.2.1),
    fun hc => h1 (memClosure_of_isInClosure hW hV hc hP.1.2.1)⟩

/-- **Proposition 9.66.13, part 1** (a henselian good pair on (O) breaks the exchange property, Volume 9 of the handbook). Let `F` lie in (O) with `τ(F) = 1`, and let `(t₁', t₂')` be a henselian good pair. Then `t₁' ∈ cl(t₂') \ cl(∅)` and `t₂' ∉ cl(t₁')`. So the exchange property fails at `(t₁', t₂')`. -/
theorem exchange_fails_of_isHenselianGoodPair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂) (hτ : HasTauOne k W x t₁ t₂)
    {t₁' t₂' : Ω} (hP : IsHenselianGoodPair k W x t₁' t₂') :
    MemClosure W (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) t₁' ∧
      ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) t₁' ∧
      ¬ MemClosure W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) t₂' :=
  ⟨(memClosure_of_isHenselianGoodPair hTA hp hW hk hV hO hτ hP).1 t₁' hP.1.1,
    not_memClosure_of_isHenselianGoodPair hp hW hk hV hO hP⟩

/-- **Proposition 9.66.13, part 1, the exchange** (Volume 9 of the handbook). Let `F` lie in (O) with `τ(F) = 1`, and let `N₂` have a henselian good pair. Then the exchange property fails at `F`. -/
theorem not_hasExchange_of_isHenselianGoodPair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂) (hτ : HasTauOne k W x t₁ t₂)
    {t₁' t₂' : Ω} (hP : IsHenselianGoodPair k W x t₁' t₂') : ¬ HasExchange k W x := fun hEX =>
  have h := exchange_fails_of_isHenselianGoodPair hTA hp hW hk hV hO hτ hP
  h.2.2 (hEX t₁' hP.1.1 t₂' hP.1.2.1 h.1 h.2.1)

/-- **Proposition 9.66.13, part 2** (Volume 9 of the handbook). Let `F` lie in (O) with `τ(F) = 1`, let `c ∈ F` with `F ⊆ cl(c)`, and let `(t₁', t₂')` be a henselian good pair. Then `t₁' ∈ cl(c) \ cl(∅)` and `ι c ∉ cl(t₁')`. So the exchange property also fails at `(t₁', ι c)`. If `ι c ∈ cl(t₁')`, then `cl(c) ⊆ cl(t₁')` by (R4), so `F ⊆ cl(t₁')`, against Corollary 9.66.11, part 2. The handbook states this for `c = t₂`. On (O1-bi) it applies to `c = t₁` and to `c = t₂`. -/
theorem exchange_fails_at_base_of_isHenselianGoodPair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂) {c : F}
    (hc : IsInClosure k F W (baseIn k Ω x c)) {t₁' t₂' : Ω}
    (hP : IsHenselianGoodPair k W x t₁' t₂') :
    MemClosure W (adjoin k (insert (algebraMap F Ω c) (Set.range (algebraMap F Ω ∘ x)))) t₁' ∧
      ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) t₁' ∧
      ¬ MemClosure W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x))))
        (algebraMap F Ω c) := by
  have hτ : HasTauOne k W x t₁ t₂ :=
    T5HenselDescent.hasTauOne_of_isInClosure hTA hp hW hk hV hO.1.2.2.2.2.2.2
      (by rw [T5SettingS.baseIn_eq] at hc; exact hc)
  have hc' := hc
  rw [T5SettingS.baseIn_eq] at hc'
  have hnot := (memClosure_of_isHenselianGoodPair hTA hp hW hk hV hO hτ hP).2
  refine ⟨memClosure_of_isInClosure hW hV hc' hP.1.1,
    (not_memClosure_of_isHenselianGoodPair hp hW hk hV hO hP).1, fun h => hnot fun a => ?_⟩
  exact memClosure_of_memClosure_insert h (adjoin_le_adjoin_insert _ _) (hc' a)

/-- **Proposition 9.66.13, part 3** (Volume 9 of the handbook, without the isometric embedding). Let `F` lie in (O), let `c ∈ F` with `F ⊆ cl(c)`, and let `(t₁', t₂')` be a henselian good pair. Then `cl(t₁') ⊊ cl(t₂') = cl(c)`: `cl(t₁') ⊆ cl(t₂')`, `t₂' ∈ cl(t₂') \ cl(t₁')`, and `cl(t₂')` and `cl(c)` have the same elements. -/
theorem closure_ssubset_of_isHenselianGoodPair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassO k V W x t₁ t₂) {c : F}
    (hc : IsInClosure k F W (baseIn k Ω x c)) {t₁' t₂' : Ω}
    (hP : IsHenselianGoodPair k W x t₁' t₂') :
    (∀ z : Ω, MemClosure W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) z →
        MemClosure W (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) z) ∧
      MemClosure W (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) t₂' ∧
      ¬ MemClosure W (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))) t₂' ∧
      ∀ z : Ω, MemClosure W (adjoin k (insert t₂' (Set.range (algebraMap F Ω ∘ x)))) z ↔
        MemClosure W (adjoin k (insert (algebraMap F Ω c) (Set.range (algebraMap F Ω ∘ x)))) z := by
  have hτ : HasTauOne k W x t₁ t₂ :=
    T5HenselDescent.hasTauOne_of_isInClosure hTA hp hW hk hV hO.1.2.2.2.2.2.2
      (by rw [T5SettingS.baseIn_eq] at hc; exact hc)
  have hc' := hc
  rw [T5SettingS.baseIn_eq] at hc'
  have h1 := exchange_fails_of_isHenselianGoodPair hTA hp hW hk hV hO hτ hP
  have hN := (memClosure_of_isHenselianGoodPair hTA hp hW hk hV hO hτ hP).1
  refine ⟨fun z hz => memClosure_of_memClosure_insert h1.1 (adjoin_le_adjoin_insert _ _) hz,
    memClosure_of_mem (subset_adjoin k _ (Set.mem_insert _ _)), h1.2.2,
    fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · exact memClosure_of_memClosure_insert (memClosure_of_isInClosure hW hV hc' hP.1.2.1)
      (adjoin_le_adjoin_insert _ _) hz
  · exact memClosure_of_memClosure_insert (hN _ (algebraMap_mem_henselization' c))
      (adjoin_le_adjoin_insert _ _) hz

end Field

/-! ### Proposition 9.66.7, parts 2 and 3 -/

section Statements

/-- **M on the fields of (O) with `τ(F) = 1`** (Volume 9, Proposition 9.66.7, part 2, of the handbook). This is a definition of a proposition, not an axiom. It is open. It is equivalent to (N1) and (N2) together (`propertyMClassOTauOne_iff`). -/
def PropertyMClassOTauOne (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ →
        HasTauOne k W x t₁ t₂ → HasPropertyM k V

end Statements

section Reduction

variable {p : ℕ}

/-- **Proposition 9.66.7, part 2** (Volume 9 of the handbook). M holds on each field of (O) with `τ(F) = 1` if and only if (N1) and (N2) hold. If M(`F`) holds on such a field, then its data are bi-closed (Corollary 9.46.4, part 2). -/
theorem propertyMClassOTauOne_iff :
    PropertyMClassOTauOne.{u} p ↔ ClassONOne.{u} p ∧ ClassONTwo.{u} p := by
  constructor
  · intro h
    refine ⟨fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ => ?_,
      fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO => ?_⟩
    · exact isBiClosed_of_isClassO_of_hasPropertyM hW hV hO
        (h hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ)
    · exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1 hO.2.hasTauOne
  · rintro ⟨h1, h2⟩ hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ
    exact h2 hp k F Ω V W hW hk hV m x t₁ t₂ ⟨hO, h1 hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ⟩

/-- **Proposition 9.66.7, part 3, the first claim** (Volume 9 of the handbook). If M holds on each field of (O), then (N1) and (N2) hold. -/
theorem classONOne_and_classONTwo_of_propertyMClassO (h : PropertyMClassO.{u} p) :
    ClassONOne.{u} p ∧ ClassONTwo.{u} p :=
  propertyMClassOTauOne_iff.1
    fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO _ =>
      h hp k F Ω V W hW hk hV m x t₁ t₂ hO

/-- **Corollary 9.66.14, part 2, the second sentence** (Volume 9 of the handbook). (EX-O), the termination (TERM) on cell 4 with `τ = 2`, (TERM) on the fields of (O) with `τ = 1` and Theorem 9.8.4 give that (O) is empty. (EX-O) and (TERM) on (O) at `τ = 1` give that (O) has no field with `τ(F) = 1` (`Singularity.T5ClosureAbsorption.classOTauOneEmpty_of_exchangeOnClassO`), and (TERM) at `τ = 2` with Theorem 9.8.4 gives that (O2) is empty (Corollary 9.60.7, part 3). The full (TERM) on cell 4 is false at `τ = 1` (handbook Theorem 9.71.8), so the theorem takes the two live forms. -/
theorem classOEmpty_of_exchangeOnClassO (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hEX : ExchangeOnClassO.{u} p) (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (hT1 : AlgebraicTypeTerminationClassOTauOne.{u} p) : ClassOEmpty.{u} p :=
  T5Exchange.classOEmpty_of_classOTauOneEmpty
    (T5ClosureAbsorption.classOTauOneEmpty_of_exchangeOnClassO hEX hT1)
    (T5HenselDescent.classOTwoEmpty_of_algebraicTypeTerminationTauTwo hTA hT2)

/-- **Corollary 9.66.14, part 2, Part T5-R** (Volume 9 of the handbook). (EX-O), the termination (TERM) on cell 4 with `τ = 2`, (TERM) on the fields of (O) with `τ = 1` and Theorem 9.8.4 give Part T5-R (Theorem 9.46.5, parts 1 and 3). -/
theorem propertyMSecondLevel_of_exchangeOnClassO (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hEX : ExchangeOnClassO.{u} p) (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (hT1 : AlgebraicTypeTerminationClassOTauOne.{u} p) : PropertyMSecondLevel.{u} p :=
  T5ClosureAbsorption.propertyMSecondLevel_of_exchangeOnClassO hEX hT1
    (T5HenselDescent.classOTwoEmpty_of_algebraicTypeTerminationTauTwo hTA hT2)

end Reduction

end T5ExchangeTauOne

end Singularity
