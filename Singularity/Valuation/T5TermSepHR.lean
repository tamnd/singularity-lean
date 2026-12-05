/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5LambdaTwoInfinite

/-!
# The termination and the separable statement give the henselian rationality, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678), boxes A4 and H8. It proves Theorem 9.51.5, part 3, of the handbook (Volume 9, Section 9.51) relative to named statements: (TERM) and (SEP) give (HR-R) for all data of T5-R, so (PURE) is not needed as a hypothesis. The statements are those of Definition 9.24.17 of the handbook.

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` that extends `V`. Let `N₂` be the henselization of `F` in `Ω`.

* (TERM) is `Singularity.T5Assembly.AlgebraicTypeTermination`: if `λ₁ < ∞` and `t₂` has the algebraic type over `N₁ = h(k(x, t₁))`, then `N₂` has a henselian good pair.
* (SEP) is `SeparableCellTwo`: if `λ₁ < ∞` and `t₂` has the transcendental type over `N₁`, then each finite separable immediate extension `L` of `N₂` is `h(k(x, t₁', t₂'))` with `t₁', t₂' ∈ L`.
* (HR-R) is `Singularity.T5Assembly.HenselianRationalSecondLevel`, and (PURE) is `Singularity.T5Assembly.PurelyInseparableSecondLevel`.

## The proof

The proof is the proof of Theorem 9.51.5, part 2, of the handbook. The Lean data do not record the invariant `τ` (Remark 9.24.35). The proof uses `τ` only in Lemma 9.51.4, part 3, and only to show that at most one of the two distances of the new data is infinite. This file states that conclusion as the named statement `NotBothDistancesInfinite`, for all data of T5-R. On paper it holds for `τ = 1` by Lemma 9.51.4 and for `τ = 2` by the same proof (Proposition 9.8.6 gives `τ ∈ {1, 2}`). So the proof here covers part 3 of Theorem 9.51.5 with no case split on `τ`.

1. **The change of base.** Let `L` be a finite immediate extension of `N₂`. Proposition 9.24.31 gives `s₁, s₂ ∈ L` such that `N₂' = h(k(x, s₁, s₂)) ⊆ L` and `L/N₂'` is finite and separable (`SeparableChangeOfBase`). Then `F ⊆ L` is algebraic over `K = k(x, s₁, s₂)`, so `Ω` is algebraic over `K`, and `(x, s₁, s₂)` is algebraically independent, since `trdeg_k Ω = m + 2`. The field `K` is immediate over `k(x)`, since `L` is. So `(x, s₁, s₂)` are data of Target T5 for `K` (`isImmediateSecondLevel_fieldIn`), and `L/N₂'` is finite, separable and immediate.
2. **Case A, one distance is infinite.** Theorem 9.51.2, case (i) or (ii), gives the claim (`Singularity.T5LambdaTwoInfinite.henselianRationalLambdaTwoInfinite_of_closureCoordinate` and `henselianRationalLambdaOneInfinite_of_closureCoordinate`, from the named statement `Singularity.T5LambdaTwoInfinite.ClosureCoordinate`).
3. **Case B1, both distances are finite and the type is transcendental.** The type of `s₂` over `k(x, s₁)` is algebraic or transcendental, and Proposition 9.24.18, part 1, gives the same type over `N₁'` (`hasTranscendentalApproximationType_of_not_isAlgebraic`). (SEP) for `(x, s₁, s₂)` gives the claim.
4. **Case B2, both distances are finite and the type is algebraic.** (TERM) for `(x, s₁, s₂)` gives a henselian good pair `(s₁', s₂')` of `N₂'`. By Lemma 9.6.5, part 1, the triple `(x, s₁', s₂')` are data of Target T5 with `h(k(x, s₁', s₂')) = N₂'` (`isImmediateSecondLevel_fieldIn` again). At most one of their distances is infinite. If one is infinite, Case A applies. If both are finite, then `s₂'` is good over `h(k(x, s₁'))` and not dense, so its type is transcendental, and (SEP) for `(x, s₁', s₂')` gives the claim (`exists_of_isGood`).

## Main definitions

* `SeparableCellTwo`: the statement (SEP) of Definition 9.24.17, part 5.
* `SeparableChangeOfBase`: Proposition 9.24.31 of the handbook, the separable case over another base. This is a named statement, not an axiom.
* `NotBothDistancesInfinite`: Lemma 9.51.4, part 3, of the handbook, in the form with no `τ`. This is a named statement, not an axiom.
* `IsFiniteSeparableImmediate`: `L` is finite, separable and immediate over `N`.
* `fieldIn`, `xIn`, `firstIn`, `secondIn`: the field `k(X, s₁, s₂)` in `Ω` and its generators.

## Main results

* `isImmediateSecondLevel_fieldIn`: Lemma 9.6.5, part 1, in the form used here. If `(X, s₁, s₂)` is algebraically independent and `s₁, s₂` lie in a field that is immediate over `k(X)`, then `(X, s₁, s₂)` are data of Target T5 for `k(X, s₁, s₂)`.
* `algebraicIndependent_of_isAlgebraic`: the transcendence degree argument of Lemma 9.51.4.
* `exists_of_isGood`: Cases A and B1 for one set of data.
* `exists_of_fieldIn`: Cases A, B1 and B2 for the data `(x, s₁, s₂)` of Step 1.
* `henselianRationalSecondLevel_of_termination_of_separable`: Theorem 9.51.5, part 3. The named statements `SeparableChangeOfBase`, `NotBothDistancesInfinite` and `ClosureCoordinate`, with (TERM) and (SEP), give (HR-R).
* `purelyInseparableSecondLevel_of_termination_of_separable`: (PURE) from the same statements.
* `henselianSkeleton_of_separable`: the statement `Singularity.T5Assembly.HenselianSkeleton` from (SEP) and the named statements. The hypotheses of the skeleton on the grading and on (PURE) are not used.

## What is not proved

* (SEP) and (TERM) are not proved. (TERM) on cell 4 (`Singularity.T5Termination.AlgebraicTypeTerminationCellFour`) is false at `τ = 1` (handbook Theorem 9.71.8), so the theorems with the hypothesis (TERM) are vacuous. The route of Theorem 9.51.5 uses (TERM) on new data `(x, s₁, s₂)` that need not lie in the class (O), so the live form `Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne` does not replace it.
* `SeparableChangeOfBase` (Proposition 9.24.31) is not proved here. Its proof uses a `p`-basis `(x, s₁, s₂)` of a finitely generated field `F₂` with `L = h(F₂)` (Lemmas 3.55.4 and 3.55.5 of the handbook).
* `NotBothDistancesInfinite` (Lemma 9.51.4, part 3) is not proved. It needs the invariant `τ` (Definition 9.8.1), the closures `cl(S)` in the completion of `Ω` (Lemma 9.8.2) and Proposition 9.8.6. None of these is in Lean.
* `ClosureCoordinate` (Theorem 9.51.2, part 2) is not proved. It needs Section 9.10 of the handbook.
* Theorem 9.51.5, part 1 (condition (C)), is not proved. It needs Theorem 9.51.2, case (iii), and Section 9.10.

## References

* Volume 9, Section 9.51 of the handbook (Lemma 9.51.4, Theorem 9.51.5, Theorem 9.51.2).
* Volume 9, Section 9.24 of the handbook (Definition 9.24.17, Proposition 9.24.18, Proposition 9.24.31).
* Volume 9, Lemma 9.6.5, Section 9.8 (Definition 9.8.1, Lemma 9.8.2, Proposition 9.8.6) and Theorem 9.2.4.
-/

open IntermediateField Polynomial

universe u

namespace Singularity

namespace T5TermSepHR

open T1DescentAssembly T5Bridge T5Assembly T5DimThree T5LambdaTwoInfinite T5Termination

/-! ### The statements -/

/-- **The separable statement on cell 2** (SEP, Definition 9.24.17, part 5, of the handbook, Volume 9, Section 9.24). Let `(x, t₁, t₂)` be the data of T5-R, let the distance `λ₁` of `t₁` from `k(x)` be finite, and let `t₂` have the transcendental approximation type over the henselization `N₁` of `k(x, t₁)` in `Ω`. Let `L` be a finite, separable and immediate extension of the henselization `N₂` of `F` in `Ω`. Then there are `t₁', t₂' ∈ L` such that `L` is the henselization of `k(x, t₁', t₂')` in `Ω`.

This is a definition of a proposition, not an axiom. It is open. -/
def SeparableCellTwo (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        HasTranscendentalApproximationType W (henselization W.valuation (baseIn k Ω x t₁))
          (algebraMap F Ω t₂) →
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

/-- **The separable case over another base** (Proposition 9.24.31 of the handbook, Volume 9, Section 9.24). Let `(x, t₁, t₂)` be the data of T5-R, and let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then there are `s₁, s₂ ∈ L` such that the henselization `N₂'` of `k(x, s₁, s₂)` in `Ω` is in `L`, and `L/N₂'` is finite and separable.

The handbook also says that `(x, s₁, s₂)` are data of Target T5 and that `L/N₂'` is immediate. These parts follow from the statement here (`isImmediateSecondLevel_fieldIn`). The proof in the handbook writes `L = h(F₂)` for a finitely generated field `F₂ ⊇ F`, and takes a `p`-basis `(x, s₁, s₂)` of `F₂` (Lemmas 3.55.4 and 3.55.5). Then `F₂/k(x, s₁, s₂)` is finite and separable.

This is a definition of a proposition, not an axiom. It is not proved in Lean. -/
def SeparableChangeOfBase (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ s₁ ∈ L, ∃ s₂ ∈ L, ∃ hle' : henselization W.valuation
                (adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) ≤ L,
              FiniteDimensional ↥(henselization W.valuation
                  (adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x))))))
                ↥(extendScalars hle') ∧
              Algebra.IsSeparable ↥(henselization W.valuation
                  (adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x))))))
                ↥(extendScalars hle')

/-- **At most one new distance is infinite** (Lemma 9.51.4, part 3, of the handbook, Volume 9, Section 9.51, in the form with no `τ`). Let `(x, t₁, t₂)` be the data of T5-R for `F`. Let `K ⊆ Ω` be a field with data `(x, s₁, s₂)` of Target T5 with the same `x`, and let `F` be algebraic over `K`. Then the distance of `s₁` from `k(x)` or the distance of `s₂` from `k(x, s₁)` is finite.

On paper: `F` and `K` are algebraic over each other, so `τ(K) = τ(F)`, and `τ(F) ∈ {1, 2}` (Lemma 9.51.4, part 2, and Proposition 9.8.6). If both distances are infinite, then `K ⊆ cl(∅)` (Lemma 9.8.2, parts 1 and 4), so `τ(K) = 0`. The handbook states the lemma for `τ(F) = 1`, and its proof does not use `τ(F) = 1`.

This is a definition of a proposition, not an axiom. It is not proved in Lean: the invariant `τ`, the closures `cl(S)` and Proposition 9.8.6 are not in Lean. -/
def NotBothDistancesInfinite (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ (K : IntermediateField k Ω) (xK : Fin m → K) (s₁ s₂ : K),
          (∀ i, (xK i : Ω) = algebraMap F Ω (x i)) →
          IsImmediateSecondLevel k (W.comap (algebraMap K Ω)) xK s₁ s₂ →
          (∀ a : F, IsAlgebraic K (algebraMap F Ω a)) →
            HasFiniteDistance (W.comap (algebraMap K Ω)) (adjoin k (Set.range xK)) s₁ ∨
              HasFiniteDistance (W.comap (algebraMap K Ω)) (adjoin k (insert s₁ (Set.range xK))) s₂

/-! ### The fields `k(X, s₁, s₂)` in `Ω` -/

section Fields

variable (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ}

/-- `L` is finite, separable and immediate over `N`. -/
def IsFiniteSeparableImmediate (W : ValuationSubring Ω) (N L : IntermediateField k Ω) : Prop :=
  ∃ hle : N ≤ L, FiniteDimensional N (extendScalars hle) ∧
    Algebra.IsSeparable N (extendScalars hle) ∧ IsImmediateOver W N L

/-- The field `k(X, s₁, s₂)` in `Ω`. -/
abbrev fieldIn (X : Fin m → Ω) (s₁ s₂ : Ω) : IntermediateField k Ω :=
  adjoin k (insert s₂ (insert s₁ (Set.range X)))

/-- The elements `X` of `k(X, s₁, s₂)`. -/
def xIn (X : Fin m → Ω) (s₁ s₂ : Ω) : Fin m → fieldIn k X s₁ s₂ := fun i =>
  ⟨X i, subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self i)))⟩

/-- The element `s₁` of `k(X, s₁, s₂)`. -/
def firstIn (X : Fin m → Ω) (s₁ s₂ : Ω) : fieldIn k X s₁ s₂ :=
  ⟨s₁, subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩

/-- The element `s₂` of `k(X, s₁, s₂)`. -/
def secondIn (X : Fin m → Ω) (s₁ s₂ : Ω) : fieldIn k X s₁ s₂ :=
  ⟨s₂, subset_adjoin k _ (Set.mem_insert _ _)⟩

variable {k}

theorem comp_xIn (X : Fin m → Ω) (s₁ s₂ : Ω) :
    algebraMap (fieldIn k X s₁ s₂) Ω ∘ xIn k X s₁ s₂ = X := rfl

/-- The image of `k(X)` in `Ω`. -/
theorem map_adjoin_range_xIn (X : Fin m → Ω) (s₁ s₂ : Ω) :
    (adjoin k (Set.range (xIn k X s₁ s₂))).map (fieldIn k X s₁ s₂).val = adjoin k (Set.range X) := by
  rw [T4ClosureForm.map_adjoin_range]
  rfl

/-- The image of `k(X, s₁)` in `Ω`. -/
theorem map_adjoin_insert_xIn (X : Fin m → Ω) (s₁ s₂ : Ω) :
    (adjoin k (insert (firstIn k X s₁ s₂) (Set.range (xIn k X s₁ s₂)))).map
      (fieldIn k X s₁ s₂).val = adjoin k (insert s₁ (Set.range X)) := by
  rw [T4ClosureForm.map_adjoin_insert]
  rfl

/-- The field `k(X, s₁)` of the data `(X, s₁, s₂)` in `Ω`. -/
theorem baseIn_fieldIn (X : Fin m → Ω) (s₁ s₂ : Ω) :
    baseIn k Ω (xIn k X s₁ s₂) (firstIn k X s₁ s₂) = adjoin k (insert s₁ (Set.range X)) :=
  map_adjoin_insert_xIn X s₁ s₂

/-- The image of a subfield `K` of `Ω` in `Ω` is `K`. -/
theorem fieldRange_toAlgHom (K : IntermediateField k Ω) :
    (IsScalarTower.toAlgHom k K Ω).fieldRange = K := fieldRange_val K

/-- **A finite distance in `K` is finite in `Ω`.** -/
theorem hasFiniteDistance_map_val {W : ValuationSubring Ω} {K : IntermediateField k Ω}
    {E : IntermediateField k K} {a : K} (h : HasFiniteDistance (W.comap (algebraMap K Ω)) E a) :
    HasFiniteDistance W (E.map K.val) (a : Ω) := by
  obtain ⟨y, hy0, hy⟩ := h
  refine ⟨(y : Ω), fun h0 => hy0 (Subtype.ext h0), fun c hc => ?_⟩
  obtain ⟨c', hc', rfl⟩ := (IntermediateField.mem_map _).1 hc
  have h1 := (valuation_le_iff_of_comap_eq (A := W) (f := algebraMap K Ω) rfl y (a - c')).1
    (hy c' hc')
  rw [map_sub] at h1
  exact h1

/-- **The data of Target T5 in `k(X, s₁, s₂)`** (Lemma 9.6.5, part 1, of the handbook, in the form used in the proof of Theorem 9.51.5). Let the values of `X` be independent, let `(s₂, s₁, X)` be algebraically independent over `k`, and let `X`, `s₁` and `s₂` lie in a field `M` that is immediate over `k(X)`. Then `(X, s₁, s₂)` are data of Target T5 for `K = k(X, s₁, s₂)` with the valuation `W ∩ K`. -/
theorem isImmediateSecondLevel_fieldIn {W : ValuationSubring Ω} {X : Fin m → Ω} {s₁ s₂ : Ω}
    (hX : IsValueIndependent W X) {M : IntermediateField k Ω}
    (hM : IsImmediateOver W (adjoin k (Set.range X)) M) (hXM : ∀ i, X i ∈ M) (hs₁ : s₁ ∈ M)
    (hs₂ : s₂ ∈ M)
    (hAI : AlgebraicIndependent k
      fun o : Option (Option (Fin m)) => o.elim s₂ fun o' => o'.elim s₁ X) :
    IsImmediateSecondLevel k (W.comap (algebraMap (fieldIn k X s₁ s₂) Ω)) (xIn k X s₁ s₂)
      (firstIn k X s₁ s₂) (secondIn k X s₁ s₂) := by
  set K := fieldIn k X s₁ s₂ with hK
  have hKM : K ≤ M := adjoin_le_iff.2 (by
    rintro z (rfl | rfl | ⟨i, rfl⟩)
    · exact hs₂
    · exact hs₁
    · exact hXM i)
  have himmK : IsImmediateOver W (adjoin k (Set.range X)) K :=
    ⟨fun z hz => hM.1 z (hKM hz), fun z hz h1 => hM.2 z (hKM hz) h1⟩
  have hAIK : AlgebraicIndependent k fun o : Option (Option (Fin m)) =>
      o.elim (secondIn k X s₁ s₂) fun o' => o'.elim (firstIn k X s₁ s₂) (xIn k X s₁ s₂) := by
    refine AlgebraicIndependent.of_comp K.val ?_
    have heq : (K.val ∘ fun o : Option (Option (Fin m)) =>
        o.elim (secondIn k X s₁ s₂) fun o' => o'.elim (firstIn k X s₁ s₂) (xIn k X s₁ s₂)) =
        fun o : Option (Option (Fin m)) => o.elim s₂ fun o' => o'.elim s₁ X := by
      funext o
      rcases o with _ | (_ | i) <;> rfl
    rw [heq]
    exact hAI
  have hX1 : adjoin k (Set.range X) ≤ adjoin k (insert s₁ (Set.range X)) :=
    adjoin.mono k _ _ (Set.subset_insert _ _)
  have h1K : adjoin k (insert s₁ (Set.range X)) ≤ K :=
    adjoin.mono k _ _ (Set.subset_insert _ _)
  have hmapTop : (⊤ : IntermediateField k K).map K.val = K := by
    rw [← AlgHom.fieldRange_eq_map, fieldRange_val]
  refine ⟨T5ExchangeBase.isValueIndependent_of_comp (f := K.val) (x := xIn k X s₁ s₂) rfl hX,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine (T4ClosureForm.isImmediateOver_map_iff (VB := W) (f := K.val) rfl _ _).1 ?_
    rw [map_adjoin_range_xIn, map_adjoin_insert_xIn]
    exact ⟨fun z hz => himmK.1 z (h1K hz), fun z hz h1 => himmK.2 z (h1K hz) h1⟩
  · exact transcendental_adjoin_of_algebraicIndependent (AlgebraicIndependent.option_iff.1 hAIK).1
  · refine (T4ClosureForm.isImmediateOver_map_iff (VB := W) (f := K.val) rfl _ _).1 ?_
    rw [map_adjoin_insert_xIn, hmapTop]
    refine ⟨fun z hz => ?_, fun z hz h1 => ?_⟩
    · obtain ⟨c, hc, hzc⟩ := himmK.1 z hz
      exact ⟨c, hX1 hc, hzc⟩
    · obtain ⟨c, hc, hzc⟩ := himmK.2 z hz h1
      exact ⟨c, hX1 hc, hzc⟩
  · rw [IntermediateField.transcendental_adjoin_iff,
      ← Option.range_elim (firstIn k X s₁ s₂) (xIn k X s₁ s₂)]
    exact (AlgebraicIndependent.option_iff.1 hAIK).2
  · apply IntermediateField.map_injective K.val
    rw [hmapTop, adjoin_map, Set.image_insert_eq, Set.image_insert_eq, ← Set.range_comp]
    rfl

/-- **A subfield keeps the rank one.** Let the value group of `W` be archimedean, and let the values of `X` be independent with `m > 0`. Then `W ∩ k(X, s₁, s₂)` has dimension 1. -/
theorem ringKrullDim_fieldIn {W : ValuationSubring Ω}
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {X : Fin m → Ω} (hX : IsValueIndependent W X) (hm : 0 < m) (s₁ s₂ : Ω) :
    ringKrullDim (W.comap (algebraMap (fieldIn k X s₁ s₂) Ω)) = 1 := by
  have hXK : X ⟨0, hm⟩ ∈ fieldIn k X s₁ s₂ := (xIn k X s₁ s₂ ⟨0, hm⟩).2
  have hne := T5ExchangeBase.valuation_ne_one hX ⟨0, hm⟩
  have h0 : X ⟨0, hm⟩ ≠ 0 := hX.1 ⟨0, hm⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact T5ExchangeBase.ringKrullDim_comap_eq_one W _ harch hXK h0 hlt
  · refine T5ExchangeBase.ringKrullDim_comap_eq_one W _ harch (inv_mem hXK) (inv_ne_zero h0) ?_
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt

/-- **The new transcendence basis** (the transcendence degree argument in the proof of Lemma 9.51.4). Let `trdeg_k Ω = m + 2`, and let `Ω` be algebraic over `k[X, s₁, s₂]`. Then `(s₂, s₁, X)` is algebraically independent over `k`. -/
theorem algebraicIndependent_of_isAlgebraic (htr : Algebra.trdeg k Ω = (m + 2 : ℕ))
    {X : Fin m → Ω} {s₁ s₂ : Ω}
    (halg : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (insert s₂ (insert s₁ (Set.range X)))) z) :
    AlgebraicIndependent k fun o : Option (Option (Fin m)) => o.elim s₂ fun o' => o'.elim s₁ X := by
  have hr : Set.range (fun o : Option (Option (Fin m)) => o.elim s₂ fun o' => o'.elim s₁ X) =
      insert s₂ (insert s₁ (Set.range X)) := by
    rw [Option.range_elim, Option.range_elim]
  have : Algebra.IsAlgebraic (Algebra.adjoin k
      (Set.range (fun o : Option (Option (Fin m)) => o.elim s₂ fun o' => o'.elim s₁ X))) Ω := by
    rw [hr]
    exact ⟨halg⟩
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (R := k)
    (x := fun o : Option (Option (Fin m)) => o.elim s₂ fun o' => o'.elim s₁ X) ?_).1
  rw [htr]
  simp only [Cardinal.mk_option, Cardinal.mk_fin, Cardinal.lift_add, Cardinal.lift_natCast,
    Cardinal.lift_one]
  push_cast
  rw [add_assoc]
  norm_num

/-- **An element algebraic over `h(K)` is algebraic over `k[S]`**, for `K = k(S)`. Each element of the henselization of `K` is algebraic over `K`. -/
theorem isAlgebraic_algebraAdjoin_of_henselization (W : ValuationSubring Ω) {S : Set Ω} {z : Ω}
    (hz : IsAlgebraic (henselization W.valuation (adjoin k S)) z) :
    IsAlgebraic (Algebra.adjoin k S) z := by
  have h1 : IsAlgebraic (Algebra.adjoin k
      ((henselization W.valuation (adjoin k S) : IntermediateField k Ω) : Set Ω)) z := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff, IntermediateField.adjoin_self]
    exact hz
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic (fun y hy => ?_) h1
  exact IntermediateField.isAlgebraic_adjoin_iff.1
    (T5ExchangeBase.isAlgebraic_of_mem_henselization W hy.1)

/-- An element of a finite extension `L` of `N` is algebraic over `N`. -/
theorem isAlgebraic_of_mem_of_finiteDimensional {N L : IntermediateField k Ω} (hle : N ≤ L)
    [FiniteDimensional N (extendScalars hle)] {z : Ω} (hz : z ∈ L) : IsAlgebraic N z := by
  have h : IsIntegral N (⟨z, hz⟩ : extendScalars hle) := Algebra.IsIntegral.isIntegral _
  exact (h.map (IsScalarTower.toAlgHom N (extendScalars hle) Ω)).isAlgebraic

end Fields

/-! ### The data of `F` in `Ω` -/

section Data

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] [Algebra.IsAlgebraic F Ω] {V : ValuationSubring F}
  {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}

/-- **The transcendence degree of `Ω`.** For the data of Target T5, `trdeg_k Ω = trdeg_k F = m + 2`. -/
theorem trdeg_eq_of_isImmediateSecondLevel (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsImmediateSecondLevel k V x t₁ t₂) : Algebra.trdeg k Ω = (m + 2 : ℕ) := by
  rw [← trdeg_add_eq k F (A := Ω), trdeg_eq_zero (R := F) (A := Ω), add_zero]
  exact T5DimThree.trdeg_eq hk hd

/-- **`Ω` is algebraic over `k[x, t₁, t₂]`.** -/
theorem isAlgebraic_algebraAdjoin (hd : IsImmediateSecondLevel k V x t₁ t₂) (z : Ω) :
    IsAlgebraic (Algebra.adjoin k (insert (algebraMap F Ω t₂) (insert (algebraMap F Ω t₁)
      (Set.range (algebraMap F Ω ∘ x))))) z := by
  have hF : IsAlgebraic (IsScalarTower.toAlgHom k F Ω).fieldRange z := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := F) z
    exact (isAlgebraic_ringHom_iff_of_comp_eq
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F Ω)).toRingEquiv (RingHom.id Ω)
      Function.injective_id (RingHom.ext fun _ => rfl)).2 h
  have hrange : (IsScalarTower.toAlgHom k F Ω).fieldRange = adjoin k (insert (algebraMap F Ω t₂)
      (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) := by
    rw [AlgHom.fieldRange_eq_map, ← hd.2.2.2.2.2, adjoin_map, Set.image_insert_eq,
      Set.image_insert_eq, ← Set.range_comp]
    rfl
  rw [hrange] at hF
  exact IntermediateField.isAlgebraic_adjoin_iff.1 hF

/-- **The new data are algebraic over the old ones.** Let `t₁` and `t₂` be algebraic over `k[x, s₁, s₂]` in `Ω`. Then `Ω` is algebraic over `k[x, s₁, s₂]`. -/
theorem isAlgebraic_of_isAlgebraic (hd : IsImmediateSecondLevel k V x t₁ t₂) {s₁ s₂ : Ω}
    (h₁ : IsAlgebraic (Algebra.adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x)))))
      (algebraMap F Ω t₁))
    (h₂ : IsAlgebraic (Algebra.adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x)))))
      (algebraMap F Ω t₂)) (z : Ω) :
    IsAlgebraic (Algebra.adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) z := by
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic (fun y hy => ?_) (isAlgebraic_algebraAdjoin hd z)
  obtain ⟨hy, hyS⟩ := hy
  rcases hy with rfl | rfl | hy
  · exact h₂
  · exact h₁
  · exact absurd (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy)) hyS

/-- **A field over `N₂` is immediate over `k(x)`.** Let `L` be immediate over the henselization `N₂` of `F` in `Ω`. Then `L` is immediate over `k(x)`. -/
theorem isImmediateOver_of_henselization [IsAlgClosed Ω] (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hd : IsImmediateSecondLevel k V x t₁ t₂) {L : IntermediateField k Ω}
    (himm : IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      L) :
    IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) L := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun _ _ he hy =>
    exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hFimm : IsImmediateOver V (adjoin k (Set.range x)) ⊤ :=
    T5ExchangeBase.isImmediateOver_trans hd.2.1 hd.2.2.2.1
  have hΩimm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x)))
      (IsScalarTower.toAlgHom k F Ω).fieldRange := by
    have h := (T4ClosureForm.isImmediateOver_map_iff (VB := W)
      (f := IsScalarTower.toAlgHom k F Ω) hW _ _).2 hFimm
    rw [T4ClosureForm.map_adjoin_range, ← AlgHom.fieldRange_eq_map] at h
    exact h
  have hNimm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x)))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :=
    T5ExchangeBase.isImmediateOver_of_forall_approx hΩimm fun z hz y hy =>
      exists_valuation_sub_lt_of_mem_henselization W harch _ hz hy
  exact T5ExchangeBase.isImmediateOver_trans hNimm himm

/-- **Proposition 9.24.18, part 1, in the form used here.** For the data of T5-R, if the approximation type of `t₂` over `N₁ = h(k(x, t₁))` is not algebraic, then it is transcendental. -/
theorem hasTranscendentalApproximationType_of_not_isAlgebraic [IsAlgClosed Ω]
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (h : ¬ IsAlgebraicApproximationType W (henselization W.valuation (baseIn k Ω x t₁))
      (algebraMap F Ω t₂)) :
    HasTranscendentalApproximationType W (henselization W.valuation (baseIn k Ω x t₁))
      (algebraMap F Ω t₂) := by
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by rw [hW]; exact hV
  have hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ :=
    fun hA => h ((isAlgebraicApproximationType_henselization_iff hW hk hV hd).2 hA)
  exact (hasTranscendentalApproximationType_henselization_iff hdim _ _).1
    ((hasTranscendentalApproximationType_map_iff (f := IsScalarTower.toAlgHom k F Ω) hW).1
      (hasTranscendentalApproximationType_secondLevel hd hnot))

end Data

/-! ### The case analysis -/

section Cases

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

/-- **Cases A and B1 of the proof of Theorem 9.51.5** (handbook, Volume 9, Section 9.51). Let `(x, t₁, t₂)` be the data of Target T5, let one of the two distances be finite, and let `t₂` have the transcendental type over `N₁` when both distances are finite. Let `L` be finite, separable and immediate over `N₂`. Then `L = h(k(x, t₁', t₂'))` with `t₁', t₂' ∈ L`. If one distance is infinite, Theorem 9.51.2, case (i) or (ii), gives the claim. If both are finite, (SEP) gives the claim. -/
theorem exists_of_isGood (hp : p.Prime) (hCC : ClosureCoordinate.{u} p)
    (hS : SeparableCellTwo.{u} p) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsImmediateSecondLevel k V x t₁ t₂)
    (hnb : HasFiniteDistance V (adjoin k (Set.range x)) t₁ ∨
      HasFiniteDistance V (adjoin k (insert t₁ (Set.range x))) t₂)
    (hgood : HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
      HasFiniteDistance V (adjoin k (insert t₁ (Set.range x))) t₂ →
      HasTranscendentalApproximationType W (henselization W.valuation (baseIn k Ω x t₁))
        (algebraMap F Ω t₂))
    {L : IntermediateField k Ω}
    (hL : IsFiniteSeparableImmediate k W
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) L) :
    ∃ t₁' ∈ L, ∃ t₂' ∈ L, IsHenselizationIn W.valuation
      (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) L := by
  obtain ⟨hle, hfin, hsep, himm⟩ := hL
  by_cases h₁ : HasFiniteDistance V (adjoin k (Set.range x)) t₁
  · by_cases h₂ : HasFiniteDistance V (adjoin k (insert t₁ (Set.range x))) t₂
    · exact hS hp k F Ω V W hW hk hV m x t₁ t₂ (hd.isRationalSecondLevel h₂) h₁ (hgood h₁ h₂) L
        hle hfin hsep himm
    · exact henselianRationalLambdaTwoInfinite_of_closureCoordinate hCC hp k F Ω V W hW hk hV m x
        t₁ t₂ hd h₁ h₂ L hle hfin himm
  · have h₂ := hnb.resolve_left h₁
    exact henselianRationalLambdaOneInfinite_of_closureCoordinate hCC hp k F Ω V W hW hk hV m x
      t₁ t₂ hd h₁ h₂ L hle hfin himm

omit [IsAlgClosed k] [IsAlgClosed Ω] in
/-- **The data in `k(x, s₁, s₂)`.** Let `(x, t₁, t₂)` be the data of T5-R, let `s₁, s₂ ∈ L` for a field `L` that is immediate over `k(x)` and contains `x`, and let `Ω` be algebraic over `k[x, s₁, s₂]`. Then `Ω` is algebraic over `K = k(x, s₁, s₂)`, the triple `(x, s₁, s₂)` are data of Target T5 for `K`, the field `k` is in `W ∩ K`, and `W ∩ K` has rank one. -/
theorem data_fieldIn (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (hd : IsImmediateSecondLevel k V x t₁ t₂) {L : IntermediateField k Ω}
    (hLimm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) L)
    (hxL : ∀ i, algebraMap F Ω (x i) ∈ L) {s₁ s₂ : Ω} (hs₁ : s₁ ∈ L) (hs₂ : s₂ ∈ L)
    (halg : ∀ z : Ω, IsAlgebraic
      (Algebra.adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) z) :
    Algebra.IsAlgebraic (fieldIn k (algebraMap F Ω ∘ x) s₁ s₂) Ω ∧
      IsImmediateSecondLevel k
        (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) s₁ s₂) Ω))
        (xIn k (algebraMap F Ω ∘ x) s₁ s₂) (firstIn k (algebraMap F Ω ∘ x) s₁ s₂)
        (secondIn k (algebraMap F Ω ∘ x) s₁ s₂) ∧
      (∀ a : k, algebraMap k (fieldIn k (algebraMap F Ω ∘ x) s₁ s₂) a ∈
        W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) s₁ s₂) Ω)) ∧
      ringKrullDim (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) s₁ s₂) Ω)) = 1 := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun _ _ he hy =>
    exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hXW : IsValueIndependent W (algebraMap F Ω ∘ x) :=
    T4ClosureForm.isValueIndependent_comp (f := IsScalarTower.toAlgHom k F Ω) hW hd.1
  refine ⟨IntermediateField.isAlgebraic_adjoin_iff_top.2 ⟨halg⟩,
    isImmediateSecondLevel_fieldIn hXW hLimm hxL hs₁ hs₂
      (algebraicIndependent_of_isAlgebraic (trdeg_eq_of_isImmediateSecondLevel hk hd) halg),
    fun a => ?_, ringKrullDim_fieldIn harch hXW (pos_of_isImmediateSecondLevel hk hV hd) s₁ s₂⟩
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k F Ω]
  have h := hk a
  rw [← hW] at h
  exact h

/-- **Cases A, B1 and B2 of the proof of Theorem 9.51.5** (handbook, Volume 9, Section 9.51). Let `(x, t₁, t₂)` be the data of T5-R, and let `L` be immediate over `k(x)`. Let `s₁, s₂ ∈ L`, let `Ω` be algebraic over `k[x, s₁, s₂]`, and let `L` be finite, separable and immediate over `N₂' = h(k(x, s₁, s₂))`. Then `L = h(k(x, t₁', t₂'))` with `t₁', t₂' ∈ L`.

If both distances of `(x, s₁, s₂)` are finite and the type of `s₂` over `N₁'` is algebraic, then (TERM) gives a henselian good pair `(s₁', s₂')` of `N₂'`. The triple `(x, s₁', s₂')` are data of Target T5 with `h(k(x, s₁', s₂')) = N₂'` (Lemma 9.6.5, part 1), and `s₂'` is good over `h(k(x, s₁'))`. In all other cases `exists_of_isGood` applies to `(x, s₁, s₂)`.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `AlgebraicTypeTermination p` fails at `τ = 1`. -/
theorem exists_of_fieldIn (hp : p.Prime) (hCC : ClosureCoordinate.{u} p)
    (hT : AlgebraicTypeTermination.{u} p) (hS : SeparableCellTwo.{u} p)
    (hNB : NotBothDistancesInfinite.{u} p) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) {L : IntermediateField k Ω}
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
      (adjoin k (insert (firstIn k X s₁ s₂) (Set.range (xIn k X s₁ s₂)))) (secondIn k X s₁ s₂) ∧
    IsAlgebraicApproximationType W
      (henselization W.valuation (baseIn k Ω (xIn k X s₁ s₂) (firstIn k X s₁ s₂))) s₂
  · -- Case B2: (TERM) gives a henselian good pair.
    obtain ⟨h₁, h₂, hA⟩ := hcase
    obtain ⟨u₁, hu₁, u₂, hu₂, hhens, hgood⟩ := hT hp k K Ω (W.comap (algebraMap K Ω)) W rfl hkK
      hVK m (xIn k X s₁ s₂) (firstIn k X s₁ s₂) (secondIn k X s₁ s₂)
      (hdK.isRationalSecondLevel h₂) h₁ hA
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
  · -- Cases A and B1.
    have hres := exists_of_isGood hp hCC hS rfl hkK hVK hdK hnbK (fun h₁ h₂ =>
      hasTranscendentalApproximationType_of_not_isAlgebraic rfl hkK hVK
        (hdK.isRationalSecondLevel h₂) (fun hA => hcase ⟨h₁, h₂, hA⟩)) hLK
    rw [comp_xIn] at hres
    exact hres

end Cases

/-! ### Theorem 9.51.5 -/

variable {p : ℕ}

/-- **Theorem 9.51.5, part 3, of the handbook** (Volume 9, Section 9.51: (TERM) and (SEP) give (HR-R) for every `τ`). The named statements `SeparableChangeOfBase` (Proposition 9.24.31), `NotBothDistancesInfinite` (Lemma 9.51.4, part 3) and `ClosureCoordinate` (Theorem 9.51.2, part 2), with (TERM) and (SEP), give (HR-R) for all data of T5-R.

Let `L` be a finite immediate extension of `N₂`. The change of base gives `s₁, s₂ ∈ L` with `L` finite and separable over `N₂' = h(k(x, s₁, s₂))`. The elements `t₁, t₂` are in `L`, so they are algebraic over `N₂'` and over `k(x, s₁, s₂)`. So `Ω` is algebraic over `k(x, s₁, s₂)`. The field `L` is immediate over `k(x)`, so it is immediate over `N₂'`. Then `exists_of_fieldIn` gives the claim.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `AlgebraicTypeTermination p` fails at `τ = 1`. -/
theorem henselianRationalSecondLevel_of_termination_of_separable
    (hCB : SeparableChangeOfBase.{u} p) (hNB : NotBothDistancesInfinite.{u} p)
    (hCC : ClosureCoordinate.{u} p) (hT : AlgebraicTypeTermination.{u} p)
    (hS : SeparableCellTwo.{u} p) : HenselianRationalSecondLevel.{u} p := by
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
  exact exists_of_fieldIn hp hCC hT hS hNB hW hk hV hd hLimm hs₁ hs₂ halg
    ⟨hle', hfin', hsep', himm'⟩

/-- **(PURE) is not needed** (Theorem 9.51.5, part 3, of the handbook). The same named statements, with (TERM) and (SEP), give (PURE), the case of (HR-R) where `L/N₂` is purely inseparable.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `AlgebraicTypeTermination p` fails at `τ = 1`. -/
theorem purelyInseparableSecondLevel_of_termination_of_separable
    (hCB : SeparableChangeOfBase.{u} p) (hNB : NotBothDistancesInfinite.{u} p)
    (hCC : ClosureCoordinate.{u} p) (hT : AlgebraicTypeTermination.{u} p)
    (hS : SeparableCellTwo.{u} p) : PurelyInseparableSecondLevel.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd L hle hfin _ himm
  exact henselianRationalSecondLevel_of_termination_of_separable hCB hNB hCC hT hS hp k F Ω V W
    hW hk hV m x t₁ t₂ hd L hle hfin himm

/-- **The skeleton of T5-HR from (SEP)** (Theorem 9.51.5 of the handbook). The named statements `SeparableChangeOfBase`, `NotBothDistancesInfinite` and `ClosureCoordinate`, with (SEP), give the statement `Singularity.T5Assembly.HenselianSkeleton p`. The proof uses only the hypothesis (TERM) of the skeleton. It does not use the grading or (PURE).

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `AlgebraicTypeTermination p` of the skeleton fails at `τ = 1`, so `HenselianSkeleton p` is true with no content, and this theorem gives nothing toward T5-HR. -/
theorem henselianSkeleton_of_separable (hCB : SeparableChangeOfBase.{u} p)
    (hNB : NotBothDistancesInfinite.{u} p) (hCC : ClosureCoordinate.{u} p)
    (hS : SeparableCellTwo.{u} p) : HenselianSkeleton.{u} p := fun _ hT _ =>
  henselianRationalSecondLevel_of_termination_of_separable hCB hNB hCC hT hS

end T5TermSepHR

end Singularity
