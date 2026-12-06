/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeFailure
import Singularity.Valuation.T5FarFirstCoordinate
import Singularity.Valuation.KaplanskyAlgebraic

/-!
# The first coordinate on `τ = 1` and the field `F_ex`, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes Section 9.81 of the handbook (Volume 9), "The first coordinate on tau = 1 and the field F_ex", Parts A to D and Part F.

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `ι : F → Ω` be the embedding, `X = ι x`, `K₀ = k(X)`, `σ = ι t₁`, `s = ι t₂`, `E = K₀(σ)`, `U = K₀(s)` and `N₂ = h(ι F)`. For a first coordinate `s₁ ∈ N₂`, transcendental over `K₀`, put `B₁ = k(X, s₁)` and `N' = E_{s₁} = h(B₁)` (`Singularity.T5FirstLevel.firstLevel`). The closure `cl(B)` is `Singularity.T5Exchange.MemClosure`.

## The words

* **(FD)** (`HasFiniteDistances`). `λ₁ < ∞`, `dist(s₁, K₀) < ∞`, and `dist(t, B₁) < ∞` for each `t ∈ {σ, s}` that is transcendental over `B₁` (Section 9.81, the Setting).
* **(FIRST)** (`IsFirst`). (FD), condition (i), and the separability of `N₂/N'` in the form of Mac Lane (Definition 9.81.1, part 1).
* **(AM_E) at `s₁`** (`IsAMAt`). `A(E) = E_{s₁}`, and `A(E)` is algebraically maximal (Definition 9.81.1, part 5).
* **Setting NB** (`IsSettingNB`). The data of T5-R, (C) fails, `F ⊆ cl(t₂)` and `t₂ ∉ cl(t₁)`.
* **(NL')** (`IsNotAlgebraicOverClosure`). No `u ∈ N₂ \ cl(∅)` and no `η ∈ N₂` dense over `K₀(u)` make `F` algebraic over `K₀(u, η)`. Condition (NL) of Definition 9.81.1, part 6, implies it, since `K₀(u, η)` lies in `L_u`.

## Main results

* `isAlgebraicallyMaximalIn_of_isAlgMaximal`, `apc_of_isAlgMaximal` and `hasTranscendentalApproximationType_of_isAlgMaximal`: Lemma 9.59.3. Over an algebraically maximal field `N`, each element `t ∉ N` of an immediate extension of `N` has the transcendental approximation type. The proof uses the best approximations of Kaplansky.
* `exists_transcendental_isAlgebraic` and `isAlgebraic_of_transcendental`: Theorem 9.59.4, part 1, and its form for each `t ∈ N₂` transcendental over `B₁`.
* `hasFiniteDistance_iff_not_memClosure`, `not_hasFiniteDistance_firstLevel_iff`, `hasFiniteDistance_of_not_memClosure`, `not_memClosure_of_isAlgMaximal` and `memClosure_iff_isInClosure`: Lemma 9.81.2, parts 2, 3(a), 3(b), 3(c) and 3(d).
* `hasFiniteDistance_one_of_not_isComplete`: Theorem 9.81.3, part 1, from the failure of (C) in the form of Lean.
* `hasFiniteDistance_one`, `hasFiniteDistance_first`, `hasFiniteDistance_second` and `hasFiniteDistances`: Theorem 9.81.3 from (NL').
* `dichotomy`: Theorem 9.81.5.
* `hasFiniteDistances_of_not_isInClosure` and `isCompleteOverFirstLevelIn_of_isInClosure`: Theorem 9.81.6, parts 1 and 5.
* `isAMAt_of_isSepAlgMaximal`, `isFirst_iff_isSepAlgMaximal`, `isSepAlgMaximal_iff_isAMAt` and `exists_isFirst_iff_exists_isAMAt`: Theorem 9.81.7, the equivalence of (a), (b) and (c), and the last claim.
* `hasSecondGenerator_of_isAMAt`, `isHenselianGoodPair_of_isAMAt` and `finAtE_of_isAMAt`: Theorem 9.81.7, parts 1, 5 and 6.
* `not_isSepAlgMaximal_of_isExchangeFailureField`, `not_isFirst_of_isExchangeFailureField` and `not_isSepAlgMaximal_and_hasSecondGenerator`: Theorem 9.81.13, parts 1 to 3, for a field with the properties (F1) to (F4) of `Singularity.T5ExchangeFailure.IsExchangeFailureField`.

## What is not proved

* Proposition 9.59.13, part 1, with Mac Lane's criterion and Corollary 9.59.5, part 1 (`SeparableOverFirstLevelOfGenerator`), is a hypothesis.
* Lemma 9.59.2, part 2, and Corollary 9.59.5, part 1 (`Singularity.T5FirstLevel.DenseImmediateRoot` and `Singularity.T5FirstLevel.CompletionRootClosed`), and Theorem 9.8.4 (`Singularity.T5HenselDescent.TwoAgainstOne`) are hypotheses. Theorem 9.8.4 is proved in `Singularity.T5TwoAgainstOne` (`twoAgainstOne_holds`), and `Singularity.T5Unconditional` states the results of this file without it.
* Corollary 9.10.10, part 1, is not in Lean. So Theorem 9.81.3 takes (NL') as a hypothesis, and the theorems on Setting NB use the failure of (C) in the form of Lean (`Singularity.T4ClosureForm.IsCompleteOverFirstLevelIn`, with `t ∈ Ω`).
* Lemma 9.81.2, part 1, Example 9.81.4, Theorem 9.81.6, parts 2 to 4, Theorem 9.81.7, parts 3 and 4, Proposition 9.81.8, Corollaries 9.81.9 to 9.81.12, and Theorem 9.81.13, parts 4 to 6, are not in this file. They use `p`-bases, completions, the towers of Theorem 9.59.22 or Theorem 9.4.10.

## References

* The handbook, Volume 9, Section 9.81 (Lemma 9.81.2, Theorems 9.81.3, 9.81.5, 9.81.6, 9.81.7 and 9.81.13), Section 9.59 (Lemma 9.59.3, Theorem 9.59.4, Corollary 9.59.5, Proposition 9.59.13) and Section 9.8 (Theorem 9.8.4).
* [Kap42] I. Kaplansky, Maximal fields with valuations, Theorem 3.
-/

universe u

open IntermediateField Polynomial

namespace Singularity

namespace T5FirstCoordinate

open T5Bridge T5Assembly T5Exchange T5Termination T5CellThree T5ClassO T5ExchangeTauOne
  T5HenselDescent T5FirstLevel T5FarFirstCoordinate

/-! ### Lemma 9.59.3 -/

section Maximal

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- An algebraically maximal field `N` (`Singularity.T5FirstLevel.IsAlgMaximal`) is algebraically maximal in the sense of Kaplansky (`Singularity.IsAlgebraicallyMaximalIn`). -/
theorem isAlgebraicallyMaximalIn_of_isAlgMaximal {N : IntermediateField k Ω}
    (h : IsAlgMaximal W N) : IsAlgebraicallyMaximalIn N W.valuation := by
  intro E hE hI
  refine eq_bot_iff.2 fun a ha => ?_
  have haN : IsAlgebraic N a := IntermediateField.isAlgebraic_iff.1 (hE.isAlgebraic ⟨a, ha⟩)
  have hle : N ⊔ adjoin k {a} ≤ E.restrictScalars k :=
    sup_le (fun z hz => E.algebraMap_mem ⟨z, hz⟩) (adjoin_simple_le_iff.2 ha)
  have hI' : IsImmediateOver W N (N ⊔ adjoin k {a}) := by
    refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
    · by_cases hz0 : z = 0
      · exact ⟨0, N.zero_mem, by rw [hz0]⟩
      · obtain ⟨c, hc⟩ := hI.1 z (hle hz) hz0
        exact ⟨c, c.2, hc⟩
    · obtain ⟨c, hc⟩ := hI.2 z (hle hz) hz1
      exact ⟨c, c.2, hc⟩
  exact mem_bot.2 ⟨⟨a, h a haN hI'⟩, rfl⟩

variable [IsAlgClosed Ω]

/-- **Lemma 9.59.3, the algebraic point condition** (Volume 9 of the handbook). Let `N` be algebraically maximal, let `M` be an immediate extension of `N`, and let `t ∈ M \ N`. Then for each `a` algebraic over `N` there is `c ∈ N` with `v(t - c) < v(t - a)`. Let `b ∈ N` be a best approximation of `a` (Kaplansky, Theorem 3), and let `c ∈ N` be closer to `t` than `b`. If `v(t - a) ≤ v(t - c)`, then `v(t - b) ≤ v(a - b) ≤ v(a - c) ≤ v(t - c) < v(t - b)`. -/
theorem apc_of_isAlgMaximal {N M : IntermediateField k Ω} (hN : IsAlgMaximal W N) (hNM : N ≤ M)
    (hI : IsImmediateOver W N M) {t : Ω} (ht : t ∈ M) (htN : t ∉ N) :
    T5SwapLemma.AlgebraicPointCondition W N t := by
  intro a ha
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation
    (isAlgebraicallyMaximalIn_of_isAlgMaximal hN) ha
  obtain ⟨c, hc, hlt⟩ := T5Isoclinic.hasNoBestApprox_of_isImmediateOver W hNM hI ht htN b b.2
  refine ⟨c, hc, ?_⟩
  by_contra hle
  push Not at hle
  have h1 : W.valuation (a - c) ≤ W.valuation (t - c) := by
    rw [show a - c = (t - c) - (t - a) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le le_rfl hle)
  have h2 : W.valuation (t - b) ≤ max (W.valuation (t - a)) (W.valuation (a - b)) := by
    rw [show t - (b : Ω) = (t - a) + (a - b) by ring]
    exact Valuation.map_add _ _ _
  have h3 : W.valuation (a - b) ≤ W.valuation (a - c) := hb ⟨c, hc⟩
  have hA : W.valuation (t - a) < W.valuation (t - b) := lt_of_le_of_lt hle hlt
  have h4 : W.valuation (t - b) ≤ W.valuation (a - b) := by
    rcases le_max_iff.1 h2 with h | h
    · exact absurd h (not_le.2 hA)
    · exact h
  exact absurd (h4.trans (h3.trans h1)) (not_le.2 hlt)

/-- **Lemma 9.59.3** (Volume 9 of the handbook). Let `N` be algebraically maximal, let `M` be an immediate extension of `N`, and let `t ∈ M \ N`. Then the approximation type of `t` over `N` is transcendental. With a finite distance, `t` is a t-element over `N`. -/
theorem hasTranscendentalApproximationType_of_isAlgMaximal {N M : IntermediateField k Ω}
    (hN : IsAlgMaximal W N) (hNM : N ≤ M) (hI : IsImmediateOver W N M) {t : Ω} (ht : t ∈ M)
    (htN : t ∉ N) : HasTranscendentalApproximationType W N t :=
  T5SwapLemma.hasTranscendentalApproximationType_of_apc (apc_of_isAlgMaximal hN hNM hI ht htN)

end Maximal

/-! ### The words -/

section Words

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {m : ℕ}

/-- An element outside `cl(B)` has a finite distance from `B`. -/
theorem hasFiniteDistance_of_not_memClosure {W : ValuationSubring Ω} {B : IntermediateField k Ω}
    {y : Ω} (h : ¬ MemClosure W B y) : HasFiniteDistance W B y := by
  obtain ⟨e, he, hle⟩ := not_not.1 h
  exact ⟨e, he, fun c hc => hle c (isAlgebraic_algebraMap (⟨c, hc⟩ : B))⟩

variable (k) in
/-- **(FD)** (Volume 9, Section 9.81, the Setting, of the handbook). `λ₁ = dist(t₁, k(x)) < ∞`, `dist(s₁, K₀) < ∞`, and `dist(t, B₁) < ∞` for each `t ∈ {ι t₁, ι t₂}` that is transcendental over `B₁ = k(X, s₁)`. -/
def HasFiniteDistances (V : ValuationSubring F) (W : ValuationSubring Ω) (x : Fin m → F)
    (t₁ t₂ : F) (s₁ : Ω) : Prop :=
  HasFiniteDistance V (adjoin k (Set.range x)) t₁ ∧
    HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧
    (Transcendental (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) (algebraMap F Ω t₁) →
      HasFiniteDistance W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x))))
        (algebraMap F Ω t₁)) ∧
    (Transcendental (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) (algebraMap F Ω t₂) →
      HasFiniteDistance W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x))))
        (algebraMap F Ω t₂))

variable (k) in
/-- **(FIRST)** (Volume 9, Definition 9.81.1, part 1, of the handbook). The first coordinate `s₁` satisfies (FD) and condition (i), and `N₂/N'` is separable, in the form `s₁ ∉ N₂^p(X)` of Mac Lane's criterion (`Singularity.T5FirstLevel.IsSeparableOverFirstLevel`). -/
def IsFirst (p : ℕ) (V : ValuationSubring F) (W : ValuationSubring Ω) (x : Fin m → F)
    (t₁ t₂ : F) (s₁ : Ω) : Prop :=
  HasFiniteDistances k V W x t₁ t₂ s₁ ∧ IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) ∧
    IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)

variable (k) in
/-- **(AM_E) at `s₁`** (Volume 9, Definition 9.81.1, part 5, of the handbook). The relative algebraic closure `A(E)` of `E = k(X, ι t₁)` in `N₂` is `E_{s₁}`, and it is algebraically maximal. -/
def IsAMAt (W : ValuationSubring Ω) (x : Fin m → F) (t₁ : F) (s₁ : Ω) : Prop :=
  (∀ z, z ∈ firstLevel k W (algebraMap F Ω ∘ x) s₁ ↔
      z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
        IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z) ∧
    IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)

variable (k) in
/-- **Setting NB** (Volume 9, Section 9.81, the Setting, of the handbook). The data are data of T5-R, (C) fails, `F ⊆ cl(t₂)`, and `t₂ ∉ cl(t₁)`. Here (C) is in the form of Lean, with `t ∈ Ω`. -/
def IsSettingNB (V : ValuationSubring F) (W : ValuationSubring Ω) (x : Fin m → F) (t₁ t₂ : F) :
    Prop :=
  IsRationalSecondLevel k V x t₁ t₂ ∧ (¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∧
    IsInClosure k F W (baseIn k Ω x t₂) ∧ ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂)

variable (k) in
/-- **(NL')**, a form of condition (NL) (Volume 9, Definition 9.81.1, part 6, of the handbook). There is no `u ∈ N₂ \ cl(∅)` with an element `η ∈ N₂`, dense over `K₀(u)`, such that `F` is algebraic over `K₀(u, η)`. Condition (NL) implies (NL'), because `K₀(u, η)` lies in `L_u`. By Corollary 9.10.10, part 1, (NL) is the failure of (C); this corollary is not in Lean. -/
def IsNotAlgebraicOverClosure (W : ValuationSubring Ω) (x : Fin m → F) : Prop :=
  ¬ ∃ u ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
    ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) u ∧
    ∃ η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      ¬ HasFiniteDistance W (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) η ∧
      ∀ a : F, IsAlgebraic (adjoin k (insert η (insert u (Set.range (algebraMap F Ω ∘ x)))))
        (algebraMap F Ω a)

/-- A field with the properties (F1) to (F4) lies in Setting NB (Volume 9, Theorem 9.81.13 of the handbook, the first claim). -/
theorem isSettingNB_of_isExchangeFailureField {V : ValuationSubring F} {W : ValuationSubring Ω}
    {x : Fin m → F} {t₁ t₂ : F} (hE : T5ExchangeFailure.IsExchangeFailureField k V W x t₁ t₂) :
    IsSettingNB k V W x t₁ t₂ :=
  ⟨hE.1, hE.2.2.2.2.2, hE.2.2.2.1, hE.2.2.1⟩

end Words

/-! ### Named statements -/

section Statements

/-- **Proposition 9.59.13, part 1, with Mac Lane's criterion** (Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀` with a finite distance from `K₀`, let `E_{s₁}` be separable-algebraically maximal, and let `N₂ = h(k(X, s₁, s))` with `s ∈ N₂`. Then `N₂/E_{s₁}` is separable, and with Corollary 9.59.5, part 1, Mac Lane's criterion gives `s₁ ∉ N₂^p(X)`. This is a definition of a proposition, not an axiom. It is not proved in Lean: it needs `p`-bases of the completion (Corollary 9.24.8). -/
def SeparableOverFirstLevelOfGenerator (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) →
          ∀ s ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
            IsHenselizationIn W.valuation
              (adjoin k (insert s (insert s₁ (Set.range (algebraMap F Ω ∘ x)))))
              (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) →
            IsSeparableOverFirstLevel k p (algebraMap F Ω ∘ x) s₁
              (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)

end Statements

/-! ### Theorem 9.59.4, part 1, and Lemma 9.81.2 -/

section Data

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- If `ι t₁`, `ι t₂` and `X` lie in `T`, then each `ι a` is algebraic over `k(T)`. -/
theorem isAlgebraic_algebraMap (hd : IsRationalSecondLevel k V x t₁ t₂) {T : Set Ω}
    (h₁ : algebraMap F Ω t₁ ∈ T) (h₂ : algebraMap F Ω t₂ ∈ T)
    (hX : Set.range (algebraMap F Ω ∘ x) ⊆ T) (a : F) :
    IsAlgebraic (adjoin k T) (algebraMap F Ω a) :=
  T5SwapLemma.isAlgebraic_of_mem (T5FarFirstCoordinate.fieldRange_le hd (subset_adjoin k T h₁) (subset_adjoin k T h₂)
    (fun i => subset_adjoin k T (hX ⟨i, rfl⟩)) (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩))

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- Each element of `N₂` is algebraic over `k(X, ι t₁, ι t₂)`. -/
theorem isAlgebraic_of_mem_N₂ (hd : IsRationalSecondLevel k V x t₁ t₂) {z : Ω}
    (hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    IsAlgebraic (adjoin k (insert (algebraMap F Ω t₂)
      (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x))))) z :=
  isAlgebraic_mono (T5FarFirstCoordinate.fieldRange_le hd
    (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (subset_adjoin k _ (Set.mem_insert _ _))
    (fun i => subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self (f := algebraMap F Ω ∘ x) i)))))
    (T5ExchangeBase.isAlgebraic_of_mem_henselization W hz)

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **Theorem 9.59.4, part 1** (Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀`. Then some `u ∈ {ι t₁, ι t₂}` is transcendental over `B₁ = k(X, s₁)`, and `N₂` is algebraic over `k(X, s₁, u)`. If `s₁` is algebraic over `E`, then `ι t₁` is algebraic over `B₁`, and `u = ι t₂`. If not, then `ι t₂` is algebraic over `k(X, ι t₁, s₁)` by the exchange property, and `u = ι t₁`. In both cases `u` is transcendental over `B₁`, since `ι t₁` and `ι t₂` are not both algebraic over `B₁`. -/
theorem exists_transcendental_isAlgebraic (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    ∃ u : Ω, (u = algebraMap F Ω t₁ ∨ u = algebraMap F Ω t₂) ∧
      Transcendental (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) u ∧
      ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        IsAlgebraic (adjoin k (insert u (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) z := by
  have hnot := not_isAlgebraic_and_isAlgebraic (transcendental_one (Ω := Ω) hd)
    (transcendental_two (Ω := Ω) hk hd) s₁
  set X := Set.range (algebraMap F Ω ∘ x) with hX
  set σ := algebraMap F Ω t₁ with hσ
  set s := algebraMap F Ω t₂ with hs
  have hgen : ∀ A : Set Ω, X ⊆ A → IsAlgebraic (adjoin k A) σ → IsAlgebraic (adjoin k A) s →
      ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        IsAlgebraic (adjoin k A) z := by
    intro A hXA h1 h2 z hz
    refine T5ExchangeFailure.isAlgebraic_of_forall (fun y hy => ?_) (isAlgebraic_of_mem_N₂ hd hz)
    rcases hy with hy | hy | hy
    · rw [hy]
      exact h2
    · rw [hy]
      exact h1
    · exact T5ExchangeFailure.isAlgebraic_of_mem (hXA hy)
  by_cases hE : IsAlgebraic (adjoin k (insert σ X)) s₁
  · have hσ1 : IsAlgebraic (adjoin k (insert s₁ X)) σ :=
      isAlgebraic_insert_of_isAlgebraic_insert hE htr
    refine ⟨s, Or.inr rfl, fun hs1 => hnot ⟨hσ1, hs1⟩, hgen (insert s (insert s₁ X))
      (fun y hy => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))
      (isAlgebraic_mono (adjoin_le_adjoin_insert s _) hσ1)
      (T5ExchangeFailure.isAlgebraic_of_mem (Set.mem_insert _ _))⟩
  · have hs1 : IsAlgebraic (adjoin k (insert s₁ (insert σ X))) s :=
      isAlgebraic_insert_of_isAlgebraic_insert (isAlgebraic_of_mem_N₂ hd hs₁) hE
    rw [Set.insert_comm s₁ σ X] at hs1
    refine ⟨σ, Or.inl rfl, fun hσ1 => hnot ⟨hσ1, ?_⟩, hgen (insert σ (insert s₁ X))
      (fun y hy => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))
      (T5ExchangeFailure.isAlgebraic_of_mem (Set.mem_insert _ _)) hs1⟩
    refine T5ExchangeFailure.isAlgebraic_of_forall (fun y hy => ?_) hs1
    rcases hy with hy | hy
    · rw [hy]
      exact hσ1
    · exact T5ExchangeFailure.isAlgebraic_of_mem hy

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **Theorem 9.59.4, part 1, for each transcendental `t`** (Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀`, and let `t ∈ N₂` be transcendental over `B₁ = k(X, s₁)`. Then `N₂` is algebraic over `k(X, s₁, t)`. -/
theorem isAlgebraic_of_transcendental (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ t : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (ht : t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htt : Transcendental (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) t) :
    ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      IsAlgebraic (adjoin k (insert t (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) z := by
  obtain ⟨u, -, -, hu⟩ := exists_transcendental_isAlgebraic hk hd hs₁ htr
  have hut : IsAlgebraic (adjoin k (insert t (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) u :=
    isAlgebraic_insert_of_isAlgebraic_insert (hu t ht) htt
  intro z hz
  refine T5ExchangeFailure.isAlgebraic_of_forall (fun y hy => ?_) (hu z hz)
  rcases hy with hy | hy
  · rw [hy]
    exact hut
  · exact T5ExchangeFailure.isAlgebraic_of_mem (Set.mem_insert_of_mem _ hy)

/-- **Lemma 9.81.2, part 2** (Volume 9 of the handbook). Let `y ∈ N₂`. Then `dist(y, K₀) < ∞` if and only if `y ∉ cl(∅)`. The direction to the closure is Proposition 9.8.6 (`Singularity.T5Exchange.hasFiniteAlgebraicDistance_of_mem_henselization`). -/
theorem hasFiniteDistance_iff_not_memClosure (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {y : Ω}
    (hy : y ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y ↔
      ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y :=
  ⟨fun h => not_not.2 (hasFiniteAlgebraicDistance_of_mem_henselization hp hW hk hV hd.1
      (T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1) hy h),
    hasFiniteDistance_of_not_memClosure⟩

omit [IsAlgClosed k] [CharP k p] [Algebra k F] [IsScalarTower k F Ω] in
/-- **Lemma 9.81.2, part 3(a)** (Volume 9 of the handbook, Lemma 9.24.15). The element `t` is dense over `N' = h(B₁)` if and only if it is dense over `B₁`. -/
theorem not_hasFiniteDistance_firstLevel_iff (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {s₁ t : Ω} :
    ¬ HasFiniteDistance W (firstLevel k W (algebraMap F Ω ∘ x) s₁) t ↔
      ¬ HasFiniteDistance W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) t := by
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by
    rw [hW]
    exact hV
  exact ⟨not_hasFiniteDistance_of_henselization hdim,
    not_hasFiniteDistance_of_le (T5SettingS.le_henselization W _)⟩

omit [IsAlgClosed k] [CharP k p] in
/-- **Lemma 9.81.2, part 3(c)** (Volume 9 of the handbook). Let `s₁ ∈ N₂`, let `N' = h(B₁)` be algebraically maximal, and let `t ∈ N₂` be transcendental over `B₁` with `dist(t, B₁) < ∞`. Then `t ∉ cl(s₁)`. By Lemma 9.59.3, `t` has the transcendental type over `N'`, so it is good over `N'`. A good element in the closure is dense (Lemma 9.66.3), and density over `N'` is density over `B₁`. -/
theorem not_memClosure_of_isAlgMaximal (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ t : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hN : IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁))
    (ht : t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htt : Transcendental (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) t)
    (hfd : HasFiniteDistance W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) t) :
    ¬ MemClosure W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) t := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hFL : firstLevel k W (algebraMap F Ω ∘ x) s₁ ≤
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
    henselization_le (adjoin_insert_le_henselization hs₁)
  have hK : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤ firstLevel k W (algebraMap F Ω ∘ x) s₁ :=
    (adjoin_le_adjoin_insert s₁ _).trans (T5SettingS.le_henselization W _)
  have hI := isImmediateOver_of_le_of_le (isImmediateOver_N₂ hW hV hd) hK
  have htN : t ∉ firstLevel k W (algebraMap F Ω ∘ x) s₁ := fun h =>
    htt (T5ExchangeBase.isAlgebraic_of_mem_henselization W h)
  have hg : IsGoodOver W (firstLevel k W (algebraMap F Ω ∘ x) s₁) t :=
    Or.inr (hasTranscendentalApproximationType_of_isAlgMaximal hN hFL hI ht htN)
  intro hcl
  have h2 := (memClosure_iff_not_hasFiniteDistance harch hg).1
    (hcl.mono (T5SettingS.le_henselization W _))
  exact (not_hasFiniteDistance_firstLevel_iff hW hV).1 h2 hfd

omit [IsAlgClosed k] [CharP k p] in
/-- **Lemma 9.81.2, part 3(d)** (Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀`, and let `t ∈ N₂` be transcendental over `B₁`. Then `t ∈ cl(s₁)` if and only if `F ⊆ cl(s₁)`. The field `F` is algebraic over `k(X, s₁, t)` (Theorem 9.59.4, part 1), and the closure of `k(X, s₁, t)` is `cl(s₁)` if `t ∈ cl(s₁)`. The converse is Lemma 9.60.1. -/
theorem memClosure_iff_isInClosure (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ t : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (ht : t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htt : Transcendental (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) t) :
    MemClosure W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) t ↔
      IsInClosure k F W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) :=
  ⟨fun h a => memClosure_of_memClosure_insert h le_rfl (memClosure_of_isAlgebraic'
      (isAlgebraic_of_transcendental hk hd hs₁ htr ht htt _ (algebraMap_mem_henselization' a))),
    fun h => memClosure_of_isInClosure hW hV h ht⟩

end Data

/-! ### Theorem 9.81.3 -/

section FiniteDistances

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- The element `ι t₂` is not in `cl(∅)`: its distance from `E` is `λ₂ < ∞` (Volume 9, the proof of Theorem 9.81.3, with Proposition 9.8.6, of the handbook). -/
theorem not_memClosure_two (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) :
    ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) (algebraMap F Ω t₂) := by
  obtain ⟨y, hy, hle⟩ := hd.2.2.2.2.2.1
  have h : HasFiniteDistance V (adjoin k (Set.range x)) t₂ :=
    ⟨y, hy, fun c hc => hle c (adjoin_le_adjoin_insert t₁ _ hc)⟩
  have hfd := hasFiniteDistance_map (Ω := Ω) hW h
  rw [map_adjoin_range] at hfd
  exact (hasFiniteDistance_iff_not_memClosure hp hW hk hV hd (algebraMap_mem_henselization' t₂)).1
    hfd

omit [IsAlgClosed k] [CharP k p] in
/-- **Theorem 9.81.3, part 1, from the failure of (C)** (Volume 9 of the handbook). If (C) fails for each `t ∈ Ω`, then `λ₁ < ∞`. If `λ₁ = ∞`, then `ι t₁` is dense over `K₀`, so over `K₀(ι t₂)`, and `F ⊆ h(K₀(ι t₂)(ι t₁))`. Then (C) holds at `ι t₂`. -/
theorem hasFiniteDistance_one_of_not_isComplete (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) :
    HasFiniteDistance V (adjoin k (Set.range x)) t₁ := by
  by_contra h
  have h1 := not_hasFiniteDistance_map (Ω := Ω) hW h
  rw [map_adjoin_range] at h1
  refine hC ⟨algebraMap F Ω t₂, isCompleteOverFirstLevelIn_of_dense_of_mem hW hV hd
    (algebraMap_mem_henselization' t₂) ?_ (not_hasFiniteDistance_of_le
      (adjoin_le_adjoin_insert _ _) h1)⟩
  rw [← T5Exchange.adjoin_insert_eq_sup]
  exact T5FarFirstCoordinate.fieldRange_le hd (T5SettingS.le_henselization W _ (subset_adjoin k _ (Set.mem_insert _ _)))
    (T5SettingS.le_henselization W _
      (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    (fun i => T5SettingS.le_henselization W _ (subset_adjoin k _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))))

/-- **Theorem 9.81.3, part 1** (Volume 9 of the handbook). Assume (NL'). Then `λ₁ < ∞`. If `λ₁ = ∞`, then `ι t₁` is dense over `K₀(ι t₂)`, and `F` is algebraic over `K₀(ι t₂, ι t₁)`, with `ι t₂ ∉ cl(∅)`. -/
theorem hasFiniteDistance_one (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hNL : IsNotAlgebraicOverClosure k W x) :
    HasFiniteDistance V (adjoin k (Set.range x)) t₁ := by
  by_contra h
  have h1 := not_hasFiniteDistance_map (Ω := Ω) hW h
  rw [map_adjoin_range] at h1
  exact hNL ⟨algebraMap F Ω t₂, algebraMap_mem_henselization' t₂,
    not_memClosure_two hp hW hk hV hd, algebraMap F Ω t₁, algebraMap_mem_henselization' t₁,
    not_hasFiniteDistance_of_le (adjoin_le_adjoin_insert _ _) h1,
    isAlgebraic_algebraMap hd (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (fun _ hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))⟩

/-- **Theorem 9.81.3, part 2** (Volume 9 of the handbook). Assume (NL'). Then `dist(s₁, K₀) < ∞` for each `s₁ ∈ N₂` transcendental over `K₀`. If not, take `u ∈ {ι t₁, ι t₂}` of Theorem 9.59.4, part 1. Then `u ∉ cl(∅)`, `s₁` is dense over `K₀(u)`, and `F` is algebraic over `K₀(u, s₁)`. -/
theorem hasFiniteDistance_first (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hNL : IsNotAlgebraicOverClosure k W x) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ := by
  by_contra h
  obtain ⟨u, hu, -, hua⟩ := exists_transcendental_isAlgebraic hk hd hs₁ htr
  have huN : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := by
    rcases hu with rfl | rfl
    · exact algebraMap_mem_henselization' t₁
    · exact algebraMap_mem_henselization' t₂
  have hucl : ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) u := by
    rcases hu with rfl | rfl
    · exact T5ExchangeForms.not_memClosure_base hp hW hk hV hd (hasFiniteDistance_one hp hW hk hV hd hNL)
    · exact not_memClosure_two hp hW hk hV hd
  refine hNL ⟨u, huN, hucl, s₁, hs₁, not_hasFiniteDistance_of_le (adjoin_le_adjoin_insert _ _) h,
    fun a => ?_⟩
  rw [Set.insert_comm]
  exact hua _ (algebraMap_mem_henselization' a)

/-- **Theorem 9.81.3, part 3** (Volume 9 of the handbook). Assume (NL'). Let `s₁ ∈ N₂` be transcendental over `K₀`, and let `t ∈ N₂` be transcendental over `B₁`. Then `dist(t, B₁) < ∞`. If not, then `s₁ ∉ cl(∅)` by part 2, `t` is dense over `K₀(s₁)`, and `F` is algebraic over `K₀(s₁, t)`. -/
theorem hasFiniteDistance_second (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hNL : IsNotAlgebraicOverClosure k W x) {s₁ t : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (ht : t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htt : Transcendental (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) t) :
    HasFiniteDistance W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) t := by
  by_contra h
  exact hNL ⟨s₁, hs₁, (hasFiniteDistance_iff_not_memClosure hp hW hk hV hd hs₁).1
    (hasFiniteDistance_first hp hW hk hV hd hNL hs₁ htr), t, ht, h,
    fun a => isAlgebraic_of_transcendental hk hd hs₁ htr ht htt _ (algebraMap_mem_henselization' a)⟩

/-- **Theorem 9.81.3** (Volume 9 of the handbook). Assume (NL'). Then each `s₁ ∈ N₂` transcendental over `K₀` satisfies (FD). -/
theorem hasFiniteDistances (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hNL : IsNotAlgebraicOverClosure k W x) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    HasFiniteDistances k V W x t₁ t₂ s₁ :=
  ⟨hasFiniteDistance_one hp hW hk hV hd hNL, hasFiniteDistance_first hp hW hk hV hd hNL hs₁ htr,
    hasFiniteDistance_second hp hW hk hV hd hNL hs₁ htr (algebraMap_mem_henselization' t₁),
    hasFiniteDistance_second hp hW hk hV hd hNL hs₁ htr (algebraMap_mem_henselization' t₂)⟩

end FiniteDistances

/-! ### Theorems 9.81.5 and 9.81.6 -/

section Dichotomy

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Theorem 9.81.5** (the dichotomy, Volume 9 of the handbook). Let the data be data of T5-R with `λ₁ < ∞`, `F ⊆ cl(t₂)` and `t₂ ∉ cl(t₁)`, and let `s₁ ∈ N₂` be transcendental over `K₀`. Then `ι t₁ ∈ cl(s₁)`, `s₁ ∉ cl(∅)`, `dist(s₁, K₀) < ∞`, and exactly one of the following holds:

* (a) `s₁` is algebraic over `E`, and `F ⊄ cl(s₁)`;
* (b) `s₁` is transcendental over `E`, and `F ⊆ cl(s₁)`.

In case (b), Theorem 9.8.4 for the pair `(ι t₁, s₁)` with `u = ι t₂` gives `ι t₁ ∈ cl(s₁)`, because `s₁ ∈ cl(t₁)` would give `ι t₂ ∈ cl(t₁)`. -/
theorem dichotomy (hTA : TwoAgainstOne.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    (hcl : IsInClosure k F W (baseIn k Ω x t₂))
    (hns : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂)) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    MemClosure W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) (algebraMap F Ω t₁) ∧
      ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧
      HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧
      ((IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) s₁ ∧
          ¬ IsInClosure k F W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) ∨
        (Transcendental (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x))))
            s₁ ∧
          IsInClosure k F W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))))) := by
  have hbase := T5ExchangeForms.not_memClosure_base (Ω := Ω) hp hW hk hV hd hlam
  rw [T5SettingS.baseIn_eq] at hcl hns
  set X := Set.range (algebraMap F Ω ∘ x) with hX
  set σ := algebraMap F Ω t₁ with hσ
  set s := algebraMap F Ω t₂ with hs
  have hσN : σ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
    algebraMap_mem_henselization' t₁
  -- the common part: `σ ∈ cl(s₁)` gives `s₁ ∉ cl(∅)`
  have hcommon : MemClosure W (adjoin k (insert s₁ X)) σ →
      ¬ MemClosure W (adjoin k X) s₁ ∧ HasFiniteDistance W (adjoin k X) s₁ := by
    intro h
    have h1 : ¬ MemClosure W (adjoin k X) s₁ := fun h0 =>
      hbase (memClosure_of_memClosure_insert h0 le_rfl h)
    exact ⟨h1, hasFiniteDistance_of_not_memClosure h1⟩
  by_cases hE : IsAlgebraic (adjoin k (insert σ X)) s₁
  · have hσ1 : IsAlgebraic (adjoin k (insert s₁ X)) σ :=
      isAlgebraic_insert_of_isAlgebraic_insert hE htr
    have hm := memClosure_of_isAlgebraic' (W := W) hσ1
    refine ⟨hm, (hcommon hm).1, (hcommon hm).2, Or.inl ⟨hE, fun h => hns ?_⟩⟩
    exact memClosure_of_memClosure_insert (memClosure_of_isAlgebraic' hE)
      (adjoin_le_adjoin_insert σ X) (h t₂)
  · have hs1 : IsAlgebraic (adjoin k (insert s₁ (insert σ X))) s :=
      isAlgebraic_insert_of_isAlgebraic_insert (isAlgebraic_of_mem_N₂ hd hs₁) hE
    have hm : MemClosure W (adjoin k (insert s₁ X)) σ := by
      rcases hTA hp k F Ω V W hW hk hV m x σ s₁ s (memClosure_of_isInClosure hW hV hcl hσN)
          (memClosure_of_isInClosure hW hV hcl hs₁) with h | h
      · exact h
      · exact absurd (memClosure_of_memClosure_insert h le_rfl (memClosure_of_isAlgebraic' hs1))
          hns
    rw [Set.insert_comm s₁ σ X] at hs1
    have hsm : MemClosure W (adjoin k (insert s₁ X)) s :=
      memClosure_of_memClosure_insert hm le_rfl (memClosure_of_isAlgebraic' hs1)
    refine ⟨hm, (hcommon hm).1, (hcommon hm).2, Or.inr ⟨hE, fun a => ?_⟩⟩
    refine memClosure_of_memClosure_adjoin (T := insert s (insert σ X)) (fun c hc => ?_)
      (memClosure_of_isAlgebraic' (isAlgebraic_algebraMap hd
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
        (fun _ hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)) a))
    rcases hc with hc | hc | hc
    · rw [hc]
      exact hsm
    · rw [hc]
      exact hm
    · exact memClosure_of_mem (subset_adjoin k _ (Set.mem_insert_of_mem _ hc))

omit [IsAlgClosed k] [CharP k p] in
/-- **Theorem 9.81.6, part 1** (Volume 9 of the handbook). If `λ₁ < ∞`, `dist(s₁, K₀) < ∞` and `F ⊄ cl(s₁)`, then `s₁` satisfies (FD). Let `t ∈ {ι t₁, ι t₂}` be transcendental over `B₁`. If `t` is dense over `B₁`, then `t ∈ cl(s₁)`, and Lemma 9.81.2, part 3(d), gives `F ⊆ cl(s₁)`. -/
theorem hasFiniteDistances_of_not_isInClosure (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁)
    {s₁ : Ω} (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hncl : ¬ IsInClosure k F W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) :
    HasFiniteDistances k V W x t₁ t₂ s₁ := by
  have key : ∀ a : F, Transcendental (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x))))
      (algebraMap F Ω a) →
      HasFiniteDistance W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) (algebraMap F Ω a) :=
    fun a ha => by
      by_contra h
      exact hncl ((memClosure_iff_isInClosure hW hk hV hd hs₁ htr
        (algebraMap_mem_henselization' a) ha).1 (memClosure_of_not_hasFiniteDistance h))
  exact ⟨hlam, hfd, key t₁, key t₂⟩

/-- **Theorem 9.81.6, part 5** (Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀` with `dist(s₁, K₀) < ∞`, let `s₁` satisfy (i), and let `F ⊆ cl(s₁)`, as in case (b) of Theorem 9.81.5. Then each element of `N₂` is dense over `B₁`, and (C) holds at `s₁`. So (FD) fails. An element of `N₂` algebraic over `B₁` lies in `N'` (Corollary 9.59.5, part 3). An element of `N₂` transcendental over `B₁` lies in `cl(s₁)`, so it is dense over `B₁` by Lemma 9.81.2, part 3(c). -/
theorem isCompleteOverFirstLevelIn_of_isInClosure (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁))
    (hcl : IsInClosure k F W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) :
    (∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        ¬ HasFiniteDistance W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) z) ∧
      T4ClosureForm.IsCompleteOverFirstLevelIn k V W x s₁ := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hAM := (isAlgMaximal_firstLevel_iff hD hC hp hW hk hV hd hs₁ htr hfd).1 hi
  have hFL : firstLevel k W (algebraMap F Ω ∘ x) s₁ ≤
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
    henselization_le (adjoin_insert_le_henselization hs₁)
  have hK : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤ firstLevel k W (algebraMap F Ω ∘ x) s₁ :=
    (adjoin_le_adjoin_insert s₁ _).trans (T5SettingS.le_henselization W _)
  have hI := isImmediateOver_of_le_of_le (isImmediateOver_N₂ hW hV hd) hK
  have hnd : ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      ¬ HasFiniteDistance W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) z := by
    intro z hz
    by_cases hza : IsAlgebraic (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) z
    · have hzN := hAM.mem_of_isImmediateOver hFL hI hz
        (isAlgebraic_mono (T5SettingS.le_henselization W _) hza)
      rintro ⟨y, hy, hle⟩
      obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ hzN hy
      exact not_le.2 hlt (hle c hc)
    · exact fun hf => not_memClosure_of_isAlgMaximal hW hV hd hs₁ hAM hz hza hf
        (memClosure_of_isInClosure hW hV hcl hz)
  refine ⟨hnd, hd.1, isImmediateOver_of_le (isImmediateOver_N₂ hW hV hd)
    (adjoin_insert_le_henselization hs₁), fun a y hy => ?_, fun y hy => ?_⟩
  · exact T1CompleteCase.mem_limits_iff.1 (T5ExchangeOfLevels.not_hasFiniteDistance_iff.1
      (hnd _ (algebraMap_mem_henselization' a))) (W.valuation y) ((Valuation.ne_zero_iff _).2 hy)
  · obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ hs₁ hy
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc
    exact ⟨a, hlt⟩

end Dichotomy

/-! ### Theorem 9.81.7 -/

section SettingNB

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Theorem 9.81.7, the step from (b)** (Volume 9 of the handbook). In Setting NB, let `s₁ ∈ N₂` be transcendental over `K₀` and satisfy (i). Then `s₁` lies in case (a) of Theorem 9.81.5: `s₁` is algebraic over `E`, `F ⊄ cl(s₁)` and `dist(s₁, K₀) < ∞`. Case (b) gives (C) at `s₁` (Theorem 9.81.6, part 5), and (C) fails. -/
theorem isAlgebraic_of_isSepAlgMaximal (hTA : TwoAgainstOne.{u} p) (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hNB : IsSettingNB k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) s₁ ∧
      ¬ IsInClosure k F W (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) ∧
      HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ := by
  obtain ⟨hd, hnC, hcl, hns⟩ := hNB
  have hlam := hasFiniteDistance_one_of_not_isComplete hW hV hd hnC
  obtain ⟨-, -, hfd, h⟩ := dichotomy hTA hp hW hk hV hd hlam hcl hns hs₁ htr
  rcases h with h | h
  · exact ⟨h.1, h.2, hfd⟩
  · exact absurd ⟨s₁, (isCompleteOverFirstLevelIn_of_isInClosure hD hC hp hW hk hV hd hs₁ htr hfd
      hi h.2).2⟩ hnC

/-- **Theorem 9.81.7, (b) gives (c)** (Volume 9 of the handbook). In Setting NB, let `s₁ ∈ N₂` be transcendental over `K₀` and satisfy (i). Then `A(E) = E_{s₁}`, and `A(E)` is algebraically maximal. The fields `E` and `B₁` are algebraic over each other, `N' = E_{s₁}` is algebraically maximal (Corollary 9.59.5, part 2), and `N₂` is immediate over `N'`. -/
theorem isAMAt_of_isSepAlgMaximal (hTA : TwoAgainstOne.{u} p) (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hNB : IsSettingNB k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁)
    (hi : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    IsAMAt k W x t₁ s₁ := by
  obtain ⟨hE, -, hfd⟩ := isAlgebraic_of_isSepAlgMaximal hTA hD hC hp hW hk hV hNB hs₁ htr hi
  have hd := hNB.1
  have hAM := (isAlgMaximal_firstLevel_iff hD hC hp hW hk hV hd hs₁ htr hfd).1 hi
  have hFL : firstLevel k W (algebraMap F Ω ∘ x) s₁ ≤
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
    henselization_le (adjoin_insert_le_henselization hs₁)
  have hK : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤ firstLevel k W (algebraMap F Ω ∘ x) s₁ :=
    (adjoin_le_adjoin_insert s₁ _).trans (T5SettingS.le_henselization W _)
  have hI := isImmediateOver_of_le_of_le (isImmediateOver_N₂ hW hV hd) hK
  have hσ1 : IsAlgebraic (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x))))
      (algebraMap F Ω t₁) := isAlgebraic_insert_of_isAlgebraic_insert hE htr
  refine ⟨fun z => ⟨fun hz => ⟨hFL hz, ?_⟩, fun ⟨hz, hzE⟩ => ?_⟩, hAM⟩
  · refine T5ExchangeFailure.isAlgebraic_of_forall (fun y hy => ?_)
      (T5ExchangeBase.isAlgebraic_of_mem_henselization W hz)
    rcases hy with hy | hy
    · rw [hy]
      exact hE
    · exact T5ExchangeFailure.isAlgebraic_of_mem (Set.mem_insert_of_mem _ hy)
  · refine hAM.mem_of_isImmediateOver hFL hI hz (isAlgebraic_mono (T5SettingS.le_henselization W _)
      (T5ExchangeFailure.isAlgebraic_of_forall (fun y hy => ?_) hzE))
    rcases hy with hy | hy
    · rw [hy]
      exact hσ1
    · exact T5ExchangeFailure.isAlgebraic_of_mem (Set.mem_insert_of_mem _ hy)

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- Under (AM_E) at `s₁`, the element `ι t₁` lies in `N' = E_{s₁}`. -/
theorem mem_firstLevel_of_isAMAt {s₁ : Ω} (hA : IsAMAt k W x t₁ s₁) :
    algebraMap F Ω t₁ ∈ firstLevel k W (algebraMap F Ω ∘ x) s₁ :=
  (hA.1 _).2 ⟨algebraMap_mem_henselization' t₁,
    T5ExchangeFailure.isAlgebraic_of_mem (Set.mem_insert _ _)⟩

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- **Theorem 9.81.7, part 1** (Volume 9 of the handbook). Under (AM_E) at `s₁ ∈ N₂`, `N₂ = h(k(X, s₁, ι t₂))`, so (ii) holds with `s = ι t₂`. The element `ι t₁` lies in `A(E) = N'`. -/
theorem isHenselizationIn_of_isAMAt (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hA : IsAMAt k W x t₁ s₁) :
    IsHenselizationIn W.valuation
      (adjoin k (insert (algebraMap F Ω t₂) (insert s₁ (Set.range (algebraMap F Ω ∘ x)))))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) := by
  have hmono : firstLevel k W (algebraMap F Ω ∘ x) s₁ ≤ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω t₂) (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) :=
    henselization_mono (adjoin_le_adjoin_insert _ _)
  refine isHenselizationIn_of_le (isHenselizationIn_henselization W.valuation _)
    (adjoin_pair_le hs₁ (algebraMap_mem_henselization' t₂))
    (T5FarFirstCoordinate.fieldRange_le hd (hmono (mem_firstLevel_of_isAMAt hA))
      (T5SettingS.le_henselization W _ (subset_adjoin k _ (Set.mem_insert _ _)))
      (fun i => T5SettingS.le_henselization W _ (subset_adjoin k _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))))

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- **Theorem 9.81.7, part 1, as (ii)** (Volume 9 of the handbook). -/
theorem hasSecondGenerator_of_isAMAt (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hA : IsAMAt k W x t₁ s₁) :
    HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :=
  ⟨algebraMap F Ω t₂, algebraMap_mem_henselization' t₂, isHenselizationIn_of_isAMAt hd hs₁ hA⟩

omit [IsAlgClosed k] [CharP k p] in
/-- **Theorem 9.81.7, part 5** (Volume 9 of the handbook). Under (AM_E) at `s₁ ∈ N₂`, `(s₁, ι t₂)` is a henselian good pair for `N₂`. The element `ι t₂` is not in `N' = A(E)`, since it is transcendental over `E`, and `N₂` is immediate over `N'`. So Lemma 9.59.3 gives the transcendental type of `ι t₂` over `N'`. -/
theorem isHenselianGoodPair_of_isAMAt (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hA : IsAMAt k W x t₁ s₁) : IsHenselianGoodPair k W x s₁ (algebraMap F Ω t₂) := by
  have hFL : firstLevel k W (algebraMap F Ω ∘ x) s₁ ≤
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
    henselization_le (adjoin_insert_le_henselization hs₁)
  have hK : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤ firstLevel k W (algebraMap F Ω ∘ x) s₁ :=
    (adjoin_le_adjoin_insert s₁ _).trans (T5SettingS.le_henselization W _)
  have hI := isImmediateOver_of_le_of_le (isImmediateOver_N₂ hW hV hd) hK
  have hsN : algebraMap F Ω t₂ ∉ firstLevel k W (algebraMap F Ω ∘ x) s₁ := fun h =>
    transcendental_two (Ω := Ω) hk hd ((hA.1 _).1 h).2
  exact ⟨⟨hs₁, algebraMap_mem_henselization' t₂, isHenselizationIn_of_isAMAt hd hs₁ hA⟩,
    Or.inr (hasTranscendentalApproximationType_of_isAlgMaximal hA.2 hFL hI
      (algebraMap_mem_henselization' t₂) hsN)⟩

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- **Theorem 9.81.7, part 6** (Volume 9 of the handbook). Under (AM_E) at `s₁`, `A(E) = N' ⊆ N₁(s₁)`, so FIN holds at `E`. The field `N₁(s₁)` is finite over `N₁`, since `s₁` is algebraic over `E`, and it is henselian, so it contains `h(B₁) = N'`. -/
theorem finAtE_of_isAMAt {s₁ : Ω} (hA : IsAMAt k W x t₁ s₁) : FinAtE k W x t₁ := by
  set N₁ := firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) with hN₁
  have hsE : IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x))))
      s₁ := ((hA.1 s₁).1 (T5SettingS.le_henselization W _ (subset_adjoin k _ (Set.mem_insert _ _)))).2
  have hθ : IsAlgebraic N₁ s₁ := isAlgebraic_mono (T5SettingS.le_henselization W _) hsE
  have hle : N₁ ≤ N₁ ⊔ adjoin k {s₁} := le_sup_left
  have hM : IsHenselianIn W.valuation (N₁ ⊔ adjoin k {s₁}) :=
    isHenselianIn_sup_adjoin W.valuation (isHenselizationIn_henselization W.valuation _).isHenselianIn
      hθ
  have hN₁L : N₁ ≤ firstLevel k W (algebraMap F Ω ∘ x) s₁ := by
    refine henselization_le (adjoin_le_iff.2 ?_)
    rintro y (hy | hy)
    · rw [hy]
      exact mem_firstLevel_of_isAMAt hA
    · exact T5SettingS.le_henselization W _ (subset_adjoin k _ (Set.mem_insert_of_mem _ hy))
  have hLM : firstLevel k W (algebraMap F Ω ∘ x) s₁ ≤ N₁ ⊔ adjoin k {s₁} := by
    refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _ hM
      (adjoin_le_iff.2 ?_)
    rintro y (hy | ⟨i, rfl⟩)
    · rw [hy]
      exact mem_sup_adjoin_self N₁ s₁
    · exact hle (T5SettingS.le_henselization W _
        (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  have hext : extendScalars hle = N₁⟮s₁⟯ := by
    apply restrictScalars_injective k
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup]
  have hfin : FiniteDimensional N₁ (extendScalars hle) := by
    rw [hext]
    exact adjoin.finiteDimensional hθ.isIntegral
  exact ⟨firstLevel k W (algebraMap F Ω ∘ x) s₁, hA.1, hN₁L,
    finiteDimensional_of_le hN₁L hle hLM hfin⟩

/-- **Theorem 9.81.7, the equivalence of (a) and (b)** (Volume 9 of the handbook). In Setting NB, a first coordinate `s₁ ∈ N₂` satisfies (FIRST) if and only if it satisfies (i). Condition (i) gives case (a) of Theorem 9.81.5, so `F ⊄ cl(s₁)`, and Theorem 9.81.6, part 1, gives (FD). The separability comes from Proposition 9.59.13, part 1, with `N₂ = h(k(X, s₁, ι t₂))`. -/
theorem isFirst_iff_isSepAlgMaximal (hTA : TwoAgainstOne.{u} p) (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hSep : SeparableOverFirstLevelOfGenerator.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hNB : IsSettingNB k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    IsFirst k p V W x t₁ t₂ s₁ ↔ IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) := by
  refine ⟨fun h => h.2.1, fun hi => ?_⟩
  obtain ⟨-, hncl, hfd⟩ := isAlgebraic_of_isSepAlgMaximal hTA hD hC hp hW hk hV hNB hs₁ htr hi
  have hd := hNB.1
  have hlam := hasFiniteDistance_one_of_not_isComplete hW hV hd hNB.2.1
  have hA := isAMAt_of_isSepAlgMaximal hTA hD hC hp hW hk hV hNB hs₁ htr hi
  exact ⟨hasFiniteDistances_of_not_isInClosure hW hk hV hd hlam hs₁ htr hfd hncl, hi,
    hSep hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs₁ htr hfd hi _ (algebraMap_mem_henselization' t₂)
      (isHenselizationIn_of_isAMAt hd hs₁ hA)⟩

/-- **Theorem 9.81.7, the equivalence of (b) and (c)** (Volume 9 of the handbook). In Setting NB, a first coordinate `s₁ ∈ N₂` satisfies (i) if and only if (AM_E) holds at `s₁`. -/
theorem isSepAlgMaximal_iff_isAMAt (hTA : TwoAgainstOne.{u} p) (hD : DenseImmediateRoot.{u} p)
    (hC : CompletionRootClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hNB : IsSettingNB k V W x t₁ t₂) {s₁ : Ω}
    (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) ↔ IsAMAt k W x t₁ s₁ :=
  ⟨isAMAt_of_isSepAlgMaximal hTA hD hC hp hW hk hV hNB hs₁ htr, fun h => h.2.isSepAlgMaximal⟩

/-- **Theorem 9.81.7, the last claim** (Volume 9 of the handbook). In Setting NB, some first coordinate satisfies (FIRST) if and only if (AM_E) holds at some first coordinate. -/
theorem exists_isFirst_iff_exists_isAMAt (hTA : TwoAgainstOne.{u} p)
    (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p)
    (hSep : SeparableOverFirstLevelOfGenerator.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hNB : IsSettingNB k V W x t₁ t₂) :
    (∃ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧
          IsFirst k p V W x t₁ t₂ s₁) ↔
      ∃ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ ∧ IsAMAt k W x t₁ s₁ := by
  constructor
  · rintro ⟨s₁, hs₁, htr, h⟩
    exact ⟨s₁, hs₁, htr, (isSepAlgMaximal_iff_isAMAt hTA hD hC hp hW hk hV hNB hs₁ htr).1
      ((isFirst_iff_isSepAlgMaximal hTA hD hC hSep hp hW hk hV hNB hs₁ htr).1 h)⟩
  · rintro ⟨s₁, hs₁, htr, h⟩
    exact ⟨s₁, hs₁, htr, (isFirst_iff_isSepAlgMaximal hTA hD hC hSep hp hW hk hV hNB hs₁ htr).2
      ((isSepAlgMaximal_iff_isAMAt hTA hD hC hp hW hk hV hNB hs₁ htr).2 h)⟩

end SettingNB

/-! ### Theorem 9.81.13 -/

section ExchangeFailure

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Theorem 9.81.13, part 1** (the field `F_ex` has no first coordinate with (i), Volume 9 of the handbook). Let `F` have the properties (F1) to (F4). Then no `s₁ ∈ N₂` transcendental over `K₀` satisfies (i). The field lies in Setting NB. If `s₁` satisfies (i), then `A(E) = E_{s₁}` (Theorem 9.81.7), so `A(E) ⊆ h(E(s₁))`. This contradicts (F3), the failure of FIN at `E`. -/
theorem not_isSepAlgMaximal_of_isExchangeFailureField (hTA : TwoAgainstOne.{u} p)
    (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : T5ExchangeFailure.IsExchangeFailureField k V W x t₁ t₂)
    {s₁ : Ω} (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    ¬ IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) := by
  intro hi
  have hNB := isSettingNB_of_isExchangeFailureField hE
  have hA := isAMAt_of_isSepAlgMaximal hTA hD hC hp hW hk hV hNB hs₁ htr hi
  have hF3 := hE.2.2.2.2.1
  rw [T5SettingS.baseIn_eq] at hF3
  have hsE := ((hA.1 s₁).1 (T5SettingS.le_henselization W _ (subset_adjoin k _
    (Set.mem_insert _ _)))).2
  obtain ⟨z, hzN, hzE, hzn⟩ := hF3 s₁ hs₁ hsE
  refine hzn ?_
  rw [← T5Exchange.adjoin_insert_eq_sup]
  refine henselization_mono ?_ ((hA.1 z).2 ⟨hzN, hzE⟩)
  exact adjoin_le_iff.2 fun y hy => subset_adjoin k _ (by
    rcases hy with hy | hy
    · rw [hy]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))

/-- **Theorem 9.81.13, part 2** (Volume 9 of the handbook). Let `F` have the properties (F1) to (F4). Then no `s₁ ∈ N₂` transcendental over `K₀` satisfies (FIRST). -/
theorem not_isFirst_of_isExchangeFailureField (hTA : TwoAgainstOne.{u} p)
    (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : T5ExchangeFailure.IsExchangeFailureField k V W x t₁ t₂)
    {s₁ : Ω} (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    ¬ IsFirst k p V W x t₁ t₂ s₁ := fun h =>
  not_isSepAlgMaximal_of_isExchangeFailureField hTA hD hC hp hW hk hV hE hs₁ htr h.2.1

/-- **Theorem 9.81.13, part 3** (Volume 9 of the handbook). Let `F` have the properties (F1) to (F4). Then no `s₁ ∈ N₂` transcendental over `K₀` satisfies (i) and (ii), so G-TERM' fails. -/
theorem not_isSepAlgMaximal_and_hasSecondGenerator (hTA : TwoAgainstOne.{u} p)
    (hD : DenseImmediateRoot.{u} p) (hC : CompletionRootClosed.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : T5ExchangeFailure.IsExchangeFailureField k V W x t₁ t₂)
    {s₁ : Ω} (hs₁ : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (htr : Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁) :
    ¬ (IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) ∧
      HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁
        (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)) := fun h =>
  not_isSepAlgMaximal_of_isExchangeFailureField hTA hD hC hp hW hk hV hE hs₁ htr h.1

end ExchangeFailure

end T5FirstCoordinate

end Singularity
