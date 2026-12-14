/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeTauOne
import Singularity.Valuation.T5FirstLevel
import Singularity.Valuation.T5SwapLemma
import Singularity.Valuation.T5Isoclinic

/-!
# The far first coordinate and the center chain, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes Part B of Section 9.63 of the handbook (Volume 9), "The far first coordinate and the p.i.-maximal level".

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `ι : F → Ω` be the embedding, `K₀ = k(ι x)`, `E = K₀(ι t₁)`, `N₁ = h(E)` and `N₂ = h(ι F)`. The first level of `s` is `h(k(ι x, s))` (`Singularity.T5FirstLevel.firstLevel`).

## The words

* **A center** (`IsCenter`). An element `β ∈ N₂`, algebraic over `L`, with `v(w - β) ≤ v(w - c)` for each `c ∈ L` (Definition 9.63.5, part 1).
* **A center chain** (`IsCenterChain`). The relation "`(L, w)` is the term of index `j` of a center chain that starts at `(L₀, w₀)`" (Definition 9.63.5, part 3).
* **FIN at `E`** (`FinAtE`). The field `A(E) = E^ac ∩ N₂` is finite over `N₁`.
* **(CN_E)** (`CenterConditionE`). Definition 9.63.5, part 2.

## Main results

* `not_hasSecondGenerator_of_isAlgMaximal`, `not_hasSecondGenerator_of_isSepAlgMaximal` and `not_isHenselianPresentation_of_isAlgMaximal`: Corollary 9.63.10, part 1. On (O2), if `h(k(x, s₁))` is algebraically maximal, then `s₁` is a coordinate of no pair of generators of `N₂`. The transcendence of `s₁` over `K₀` follows from the presentation (Lemma 9.6.5, `transcendental_of_isHenselizationIn`).
* `transcendental_firstLevel_or` and `exists_transcendental_lt_isImmediateOver_of_isAlgMaximal`: Corollary 9.63.10, part 2, without the finiteness and the degree `p ^ d`. Some `t ∈ {t₁, t₂}` is transcendental over `N'`, and `N₂` is a proper immediate extension of `N'' = h(k(x, s₁, t))`.
* `not_isAlgMaximal_of_isHenselianPresentation` and `not_isSepAlgMaximal_of_isHenselianPresentation`: Corollary 9.63.10, part 3.
* `isHenselianGoodPair_of_mem_firstLevel`: Proposition 9.63.9. Henselian good pairs are closed upward along first levels.
* `isCenterChain_props`, `index_le_finrank_of_isCenterChain` and `exists_isCenterChain_end`: Proposition 9.63.6, part 1, on side `E`.
* `exists_isHenselianGoodPair_of_isCenterChain` and `exists_isHenselianGoodPair_of_finAtE`: Proposition 9.63.6, part 2, on side `E`.
* `not_finAtE_and_centerConditionE`: Corollary 9.63.7, part 1, on side `E`.
* `end_of_isCenterChain_of_finAtE`: Corollary 9.63.7, part 2, on side `E`. The last term `w_J` is not good over `L_J`, has no center over `L_J`, has a finite distance from `L_J`, has no transcendental type over `L_J`, and `ν(w_J - L_J)` has no largest element.

## What is not proved

* Proposition 9.48.8, part (b), for a separable-algebraically maximal first level (`GoodPairOfSecondGeneratorSep`) is a hypothesis. It is relative to Lemma 2.6.11 ([ER2, Lemma 4.6]). Part (a) is `Singularity.T5FirstLevel.GoodPairOfSecondGenerator`.
* Proposition 9.24.26, part 2, at the base `N₁` (`FirstLevelOfFiniteExtension`) is a hypothesis. It is relative to Theorem 4.1.2.
* Theorem 9.8.4 (`Singularity.T5HenselDescent.TwoAgainstOne`) is a hypothesis, through Corollary 9.60.7. It is proved in `Singularity.T5TwoAgainstOne` (`twoAgainstOne_holds`), and `Singularity.T5Unconditional` states the results of this file with no such hypothesis.
* In Corollary 9.63.10, part 2, the finiteness of `N₂/N''` and its degree `p ^ d` are not proved. They use Proposition 3.4.14 and Theorem 3.1.4.
* In Corollary 9.63.7, part 2, the claim that the type of `w_J` over `L_J` is algebraic is stated as "not dense and not of transcendental type".
* Side `U` of Proposition 9.63.6 and Corollary 9.63.7, and Proposition 9.63.6, part 3, are not in this file.
* Part A of Section 9.63 (Lemma 9.63.1, Theorem 9.63.2, Remark 9.63.3, Example 9.63.4) is not in this file. It needs the series of Section 9.33 in the field of Hahn series.

## References

* The handbook, Volume 9, Section 9.63 (Definition 9.63.5, Propositions 9.63.6 and 9.63.9, Corollaries 9.63.7 and 9.63.10), Section 9.24 (Proposition 9.24.26), Section 9.48 (Proposition 9.48.8), Section 9.60 (Corollary 9.60.7) and Section 9.6 (Lemmas 9.6.1 and 9.6.5).
* [ER2] F.-V. Kuhlmann, Elimination of ramification II: henselian rationality, Lemma 4.6.
* [Kap42] I. Kaplansky, Maximal fields with valuations.
-/

universe u

open IntermediateField Polynomial Module

namespace Singularity

namespace T5FarFirstCoordinate

open T5Bridge T5Assembly T5CellThree T5ClassO T5HenselDescent T5FirstLevel T5ExchangeTauOne

/-! ### Algebraic dependence -/

section Algebraic

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- An element is algebraic over a field `C` if and only if it lies in the closure of `C` for the algebraic matroid. -/
theorem isAlgebraic_iff_mem_closure (C : IntermediateField k Ω) (z : Ω) :
    IsAlgebraic C z ↔ z ∈ (AlgebraicIndependent.matroid k Ω).closure (C : Set Ω) := by
  have h := isAlgebraic_adjoin_iff_mem_closure (k := k) (C : Set Ω) z
  rwa [adjoin_self] at h

/-- An element of `S` lies in the closure of `S`. -/
theorem mem_closure_of_mem {S : Set Ω} {c : Ω} (hc : c ∈ S) :
    c ∈ (AlgebraicIndependent.matroid k Ω).closure S :=
  (isAlgebraic_adjoin_iff_mem_closure (k := k) S c).1
    (isAlgebraic_algebraMap (⟨c, subset_adjoin k S hc⟩ : adjoin k S))

/-- If each element of `S` is algebraic over `C`, then each element algebraic over `k(S)` is algebraic over `C`. -/
theorem isAlgebraic_of_isAlgebraic_adjoin {S : Set Ω} {C : IntermediateField k Ω}
    (hS : ∀ z ∈ S, IsAlgebraic C z) {a : Ω} (ha : IsAlgebraic (adjoin k S) a) :
    IsAlgebraic C a := by
  rw [isAlgebraic_adjoin_iff_mem_closure] at ha
  rw [isAlgebraic_iff_mem_closure]
  exact Matroid.closure_subset_closure_of_subset_closure
    (fun z hz => (isAlgebraic_iff_mem_closure C z).1 (hS z hz)) ha

/-- **Transitivity of algebraic dependence.** If `B` is algebraic over `A` and `a` is algebraic over `B`, then `a` is algebraic over `A`. -/
theorem isAlgebraic_trans {A B : IntermediateField k Ω} (hB : ∀ z ∈ B, IsAlgebraic A z) {a : Ω}
    (ha : IsAlgebraic B a) : IsAlgebraic A a := by
  rw [isAlgebraic_iff_mem_closure] at ha ⊢
  exact Matroid.closure_subset_closure_of_subset_closure
    (fun z hz => (isAlgebraic_iff_mem_closure A z).1 (hB z hz)) ha

/-- An element algebraic over `A` is algebraic over each larger field. -/
theorem isAlgebraic_mono {A B : IntermediateField k Ω} (hAB : A ≤ B) {a : Ω}
    (ha : IsAlgebraic A a) : IsAlgebraic B a := by
  rw [isAlgebraic_iff_mem_closure] at ha ⊢
  exact (AlgebraicIndependent.matroid k Ω).closure_subset_closure (fun z hz => hAB hz) ha

/-- The field `L(β)` is `k(L, β)`. -/
theorem sup_adjoin_eq (L : IntermediateField k Ω) (β : Ω) :
    L ⊔ adjoin k {β} = adjoin k (insert β (L : Set Ω)) := by
  rw [T5Exchange.adjoin_insert_eq_sup, adjoin_self]

/-- If `β` is algebraic over `L`, then each element of `L(β)` is algebraic over `L`. -/
theorem isAlgebraic_of_mem_sup {L : IntermediateField k Ω} {β z : Ω} (hβ : IsAlgebraic L β)
    (hz : z ∈ L ⊔ adjoin k {β}) : IsAlgebraic L z := by
  rw [sup_adjoin_eq] at hz
  refine isAlgebraic_of_isAlgebraic_adjoin ?_
    (isAlgebraic_algebraMap (⟨z, hz⟩ : adjoin k (insert β (L : Set Ω))))
  rintro y (rfl | hy)
  · exact hβ
  · exact T5SwapLemma.isAlgebraic_of_mem hy

/-- If `β` is algebraic over `L` and `w` is transcendental over `L`, then `w - β` is transcendental over `L(β)`. -/
theorem transcendental_sub {L : IntermediateField k Ω} {β w : Ω} (hβ : IsAlgebraic L β)
    (hw : Transcendental L w) : Transcendental (↥(L ⊔ adjoin k {β} : IntermediateField k Ω)) (w - β) := by
  intro h
  have hβ' : IsAlgebraic (↥(L ⊔ adjoin k {β} : IntermediateField k Ω)) β :=
    T5SwapLemma.isAlgebraic_of_mem (mem_sup_adjoin_self L β)
  have hw' : IsAlgebraic (↥(L ⊔ adjoin k {β} : IntermediateField k Ω)) w := by
    have h' := (h.isIntegral.add hβ'.isIntegral).isAlgebraic
    rwa [sub_add_cancel] at h'
  exact hw (isAlgebraic_trans (fun z hz => isAlgebraic_of_mem_sup hβ hz) hw')

/-- **The exchange of a pair.** Let `a₁` be transcendental over `k(T)` and `a₂` transcendental over `k(T, a₁)`. Then for each `u`, the elements `a₁` and `a₂` are not both algebraic over `k(T, u)`. -/
theorem not_isAlgebraic_and_isAlgebraic {T : Set Ω} {a₁ a₂ : Ω}
    (h₁ : Transcendental (adjoin k T) a₁) (h₂ : Transcendental (adjoin k (insert a₁ T)) a₂)
    (u : Ω) :
    ¬ (IsAlgebraic (adjoin k (insert u T)) a₁ ∧ IsAlgebraic (adjoin k (insert u T)) a₂) := by
  rintro ⟨ha₁, ha₂⟩
  have hu := isAlgebraic_insert_of_isAlgebraic_insert ha₁ h₁
  have h : IsAlgebraic (adjoin k (insert a₁ T)) a₂ := by
    rw [isAlgebraic_adjoin_iff_mem_closure] at hu ha₂ ⊢
    refine Matroid.closure_subset_closure_of_subset_closure ?_ ha₂
    rintro z (rfl | hz)
    · exact hu
    · exact mem_closure_of_mem (Set.mem_insert_of_mem _ hz)
  exact h₂ h

variable {W : ValuationSubring Ω}

/-- **The squeeze.** If `N` is immediate over `K` and `K ≤ L`, then `N` is immediate over `L`. -/
theorem isImmediateOver_of_le_of_le {K L N : IntermediateField k Ω} (h : IsImmediateOver W K N)
    (hKL : K ≤ L) : IsImmediateOver W L N :=
  ⟨fun z hz => let ⟨c, hc, hzc⟩ := h.1 z hz; ⟨c, hKL hc, hzc⟩,
    fun z hz hz1 => let ⟨c, hc, hzc⟩ := h.2 z hz hz1; ⟨c, hKL hc, hzc⟩⟩

/-- If `A ≤ h(B)`, then `h(A) ≤ h(B)`. -/
theorem henselization_le [IsAlgClosed Ω] {A B : IntermediateField k Ω} (hA : A ≤ henselization W.valuation B) :
    henselization W.valuation A ≤ henselization W.valuation B :=
  (isHenselizationIn_henselization W.valuation A).le_of_isHenselianIn _
    (isHenselizationIn_henselization W.valuation B).isHenselianIn hA

/-- If `N` is a henselization of `A`, then each element of `N` is algebraic over `A`. -/
theorem isAlgebraic_of_isHenselizationIn [IsAlgClosed Ω] {A N : IntermediateField k Ω}
    (hH : IsHenselizationIn W.valuation A N) {z : Ω} (hz : z ∈ N) : IsAlgebraic A z := by
  rw [← (henselization_eq_iff W.valuation A N).2 hH] at hz
  exact T5ExchangeBase.isAlgebraic_of_mem_henselization W hz

/-- **The algebraic point condition goes up an algebraic extension.** -/
theorem apc_of_le {A B : IntermediateField k Ω} {t : Ω} (hAB : A ≤ B)
    (hB : ∀ z ∈ B, IsAlgebraic A z) (h : T5SwapLemma.AlgebraicPointCondition W A t) :
    T5SwapLemma.AlgebraicPointCondition W B t := fun a ha =>
  let ⟨c, hc, hlt⟩ := h a (isAlgebraic_trans hB ha)
  ⟨c, hAB hc, hlt⟩

/-- **Goodness goes up an algebraic extension** (Volume 9, Lemma 9.6.1, part 3, of the handbook). Let `Ω` be algebraically closed and let the value group be archimedean. If `A ≤ B`, `B` is algebraic over `A` and `t` is good over `A`, then `t` is good over `B`. -/
theorem isGoodOver_of_le [IsAlgClosed Ω] [MulArchimedean W.ValueGroup] {A B : IntermediateField k Ω}
    {t : Ω} (hAB : A ≤ B) (hB : ∀ z ∈ B, IsAlgebraic A z) (h : IsGoodOver W A t) :
    IsGoodOver W B t :=
  h.imp (T5Termination.not_hasFiniteDistance_of_le hAB) fun hT =>
    T5SwapLemma.hasTranscendentalApproximationType_of_apc
      (apc_of_le hAB hB (T5SwapLemma.apc_of_hasTranscendentalApproximationType hT))

/-- **A center** (Volume 9, Definition 9.63.5, part 1, of the handbook). The element `β` lies in `N`, it is algebraic over `L`, and `v(w - β) ≤ v(w - c)` for each `c ∈ L`: in additive notation, `ν(w - β) ≥ dist(w, L)`. -/
def IsCenter (W : ValuationSubring Ω) (N L : IntermediateField k Ω) (w β : Ω) : Prop :=
  β ∈ N ∧ IsAlgebraic L β ∧ ∀ c ∈ L, W.valuation (w - β) ≤ W.valuation (w - c)

/-- **A center chain** (Volume 9, Definition 9.63.5, part 3, of the handbook). `IsCenterChain W N L₀ w₀ j L w` says that `(L, w)` is the term of index `j` of a center chain that starts at `(L₀, w₀)`. A step goes from `(L, w)`, with `w` not good over `L`, to `(L(β), w - β)` for a center `β` of `w` over `L`. -/
inductive IsCenterChain (W : ValuationSubring Ω) (N L₀ : IntermediateField k Ω) (w₀ : Ω) :
    ℕ → IntermediateField k Ω → Ω → Prop
  | zero : IsCenterChain W N L₀ w₀ 0 L₀ w₀
  | succ {j : ℕ} {L : IntermediateField k Ω} {w β : Ω} :
      IsCenterChain W N L₀ w₀ j L w → ¬ IsGoodOver W L w → IsCenter W N L w β →
        IsCenterChain W N L₀ w₀ (j + 1) (L ⊔ adjoin k {β}) (w - β)

/-- **A center is new** (Volume 9, the proof of Proposition 9.63.6, part 1, of the handbook). Let `L ≤ N`, let `N` be immediate over `L`, and let `w ∈ N` with `w ∉ L`. Then a center of `w` over `L` is not in `L`. The set `ν(w - L)` has no largest element (Lemma 9.2.2, part 1). -/
theorem not_mem_of_isCenter {N L : IntermediateField k Ω} {w β : Ω} (hLN : L ≤ N)
    (hI : IsImmediateOver W L N) (hw : w ∈ N) (hwL : w ∉ L) (hβ : IsCenter W N L w β) :
    β ∉ L := by
  intro hβL
  obtain ⟨y, hy, hlt⟩ := T5Isoclinic.hasNoBestApprox_of_isImmediateOver W hLN hI hw hwL β hβL
  exact not_lt_of_ge (hβ.2.2 y hy) hlt

/-! ### Degrees -/

variable {K : IntermediateField k Ω}

/-- A field between `K` and a finite extension `A` of `K` is finite over `K`. -/
theorem finiteDimensional_of_le {L A : IntermediateField k Ω} (hL : K ≤ L) (hA : K ≤ A)
    (hLA : L ≤ A) (hfin : FiniteDimensional K (extendScalars hA)) :
    FiniteDimensional K (extendScalars hL) :=
  have hle : extendScalars hL ≤ extendScalars hA := fun _ hz => hLA hz
  FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

/-- The degree over `K` is monotone below a finite extension `A` of `K`. -/
theorem finrank_le_of_le {L₁ L₂ A : IntermediateField k Ω} (h₁ : K ≤ L₁) (h₂ : K ≤ L₂)
    (hA : K ≤ A) (h₂A : L₂ ≤ A) (hfin : FiniteDimensional K (extendScalars hA)) (hle : L₁ ≤ L₂) :
    finrank K (extendScalars h₁) ≤ finrank K (extendScalars h₂) := by
  have := finiteDimensional_of_le h₂ hA h₂A hfin
  exact IntermediateField.finrank_le_of_le_right (fun _ hz => hle hz)

/-- The degree over `K` is strictly monotone below a finite extension `A` of `K`. -/
theorem finrank_lt_of_lt {L₁ L₂ A : IntermediateField k Ω} (h₁ : K ≤ L₁) (h₂ : K ≤ L₂)
    (hA : K ≤ A) (h₂A : L₂ ≤ A) (hfin : FiniteDimensional K (extendScalars hA)) (hlt : L₁ < L₂) :
    finrank K (extendScalars h₁) < finrank K (extendScalars h₂) := by
  have := finiteDimensional_of_le h₂ hA h₂A hfin
  have hle : extendScalars h₁ ≤ extendScalars h₂ := fun _ hz => hlt.le hz
  refine lt_of_le_of_ne (IntermediateField.finrank_le_of_le_right hle) fun heq => hlt.ne ?_
  have h := IntermediateField.eq_of_le_of_finrank_le hle heq.ge
  exact le_antisymm hlt.le fun z hz => (SetLike.ext_iff.1 h z).2 hz

end Algebraic

/-! ### Named inputs -/

section Statements

/-- **Proposition 9.48.8, part (b)** (Volume 9 of the handbook). Let `s₁ ∈ N₂` be transcendental over `K₀`, and let `E_{s₁} = h(k(X, s₁))` be separable-algebraically maximal. If `N₂ = h(k(X, s₁, s))` with `s ∈ N₂`, then `s` is good over `E_{s₁}`. This is `Singularity.T5FirstLevel.GoodPairOfSecondGenerator` with separable-algebraic maximality in place of algebraic maximality. It is relative to Lemma 2.6.11 ([ER2, Lemma 4.6]). This is a definition of a proposition, not an axiom. It is not proved in Lean. -/
def GoodPairOfSecondGeneratorSep (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) s₁ →
          IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) →
          ∀ s ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
            IsHenselizationIn W.valuation
              (adjoin k (insert s (insert s₁ (Set.range (algebraMap F Ω ∘ x)))))
              (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) →
            IsGoodOver W (firstLevel k W (algebraMap F Ω ∘ x) s₁) s

/-- **Proposition 9.24.26, part 2, at the base `N₁`** (Volume 9 of the handbook). Let the data be data of T5-R with `λ₁ < ∞`, and let `L ⊇ N₁` be a finite immediate extension of `N₁`. Then there is `V ∈ L`, transcendental over `K₀`, with `L = h(k(x, V))`. It is relative to Theorem 4.1.2. This is a definition of a proposition, not an axiom. `Singularity.T5FirstLevelExtension.firstLevelOfFiniteExtension_holds` proves it. -/
def FirstLevelOfFiniteExtension (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        ∀ (L : IntermediateField k Ω)
          (hL : firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) ≤ L),
          FiniteDimensional (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁))
            (extendScalars hL) →
          IsImmediateOver W (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) L →
          ∃ y ∈ L, Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) y ∧
            IsHenselizationIn W.valuation (adjoin k (insert y (Set.range (algebraMap F Ω ∘ x)))) L

/-- The separable form of Proposition 9.48.8 gives the form of part (a). -/
theorem goodPairOfSecondGenerator_of_sep {p : ℕ} (h : GoodPairOfSecondGeneratorSep.{u} p) :
    GoodPairOfSecondGenerator.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd s₁ hs htr hE s hsN hH
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hd s₁ hs htr hE.isSepAlgMaximal s hsN hH

end Statements

/-! ### The data -/

section Data

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- The element `ι t₁` is transcendental over `K₀`. -/
theorem transcendental_one (hd : IsRationalSecondLevel k V x t₁ t₂) :
    Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) (algebraMap F Ω t₁) := by
  have h := transcendental_map (Ω := Ω) hd.2.2.1
  rwa [T5Exchange.map_adjoin_range] at h

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- The element `ι t₂` is transcendental over `E = K₀(ι t₁)`. -/
theorem transcendental_two (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) :
    Transcendental (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x))))
      (algebraMap F Ω t₂) := by
  have h := T5Termination.transcendental_baseIn (Ω := Ω) hk hd
  rwa [T5SettingS.baseIn_eq] at h

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- **Lemma 9.6.5, part 1** (Volume 9 of the handbook). If `N₂ = h(k(X, u, v))`, then `u` is transcendental over `K₀` and `v` is transcendental over `K₀(u)`. -/
theorem transcendental_of_isHenselizationIn (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {u v : Ω}
    (hH : IsHenselizationIn W.valuation
      (adjoin k (insert v (insert u (Set.range (algebraMap F Ω ∘ x)))))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)) :
    Transcendental (adjoin k (Set.range (algebraMap F Ω ∘ x))) u ∧
      Transcendental (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) v := by
  have h₁ := transcendental_one (Ω := Ω) hd
  have h₂ := transcendental_two (Ω := Ω) hk hd
  have hA : ∀ t : F, IsAlgebraic
      (adjoin k (insert v (insert u (Set.range (algebraMap F Ω ∘ x))))) (algebraMap F Ω t) :=
    fun t => isAlgebraic_of_isHenselizationIn hH
      (T5Termination.algebraMap_mem_henselization (k := k) t)
  constructor
  · intro hu
    have hC : ∀ z ∈ insert v (insert u (Set.range (algebraMap F Ω ∘ x))),
        IsAlgebraic (adjoin k (insert v (Set.range (algebraMap F Ω ∘ x)))) z := by
      intro z hz
      rcases hz with hz | hz | hz
      · rw [hz]
        exact T5SwapLemma.isAlgebraic_of_mem (subset_adjoin k _ (Set.mem_insert _ _))
      · rw [hz]
        exact isAlgebraic_mono (T5ExchangeTauOne.adjoin_le_adjoin_insert _ _) hu
      · exact T5SwapLemma.isAlgebraic_of_mem (subset_adjoin k _ (Set.mem_insert_of_mem _ hz))
    exact not_isAlgebraic_and_isAlgebraic h₁ h₂ v
      ⟨isAlgebraic_of_isAlgebraic_adjoin hC (hA t₁), isAlgebraic_of_isAlgebraic_adjoin hC (hA t₂)⟩
  · intro hv
    have hC : ∀ z ∈ insert v (insert u (Set.range (algebraMap F Ω ∘ x))),
        IsAlgebraic (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) z := by
      intro z hz
      rcases hz with hz | hz
      · rw [hz]
        exact hv
      · exact T5SwapLemma.isAlgebraic_of_mem (subset_adjoin k _ hz)
    exact not_isAlgebraic_and_isAlgebraic h₁ h₂ u
      ⟨isAlgebraic_of_isAlgebraic_adjoin hC (hA t₁), isAlgebraic_of_isAlgebraic_adjoin hC (hA t₂)⟩

omit [IsAlgClosed k] [CharP k p] in
/-- The field `N₂` is immediate over `K₀`. -/
theorem isImmediateOver_N₂ (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) :
    IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x)))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :=
  T5Exchange.isImmediateOver_henselization hW hV
    (T5ExchangeBase.isImmediateOver_trans hd.2.1 hd.2.2.2.1)

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- A field that contains `ι t₁`, `ι t₂` and `ι x` contains `ι F`. -/
theorem fieldRange_le (hd : IsRationalSecondLevel k V x t₁ t₂) {H : IntermediateField k Ω}
    (h₁ : algebraMap F Ω t₁ ∈ H) (h₂ : algebraMap F Ω t₂ ∈ H)
    (hR : ∀ i, algebraMap F Ω (x i) ∈ H) : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ H := by
  rw [AlgHom.fieldRange_eq_map, ← hd.2.2.2.2.2.2, adjoin_map, adjoin_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with hz | hz | ⟨i, rfl⟩
  · rw [hz]
    exact h₂
  · rw [hz]
    exact h₁
  · exact hR i

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- If `u, v ∈ N₂`, then `k(X, u, v) ≤ N₂`. -/
theorem adjoin_pair_le {u v : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hv : v ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    adjoin k (insert v (insert u (Set.range (algebraMap F Ω ∘ x)))) ≤
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := by
  rw [adjoin_le_iff, Set.insert_subset_iff]
  exact ⟨hv, adjoin_le_iff.1 (T5Exchange.adjoin_insert_le_henselization (x := x) hu)⟩

end Data

/-! ### Corollary 9.63.10 -/

section MaximalFirstLevel

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Corollary 9.63.10, part 1** (Volume 9 of the handbook). Let `F` lie in (O2), let `s₁ ∈ N₂`, and let `N' = h(k(x, s₁))` be algebraically maximal. Then no `s ∈ N₂` has `N₂ = h(k(x, s₁, s))`. Such an `s` would make `s₁` transcendental over `K₀` (Lemma 9.6.5), Proposition 9.48.8, part (a), would make `(s₁, s)` a henselian good pair, and Corollary 9.60.7 excludes this. -/
theorem not_hasSecondGenerator_of_isAlgMaximal (hTA : TwoAgainstOne.{u} p)
    (hG : GoodPairOfSecondGenerator.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hE : IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    ¬ HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) := by
  rintro ⟨s, hsN, hH⟩
  have htr := (transcendental_of_isHenselizationIn hk hO.1.1 hH).1
  exact not_exists_termination_of_isClassOTwo hTA hp hW hk hV hO
    ⟨s₁, hs, s, hsN, hH, hG hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 s₁ hs htr hE s hsN hH⟩

/-- **Corollary 9.63.10, part 1, the separable case** (Volume 9 of the handbook). The same as `not_hasSecondGenerator_of_isAlgMaximal` for a separable-algebraically maximal `N'`, relative to Lemma 2.6.11 (`GoodPairOfSecondGeneratorSep`). -/
theorem not_hasSecondGenerator_of_isSepAlgMaximal (hTA : TwoAgainstOne.{u} p)
    (hGS : GoodPairOfSecondGeneratorSep.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hE : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    ¬ HasSecondGenerator k W (algebraMap F Ω ∘ x) s₁
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) := by
  rintro ⟨s, hsN, hH⟩
  have htr := (transcendental_of_isHenselizationIn hk hO.1.1 hH).1
  exact not_exists_termination_of_isClassOTwo hTA hp hW hk hV hO
    ⟨s₁, hs, s, hsN, hH, hGS hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 s₁ hs htr hE s hsN hH⟩

/-- **Corollary 9.63.10, part 1, second sentence** (Volume 9 of the handbook). Let `F` lie in (O2), and let `h(k(x, s₁))` be algebraically maximal. Then `s₁` is a coordinate of no henselian presentation `(s₁, s)` or `(s, s₁)` of `N₂`. -/
theorem not_isHenselianPresentation_of_isAlgMaximal (hTA : TwoAgainstOne.{u} p)
    (hG : GoodPairOfSecondGenerator.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hE : IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) (s : Ω) :
    ¬ IsHenselianPresentation k W x s₁ s ∧ ¬ IsHenselianPresentation k W x s s₁ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact not_hasSecondGenerator_of_isAlgMaximal hTA hG hp hW hk hV hO h.1 hE ⟨s, h.2.1, h.2.2⟩
  · have hH := h.2.2
    rw [Set.insert_comm] at hH
    exact not_hasSecondGenerator_of_isAlgMaximal hTA hG hp hW hk hV hO h.2.1 hE ⟨s, h.1, hH⟩

/-- **Corollary 9.63.10, part 1, second sentence, the separable case** (Volume 9 of the handbook), relative to Lemma 2.6.11. -/
theorem not_isHenselianPresentation_of_isSepAlgMaximal (hTA : TwoAgainstOne.{u} p)
    (hGS : GoodPairOfSecondGeneratorSep.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hE : IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) (s : Ω) :
    ¬ IsHenselianPresentation k W x s₁ s ∧ ¬ IsHenselianPresentation k W x s s₁ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact not_hasSecondGenerator_of_isSepAlgMaximal hTA hGS hp hW hk hV hO h.1 hE
      ⟨s, h.2.1, h.2.2⟩
  · have hH := h.2.2
    rw [Set.insert_comm] at hH
    exact not_hasSecondGenerator_of_isSepAlgMaximal hTA hGS hp hW hk hV hO h.2.1 hE ⟨s, h.1, hH⟩

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **Corollary 9.63.10, part 2, first sentence** (Volume 9 of the handbook). For each `s₁ ∈ Ω`, one of `ι t₁, ι t₂` is transcendental over `N' = h(k(x, s₁))`. The field `N'` is algebraic over `k(x, s₁)`, and `ι t₁, ι t₂` are not both algebraic over `k(x, s₁)` by the exchange property. -/
theorem transcendental_firstLevel_or (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (s₁ : Ω) :
    Transcendental (firstLevel k W (algebraMap F Ω ∘ x) s₁) (algebraMap F Ω t₁) ∨
      Transcendental (firstLevel k W (algebraMap F Ω ∘ x) s₁) (algebraMap F Ω t₂) := by
  by_contra h
  simp only [Transcendental, not_or, not_not] at h
  have hB : ∀ z ∈ firstLevel k W (algebraMap F Ω ∘ x) s₁,
      IsAlgebraic (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) z :=
    fun z hz => T5ExchangeBase.isAlgebraic_of_mem_henselization W hz
  exact not_isAlgebraic_and_isAlgebraic (transcendental_one hd) (transcendental_two hk hd) s₁
    ⟨isAlgebraic_trans hB h.1, isAlgebraic_trans hB h.2⟩

/-- **Corollary 9.63.10, part 2** (Volume 9 of the handbook), without the finiteness and the degree. Let `F` lie in (O2), let `s₁ ∈ N₂`, and let `N' = h(k(x, s₁))` be algebraically maximal. Then there is `t ∈ {t₁, t₂}` with `ι t` transcendental over `N'`, and `N'' = h(k(x, s₁, ι t))` is a proper subfield of `N₂` with `N₂/N''` immediate. -/
theorem exists_transcendental_lt_isImmediateOver_of_isAlgMaximal (hTA : TwoAgainstOne.{u} p)
    (hG : GoodPairOfSecondGenerator.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) {s₁ : Ω}
    (hs : s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hE : IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁)) :
    ∃ t ∈ ({t₁, t₂} : Set F),
      Transcendental (firstLevel k W (algebraMap F Ω ∘ x) s₁) (algebraMap F Ω t) ∧
      henselization W.valuation
          (adjoin k (insert (algebraMap F Ω t) (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) <
        henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      IsImmediateOver W (henselization W.valuation
          (adjoin k (insert (algebraMap F Ω t) (insert s₁ (Set.range (algebraMap F Ω ∘ x))))))
        (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) := by
  have key : ∀ t : F, Transcendental (firstLevel k W (algebraMap F Ω ∘ x) s₁) (algebraMap F Ω t) →
      Transcendental (firstLevel k W (algebraMap F Ω ∘ x) s₁) (algebraMap F Ω t) ∧
      henselization W.valuation
          (adjoin k (insert (algebraMap F Ω t) (insert s₁ (Set.range (algebraMap F Ω ∘ x))))) <
        henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      IsImmediateOver W (henselization W.valuation
          (adjoin k (insert (algebraMap F Ω t) (insert s₁ (Set.range (algebraMap F Ω ∘ x))))))
        (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) := by
    intro t ht
    have htN := T5Termination.algebraMap_mem_henselization (k := k) (W := W) t
    have hle := henselization_le (W := W) (adjoin_pair_le (x := x) hs htN)
    refine ⟨ht, lt_of_le_of_ne hle fun heq => ?_, ?_⟩
    · exact not_hasSecondGenerator_of_isAlgMaximal hTA hG hp hW hk hV hO hs hE
        ⟨_, htN, (henselization_eq_iff W.valuation _ _).1 heq⟩
    · refine isImmediateOver_of_le_of_le (isImmediateOver_N₂ hW hV hO.1.1) ?_
      refine (adjoin_le_iff.2 fun z hz => ?_).trans (T5SettingS.le_henselization W _)
      exact subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))
  rcases transcendental_firstLevel_or hk hO.1.1 s₁ with h | h
  · exact ⟨t₁, Set.mem_insert _ _, key t₁ h⟩
  · exact ⟨t₂, Set.mem_insert_of_mem _ (Set.mem_singleton _), key t₂ h⟩

/-- **Corollary 9.63.10, part 3** (Volume 9 of the handbook). On (O2), no henselian presentation `(s₁, s₂)` of `N₂` has an algebraically maximal first level `h(k(x, s₁))`. -/
theorem not_isAlgMaximal_of_isHenselianPresentation (hTA : TwoAgainstOne.{u} p)
    (hG : GoodPairOfSecondGenerator.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) {s₁ s₂ : Ω} (hP : IsHenselianPresentation k W x s₁ s₂) :
    ¬ IsAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) := fun hE =>
  (not_isHenselianPresentation_of_isAlgMaximal hTA hG hp hW hk hV hO hE s₂).1 hP

/-- **Corollary 9.63.10, part 3, the separable case** (Volume 9 of the handbook), relative to Lemma 2.6.11. -/
theorem not_isSepAlgMaximal_of_isHenselianPresentation (hTA : TwoAgainstOne.{u} p)
    (hGS : GoodPairOfSecondGeneratorSep.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) {s₁ s₂ : Ω} (hP : IsHenselianPresentation k W x s₁ s₂) :
    ¬ IsSepAlgMaximal W (firstLevel k W (algebraMap F Ω ∘ x) s₁) := fun hE =>
  (not_isHenselianPresentation_of_isSepAlgMaximal hTA hGS hp hW hk hV hO hE s₂).1 hP

end MaximalFirstLevel

/-! ### Proposition 9.63.9 -/

section Upward

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

omit [IsAlgClosed k] [CharP k p] in
/-- **Proposition 9.63.9** (henselian good pairs are closed upward, Volume 9 of the handbook). Let the data be data of T5-R. Let `(s₁, s₂)` be a henselian good pair for `N₂`, and let `b ∈ N₂` with `s₁ ∈ h(k(x, b))`. Then `(b, s₂)` is a henselian good pair for `N₂`, and `h(k(x, s₁)) ⊆ h(k(x, b))`. By Lemma 9.6.5, `s₁` is transcendental over `K₀`, so the exchange property makes `b` algebraic over `k(x, s₁)`. Lemma 9.6.1, part 3, carries the goodness of `s₂` up the algebraic extension `h(k(x, b))` of `h(k(x, s₁))`. -/
theorem isHenselianGoodPair_of_mem_firstLevel (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {s₁ s₂ b : Ω}
    (hP : IsHenselianGoodPair k W x s₁ s₂)
    (hb : b ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hsb : s₁ ∈ firstLevel k W (algebraMap F Ω ∘ x) b) :
    IsHenselianGoodPair k W x b s₂ ∧
      firstLevel k W (algebraMap F Ω ∘ x) s₁ ≤ firstLevel k W (algebraMap F Ω ∘ x) b := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have := T9ApproximationType.mulArchimedean_of_forall_pow_lt harch
  have hs₂ := hP.1.2.1
  have hH := hP.1.2.2
  have htr := (transcendental_of_isHenselizationIn hk hd hH).1
  have hs₁b : IsAlgebraic (adjoin k (insert b (Set.range (algebraMap F Ω ∘ x)))) s₁ :=
    T5ExchangeBase.isAlgebraic_of_mem_henselization W hsb
  have hbs₁ : IsAlgebraic (adjoin k (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) b :=
    isAlgebraic_insert_of_isAlgebraic_insert hs₁b htr
  have hRb : adjoin k (insert b (Set.range (algebraMap F Ω ∘ x))) ≤
      firstLevel k W (algebraMap F Ω ∘ x) b := T5SettingS.le_henselization W _
  have hle : firstLevel k W (algebraMap F Ω ∘ x) s₁ ≤ firstLevel k W (algebraMap F Ω ∘ x) b := by
    refine henselization_le ?_
    rw [adjoin_le_iff, Set.insert_subset_iff]
    exact ⟨hsb, fun z hz => hRb (subset_adjoin k _ (Set.mem_insert_of_mem _ hz))⟩
  have hA := adjoin_pair_le (x := x) hb hs₂
  have hB : adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) ≤
      henselization W.valuation
        (adjoin k (insert s₂ (insert b (Set.range (algebraMap F Ω ∘ x))))) := by
    have h1 : adjoin k (insert s₂ (insert b (Set.range (algebraMap F Ω ∘ x)))) ≤
        henselization W.valuation
          (adjoin k (insert s₂ (insert b (Set.range (algebraMap F Ω ∘ x))))) :=
      T5SettingS.le_henselization W _
    have h2 : firstLevel k W (algebraMap F Ω ∘ x) b ≤ henselization W.valuation
        (adjoin k (insert s₂ (insert b (Set.range (algebraMap F Ω ∘ x))))) :=
      T5Termination.henselization_mono (T5ExchangeTauOne.adjoin_le_adjoin_insert s₂ _)
    rw [adjoin_le_iff, Set.insert_subset_iff, Set.insert_subset_iff]
    exact ⟨h1 (subset_adjoin k _ (Set.mem_insert _ _)), h2 hsb, fun z hz =>
      h1 (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)))⟩
  have hBalg : ∀ z ∈ firstLevel k W (algebraMap F Ω ∘ x) b,
      IsAlgebraic (firstLevel k W (algebraMap F Ω ∘ x) s₁) z := by
    intro z hz
    refine isAlgebraic_of_isAlgebraic_adjoin ?_
      (T5ExchangeBase.isAlgebraic_of_mem_henselization W hz)
    intro y hy
    rcases hy with hy | hy
    · rw [hy]
      exact isAlgebraic_mono (T5SettingS.le_henselization W _) hbs₁
    · exact T5SwapLemma.isAlgebraic_of_mem
        (T5SettingS.le_henselization W _ (subset_adjoin k _ (Set.mem_insert_of_mem _ hy)))
  exact ⟨⟨⟨hb, hs₂, T5Termination.isHenselizationIn_of_le hH hA hB⟩,
    isGoodOver_of_le hle hBalg hP.2⟩, hle⟩

end Upward

/-! ### The center chain on side `E` -/

section CenterChain

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

variable (k W) in
/-- **FIN at `E`** (Volume 9, Section 9.63, Part B, of the handbook). The field `A(E) = E^ac ∩ N₂`, with `E = K₀(ι t₁)`, is finite over `N₁ = h(E)`. -/
def FinAtE (x : Fin m → F) (t₁ : F) : Prop :=
  ∃ A : IntermediateField k Ω,
    (∀ z, z ∈ A ↔ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z) ∧
    ∃ hA : firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) ≤ A,
      FiniteDimensional (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁))
        (extendScalars hA)

variable (k W) in
/-- **The condition (CN_E)** (Volume 9, Definition 9.63.5, part 2, of the handbook). For each field `L` with `N₁ ⊆ L ⊆ A(E)` and `[L : N₁] < ∞`, and for each `w ∈ N₂` transcendental over `L` and not good over `L`, the element `w` has a center over `L`. -/
def CenterConditionE (x : Fin m → F) (t₁ : F) : Prop :=
  ∀ (L : IntermediateField k Ω) (hL : firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) ≤ L),
    (∀ z ∈ L, z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z) →
    FiniteDimensional (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (extendScalars hL) →
    ∀ w ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      Transcendental L w → ¬ IsGoodOver W L w →
        ∃ β, IsCenter W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) L w β

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- **Proposition 9.63.6, part 1** (Volume 9 of the handbook). Let `(L, w)` be a term of a center chain on side `E`. Then `N₁ ≤ L ≤ N₂`, `L` is algebraic over `E`, `w ∈ N₂`, `w` is transcendental over `L`, and `ι t₂ - w ∈ L`. -/
theorem isCenterChain_props (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {j : ℕ} {L : IntermediateField k Ω} {w : Ω}
    (h : IsCenterChain W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (algebraMap F Ω t₂) j L w) :
    firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) ≤ L ∧
      L ≤ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      (∀ z ∈ L, IsAlgebraic
        (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z) ∧
      w ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      Transcendental L w ∧ algebraMap F Ω t₂ - w ∈ L := by
  induction h with
  | zero =>
    have hB : ∀ z ∈ firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁), IsAlgebraic
        (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z :=
      fun z hz => T5ExchangeBase.isAlgebraic_of_mem_henselization W hz
    refine ⟨le_rfl, henselization_le (T5Exchange.adjoin_insert_le_henselization
      (T5Termination.algebraMap_mem_henselization (k := k) t₁)), hB,
      T5Termination.algebraMap_mem_henselization (k := k) t₂,
      fun h => transcendental_two hk hd (isAlgebraic_trans hB h), ?_⟩
    rw [sub_self]
    exact zero_mem _
  | @succ j L w β _ _ hβ ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    refine ⟨h1.trans le_sup_left, sup_le h2 (adjoin_simple_le_iff.2 hβ.1),
      fun z hz => isAlgebraic_trans h3 (isAlgebraic_of_mem_sup hβ.2.1 hz),
      sub_mem h4 hβ.1, transcendental_sub hβ.2.1 h5, ?_⟩
    have heq : algebraMap F Ω t₂ - (w - β) = (algebraMap F Ω t₂ - w) + β := by ring
    rw [heq]
    exact add_mem ((le_sup_left : L ≤ L ⊔ adjoin k {β}) h6) (mem_sup_adjoin_self L β)

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- An element of `N₂` algebraic over `E` lies in `A(E)`. -/
theorem le_of_props {A L : IntermediateField k Ω}
    (hAmem : ∀ z, z ∈ A ↔ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z)
    (h2 : L ≤ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (h3 : ∀ z ∈ L, IsAlgebraic
      (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z) : L ≤ A :=
  fun z hz => (hAmem z).2 ⟨h2 hz, h3 z hz⟩

omit [IsAlgClosed k] [CharP k p] in
/-- **Proposition 9.63.6, part 1, the bound** (Volume 9 of the handbook). Under FIN at `E`, each step of a center chain raises the degree over `N₁`. So the index `j` of a term `(L, w)` is at most `[L : N₁] - [N₁ : N₁]`. -/
theorem index_add_le_finrank (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {A : IntermediateField k Ω}
    (hAmem : ∀ z, z ∈ A ↔ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z)
    (hA : firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) ≤ A)
    (hfin : FiniteDimensional (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁))
      (extendScalars hA))
    {j : ℕ} {L : IntermediateField k Ω} {w : Ω}
    (h : IsCenterChain W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (algebraMap F Ω t₂) j L w)
    (hL : firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) ≤ L) :
    j + finrank (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁))
        (extendScalars (le_refl (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)))) ≤
      finrank (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (extendScalars hL) := by
  induction h with
  | zero => exact (zero_add _).le
  | @succ j L w β hc _ hβ ih =>
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := isCenterChain_props hk hd hc
    have h1' : firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) ≤ L ⊔ adjoin k {β} :=
      h1.trans le_sup_left
    obtain ⟨h1'', h2', h3', -, -, -⟩ := isCenterChain_props hk hd (IsCenterChain.succ hc ‹_› hβ)
    have hKL : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤ L :=
      ((T5ExchangeTauOne.adjoin_le_adjoin_insert _ _).trans
        (T5SettingS.le_henselization W _)).trans h1
    have hI := isImmediateOver_of_le_of_le (isImmediateOver_N₂ hW hV hd) hKL
    have hβL : β ∉ L := not_mem_of_isCenter h2 hI h4
      (fun hwL => h5 (T5SwapLemma.isAlgebraic_of_mem hwL)) hβ
    have hlt : L < L ⊔ adjoin k {β} :=
      lt_of_le_of_ne le_sup_left fun heq => hβL (heq ▸ mem_sup_adjoin_self L β)
    have := finrank_lt_of_lt h1 hL hA (le_of_props hAmem h2' h3') hfin hlt
    have := ih h1
    omega

omit [IsAlgClosed k] [CharP k p] in
/-- **Proposition 9.63.6, part 1, finiteness** (Volume 9 of the handbook). Under FIN at `E`, the index of each term of a center chain is at most `[A(E) : N₁]`. -/
theorem index_le_finrank_of_isCenterChain (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {A : IntermediateField k Ω}
    (hAmem : ∀ z, z ∈ A ↔ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
      IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z)
    (hA : firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) ≤ A)
    (hfin : FiniteDimensional (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁))
      (extendScalars hA))
    {j : ℕ} {L : IntermediateField k Ω} {w : Ω}
    (h : IsCenterChain W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (algebraMap F Ω t₂) j L w) :
    j ≤ finrank (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (extendScalars hA) := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := isCenterChain_props hk hd h
  have h₁ := index_add_le_finrank hW hk hV hd hAmem hA hfin h h1
  have h₂ := finrank_le_of_le h1 hA hA le_rfl hfin (le_of_props hAmem h2 h3)
  omega

omit [IsAlgClosed k] [CharP k p] in
/-- **A maximal center chain exists and is finite** (Volume 9, Proposition 9.63.6, parts 1 and 2, of the handbook). Under FIN at `E`, there is a term `(L, w)` of a center chain on side `E` that cannot be prolonged: `w` is good over `L`, or `w` has no center over `L`. -/
theorem exists_isCenterChain_end (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hF : FinAtE k W x t₁) :
    ∃ j L w, IsCenterChain W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (algebraMap F Ω t₂) j L w ∧
      (IsGoodOver W L w ∨
        ¬ ∃ β, IsCenter W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
          L w β) := by
  obtain ⟨A, hAmem, hA, hfin⟩ := hF
  by_contra hno
  push Not at hno
  have hall : ∀ n, ∃ L w, IsCenterChain W
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (algebraMap F Ω t₂) n L w := by
    intro n
    induction n with
    | zero => exact ⟨_, _, IsCenterChain.zero⟩
    | succ n ih =>
      obtain ⟨L, w, h⟩ := ih
      obtain ⟨hng, β, hβ⟩ := hno n L w h
      exact ⟨_, _, IsCenterChain.succ h hng hβ⟩
  obtain ⟨L, w, h⟩ := hall
    (finrank (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (extendScalars hA) + 1)
  have := index_le_finrank_of_isCenterChain hW hk hV hd hAmem hA hfin h
  omega

/-- **Proposition 9.63.6, part 2, the end of the chain** (Volume 9 of the handbook). Let the data be data of T5-R with `λ₁ < ∞`, assume FIN at `E` and Proposition 9.24.26, part 2 (`FirstLevelOfFiniteExtension`). Let `(L, w)` be a term of a center chain on side `E` with `w` good over `L`. Then there is `y ∈ L` with `L = h(k(x, y))`, and `(y, w)` is a henselian good pair for `N₂`. -/
theorem exists_isHenselianGoodPair_of_isCenterChain (hFL : FirstLevelOfFiniteExtension.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) (hF : FinAtE k W x t₁)
    {j : ℕ} {L : IntermediateField k Ω} {w : Ω}
    (h : IsCenterChain W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (algebraMap F Ω t₂) j L w)
    (hg : IsGoodOver W L w) :
    ∃ y ∈ L, IsHenselizationIn W.valuation (adjoin k (insert y (Set.range (algebraMap F Ω ∘ x)))) L ∧
      IsHenselianGoodPair k W x y w := by
  obtain ⟨A, hAmem, hA, hfin⟩ := hF
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := isCenterChain_props hk hd h
  have hfinL := finiteDimensional_of_le h1 hA (le_of_props hAmem h2 h3) hfin
  have hK₀ : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤
      firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁) :=
    (T5ExchangeTauOne.adjoin_le_adjoin_insert _ _).trans (T5SettingS.le_henselization W _)
  have hI : IsImmediateOver W (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) L :=
    isImmediateOver_of_le (isImmediateOver_of_le_of_le (isImmediateOver_N₂ hW hV hd) hK₀) h2
  obtain ⟨y, hyL, -, hyH⟩ := hFL hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam L h1 hfinL hI
  have hLeq := (henselization_eq_iff W.valuation _ _).2 hyH
  refine ⟨y, hyL, hyH, ⟨⟨h2 hyL, h4, ?_⟩, ?_⟩⟩
  · -- `N₂ = h(k(x, y, w))`
    set H := henselization W.valuation
      (adjoin k (insert w (insert y (Set.range (algebraMap F Ω ∘ x)))))
    have hsub : adjoin k (insert w (insert y (Set.range (algebraMap F Ω ∘ x)))) ≤ H :=
      T5SettingS.le_henselization W _
    have hLH : L ≤ H := by
      rw [← hLeq]
      exact T5Termination.henselization_mono (T5ExchangeTauOne.adjoin_le_adjoin_insert w _)
    have hwH : w ∈ H := hsub (subset_adjoin k _ (Set.mem_insert _ _))
    have ht₁ : algebraMap F Ω t₁ ∈ H :=
      hLH (h1 (T5SettingS.le_henselization W _ (subset_adjoin k _ (Set.mem_insert _ _))))
    have ht₂ : algebraMap F Ω t₂ ∈ H := by
      have := add_mem (hLH h6) hwH
      rwa [sub_add_cancel] at this
    have hR : ∀ i, algebraMap F Ω (x i) ∈ H := fun i =>
      hsub (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
    exact T5Termination.isHenselizationIn_of_le
      (isHenselizationIn_henselization W.valuation _) (adjoin_pair_le (h2 hyL) h4)
      (fieldRange_le hd ht₁ ht₂ hR)
  · rw [hLeq]
    exact hg

/-- **Proposition 9.63.6, part 2** (Volume 9 of the handbook). Let the data be data of T5-R with `λ₁ < ∞`. Assume FIN at `E`, (CN_E) and Proposition 9.24.26, part 2. Then each term `(L, w)` of a center chain on side `E` that cannot be prolonged has `w` good over `L`, and `N₂` has a henselian good pair `(y, w)` with `L = h(k(x, y))`. Such a term exists. -/
theorem exists_isHenselianGoodPair_of_finAtE (hFL : FirstLevelOfFiniteExtension.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) (hF : FinAtE k W x t₁)
    (hC : CenterConditionE k W x t₁) :
    ∃ y w, IsHenselianGoodPair k W x y w := by
  obtain ⟨j, L, w, h, hend⟩ := exists_isCenterChain_end hW hk hV hd hF
  have hg : IsGoodOver W L w := by
    refine hend.elim id fun hno => ?_
    by_contra hng
    obtain ⟨A, hAmem, hA, hfin⟩ := hF
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := isCenterChain_props hk hd h
    exact hno (hC L h1 (fun z hz => ⟨h2 hz, h3 z hz⟩)
      (finiteDimensional_of_le h1 hA (le_of_props hAmem h2 h3) hfin) w h4 h5 hng)
  obtain ⟨y, -, -, hP⟩ := exists_isHenselianGoodPair_of_isCenterChain hFL hp hW hk hV hd hlam hF h hg
  exact ⟨y, w, hP⟩

/-- **Corollary 9.63.7, part 1, on side `E`** (Volume 9 of the handbook). Let `F` lie in (O2). Then FIN at `E` and (CN_E) do not both hold. Proposition 9.63.6, part 2, would give a henselian good pair, and Corollary 9.60.7 excludes this. -/
theorem not_finAtE_and_centerConditionE (hTA : TwoAgainstOne.{u} p)
    (hFL : FirstLevelOfFiniteExtension.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) :
    ¬ (FinAtE k W x t₁ ∧ CenterConditionE k W x t₁) := by
  rintro ⟨hF, hC⟩
  obtain ⟨y, w, hP⟩ :=
    exists_isHenselianGoodPair_of_finAtE hFL hp hW hk hV hO.1.1 hO.1.2.1 hF hC
  exact not_exists_termination_of_isClassOTwo hTA hp hW hk hV hO
    ⟨y, hP.1.1, w, hP.1.2.1, hP.1.2.2, hP.2⟩

/-- **Corollary 9.63.7, part 2, on side `E`** (Volume 9 of the handbook). Let `F` lie in (O2), and assume FIN at `E`. Let `(L, w)` be a term of index `j` of a center chain on side `E` that cannot be prolonged. Then `j ≤ [A(E) : N₁]`, `w` is not good over `L`, `w` has no center over `L`, the distance of `w` from `L` is finite, the type of `w` over `L` is not transcendental, and `ν(w - L)` has no largest element. -/
theorem end_of_isCenterChain_of_finAtE (hTA : TwoAgainstOne.{u} p)
    (hFL : FirstLevelOfFiniteExtension.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOTwo k V W x t₁ t₂) (hF : FinAtE k W x t₁)
    {j : ℕ} {L : IntermediateField k Ω} {w : Ω}
    (h : IsCenterChain W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (algebraMap F Ω t₂) j L w)
    (hend : IsGoodOver W L w ∨
      ¬ ∃ β, IsCenter W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
        L w β) :
    (∃ A : IntermediateField k Ω, ∃ hA : firstLevel k W (algebraMap F Ω ∘ x)
      (algebraMap F Ω t₁) ≤ A, (∀ z, z ∈ A ↔
        z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
        IsAlgebraic (adjoin k (insert (algebraMap F Ω t₁) (Set.range (algebraMap F Ω ∘ x)))) z) ∧
      j ≤ finrank (firstLevel k W (algebraMap F Ω ∘ x) (algebraMap F Ω t₁)) (extendScalars hA)) ∧
    ¬ IsGoodOver W L w ∧
    (¬ ∃ β, IsCenter W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      L w β) ∧
    HasFiniteDistance W L w ∧ ¬ HasTranscendentalApproximationType W L w ∧
    T5Isoclinic.HasNoBestApprox W.valuation L w := by
  have hd := hO.1.1
  have hng : ¬ IsGoodOver W L w := fun hg => by
    obtain ⟨y, -, -, hP⟩ :=
      exists_isHenselianGoodPair_of_isCenterChain hFL hp hW hk hV hd hO.1.2.1 hF h hg
    exact not_exists_termination_of_isClassOTwo hTA hp hW hk hV hO
      ⟨y, hP.1.1, w, hP.1.2.1, hP.1.2.2, hP.2⟩
  have hnc := hend.resolve_left hng
  obtain ⟨A, hAmem, hA, hfin⟩ := hF
  obtain ⟨h1, h2, -, h4, h5, -⟩ := isCenterChain_props hk hd h
  have hKL : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤ L :=
    ((T5ExchangeTauOne.adjoin_le_adjoin_insert _ _).trans
      (T5SettingS.le_henselization W _)).trans h1
  have hI := isImmediateOver_of_le_of_le (isImmediateOver_N₂ hW hV hd) hKL
  have hwL : w ∉ L := fun hwL => h5 (T5SwapLemma.isAlgebraic_of_mem hwL)
  rw [IsGoodOver, not_or, not_not] at hng
  exact ⟨⟨A, hA, hAmem, index_le_finrank_of_isCenterChain hW hk hV hd hAmem hA hfin h⟩,
    by rw [IsGoodOver, not_or, not_not]; exact hng, hnc, hng.1, hng.2,
    T5Isoclinic.hasNoBestApprox_of_isImmediateOver W h2 hI h4 hwL⟩

end CenterChain

end T5FarFirstCoordinate

end Singularity
