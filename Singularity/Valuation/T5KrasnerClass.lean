/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Exchange
import Singularity.Valuation.T5HenselDescent
import Singularity.Valuation.T5Transcendental

/-!
# The Krasner class and M on (O1-K) (Target T5, Section 9.69)

This module serves Target T5 of issue #678. It formalizes Part A of Section 9.69 of the handbook, Volume 9, and the implications of Corollary 9.71.11, parts 3 and 4, that do not use the explicit field `F_ex`.

## The Krasner class

The Krasner class `𝒦_i` is the class of the fields of the data of T5-R with condition (i) of Theorem 9.58.6: `t₁` is Krasner approximable over `L = L_{t₂}`, and `t₁` is transcendental over `L`. Krasner approximability over the closure `L_{t₂}` is not in Lean. So this module takes the class as a parameter `K : DataClass`, a predicate on the data `(k, F, Ω, V, W, x, t₁, t₂)`. The class (O1-K) is then the class of the fields of (O) in `K` (`IsClassOOneK`), as Theorem 9.58.6 says.

The facts of Theorem 9.58.6 under (i) alone that this module uses are `F ⊆ cl(t₂)` and that `∂₁` is not continuous. They are the named statement `KrasnerClassFacts p K`. It is a result of the handbook (from the fin-o1 research notes, with Proposition 9.11.14, part 1), and it is not proved in Lean. It is a definition of a proposition, not an axiom, and the results below use it only as a hypothesis, and only where they say so.

## The words

* **CP2** (`CPTwo`, Definition 9.69.1, part 2). (O1-K) is empty.
* **CP2'** (`CPTwoPrime`, Definition 9.69.1, part 3). M holds on each field of (O1-K).
* **(N1-K)** (`KrasnerNOne`, Definition 9.69.1, part 4). The data of each field of (O1-K) are bi-closed.
* **(N2-K)** (`KrasnerNTwo`, Definition 9.69.1, part 5). M holds on each field of (O1-K) with bi-closed data.
* **M on `𝒦_i`** (`PropertyMKrasner`). M holds on each field of the data of T5-R in `K`.

Each of these statements is a definition of a proposition, not an axiom.

## Main results

* `hasPropertyM_of_not_isClassO'`: a field of the data of T5-R outside (O) has M. This is the case list of the proof of Theorem 9.46.5, part 1, at one field. It is proved, with no hypothesis.
* `cpTwoPrime_iff_propertyMKrasner`: Proposition 9.69.2, part 1.
* `cpTwoPrime_iff`: Proposition 9.69.2, part 2.
* `isClassOOneBiDisc_of_isClassOOneK` and `krasnerNTwo_of_classONTwoDisc`: Proposition 9.69.2, part 3, relative to `KrasnerClassFacts`.
* `propertyMClassO_iff_split` and `cpTwoPrime_of_propertyMClassO`: Proposition 9.69.2, part 4.
* `cpTwoPrime_of_cpTwo`: Proposition 9.69.2, part 5.
* `isClassO_iff_not_hasPropertyM` and `isClassOOneK_iff_not_hasPropertyM`: Corollary 9.71.11, part 3, the equivalence of (a), (b) and (c), for each field of the data of T5-R whose data are not bi-closed.
* `hasPropertyM_of_krasnerNOne`: Corollary 9.71.11, part 4, the last item. Let the data of a field of `K` not be bi-closed, as for `F_ex`. Then (N1-K) gives M(`F`).
* The chain of Section 9.69: `krasnerNOne_of_cpTwoPrime` (CP2' gives (N1-K)), `krasnerNOne_of_classONOne` ((N1) gives (N1-K), relative to `KrasnerClassFacts`), `krasnerNOne_of_exchangeOnClassO` ((EX-O) gives (N1-K)), `cpTwoPrime_of_propertyMSecondLevel` (T5-R gives CP2'), and the forms `hasPropertyM_of_cpTwoPrime`, `hasPropertyM_of_classONOne`, `hasPropertyM_of_exchangeOnClassO` and `hasPropertyM_of_propertyMSecondLevel` of Corollary 9.71.11, part 4.

## What is not proved

* The field `F_ex` of Theorem 9.71.8 is not in Lean. The results on it are stated for each field of `K` whose data are not bi-closed.
* Krasner approximability, the closure `L_{t₂}` and Theorem 9.58.6 are not in Lean. The class `𝒦_i` is a parameter, and the facts of Theorem 9.58.6 are the named statement `KrasnerClassFacts`.
* Parts B to F of Section 9.69 (Propositions 9.69.3 to 9.69.12) are not formalized.
* CP2, CP2', (N1-K) and (N2-K) are open.

The module does not use `Singularity.T5Termination.AlgebraicTypeTermination`, which is false at `τ = 1`.
-/

open IntermediateField

namespace Singularity

namespace T5KrasnerClass

open T5Bridge T5Assembly T5Termination T1DescentAssembly T5CellThree T5ClassO T5Exchange
  T5HenselDescent

universe u

/-! ### Classes of data -/

section Words

/-- **A class of data of T5-R** (Volume 9, Definition 9.69.1, part 1, of the handbook). A predicate on the data `(k, F, Ω, V, W, x, t₁, t₂)`. The Krasner class `𝒦_i` is one such class: `t₁` is Krasner approximable over `L_{t₂}` and transcendental over `L_{t₂}`. Membership depends on the order of `t₁` and `t₂`. -/
abbrev DataClass : Type (u + 1) :=
  ∀ (k F Ω : Type u) [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω],
    ValuationSubring F → ValuationSubring Ω → ∀ m : ℕ, (Fin m → F) → F → F → Prop

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **The class (O1-K)** (Volume 9, Theorem 9.11.17 and Theorem 9.58.6 of the handbook). The fields of (O) in the class `K`. For the Krasner class, Theorem 9.58.6 says that these are the fields of `𝒦_i` in cell 4 without a datum of Theorem 9.4.6, and (C) fails on each field of `𝒦_i`. -/
def IsClassOOneK (K : DataClass.{u}) (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ}
    (x : Fin m → F) (t₁ t₂ : F) : Prop :=
  IsClassO k V W x t₁ t₂ ∧ K k F Ω V W m x t₁ t₂

end Words

/-! ### The statements -/

section Statements

/-- **The facts of Theorem 9.58.6 under (i)** (Volume 9 of the handbook). Each field of the data of T5-R in the class `K` has `F ⊆ cl(t₂)`, and `∂₁` is not continuous. For the Krasner class `𝒦_i` this is a result of the handbook (Theorem 9.58.6, with Proposition 9.11.14, part 1), and it is not proved in Lean. This is a definition of a proposition, not an axiom. The results of this file use it only as a hypothesis. -/
def KrasnerClassFacts (p : ℕ) (K : DataClass.{u}) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        K k F Ω V W m x t₁ t₂ →
          IsInClosure k F W (baseIn k Ω x t₂) ∧ IsDiscontinuous k p V x t₁ t₂

/-- **CP2** (Volume 9, Definition 9.69.1, part 2, and Question 9.11.19 of the handbook). The class (O1-K) is empty. This is a definition of a proposition, not an axiom. It is open. -/
def CPTwo (p : ℕ) (K : DataClass.{u}) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), ¬ IsClassOOneK k K V W x t₁ t₂

/-- **CP2'** (Volume 9, Definition 9.69.1, part 3, of the handbook). M(`F`) holds for each field `F` of (O1-K). This is a definition of a proposition, not an axiom. It is open. -/
def CPTwoPrime (p : ℕ) (K : DataClass.{u}) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOneK k K V W x t₁ t₂ → HasPropertyM k V

/-- **(N1-K)** (Volume 9, Definition 9.69.1, part 4, of the handbook). The data of each field of (O1-K) are bi-closed. This is a definition of a proposition, not an axiom. It is open. -/
def KrasnerNOne (p : ℕ) (K : DataClass.{u}) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOneK k K V W x t₁ t₂ →
        IsBiClosed k W x t₁ t₂

/-- **(N2-K)** (Volume 9, Definition 9.69.1, part 5, of the handbook). M(`F`) holds for each field `F` of (O1-K) with bi-closed data. This is a definition of a proposition, not an axiom. It is open. -/
def KrasnerNTwo (p : ℕ) (K : DataClass.{u}) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOneK k K V W x t₁ t₂ →
        IsBiClosed k W x t₁ t₂ → HasPropertyM k V

/-- **M on the class `K`** (Volume 9, Proposition 9.69.2, part 1, of the handbook). M(`F`) holds for each field `F` of the data of T5-R in the class `K`. This is a definition of a proposition, not an axiom. -/
def PropertyMKrasner (p : ℕ) (K : DataClass.{u}) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        K k F Ω V W m x t₁ t₂ → HasPropertyM k V

end Statements

/-! ### M outside (O) -/

section OneField

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **A field of the data of T5-R outside (O) has M** (Volume 9, the case list of the proof of Theorem 9.46.5, part 1, of the handbook). The case of transcendental type has M (`Singularity.T5Transcendental.propertyMSecondLevelTranscendental_holds`). In the case of algebraic type, `λ₁ < ∞` (Proposition A3.1), cell 3 has M (Corollary 3.59.11), and a field of cell 4 outside (O) has M (Theorem 9.10.16, part 1). -/
theorem hasPropertyM_of_not_isClassO' (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hO : ¬ IsClassO k V W x t₁ t₂) :
    HasPropertyM k V := by
  by_cases ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂
  · have := Fact.mk hp
    have hlam := hasFiniteDistance_of_isAlgebraicApproximationType p hk hV hd ha
    by_cases hg : ∃ u v : F, IsGeneratingGoodPair k V x u v
    · obtain ⟨u, v, huv⟩ := hg
      exact hasPropertyM_of_isGeneratingGoodPair hp hk hV hd huv
    · exact hasPropertyM_of_not_isClassO hp hW hk hV hd hlam ha
        (fun u v huv => hg ⟨u, v, huv⟩) hO
  · exact T5Transcendental.propertyMSecondLevelTranscendental_holds p hp k F V hk hV m x t₁ t₂
      hd ha

/-- **Corollary 9.71.11, part 3, (a) if and only if (c)** (Volume 9 of the handbook), for each field of the data of T5-R whose data are not bi-closed. Such a field lies in (O) if and only if M fails for it. A field of (O) with data that are not bi-closed has no M (Corollary 9.46.4, part 2), and a field outside (O) has M (`hasPropertyM_of_not_isClassO'`). -/
theorem isClassO_iff_not_hasPropertyM (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hb : ¬ IsBiClosed k W x t₁ t₂) :
    IsClassO k V W x t₁ t₂ ↔ ¬ HasPropertyM k V :=
  ⟨fun hO => not_hasPropertyM_of_isClassO_of_not_isBiClosed hW hV hO hb,
    fun hM => not_not.1 fun hO => hM (hasPropertyM_of_not_isClassO' hp hW hk hV hd hO)⟩

/-- **Corollary 9.71.11, part 3, (b) if and only if (c)** (Volume 9 of the handbook), for each field of the data of T5-R in the class `K` whose data are not bi-closed, as for `F_ex` (Theorem 9.71.8, part 7, and Theorem 9.71.10). Such a field lies in (O1-K) if and only if M fails for it. -/
theorem isClassOOneK_iff_not_hasPropertyM {K : DataClass.{u}} (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hK : K k F Ω V W m x t₁ t₂) (hb : ¬ IsBiClosed k W x t₁ t₂) :
    IsClassOOneK k K V W x t₁ t₂ ↔ ¬ HasPropertyM k V :=
  ⟨fun hO => (isClassO_iff_not_hasPropertyM hp hW hk hV hd hb).1 hO.1,
    fun hM => ⟨(isClassO_iff_not_hasPropertyM hp hW hk hV hd hb).2 hM, hK⟩⟩

end OneField

/-! ### Proposition 9.69.2 -/

section Split

variable {p : ℕ} {K : DataClass.{u}}

/-- **Proposition 9.69.2, part 1** (Volume 9 of the handbook). CP2' holds if and only if M holds on each field of the data of T5-R in the class `K`. A field of `K` outside (O1-K) lies outside (O), and it has M by the case list of Theorem 9.46.5 (`hasPropertyM_of_not_isClassO'`). -/
theorem cpTwoPrime_iff_propertyMKrasner : CPTwoPrime.{u} p K ↔ PropertyMKrasner.{u} p K := by
  constructor
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hK
    by_cases hO : IsClassO k V W x t₁ t₂
    · exact h hp k F Ω V W hW hk hV m x t₁ t₂ ⟨hO, hK⟩
    · exact hasPropertyM_of_not_isClassO' hp hW hk hV hd hO
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
    exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 hO.2

/-- **Proposition 9.69.2, part 2** (Volume 9 of the handbook). CP2' holds if and only if (N1-K) and (N2-K) hold. A field of (O) with M has bi-closed data (Corollary 9.46.3). -/
theorem cpTwoPrime_iff : CPTwoPrime.{u} p K ↔ KrasnerNOne.{u} p K ∧ KrasnerNTwo.{u} p K := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
      exact isBiClosed_of_isClassO_of_hasPropertyM hW hV hO.1
        (h hp k F Ω V W hW hk hV m x t₁ t₂ hO)
    · intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO _
      exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO
  · rintro ⟨h1, h2⟩ hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
    exact h2 hp k F Ω V W hW hk hV m x t₁ t₂ hO (h1 hp k F Ω V W hW hk hV m x t₁ t₂ hO)

/-- **Proposition 9.69.2, part 3, the inclusion** (Volume 9 of the handbook). (O1-K) ∩ (O1-bi) ⊆ (O1-bi, disc), because `∂₁` is not continuous on the Krasner class (Theorem 9.58.6). This is relative to the named statement `KrasnerClassFacts`. -/
theorem isClassOOneBiDisc_of_isClassOOneK (hF : KrasnerClassFacts.{u} p K) (hp : p.Prime)
    {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] [Field Ω]
    [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    {V : ValuationSubring F} {W : ValuationSubring Ω} (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hO : IsClassOOneK k K V W x t₁ t₂) (hb : IsBiClosed k W x t₁ t₂) :
    IsClassOOneBiDisc k p V W x t₁ t₂ :=
  ⟨⟨hO.1, hb⟩, (hF hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 hO.2).2⟩

/-- **Proposition 9.69.2, part 3** (Volume 9 of the handbook). (N2-disc) implies (N2-K). This is relative to the named statement `KrasnerClassFacts`. -/
theorem krasnerNTwo_of_classONTwoDisc (hF : KrasnerClassFacts.{u} p K)
    (h : ClassONTwoDisc.{u} p) : KrasnerNTwo.{u} p K := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hb
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ (isClassOOneBiDisc_of_isClassOOneK hF hp hW hk hV hO hb)

/-- **Proposition 9.69.2, part 4, the split** (Volume 9 of the handbook). M holds on each field of (O) if and only if (O2) is empty and (N1), (N2-cont) and (N2-disc) hold. This is Theorem 9.46.5, part 2, with Theorem 9.62.12, part 1. -/
theorem propertyMClassO_iff_split : PropertyMClassO.{u} p ↔
    ClassOTwoEmpty.{u} p ∧ ClassONOne.{u} p ∧ ClassONTwoCont.{u} p ∧ ClassONTwoDisc.{u} p := by
  rw [propertyMClassO_iff, classONTwo_iff]
  tauto

/-- **Proposition 9.69.2, part 4, on (O1-K)** (Volume 9 of the handbook). M on each field of (O) asks on (O1-K) for CP2', since each field of (O1-K) lies in (O). -/
theorem cpTwoPrime_of_propertyMClassO (h : PropertyMClassO.{u} p) : CPTwoPrime.{u} p K := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1

/-- **Proposition 9.69.2, part 5** (Volume 9 of the handbook). CP2 implies CP2'. -/
theorem cpTwoPrime_of_cpTwo (h : CPTwo.{u} p K) : CPTwoPrime.{u} p K := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
  exact absurd hO (h hp k F Ω V W hW hk hV m x t₁ t₂)

end Split

/-! ### The chain of Section 9.69 and Corollary 9.71.11, part 4 -/

section Chain

variable {p : ℕ} {K : DataClass.{u}}

/-- **CP2' gives (N1-K)** (Volume 9, Proposition 9.69.2, part 2, of the handbook). -/
theorem krasnerNOne_of_cpTwoPrime (h : CPTwoPrime.{u} p K) : KrasnerNOne.{u} p K :=
  (cpTwoPrime_iff.1 h).1

/-- **(N1) gives (N1-K)** (Volume 9, Corollary 9.71.11, part 4, of the handbook). Each field of (O1-K) lies in (O) and has `τ(F) = 1`, because `F ⊆ cl(t₂)` (Theorem 9.58.6). This is relative to the named statement `KrasnerClassFacts`. -/
theorem krasnerNOne_of_classONOne (hF : KrasnerClassFacts.{u} p K) (h : ClassONOne.{u} p) :
    KrasnerNOne.{u} p K := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1
    (Or.inr (hF hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 hO.2).1)

/-- **(EX-O) gives (N1-K)** (Volume 9, Corollary 9.71.11, part 4, of the handbook, with Corollary 9.66.14, part 1). (EX-O) gives (N1) (`Singularity.T5Exchange.classONOne_of_exchangeOnClassO`). This is relative to the named statement `KrasnerClassFacts`. -/
theorem krasnerNOne_of_exchangeOnClassO (hF : KrasnerClassFacts.{u} p K)
    (h : ExchangeOnClassO.{u} p) : KrasnerNOne.{u} p K :=
  krasnerNOne_of_classONOne hF (classONOne_of_exchangeOnClassO h)

/-- **T5-R gives CP2'** (Volume 9, Proposition 9.69.2, part 4, and Theorem 9.46.5, part 1, of the handbook). -/
theorem cpTwoPrime_of_propertyMSecondLevel (h : PropertyMSecondLevel.{u} p) :
    CPTwoPrime.{u} p K :=
  cpTwoPrime_of_propertyMClassO (propertyMSecondLevel_iff_propertyMClassO.1 h)

/-- **T5-R gives (N1-K)** (Volume 9, Corollary 9.71.11, part 4, of the handbook). -/
theorem krasnerNOne_of_propertyMSecondLevel (h : PropertyMSecondLevel.{u} p) :
    KrasnerNOne.{u} p K :=
  krasnerNOne_of_cpTwoPrime (cpTwoPrime_of_propertyMSecondLevel h)

variable {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **(N1-K) decides M on the fields of `K` that are not bi-closed** (Volume 9, Corollary 9.71.11, part 4, the last item, of the handbook). Let `F` be a field of the data of T5-R in the class `K` whose data are not bi-closed, as `F_ex` is (Theorem 9.71.8, part 7, and Theorem 9.71.10). Then (N1-K) gives M(`F`). If M(`F`) failed, then `F` would lie in (O1-K) (`isClassOOneK_iff_not_hasPropertyM`), and (N1-K) would make its data bi-closed. This uses no named statement. -/
theorem hasPropertyM_of_krasnerNOne (h : KrasnerNOne.{u} p K) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hK : K k F Ω V W m x t₁ t₂) (hb : ¬ IsBiClosed k W x t₁ t₂) : HasPropertyM k V :=
  not_not.1 fun hM => hb (h hp k F Ω V W hW hk hV m x t₁ t₂
    ((isClassOOneK_iff_not_hasPropertyM hp hW hk hV hd hK hb).2 hM))

/-- **CP2' gives M at the fields of `K` that are not bi-closed** (Volume 9, Section 9.69 of the handbook). This is the form of the chain for `F_ex`: CP2' implies M(`F_ex`). -/
theorem hasPropertyM_of_cpTwoPrime (h : CPTwoPrime.{u} p K) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hK : K k F Ω V W m x t₁ t₂) (hb : ¬ IsBiClosed k W x t₁ t₂) : HasPropertyM k V :=
  hasPropertyM_of_krasnerNOne (krasnerNOne_of_cpTwoPrime h) hp hW hk hV hd hK hb

/-- **(N1) gives M at the fields of `K` that are not bi-closed** (Volume 9, Corollary 9.71.11, part 4, of the handbook). This is the form of the chain for `F_ex`: (N1) implies M(`F_ex`). This is relative to the named statement `KrasnerClassFacts`. -/
theorem hasPropertyM_of_classONOne (hF : KrasnerClassFacts.{u} p K) (h : ClassONOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hK : K k F Ω V W m x t₁ t₂) (hb : ¬ IsBiClosed k W x t₁ t₂) : HasPropertyM k V :=
  hasPropertyM_of_krasnerNOne (krasnerNOne_of_classONOne hF h) hp hW hk hV hd hK hb

/-- **(EX-O) gives M at the fields of `K` that are not bi-closed** (Volume 9, Corollary 9.71.11, part 4, of the handbook). This is the form of the chain for `F_ex`: (EX-O) implies M(`F_ex`). This is relative to the named statement `KrasnerClassFacts`. -/
theorem hasPropertyM_of_exchangeOnClassO (hF : KrasnerClassFacts.{u} p K)
    (h : ExchangeOnClassO.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂) (hK : K k F Ω V W m x t₁ t₂)
    (hb : ¬ IsBiClosed k W x t₁ t₂) : HasPropertyM k V :=
  hasPropertyM_of_krasnerNOne (krasnerNOne_of_exchangeOnClassO hF h) hp hW hk hV hd hK hb

/-- **T5-R gives M at the fields of `K` that are not bi-closed** (Volume 9, Corollary 9.71.11, part 4, of the handbook), through (N1-K). This is the form of the chain for `F_ex`: T5-R implies M(`F_ex`). -/
theorem hasPropertyM_of_propertyMSecondLevel (h : PropertyMSecondLevel.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hK : K k F Ω V W m x t₁ t₂) (hb : ¬ IsBiClosed k W x t₁ t₂) : HasPropertyM k V :=
  hasPropertyM_of_krasnerNOne (krasnerNOne_of_propertyMSecondLevel h) hp hW hk hV hd hK hb

end Chain

end T5KrasnerClass

end Singularity
